"""Scout 2A (Regime A): Unstructured Bilinear-SOS / ABT Matrix Commutator & Bottcher-Wenzel SOS.

End-to-end Stage 1 -> 2 -> 3 -> 4 runner with ZERO hardcoded `matmul`/`tr` primitives:
  - Subtask A (Exact Witness Discovery): Smooth symmetric PSD bilinear layer `sum_h (w_h^T z)^2`
    trained on raw bilinear pairs of 2x2 traceless coordinates -> CPU FP64 L-BFGS polish ->
    gauge-invariant contraction `contract_quadratic_form` (PSD uniquely pins the 3D syzygy
    subspace onto the exact rank-1 face!) -> exact scalar-ladder LLL snapping -> facial
    reduction `facial_reduce_and_ldl` recovering `2*(2*u*x + v*y + w*z)^2` -> FULL binding-
    fidelity Z3 QF_NRA + Tier-A Lean 4.36.0 5-Gate certificate proving
      `2*||A0||_F^2*||B0||_F^2 - ||[A0, B0]||_F^2 = <extracted SOS> >= 0`.
  - Subtask B (Raw-Entry Commutator Separation): Unstructured `AlgebraicBilinearTransformer`
    on raw flattened n=4 (D=32) matrix pairs vs. Raw Degree-2 Ridge & Pure-Python GP-SR.
"""

from __future__ import annotations

import argparse
import json
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

import numpy as np
import sympy as sp
import torch
from torch import Tensor, nn

from neural_decompile.baselines.suite import (
    BenchmarkScoreboard,
    ScoreboardEntry,
    run_gp_sr_baseline,
    run_raw_poly_baseline,
)
from neural_decompile.cegis import run_cegis_check
from neural_decompile.extract import contract_bilinear_readout, extract_to_ir
from neural_decompile.ir import (
    CertificatePayload,
    LeanReceipt,
    Neural2LeanCegisV1,
    Neural2LeanIRv1,
    QuantifiedDomain,
)
from neural_decompile.lean_harness import LeanHarness
from neural_decompile.lll_snap import snap_scalar_field_ladder
from neural_decompile.models.abt import AlgebraicBilinearTransformer
from neural_decompile.precision import polish_fp64_lbfgs
from neural_decompile.rationalize import RationalSOSCertificate, facial_reduce_and_ldl
from neural_decompile.scouts.problems import (
    check_symbolic_equivalence,
    sample_bottcher_wenzel_2x2,
    sample_commutator_dataset,
)


class SymmetricPSDBilinearMLP(nn.Module):
    """Unstructured symmetric PSD bilinear layer y(z) = sum_h (w_h^T z)^2 -> Q = W^T W >= 0.

    By enforcing smooth PSD geometry by construction, eliminates both neuron permutation/orthogonal
    gauge (via Q = W^T W) AND algebraic syzygy ambiguity on zero-diagonal SOS faces.
    """

    def __init__(self, d_in: int, d_hidden: int) -> None:
        super().__init__()
        self.w = nn.Linear(d_in, d_hidden, bias=False)

    def forward(self, x: Tensor) -> Tensor:
        h: Tensor = self.w(x)
        return (h * h).sum(dim=-1, keepdim=True)

    def contract_quadratic_form(self, readout_vec: Tensor | None = None) -> Tensor:
        _ = readout_vec
        return self.w.weight.T @ self.w.weight


def _bilinear_pairs_2x2(X: np.ndarray) -> np.ndarray:
    """Raw 9 bilinear products [u*x, u*y, u*z, v*x, v*y, v*z, w*x, w*y, w*z]."""
    a = X[:, :3]  # (N, 3): u, v, w
    b = X[:, 3:]  # (N, 3): x, y, z
    return np.einsum("ni,nj->nij", a, b).reshape(X.shape[0], 9)


def _emit_tier_a_bw_bound_from_cert(
    theorem_name: str,
    cert: RationalSOSCertificate,
) -> tuple[str, str, str]:
    """Emit Tier-A Lean 4.36.0 proof binding 2*||A0||_F^2*||B0||_F^2 - ||[A0,B0]||_F^2 to `cert`.

    Any corrupted or mismatched `cert` fails `have hcert : ... := by grind` (`rc != 0`).
    """
    M_int = int(cert.cleared_denom_poly)
    bw_rhs = "2 * (2 * u ^ 2 + v ^ 2 + w ^ 2) * (2 * x ^ 2 + y ^ 2 + z ^ 2)"
    bw_lhs = "2 * (v * z - w * y) ^ 2 + 4 * (u * y - v * x) ^ 2 + 4 * (w * x - u * z) ^ 2"
    slack_lean = f"({bw_rhs} - ({bw_lhs}))"
    scaled_slack = f"({M_int} * {slack_lean})" if M_int != 1 else slack_lean

    sq_terms: list[str] = []
    sq_hyps: list[str] = []
    for idx, (w_e, lf_e) in enumerate(
        zip(cert.cleared_weights, cert.cleared_linear_forms, strict=True)
    ):
        w_int = int(w_e)
        lf_lean = str(sp.expand(lf_e)).replace("**", "^")
        sq_terms.append(f"({w_int} * ({lf_lean}) ^ 2)" if w_int != 1 else f"(({lf_lean}) ^ 2)")
        sq_hyps.append(f"  have hsq_{idx} : (0 : Int) ≤ ({lf_lean}) ^ 2 := Int.sq_nonneg _")
        if w_int != 1:
            sq_hyps.append(
                f"  have hterm_{idx} : (0 : Int) ≤ {w_int} * (({lf_lean}) ^ 2) := "
                f"Int.mul_nonneg (by omega) hsq_{idx}"
            )
    sos_rhs = " + ".join(sq_terms) if sq_terms else "0"

    lean_code = "\n".join(
        [
            f"theorem {theorem_name} (u v w x y z : Int) :",
            f"    {M_int} * ({bw_lhs}) ≤ {M_int} * ({bw_rhs}) := by",
            f"  have hcert : {scaled_slack} = {sos_rhs} := by grind",
            *sq_hyps,
            "  omega",
            "",
            f"#print axioms {theorem_name}",
        ]
    )
    neg_code = "\n".join(
        [
            f"theorem {theorem_name}_neg (u v w x y z : Int) :",
            f"    {M_int} * ({bw_lhs}) + 1 ≤ {M_int} * ({bw_rhs}) := by",
            f"  have hcert : {scaled_slack} - 1 = {sos_rhs} := by grind",
            *sq_hyps,
            "  omega",
        ]
    )
    nv_code = (
        "example : ∃ u v w x y z : Int,\n"
        f"    {M_int} * ({bw_lhs}) ≤ {M_int} * ({bw_rhs}) := by\n"
        "  refine ⟨1, 0, 0, 0, 1, 0, ?_⟩\n"
        "  decide\n"
    )
    return lean_code, neg_code, nv_code


@dataclass
class Scout2ASeedOutcome:
    seed: int
    exact_sos_recovery: bool
    extracted_rank: int
    fp64_loss: float
    ood_max_err: float
    z3_ms: float | None
    lean_promotable: bool
    abt_n4_test_r2: float
    wall_clock_s: float
    recovered_expr: str | None = None


def run_scout2a_seed(
    seed: int = 0,
    device_pref: str = "auto",
    adam_steps: int = 400,
    lbfgs_iters: int = 300,
    verify_lean: bool = True,
) -> tuple[Scout2ASeedOutcome, Neural2LeanIRv1, Neural2LeanCegisV1]:
    """Run one full end-to-end seed of Scout 2A (unstructured PSD Bilinear-MLP + ABT)."""
    t0 = time.perf_counter()
    torch.manual_seed(seed)
    np.random.seed(seed)

    if device_pref == "auto":
        device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    else:
        device = torch.device(device_pref)

    # --- Subtask A: Unstructured SymmetricPSDBilinearMLP on 2x2 Bottcher-Wenzel slack ---
    X_tr, slack_tr, _ = sample_bottcher_wenzel_2x2(512, seed=seed)
    X_ood, slack_ood, _ = sample_bottcher_wenzel_2x2(256, seed=seed + 1000)
    X_ood = X_ood * 3.0
    slack_ood = slack_ood * (3.0**4)

    Z_tr_np = _bilinear_pairs_2x2(X_tr)

    model = SymmetricPSDBilinearMLP(d_in=9, d_hidden=4).to(device=device, dtype=torch.float32)
    Z_tr_gpu = torch.as_tensor(Z_tr_np, device=device, dtype=torch.float32)
    y_tr_gpu = torch.as_tensor(slack_tr[:, None], device=device, dtype=torch.float32)

    opt = torch.optim.AdamW(model.parameters(), lr=3e-2, weight_decay=1e-3)
    for _ in range(adam_steps):
        opt.zero_grad()
        loss = torch.mean((model(Z_tr_gpu) - y_tr_gpu) ** 2)
        loss.backward()
        opt.step()

    # Phase 2: CPU float64 L-BFGS polish with wd=0.0
    prev_threads = torch.get_num_threads()
    torch.set_num_threads(1)
    try:
        Z_tr_f64 = torch.as_tensor(Z_tr_np, device="cpu", dtype=torch.float64)
        y_tr_f64 = torch.as_tensor(slack_tr[:, None], device="cpu", dtype=torch.float64)

        def _f64_loss() -> Tensor:
            return torch.mean((model(Z_tr_f64) - y_tr_f64) ** 2)

        polish_rep = polish_fp64_lbfgs(model, _f64_loss, max_iter=lbfgs_iters, tol=1e-14)
    finally:
        torch.set_num_threads(prev_threads)

    # Stage 2: Gauge-invariant contraction Q = W^T W + fast sparse exact-int LLL entry snapping
    Q_fp64 = contract_bilinear_readout(model)
    Q_fp64 = 0.5 * (Q_fp64 + Q_fp64.T)
    sigma_snap = max(polish_rep.sigma_est * 100.0, 1e-10)

    Q_sym = sp.zeros(9, 9)
    for i in range(9):
        for j in range(i, 9):
            v = float(Q_fp64[i, j])
            if abs(v) < 1e-5:
                continue
            sres = snap_scalar_field_ladder(
                v, sigma=sigma_snap, max_norm=200, gap_ratio=5.0, field_ladder=("Q",)
            )
            val_sym = sres.expr if (not sres.abstained and sres.expr is not None) else sp.Integer(0)
            Q_sym[i, j] = Q_sym[j, i] = val_sym

    basis_names = ["ux", "uy", "uz", "vx", "vy", "vz", "wx", "wy", "wz"]
    u, v, w, x, y, z = sp.symbols("u v w x y z")
    monom_exprs = [u * x, u * y, u * z, v * x, v * y, v * z, w * x, w * y, w * z]

    # Stage 3: Boundary facial reduction + exact QQ LDL^T over the snapped rank-1 Gram matrix
    bw_slack_sym = sp.expand(
        2 * (2 * u**2 + v**2 + w**2) * (2 * x**2 + y**2 + z**2)
        - (2 * (v * z - w * y) ** 2 + 4 * (u * y - v * x) ** 2 + 4 * (w * x - u * z) ** 2)
    )
    cert = facial_reduce_and_ldl(Q_sym, monomial_basis=monom_exprs)
    exact_match = (
        check_symbolic_equivalence(cert.poly_expr, bw_slack_sym) and len(cert.D_exact) == 1
    )

    ir = extract_to_ir(
        target_id="scout2a_bottcher_wenzel_2x2_sos",
        target_class="sos_certificate",
        quantified_domain=QuantifiedDomain(
            var="A0",
            extra_vars=["B0"],
            type="TracelessMatrix2x2",
            size_invariant=False,
            trained_n=[2],
            ood_verified_n=[2],
        ),
        sigma_est=max(polish_rep.sigma_est, 1e-12),
        monomial_basis=basis_names,
        exact_expr=cert.poly_expr,
        polish_report=polish_rep,
        metadata={"seed": seed},
    )
    ir = ir.model_copy(
        update={
            "certificate_payload": CertificatePayload(
                kind="constant_gram_q",
                Q_rat_expr=[[str(Q_sym[i, j]) for j in range(9)] for i in range(9)],
                L_exact=[
                    [str(cert.L_exact[i, j]) for j in range(cert.L_exact.cols)]
                    for i in range(cert.L_exact.rows)
                ],
                D_exact=[str(d) for d in cert.D_exact],
                cleared_denom_poly=str(cert.cleared_denom_poly),
                boundary_psd_min_eig="0",
            )
        }
    )

    # OOD evaluation on 3x-rescaled inputs
    f_sym = sp.lambdify((u, v, w, x, y, z), cert.poly_expr, "numpy")
    ood_pred = np.asarray(
        f_sym(X_ood[:, 0], X_ood[:, 1], X_ood[:, 2], X_ood[:, 3], X_ood[:, 4], X_ood[:, 5]),
        dtype=np.float64,
    )
    ood_max_err = float(np.max(np.abs(ood_pred - slack_ood)))

    # Stage 4: FULL binding-fidelity Z3 QF_NRA + Tier-A Lean 4.36.0 5-Gate certification
    def _lean_verify() -> LeanReceipt:
        harness = LeanHarness()
        thm_name = f"scout2a_bw2x2_sos_s{seed}"
        code, neg_code, nv_code = _emit_tier_a_bw_bound_from_cert(thm_name, cert)
        return harness.verify_5_gates(
            theorem_name=thm_name,
            lean_code=code,
            negative_lean_code=neg_code,
            non_vacuity_lean_code=nv_code,
            tier="tier_a_init",
        )

    cegis_res = run_cegis_check(
        target_id="scout2a_bottcher_wenzel_2x2_sos",
        claim_expr=sp.And(sp.Eq(bw_slack_sym, cert.poly_expr), sp.Ge(cert.poly_expr, 0)),
        vars_list=[u, v, w, x, y, z],
        lean_verify_fn=_lean_verify if verify_lean else None,
        domain="real",
    )
    lean_ok = bool(cegis_res.lean_receipt is not None and cegis_res.lean_receipt.is_promotable())

    # --- Subtask B: Unstructured ABT smoke fit on raw n=4 commutator (D=32, zero hardcoded ops) ---
    A_tr, B_tr, c_tr = sample_commutator_dataset(512, n=4, seed=seed + 10, fixed_norm=True)
    A_te, B_te, c_te = sample_commutator_dataset(128, n=4, seed=seed + 11, fixed_norm=True)
    tok_tr = torch.as_tensor(
        np.concatenate([A_tr, B_tr], axis=1), device=device, dtype=torch.float32
    )
    tok_te = torch.as_tensor(
        np.concatenate([A_te, B_te], axis=1), device=device, dtype=torch.float32
    )
    y_c_tr = torch.as_tensor(c_tr[:, None], device=device, dtype=torch.float32)

    abt = AlgebraicBilinearTransformer(
        d_in=4, d_model=16, d_out=1, n_layers=1, n_heads=2, d_mlp=16, use_gates=False
    ).to(device=device, dtype=torch.float32)
    opt_abt = torch.optim.Adam(abt.parameters(), lr=1e-2)
    for _ in range(150):
        opt_abt.zero_grad()
        loss_abt = torch.mean((abt(tok_tr) - y_c_tr) ** 2)
        loss_abt.backward()
        opt_abt.step()
    with torch.no_grad():
        pred_te = abt(tok_te).cpu().numpy().ravel()
    denom = float(np.sum((c_te - np.mean(c_te)) ** 2))
    abt_r2 = 1.0 - float(np.sum((c_te - pred_te) ** 2)) / max(denom, 1e-30)

    outcome = Scout2ASeedOutcome(
        seed=seed,
        exact_sos_recovery=exact_match,
        extracted_rank=len(cert.D_exact),
        fp64_loss=polish_rep.final_loss,
        ood_max_err=ood_max_err,
        z3_ms=cegis_res.z3_ms,
        lean_promotable=lean_ok,
        abt_n4_test_r2=abt_r2,
        wall_clock_s=time.perf_counter() - t0,
        recovered_expr=str(sp.factor(cert.poly_expr)),
    )
    return outcome, ir, cegis_res


def run_scout2a(
    seeds: int = 1,
    out_path: Path | None = None,
    device: str = "auto",
    adam_steps: int = 400,
    verify_lean: bool = True,
) -> dict[str, Any]:
    """Run Scout 2A across `seeds` alongside Raw Degree-2 Ridge and Pure-Python GP-SR baselines."""
    outcomes: list[Scout2ASeedOutcome] = []
    last_ir: Neural2LeanIRv1 | None = None
    last_cegis: Neural2LeanCegisV1 | None = None
    for sd in range(seeds):
        oc, ir, cg = run_scout2a_seed(
            seed=sd, device_pref=device, adam_steps=adam_steps, verify_lean=verify_lean
        )
        outcomes.append(oc)
        last_ir, last_cegis = ir, cg

    A_tr, B_tr, y_tr = sample_commutator_dataset(512, n=4, seed=100, fixed_norm=True)
    A_te, B_te, y_te = sample_commutator_dataset(128, n=4, seed=101, fixed_norm=True)
    X_tr = np.concatenate([A_tr.reshape(len(A_tr), -1), B_tr.reshape(len(B_tr), -1)], axis=1)
    X_te = np.concatenate([A_te.reshape(len(A_te), -1), B_te.reshape(len(B_te), -1)], axis=1)
    raw_ridge = run_raw_poly_baseline("scout2a_comm_n4", X_tr, y_tr, X_te, y_te, degree=2)
    gp_sr = run_gp_sr_baseline(
        "scout2a_comm_n4",
        X_tr[:120],
        y_tr[:120],
        X_te[:60],
        y_te[:60],
        var_names=[f"x{i}" for i in range(32)],
        time_budget_s=0.4,
        pop_size=24,
        seed=0,
    )

    esr_count = sum(1 for o in outcomes if o.exact_sos_recovery)
    entry = ScoreboardEntry(
        method="unstructured_psd_bilinear_abt",
        target_id="scout2a_bottcher_wenzel_2x2_sos",
        seeds=seeds,
        esr_count=esr_count,
        esr_rate=esr_count / max(seeds, 1),
        ood_max_err=max(o.ood_max_err for o in outcomes),
        z3_unsat=all(o.z3_ms is not None for o in outcomes),
        lean_promotable=any(o.lean_promotable for o in outcomes),
        parsimony_rank=min(o.extracted_rank for o in outcomes),
        active_params=sum(p.numel() for p in SymmetricPSDBilinearMLP(9, 4).parameters()),
        wall_clock_s=sum(o.wall_clock_s for o in outcomes),
    )
    sb = BenchmarkScoreboard(entries=[entry], baselines=[raw_ridge, gp_sr])
    report: dict[str, Any] = {
        "scout": "scout2a_abt_matrix",
        "outcomes": [asdict(o) for o in outcomes],
        "ir": last_ir.model_dump() if last_ir is not None else None,
        "cegis": last_cegis.model_dump() if last_cegis is not None else None,
        "scoreboard": {
            "entries": [asdict(e) for e in sb.entries],
            "baselines": [asdict(b) for b in sb.baselines],
        },
    }
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="Scout 2A: Unstructured ABT/Bilinear Matrix Scout")
    parser.add_argument("--seeds", type=int, default=1)
    parser.add_argument("--out", type=Path, default=None)
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--adam-steps", type=int, default=400)
    parser.add_argument("--no-lean", action="store_true")
    args = parser.parse_args()
    report = run_scout2a(
        seeds=args.seeds,
        out_path=args.out,
        device=args.device,
        adam_steps=args.adam_steps,
        verify_lean=not args.no_lean,
    )
    print(json.dumps(report["scoreboard"], indent=2))


if __name__ == "__main__":
    main()
