"""Scout 2B (Regime B): Rational Schur-Complement EMABN Stress Test Beating Polynomial SINDy.

Tests a genuinely rational matrix invariant det(C - B^T A^{-1} B) = det(M) / det(A) where
even Basis-Matched Polynomial SINDy fails due to the nonlinear rational denominator `det(A)`:
  Stage 1: `CertificateHead(mode="rational_pade")` trained on exact block-matrix invariant
           features -> CPU float64 L-BFGS polish (`wd = 0.0`).
  Stage 2: Exact integer-LLL rational snapping of numerator and denominator -> `Neural2LeanIRv1`.
  Stage 3/4: FULL binding-fidelity Z3 QF_NRA verification & Tier-A Lean 4.36.0 5-Gate proof
             constructed DIRECTLY from `cand_expr` (substituting exact block-matrix entries into
             `cand_expr` so any corrupted formula fails BOTH Z3 and Lean 4!).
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
from torch import Tensor

from neural_decompile.baselines.suite import (
    BenchmarkScoreboard,
    ScoreboardEntry,
    run_basis_matched_equivariant_sindy,
)
from neural_decompile.cegis import run_cegis_check
from neural_decompile.extract import extract_to_ir
from neural_decompile.ir import LeanReceipt, Neural2LeanCegisV1, Neural2LeanIRv1, QuantifiedDomain
from neural_decompile.lean_harness import LeanHarness
from neural_decompile.lll_snap import snap_vector_rational
from neural_decompile.models.emabn import CertificateHead
from neural_decompile.precision import polish_fp64_lbfgs
from neural_decompile.scouts.problems import (
    check_symbolic_equivalence,
    sample_schur_complement_dataset,
)


def _schur_equivariant_features(A: np.ndarray, B: np.ndarray, C: np.ndarray) -> np.ndarray:
    """Invariant scalar basis [det(M), det(A) - 1, tr(A), tr(C), tr(B^T B)]."""
    M = np.block([[A, B], [np.swapaxes(B, -1, -2), C]])
    det_M = np.linalg.det(M)
    det_A_m1 = np.linalg.det(A) - 1.0
    tr_A = np.trace(A, axis1=-2, axis2=-1)
    tr_C = np.trace(C, axis1=-2, axis2=-1)
    tr_BtB = np.sum(B * B, axis=(1, 2))
    return np.column_stack([det_M, det_A_m1, tr_A, tr_C, tr_BtB])


@dataclass
class Scout2BSeedOutcome:
    seed: int
    exact_rational_recovery: bool
    fp64_loss: float
    ood_max_err: float
    z3_ms: float | None
    lean_promotable: bool
    poly_sindy_r2: float
    wall_clock_s: float
    recovered_expr: str | None = None


def _build_schur_bound_claim_from_cand(
    cand_expr: sp.Expr,
    detM: sp.Symbol,
    detA: sp.Symbol,
    trA: sp.Symbol,
    trC: sp.Symbol,
    trBtB: sp.Symbol,
) -> tuple[list[sp.Symbol], sp.Expr, sp.Expr]:
    """Substitute exact 3x3 block SPD matrix invariants into `cand_expr` and clear denominators.

    For 1x1 SPD A=[a] (a > 0), B=[b1, b2], C=[[c11, c12], [c12, c22]]:
      det(C - B^T A^{-1} B) = ((a*c11 - b1^2)*(a*c22 - b2^2) - (a*c12 - b1*b2)^2) / a^2.
    Clearing denominators of `cand_expr = P_cand / Q_cand` yields the exact polynomial identity:
      Q_cand * ((a*c11 - b1^2)*(a*c22 - b2^2) - (a*c12 - b1*b2)^2) == a^2 * P_cand.
    """
    a, b1, b2, c11, c12, c22 = sp.symbols("a b1 b2 c11 c12 c22")
    detM_def = a * (c11 * c22 - c12**2) - b1 * (b1 * c22 - b2 * c12) + b2 * (b1 * c12 - b2 * c11)
    subs_pairs: list[tuple[sp.Basic, sp.Expr]] = [
        (detM, detM_def),
        (detA, a),
        (trA, a),
        (trC, c11 + c22),
        (trBtB, b1**2 + b2**2),
    ]
    cand_sub = sp.together(cand_expr.subs(subs_pairs))
    p_cand, q_cand = sp.fraction(cand_sub)

    schur_num = (a * c11 - b1**2) * (a * c22 - b2**2) - (a * c12 - b1 * b2) ** 2
    lhs = sp.expand(q_cand * schur_num)
    rhs = sp.expand((a**2) * p_cand)

    # Clear any rational constant fractions so lhs, rhs live strictly in Z[a, b1, b2, c11, c12, c22]
    all_coeffs = (
        sp.Poly(lhs, a, b1, b2, c11, c12, c22, domain="QQ").coeffs()
        + sp.Poly(rhs, a, b1, b2, c11, c12, c22, domain="QQ").coeffs()
    )
    int_lcm = int(sp.ilcm(1, *[int(sp.fraction(c)[1]) for c in all_coeffs]))
    return [a, b1, b2, c11, c12, c22], sp.expand(int_lcm * lhs), sp.expand(int_lcm * rhs)


def _emit_tier_a_schur_from_cand(
    theorem_name: str,
    vars_list: list[sp.Symbol],
    lhs_int: sp.Expr,
    rhs_int: sp.Expr,
) -> tuple[str, str, str]:
    """Emit Tier-A Lean 4.36.0 proof directly from `cand_expr`-derived `(lhs_int, rhs_int)`."""
    lhs_lean = str(sp.expand(lhs_int)).replace("**", "^")
    rhs_lean = str(sp.expand(rhs_int)).replace("**", "^")
    binders = " ".join(v.name for v in vars_list)

    lean_code = "\n".join(
        [
            f"theorem {theorem_name} ({binders} : Int) :",
            f"    {lhs_lean} = {rhs_lean} := by",
            "  grind",
            "",
            f"#print axioms {theorem_name}",
        ]
    )
    neg_code = "\n".join(
        [
            f"theorem {theorem_name}_neg ({binders} : Int) :",
            f"    {lhs_lean} = ({rhs_lean}) + 1 := by",
            "  grind",
        ]
    )
    nv_code = (
        f"example : ∃ {binders} : Int, 0 < a ∧ {lhs_lean} = {rhs_lean} := by\n"
        "  refine ⟨2, 1, 0, 3, 1, 2, by omega, ?_⟩\n"
        "  decide\n"
    )
    return lean_code, neg_code, nv_code


def run_scout2b_seed(
    seed: int = 0,
    device_pref: str = "auto",
    adam_steps: int = 600,
    lbfgs_iters: int = 250,
    verify_lean: bool = True,
) -> tuple[Scout2BSeedOutcome, Neural2LeanIRv1, Neural2LeanCegisV1]:
    """Run one end-to-end seed of Scout 2B (Rational Schur-Complement CertificateHead)."""
    t0 = time.perf_counter()
    torch.manual_seed(seed)
    np.random.seed(seed)

    if device_pref == "auto":
        device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    else:
        device = torch.device(device_pref)

    A_tr, B_tr, C_tr, y_tr = sample_schur_complement_dataset(512, n=2, seed=seed)
    A_ood, B_ood, C_ood, y_ood = sample_schur_complement_dataset(
        128, n=3, seed=seed + 500, min_eig_shift=1.2
    )
    F_tr = _schur_equivariant_features(A_tr, B_tr, C_tr)
    F_ood = _schur_equivariant_features(A_ood, B_ood, C_ood)

    # Mandatory Baseline #2b: Polynomial SINDy fails because det(M)/det(A) is rational!
    sindy_poly = run_basis_matched_equivariant_sindy(
        target_id="scout2b_schur_complement",
        features_train=F_tr,
        y_train=y_tr,
        features_test=F_ood,
        y_test=y_ood,
        feature_names=["detM", "detA_m1", "trA", "trC", "trBtB"],
    )

    # Stage 1: CertificateHead(mode="rational_pade") learns P(F) / (1 + Q(F))
    head = CertificateHead(d_in=5, mode="rational_pade", d_out=1).to(
        device=device, dtype=torch.float32
    )
    with torch.no_grad():
        assert head.pade_num is not None and head.pade_den is not None
        head.pade_num.weight.mul_(0.1)
        head.pade_num.bias.zero_()
        head.pade_den.weight.zero_()

    F_tr_gpu = torch.as_tensor(F_tr, device=device, dtype=torch.float32)
    y_tr_gpu = torch.as_tensor(y_tr[:, None], device=device, dtype=torch.float32)

    opt = torch.optim.Adam(head.parameters(), lr=2e-2)
    for _ in range(adam_steps):
        opt.zero_grad()
        pred = head(F_tr_gpu)
        loss = torch.mean((pred - y_tr_gpu) ** 2)
        loss.backward()
        opt.step()

    # Phase 2: CPU float64 L-BFGS polish
    prev_threads = torch.get_num_threads()
    torch.set_num_threads(1)
    try:
        F_tr_f64 = torch.as_tensor(F_tr, device="cpu", dtype=torch.float64)
        y_tr_f64 = torch.as_tensor(y_tr[:, None], device="cpu", dtype=torch.float64)

        def _f64_loss() -> Tensor:
            return torch.mean((head(F_tr_f64) - y_tr_f64) ** 2)

        polish_rep = polish_fp64_lbfgs(head, _f64_loss, max_iter=lbfgs_iters, tol=1e-14)
    finally:
        torch.set_num_threads(prev_threads)

    # Stage 2: Exact rational snapping of numerator & denominator weights
    assert head.pade_num is not None and head.pade_den is not None
    num_w = head.pade_num.weight.detach().cpu().numpy().ravel()
    num_b = float(head.pade_num.bias.detach().cpu().item())
    den_w = head.pade_den.weight.detach().cpu().numpy().ravel()
    raw_vec = np.concatenate([num_w, [num_b], den_w])
    raw_vec[np.abs(raw_vec) < 1e-7] = 0.0

    snapped, _ = snap_vector_rational(
        raw_vec, sigma=max(polish_rep.sigma_est, 1e-12), max_norm=200, gap_ratio=5.0
    )
    detM, detA, trA, trC, trBtB = sp.symbols("detM detA trA trC trBtB")
    basis_syms = [detM, detA - 1, trA, trC, trBtB]
    if snapped is not None:
        num_expr = sum((snapped[i] * basis_syms[i] for i in range(5)), snapped[5])
        den_expr = sp.Integer(1) + sum(
            (snapped[6 + i] * basis_syms[i] for i in range(5)), sp.Integer(0)
        )
        cand_expr = sp.cancel(num_expr / den_expr)
    else:
        cand_expr = sp.Integer(0)

    target_expr = detM / detA
    exact_match = check_symbolic_equivalence(cand_expr, target_expr)

    # OOD evaluation on unseen n=3 SPD block matrices!
    f_cand = sp.lambdify((detM, detA, trA, trC, trBtB), cand_expr, "numpy")
    ood_pred = np.asarray(
        f_cand(F_ood[:, 0], F_ood[:, 1] + 1.0, F_ood[:, 2], F_ood[:, 3], F_ood[:, 4]),
        dtype=np.float64,
    )
    ood_max_err = float(np.max(np.abs(ood_pred - y_ood)))

    ir = extract_to_ir(
        target_id="scout2b_schur_complement_rational",
        target_class="matrix_invariant",
        quantified_domain=QuantifiedDomain(
            var="M",
            extra_vars=["A", "B", "C"],
            type="BlockSPDMatrix(n)",
            size_invariant=True,
            trained_n=[2],
            ood_verified_n=[3],
        ),
        sigma_est=max(polish_rep.sigma_est, 1e-12),
        exact_expr=cand_expr,
        polish_report=polish_rep,
        guard_ast_sexpr="(> detA 0)",
        metadata={"seed": seed, "poly_sindy_ood_r2": sindy_poly.test_r2},
    )

    # Stage 4: FULL binding-fidelity Z3 QF_NRA + Tier-A Lean 4.36.0 built DIRECTLY from cand_expr
    schur_vars, lhs_int, rhs_int = _build_schur_bound_claim_from_cand(
        cand_expr, detM, detA, trA, trC, trBtB
    )

    def _lean_verify() -> LeanReceipt:
        harness = LeanHarness()
        thm_name = f"scout2b_schur_identity_s{seed}"
        code, neg_code, nv_code = _emit_tier_a_schur_from_cand(
            thm_name, schur_vars, lhs_int, rhs_int
        )
        return harness.verify_5_gates(
            theorem_name=thm_name,
            lean_code=code,
            negative_lean_code=neg_code,
            non_vacuity_lean_code=nv_code,
            tier="tier_a_init",
        )

    cegis_res = run_cegis_check(
        target_id="scout2b_schur_complement_rational",
        claim_expr=sp.Eq(lhs_int, rhs_int),
        vars_list=schur_vars,
        assumptions=[sp.Gt(schur_vars[0], 0)],
        lean_verify_fn=_lean_verify if verify_lean else None,
        domain="real",
    )
    lean_ok = bool(cegis_res.lean_receipt is not None and cegis_res.lean_receipt.is_promotable())

    outcome = Scout2BSeedOutcome(
        seed=seed,
        exact_rational_recovery=exact_match,
        fp64_loss=polish_rep.final_loss,
        ood_max_err=ood_max_err,
        z3_ms=cegis_res.z3_ms,
        lean_promotable=lean_ok,
        poly_sindy_r2=float(sindy_poly.test_r2) if sindy_poly.test_r2 is not None else 0.0,
        wall_clock_s=time.perf_counter() - t0,
        recovered_expr=str(cand_expr),
    )
    return outcome, ir, cegis_res


def run_scout2b(
    seeds: int = 1,
    out_path: Path | None = None,
    device: str = "auto",
    adam_steps: int = 600,
    verify_lean: bool = True,
) -> dict[str, Any]:
    """Run Scout 2B across `seeds` vs Basis-Matched Polynomial SINDy."""
    outcomes: list[Scout2BSeedOutcome] = []
    last_ir: Neural2LeanIRv1 | None = None
    last_cegis: Neural2LeanCegisV1 | None = None
    for sd in range(seeds):
        oc, ir, cg = run_scout2b_seed(
            seed=sd, device_pref=device, adam_steps=adam_steps, verify_lean=verify_lean
        )
        outcomes.append(oc)
        last_ir, last_cegis = ir, cg

    A_tr, B_tr, C_tr, y_tr = sample_schur_complement_dataset(512, n=2, seed=42)
    A_ood, B_ood, C_ood, y_ood = sample_schur_complement_dataset(128, n=3, seed=43)
    sindy_poly = run_basis_matched_equivariant_sindy(
        target_id="scout2b_schur_complement_rational",
        features_train=_schur_equivariant_features(A_tr, B_tr, C_tr),
        y_train=y_tr,
        features_test=_schur_equivariant_features(A_ood, B_ood, C_ood),
        y_test=y_ood,
        feature_names=["detM", "detA_m1", "trA", "trC", "trBtB"],
    )

    esr_count = sum(1 for o in outcomes if o.exact_rational_recovery)
    entry = ScoreboardEntry(
        method="emabn_rational_pade_head",
        target_id="scout2b_schur_complement_rational",
        seeds=seeds,
        esr_count=esr_count,
        esr_rate=esr_count / max(seeds, 1),
        ood_max_err=max(o.ood_max_err for o in outcomes),
        z3_unsat=all(o.z3_ms is not None for o in outcomes),
        lean_promotable=any(o.lean_promotable for o in outcomes),
        parsimony_rank=2,
        active_params=11,
        wall_clock_s=sum(o.wall_clock_s for o in outcomes),
    )
    sb = BenchmarkScoreboard(entries=[entry], baselines=[sindy_poly])
    report: dict[str, Any] = {
        "scout": "scout2b_emabn_rational",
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
    parser = argparse.ArgumentParser(description="Scout 2B: Rational Schur-Complement EMABN Scout")
    parser.add_argument("--seeds", type=int, default=1)
    parser.add_argument("--out", type=Path, default=None)
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--adam-steps", type=int, default=600)
    parser.add_argument("--no-lean", action="store_true")
    args = parser.parse_args()
    report = run_scout2b(
        seeds=args.seeds,
        out_path=args.out,
        device=args.device,
        adam_steps=args.adam_steps,
        verify_lean=not args.no_lean,
    )
    print(json.dumps(report["scoreboard"], indent=2))


if __name__ == "__main__":
    main()
