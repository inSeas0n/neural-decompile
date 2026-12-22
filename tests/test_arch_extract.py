"""Unit and falsification tests for Stage 1 (models) and Stage 2 (LLL, precision, extraction)."""

from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp
import numpy as np
import pytest
import sympy as sp
import torch

from neural_decompile.egraph import parse_sexpr, sexpr_to_sympy
from neural_decompile.extract import (
    autodiff_taylor_jet,
    contract_bilinear_readout,
    extract_parametric_factors_chebyshev,
    extract_to_ir,
    jennrich_cpd,
    lm_cpd,
    sympy_to_sexpr,
)
from neural_decompile.ir import Neural2LeanIRv1, ParamSpec, QuantifiedDomain
from neural_decompile.lll_snap import (
    exact_int_lll,
    minkowski_required_digits,
    projective_pivot_normalize,
    snap_relation,
    snap_scalar_field_ladder,
    snap_vector_rational,
)
from neural_decompile.models import (
    AlgebraicBilinearMLP,
    AlgebraicBilinearTransformer,
    CertificateHead,
    EquivariantMatrixBilinearBlock,
    ExactTropicalLayer,
    GrokkingMonitor,
    GumbelSinkhornRouting,
    HardConcreteOperatorGate,
    IGN2SymmetricLinear,
    RationalPadeFactorLayer,
    spd_causal_prune,
    variational_nuclear_wd_loss,
)
from neural_decompile.precision import polish_fp64_lbfgs, polish_mpmath_gn


def test_exact_int_lll_35_digits_bypasses_sympy_float64_bug() -> None:
    """Verify exact integer-floor LLL recovers 35-digit m=7 relation without float64 truncation."""
    with mp.workdps(50):
        basis = [mp.mpf(1), mp.pi, mp.e, mp.sqrt(2), mp.sqrt(3), mp.log(2)]
        true_rel = (3, -7, 2, 5, -4, 11, -1)
        y = sum(c * b for c, b in zip(true_rel[:-1], basis, strict=True)) + mp.mpf("1e-35")
        res = snap_relation(
            [*basis, y],
            sigma=1e-35,
            max_norm=100,
            gap_ratio=5.0,
            scale_digits=33,
        )
    assert not res.abstained
    assert res.relation == true_rel
    assert res.minkowski_gap > 1000.0
    assert minkowski_required_digits(7, 15.1, 5.0) > 15.0

    # Also verify exact_int_lll directly on a simple unimodular basis
    reduced = exact_int_lll([[1, 0, 10**25], [0, 1, 3 * (10**25) + 1]])
    assert len(reduced) == 2


def test_zero_spurious_snaps_across_600_trials_minkowski_guard() -> None:
    """Falsification test: 0/600 spurious false positives across Q, Q(sqrt), Q(cyclo), and m=7."""
    rng = np.random.default_rng(123)
    t1_val = 37.0 / 97.0
    t2_val = (3.0 + math.sqrt(5.0)) / 7.0
    t3_val = math.cos(2.0 * math.pi / 7.0)
    basis = np.array([1.0, math.pi, math.e, math.sqrt(2.0), math.sqrt(3.0), math.log(2.0)])
    t4_val = float(np.dot([3, -7, 2, 5, -4, 11], basis))

    targets = [
        ((97, -37), lambda e: [t1_val + e, 1.0], 200),
        ((4, -42, 49), lambda e: [1.0, t2_val + e, (t2_val + e) ** 2], 150),
        ((1, 4, -4, -8), lambda e: [1.0, t3_val + e, (t3_val + e) ** 2, (t3_val + e) ** 3], 100),
        ((3, -7, 2, 5, -4, 11, -1), lambda e: [*basis.tolist(), t4_val + e], 100),
    ]
    noise_levels = [1e-3, 1e-5, 1e-7, 1e-10, 1e-13]

    total_trials = 0
    spurious = 0
    exact_at_1e13_first3 = 0
    for idx, (true_rel, make_vec, max_norm) in enumerate(targets):
        for sig in noise_levels:
            for _ in range(30):
                total_trials += 1
                err = float(rng.normal(0.0, sig))
                res = snap_relation(make_vec(err), sigma=sig, max_norm=max_norm, gap_ratio=5.0)
                if not res.abstained:
                    if res.relation == true_rel:
                        if sig == 1e-13 and idx < 3:
                            exact_at_1e13_first3 += 1
                    else:
                        spurious += 1

    assert total_trials == 600
    assert spurious == 0
    assert exact_at_1e13_first3 == 90


def test_field_ladder_and_projective_pivot_normalization() -> None:
    """Verify Q -> Q(sqrt(d)) -> Q(zeta_n) ladder and rational preservation under pivot norm."""
    v_norm, piv_idx, piv_val = projective_pivot_normalize([1.5, -3.0, 0.75])
    assert piv_idx == 1
    assert piv_val == pytest.approx(-3.0)
    snapped_v, gap = snap_vector_rational(v_norm, sigma=1e-13)
    assert snapped_v == [sp.Rational(-1, 2), sp.Rational(1), sp.Rational(-1, 4)]
    assert gap > 5.0

    r_q = snap_scalar_field_ladder(37.0 / 97.0 + 1e-13, sigma=1e-12)
    assert r_q.field == "Q" and r_q.expr == sp.Rational(37, 97)

    r_sq = snap_scalar_field_ladder((3.0 + math.sqrt(5.0)) / 7.0 + 1e-13, sigma=1e-12)
    assert r_sq.field == "Q(sqrt(d))"
    assert r_sq.expr is not None
    assert sp.simplify(r_sq.expr - (3 + sp.sqrt(5)) / 7) == 0

    r_cy = snap_scalar_field_ladder(math.cos(2.0 * math.pi / 7.0) + 1e-13, sigma=1e-12)
    assert r_cy.field == "Q(zeta_n)"
    assert r_cy.expr == sp.cos(2 * sp.pi / 7)


def test_ign2_9op_full_rank_equivariance_and_a2_diagonal_readouts() -> None:
    """Verify 9 S^n -> S^n ops (rank 9/9) + tr(A^4) & sum(d_v^2) on H^(1)=A^2."""
    torch.manual_seed(0)
    for n in (4, 5):
        m_raw = torch.randn(10, 1, n, n, dtype=torch.float64)
        x = 0.5 * (m_raw + m_raw.transpose(-1, -2))
        ops = IGN2SymmetricLinear.equivariant_basis_ops(x)
        assert len(ops) == 9
        mat = torch.stack([op.reshape(-1) for op in ops], dim=1)
        svals = torch.linalg.svdvals(mat)
        assert int((svals > 1e-10).sum().item()) == 9
        assert float(svals[-1].item()) > 0.5

    # Strict S_n permutation equivariance check
    layer = IGN2SymmetricLinear(c_in=2, c_out=3, use_bias=True).to(dtype=torch.float64)
    n = 5
    a_raw = torch.randn(2, 2, n, n, dtype=torch.float64)
    a_sym = 0.5 * (a_raw + a_raw.transpose(-1, -2))
    perm = torch.tensor([2, 0, 4, 1, 3])
    p_mat = torch.eye(n, dtype=torch.float64)[perm]
    a_perm = p_mat @ a_sym @ p_mat.T
    out_orig_perm = p_mat @ layer(a_sym) @ p_mat.T
    out_perm = layer(a_perm)
    assert torch.allclose(out_orig_perm, out_perm, atol=1e-12)

    # Expressibility of tr(A^4) and sum(d_v^2) on H^(1) = A^2 via op #2 diag(diag(H^(1)))
    adj = torch.tensor(
        [
            [0, 1, 1, 0, 1],
            [1, 0, 1, 1, 0],
            [1, 1, 0, 1, 0],
            [0, 1, 1, 0, 1],
            [1, 0, 0, 1, 0],
        ],
        dtype=torch.float64,
    ).view(1, 1, 5, 5)
    h1 = adj @ adj
    op2_diag_h1 = IGN2SymmetricLinear.equivariant_basis_ops(h1)[1]
    tr_a4 = IGN2SymmetricLinear.invariant_readout(h1 @ h1)[0, 0]
    sum_dv2 = IGN2SymmetricLinear.invariant_readout(op2_diag_h1 * op2_diag_h1)[0, 0]
    assert float(tr_a4.item()) == pytest.approx(90.0, abs=1e-12)
    assert float(sum_dv2.item()) == pytest.approx(40.0, abs=1e-12)


def test_gauge_contraction_fp32_to_fp64_polish_and_ir_roundtrip(tmp_path: Path) -> None:
    """Train bilinear MLP in fp32, check gauge scrambling, polish fp64 -> exact IR."""
    rng = np.random.default_rng(42)
    q_true = np.array(
        [
            [1 / 8, 0.0, 0.0, -1 / 4, 0.0],
            [0.0, 1 / 6, 0.0, 0.0, 0.0],
            [0.0, 0.0, 0.0, 0.0, -1 / 8],
            [-1 / 4, 0.0, 0.0, 0.0, 1 / 6],
            [0.0, 0.0, -1 / 8, 1 / 6, 0.0],
        ],
        dtype=np.float64,
    )

    def _sample(n_samples: int, sizes: list[int]) -> tuple[np.ndarray, np.ndarray]:
        zs, ys = [], []
        for _ in range(n_samples):
            n = int(rng.choice(sizes))
            m = rng.normal(0.0, 0.7, size=(n, n))
            a = 0.5 * (m + m.T)
            a2 = a @ a
            z = np.array([np.trace(a2), np.trace(a2 @ a), np.trace(a2 @ a2), np.trace(a) ** 2, 1.0])
            zs.append(z)
            ys.append(float(z @ q_true @ z))
        return np.array(zs), np.array(ys)

    z_tr, y_tr = _sample(300, [4, 5, 6])
    z_ood, y_ood = _sample(50, [12])

    torch.manual_seed(7)
    mlp = AlgebraicBilinearMLP(d_in=5, d_hidden=12, d_out=1, bias=False)
    opt = torch.optim.AdamW(mlp.parameters(), lr=5e-3, weight_decay=1e-4)
    x_t32 = torch.from_numpy(z_tr).float()
    y_t32 = torch.from_numpy(y_tr).float().unsqueeze(-1)
    for _ in range(1000):
        opt.zero_grad()
        loss = torch.mean((mlp(x_t32) - y_t32) ** 2)
        loss.backward()
        opt.step()

    # Raw W1 weights are gauge-scrambled (cannot be naively snapped to small rationals)
    w1_raw = mlp.w1.weight.detach().numpy().ravel()
    raw_hits = sum(
        abs(float(Fraction(float(v)).limit_denominator(24)) - float(v)) < 1e-4 for v in w1_raw
    )
    assert raw_hits < w1_raw.size // 4

    # Tier-2 CPU FP64 L-BFGS polish with wd=0
    x_t64 = torch.from_numpy(z_tr).double()
    y_t64 = torch.from_numpy(y_tr).double().unsqueeze(-1)
    rep = polish_fp64_lbfgs(mlp, lambda: torch.mean((mlp(x_t64) - y_t64) ** 2), max_iter=800)
    assert rep.final_loss < 1e-24

    q_hat = contract_bilinear_readout(mlp)
    assert float(np.max(np.abs(q_hat - q_true))) < 1e-12

    ir = extract_to_ir(
        target_id="test_trace_quad",
        target_class="matrix_invariant",
        quantified_domain=QuantifiedDomain(
            var="A", type="SymMatrix(n)", trained_n=[4, 5, 6], ood_verified_n=[12]
        ),
        sigma_est=max(rep.sigma_est, 1e-13),
        monomial_basis=["trA2", "trA3", "trA4", "trA_sq", "one"],
        q_matrix_fp64=q_hat,
        polish_report=rep,
    )
    out_file = tmp_path / "trace_ir.json"
    ir.to_json_file(out_file)
    loaded = Neural2LeanIRv1.from_json_file(out_file)
    assert loaded == ir
    assert ir.certificate_payload.Q_rat_expr is not None
    q_rec = np.array(
        [[float(sp.Rational(cell)) for cell in row] for row in ir.certificate_payload.Q_rat_expr]
    )
    assert np.allclose(q_rec, q_true, atol=1e-15)
    ood_err = float(np.max(np.abs(np.einsum("ni,ij,nj->n", z_ood, q_rec, z_ood) - y_ood)))
    assert ood_err < 1e-12


def test_jennrich_vs_overcomplete_lm_cpd_and_taylor_jet() -> None:
    """Verify Jennrich (R <= d), lm_cpd (R > d), and O(1)-conditioned Taylor jet."""
    rng = np.random.default_rng(11)
    d_out, d_in, r_sub = 6, 6, 5
    u_true = rng.normal(size=(d_in, r_sub))
    v_true = rng.normal(size=(d_in, r_sub))
    c_true = rng.normal(size=(d_out, r_sub))
    b_tensor = np.einsum("ar,jr,kr->ajk", c_true, u_true, v_true)

    c_hat, u_hat, v_hat = jennrich_cpd(b_tensor, rank=r_sub, seed=1)
    recon = np.einsum("ar,jr,kr->ajk", c_hat, u_hat, v_hat)
    assert np.linalg.norm(recon - b_tensor) / np.linalg.norm(b_tensor) < 1e-11

    with pytest.raises(ValueError, match="lm_cpd"):
        jennrich_cpd(b_tensor, rank=d_in + 1)

    # Overcomplete Kruskal-unique tensor: d_out=d_in=5, R=6 -> 5+5+5=15 >= 2*6+2=14
    d_ov, r_ov = 5, 6
    u_ov = rng.normal(size=(d_ov, r_ov))
    v_ov = rng.normal(size=(d_ov, r_ov))
    c_ov = rng.normal(size=(d_ov, r_ov))
    b_ov = np.einsum("ar,jr,kr->ajk", c_ov, u_ov, v_ov)
    _, _, _, rel_err = lm_cpd(b_ov, rank=r_ov, max_nfev=600, seed=2)
    assert rel_err < 1e-9

    # Exact Autodiff Taylor Jet on f(x) = 3*x0^2*x1 - (1/2)*x2^3 + (5/4)*x0*x2
    def _poly(x: torch.Tensor) -> torch.Tensor:
        return 3.0 * (x[0] ** 2) * x[1] - 0.5 * (x[2] ** 3) + 1.25 * x[0] * x[2]

    jet = autodiff_taylor_jet(_poly, dim=3, max_degree=3)
    assert jet[(0, 0, 1)] == pytest.approx(3.0, abs=1e-13)
    assert jet[(2, 2, 2)] == pytest.approx(-0.5, abs=1e-13)
    assert jet[(0, 2)] == pytest.approx(1.25, abs=1e-13)
    assert len(jet) == 3


def test_white_box_parametric_factor_recovery_and_ir() -> None:
    """Verify white-box Chebyshev rational extraction on L(s), D(s) under 1e-13 fp64 noise."""
    rng = np.random.default_rng(99)
    s = sp.Symbol("s")
    l_true = sp.Matrix(
        [
            [1, 0, 0],
            [-1 / (1 + s), 1, 0],
            [s / (2 + s), -(1 - s) / (1 + s), 1],
        ]
    )
    d_true = sp.diag(1 + s, (2 - s) / (1 + s), sp.Rational(1, 2) + s)
    q_true = sp.simplify(l_true * d_true * l_true.T)
    l_fn_exact = sp.lambdify(s, l_true, "numpy")
    d_fn_exact = sp.lambdify(s, d_true, "numpy")

    def l_noisy(s_arr: np.ndarray) -> np.ndarray:
        raw = np.array([l_fn_exact(float(sk)) for sk in s_arr], dtype=np.float64)
        return raw + rng.normal(0.0, 1e-13, size=raw.shape)

    def d_noisy(s_arr: np.ndarray) -> np.ndarray:
        raw = np.array([np.diag(d_fn_exact(float(sk))) for sk in s_arr], dtype=np.float64)
        return raw + rng.normal(0.0, 1e-13, size=raw.shape)

    ext = extract_parametric_factors_chebyshev(
        l_noisy, d_noisy, s_interval=(0.1, 0.9), sigma_est=1e-13, max_deg=2
    )
    assert sp.simplify(ext.Q_expr - q_true) == sp.zeros(3, 3)
    assert ext.field == "Q(s)"
    assert ext.min_minkowski_gap > 5.0

    ir = extract_to_ir(
        target_id="scout1_nag_parametric",
        target_class="parametric_pep_sos",
        quantified_domain=QuantifiedDomain(
            var="x",
            type="InnerProductTraj",
            params=[ParamSpec(name="s", interval=("0", "1"))],
        ),
        sigma_est=1e-13,
        parametric_factors=ext,
    )
    assert ir.certificate_payload.kind == "parametric_gram_qs"
    assert ir.certificate_payload.free_params == ["s"]
    assert ir.certificate_payload.cleared_denom_poly is not None


def test_mpmath_guards_and_exact_oracle_polish() -> None:
    """Verify exact_oracle=True enforcement, P <= 40 GN cap, dense GN & O(P) L-BFGS convergence."""
    with pytest.raises(ValueError, match="exact_oracle=True"):
        polish_mpmath_gn(lambda x: x, [1.0], exact_oracle=False)

    with pytest.raises(ValueError, match="P <= 40"):
        polish_mpmath_gn(lambda x: x, [0.1] * 41, exact_oracle=True, method="gn")

    with pytest.raises(ValueError, match="P <= 500"):
        polish_mpmath_gn(lambda x: x, [0.1] * 501, exact_oracle=True, method="auto")

    # Exact oracle: recover sqrt(2) and 3/7 to > 35 digits via dense GN
    def _res_exact(x: list[Any]) -> list[Any]:
        return [x[0] * x[0] - mp.mpf(2), mp.mpf(7) * x[1] - mp.mpf(3)]

    sol, rep = polish_mpmath_gn(_res_exact, [1.414, 0.428], dps=50, max_iter=10, exact_oracle=True)
    assert rep.success
    assert rep.sigma_est < 1e-35
    with mp.workdps(50):
        assert abs(sol[0] - mp.sqrt(2)) < mp.mpf("1e-35")
        assert abs(sol[1] - mp.mpf(3) / mp.mpf(7)) < mp.mpf("1e-35")

    # Verify O(P) L-BFGS path works cleanly for P = 45 > 40
    sol_lb, rep_lb = polish_mpmath_gn(
        lambda x: [xi - mp.mpf("0.5") for xi in x],
        [0.4] * 45,
        dps=30,
        max_iter=5,
        exact_oracle=True,
        method="auto",
    )
    assert "mpmath_lbfgs" in rep_lb.message
    assert rep_lb.final_loss < 1e-20


def test_models_gates_pruning_monitor_and_gpu_smoke() -> None:
    """Smoke-test ABT, EMABN, CertificateHead, Tropical, monitor, SPD prune, and CUDA sm_89."""
    torch.manual_seed(0)
    gate = HardConcreteOperatorGate(4)
    assert gate.forward().shape == (4,)
    assert float(gate.expected_l0().item()) > 0.0

    # SPD causal pruning removes dead zero-weight channels cleanly
    mlp = AlgebraicBilinearMLP(d_in=3, d_hidden=6, d_out=1, bias=False, use_gate=True)
    with torch.no_grad():
        mlp.w_out.weight[:, 2:].zero_()
        assert mlp.gate is not None
        mlp.gate.log_alpha[:2].fill_(6.0)
        mlp.gate.log_alpha[2:].fill_(-3.0)
    mlp.eval()
    x_val = torch.randn(16, 3)
    y_val = mlp(x_val).detach()
    prune_info = spd_causal_prune(mlp, lambda: torch.mean((mlp(x_val) - y_val) ** 2), eps_val=1e-6)
    assert prune_info["pruned_gates"] >= 4
    assert prune_info["pruned_loss"] <= 1e-6

    # GrokkingMonitor SGLD LLC + effective rank
    mon = GrokkingMonitor(val_tol=1e-2, patience=2)
    erank = mon.effective_rank(torch.eye(4))
    assert erank == pytest.approx(4.0, abs=1e-5)
    llc = mon.estimate_llc_sgld(mlp, lambda: torch.mean((mlp(x_val) - y_val) ** 2), sgld_steps=5)
    assert llc >= 0.0
    m1 = mon.update(1, 1e-3, 1e-3, llc, erank)
    m2 = mon.update(2, 1e-3, 1e-3, llc, erank)
    m3 = mon.update(3, 1e-3, 1e-3, llc, erank)
    assert not m1.ready_for_phase2 and not m2.ready_for_phase2 and m3.ready_for_phase2
    assert float(variational_nuclear_wd_loss(mlp, 1e-3).item()) > 0.0

    # ABT (bilinear & sinkhorn), EMABN, CertificateHead, RationalPadeFactorLayer, Tropical
    sink = GumbelSinkhornRouting(n_iters=8, tau=0.5)
    p_soft = sink(torch.randn(2, 4, 4))
    assert torch.allclose(p_soft.sum(dim=-1), torch.ones(2, 4), atol=1e-2)

    abt = AlgebraicBilinearTransformer(d_in=6, d_model=8, d_out=1, n_layers=1, n_heads=2)
    assert abt(torch.randn(4, 6)).shape == (4,)
    assert abt.contract_quadratic_form().shape == (8, 8)

    emabn = EquivariantMatrixBilinearBlock(c_in=2, c_out=3, symmetry="Sn_sym")
    a_batch = torch.randn(4, 2, 5, 5)
    a_batch = 0.5 * (a_batch + a_batch.transpose(-1, -2))
    assert emabn(a_batch).shape == (4, 3, 5, 5)

    pade = RationalPadeFactorLayer(n_out=2, deg_num=2, deg_den=1)
    assert pade(torch.linspace(0.1, 0.9, 5)).shape == (5, 2)

    cert_sos = CertificateHead(d_in=1, mode="parametric_psd_sos", rank=3, matrix_dim=3)
    s_grid = torch.linspace(0.1, 0.9, 5)
    q_out = cert_sos(s_grid, enforce_nonneg_d=True)
    assert q_out.shape == (5, 3, 3)
    assert torch.allclose(q_out, q_out.transpose(-1, -2), atol=1e-6)
    eigs = torch.linalg.eigvalsh(q_out)
    assert float(eigs.min().item()) >= -1e-6

    trop = ExactTropicalLayer(d_in=4, d_out=3, mode="max_plus")
    assert trop(torch.randn(5, 4)).shape == (5, 3)

    # Fast GPU smoke test on RTX 4070 Ti SUPER (if CUDA available)
    if torch.cuda.is_available():
        device = torch.device("cuda")
        abt_gpu = AlgebraicBilinearTransformer(
            d_in=16, d_model=16, d_out=1, n_layers=2, n_heads=4
        ).to(device)
        emabn_gpu = EquivariantMatrixBilinearBlock(c_in=2, c_out=4, symmetry="Sn_sym").to(device)
        xg = torch.randn(8, 16, device=device)
        ag = torch.randn(8, 2, 6, 6, device=device)
        ag = 0.5 * (ag + ag.transpose(-1, -2))
        loss_g = abt_gpu(xg).pow(2).mean() + emabn_gpu(ag).pow(2).mean()
        loss_g.backward()
        assert torch.isfinite(loss_g).item()


def test_binary_mathlang_sexpr_cross_stage_roundtrip() -> None:
    """Verify extract.sympy_to_sexpr emits strictly binary MathLang ASTs compatible with egraph."""
    x, y, z = sp.symbols("x y z")
    cases = [
        x**2 + 2 * x * y + y**2 + z,
        sp.Rational(-1, 4) * x - 3 * y + z**3 - 7,
        sp.Rational(1, 8) * x**2 - sp.Rational(1, 2) * x * y + sp.sqrt(2) * z,
        -x + y / (1 + z),
    ]

    def _assert_binary_ops(node: Any) -> None:
        if isinstance(node, list):
            op = node[0]
            if op in {"+", "-", "*", "/", "pow", "rat", "matmul", "comm"}:
                assert len(node) == 3, f"Operator {op!r} must be strictly binary, got {node}"
            elif op in {"neg", "sq", "tr", "det", "trans", "frob2"}:
                assert len(node) == 2, f"Operator {op!r} must be strictly unary, got {node}"
            for child in node[1:]:
                _assert_binary_ops(child)

    for expr in cases:
        sexpr = sympy_to_sexpr(expr)
        ast = parse_sexpr(sexpr)
        _assert_binary_ops(ast)
        recovered = sexpr_to_sympy(sexpr)
        assert sp.simplify(recovered - expr) == 0
