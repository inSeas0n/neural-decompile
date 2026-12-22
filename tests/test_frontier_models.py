"""CPU-only verification tests for Frontier #1 PEP BMI builders, Heavy-Ball & Silver nets."""

from __future__ import annotations

import math
from fractions import Fraction

import pytest
import sympy as sp
import torch

from neural_decompile.frontier import (
    ConvexSchedulePEPBMI,
    HeavyBallParametricCertificateNet,
    NonConvexPEPBMI,
    StrongConvexPEPBMI,
    VariableStepsizeBMINet,
    discover_and_extract_schedule,
    find_heavy_ball_divergence_witness,
    interpolation_quad_form,
)
from neural_decompile.precision import polish_fp64_lbfgs


def test_interpolation_quad_form_extremals_all_regimes() -> None:
    """Verify exact unified Q_{ij}^{mu, L} symmetry & 0.0 slack on extremal quadratics."""
    torch.manual_seed(0)
    # Basis z = [x_i, x_j, g_i, g_j] in R^4
    eye = torch.eye(4, dtype=torch.float64)
    xi, xj, gi, gj = eye[0], eye[1], eye[2], eye[3]

    for mu, L in ((0.25, 1.0), (0.0, 1.0), (-1.0, 1.0)):
        q_ij = interpolation_quad_form(xi, xj, gi, gj, mu=mu, L=L)
        assert torch.allclose(q_ij, q_ij.T, atol=1e-14)
        # Extremal quadratic f(x) = 0.5 * gamma * x^2 with gamma in {mu, L} must give exact 0 slack
        for gamma in (mu, L):
            x1, x2 = 1.7, -0.9
            f1, f2 = 0.5 * gamma * x1 * x1, 0.5 * gamma * x2 * x2
            z = torch.tensor([x1, x2, gamma * x1, gamma * x2], dtype=torch.float64)
            slack = (f1 - f2) + float((z @ q_ij @ z).item())
            assert slack == pytest.approx(0.0, abs=1e-13)


def test_nonconvex_pep_t1_t2_exact_and_optimal_discovery() -> None:
    """Verify F_{-L, L} T=1,2 exact bounds (5/2, 4) and discovery beating h=1 toward 2/sqrt(3)."""
    pep1 = NonConvexPEPBMI(T=1, L=1.0, use_fstar_descent=True)
    c1_h1, st1 = pep1.verify_primal_sdp_cvxpy([1.0])
    assert st1 == "optimal"
    assert c1_h1 == pytest.approx(2.5, abs=1e-6)

    h_star = 2.0 / math.sqrt(3.0)
    c1_star, _ = pep1.verify_primal_sdp_cvxpy([h_star])
    assert c1_star == pytest.approx(1.0 + 8.0 * math.sqrt(3.0) / 9.0, abs=1e-6)

    pep2 = NonConvexPEPBMI(T=2, L=1.0, use_fstar_descent=True)
    c2_h1, st2 = pep2.verify_primal_sdp_cvxpy([1.0, 1.0])
    assert st2 == "optimal"
    assert c2_h1 == pytest.approx(4.0, abs=1e-6)

    # Fixed-h exact BMI certification + LLL snap for T=1 (h=1 -> C_1 = 5/2) and T=2 (h=[1,1] -> 4)
    res_t1 = discover_and_extract_schedule(
        T=1, problem_class="nonconvex", fixed_h=[1.0], adam_steps=500, lbfgs_iters=300, seed=1
    )
    assert res_t1.bmi_residual < 1e-8
    assert res_t1.f_elim_residual < 1e-8
    assert res_t1.sdp_gap < 1e-4
    assert res_t1.C_T_exact == sp.Rational(5, 2)

    res_t2 = discover_and_extract_schedule(
        T=2, problem_class="nonconvex", fixed_h=[1.0, 1.0], adam_steps=600, lbfgs_iters=350, seed=2
    )
    assert res_t2.bmi_residual < 1e-7
    assert res_t2.f_elim_residual < 1e-7
    assert res_t2.sdp_gap < 1e-4
    assert res_t2.C_T_exact == sp.Integer(4)

    # Unsupervised joint discovery (fixed_h=None): discovers h* > 1 beating C_1(1) = 2.5!
    res_opt = discover_and_extract_schedule(
        T=1,
        problem_class="nonconvex",
        fixed_h=None,
        init_h=[1.1],
        adam_steps=700,
        lbfgs_iters=350,
        rate_weight=5e-3,
        seed=3,
    )
    assert res_opt.bmi_residual < 1e-7
    assert res_opt.sdp_gap < 1e-3
    assert res_opt.C_T_float > 2.535  # Strictly beats constant h=1 (2.500), near 1 + 8*sqrt(3)/9
    assert abs(res_opt.h_float[0] - h_star) < 0.03


def test_convex_silver_t1_t3_and_anytime_bmi() -> None:
    """Verify F_{0, L} T=1 (h=3/2 -> C_1=8), T=3 Silver (11+8*sqrt(2)), and anytime BMI."""
    pep1 = ConvexSchedulePEPBMI(T=1, L=1.0)
    tau1, c1, st1 = pep1.verify_primal_sdp_cvxpy([1.5])
    assert st1 == "optimal"
    assert tau1 == pytest.approx(0.125, abs=1e-6)
    assert c1 == pytest.approx(8.0, abs=1e-5)

    r2 = math.sqrt(2.0)
    silver_h3 = [r2, 1.0 + r2, r2]
    pep3 = ConvexSchedulePEPBMI(T=3, L=1.0)
    _, c3_sdp, st3 = pep3.verify_primal_sdp_cvxpy(silver_h3)
    assert st3 == "optimal"
    assert c3_sdp == pytest.approx(11.0 + 8.0 * r2, abs=1e-5)

    # T=1 exact certification + Q snap
    res1 = discover_and_extract_schedule(
        T=1, problem_class="convex", fixed_h=[1.5], adam_steps=500, lbfgs_iters=300, seed=0
    )
    assert res1.bmi_residual < 1e-8
    assert res1.sdp_gap < 1e-4
    assert res1.C_T_exact == sp.Integer(8)

    # T=3 Silver certification + Q(sqrt(2)) verification
    res3 = discover_and_extract_schedule(
        T=3,
        problem_class="convex",
        fixed_h=silver_h3,
        adam_steps=900,
        lbfgs_iters=450,
        rate_weight=2e-3,
        seed=4,
    )
    assert res3.bmi_residual < 1e-6
    assert res3.f_elim_residual < 1e-6
    assert res3.sdp_gap < 5e-2
    assert res3.C_T_float > 22.25  # Approaches exact 11 + 8*sqrt(2) = 22.3137

    # Anytime multi-horizon + momentum BMI network forward/backward smoke
    net_any = VariableStepsizeBMINet(
        T=3, problem_class="convex", anytime=True, use_momentum=True
    ).to(dtype=torch.float64)
    loss_any, metrics_any = net_any.bmi_loss(rate_weight=1e-2)
    loss_any.backward()
    assert torch.isfinite(loss_any).item()
    assert metrics_any["C_T"] > 0.0


def test_heavy_ball_parametric_certificate_and_lessard_3cycle_cegis() -> None:
    """Verify Heavy-Ball Lyapunov vs Polyak infeasibility + Lessard 3-cycle exact witness."""
    # 1. Independent CVXPY check: conservative HB feasible; Polyak quad-opt infeasible at s=0.2
    for s_val in (0.2, 0.4, 0.6):
        feas, _ = StrongConvexPEPBMI.verify_point_sdp_cvxpy(
            s_val, alpha=1.0, beta=0.2 * (1.0 - s_val), rho_sq=1.0 - 0.5 * s_val * s_val
        )
        assert feas
    feas_polyak, _ = StrongConvexPEPBMI.verify_point_sdp_cvxpy(
        0.2, alpha=4.0 / (1.2**2), beta=(0.8 / 1.2) ** 2, rho_sq=0.999
    )
    assert not feas_polyak

    # 2. Parametric HeavyBallParametricCertificateNet certifies conservative HB on s in [0.25,0.75]
    torch.manual_seed(5)
    hb_net = HeavyBallParametricCertificateNet(
        deg_num=3,
        deg_den=0,
        q_rank=5,
        fixed_schedule=(
            lambda s: torch.ones_like(s),
            lambda s: 0.2 * (1.0 - s),
            lambda s: 1.0 - 0.5 * s * s,
        ),
    ).to(dtype=torch.float64)
    s_grid = torch.linspace(0.25, 0.75, 12, dtype=torch.float64)
    opt = torch.optim.Adam(hb_net.parameters(), lr=2e-2)
    for _ in range(400):
        opt.zero_grad()
        loss, _ = hb_net.bmi_loss(s_grid, rate_weight=0.0, l1_lam_weight=1e-5)
        loss.backward()
        opt.step()

    rep = polish_fp64_lbfgs(
        hb_net,
        lambda: hb_net.bmi_loss(s_grid, rate_weight=0.0, l1_lam_weight=0.0)[0],
        max_iter=1000,
    )
    with torch.no_grad():
        _, m_final = hb_net.bmi_loss(s_grid, rate_weight=0.0, l1_lam_weight=0.0)
    assert rep.final_loss < 1e-6
    assert m_final["max_lmi_err"] < 1e-3
    assert m_final["f_elim_mse"] < 1e-7
    assert m_final["min_p_eig"] > 0.0

    # 3. Lessard-Recht-Packard 3-cycle exact rational CEGIS witness on (mu=1, L=25, a=1/9, b=4/9)
    w_lessard = find_heavy_ball_divergence_witness(
        mu=1, L=25, alpha=Fraction(1, 9), beta=Fraction(4, 9)
    )
    assert w_lessard is not None
    assert w_lessard.kind == "piecewise_quadratic_cycle"
    assert w_lessard.is_exact_cycle
    assert w_lessard.period == 3
    assert set(w_lessard.cycle_points) == {
        Fraction(2592, 1225),
        Fraction(792, 1225),
        Fraction(-2208, 1225),
    }

    # 4. Linear instability witness
    w_lin = find_heavy_ball_divergence_witness(
        mu=1, L=25, alpha=Fraction(1, 5), beta=Fraction(9, 10)
    )
    assert w_lin is not None
    assert w_lin.kind == "linear_instability"
    assert w_lin.spectral_radius_or_growth > 1.0

    # 5. Provably convergent conservative Heavy-Ball produces NO divergence witness
    w_safe = find_heavy_ball_divergence_witness(
        mu=1, L=25, alpha=Fraction(1, 25), beta=Fraction(4, 25)
    )
    assert w_safe is None
