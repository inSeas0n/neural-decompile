"""Frontier #1A: Parametric Heavy-Ball Lyapunov Net & Lessard CEGIS Divergence Finder."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction

import numpy as np
import sympy as sp
import torch
from torch import Tensor, nn

from neural_decompile.extract import (
    ParametricFactorExtraction,
    extract_parametric_factors_chebyshev,
    extract_to_ir,
)
from neural_decompile.frontier.pep_bmi import HeavyBallLMIOutput, StrongConvexPEPBMI
from neural_decompile.ir import Neural2LeanIRv1, ParamSpec, QuantifiedDomain
from neural_decompile.models.emabn import CertificateHead, RationalPadeFactorLayer
from neural_decompile.models.gates import HardConcreteOperatorGate
from neural_decompile.precision import PolishReport, polish_fp64_lbfgs


class _PoleFreeRationalHead(nn.Module):
    """Low-degree rational head P(s) / (1 + q_1^2 s + ...) guaranteed pole-free on s in (0, 1)."""

    def __init__(self, n_out: int, deg_num: int = 2, deg_den: int = 1) -> None:
        super().__init__()
        self.base = RationalPadeFactorLayer(n_out=n_out, deg_num=deg_num, deg_den=deg_den)

    def forward(self, s: Tensor) -> Tensor:
        # Center u = 2s - 1 in (-1, 1) for well-conditioned polynomial/rational L-BFGS polish.
        u_flat = (2.0 * s - 1.0).reshape(-1, 1)
        p_basis = torch.cat([u_flat**k for k in range(self.base.deg_num + 1)], dim=-1)
        num = p_basis @ self.base.num_coeffs.T
        if self.base.deg_den == 0 or self.base.den_coeffs is None:
            return num
        s_flat = s.reshape(-1, 1)
        q_basis = torch.cat([s_flat**k for k in range(1, self.base.deg_den + 1)], dim=-1)
        den = 1.0 + q_basis @ (self.base.den_coeffs * self.base.den_coeffs).T
        return num / den


class HeavyBallParametricCertificateNet(nn.Module):
    """Jointly learns parametric Heavy-Ball schedules and rational Lyapunov SOS certificates.

    Over s = sqrt(mu/L) in (0, 1) (with L = 1, mu = s^2), parameterizes:
      - Schedule (alpha(s), beta(s), rho^2(s)) (learnable or fixed callable)
      - PSD Lyapunov matrix P(s) = L_P(s) diag(D_P(s)) L_P(s)^T in S_+^2 + scalar c_f(s) >= 0
      - Sparse nonnegative interpolation multipliers Lambda(s) in R_+^{12}
      - Low-rank rational SOS slack Q(s) = L_Q(s) diag(D_Q(s)) L_Q(s)^T in S_+^5
    """

    def __init__(
        self,
        deg_num: int = 2,
        deg_den: int = 1,
        q_rank: int = 3,
        use_lam_gates: bool = False,
        fixed_schedule: (
            tuple[
                Callable[[Tensor], Tensor],
                Callable[[Tensor], Tensor],
                Callable[[Tensor], Tensor],
            ]
            | None
        ) = None,
    ) -> None:
        super().__init__()
        self.deg_num = deg_num
        self.deg_den = deg_den
        self.q_rank = q_rank
        self.fixed_schedule = fixed_schedule

        self.sched_head: _PoleFreeRationalHead | None = (
            None if fixed_schedule is not None else _PoleFreeRationalHead(3, deg_num, deg_den)
        )
        if self.sched_head is not None:
            with torch.no_grad():
                # Initialize near a provably convergent conservative Heavy-Ball region
                self.sched_head.base.num_coeffs.zero_()
                self.sched_head.base.num_coeffs[0, 0] = 1.0  # alpha ~ 1.0
                self.sched_head.base.num_coeffs[1, 0] = 0.2  # beta ~ 0.2*(1-s)
                self.sched_head.base.num_coeffs[1, 1] = -0.2
                self.sched_head.base.num_coeffs[2, 0] = 0.0  # logit for rho^2 ~ 1 - 0.5*s^2

        # Pivot-free low-rank rational PSD Gram factors P(s) = U_P(s) U_P(s)^T in S_+^2
        # and Q(s) = U_Q(s) U_Q(s)^T in S_+^5 (zero boundary-diagonal LDL^T singularities)
        self.p_u_head = _PoleFreeRationalHead(2 * 2, deg_num=deg_num, deg_den=deg_den)
        with torch.no_grad():
            self.p_u_head.base.num_coeffs.zero_()
            self.p_u_head.base.num_coeffs[0, 0] = 0.5
            self.p_u_head.base.num_coeffs[3, 0] = 0.5
        self.cf_head = _PoleFreeRationalHead(1, deg_num=deg_num, deg_den=deg_den)
        with torch.no_grad():
            self.cf_head.base.num_coeffs.zero_()
            self.cf_head.base.num_coeffs[0, 0] = 0.7

        # 12 nonnegative rational multipliers Lambda(s) = raw(s)^2
        self.lam_head = _PoleFreeRationalHead(
            StrongConvexPEPBMI.NUM_PAIRS, deg_num=deg_num, deg_den=deg_den
        )
        self.lam_gate = (
            HardConcreteOperatorGate(StrongConvexPEPBMI.NUM_PAIRS) if use_lam_gates else None
        )

        # Low-rank rational SOS slack Q(s) = U_Q(s) U_Q(s)^T in S_+^5
        self.q_u_head = _PoleFreeRationalHead(
            StrongConvexPEPBMI.BASIS_DIM * q_rank, deg_num=deg_num, deg_den=deg_den
        )
        # Optional CertificateHead alias kept for compatibility with external callers
        self.q_head: CertificateHead | None = None

    def eval_schedule(self, s: Tensor) -> tuple[Tensor, Tensor, Tensor]:
        """Return `(alpha(s), beta(s), rho_sq(s))` tensors of shape (B,)."""
        if self.fixed_schedule is not None:
            a_fn, b_fn, r_fn = self.fixed_schedule
            return a_fn(s), b_fn(s), r_fn(s)
        assert self.sched_head is not None
        raw = self.sched_head(s)
        alpha = torch.nn.functional.softplus(raw[:, 0]) + 1e-3
        beta = torch.sigmoid(raw[:, 1]) * 0.95
        rho_sq = 1.0 - (1.0 - torch.sigmoid(raw[:, 2])) * (s * s + 0.5 * s)
        return alpha, beta, rho_sq.clamp(1e-4, 0.9999)

    def eval_U_Q(self, s: Tensor) -> Tensor:
        """Direct white-box access to low-degree rational Gram factor U_Q(s) of shape (B, 5, r).

        Divides by sqrt(1 - s^2) so Q(s) = U_Q(s) U_Q(s)^T matches the exact 1/(1 - s^2)
        pole structure of F_{mu, L} interpolation matrices with zero approximation floor.
        """
        bsz = s.reshape(-1).shape[0]
        raw_u = self.q_u_head(s).view(bsz, StrongConvexPEPBMI.BASIS_DIM, self.q_rank)
        scale = torch.rsqrt((1.0 - s * s).clamp(min=1e-6)).view(bsz, 1, 1)
        return raw_u * scale

    def eval_certificate_components(
        self, s: Tensor
    ) -> tuple[Tensor, Tensor, Tensor, Tensor, Tensor, Tensor, Tensor]:
        """Return `(alpha, beta, rho_sq, P(s), c_f(s), lam(s), Q(s))`."""
        bsz = s.reshape(-1).shape[0]
        alpha, beta, rho_sq = self.eval_schedule(s)
        u_p = self.p_u_head(s).view(bsz, 2, 2)
        p_mat = torch.einsum("bir,bjr->bij", u_p, u_p)
        cf_raw = self.cf_head(s).squeeze(-1)
        c_f = cf_raw * cf_raw
        lam_raw = self.lam_head(s)
        lam = lam_raw * lam_raw
        if self.lam_gate is not None:
            lam = lam * self.lam_gate().unsqueeze(0)
        u_q = self.eval_U_Q(s)
        q_mat = torch.einsum("bir,bjr->bij", u_q, u_q)
        return alpha, beta, rho_sq, p_mat, c_f, lam, q_mat

    def forward(self, s: Tensor) -> tuple[HeavyBallLMIOutput, Tensor, Tensor]:
        """Evaluate Heavy-Ball LMI and return `(lmi_out, P(s), Q(s))`."""
        alpha, beta, rho_sq, p_mat, c_f, lam, q_mat = self.eval_certificate_components(s)
        lmi_out = StrongConvexPEPBMI.build_lmi(
            s=s, alpha=alpha, beta=beta, rho_sq=rho_sq, P_mat=p_mat, c_f=c_f, lam=lam
        )
        return lmi_out, p_mat, q_mat

    def bmi_loss(
        self,
        s: Tensor,
        rate_weight: float = 0.0,
        l1_lam_weight: float = 1e-5,
        coercivity_floor: float = 0.02,
    ) -> tuple[Tensor, dict[str, float]]:
        """Differentiable BMI residual + f-elimination + Lyapunov coercivity + sparsity loss."""
        alpha, beta, rho_sq, p_mat, c_f, lam, q_mat = self.eval_certificate_components(s)
        lmi_out = StrongConvexPEPBMI.build_lmi(
            s=s, alpha=alpha, beta=beta, rho_sq=rho_sq, P_mat=p_mat, c_f=c_f, lam=lam
        )
        lmi_mse = torch.mean(torch.sum((lmi_out.M_lmi - q_mat) ** 2, dim=(-2, -1)))
        f_elim_mse = torch.mean(torch.sum(lmi_out.f_elim_err**2, dim=-1))

        # Normalize scale so P = 0, c_f = 0 trivial zero solution is strictly excluded
        p_trace = p_mat[:, 0, 0] + p_mat[:, 1, 1]
        norm_pen = torch.mean((c_f + p_trace - 1.0) ** 2)
        p_min_eig = torch.linalg.eigvalsh(p_mat)[:, 0]
        coerc_pen = torch.mean(torch.relu(coercivity_floor - p_min_eig) ** 2)

        lam_l1 = torch.mean(lam)
        loss = (
            lmi_mse
            + 5.0 * f_elim_mse
            + 0.5 * norm_pen
            + 2.0 * coerc_pen
            + l1_lam_weight * lam_l1
            + rate_weight * torch.mean(rho_sq)
        )
        metrics = {
            "loss": float(loss.detach().item()),
            "lmi_mse": float(lmi_mse.detach().item()),
            "f_elim_mse": float(f_elim_mse.detach().item()),
            "max_lmi_err": float((lmi_out.M_lmi - q_mat).abs().max().detach().item()),
            "min_p_eig": float(p_min_eig.min().detach().item()),
            "mean_rho_sq": float(rho_sq.mean().detach().item()),
        }
        return loss, metrics

    def polish_and_extract_q(
        self,
        s_grid: Tensor,
        s_interval: tuple[float, float],
        max_iter: int = 300,
        target_id: str = "frontier1_heavy_ball",
    ) -> tuple[PolishReport, ParametricFactorExtraction | None, Neural2LeanIRv1 | None]:
        """Run CPU FP64 L-BFGS polish and white-box Chebyshev factor extraction on Q(s)."""
        s64 = s_grid.detach().to(device="cpu", dtype=torch.float64)
        rep = polish_fp64_lbfgs(
            self,
            lambda: self.bmi_loss(s64, rate_weight=0.0, l1_lam_weight=0.0, coercivity_floor=0.02)[
                0
            ],
            max_iter=max_iter,
        )

        def _l_fn(s_arr: np.ndarray) -> np.ndarray:
            with torch.no_grad():
                st = torch.from_numpy(s_arr).to(dtype=torch.float64)
                return (
                    self.q_u_head(st)
                    .view(len(s_arr), StrongConvexPEPBMI.BASIS_DIM, self.q_rank)
                    .cpu()
                    .numpy()
                )

        def _d_fn(s_arr: np.ndarray) -> np.ndarray:
            inv_denom = 1.0 / (1.0 - s_arr * s_arr)
            return np.repeat(inv_denom[:, None], self.q_rank, axis=1)

        try:
            ext = extract_parametric_factors_chebyshev(
                _l_fn,
                _d_fn,
                s_interval=s_interval,
                sigma_est=max(rep.sigma_est, 1e-12),
                max_deg=max(self.deg_num, self.deg_den) * 2,
            )
            ir = extract_to_ir(
                target_id=target_id,
                target_class="parametric_pep_sos",
                quantified_domain=QuantifiedDomain(
                    var="z",
                    type="HeavyBallTraj",
                    params=[
                        ParamSpec(
                            name="s",
                            interval=(str(s_interval[0]), str(s_interval[1])),
                        )
                    ],
                ),
                sigma_est=rep.sigma_est,
                parametric_factors=ext,
                polish_report=rep,
            )
            return rep, ext, ir
        except ValueError:
            return rep, None, None


@dataclass(frozen=True)
class PiecewiseQuadraticWitness:
    """Exact 1D piecewise-quadratic F_{mu, L} counterexample refuting Heavy-Ball convergence."""

    kind: str  # "linear_instability" | "piecewise_quadratic_cycle" | "piecewise_quadratic_diverge"
    mu: Fraction
    L: Fraction
    alpha: Fraction
    beta: Fraction
    breakpoints: tuple[Fraction, ...]
    slopes: tuple[Fraction, ...]
    intercepts: tuple[Fraction, ...]
    cycle_points: tuple[Fraction, ...]
    period: int
    is_exact_cycle: bool
    spectral_radius_or_growth: float


def _to_fraction(val: float | int | Fraction) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val)
    return Fraction(val).limit_denominator(10_000)


def _eval_pwq_grad(x: float, mu: float, L: float, b1: float, b2: float) -> tuple[float, int]:
    """Evaluate Lessard 3-segment F_{mu, L} gradient and return `(grad_val, segment_id)`."""
    if x < b1:
        return L * x, 0
    if x < b2:
        return mu * x + (L - mu) * b1, 1
    return L * x - (L - mu) * (b2 - b1), 2


def _eval_pwq_grad_exact(
    x: Fraction, mu: Fraction, L: Fraction, b1: Fraction, b2: Fraction
) -> tuple[Fraction, int]:
    if x < b1:
        return L * x, 0
    if x < b2:
        return mu * x + (L - mu) * b1, 1
    return L * x - (L - mu) * (b2 - b1), 2


def _solve_exact_rational_cycle(
    sig: Sequence[int],
    mu: Fraction,
    L: Fraction,
    alpha: Fraction,
    beta: Fraction,
    b1: Fraction,
    b2: Fraction,
) -> tuple[Fraction, ...] | None:
    """Solve exact p x p linear recurrence over QQ for segment signature `sig` & verify segments."""
    p = len(sig)
    xs = [sp.Symbol(f"x_{t}") for t in range(p)]
    mu_q = sp.Rational(mu.numerator, mu.denominator)
    l_q = sp.Rational(L.numerator, L.denominator)
    a_q = sp.Rational(alpha.numerator, alpha.denominator)
    b_q = sp.Rational(beta.numerator, beta.denominator)
    b1_q = sp.Rational(b1.numerator, b1.denominator)
    b2_q = sp.Rational(b2.numerator, b2.denominator)

    eqs: list[sp.Expr] = []
    for t in range(p):
        seg = sig[t]
        if seg == 0:
            g_t = l_q * xs[t]
        elif seg == 1:
            g_t = mu_q * xs[t] + (l_q - mu_q) * b1_q
        else:
            g_t = l_q * xs[t] - (l_q - mu_q) * (b2_q - b1_q)
        x_next = xs[(t + 1) % p]
        x_prev = xs[(t - 1) % p]
        eqs.append(x_next - (xs[t] - a_q * g_t + b_q * (xs[t] - x_prev)))

    sol_set = sp.linsolve(eqs, xs)
    if not sol_set:
        return None
    sol_tuple = next(iter(sol_set))
    if any(not expr.is_rational for expr in sol_tuple):
        return None

    pts = tuple(Fraction(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in sol_tuple)
    if all(pt == 0 for pt in pts):
        return None
    # Verify EVERY cycle iterate strictly lies in its assigned segment and satisfies recurrence!
    for t in range(p):
        g_val, actual_seg = _eval_pwq_grad_exact(pts[t], mu, L, b1, b2)
        if actual_seg != sig[t]:
            return None
        lhs = pts[(t + 1) % p]
        rhs = pts[t] - alpha * g_val + beta * (pts[t] - pts[(t - 1) % p])
        if lhs != rhs:
            return None
    return pts


def find_heavy_ball_divergence_witness(
    mu: float | int | Fraction,
    L: float | int | Fraction,
    alpha: float | int | Fraction,
    beta: float | int | Fraction,
    breakpoint_pairs: Sequence[tuple[Fraction, Fraction]] = (
        (Fraction(1), Fraction(2)),
        (Fraction(1), Fraction(3, 2)),
        (Fraction(1), Fraction(3)),
        (Fraction(1, 2), Fraction(2)),
    ),
    max_steps: int = 800,
) -> PiecewiseQuadraticWitness | None:
    """1D piecewise-quadratic CEGIS counterexample finder for Heavy-Ball divergence / limit cycles.

    Checks (1) linear quadratic spectral instability on f(x) = (mu/2)x^2 or (L/2)x^2, and
    (2) Lessard-Recht-Packard 3-segment F_{mu, L} piecewise-quadratic periodic orbits,
    upgrading detected limit cycles to exact verified rational Fraction witnesses for Lean 4.
    """
    mu_q, l_q = _to_fraction(mu), _to_fraction(L)
    a_q, b_q = _to_fraction(alpha), _to_fraction(beta)
    if not (0 < mu_q < l_q):
        raise ValueError(f"Expected 0 < mu < L, got mu={mu_q}, L={l_q}")
    mu_f, l_f, a_f, b_f = float(mu_q), float(l_q), float(a_q), float(b_q)

    # 1. Check linear quadratic spectral radius at endpoints gamma in {mu, L}
    for gamma_q, gamma_f in ((mu_q, mu_f), (l_q, l_f)):
        comp = np.array([[1.0 + b_f - a_f * gamma_f, -b_f], [1.0, 0.0]], dtype=np.float64)
        spec_rad = float(np.max(np.abs(np.linalg.eigvals(comp))))
        if spec_rad >= 1.0 - 1e-12:
            return PiecewiseQuadraticWitness(
                kind="linear_instability",
                mu=mu_q,
                L=l_q,
                alpha=a_q,
                beta=b_q,
                breakpoints=(),
                slopes=(gamma_q,),
                intercepts=(Fraction(0),),
                cycle_points=(Fraction(1),),
                period=1,
                is_exact_cycle=False,
                spectral_radius_or_growth=spec_rad,
            )

    # 2. Search Lessard 3-segment piecewise-quadratic F_{mu, L} functions for cycles/divergence
    for b1_q, b2_q in breakpoint_pairs:
        b1_f, b2_f = float(b1_q), float(b2_q)
        slopes = (l_q, mu_q, l_q)
        intercepts = (Fraction(0), (l_q - mu_q) * b1_q, -(l_q - mu_q) * (b2_q - b1_q))

        for x_init in (b2_f + 1.3, b2_f + 0.5, 2.5 * b2_f, -b1_f):
            x_prev, x_curr = x_init, x_init
            hist: list[float] = []
            segs: list[int] = []
            diverged = False
            for _ in range(max_steps):
                g_val, seg = _eval_pwq_grad(x_curr, mu_f, l_f, b1_f, b2_f)
                hist.append(x_curr)
                segs.append(seg)
                x_next = x_curr - a_f * g_val + b_f * (x_curr - x_prev)
                if not np.isfinite(x_next) or abs(x_next) > 1e6:
                    diverged = True
                    break
                x_prev, x_curr = x_curr, x_next

            if diverged:
                return PiecewiseQuadraticWitness(
                    kind="piecewise_quadratic_diverge",
                    mu=mu_q,
                    L=l_q,
                    alpha=a_q,
                    beta=b_q,
                    breakpoints=(b1_q, b2_q),
                    slopes=slopes,
                    intercepts=intercepts,
                    cycle_points=(),
                    period=0,
                    is_exact_cycle=False,
                    spectral_radius_or_growth=float("inf"),
                )

            # Check tail for non-decaying periodic orbit of period p in 2..6
            tail = hist[-40:]
            if max(abs(v) for v in tail) < 1e-3:
                continue
            for period in range(2, 7):
                if all(abs(tail[-1 - k] - tail[-1 - k - period]) < 1e-4 for k in range(period)):
                    sig = segs[-period:]
                    exact_pts = _solve_exact_rational_cycle(sig, mu_q, l_q, a_q, b_q, b1_q, b2_q)
                    if exact_pts is not None:
                        return PiecewiseQuadraticWitness(
                            kind="piecewise_quadratic_cycle",
                            mu=mu_q,
                            L=l_q,
                            alpha=a_q,
                            beta=b_q,
                            breakpoints=(b1_q, b2_q),
                            slopes=slopes,
                            intercepts=intercepts,
                            cycle_points=exact_pts,
                            period=period,
                            is_exact_cycle=True,
                            spectral_radius_or_growth=1.0,
                        )
    return None
