"""Differentiable Gram-matrix Performance Estimation Problem (PEP) BMI builders.

Implements exact necessary & sufficient interpolation quadratic forms for:
  1. F_{mu, L}  (L-smooth, mu-strongly convex; Taylor-Hendrickx-Glineur 2017)
  2. F_{0, L}   (L-smooth convex; variable-stepsize & anytime multi-horizon schedules)
  3. F_{-L, L}  (L-smooth non-convex / hypoconvex; Rotaru-Glineur-Patrinos 2024)
Plus independent CVXPY/CLARABEL primal SDP cross-verifiers.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass

import cvxpy as cp
import numpy as np
import torch
from torch import Tensor


def sym_outer(u: Tensor, v: Tensor) -> Tensor:
    """Symmetric outer product 0.5 * (u v^T + v u^T) supporting arbitrary leading batch dims."""
    return 0.5 * (u.unsqueeze(-1) * v.unsqueeze(-2) + v.unsqueeze(-1) * u.unsqueeze(-2))


def interpolation_quad_form(
    xi: Tensor,
    xj: Tensor,
    gi: Tensor,
    gj: Tensor,
    mu: Tensor | float,
    L: Tensor | float = 1.0,
) -> Tensor:
    """Exact unified F_{mu, L} interpolation quadratic form Q_{ij} for all -inf < mu < L.

    Satisfies S_{ij}^{mu, L} = (f_i - f_j) + z^T Q_{ij} z >= 0, covering:
      - mu > 0 : L-smooth mu-strongly convex (Taylor-Hendrickx-Glineur 2017)
      - mu = 0 : L-smooth convex cocoercivity
      - mu = -L: L-smooth non-convex hypoconvex (Rotaru-Glineur-Patrinos 2024)
    """
    dx = xi - xj
    dg = gi - gj
    mu_t = torch.as_tensor(mu, dtype=xi.dtype, device=xi.device)
    l_t = torch.as_tensor(L, dtype=xi.dtype, device=xi.device)
    denom = l_t - mu_t
    # Reshape scalar/batch mu, L to broadcast over (..., dim, dim)
    while denom.ndim < xi.ndim + 1:
        denom = denom.unsqueeze(-1)
        mu_t = mu_t.unsqueeze(-1)
        l_t = l_t.unsqueeze(-1)

    q_ij = (
        -sym_outer(gj, dx)
        - (0.5 / denom) * sym_outer(dg, dg)
        + (mu_t / denom) * sym_outer(dg, dx)
        - (0.5 * mu_t * l_t / denom) * sym_outer(dx, dx)
    )
    return 0.5 * (q_ij + q_ij.transpose(-1, -2))


def _np_sym_outer(u: np.ndarray, v: np.ndarray) -> np.ndarray:
    return 0.5 * (np.outer(u, v) + np.outer(v, u))


@dataclass(frozen=True)
class HeavyBallLMIOutput:
    """Differentiable 1-step Heavy-Ball Lyapunov LMI residual bundle."""

    M_lmi: Tensor  # (B, 5, 5) symmetric LMI slack matrix; valid certificate iff M_lmi >= 0
    f_elim_err: Tensor  # (B, 3) function-value elimination residuals for [f_k, f_{k-1}, f_{k+1}]
    pair_indices: tuple[tuple[int, int], ...]


class StrongConvexPEPBMI:
    """1-step Lyapunov PEP LMI builder for 2-step momentum methods on F_{mu, L} (L = 1, mu = s^2).

    Method dynamics: x_{k+1} = x_k - alpha * g_k + beta * (x_k - x_{k-1}).
    State basis: z = [x_k, x_{k-1}, g_k, g_{k-1}, g_{k+1}] in R^5 (with x* = 0, g* = 0, f* = 0).
    Points: 0 = x_k, 1 = x_{k-1}, 2 = x_{k+1}, 3 = x*.
    Lyapunov: V_k = c_f * (f_k - f*) + [x_k, x_{k-1}]^T P [x_k, x_{k-1}].
    """

    NUM_POINTS: int = 4
    BASIS_DIM: int = 5
    PAIRS: tuple[tuple[int, int], ...] = tuple((i, j) for i in range(4) for j in range(4) if i != j)
    NUM_PAIRS: int = 12

    @classmethod
    def build_lmi(
        cls,
        s: Tensor,
        alpha: Tensor,
        beta: Tensor,
        rho_sq: Tensor,
        P_mat: Tensor,
        c_f: Tensor,
        lam: Tensor,
        L: float = 1.0,
    ) -> HeavyBallLMIOutput:
        """Assemble exact differentiable Heavy-Ball Lyapunov LMI M(s) and f-value elimination."""
        bsz = s.shape[0]
        dtype, device = s.dtype, s.device
        mu = (s * s) * L
        zeros = torch.zeros_like(s)
        ones = torch.ones_like(s)

        # Point vectors X[p] and G[p] in R^5 basis [x_k, x_{k-1}, g_k, g_{k-1}, g_{k+1}]
        x_k = torch.stack([ones, zeros, zeros, zeros, zeros], dim=-1)
        x_km1 = torch.stack([zeros, ones, zeros, zeros, zeros], dim=-1)
        x_kp1 = torch.stack([1.0 + beta, -beta, -alpha, zeros, zeros], dim=-1)
        x_star = torch.zeros((bsz, cls.BASIS_DIM), dtype=dtype, device=device)

        g_k = torch.stack([zeros, zeros, ones, zeros, zeros], dim=-1)
        g_km1 = torch.stack([zeros, zeros, zeros, ones, zeros], dim=-1)
        g_kp1 = torch.stack([zeros, zeros, zeros, zeros, ones], dim=-1)
        g_star = torch.zeros((bsz, cls.BASIS_DIM), dtype=dtype, device=device)

        pts_x = [x_k, x_km1, x_kp1, x_star]
        pts_g = [g_k, g_km1, g_kp1, g_star]

        t_curr = torch.stack([x_k, x_km1], dim=1)  # (B, 2, 5)
        t_next = torch.stack([x_kp1, x_k], dim=1)  # (B, 2, 5)
        v_curr_q = torch.einsum("bij,bjk,bkl->bil", t_curr.transpose(1, 2), P_mat, t_curr)
        v_next_q = torch.einsum("bij,bjk,bkl->bil", t_next.transpose(1, 2), P_mat, t_next)

        r2 = rho_sq.view(bsz, 1, 1)
        m_mat = -(v_next_q - r2 * v_curr_q)

        # Function-value elimination for [f_k (0), f_{k-1} (1), f_{k+1} (2)]:
        # -(c_f * f_{k+1} - rho_sq * c_f * f_k) - sum_{i,j} lam_{ij} (f_i - f_j) == 0
        f_coeff = torch.stack([rho_sq * c_f, zeros, -c_f], dim=-1)  # (B, 3)

        for idx, (i, j) in enumerate(cls.PAIRS):
            q_ij = interpolation_quad_form(pts_x[i], pts_x[j], pts_g[i], pts_g[j], mu=mu, L=L)
            lam_ij = lam[:, idx]
            m_mat = m_mat - lam_ij.view(bsz, 1, 1) * q_ij
            if i < 3:
                f_coeff = f_coeff.clone()
                f_coeff[:, i] = f_coeff[:, i] - lam_ij
            if j < 3:
                f_coeff = f_coeff.clone()
                f_coeff[:, j] = f_coeff[:, j] + lam_ij

        m_mat = 0.5 * (m_mat + m_mat.transpose(-1, -2))
        return HeavyBallLMIOutput(M_lmi=m_mat, f_elim_err=f_coeff, pair_indices=cls.PAIRS)

    @classmethod
    def verify_point_sdp_cvxpy(
        cls,
        s_val: float,
        alpha: float,
        beta: float,
        rho_sq: float,
        L: float = 1.0,
    ) -> tuple[bool, str]:
        """Independent CVXPY/CLARABEL feasibility check for a single (s, alpha, beta, rho^2)."""
        mu = (s_val * s_val) * L
        dim = cls.BASIS_DIM
        x_pts = np.zeros((4, dim), dtype=np.float64)
        x_pts[0, 0] = 1.0
        x_pts[1, 1] = 1.0
        x_pts[2] = [1.0 + beta, -beta, -alpha, 0.0, 0.0]
        g_pts = np.zeros((4, dim), dtype=np.float64)
        g_pts[0, 2] = 1.0
        g_pts[1, 3] = 1.0
        g_pts[2, 4] = 1.0

        f_rows = np.zeros((3, cls.NUM_PAIRS), dtype=np.float64)
        q_list: list[np.ndarray] = []
        denom = L - mu
        for idx, (i, j) in enumerate(cls.PAIRS):
            dx = x_pts[i] - x_pts[j]
            dg = g_pts[i] - g_pts[j]
            q_ij = (
                -_np_sym_outer(g_pts[j], dx)
                - (0.5 / denom) * _np_sym_outer(dg, dg)
                + (mu / denom) * _np_sym_outer(dg, dx)
                - (0.5 * mu * L / denom) * _np_sym_outer(dx, dx)
            )
            q_list.append(q_ij)
            if i < 3:
                f_rows[i, idx] += 1.0
            if j < 3:
                f_rows[j, idx] -= 1.0

        p_var = cp.Variable((2, 2), symmetric=True)
        cf_var = cp.Variable(nonneg=True)
        lam_var = cp.Variable(cls.NUM_PAIRS, nonneg=True)

        t_curr = np.vstack([x_pts[0], x_pts[1]])
        t_next = np.vstack([x_pts[2], x_pts[0]])
        m_expr = -(t_next.T @ p_var @ t_next - rho_sq * (t_curr.T @ p_var @ t_curr))
        for idx, q_ij in enumerate(q_list):
            m_expr = m_expr - lam_var[idx] * q_ij

        f_target = np.array([rho_sq, 0.0, -1.0], dtype=np.float64) * cf_var
        constraints = [
            p_var >> 0.01 * np.eye(2),
            cf_var + cp.trace(p_var) == 1.0,
            m_expr >> 0,
            f_target - f_rows @ lam_var == 0,
        ]
        prob = cp.Problem(cp.Minimize(0), constraints)
        prob.solve(solver=cp.CLARABEL)
        feasible = prob.status in {cp.OPTIMAL, cp.OPTIMAL_INACCURATE}
        return feasible, str(prob.status)


@dataclass(frozen=True)
class ScheduleBMIOutput:
    """Dual PEP BMI residual bundle for convex or non-convex T-step schedules."""

    M_dual: Tensor  # (dim, dim) symmetric matrix certifying SOS when M_dual == Q >= 0
    f_elim_err: Tensor  # (T+1,) function-value elimination residuals (0 for exact cancellation)
    pair_indices: tuple[tuple[int, int], ...]


class ConvexSchedulePEPBMI:
    """Exact differentiable PEP BMI for L-smooth convex F_{0, L} T-step variable-stepsize schedules.

    Basis: z = [x_0 - x*, g_0, g_1, ..., g_T] in R^{T+2} (x* = 0, g* = 0, f* = 0).
    Dynamics: x_{k+1} = x_k - h_k g_k + beta_k (x_k - x_{k-1}) (with beta_0 = 0).
    Bound: f(x_K) - f* <= (L / C_K) ||x_0 - x*||^2 (last-iterate K = T, or anytime K in 1..T).
    """

    def __init__(self, T: int, L: float = 1.0) -> None:
        if T <= 0:
            raise ValueError("T must be >= 1")
        self.T = int(T)
        self.L = float(L)
        self.basis_dim = T + 2
        self.num_points = T + 2  # indices 0..T are iterates, index T+1 is x*
        self.pairs: tuple[tuple[int, int], ...] = tuple(
            (i, j) for i in range(self.num_points) for j in range(self.num_points) if i != j
        )

    def trajectory_vectors(
        self, h: Tensor, beta: Tensor | None = None
    ) -> tuple[list[Tensor], list[Tensor]]:
        """Build exact iterate X[0..T+1] and gradient G[0..T+1] basis vectors in R^{T+2}."""
        dtype, device = h.dtype, h.device
        dim = self.basis_dim
        eye = torch.eye(dim, dtype=dtype, device=device)
        x_list: list[Tensor] = [eye[0]]
        for k in range(self.T):
            x_prev = x_list[k - 1] if k >= 1 else x_list[0]
            mom = (beta[k] * (x_list[k] - x_prev)) if (beta is not None and k >= 1) else 0.0
            x_next = x_list[k] - h[k] * eye[k + 1] + mom
            x_list.append(x_next)
        x_list.append(torch.zeros(dim, dtype=dtype, device=device))  # x* = 0

        g_list: list[Tensor] = [eye[k + 1] for k in range(self.T + 1)]
        g_list.append(torch.zeros(dim, dtype=dtype, device=device))  # g* = 0
        return x_list, g_list

    def build_dual_bmi(
        self,
        h: Tensor,
        tau: Tensor,
        lam: Tensor,
        beta: Tensor | None = None,
        target_step: int | None = None,
    ) -> ScheduleBMIOutput:
        """Assemble dual SOS matrix M_dual and f-elimination for f(x_K) - f* <= tau ||x_0 - x*||^2.

        Here `tau = L / C_K` (so smaller `tau` / larger `C_K` is a tighter convergence rate).
        """
        k_target = self.T if target_step is None else int(target_step)
        if not (1 <= k_target <= self.T):
            raise ValueError(f"target_step must lie in 1..{self.T}, got {k_target}")
        if lam.shape != (len(self.pairs),):
            raise ValueError(f"Expected lam shape {(len(self.pairs),)}, got {tuple(lam.shape)}")

        x_list, g_list = self.trajectory_vectors(h, beta=beta)
        dtype, device = h.dtype, h.device
        e0 = torch.eye(self.basis_dim, dtype=dtype, device=device)[0]
        m_mat = tau * sym_outer(e0, e0)

        # Target f-coefficients on [f_0, ..., f_T]: -(f_{k_target} - f*) - sum lam_{ij}(f_i - f_j)
        f_coeff = torch.zeros(self.T + 1, dtype=dtype, device=device)
        f_coeff[k_target] = -1.0

        for idx, (i, j) in enumerate(self.pairs):
            q_ij = interpolation_quad_form(
                x_list[i], x_list[j], g_list[i], g_list[j], mu=0.0, L=self.L
            )
            lam_ij = lam[idx]
            m_mat = m_mat - lam_ij * q_ij
            if i <= self.T:
                f_coeff[i] = f_coeff[i] - lam_ij
            if j <= self.T:
                f_coeff[j] = f_coeff[j] + lam_ij

        m_mat = 0.5 * (m_mat + m_mat.T)
        return ScheduleBMIOutput(M_dual=m_mat, f_elim_err=f_coeff, pair_indices=self.pairs)

    def build_anytime_bmi(
        self,
        h: Tensor,
        taus: Tensor,
        lams: Tensor,
        beta: Tensor | None = None,
    ) -> list[ScheduleBMIOutput]:
        """Build anytime multi-horizon dual BMIs simultaneously for every horizon K = 1..T."""
        if taus.shape != (self.T,) or lams.shape != (self.T, len(self.pairs)):
            raise ValueError("taus must have shape (T,) and lams shape (T, num_pairs)")
        return [
            self.build_dual_bmi(h, taus[k - 1], lams[k - 1], beta=beta, target_step=k)
            for k in range(1, self.T + 1)
        ]

    def verify_primal_sdp_cvxpy(
        self,
        h: Sequence[float],
        beta: Sequence[float] | None = None,
        target_step: int | None = None,
    ) -> tuple[float, float, str]:
        """Solve exact primal PEP SDP via CVXPY/CLARABEL returning `(tau_sdp, C_T_sdp, status)`."""
        k_target = self.T if target_step is None else int(target_step)
        dim = self.basis_dim
        g_var = cp.Variable((dim, dim), symmetric=True)
        f_var = cp.Variable(self.T + 1)

        x_np = np.zeros((self.num_points, dim), dtype=np.float64)
        x_np[0, 0] = 1.0
        for k in range(self.T):
            x_prev = x_np[k - 1] if k >= 1 else x_np[0]
            mom = (float(beta[k]) * (x_np[k] - x_prev)) if (beta is not None and k >= 1) else 0.0
            x_np[k + 1] = x_np[k] + mom
            x_np[k + 1, k + 1] -= float(h[k])
        g_np = np.zeros((self.num_points, dim), dtype=np.float64)
        for k in range(self.T + 1):
            g_np[k, k + 1] = 1.0

        constraints = [g_var >> 0, g_var[0, 0] <= 1.0]
        for i, j in self.pairs:
            fi = f_var[i] if i <= self.T else 0.0
            fj = f_var[j] if j <= self.T else 0.0
            dx = x_np[i] - x_np[j]
            dg = g_np[i] - g_np[j]
            q_ij = -_np_sym_outer(g_np[j], dx) - (0.5 / self.L) * _np_sym_outer(dg, dg)
            constraints.append(fi - fj + cp.trace(q_ij @ g_var) >= 0)

        prob = cp.Problem(cp.Maximize(f_var[k_target]), constraints)
        prob.solve(solver=cp.CLARABEL)
        tau_val = float(prob.value)
        c_val = self.L / max(tau_val, 1e-15)
        return tau_val, c_val, str(prob.status)


class NonConvexPEPBMI:
    """Exact differentiable PEP BMI for L-smooth non-convex F_{-L, L} gradient-norm minimization.

    Basis: z = [g_0, g_1, ..., g_T] in R^{T+1} (with x_0 = 0 by shift invariance).
    Bound: min_{0 <= k <= T} ||g_k||^2 <= 2*L*(f(x_0) - f*) / C_T.
    Exact F_{-L, L} interpolation (Rotaru-Glineur-Patrinos 2024):
      f_i - f_j - 0.5 <g_i + g_j, x_i - x_j> - 1/(4L)||g_i - g_j||^2 + (L/4)||x_i - x_j||^2 >= 0
    Plus global infimum descent f_k - f* >= 1/(2L) ||g_k||^2 (when use_fstar_descent=True).
    """

    def __init__(self, T: int, L: float = 1.0, use_fstar_descent: bool = True) -> None:
        if T <= 0:
            raise ValueError("T must be >= 1")
        self.T = int(T)
        self.L = float(L)
        self.use_fstar_descent = use_fstar_descent
        self.basis_dim = T + 1
        self.pairs: tuple[tuple[int, int], ...] = tuple(
            (i, j) for i in range(self.basis_dim) for j in range(self.basis_dim) if i != j
        )

    def trajectory_vectors(
        self, h: Tensor, beta: Tensor | None = None
    ) -> tuple[list[Tensor], list[Tensor]]:
        """Build iterate X[0..T] and gradient G[0..T] basis vectors in R^{T+1}."""
        dtype, device = h.dtype, h.device
        dim = self.basis_dim
        eye = torch.eye(dim, dtype=dtype, device=device)
        x_list: list[Tensor] = [torch.zeros(dim, dtype=dtype, device=device)]
        for k in range(self.T):
            x_prev = x_list[k - 1] if k >= 1 else x_list[0]
            mom = (beta[k] * (x_list[k] - x_prev)) if (beta is not None and k >= 1) else 0.0
            x_list.append(x_list[k] - h[k] * eye[k] + mom)
        g_list = [eye[k] for k in range(dim)]
        return x_list, g_list

    def build_dual_bmi(
        self,
        h: Tensor,
        inv_C_T: Tensor,
        w_simplex: Tensor,
        nu: Tensor,
        lam: Tensor,
        beta: Tensor | None = None,
    ) -> ScheduleBMIOutput:
        """Assemble dual SOS matrix M_dual & f-elim for min_k ||g_k||^2 <= 2L*inv_C_T*(f0-f*).

        Identity:
          2*L*inv_C_T*(f_0 - f*) - sum_k w_k ||g_k||^2
            - sum_k nu_k * (f_k - f* - (1/(2L))||g_k||^2) - sum_{i!=j} lam_{ij} S_{ij}^{-L, L}
          = z^T M_dual z + sum_k f_elim_err[k] * (f_k - f*).
        """
        dim = self.basis_dim
        if w_simplex.shape != (dim,) or nu.shape != (dim,) or lam.shape != (len(self.pairs),):
            raise ValueError("Mismatched dual multiplier shapes for NonConvexPEPBMI")

        x_list, g_list = self.trajectory_vectors(h, beta=beta)

        # Quadratic terms from -sum w_k ||g_k||^2 + sum (nu_k / (2L)) ||g_k||^2
        diag_g = -w_simplex
        if self.use_fstar_descent:
            diag_g = diag_g + nu / (2.0 * self.L)
        m_mat = torch.diag(diag_g)

        # Function-value coefficients on F_k = f_k - f* >= 0
        f_coeff = -nu.clone()
        f_coeff[0] = f_coeff[0] + 2.0 * self.L * inv_C_T

        for idx, (i, j) in enumerate(self.pairs):
            q_ij = interpolation_quad_form(
                x_list[i], x_list[j], g_list[i], g_list[j], mu=-self.L, L=self.L
            )
            lam_ij = lam[idx]
            m_mat = m_mat - lam_ij * q_ij
            f_coeff[i] = f_coeff[i] - lam_ij
            f_coeff[j] = f_coeff[j] + lam_ij

        m_mat = 0.5 * (m_mat + m_mat.T)
        return ScheduleBMIOutput(M_dual=m_mat, f_elim_err=f_coeff, pair_indices=self.pairs)

    def verify_primal_sdp_cvxpy(
        self,
        h: Sequence[float],
        beta: Sequence[float] | None = None,
    ) -> tuple[float, str]:
        """Solve exact primal F_{-L, L} PEP SDP via CVXPY/CLARABEL returning `(C_T_sdp, status)`."""
        dim = self.basis_dim
        g_var = cp.Variable((dim, dim), symmetric=True)
        f_var = cp.Variable(dim)
        t_var = cp.Variable()

        x_np = np.zeros((dim, dim), dtype=np.float64)
        for k in range(self.T):
            x_prev = x_np[k - 1] if k >= 1 else x_np[0]
            mom = (float(beta[k]) * (x_np[k] - x_prev)) if (beta is not None and k >= 1) else 0.0
            x_np[k + 1] = x_np[k] + mom
            x_np[k + 1, k] -= float(h[k])
        g_np = np.eye(dim, dtype=np.float64)

        constraints = [g_var >> 0, f_var[0] <= 1.0]
        for k in range(dim):
            constraints.append(t_var <= g_var[k, k])
            if self.use_fstar_descent:
                constraints.append(f_var[k] - (0.5 / self.L) * g_var[k, k] >= 0)
            else:
                constraints.append(f_var[k] >= 0)

        for i, j in self.pairs:
            dx = x_np[i] - x_np[j]
            dg = g_np[i] - g_np[j]
            sg = g_np[i] + g_np[j]
            q_ij = (
                -0.5 * _np_sym_outer(sg, dx)
                - (0.25 / self.L) * _np_sym_outer(dg, dg)
                + (0.25 * self.L) * _np_sym_outer(dx, dx)
            )
            constraints.append(f_var[i] - f_var[j] + cp.trace(q_ij @ g_var) >= 0)

        prob = cp.Problem(cp.Maximize(t_var), constraints)
        prob.solve(solver=cp.CLARABEL)
        c_t = (2.0 * self.L) / max(float(prob.value), 1e-15)
        return c_t, str(prob.status)
