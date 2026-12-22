"""Exact mathematical problem generators, symbolic oracles, OOD evaluators, and PEP/LMI losses."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, cast

import numpy as np
import sympy as sp
import torch


@dataclass(frozen=True)
class NagExactOracle:
    """Exact closed-form symbolic Lyapunov SOS certificate for NAG over s = sqrt(mu/L) in (0, 1)."""

    s: sp.Symbol
    P_exact: sp.Matrix
    lam_exact: list[sp.Expr]
    G_exact: sp.Matrix
    L_exact: sp.Matrix
    D_exact: list[sp.Expr]
    rho_sq_exact: sp.Expr
    cleared_denom_poly: sp.Expr
    remainder_expr: sp.Expr


@dataclass(frozen=True)
class BlindTraceSpec:
    """Deterministic hidden degree-4 trace polynomial (anti-memorization benchmark)."""

    seed: int
    coeffs: tuple[Fraction, ...]
    term_names: tuple[str, ...]
    sympy_expr: sp.Expr


def nag_exact_symbolic_oracle() -> NagExactOracle:
    """Return the exact symbolic NAG Lyapunov SOS certificate in state z = [x_k, x_{k-1}, g_k].

    With L = 1, mu = s^2 (0 < s < 1), beta = (1-s)/(1+s), y_k = x_k + beta*(x_k - x_{k-1}),
    x_{k+1} = y_k - g_k, and z_k = (x_k - (1-s)*x_{k-1})/s:
      V_k = f_k + (1/2) * s^2 * ||z_k||^2 = f_k + (1/2) * ||x_k - (1-s)*x_{k-1}||^2
    Combining slacks S1 (y_k -> x_k), S2 (y_k -> x*), S3 (descent y_k -> x_{k+1}) with
    multipliers lam = [1 - s, s, 1] eliminates f_k, f_{k+1}, f_y identically and yields:
      -(V_{k+1} - (1-s) V_k) - (1-s) S1 - s S2 - S3 = z^T G(s) z
      G(s) = L(s) diag(D(s)) L(s)^T, rank 1 with
      z^T G(s) z = s*(1 - s)^3 / (2*(1 + s)) * (x_k - x_{k-1})^2 >= 0.
    """
    s = sp.Symbol("s", positive=True)
    xk, xkm1, gk, fk, fkp1, fy = sp.symbols("xk xkm1 gk fk fkp1 fy", real=True)
    beta = (1 - s) / (1 + s)
    yk = xk + beta * (xk - xkm1)
    xkp1 = yk - gk

    szk = xk - (1 - s) * xkm1
    szkp1 = xkp1 - (1 - s) * xk

    vk = fk + sp.Rational(1, 2) * szk**2
    vkp1 = fkp1 + sp.Rational(1, 2) * szkp1**2

    s1 = fk - fy - gk * (xk - yk) - sp.Rational(1, 2) * s**2 * (xk - yk) ** 2
    s2 = -fy + gk * yk - sp.Rational(1, 2) * s**2 * yk**2
    s3 = fy - fkp1 - sp.Rational(1, 2) * gk**2

    rem = sp.simplify(-(vkp1 - (1 - s) * vk) - (1 - s) * s1 - s * s2 - s3)

    # Quadratic form matrix G(s) in z = [x_k, x_{k-1}, g_k]
    z_vars = [xk, xkm1, gk]
    G = sp.Matrix([[sp.simplify(sp.diff(rem, vi, vj) / 2) for vj in z_vars] for vi in z_vars])

    # Lyapunov state matrix P(s) in [x_k, x_{k-1}] for (1/2) * ||x_k - (1-s)*x_{k-1}||^2
    P = sp.Rational(1, 2) * sp.Matrix([[1, -(1 - s)], [-(1 - s), (1 - s) ** 2]])

    # Exact rank-1 LDL^T factorization of G(s): L = [[1], [-1], [0]], D = [s*(1-s)^3/(2*(1+s))]
    L_exact = sp.Matrix([[sp.Integer(1)], [sp.Integer(-1)], [sp.Integer(0)]])
    D_exact: list[sp.Expr] = [sp.simplify(s * (1 - s) ** 3 / (2 * (1 + s)))]

    return NagExactOracle(
        s=s,
        P_exact=P,
        lam_exact=[1 - s, s, sp.Integer(1)],
        G_exact=G,
        L_exact=L_exact,
        D_exact=D_exact,
        rho_sq_exact=1 - s,
        cleared_denom_poly=sp.simplify(2 * (1 + s) ** 2),
        remainder_expr=sp.factor(rem),
    )


def nag_lmi_residual_matrix_torch(
    s: torch.Tensor,
    p_entries: torch.Tensor,
    lam: torch.Tensor,
    rho_sq: torch.Tensor | None = None,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Build exact differentiable NAG LMI matrix M(s) in z = [x_k, x_{k-1}, g_k].

    Args:
        s: shape (B,) in (0, 1), where mu = s^2 and L = 1.
        p_entries: shape (B, 3) representing symmetric 2x2 Lyapunov P = [[p00, p01], [p01, p11]]
            on state [x_k, x_{k-1}] (with scalar f-weight normalized to 1).
        lam: shape (B, 3) nonnegative interpolation multipliers [lam1, lam2, lam3] for S1, S2, S3.
        rho_sq: optional shape (B,) contraction rate; defaults to 1 - s.

    Returns:
        (M, f_elim_err):
            M: shape (B, 3, 3) symmetric matrix such that
               -(V_{k+1} - rho_sq * V_k) - lam1*S1 - lam2*S2 - lam3*S3 = z^T M z
               (after f-value elimination).
            f_elim_err: shape (B, 3) residuals for exact cancellation of f_k, f_{k+1}, f_y:
                [rho_sq - lam1, lam3 - 1, lam1 + lam2 - lam3].
    """
    if rho_sq is None:
        rho_sq = 1.0 - s

    dtype = s.dtype
    device = s.device
    B = s.shape[0]
    ones = torch.ones_like(s)
    zeros = torch.zeros_like(s)

    beta = (1.0 - s) / (1.0 + s)
    # y_k = (1 + beta) x_k - beta x_{k-1}
    y_vec = torch.stack([1.0 + beta, -beta, zeros], dim=-1)  # (B, 3)
    # x_k - y_k = -beta x_k + beta x_{k-1}
    xmy_vec = torch.stack([-beta, beta, zeros], dim=-1)  # (B, 3)
    # x_{k+1} = y_k - g_k
    xkp1_vec = torch.stack([1.0 + beta, -beta, -ones], dim=-1)  # (B, 3)
    g_vec = torch.stack([zeros, zeros, ones], dim=-1)  # (B, 3)

    # State transition maps into [x_{k+1}, x_k] and [x_k, x_{k-1}]
    # T_next: (B, 2, 3), T_curr: (B, 2, 3)
    xk_vec = torch.stack([ones, zeros, zeros], dim=-1)
    xkm1_vec = torch.stack([zeros, ones, zeros], dim=-1)
    T_next = torch.stack([xkp1_vec, xk_vec], dim=1)  # (B, 2, 3)
    T_curr = torch.stack([xk_vec, xkm1_vec], dim=1)  # (B, 2, 3)

    P = torch.zeros((B, 2, 2), dtype=dtype, device=device)
    P[:, 0, 0] = p_entries[:, 0]
    P[:, 0, 1] = p_entries[:, 1]
    P[:, 1, 0] = p_entries[:, 1]
    P[:, 1, 1] = p_entries[:, 2]

    # Quadratic parts of V_{k+1} and V_k: z^T (T^T P T) z
    V_next_Q = torch.einsum("bij,bjk,bkl->bil", T_next.transpose(1, 2), P, T_next)
    V_curr_Q = torch.einsum("bij,bjk,bkl->bil", T_curr.transpose(1, 2), P, T_curr)

    def sym_outer(u: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
        return 0.5 * (u.unsqueeze(-1) * v.unsqueeze(-2) + v.unsqueeze(-1) * u.unsqueeze(-2))

    # Quadratic parts of S1, S2, S3:
    # S1_Q = -<g_k, x_k - y_k> - (s^2 / 2) ||x_k - y_k||^2
    s_sq = (s * s).view(B, 1, 1)
    S1_Q = -sym_outer(g_vec, xmy_vec) - 0.5 * s_sq * sym_outer(xmy_vec, xmy_vec)
    # S2_Q = +<g_k, y_k> - (s^2 / 2) ||y_k||^2
    S2_Q = sym_outer(g_vec, y_vec) - 0.5 * s_sq * sym_outer(y_vec, y_vec)
    # S3_Q = -(1/2) ||g_k||^2
    S3_Q = -0.5 * sym_outer(g_vec, g_vec)

    lam1 = lam[:, 0].view(B, 1, 1)
    lam2 = lam[:, 1].view(B, 1, 1)
    lam3 = lam[:, 2].view(B, 1, 1)
    r2 = rho_sq.view(B, 1, 1)

    M = -(V_next_Q - r2 * V_curr_Q) - lam1 * S1_Q - lam2 * S2_Q - lam3 * S3_Q
    M = 0.5 * (M + M.transpose(1, 2))

    # Function-value elimination conditions:
    # -(f_{k+1} - rho_sq * f_k) - lam1*(f_k - f_y) - lam2*(-f_y) - lam3*(f_y - f_{k+1}) == 0
    # coeff(f_k)   = rho_sq - lam1
    # coeff(f_{k+1}) = lam3 - 1
    # coeff(f_y)   = lam1 + lam2 - lam3
    f_elim_err = torch.stack(
        [rho_sq - lam[:, 0], lam[:, 2] - 1.0, lam[:, 0] + lam[:, 1] - lam[:, 2]],
        dim=-1,
    )
    return M, f_elim_err


def nag_pep_lmi_loss(
    s: torch.Tensor,
    p_entries: torch.Tensor,
    lam: torch.Tensor,
    L_factor: torch.Tensor,
    D_factor: torch.Tensor,
    rho_sq: torch.Tensor | None = None,
    nuclear_weight: float = 1e-4,
    f_elim_weight: float = 10.0,
) -> dict[str, torch.Tensor]:
    """Differentiable witness-first PEP/Lyapunov loss (zero supervised certificate labels).

    Enforces M(s; P, lam) == L(s) diag(D(s)) L(s)^T with D(s) >= 0, P(s) >= 0, lam >= 0,
    and exact f-value elimination, plus low-rank L1/nuclear regularization on D(s).
    """
    M, f_elim_err = nag_lmi_residual_matrix_torch(s, p_entries, lam, rho_sq=rho_sq)
    # Assemble G = L diag(D) L^T, L: (B, 3, r), D: (B, r)
    G = torch.einsum("bir,br,bjr->bij", L_factor, D_factor, L_factor)

    lmi_match = torch.mean((M - G) ** 2)
    f_elim_loss = torch.mean(f_elim_err**2)

    # PSD penalty on P(s) = [[p00, p01], [p01, p11]] (2x2 trace >= 0 and det >= 0)
    tr_P = p_entries[:, 0] + p_entries[:, 2]
    det_P = p_entries[:, 0] * p_entries[:, 2] - p_entries[:, 1] ** 2
    p_psd_loss = torch.mean(torch.relu(-tr_P) ** 2 + torch.relu(-det_P) ** 2)

    # Nonnegativity on lam and D
    nonneg_loss = torch.mean(torch.relu(-lam) ** 2) + torch.mean(torch.relu(-D_factor) ** 2)

    # Low-rank pressure on D_factor (trace norm of G when columns of L are unit-scaled)
    col_norms_sq = torch.sum(L_factor**2, dim=1)  # (B, r)
    rank_reg = torch.mean(torch.abs(D_factor) * col_norms_sq)

    total = (
        lmi_match
        + f_elim_weight * f_elim_loss
        + p_psd_loss
        + nonneg_loss
        + nuclear_weight * rank_reg
    )
    return {
        "total": total,
        "lmi_match": lmi_match,
        "f_elim": f_elim_loss,
        "p_psd": p_psd_loss,
        "nonneg": nonneg_loss,
        "rank_reg": rank_reg,
        "max_lmi_err": torch.max(torch.abs(M - G)),
    }


def silver_pep_bmi_loss(
    stepsizes: torch.Tensor,
    lam: torch.Tensor,
    L_factor: torch.Tensor,
    D_factor: torch.Tensor,
    c_rate: torch.Tensor,
    rate_weight: float = 1e-2,
) -> dict[str, torch.Tensor]:
    """Differentiable BMI loss for T-step gradient descent on L=1 smooth convex functions.

    Certifies f(x_T) - f* <= c_rate * ||x_0 - x*||^2 via co-coercivity interpolation:
      C_{i -> j} = f_j - f_i - <g_i, x_j - x_i> - (1/2) ||g_j - g_i||^2 >= 0
    over points {0, 1, ..., T, *} with x* = 0, f* = 0, g* = 0, x_{k+1} = x_k - h_k g_k.

    Args:
        stepsizes: shape (T,)
        lam: shape (T+2, T+2) nonnegative dual multipliers on ordered pairs (i, j), diag ignored.
        L_factor: shape (T+2, r) Gram factor on z = [x_0, g_0, g_1, ..., g_T].
        D_factor: shape (r,) nonnegative Gram weights.
        c_rate: scalar tensor upper bound coefficient.
    """
    T = int(stepsizes.shape[0])
    dim = T + 2  # [x_0, g_0, ..., g_T]
    n_pts = T + 2  # indices 0..T, plus * at index T+1
    dtype = stepsizes.dtype
    device = stepsizes.device

    # Build coordinate vectors x_i and g_i in R^{T+2}
    X_vecs = torch.zeros((n_pts, dim), dtype=dtype, device=device)
    G_vecs = torch.zeros((n_pts, dim), dtype=dtype, device=device)
    X_vecs[0, 0] = 1.0
    for k in range(T + 1):
        G_vecs[k, k + 1] = 1.0
    for k in range(T):
        X_vecs[k + 1] = X_vecs[k] - stepsizes[k] * G_vecs[k]
    # Point * at index T+1 has X=0, G=0

    # Zero out diagonal multipliers
    eye = torch.eye(n_pts, dtype=dtype, device=device)
    lam_eff = lam * (1.0 - eye)

    # f-value elimination: target is -f_T - sum_{i,j} lam_{ij} (f_j - f_i) == 0
    # coeff(f_k) for k in 0..T: (-1 if k==T else 0) + sum_j lam_{kj} - sum_i lam_{ik}
    f_coeffs = torch.sum(lam_eff, dim=1) - torch.sum(lam_eff, dim=0)
    target_f = torch.zeros(n_pts, dtype=dtype, device=device)
    target_f[T] = 1.0
    # Ignore f_* (which is 0)
    f_elim_err = f_coeffs[: T + 1] - target_f[: T + 1]

    # Build quadratic matrix M:
    # c_rate * x_0^2 - sum_{i,j} lam_{ij} (-<g_i, x_j - x_i> - 0.5||g_j - g_i||^2)
    M = torch.zeros((dim, dim), dtype=dtype, device=device)
    M[0, 0] = c_rate
    for i in range(n_pts):
        for j in range(n_pts):
            if i == j:
                continue
            dx = X_vecs[j] - X_vecs[i]
            dg = G_vecs[j] - G_vecs[i]
            q_ij = -0.5 * (
                torch.outer(G_vecs[i], dx) + torch.outer(dx, G_vecs[i])
            ) - 0.5 * torch.outer(dg, dg)
            M = M - lam_eff[i, j] * q_ij
    M = 0.5 * (M + M.T)

    G_pred = (L_factor * D_factor.unsqueeze(0)) @ L_factor.T
    lmi_match = torch.mean((M - G_pred) ** 2)
    f_elim_loss = torch.mean(f_elim_err**2)
    nonneg = (
        torch.mean(torch.relu(-lam_eff) ** 2)
        + torch.mean(torch.relu(-D_factor) ** 2)
        + torch.relu(-c_rate) ** 2
    )
    total = lmi_match + 10.0 * f_elim_loss + nonneg + rate_weight * c_rate
    return {
        "total": total,
        "lmi_match": lmi_match,
        "f_elim": f_elim_loss,
        "nonneg": nonneg,
        "c_rate": c_rate,
        "max_lmi_err": torch.max(torch.abs(M - G_pred)),
    }


def sample_commutator_dataset(
    n_samples: int,
    n: int,
    seed: int = 0,
    fixed_norm: bool = True,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Sample raw matrix pairs (A, B) in R^{n x n} and exact target ||AB - BA||_F^2.

    When fixed_norm=True, scales each A and B to unit Frobenius norm ||A||_F = ||B||_F = 1
    to eliminate trivial norm-scaling confounds in flat baselines.
    """
    rng = np.random.default_rng(seed)
    A = rng.normal(size=(n_samples, n, n)).astype(np.float64)
    B = rng.normal(size=(n_samples, n, n)).astype(np.float64)
    if fixed_norm:
        A /= np.linalg.norm(A, axis=(1, 2), keepdims=True)
        B /= np.linalg.norm(B, axis=(1, 2), keepdims=True)
    comm = np.matmul(A, B) - np.matmul(B, A)
    y = np.sum(comm * comm, axis=(1, 2))
    return A, B, y


def compute_e4_sym(A: np.ndarray) -> np.ndarray:
    """Exact 4th elementary symmetric spectral invariant e_4(lambda(A)) via Newton-Girard."""
    t1 = np.trace(A, axis1=-2, axis2=-1)
    A2 = np.matmul(A, A)
    t2 = np.trace(A2, axis1=-2, axis2=-1)
    t3 = np.trace(np.matmul(A2, A), axis1=-2, axis2=-1)
    t4 = np.trace(np.matmul(A2, A2), axis1=-2, axis2=-1)
    return (t1**4 - 6.0 * (t1**2) * t2 + 3.0 * (t2**2) + 8.0 * t1 * t3 - 6.0 * t4) / 24.0


def sample_e4_sym_dataset(
    n_samples: int,
    n: int,
    seed: int = 0,
    fixed_norm: bool = True,
    rank3_fraction: float = 0.0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Sample symmetric matrices A in S^n with exact e_4(lambda(A)) and upper-triangle raw vector.

    Returns (A_mats, X_triu, y_e4). If rank3_fraction > 0, that fraction is generated as
    rank-<=3 PSD matrices where e_4(lambda(A)) == 0 identically.
    """
    rng = np.random.default_rng(seed)
    n_rank3 = int(round(n_samples * rank3_fraction))
    n_full = n_samples - n_rank3
    mats: list[np.ndarray] = []

    if n_full > 0:
        M = rng.normal(size=(n_full, n, n))
        S = 0.5 * (M + np.swapaxes(M, -1, -2))
        mats.append(S)
    if n_rank3 > 0:
        r = min(3, n)
        U = rng.normal(size=(n_rank3, n, r))
        S3 = np.matmul(U, np.swapaxes(U, -1, -2))
        mats.append(S3)

    A = np.concatenate(mats, axis=0).astype(np.float64)
    perm = rng.permutation(n_samples)
    A = A[perm]
    if fixed_norm:
        A /= np.linalg.norm(A, axis=(1, 2), keepdims=True)

    triu = np.triu_indices(n)
    X_triu = A[:, triu[0], triu[1]]
    y = compute_e4_sym(A)
    return A, X_triu, y


def sample_bottcher_wenzel_2x2(
    n_samples: int,
    seed: int = 0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Sample 2x2 traceless pairs (A0, B0) -> (X_6d, slack, witness_sq).

    Exact SOS identity:
      slack = 2*||A0||_F^2*||B0||_F^2 - ||[A0, B0]||_F^2 == 2 * (2*u*x + v*y + w*z)^2.
    """
    rng = np.random.default_rng(seed)
    X = rng.normal(size=(n_samples, 6)).astype(np.float64)
    u, v, w, x, y, z = (X[:, i] for i in range(6))
    nA = 2.0 * u * u + v * v + w * w
    nB = 2.0 * x * x + y * y + z * z
    nC = 2.0 * (v * z - w * y) ** 2 + 4.0 * (u * y - v * x) ** 2 + 4.0 * (w * x - u * z) ** 2
    slack = 2.0 * nA * nB - nC
    witness = 2.0 * (2.0 * u * x + v * y + w * z) ** 2
    return X, slack, witness


def sample_randomized_hidden_trace_dataset(
    n_samples: int,
    n: int,
    law_seed: int = 1337,
    data_seed: int = 0,
    fixed_norm: bool = True,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, BlindTraceSpec]:
    """Generate a randomized hidden degree-4 trace law over symmetric pairs (A, B).

    Blocks LLM memorization during blind evaluation by sampling nontrivial small rational
    coefficients over the 6-term degree-4 cyclic trace basis.
    """
    law_rng = np.random.default_rng(law_seed)
    term_names = (
        "tr(A^4)",
        "tr(A^2)^2",
        "tr(A^2 B^2)",
        "tr(A B A B)",
        "tr(A^2) tr(B^2)",
        "tr(A B)^2",
    )
    choices = [
        Fraction(-3, 2),
        Fraction(-1, 1),
        Fraction(-1, 2),
        Fraction(-1, 4),
        Fraction(1, 4),
        Fraction(1, 2),
        Fraction(1, 1),
        Fraction(3, 2),
    ]
    chosen_idx = law_rng.choice(len(term_names), size=4, replace=False)
    coeffs_list: list[Fraction] = [Fraction(0)] * len(term_names)
    for idx in chosen_idx:
        coeffs_list[int(idx)] = choices[int(law_rng.integers(0, len(choices)))]

    syms = sp.symbols("trA4 trA2_sq trA2B2 trABAB trA2_trB2 trAB_sq")
    expr = sp.Integer(0)
    for c, sym in zip(coeffs_list, syms, strict=True):
        if c != 0:
            expr += sp.Rational(c.numerator, c.denominator) * sym

    spec = BlindTraceSpec(
        seed=law_seed,
        coeffs=tuple(coeffs_list),
        term_names=term_names,
        sympy_expr=sp.simplify(expr),
    )

    rng = np.random.default_rng(data_seed)
    MA = rng.normal(size=(n_samples, n, n))
    MB = rng.normal(size=(n_samples, n, n))
    A = 0.5 * (MA + np.swapaxes(MA, -1, -2))
    B = 0.5 * (MB + np.swapaxes(MB, -1, -2))
    if fixed_norm:
        A /= np.linalg.norm(A, axis=(1, 2), keepdims=True)
        B /= np.linalg.norm(B, axis=(1, 2), keepdims=True)

    A2 = np.matmul(A, A)
    B2 = np.matmul(B, B)
    AB = np.matmul(A, B)
    feats = np.stack(
        [
            np.trace(np.matmul(A2, A2), axis1=-2, axis2=-1),
            np.trace(A2, axis1=-2, axis2=-1) ** 2,
            np.trace(np.matmul(A2, B2), axis1=-2, axis2=-1),
            np.trace(np.matmul(AB, AB), axis1=-2, axis2=-1),
            np.trace(A2, axis1=-2, axis2=-1) * np.trace(B2, axis1=-2, axis2=-1),
            np.trace(AB, axis1=-2, axis2=-1) ** 2,
        ],
        axis=-1,
    )
    w = np.array([float(c) for c in coeffs_list], dtype=np.float64)
    y = feats @ w
    return A.astype(np.float64), B.astype(np.float64), y.astype(np.float64), spec


def compute_schur_det(A: np.ndarray, B: np.ndarray, C: np.ndarray) -> np.ndarray:
    """Exact Schur-complement determinant det(C - B^T A^{-1} B) for SPD A."""
    A_inv_B = np.linalg.solve(A, B)
    S = C - np.matmul(np.swapaxes(B, -1, -2), A_inv_B)
    return np.linalg.det(S)


def sample_schur_complement_dataset(
    n_samples: int,
    n: int,
    seed: int = 0,
    min_eig_shift: float = 0.75,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Sample well-conditioned block triples (A, B, C) with A SPD and exact det(C - B^T A^{-1} B).

    Rational invariant of degree (2n, n): det(M) / det(A), where flat polynomial bases fail.
    """
    rng = np.random.default_rng(seed)
    GA = rng.normal(scale=0.5, size=(n_samples, n, n))
    eye = np.eye(n, dtype=np.float64)[None, :, :]
    A = np.matmul(GA, np.swapaxes(GA, -1, -2)) + min_eig_shift * eye
    B = rng.normal(scale=0.4, size=(n_samples, n, n))
    GC = rng.normal(scale=0.5, size=(n_samples, n, n))
    C = 0.5 * (GC + np.swapaxes(GC, -1, -2)) + 1.0 * eye
    y = compute_schur_det(A, B, C)
    return A.astype(np.float64), B.astype(np.float64), C.astype(np.float64), y.astype(np.float64)


def sample_three_matrix_deg6_dataset(
    n_samples: int,
    n: int,
    seed: int = 0,
    alpha: float = 0.5,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Sample 3 symmetric matrices (A, B, C) with degree-6 non-commutative trace law:
    y = tr(([A, B] C)^2) + alpha * tr(A^2 B^2 C^2).
    """
    rng = np.random.default_rng(seed)
    mats = []
    for _ in range(3):
        M = rng.normal(size=(n_samples, n, n))
        S = 0.5 * (M + np.swapaxes(M, -1, -2))
        S /= np.linalg.norm(S, axis=(1, 2), keepdims=True)
        mats.append(S.astype(np.float64))
    A, B, C = mats
    comm = np.matmul(A, B) - np.matmul(B, A)
    comm_C = np.matmul(comm, C)
    t_comm = np.trace(np.matmul(comm_C, comm_C), axis1=-2, axis2=-1)
    A2 = np.matmul(A, A)
    B2 = np.matmul(B, B)
    C2 = np.matmul(C, C)
    t_prod = np.trace(np.matmul(np.matmul(A2, B2), C2), axis1=-2, axis2=-1)
    y = t_comm + alpha * t_prod
    return A, B, C, y.astype(np.float64)


def compute_graph_c4(A: np.ndarray) -> np.ndarray:
    """Exact 4-cycle count C_4(G) = (tr(A^4) - 2 * sum(d_v^2) + 2m) / 8 for simple graphs."""
    A2 = np.matmul(A, A)
    tr4 = np.trace(np.matmul(A2, A2), axis1=-2, axis2=-1)
    deg = np.sum(A, axis=-1)
    sum_d2 = np.sum(deg * deg, axis=-1)
    two_m = np.sum(deg, axis=-1)
    return (tr4 - 2.0 * sum_d2 + two_m) / 8.0


def sample_fixed_m_graphs(
    n_samples: int,
    n_nodes: int,
    m_edges: int,
    seed: int = 0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Sample simple undirected graphs with EXACT fixed edge count m (removes density confound).

    Returns (A_batch, E_triu, y_c4).
    """
    triu = np.triu_indices(n_nodes, 1)
    n_possible = len(triu[0])
    if not (0 <= m_edges <= n_possible):
        raise ValueError(f"m_edges={m_edges} out of range [0, {n_possible}] for n={n_nodes}")

    rng = np.random.default_rng(seed)
    E = np.zeros((n_samples, n_possible), dtype=np.float64)
    A = np.zeros((n_samples, n_nodes, n_nodes), dtype=np.float64)
    for k in range(n_samples):
        idx = rng.choice(n_possible, size=m_edges, replace=False)
        E[k, idx] = 1.0
        Ak = np.zeros((n_nodes, n_nodes), dtype=np.float64)
        Ak[triu] = E[k]
        A[k] = Ak + Ak.T
    y = compute_graph_c4(A)
    return A, E, y


def _sample_one_d_regular(n_nodes: int, degree: int, rng: np.random.Generator) -> np.ndarray:
    """Sample a simple d-regular graph via Havel-Hakimi/circulant seed + double-edge swaps."""
    if degree < 0 or degree >= n_nodes or (n_nodes * degree) % 2 != 0:
        raise ValueError(f"No simple {degree}-regular graph on {n_nodes} vertices")

    # Start with deterministic circulant d-regular graph (exists whenever n*d is even, d < n)
    A = np.zeros((n_nodes, n_nodes), dtype=np.int64)
    half = degree // 2
    for step in range(1, half + 1):
        for i in range(n_nodes):
            j = (i + step) % n_nodes
            A[i, j] = 1
            A[j, i] = 1
    if degree % 2 == 1:
        half_n = n_nodes // 2
        for i in range(half_n):
            j = i + half_n
            A[i, j] = 1
            A[j, i] = 1

    # Mix with degree-preserving 2-edge switches
    edges = [(int(i), int(j)) for i in range(n_nodes) for j in range(i + 1, n_nodes) if A[i, j]]
    n_edges = len(edges)
    n_swaps = max(20, 8 * n_edges)
    for _ in range(n_swaps):
        if n_edges < 2:
            break
        e1_idx = int(rng.integers(0, n_edges))
        e2_idx = int(rng.integers(0, n_edges))
        if e1_idx == e2_idx:
            continue
        u, v = edges[e1_idx]
        x, y = edges[e2_idx]
        if len({u, v, x, y}) < 4:
            continue
        if int(rng.integers(0, 2)) == 0:
            a1, b1, a2, b2 = u, x, v, y
        else:
            a1, b1, a2, b2 = u, y, v, x
        if A[a1, b1] == 0 and A[a2, b2] == 0:
            A[u, v] = A[v, u] = 0
            A[x, y] = A[y, x] = 0
            A[a1, b1] = A[b1, a1] = 1
            A[a2, b2] = A[b2, a2] = 1
            edges[e1_idx] = (min(a1, b1), max(a1, b1))
            edges[e2_idx] = (min(a2, b2), max(a2, b2))
    return A.astype(np.float64)


def sample_d_regular_graphs(
    n_samples: int,
    n_nodes: int,
    degree: int,
    seed: int = 0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Sample simple d-regular graphs (constant m AND constant sum(d_v^2)) -> (A, E_triu, y_c4)."""
    rng = np.random.default_rng(seed)
    triu = np.triu_indices(n_nodes, 1)
    A = np.stack([_sample_one_d_regular(n_nodes, degree, rng) for _ in range(n_samples)], axis=0)
    E = A[:, triu[0], triu[1]]
    y = compute_graph_c4(A)
    return A, E, y


def check_symbolic_equivalence(
    candidate: sp.Expr | str,
    target: sp.Expr | str,
    symbols: list[sp.Symbol] | None = None,
    num_random_checks: int = 16,
    tol: float = 1e-11,
) -> bool:
    """Binary exact symbolic equivalence check via SymPy canonical diff + rational probe guard."""
    c_expr: sp.Expr = (
        cast(sp.Expr, sp.sympify(candidate)) if isinstance(candidate, str) else candidate
    )
    t_expr: sp.Expr = cast(sp.Expr, sp.sympify(target)) if isinstance(target, str) else target

    diff: sp.Expr = sp.together(sp.expand(c_expr - t_expr))
    if diff == 0 or sp.simplify(diff) == 0:
        return True

    # Fast numerical falsification fallback before returning False (catches unsimplified radicals)
    free: list[sp.Basic] = (
        list(symbols)
        if symbols is not None
        else sorted((c_expr.free_symbols | t_expr.free_symbols), key=str)
    )
    if not free:
        try:
            return abs(complex(diff.evalf(30))) < tol
        except Exception:
            return False

    rng = np.random.default_rng(2026)
    for _ in range(num_random_checks):
        subs_pairs: list[tuple[sp.Basic, sp.Expr]] = [
            (sym, sp.Rational(int(rng.integers(1, 19)), int(rng.integers(2, 11)))) for sym in free
        ]
        try:
            val = complex(diff.subs(subs_pairs).evalf(30))
        except Exception:
            return False
        if abs(val) > tol:
            return False
    # Only return True if symbolic simplify confirms zero after numerical pass
    return bool(sp.simplify(sp.radsimp(diff)) == 0)


def compute_ood_errors(
    pred_fn: Callable[[Any], np.ndarray],
    oracle_fn: Callable[[Any], np.ndarray],
    ood_batches: dict[str, Any],
) -> dict[str, dict[str, float]]:
    """Evaluate exact OOD generalization metrics (max_err, mae, r2) across unseen sizes/params."""
    results: dict[str, dict[str, float]] = {}
    for label, batch in ood_batches.items():
        y_true = np.asarray(oracle_fn(batch), dtype=np.float64).ravel()
        y_pred = np.asarray(pred_fn(batch), dtype=np.float64).ravel()
        diff = np.abs(y_true - y_pred)
        denom = float(np.sum((y_true - np.mean(y_true)) ** 2))
        r2 = 1.0 - float(np.sum((y_true - y_pred) ** 2)) / denom if denom > 1e-30 else 1.0
        results[label] = {
            "ood_max_err": float(np.max(diff)),
            "ood_mae": float(np.mean(diff)),
            "ood_r2": float(r2),
        }
    return results
