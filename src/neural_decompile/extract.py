"""Stage 2 extraction: gauge contraction, CPD, autodiff Taylor jets, parametric Q(s) & IR."""

from __future__ import annotations

import math
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from typing import Any, Literal

import numpy as np
import sympy as sp
import torch
from scipy.optimize import least_squares
from torch import Tensor

from neural_decompile.ir import (
    CertificatePayload,
    Neural2LeanIRv1,
    PrecisionAudit,
    QuantifiedDomain,
)
from neural_decompile.lll_snap import (
    projective_pivot_normalize,
    snap_scalar_field_ladder,
    snap_vector_rational,
)
from neural_decompile.precision import PolishReport


def contract_bilinear_readout(
    source: Any,
    w2: Tensor | np.ndarray | None = None,
    w_out: Tensor | np.ndarray | None = None,
    readout_vec: Tensor | np.ndarray | None = None,
) -> np.ndarray:
    """Contract a bilinear module or raw factors (W1, W2, w_out) into symmetric Q_u."""
    if hasattr(source, "contract_quadratic_form"):
        rv = (
            torch.as_tensor(readout_vec, dtype=next(source.parameters()).dtype)
            if readout_vec is not None
            else None
        )
        q_t = source.contract_quadratic_form(readout_vec=rv)
        return q_t.detach().cpu().numpy().astype(np.float64)

    if w2 is None or w_out is None:
        raise ValueError(
            "contract_bilinear_readout expects either a module with contract_quadratic_form() "
            "or explicit (w1, w2, w_out)"
        )
    w1_np = (
        source.detach().cpu().numpy().astype(np.float64)
        if isinstance(source, Tensor)
        else np.asarray(source, dtype=np.float64)
    )
    w2_np = (
        w2.detach().cpu().numpy().astype(np.float64)
        if isinstance(w2, Tensor)
        else np.asarray(w2, dtype=np.float64)
    )
    wo_np = (
        w_out.detach().cpu().numpy().astype(np.float64)
        if isinstance(w_out, Tensor)
        else np.asarray(w_out, dtype=np.float64)
    )
    if wo_np.ndim == 2:
        if readout_vec is None:
            if wo_np.shape[0] != 1:
                raise ValueError("readout_vec is required when w_out has d_out > 1")
            c_vec = wo_np[0]
        else:
            rv_np = (
                readout_vec.detach().cpu().numpy().astype(np.float64)
                if isinstance(readout_vec, Tensor)
                else np.asarray(readout_vec, dtype=np.float64)
            )
            c_vec = rv_np @ wo_np
    else:
        c_vec = wo_np
    q_raw = w1_np.T @ (c_vec[:, None] * w2_np)
    return 0.5 * (q_raw + q_raw.T)


def _normalize_cp_columns(
    c_mat: np.ndarray,
    u_mat: np.ndarray,
    v_mat: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Apply projective pivot normalization to U and V columns, pushing scale into C."""
    u_norm = u_mat.copy()
    v_norm = v_mat.copy()
    c_scaled = c_mat.copy()
    rank = u_mat.shape[1]
    for r in range(rank):
        u_col, _, u_piv = projective_pivot_normalize(u_mat[:, r])
        v_col, _, v_piv = projective_pivot_normalize(v_mat[:, r])
        u_norm[:, r] = u_col
        v_norm[:, r] = v_col
        c_scaled[:, r] = c_mat[:, r] * (u_piv * v_piv)
    return c_scaled, u_norm, v_norm


def _solve_c_given_uv(tensor_b: np.ndarray, u_mat: np.ndarray, v_mat: np.ndarray) -> np.ndarray:
    """Solve B_{a,j,k} = sum_r C_{a,r} U_{j,r} V_{k,r} for C via Khatri-Rao least squares."""
    d_out, d1, d2 = tensor_b.shape
    rank = u_mat.shape[1]
    kr = np.einsum("jr,kr->jkr", u_mat, v_mat).reshape(d1 * d2, rank)
    b_unfold = tensor_b.reshape(d_out, d1 * d2).T  # (d1*d2, d_out)
    c_t, _, _, _ = np.linalg.lstsq(kr, b_unfold, rcond=None)
    return c_t.T


def jennrich_cpd(
    tensor_b: np.ndarray,
    rank: int,
    seed: int = 0,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact Jennrich CP decomposition for 3-tensor B in R^{d_out x d1 x d2} (rank <= min(d1, d2)).

    Returns `(C, U, V)` with projective-pivot-normalized U, V columns so rational factors stay in Q.
    """
    b = np.asarray(tensor_b, dtype=np.float64)
    if b.ndim != 3:
        raise ValueError(f"Expected 3-tensor (d_out, d1, d2), got shape {b.shape}")
    d_out, d1, d2 = b.shape
    if rank <= 0 or rank > min(d1, d2):
        raise ValueError(
            f"Jennrich requires 1 <= rank <= min(d1, d2)={min(d1, d2)} (got rank={rank}); "
            "use lm_cpd() for overcomplete Kruskal-unique tensors"
        )
    rng = np.random.default_rng(seed)
    a_vec = rng.normal(size=d_out)
    b_vec = rng.normal(size=d_out)
    m1 = np.tensordot(a_vec, b, axes=([0], [0]))  # U diag(C^T a) V^T
    m2 = np.tensordot(b_vec, b, axes=([0], [0]))  # U diag(C^T b) V^T

    # Recover U from M1 @ pinv(M2) = U diag(ratio) U^+
    m2_pinv = np.linalg.pinv(m2, rcond=1e-12)
    eigvals_u, eigvecs_u = np.linalg.eig(m1 @ m2_pinv)
    idx_u = np.argsort(-np.abs(eigvals_u))[:rank]
    u_mat = eigvecs_u[:, idx_u].real
    lambdas_u = eigvals_u[idx_u].real

    # Recover V from M1^T @ pinv(M2^T) = V diag(ratio) V^+, matching each eigenvalue to U
    m2t_pinv = np.linalg.pinv(m2.T, rcond=1e-12)
    eigvals_v, eigvecs_v = np.linalg.eig(m1.T @ m2t_pinv)
    idx_v = np.argsort(-np.abs(eigvals_v))[:rank]
    v_cand = eigvecs_v[:, idx_v].real
    lambdas_v = eigvals_v[idx_v].real

    # Pair V columns to U columns by closest generalized eigenvalue
    used: set[int] = set()
    v_cols: list[np.ndarray] = []
    for lam_u in lambdas_u:
        best_j = min(
            (j for j in range(rank) if j not in used),
            key=lambda j: abs(lambdas_v[j] - lam_u),
        )
        used.add(best_j)
        v_cols.append(v_cand[:, best_j])
    v_mat = np.column_stack(v_cols)

    c_mat = _solve_c_given_uv(b, u_mat, v_mat)
    return _normalize_cp_columns(c_mat, u_mat, v_mat)


def lm_cpd(
    tensor_b: np.ndarray,
    rank: int,
    max_nfev: int = 400,
    seed: int = 0,
    als_warmup: int = 40,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, float]:
    """Overcomplete Kruskal-unique CP decomposition via ALS warmup + Levenberg-Marquardt.

    Handles `min(d1, d2) < rank <= (3d - 2)/2` where Jennrich fails.
    """
    b = np.asarray(tensor_b, dtype=np.float64)
    if b.ndim != 3:
        raise ValueError(f"Expected 3-tensor (d_out, d1, d2), got shape {b.shape}")
    d_out, d1, d2 = b.shape
    b_norm = max(float(np.linalg.norm(b)), 1e-15)
    rng = np.random.default_rng(seed)

    c_mat = rng.normal(0.0, 0.5, size=(d_out, rank))
    u_mat = rng.normal(0.0, 0.5, size=(d1, rank))
    v_mat = rng.normal(0.0, 0.5, size=(d2, rank))

    # Fast ALS warmup to land in a good basin before LM
    b0 = b.reshape(d_out, d1 * d2)
    b1 = np.transpose(b, (1, 0, 2)).reshape(d1, d_out * d2)
    b2 = np.transpose(b, (2, 0, 1)).reshape(d2, d_out * d1)
    for _ in range(als_warmup):
        kr_uv = np.einsum("jr,kr->jkr", u_mat, v_mat).reshape(d1 * d2, rank)
        c_mat = np.linalg.lstsq(kr_uv, b0.T, rcond=None)[0].T
        kr_cv = np.einsum("ar,kr->akr", c_mat, v_mat).reshape(d_out * d2, rank)
        u_mat = np.linalg.lstsq(kr_cv, b1.T, rcond=None)[0].T
        kr_cu = np.einsum("ar,jr->ajr", c_mat, u_mat).reshape(d_out * d1, rank)
        v_mat = np.linalg.lstsq(kr_cu, b2.T, rcond=None)[0].T

    n_c = d_out * rank
    n_u = d1 * rank

    def _unpack(theta: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        c_t = theta[:n_c].reshape(d_out, rank)
        u_t = theta[n_c : n_c + n_u].reshape(d1, rank)
        v_t = theta[n_c + n_u :].reshape(d2, rank)
        return c_t, u_t, v_t

    def _resid(theta: np.ndarray) -> np.ndarray:
        c_t, u_t, v_t = _unpack(theta)
        recon = np.einsum("ar,jr,kr->ajk", c_t, u_t, v_t)
        return (recon - b).ravel()

    x0 = np.concatenate([c_mat.ravel(), u_mat.ravel(), v_mat.ravel()])
    n_res = b.size
    method = "lm" if n_res >= x0.size else "trf"
    res = least_squares(
        _resid, x0, method=method, max_nfev=max_nfev, ftol=1e-14, xtol=1e-14, gtol=1e-14
    )
    c_opt, u_opt, v_opt = _unpack(res.x)
    c_opt, u_opt, v_opt = _normalize_cp_columns(c_opt, u_opt, v_opt)
    rel_err = float(np.linalg.norm(np.einsum("ar,jr,kr->ajk", c_opt, u_opt, v_opt) - b) / b_norm)
    return c_opt, u_opt, v_opt, rel_err


def autodiff_taylor_jet(
    fn: Callable[[Tensor], Tensor],
    dim: int,
    max_degree: int,
    point: Tensor | None = None,
    zero_tol: float = 1e-12,
) -> dict[tuple[int, ...], float]:
    """Extract exact multivariate Taylor coefficients d^alpha f(x0) / alpha! via nested autograd.

    Condition number is O(1) — bypasses ill-conditioned Vandermonde monomial regression.
    Keys are sorted variable-index tuples (e.g. `()` constant, `(0, 2)` for `x_0 * x_2`).
    """
    if max_degree < 0:
        raise ValueError("max_degree must be >= 0")
    x0 = (
        torch.zeros(dim, dtype=torch.float64, requires_grad=True)
        if point is None
        else point.detach().to(dtype=torch.float64).clone().requires_grad_(True)
    )
    val = fn(x0)
    if val.numel() != 1:
        raise ValueError("autodiff_taylor_jet expects a scalar-valued function")

    coeffs: dict[tuple[int, ...], float] = {}
    v0 = float(val.detach().item())
    if abs(v0) > zero_tol:
        coeffs[()] = v0

    # BFS over non-decreasing multi-indices; reuse lower-order derivative graphs cleanly
    level_nodes: list[tuple[tuple[int, ...], Tensor]] = [((), val)]
    for deg in range(1, max_degree + 1):
        next_level: list[tuple[tuple[int, ...], Tensor]] = []
        need_graph = deg < max_degree
        for idx_tuple, expr_node in level_nodes:
            grad_t = torch.autograd.grad(
                expr_node, x0, create_graph=need_graph, retain_graph=True, allow_unused=True
            )[0]
            if grad_t is None:
                continue
            start_i = idx_tuple[-1] if idx_tuple else 0
            for i in range(start_i, dim):
                new_tuple = (*idx_tuple, i)
                deriv_node = grad_t[i]
                # Multi-index factorial alpha! = prod_k (count(k)!)
                counts: dict[int, int] = {}
                for v in new_tuple:
                    counts[v] = counts.get(v, 0) + 1
                alpha_fact = 1
                for cnt in counts.values():
                    alpha_fact *= math.factorial(cnt)
                c_val = float(deriv_node.detach().item()) / float(alpha_fact)
                if abs(c_val) > zero_tol:
                    coeffs[new_tuple] = c_val
                if need_graph:
                    next_level.append((new_tuple, deriv_node))
        level_nodes = next_level
    return coeffs


@dataclass(frozen=True)
class ParametricFactorExtraction:
    """Exact symbolic parametric factors L(s), D(s) and assembled Gram Q(s) = L(s)D(s)L(s)^T."""

    L_expr: sp.Matrix
    D_expr: sp.Matrix
    Q_expr: sp.Matrix
    s_symbol: sp.Symbol
    cleared_denom_poly: sp.Expr
    min_minkowski_gap: float
    max_sample_residual: float
    field: Literal["Q(s)", "Q(sqrt(d))(s)"]


def _chebyshev_basis(u: np.ndarray, deg: int) -> list[np.ndarray]:
    cols = [np.ones_like(u)]
    if deg >= 1:
        cols.append(u.copy())
    for _ in range(2, deg + 1):
        cols.append(2.0 * u * cols[-1] - cols[-2])
    return cols


def _fit_rational_entry_chebyshev(
    s_nodes: np.ndarray,
    y_vals: np.ndarray,
    s_sym: sp.Symbol,
    s_interval: tuple[float, float],
    sigma_est: float,
    max_deg: int,
    max_norm: int,
    gap_ratio: float,
    field_ladder: Sequence[str],
) -> tuple[sp.Expr, float, float, bool]:
    """Fit minimal-degree rational P(s)/R(s) on Chebyshev nodes + pivot norm + exact-int LLL."""
    a, b = float(s_interval[0]), float(s_interval[1])
    u = 2.0 * (s_nodes - a) / (b - a) - 1.0
    # Zero entry fast-path
    if float(np.max(np.abs(y_vals))) <= max(20.0 * sigma_est, 1e-11):
        return sp.Integer(0), float("inf"), float(np.max(np.abs(y_vals))), False

    # Use conservative noise floor matching rational SVD sensitivity
    snap_sigma = max(sigma_est * 50.0, 1e-12)
    sv_tol = max(sigma_est * 1e3, 1e-10)
    resid_gate = max(sigma_est * 1e3, 1e-9)

    for tot_deg in range(0, 2 * max_deg + 1):
        for dq in range(0, min(max_deg, tot_deg) + 1):
            dp = tot_deg - dq
            if dp > max_deg:
                continue
            tp = _chebyshev_basis(u, dp)
            tq = _chebyshev_basis(u, dq)
            mat = np.column_stack(tp + [-y_vals * t for t in tq])
            _, sv, vt = np.linalg.svd(mat, full_matrices=False)
            if sv[0] <= 0.0 or (sv[-1] / sv[0]) > sv_tol:
                continue
            c = vt[-1]
            p_mon = np.asarray(
                np.polynomial.Chebyshev(c[: dp + 1], domain=[a, b])
                .convert(kind=np.polynomial.Polynomial)
                .coef,
                dtype=np.float64,
            )
            r_mon = np.asarray(
                np.polynomial.Chebyshev(c[dp + 1 :], domain=[a, b])
                .convert(kind=np.polynomial.Polynomial)
                .coef,
                dtype=np.float64,
            )
            r_norm_arr, _, r_piv = projective_pivot_normalize(r_mon, zero_tol=1e-10)
            if r_piv == 0.0:
                continue
            p_norm_arr = p_mon / r_piv

            min_gap = float("inf")
            used_sqrt = False
            ok = True

            def _snap_poly(arr: np.ndarray) -> list[sp.Expr]:
                nonlocal min_gap, used_sqrt, ok
                out: list[sp.Expr] = []
                for val in arr:
                    if abs(float(val)) <= max(100.0 * snap_sigma, 1e-9):
                        out.append(sp.Integer(0))
                        continue
                    sres = snap_scalar_field_ladder(
                        float(val),
                        sigma=snap_sigma,
                        max_norm=max_norm,
                        gap_ratio=gap_ratio,
                        field_ladder=field_ladder,
                    )
                    if sres.abstained or sres.expr is None:
                        ok = False
                        return []
                    min_gap = min(min_gap, sres.minkowski_gap)
                    if sres.field == "Q(sqrt(d))":
                        used_sqrt = True
                    out.append(sres.expr)
                return out

            ps = _snap_poly(p_norm_arr)
            rs = _snap_poly(r_norm_arr) if ok else []
            if not ok:
                continue

            p_expr = sum((ps[i] * (s_sym**i) for i in range(len(ps))), sp.Integer(0))
            r_expr = sum((rs[j] * (s_sym**j) for j in range(len(rs))), sp.Integer(0))
            if sp.simplify(r_expr) == 0:
                continue
            rat_expr = sp.cancel(p_expr / r_expr)
            fn_eval = sp.lambdify(s_sym, rat_expr, "numpy")
            evals = np.asarray(fn_eval(s_nodes), dtype=np.float64)
            max_err = float(np.max(np.abs(evals - y_vals)))
            if max_err <= resid_gate:
                return rat_expr, min_gap, max_err, used_sqrt

    raise ValueError(
        f"Failed rational extraction up to max_deg={max_deg} at sigma_est={sigma_est:.2e}"
    )


def extract_parametric_factors_chebyshev(
    L_fn: Callable[[np.ndarray], np.ndarray],
    D_fn: Callable[[np.ndarray], np.ndarray],
    s_interval: tuple[float, float],
    sigma_est: float,
    max_deg: int = 3,
    n_nodes: int = 25,
    max_norm: int = 200,
    gap_ratio: float = 5.0,
    param_name: str = "s",
    field_ladder: Sequence[str] = ("Q", "Q_sqrt"),
) -> ParametricFactorExtraction:
    """White-box Chebyshev rational SVD + exact-int LLL directly on CertificateHead L(s), D(s).

    Extracts low-degree L(s), D(s) directly before symbolic Q(s) = L(s)D(s)L(s)^T assembly,
    avoiding rational degree blowup and conditioning collapse of entrywise Q(s) fitting.
    """
    a, b = float(s_interval[0]), float(s_interval[1])
    if not (b > a):
        raise ValueError(f"s_interval must satisfy a < b, got {s_interval}")
    k = np.arange(1, n_nodes + 1, dtype=np.float64)
    s_nodes = 0.5 * (a + b) + 0.5 * (b - a) * np.cos(np.pi * (2.0 * k - 1.0) / (2.0 * n_nodes))

    l_samples = np.asarray(L_fn(s_nodes), dtype=np.float64)
    d_samples = np.asarray(D_fn(s_nodes), dtype=np.float64)
    if l_samples.ndim != 3 or d_samples.ndim != 2:
        raise ValueError(
            f"Expected L_fn -> (K, m, r) and D_fn -> (K, r); "
            f"got {l_samples.shape} and {d_samples.shape}"
        )
    _, m_dim, rank = l_samples.shape
    if d_samples.shape != (n_nodes, rank):
        raise ValueError(
            f"D_fn shape {d_samples.shape} does not match (n_nodes={n_nodes}, rank={rank})"
        )

    s_sym = sp.Symbol(param_name)
    l_mat = sp.zeros(m_dim, rank)
    d_entries: list[sp.Expr] = []
    min_gap = float("inf")
    max_resid = 0.0
    any_sqrt = False

    for i in range(m_dim):
        for j in range(rank):
            entry_vals = l_samples[:, i, j]
            expr, gap, err, used_sq = _fit_rational_entry_chebyshev(
                s_nodes,
                entry_vals,
                s_sym,
                s_interval,
                sigma_est,
                max_deg=max_deg,
                max_norm=max_norm,
                gap_ratio=gap_ratio,
                field_ladder=field_ladder,
            )
            l_mat[i, j] = expr
            min_gap = min(min_gap, gap)
            max_resid = max(max_resid, err)
            any_sqrt = any_sqrt or used_sq

    for j in range(rank):
        expr, gap, err, used_sq = _fit_rational_entry_chebyshev(
            s_nodes,
            d_samples[:, j],
            s_sym,
            s_interval,
            sigma_est,
            max_deg=max_deg,
            max_norm=max_norm,
            gap_ratio=gap_ratio,
            field_ladder=field_ladder,
        )
        d_entries.append(expr)
        min_gap = min(min_gap, gap)
        max_resid = max(max_resid, err)
        any_sqrt = any_sqrt or used_sq

    d_mat = sp.diag(*d_entries)
    q_mat = sp.simplify(l_mat * d_mat * l_mat.T)

    # Compute exact square-denominator clearing polynomial M(s) = lcm_i(b_i(s) * q_i(s))^2
    lcm_den: sp.Expr = sp.Integer(1)
    for j in range(rank):
        _, b_j = sp.fraction(sp.together(d_entries[j]))
        q_j: sp.Expr = sp.Integer(1)
        for i in range(m_dim):
            _, den_ij = sp.fraction(sp.together(l_mat[i, j]))
            q_j = sp.lcm(q_j, den_ij)
        lcm_den = sp.lcm(lcm_den, sp.expand(b_j * q_j))
    cleared_denom_poly = sp.factor(lcm_den**2)

    field: Literal["Q(s)", "Q(sqrt(d))(s)"] = "Q(sqrt(d))(s)" if any_sqrt else "Q(s)"
    return ParametricFactorExtraction(
        L_expr=l_mat,
        D_expr=d_mat,
        Q_expr=q_mat,
        s_symbol=s_sym,
        cleared_denom_poly=cleared_denom_poly,
        min_minkowski_gap=min_gap,
        max_sample_residual=max_resid,
        field=field,
    )


def sympy_to_sexpr(expr: sp.Basic) -> str:
    """Serialize a SymPy expression into strictly binary `MathLang` S-expression syntax."""
    if isinstance(expr, sp.Integer):
        val = int(expr)
        return f"(neg {-val})" if val < 0 else str(val)
    if isinstance(expr, sp.Rational):
        p, q = int(expr.p), int(expr.q)
        if q == 1:
            return f"(neg {-p})" if p < 0 else str(p)
        p_s = f"(neg {-p})" if p < 0 else str(p)
        return f"(rat {p_s} {q})"
    if isinstance(expr, sp.Symbol):
        return expr.name
    if isinstance(expr, sp.Add):
        acc = sympy_to_sexpr(expr.args[0])
        for arg in expr.args[1:]:
            acc = f"(+ {acc} {sympy_to_sexpr(arg)})"
        return acc
    if isinstance(expr, sp.Mul):
        if expr.args[0] == sp.Integer(-1) and len(expr.args) == 2:
            return f"(neg {sympy_to_sexpr(expr.args[1])})"
        acc = sympy_to_sexpr(expr.args[0])
        for arg in expr.args[1:]:
            acc = f"(* {acc} {sympy_to_sexpr(arg)})"
        return acc
    if isinstance(expr, sp.Pow):
        base, exp = expr.args
        if exp == sp.Integer(2):
            return f"(sq {sympy_to_sexpr(base)})"
        if isinstance(exp, sp.Integer) and int(exp) < 0:
            denom = sympy_to_sexpr(base ** (-int(exp)))
            return f"(/ 1 {denom})"
        return f"(pow {sympy_to_sexpr(base)} {sympy_to_sexpr(exp)})"
    if hasattr(expr, "func") and expr.args:
        fname = expr.func.__name__.lower()
        if fname == "matmul" and len(expr.args) > 2:
            acc = sympy_to_sexpr(expr.args[0])
            for arg in expr.args[1:]:
                acc = f"(matmul {acc} {sympy_to_sexpr(arg)})"
            return acc
        args = " ".join(sympy_to_sexpr(a) for a in expr.args)
        return f"({fname} {args})"
    return str(expr)


def _quadratic_matrix_to_sympy(q_sym: sp.Matrix, basis_names: Sequence[str]) -> sp.Expr:
    syms = [sp.Symbol(name) for name in basis_names]
    v = sp.Matrix(syms)
    return sp.expand((v.T * q_sym * v)[0])


def extract_to_ir(
    *,
    target_id: str,
    target_class: Literal[
        "matrix_invariant",
        "graph_bound",
        "sos_certificate",
        "parametric_pep_sos",
        "tensor_factorization",
        "tropical_pl",
    ],
    quantified_domain: QuantifiedDomain,
    sigma_est: float,
    polish_tier: Literal[
        "fp32_only", "fp64_lbfgs", "mpmath_50", "rust_f128", "exact_symbolic"
    ] = "fp64_lbfgs",
    monomial_basis: Sequence[str] = (),
    exact_expr: sp.Expr | None = None,
    q_matrix_fp64: np.ndarray | None = None,
    parametric_factors: ParametricFactorExtraction | None = None,
    polish_report: PolishReport | None = None,
    max_norm: int = 200,
    gap_ratio: float = 5.0,
    guard_ast_sexpr: str | None = None,
    metadata: dict[str, Any] | None = None,
) -> Neural2LeanIRv1:
    """Assemble and validate a canonical Stage 2 -> Stage 3 `Neural2LeanIRv1` artifact."""
    tier = polish_report.tier if polish_report is not None else polish_tier
    eff_sigma = polish_report.sigma_est if polish_report is not None else sigma_est
    min_gap: float | None = None
    field: Literal["Q", "Q(sqrt(d))", "Q(s)", "Q(sqrt(d))(s)", "Q(zeta_n)"] = "Q"
    cert = CertificatePayload(kind="none")
    ast_sexpr: str

    if parametric_factors is not None:
        field = parametric_factors.field
        min_gap = parametric_factors.min_minkowski_gap
        m_dim, rank = parametric_factors.L_expr.shape
        l_str = [
            [str(sp.cancel(parametric_factors.L_expr[i, j])) for j in range(rank)]
            for i in range(m_dim)
        ]
        d_str = [str(sp.cancel(parametric_factors.D_expr[j, j])) for j in range(rank)]
        q_str = [
            [str(sp.cancel(parametric_factors.Q_expr[i, j])) for j in range(m_dim)]
            for i in range(m_dim)
        ]
        cert = CertificatePayload(
            kind="parametric_gram_qs",
            Q_rat_expr=q_str,
            L_exact=l_str,
            D_exact=d_str,
            cleared_denom_poly=str(parametric_factors.cleared_denom_poly),
            free_params=[parametric_factors.s_symbol.name],
        )
        if exact_expr is not None:
            ast_sexpr = sympy_to_sexpr(exact_expr)
        elif monomial_basis and len(monomial_basis) == m_dim:
            ast_sexpr = sympy_to_sexpr(
                _quadratic_matrix_to_sympy(parametric_factors.Q_expr, monomial_basis)
            )
        else:
            ast_sexpr = f"(>= (quad_form {parametric_factors.s_symbol.name}) 0)"

    elif q_matrix_fp64 is not None:
        q_arr = np.asarray(q_matrix_fp64, dtype=np.float64)
        q_arr = 0.5 * (q_arr + q_arr.T)
        n = q_arr.shape[0]
        tri_vals = [q_arr[i, j] for i in range(n) for j in range(i, n)]
        snapped, q_gap = snap_vector_rational(
            tri_vals, sigma=eff_sigma, max_norm=max_norm, gap_ratio=gap_ratio
        )
        if snapped is None:
            raise ValueError(
                f"Rational snapping of Q_matrix abstained "
                f"(sigma={eff_sigma:.2e}, gap={q_gap:.2f})"
            )
        min_gap = q_gap
        q_sym = sp.zeros(n, n)
        idx = 0
        for i in range(n):
            for j in range(i, n):
                q_sym[i, j] = q_sym[j, i] = snapped[idx]
                idx += 1

        q_str = [[str(q_sym[i, j]) for j in range(n)] for i in range(n)]
        l_str_opt: list[list[str]] | None = None
        d_str_opt: list[str] | None = None
        min_eig_num = float(np.min(np.linalg.eigvalsh(np.array(q_sym.tolist(), dtype=np.float64))))
        try:
            l_rat, d_rat = q_sym.LDLdecomposition()
            l_str_opt = [[str(l_rat[i, j]) for j in range(n)] for i in range(n)]
            d_str_opt = [str(d_rat[i, i]) for i in range(n)]
        except ValueError:
            # Indefinite/boundary rank-deficient Q: defer to Stage 3 facial reduction.
            l_str_opt = None
            d_str_opt = None

        cert = CertificatePayload(
            kind="constant_gram_q",
            Q_rat_expr=q_str,
            L_exact=l_str_opt,
            D_exact=d_str_opt,
            boundary_psd_min_eig=str(sp.Rational(min_eig_num).limit_denominator(1000))
            if abs(min_eig_num) > 1e-12
            else "0",
        )
        if exact_expr is not None:
            ast_sexpr = sympy_to_sexpr(exact_expr)
        elif monomial_basis and len(monomial_basis) == n:
            ast_sexpr = sympy_to_sexpr(_quadratic_matrix_to_sympy(q_sym, monomial_basis))
        else:
            default_basis = [f"z_{i}" for i in range(n)]
            ast_sexpr = sympy_to_sexpr(_quadratic_matrix_to_sympy(q_sym, default_basis))

    elif exact_expr is not None:
        ast_sexpr = sympy_to_sexpr(exact_expr)
        if any(
            isinstance(a, sp.Pow) and a.exp == sp.Rational(1, 2)
            for a in sp.preorder_traversal(exact_expr)
        ):
            field = "Q(sqrt(d))"
        elif any(isinstance(a, sp.cos) for a in sp.preorder_traversal(exact_expr)):
            field = "Q(zeta_n)"
        min_gap = float("inf")
    else:
        raise ValueError(
            "extract_to_ir needs exact_expr, q_matrix_fp64, or parametric_factors"
        )

    finite_gap = None if (min_gap is None or math.isinf(min_gap)) else float(min_gap)
    audit = PrecisionAudit(
        polish_tier=tier,
        sigma_est=float(eff_sigma),
        min_minkowski_gap=finite_gap,
        spurious_guard_passed=True,
    )
    return Neural2LeanIRv1(
        target_id=target_id,
        target_class=target_class,
        quantified_domain=quantified_domain,
        field=field,
        ast_sexpr=ast_sexpr,
        monomial_basis=list(monomial_basis),
        certificate_payload=cert,
        precision_audit=audit,
        guard_ast_sexpr=guard_ast_sexpr,
        metadata=dict(metadata) if metadata is not None else {},
    )


__all__ = [
    "ParametricFactorExtraction",
    "autodiff_taylor_jet",
    "contract_bilinear_readout",
    "extract_parametric_factors_chebyshev",
    "extract_to_ir",
    "jennrich_cpd",
    "lm_cpd",
    "sympy_to_sexpr",
]
