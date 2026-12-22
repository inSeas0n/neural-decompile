"""Exact rational SOS projection, boundary facial reduction, parametric Q(s) LDL^T,
square-denominator clearing, and univariate Markov-Lukacs / Bernstein-Polya certification.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

import numpy as np
import sympy as sp

from neural_decompile.ir import CertificatePayload


class NegativePivotError(ValueError):
    """Raised when an exact Gram matrix has a strictly negative pivot (infeasible certificate)."""

    def __init__(self, message: str, pivot_value: Any, pivot_index: int) -> None:
        super().__init__(message)
        self.pivot_value = pivot_value
        self.pivot_index = pivot_index


@dataclass(frozen=True)
class UnivariatePositivityCert:
    """Exact rational nonnegativity certificate for a univariate polynomial on an interval."""

    poly_expr: sp.Expr
    param_sym: sp.Symbol
    interval: tuple[sp.Rational, sp.Rational | None]
    method: str  # "constant" | "bernstein_polya" | "sqf_bernstein" | "markov_lukacs"
    scale_denom: sp.Integer
    sqf_square_part: sp.Expr
    terms: list[tuple[sp.Rational, int, int]]  # (coeff >= 0, pow of (s - a), pow of (b - s) or 0)
    verified: bool


@dataclass
class RationalSOSCertificate:
    """Exact rational or parametric-rational SOS certificate ready for Lean 4 emission."""

    poly_expr: sp.Expr
    monomial_basis: list[sp.Expr]
    Q_exact: sp.Matrix
    L_exact: sp.Matrix  # m x r matrix such that Q_exact = L_exact * diag(D_exact) * L_exact.T
    D_exact: list[sp.Expr]  # length r positive (or interval-nonnegative) diagonal weights
    reduced_basis_U: sp.Matrix
    nullspace_V: sp.Matrix | None
    cleared_denom_poly: sp.Expr  # M(s) = B(s)^2 (or positive integer M for constant Q)
    cleared_denom_root: sp.Expr  # B(s) such that M(s) = B(s)^2 (or sqrt-free scalar for const)
    cleared_weights: list[sp.Expr]  # \tilde{a}_i(s) >= 0 on interval
    cleared_linear_forms: list[sp.Expr]  # \tilde{\ell}_i(s, x) in Z[s, x]
    markov_lukacs_certs: list[UnivariatePositivityCert] = field(default_factory=list)
    is_parametric: bool = False
    free_params: list[str] = field(default_factory=list)
    verified_exact_identity: bool = False

    def to_certificate_payload(self) -> CertificatePayload:
        """Convert into the locked `neural2lean-ir-v1` `CertificatePayload`."""
        kind = "parametric_gram_qs" if self.is_parametric else "constant_gram_q"
        q_str = [
            [str(sp.cancel(self.Q_exact[i, j])) for j in range(self.Q_exact.cols)]
            for i in range(self.Q_exact.rows)
        ]
        l_str = [
            [str(sp.cancel(self.L_exact[i, j])) for j in range(self.L_exact.cols)]
            for i in range(self.L_exact.rows)
        ]
        d_str = [str(sp.cancel(d)) for d in self.D_exact]
        return CertificatePayload(
            kind=kind,  # type: ignore[arg-type]
            Q_rat_expr=q_str,
            L_exact=l_str,
            D_exact=d_str,
            cleared_denom_poly=str(sp.factor(self.cleared_denom_poly)),
            free_params=list(self.free_params),
        )


def _svec_upper_indices(m: int) -> list[tuple[int, int]]:
    return [(i, j) for i in range(m) for j in range(i, m)]


def sym_to_svec_u(Q: sp.Matrix) -> sp.Matrix:
    """Vectorize symmetric m x m matrix into upper-triangular column vector of length m(m+1)/2."""
    m = Q.rows
    if m != Q.cols:
        raise ValueError(f"Expected square matrix, got {Q.rows}x{Q.cols}")
    return sp.Matrix([Q[i, j] for i, j in _svec_upper_indices(m)])


def svec_u_to_sym(x: sp.Matrix, m: int) -> sp.Matrix:
    """Reconstruct symmetric m x m matrix from upper-triangular vector x."""
    Q = sp.zeros(m, m)
    for k, (i, j) in enumerate(_svec_upper_indices(m)):
        Q[i, j] = x[k, 0]
        Q[j, i] = x[k, 0]
    return Q


def _frobenius_weight_matrix(m: int) -> sp.Matrix:
    """Diagonal matrix W = diag(1 on diag, 1/2 off-diag) so ||Q||_F^2 = x^T W^{-1} x over QQ."""
    entries = [sp.Integer(1) if i == j else sp.Rational(1, 2) for i, j in _svec_upper_indices(m)]
    return sp.diag(*entries)


def exact_frobenius_project(
    Q_tilde: sp.Matrix,
    A_constraints: sp.Matrix,
    p_rhs: sp.Matrix,
) -> sp.Matrix:
    """Exact Frobenius-orthogonal projection onto {Q in S^m : A * svec_u(Q) = p_rhs}.

    Uses W = diag(1 on diag, 1/2 off-diag) so the normal equations
        x_proj = x_tilde - W A^T (A W A^T)^{-1} (A x_tilde - p_rhs)
    live strictly in QQ (or QQ(s)) with zero irrational sqrt(2) factors and satisfy
    ||Q_proj - Q*||_F <= ||Q_tilde - Q*||_F for every Q* in the affine subspace.
    """
    m = Q_tilde.rows
    x_tilde = sym_to_svec_u(Q_tilde)
    W = _frobenius_weight_matrix(m)

    # Drop any linearly dependent constraint rows over the exact ground field
    _, pivot_rows = A_constraints.T.rref()
    A_ind = A_constraints.extract(list(pivot_rows), list(range(A_constraints.cols)))
    p_ind = p_rhs.extract(list(pivot_rows), [0])

    residual = A_ind * x_tilde - p_ind
    if all(sp.cancel(r) == 0 for r in residual):
        return Q_tilde

    gram = A_ind * W * A_ind.T
    nu = gram.LUsolve(residual)
    x_proj = x_tilde - W * A_ind.T * nu
    x_proj = x_proj.applyfunc(sp.cancel)
    Q_proj = svec_u_to_sym(x_proj, m)

    # Verify exact feasibility of all original constraints
    full_res = (A_constraints * sym_to_svec_u(Q_proj) - p_rhs).applyfunc(sp.cancel)
    if any(r != 0 for r in full_res):
        raise ValueError(f"Affine constraint system inconsistent; residual={list(full_res)}")
    return Q_proj


def _build_poly_gram_constraints(
    monomial_basis: list[sp.Expr],
    p_rhs: sp.Expr,
    poly_vars: list[sp.Symbol],
    U_basis: sp.Matrix | None = None,
) -> tuple[sp.Matrix, sp.Matrix]:
    """Build exact linear system A * svec_u(R) = rhs for z^T (U R U^T) z == p_rhs."""
    z = sp.Matrix(monomial_basis)
    z_eff = z if U_basis is None else (U_basis.T * z)
    r = z_eff.rows
    idx_pairs = _svec_upper_indices(r)

    # Collect every monomial in poly_vars appearing in z_eff * z_eff^T or p_rhs
    p_poly = sp.Poly(sp.expand(p_rhs), *poly_vars)
    monom_set: set[tuple[int, ...]] = set(p_poly.monoms())
    pair_polys: list[sp.Poly] = []
    for i, j in idx_pairs:
        coeff_mult = 1 if i == j else 2
        prod_poly = sp.Poly(sp.expand(coeff_mult * z_eff[i] * z_eff[j]), *poly_vars)
        pair_polys.append(prod_poly)
        monom_set.update(prod_poly.monoms())

    monom_list = sorted(monom_set)
    A = sp.zeros(len(monom_list), len(idx_pairs))
    b = sp.zeros(len(monom_list), 1)
    for row_i, monom in enumerate(monom_list):
        b[row_i, 0] = p_poly.coeff_monomial(monom)
        for col_j, prod_poly in enumerate(pair_polys):
            c = prod_poly.coeff_monomial(monom)
            if c != 0:
                A[row_i, col_j] = sp.cancel(c)
    return A, b


def _snap_float_to_rational(val: float, max_denom: int = 10_000) -> sp.Rational:
    f = Fraction(float(val)).limit_denominator(max_denom)
    return sp.Rational(f.numerator, f.denominator)


def _simplest_rational_in_interval(val: float, tol: float, max_denom: int = 1000) -> sp.Rational:
    """Return the smallest-denominator rational in [val - tol, val + tol]."""
    lo = Fraction(val - tol).limit_denominator(max_denom * 10)
    hi = Fraction(val + tol).limit_denominator(max_denom * 10)
    if lo > hi:
        lo, hi = hi, lo
    # Fast check if an integer lies inside [lo, hi]
    n_lo = int(sp.ceiling(sp.Rational(lo.numerator, lo.denominator)))
    n_hi = int(sp.floor(sp.Rational(hi.numerator, hi.denominator)))
    if n_lo <= n_hi:
        best_int = min(range(n_lo, n_hi + 1), key=lambda n: abs(n - val))
        return sp.Rational(best_int, 1)
    # Check small denominators in increasing order (guaranteed minimal denominator!)
    for q in range(2, max_denom + 1):
        p = round(val * q)
        if lo <= Fraction(p, q) <= hi:
            return sp.Rational(p, q)
    f = Fraction(val).limit_denominator(max_denom)
    return sp.Rational(f.numerator, f.denominator)


def _snap_nullspace_exact(
    Q_float: np.ndarray,
    null_tol: float = 1e-3,
    max_denom: int = 1000,
) -> sp.Matrix | None:
    """Detect approximate zero-eigenvalue subspace and snap its RREF basis to exact QQ."""
    Q_sym = 0.5 * (Q_float + Q_float.T)
    vals, vecs = np.linalg.eigh(Q_sym)
    null_idx = [i for i, v in enumerate(vals) if v < null_tol]
    if not null_idx:
        return None
    V_num = vecs[:, null_idx]  # m x k

    # Row-reduced echelon form on V_num^T to get canonical gauge-free nullbasis before snapping
    k = V_num.shape[1]
    V_T = V_num.T.copy()  # k x m
    row = 0
    for col in range(V_T.shape[1]):
        if row >= k:
            break
        rel_idx = int(np.argmax(np.abs(V_T[row:, col])))
        best_row = row + rel_idx
        if abs(V_T[best_row, col]) < 1e-6:
            continue
        V_T[[row, best_row]] = V_T[[best_row, row]]
        V_T[row] = V_T[row] / V_T[row, col]
        for r2 in range(k):
            if r2 != row:
                V_T[r2] -= V_T[r2, col] * V_T[row]
        row += 1

    snap_tol = max(2e-3, 2.0 * null_tol)
    V_rat_rows = [
        [
            _simplest_rational_in_interval(float(V_T[r, c]), tol=snap_tol, max_denom=max_denom)
            for c in range(V_T.shape[1])
        ]
        for r in range(row)
    ]
    if not V_rat_rows:
        return None
    return sp.Matrix(V_rat_rows).T  # m x k_eff


def _exact_pivoted_ldl(
    R: sp.Matrix,
    is_parametric: bool = False,
) -> tuple[sp.Matrix, list[sp.Expr]]:
    """Exact symmetric pivoted LDL^T over QQ or QQ(s).

    Returns (L_full, D_list) where L_full has shape (r, rank) and
        R == L_full * diag(D_list) * L_full.T
    identically. For constant QQ matrices, raises NegativePivotError if any
    diagonal pivot is negative or if an off-diagonal survives a zero diagonal.
    """
    r = R.rows
    M = R.applyfunc(sp.cancel)
    perm = list(range(r))
    L_cols: list[sp.Matrix] = []
    D_vals: list[sp.Expr] = []

    for k in range(r):
        # Find best nonzero diagonal pivot in M[k:, k:]
        pivot_rel: int | None = None
        if not is_parametric:
            best_val: sp.Expr | None = None
            for idx in range(k, r):
                d_val = sp.cancel(M[idx, idx])
                if d_val < 0:
                    raise NegativePivotError(
                        f"Negative diagonal pivot {d_val} at index {perm[idx]}",
                        pivot_value=d_val,
                        pivot_index=perm[idx],
                    )
                if d_val > 0 and (best_val is None or d_val > best_val):
                    best_val = d_val
                    pivot_rel = idx
        else:

            def _rat_complexity(expr: sp.Expr) -> tuple[int, int]:
                num, den = sp.fraction(sp.together(sp.cancel(expr)))
                n_deg = sp.Poly(sp.expand(num)).total_degree() if num.free_symbols else 0
                d_deg = sp.Poly(sp.expand(den)).total_degree() if den.free_symbols else 0
                return (n_deg + d_deg, len(str(expr)))

            best_key: tuple[int, int] | None = None
            for idx in range(k, r):
                cand = sp.cancel(M[idx, idx])
                if cand != 0:
                    key = _rat_complexity(cand)
                    if best_key is None or key < best_key:
                        best_key = key
                        pivot_rel = idx

        if pivot_rel is None:
            # Remaining diagonal is zero; check remaining block is identically zero
            for i in range(k, r):
                for j in range(i + 1, r):
                    off = sp.cancel(M[i, j])
                    if off != 0:
                        raise NegativePivotError(
                            f"Indefinite 2x2 zero-diagonal block with off-diagonal {off}",
                            pivot_value=-abs(off) if not is_parametric else off,
                            pivot_index=perm[i],
                        )
            break

        if pivot_rel != k:
            M.row_swap(k, pivot_rel)
            M.col_swap(k, pivot_rel)
            perm[k], perm[pivot_rel] = perm[pivot_rel], perm[k]

        piv = sp.cancel(M[k, k])
        D_vals.append(piv)

        # Build column vector in ORIGINAL row ordering
        col_perm = [sp.Integer(0)] * r
        col_perm[k] = sp.Integer(1)
        for i in range(k + 1, r):
            col_perm[i] = sp.cancel(M[i, k] / piv)

        # Unpermute into original coordinates
        col_orig = [sp.Integer(0)] * r
        for pos, orig_idx in enumerate(perm):
            col_orig[orig_idx] = col_perm[pos]
        L_cols.append(sp.Matrix(col_orig))

        # Schur complement update on trailing submatrix
        for i in range(k + 1, r):
            lik = col_perm[i]
            if lik == 0:
                continue
            for j in range(i, r):
                ljk = col_perm[j]
                if ljk == 0:
                    continue
                val = sp.cancel(M[i, j] - lik * piv * ljk)
                M[i, j] = val
                M[j, i] = val

    if not L_cols:
        return sp.zeros(r, 0), []
    L_full = sp.Matrix.hstack(*L_cols)
    return L_full, D_vals


def _bernstein_coeffs_on_interval(
    poly: sp.Expr,
    s: sp.Symbol,
    a: sp.Rational,
    b: sp.Rational,
    deg: int,
) -> list[sp.Rational]:
    """Compute exact Bernstein coefficients c_k >= 0 such that
    poly(s) * (b - a)^deg == sum_{k=0}^deg c_k * (s - a)^k * (b - s)^(deg - k).
    """
    t = sp.Symbol("_t_bern")
    # Substitute s = a + (b - a) * t => poly(a + (b - a) t) = sum_j p_j t^j
    # Multiply by (b - a)^deg so polynomial in u = t / (1 - t) recovers exact coeffs!
    span = b - a
    p_t = sp.Poly(sp.expand(poly.subs(s, a + span * t)), t, domain="QQ")
    # Express in basis t^k (1 - t)^(deg - k) using u = t/(1-t):
    # (1 - t)^deg * p_t(t) = (1 + u)^(-deg) ... equivalently substitute t = u / (1 + u):
    # (1 + u)^deg * p_t(u / (1 + u)) = sum_{k=0}^deg c_k * u^k!
    u = sp.Symbol("_u_bern")
    q_u = sp.Poly(
        sp.expand(sp.cancel((1 + u) ** deg * p_t.as_expr().subs(t, u / (1 + u)))),
        u,
        domain="QQ",
    )
    return [sp.Rational(q_u.coeff_monomial(u**k)) for k in range(deg + 1)]


def markov_lukacs_certify_univariate(
    poly_expr: sp.Expr,
    param_sym: sp.Symbol,
    interval: tuple[int | float | sp.Rational, int | float | sp.Rational | None] = (0, 1),
    max_elevation: int = 24,
) -> UnivariatePositivityCert:
    """Certify poly_expr(s) >= 0 on interval [a, b] (or [a, oo)) with an exact rational witness.

    Uses exact square-free factorization (pulling out squared factors automatically) followed by
    exact Bernstein-Polya elevation on [a, b]:
        scale_denom * sqf_free(s) == sum_k c_k * (s - a)^k * (b - s)^(N - k), c_k >= 0,
    or shifted nonnegative-coefficient representation on [a, oo).
    """
    a = sp.nsimplify(interval[0], rational=True)
    b = None if interval[1] is None else sp.nsimplify(interval[1], rational=True)
    expr = sp.expand(poly_expr)
    poly = sp.Poly(expr, param_sym, domain="QQ")

    if poly.degree() <= 0:
        val = sp.Rational(poly.eval(0))
        if val < 0:
            raise NegativePivotError(
                f"Negative constant polynomial weight {val}", pivot_value=val, pivot_index=0
            )
        return UnivariatePositivityCert(
            poly_expr=expr,
            param_sym=param_sym,
            interval=(a, b),
            method="constant",
            scale_denom=sp.Integer(1),
            sqf_square_part=sp.Integer(1),
            terms=[(val, 0, 0)],
            verified=True,
        )

    # Pull out exact even-multiplicity (square) factors over QQ
    content, factors = sp.sqf_list(expr, param_sym)
    sq_part = sp.Integer(1)
    rem_expr = sp.Rational(content)
    for fac, mult in factors:
        q_mult, r_mult = divmod(mult, 2)
        if q_mult > 0:
            sq_part *= fac**q_mult
        if r_mult == 1:
            rem_expr *= fac
    rem_expr = sp.expand(rem_expr)
    rem_poly = sp.Poly(rem_expr, param_sym, domain="QQ")

    # Quick sign check at interior midpoint (rejects negative polynomials immediately)
    test_pt = (a + b) / 2 if b is not None else (a + 1)
    if sp.Rational(rem_poly.eval(test_pt)) < 0:
        raise NegativePivotError(
            f"Parametric weight {expr} is negative at s={test_pt}: {rem_poly.eval(test_pt)}",
            pivot_value=rem_poly.eval(test_pt),
            pivot_index=0,
        )

    if b is None:
        # Half-line [a, oo): expand in shifted variable u = s - a
        u = sp.Symbol("_u_half")
        shifted = sp.Poly(sp.expand(rem_expr.subs(param_sym, a + u)), u, domain="QQ")
        coeffs = [sp.Rational(shifted.coeff_monomial(u**k)) for k in range(shifted.degree() + 1)]
        if all(c >= 0 for c in coeffs):
            terms = [(c, k, 0) for k, c in enumerate(coeffs) if c > 0]
            recon = sp.expand(sq_part**2 * sum(c * (param_sym - a) ** k for c, k, _ in terms))
            return UnivariatePositivityCert(
                poly_expr=expr,
                param_sym=param_sym,
                interval=(a, None),
                method="markov_lukacs",
                scale_denom=sp.Integer(1),
                sqf_square_part=sq_part,
                terms=terms,
                verified=(sp.expand(recon - expr) == 0),
            )
        # Check whether rem_poly has any real root > a
        real_roots = rem_poly.count_roots(a, None)
        if real_roots > 0:
            raise NegativePivotError(
                f"Parametric weight {expr} changes sign on ({a}, oo)",
                pivot_value=expr,
                pivot_index=0,
            )
        raise ValueError(
            f"Univariate polynomial {rem_expr} on [{a}, oo) requires SOS completing-the-square"
        )

    # Bounded interval [a, b]: check sign changes on (a, b)
    # Strip boundary factors (s - a) and (b - s) cleanly before Bernstein elevation
    pow_a = 0
    pow_b = 0
    while rem_poly.degree() > 0 and rem_poly.eval(a) == 0:
        rem_poly = sp.Poly(sp.exquo(rem_poly.as_expr(), param_sym - a), param_sym, domain="QQ")
        pow_a += 1
    while rem_poly.degree() > 0 and rem_poly.eval(b) == 0:
        rem_poly = sp.Poly(sp.exquo(rem_poly.as_expr(), b - param_sym), param_sym, domain="QQ")
        pow_b += 1

    # Verify non-negativity at endpoints and zero odd-multiplicity roots inside (a, b)
    if sp.Rational(rem_poly.eval(a)) < 0 or sp.Rational(rem_poly.eval(b)) < 0:
        raise NegativePivotError(
            f"Parametric weight {expr} is negative at boundary of [{a}, {b}]",
            pivot_value=expr,
            pivot_index=0,
        )
    if rem_poly.degree() > 0 and rem_poly.count_roots(a, b) > 0:
        raise NegativePivotError(
            f"Parametric weight {expr} has a sign-changing root inside ({a}, {b})",
            pivot_value=expr,
            pivot_index=0,
        )

    deg_raw = rem_poly.degree()
    base_deg = max(int(deg_raw), 0) if deg_raw != sp.oo and deg_raw != -sp.oo else 0
    span = b - a
    for elev in range(max_elevation + 1):
        deg = base_deg + elev
        b_coeffs = _bernstein_coeffs_on_interval(rem_poly.as_expr(), param_sym, a, b, deg)
        if all(c >= 0 for c in b_coeffs):
            terms = [(c, pow_a + k, pow_b + (deg - k)) for k, c in enumerate(b_coeffs) if c > 0]
            # Identity: span^deg * expr == sq_part^2 * sum c * (s - a)^pa * (b - s)^pb
            scale_expr = span**deg
            # Clear fractional span if needed
            scale_num, scale_den = sp.fraction(scale_expr)
            if scale_den != 1:
                terms = [(c * scale_den, pa, pb) for c, pa, pb in terms]
                scale_int = sp.Integer(scale_num)
            else:
                scale_int = sp.Integer(scale_num)
            recon = sp.expand(
                sq_part**2
                * sum(c * (param_sym - a) ** pa * (b - param_sym) ** pb for c, pa, pb in terms)
            )
            verified = sp.expand(recon - scale_int * expr) == 0
            return UnivariatePositivityCert(
                poly_expr=expr,
                param_sym=param_sym,
                interval=(a, b),
                method="sqf_bernstein" if sq_part != 1 else "bernstein_polya",
                scale_denom=scale_int,
                sqf_square_part=sq_part,
                terms=terms,
                verified=verified,
            )

    raise ValueError(
        f"Bernstein-Polya elevation exceeded max_elevation={max_elevation} for {expr} on [{a}, {b}]"
    )


def _clear_denominators_square_trick(
    poly_expr: sp.Expr,
    monomial_basis: list[sp.Expr],
    L_full: sp.Matrix,
    D_vals: list[sp.Expr],
    param_sym: sp.Symbol | None,
    param_interval: tuple[int | float | sp.Rational, int | float | sp.Rational | None],
) -> tuple[sp.Expr, sp.Expr, list[sp.Expr], list[sp.Expr], list[UnivariatePositivityCert], bool]:
    """Apply the square-denominator clearing trick:
        D_i(s) * ell_i(s, x)^2 = [a_i(s) b_i(s) / (b_i(s) q_i(s))^2] * ell_tilde_i(s, x)^2
    Multiply by M(s) = B(s)^2 where B(s) = lcm_i(b_i(s) q_i(s)) so M(s) is automatically
    a perfect square (> 0 whenever B(s) != 0) and every cleared weight a_tilde_i(s) is
    certified >= 0 on param_interval.
    """
    z = sp.Matrix(monomial_basis)
    r = len(D_vals)

    if r == 0:
        verified = sp.expand(poly_expr) == 0
        return sp.Integer(1), sp.Integer(1), [], [], [], verified

    a_list: list[sp.Expr] = []
    b_list: list[sp.Expr] = []
    q_list: list[sp.Expr] = []
    l_tilde_list: list[sp.Expr] = []

    for i in range(r):
        di = sp.cancel(D_vals[i])
        ai, bi = sp.fraction(sp.together(di))
        # Ensure integer polynomial numerator/denominator (no rational fractions inside poly)
        ai_num, ai_den = sp.fraction(sp.together(ai))
        bi_num, bi_den = sp.fraction(sp.together(bi))
        ai = sp.expand(ai_num * bi_den)
        bi = sp.expand(bi_num * ai_den)

        # Linear form ell_i = (L_full[:, i].T * z)[0]
        ell_i = sp.together((L_full.col(i).T * z)[0])
        ell_num, qi = sp.fraction(ell_i)
        # Clear any nested rational constants inside ell_num / qi
        if param_sym is not None:
            qi_poly = sp.Poly(sp.expand(qi), param_sym, domain="QQ")
            qi_den_lcm = (
                sp.ilcm(1, *[sp.fraction(c)[1] for c in qi_poly.coeffs()])
                if qi_poly.coeffs()
                else sp.Integer(1)
            )
            ell_num = sp.expand(ell_num * qi_den_lcm)
            qi = sp.expand(qi * qi_den_lcm)
            # Clear remaining rational fractions in ell_num
            all_syms = sorted(
                (sym for sym in ell_num.free_symbols if isinstance(sym, sp.Symbol)),
                key=lambda sym: sym.name,
            )
            if all_syms:
                ell_p = sp.Poly(ell_num, *all_syms, domain="QQ")
                en_lcm = (
                    sp.ilcm(1, *[sp.fraction(c)[1] for c in ell_p.coeffs()])
                    if ell_p.coeffs()
                    else sp.Integer(1)
                )
                ell_num = sp.expand(ell_num * en_lcm)
                qi = sp.expand(qi * en_lcm)
        else:
            all_syms = sorted(
                (sym for sym in ell_num.free_symbols if isinstance(sym, sp.Symbol)),
                key=lambda sym: sym.name,
            )
            if all_syms:
                ell_p = sp.Poly(sp.expand(ell_num), *all_syms, domain="QQ")
                en_lcm = (
                    sp.ilcm(1, *[sp.fraction(c)[1] for c in ell_p.coeffs()])
                    if ell_p.coeffs()
                    else sp.Integer(1)
                )
                ell_num = sp.expand(ell_num * en_lcm)
                qi = sp.expand(qi * en_lcm)
            # Also make bi positive integer for constant case
            if bi.is_number and bi < 0:
                ai, bi = -ai, -bi

        a_list.append(ai)
        b_list.append(bi)
        q_list.append(qi)
        l_tilde_list.append(sp.expand(ell_num))

    if param_sym is None:
        # Constant QQ case: clear plain integer denominator M = lcm_i(b_i * q_i^2)
        denoms = [sp.Integer(abs(b_list[i] * q_list[i] ** 2)) for i in range(r)]
        M = sp.ilcm(1, *denoms)
        weights = [sp.Integer(a_list[i] * (M // (b_list[i] * q_list[i] ** 2))) for i in range(r)]
        # Factor out global gcd of M and weights for clean minimal integer certificates
        g = sp.igcd(int(M), *[int(w) for w in weights])
        if g > 1:
            M = sp.Integer(int(M) // g)
            weights = [sp.Integer(int(w) // g) for w in weights]
        weights_out: list[sp.Expr] = list(weights)
        recon = sp.expand(sum(weights_out[i] * l_tilde_list[i] ** 2 for i in range(r)))
        verified = bool(sp.cancel(M * poly_expr - recon) == 0)
        return M, M, weights_out, l_tilde_list, [], verified

    # Parametric Q(s) case: square-denominator clearing M(s) = B(s)^2
    bq_list = [sp.expand(b_list[i] * q_list[i]) for i in range(r)]
    B_poly = sp.Integer(1)
    for bq in bq_list:
        B_poly = sp.lcm(B_poly, bq, param_sym)
    B_poly = sp.expand(B_poly)
    # Clear any fractional constant in B_poly so B_poly in Z[s]
    B_p = sp.Poly(B_poly, param_sym, domain="QQ")
    B_den_lcm = (
        sp.ilcm(1, *[sp.fraction(c)[1] for c in B_p.coeffs()]) if B_p.coeffs() else sp.Integer(1)
    )
    B_poly = sp.expand(B_poly * B_den_lcm)
    M_poly = sp.expand(B_poly**2)

    # Verify B(s) has no roots in open interval (s_min, s_max)
    s_min = sp.nsimplify(param_interval[0], rational=True)
    s_max = None if param_interval[1] is None else sp.nsimplify(param_interval[1], rational=True)
    B_check = sp.Poly(B_poly, param_sym, domain="QQ")
    if B_check.degree() > 0:
        # Exclude endpoint roots when checking open interval (s_min, s_max)
        B_open = B_check
        while B_open.degree() > 0 and B_open.eval(s_min) == 0:
            B_open = sp.Poly(sp.exquo(B_open.as_expr(), param_sym - s_min), param_sym, domain="QQ")
        if s_max is not None:
            while B_open.degree() > 0 and B_open.eval(s_max) == 0:
                B_open = sp.Poly(
                    sp.exquo(B_open.as_expr(), s_max - param_sym), param_sym, domain="QQ"
                )
        if B_open.degree() > 0 and B_open.count_roots(s_min, s_max) > 0:
            raise ValueError(
                f"Common denominator root B(s)={B_poly} vanishes inside ({s_min}, {s_max})"
            )

    weights = []
    certs: list[UnivariatePositivityCert] = []
    for i in range(r):
        quo = sp.exquo(B_poly, bq_list[i], param_sym)
        w_i = sp.expand(a_list[i] * b_list[i] * quo**2)
        weights.append(w_i)
        cert = markov_lukacs_certify_univariate(w_i, param_sym, interval=param_interval)
        certs.append(cert)

    recon = sp.expand(sum(weights[i] * l_tilde_list[i] ** 2 for i in range(r)))
    verified = bool(sp.cancel(M_poly * poly_expr - recon) == 0)
    return M_poly, B_poly, weights, l_tilde_list, certs, verified


def facial_reduce_and_ldl(
    Q_hat_or_expr: np.ndarray | sp.MatrixBase | list[list[Any]],
    monomial_basis: list[sp.Expr] | None = None,
    p_rhs: sp.Expr | None = None,
    A_constraints: sp.Matrix | None = None,
    param_sym: sp.Symbol | None = None,
    param_interval: tuple[int | float | sp.Rational, int | float | sp.Rational | None] = (0, 1),
    null_tol: float = 1e-3,
    max_denom: int = 10_000,
) -> RationalSOSCertificate:
    """Exact Borwein-Wolkowicz/Kaltofen facial reduction + affine Frobenius projection + LDL^T.

    Supports both:
    - Constant matrices (noisy float64/float32 ndarray or exact QQ Matrix): snaps approximate
      nullspace to exact QQ, reduces to strictly feasible face R > 0, projects orthogonally
      onto affine subspace A(U R U^T) = p_rhs, factors R = L D L^T over QQ, clears denominators.
    - Parametric rational-function matrices Q(s) over QQ(s): computes symbolic kernel V(s),
      reduces Q(s) = U(s) R(s) U(s)^T, factors exact pivoted LDL^T over QQ(s), applies the
      square-denominator clearing trick M(s) = B(s)^2, and produces exact Markov-Lukacs /
      Bernstein-Polya positivity certificates on param_interval.
    """
    is_parametric = param_sym is not None
    if isinstance(Q_hat_or_expr, np.ndarray):
        if is_parametric:
            raise TypeError("Parametric mode requires symbolic Matrix/list[list[str]], not ndarray")
        Q_float = np.asarray(Q_hat_or_expr, dtype=np.float64)
        m = Q_float.shape[0]
        V_rat = _snap_nullspace_exact(Q_float, null_tol=null_tol, max_denom=min(max_denom, 1000))
        Q_tilde = sp.Matrix(
            [
                [
                    _snap_float_to_rational(float(0.5 * (Q_float[i, j] + Q_float[j, i])), max_denom)
                    for j in range(m)
                ]
                for i in range(m)
            ]
        )
    else:
        Q_mat = (
            sp.Matrix(Q_hat_or_expr)
            if isinstance(Q_hat_or_expr, sp.MatrixBase)
            else sp.Matrix([[sp.sympify(c) for c in row] for row in Q_hat_or_expr])
        )
        Q_mat = ((Q_mat + Q_mat.T) / 2).applyfunc(sp.cancel)
        m = Q_mat.rows
        Q_tilde = Q_mat
        ns = Q_mat.nullspace()
        V_rat = sp.Matrix.hstack(*ns).applyfunc(sp.cancel) if ns else None

    if monomial_basis is None:
        monomial_basis = [sp.Symbol(f"z_{i}") for i in range(m)]
    z = sp.Matrix(monomial_basis)
    raw_syms = set().union(*(b.free_symbols for b in monomial_basis)) - (
        {param_sym} if param_sym else set()
    )
    poly_vars: list[sp.Symbol] = sorted(
        (sym for sym in raw_syms if isinstance(sym, sp.Symbol)),
        key=lambda sym: sym.name,
    )

    # Step 1: Build exact orthogonal complement U of nullspace V (or identity if full rank)
    if V_rat is not None and V_rat.cols > 0:
        u_cols = V_rat.T.nullspace()
        if not u_cols:
            U_basis = sp.zeros(m, 0)
        else:
            U_basis = sp.Matrix.hstack(*u_cols).applyfunc(sp.cancel)
    else:
        U_basis = sp.eye(m)

    r_face = U_basis.cols

    # Step 2 & 3: Obtain reduced Gram matrix R_rat and exact pivoted LDL^T
    if is_parametric and p_rhs is None and A_constraints is None:
        # Directly factor exact symbolic Q_tilde over QQ(s) using lowest-degree pivoting
        # to avoid orthogonal-complement (U^T U)^{-1} denominator degree inflation.
        Q_exact = Q_tilde
        L_exact, D_exact = _exact_pivoted_ldl(Q_exact, is_parametric=True)
    elif r_face == 0:
        R_rat = sp.zeros(0, 0)
        Q_exact = sp.zeros(m, m)
        L_exact, D_exact = sp.zeros(m, 0), []
    else:
        # Initial reduced estimate R_tilde = (U^T U)^{-1} U^T Q_tilde U (U^T U)^{-1}
        UtU = (U_basis.T * U_basis).applyfunc(sp.cancel)
        UtU_inv = UtU.inv().applyfunc(sp.cancel)
        R_tilde = (UtU_inv * U_basis.T * Q_tilde * U_basis * UtU_inv).applyfunc(sp.cancel)
        R_tilde = ((R_tilde + R_tilde.T) / 2).applyfunc(sp.cancel)

        if p_rhs is not None and A_constraints is None:
            A_red, b_red = _build_poly_gram_constraints(
                monomial_basis, p_rhs, poly_vars, U_basis=U_basis
            )
            R_rat = exact_frobenius_project(R_tilde, A_red, b_red)
        elif A_constraints is not None and p_rhs is not None:
            # Map reduced svec_u(R) -> svec_u(U R U^T) linearly
            idx_red = _svec_upper_indices(r_face)
            T_cols = []
            for i, j in idx_red:
                E_ij = sp.zeros(r_face, r_face)
                E_ij[i, j] = 1
                E_ij[j, i] = 1
                T_cols.append(sym_to_svec_u((U_basis * E_ij * U_basis.T).applyfunc(sp.cancel)))
            T_mat = sp.Matrix.hstack(*T_cols)
            A_red = (A_constraints * T_mat).applyfunc(sp.cancel)
            p_vec = p_rhs if isinstance(p_rhs, sp.Matrix) else sp.Matrix([p_rhs])
            R_rat = exact_frobenius_project(R_tilde, A_red, p_vec)
        else:
            R_rat = R_tilde

        Q_exact = (U_basis * R_rat * U_basis.T).applyfunc(sp.cancel)
        L_red, D_exact = _exact_pivoted_ldl(R_rat, is_parametric=is_parametric)
        L_exact = (U_basis * L_red).applyfunc(sp.cancel) if L_red.cols > 0 else sp.zeros(m, 0)

    # Target polynomial (use provided p_rhs or exact z^T Q_exact z)
    if p_rhs is not None and not isinstance(p_rhs, sp.Matrix):
        target_poly = sp.expand(p_rhs)
    else:
        target_poly = sp.expand((z.T * Q_exact * z)[0])

    # Step 4: Denominator clearing (plain integer for const QQ; square-denom trick for QQ(s))
    M_poly, B_poly, weights, l_forms, ml_certs, verified = _clear_denominators_square_trick(
        target_poly,
        monomial_basis,
        L_exact,
        D_exact,
        param_sym=param_sym,
        param_interval=param_interval,
    )

    return RationalSOSCertificate(
        poly_expr=target_poly,
        monomial_basis=monomial_basis,
        Q_exact=Q_exact,
        L_exact=L_exact,
        D_exact=D_exact,
        reduced_basis_U=U_basis,
        nullspace_V=V_rat,
        cleared_denom_poly=M_poly,
        cleared_denom_root=B_poly,
        cleared_weights=weights,
        cleared_linear_forms=l_forms,
        markov_lukacs_certs=ml_certs,
        is_parametric=is_parametric,
        free_params=[param_sym.name] if param_sym is not None else [],
        verified_exact_identity=verified,
    )
