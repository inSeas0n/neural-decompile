"""Exact integer-LLL and field-ladder algebraic number snapping with Minkowski gap guards."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Literal

import mpmath as mp
import numpy as np
import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix

type MpFloat = Any


@dataclass(frozen=True)
class RelationSnapResult:
    """Result of integer-relation search via Minkowski-guarded exact-integer LLL."""

    relation: tuple[int, ...] | None
    minkowski_gap: float
    residual: float
    scale_digits: int
    abstained: bool
    reason: str = ""


@dataclass(frozen=True)
class ScalarSnapResult:
    """Result of snapping a scalar through the Q -> Q(sqrt(d)) -> Q(zeta_n) field ladder."""

    field: Literal["Q", "Q(sqrt(d))", "Q(zeta_n)", "none"]
    expr: sp.Expr | None
    min_poly: tuple[int, ...] | None
    minkowski_gap: float
    residual: float
    abstained: bool
    reason: str = ""


def projective_pivot_normalize(
    vec: Sequence[float] | np.ndarray,
    zero_tol: float = 1e-12,
) -> tuple[np.ndarray, int, float]:
    """Scale `vec` by its max-magnitude entry so rational vectors remain in Q^d (no sqrt)."""
    arr = np.asarray(vec, dtype=np.float64).copy()
    if arr.ndim != 1 or arr.size == 0:
        raise ValueError("projective_pivot_normalize expects a non-empty 1D vector")
    pivot_idx = int(np.argmax(np.abs(arr)))
    pivot_val = float(arr[pivot_idx])
    if abs(pivot_val) <= zero_tol:
        return np.zeros_like(arr), pivot_idx, 0.0
    return arr / pivot_val, pivot_idx, pivot_val


def minkowski_required_digits(dim: int, max_norm: float, gap_ratio: float = 5.0) -> float:
    """Decimal digits required to separate a norm-H integer relation from Minkowski noise."""
    if dim < 2:
        raise ValueError("dim must be >= 2")
    if max_norm <= 0.0 or gap_ratio <= 0.0:
        raise ValueError("max_norm and gap_ratio must be positive")
    return float(dim * math.log10(gap_ratio * max_norm) + 0.075 * dim * (dim - 1))


def exact_int_lll(
    rows: Sequence[Sequence[int]],
    delta: Fraction = Fraction(3, 4),
) -> list[list[int]]:
    """Exact integer LLL using Fraction arithmetic and exact integer floor (`num // den`).

    Bypasses `sympy.polys.matrices.lll` `math.floor(QQ)` float64 truncation bug for >15 digits.
    """
    m = len(rows)
    if m == 0:
        raise ValueError("rows must be non-empty")
    n = len(rows[0])
    if m > n or any(len(r) != n for r in rows):
        raise ValueError("rows must be rectangular with m <= n")
    if not (Fraction(1, 4) < delta < Fraction(1, 1)):
        raise ValueError("delta must lie strictly in (1/4, 1)")

    y: list[list[int]] = [[int(v) for v in row] for row in rows]
    half = Fraction(1, 2)

    def _dot(a: Sequence[int | Fraction], b: Sequence[int | Fraction]) -> Fraction:
        acc = Fraction(0)
        for u, v in zip(a, b, strict=True):
            acc += u * v
        return acc

    y_star: list[list[Fraction]] = [[Fraction(0)] * n for _ in range(m)]
    mu: list[list[Fraction]] = [[Fraction(0)] * m for _ in range(m)]
    g_star: list[Fraction] = [Fraction(0)] * m

    for i in range(m):
        ys = [Fraction(v) for v in y[i]]
        for j in range(i):
            if g_star[j] == 0:
                raise ValueError("input lattice rows are linearly dependent")
            mu[i][j] = _dot(y[i], y_star[j]) / g_star[j]
            ys = [ys[c] - mu[i][j] * y_star[j][c] for c in range(n)]
        y_star[i] = ys
        g_star[i] = _dot(ys, ys)
        if g_star[i] == 0:
            raise ValueError("input lattice rows are linearly dependent")

    k = 1
    while k < m:
        for ell in range(k - 1, -1, -1):
            if abs(mu[k][ell]) > half:
                val = mu[k][ell] + half
                r = val.numerator // val.denominator
                y[k] = [y[k][c] - r * y[ell][c] for c in range(n)]
                for j in range(ell):
                    mu[k][j] -= r * mu[ell][j]
                mu[k][ell] -= r
        if g_star[k] >= (delta - mu[k][k - 1] ** 2) * g_star[k - 1]:
            k += 1
        else:
            nu = mu[k][k - 1]
            alpha = g_star[k] + (nu * nu) * g_star[k - 1]
            beta = g_star[k - 1] / alpha
            mu[k][k - 1] = nu * beta
            g_star[k] = g_star[k] * beta
            g_star[k - 1] = alpha
            y[k], y[k - 1] = y[k - 1], y[k]
            mu[k][: k - 1], mu[k - 1][: k - 1] = mu[k - 1][: k - 1], mu[k][: k - 1]
            for i in range(k + 1, m):
                xi = mu[i][k]
                mu[i][k] = mu[i][k - 1] - nu * xi
                mu[i][k - 1] = mu[k][k - 1] * mu[i][k] + xi
            k = max(k - 1, 1)
    return y


def _canonicalize_int_relation(coeffs: Sequence[int]) -> tuple[int, ...] | None:
    nonzeros = [abs(int(c)) for c in coeffs if int(c) != 0]
    if not nonzeros:
        return None
    g = math.gcd(*nonzeros)
    reduced = [int(c) // g for c in coeffs]
    for c in reduced:
        if c != 0:
            if c < 0:
                reduced = [-z for z in reduced]
            break
    return tuple(reduced)


def _to_mpf_list(values: Sequence[float | int | Fraction | MpFloat], dps: int) -> list[MpFloat]:
    with mp.workdps(dps):
        out: list[MpFloat] = []
        for v in values:
            if isinstance(v, float):
                out.append(mp.mpf(repr(v)))
            elif isinstance(v, Fraction):
                out.append(mp.mpf(v.numerator) / mp.mpf(v.denominator))
            else:
                # Preserves full arbitrary precision for mp.mpf, mp.pi/mp.e constants, int, str.
                out.append(mp.mpf(v))
        return out


def snap_relation(
    values: Sequence[float | int | Fraction | MpFloat],
    sigma: float,
    max_norm: int = 200,
    gap_ratio: float = 5.0,
    scale_digits: int | None = None,
) -> RelationSnapResult:
    """Find a non-zero integer relation `a . values = 0` certified by Minkowski gap >= gap_ratio."""
    m = len(values)
    if m < 2:
        raise ValueError("snap_relation requires at least 2 values")
    if sigma < 0.0:
        raise ValueError("sigma must be non-negative")

    eff_sigma = max(float(sigma), 1e-50)
    if scale_digits is None:
        raw_digits = int(math.floor(-math.log10(5.0 * eff_sigma)))
        scale_digits = max(1, min(raw_digits, 48))

    work_dps = max(30, scale_digits + 20)
    x_mp = _to_mpf_list(values, work_dps)

    with mp.workdps(work_dps):
        scale = mp.mpf(10) ** scale_digits
        rows: list[list[int]] = []
        for i in range(m):
            row = [1 if i == j else 0 for j in range(m)]
            row.append(int(mp.nint(x_mp[i] * scale)))
            rows.append(row)

    if scale_digits <= 14:
        dm = DomainMatrix([[ZZ(c) for c in row] for row in rows], (m, m + 1), ZZ)
        red_mat = dm.lll().to_Matrix()
        vecs = [[int(red_mat[i, j]) for j in range(m + 1)] for i in range(m)]
    else:
        vecs = exact_int_lll(rows)

    def _vec_norm(v: Sequence[int]) -> float:
        return math.sqrt(sum(float(c) * float(c) for c in v))

    norms = [_vec_norm(v) for v in vecs]
    order = sorted(range(m), key=lambda idx: norms[idx])
    v1 = vecs[order[0]]
    v1_norm = norms[order[0]]
    v2_norm = norms[order[1]]
    gap = v2_norm / max(v1_norm, 1e-300)

    rel = _canonicalize_int_relation(v1[:m])
    if rel is None:
        return RelationSnapResult(None, gap, float("inf"), scale_digits, True, "zero_relation")

    a_norm = math.sqrt(sum(c * c for c in rel))
    with mp.workdps(work_dps):
        resid_mp = abs(sum(mp.mpf(c) * xv for c, xv in zip(rel, x_mp, strict=True)))
        resid = float(resid_mp)

    if a_norm > max_norm:
        return RelationSnapResult(None, gap, resid, scale_digits, True, "norm_exceeded")

    resid_tol = max(8.0 * a_norm * eff_sigma, 10.0 ** (-(scale_digits + 1)))
    if resid > resid_tol:
        return RelationSnapResult(None, gap, resid, scale_digits, True, "residual_too_large")

    if gap < gap_ratio:
        return RelationSnapResult(None, gap, resid, scale_digits, True, "minkowski_gap_too_small")

    return RelationSnapResult(rel, gap, resid, scale_digits, False, "ok")


def _try_match_cyclotomic_cos(
    val_mp: MpFloat,
    poly_coeffs: tuple[int, ...],
    tol: float,
    max_n: int = 24,
) -> sp.Expr | None:
    """Match an algebraic real root to `cos(2*pi*k/n)` when exact minimal poly matches."""
    x = sp.Symbol("x")
    target_monic = sp.Poly(list(reversed(poly_coeffs)), x, domain="QQ").monic()
    with mp.workdps(40):
        for n in range(5, max_n + 1):
            for k in range(1, n // 2 + 1):
                if math.gcd(k, n) != 1:
                    continue
                cand = mp.cos(2 * mp.pi * k / n)
                if abs(val_mp - cand) <= max(tol * 20.0, 1e-10):
                    exact_expr = sp.cos(2 * sp.pi * sp.Rational(k, n))
                    minp = sp.Poly(sp.minimal_polynomial(exact_expr, x), x, domain="QQ").monic()
                    if minp == target_monic:
                        return exact_expr
    return None


def snap_scalar_field_ladder(
    val: float | int | Fraction | MpFloat,
    sigma: float,
    max_norm: int = 200,
    gap_ratio: float = 5.0,
    field_ladder: Sequence[str] = ("Q", "Q_sqrt", "Q_cyclo"),
    max_cyclo_deg: int = 4,
    scale_digits: int | None = None,
) -> ScalarSnapResult:
    """Snap a scalar across the algebraic field ladder: Q -> Q(sqrt(d)) -> Q(zeta_n)."""
    eff_sigma = max(float(sigma), 1e-50)
    work_dps = max(35, (scale_digits or int(max(1, -math.log10(eff_sigma)))) + 20)
    v_mp = _to_mpf_list([val], work_dps)[0]

    if abs(float(v_mp)) <= max(8.0 * eff_sigma, 1e-14):
        return ScalarSnapResult(
            field="Q",
            expr=sp.Integer(0),
            min_poly=(0, 1),
            minkowski_gap=float("inf"),
            residual=abs(float(v_mp)),
            abstained=False,
            reason="zero_snap",
        )

    best_gap = 0.0
    for stage in field_ladder:
        if stage == "Q":
            res = snap_relation(
                [v_mp, mp.mpf(1)],
                sigma=eff_sigma,
                max_norm=max_norm,
                gap_ratio=gap_ratio,
                scale_digits=scale_digits,
            )
            best_gap = max(best_gap, res.minkowski_gap)
            if not res.abstained and res.relation is not None and res.relation[0] != 0:
                p, q = -res.relation[1], res.relation[0]
                return ScalarSnapResult(
                    field="Q",
                    expr=sp.Rational(p, q),
                    min_poly=(res.relation[1], res.relation[0]),
                    minkowski_gap=res.minkowski_gap,
                    residual=res.residual,
                    abstained=False,
                    reason="ok",
                )

        elif stage == "Q_sqrt":
            with mp.workdps(work_dps):
                powers = [mp.mpf(1), v_mp, v_mp * v_mp]
            res = snap_relation(
                powers,
                sigma=eff_sigma * max(1.0, 2.0 * abs(float(v_mp))),
                max_norm=max_norm,
                gap_ratio=gap_ratio,
                scale_digits=scale_digits,
            )
            best_gap = max(best_gap, res.minkowski_gap)
            if not res.abstained and res.relation is not None and res.relation[2] != 0:
                c0, c1, c2 = res.relation
                disc = c1 * c1 - 4 * c2 * c0
                if disc >= 0:
                    r_plus = (-c1 + sp.sqrt(disc)) / (2 * c2)
                    r_minus = (-c1 - sp.sqrt(disc)) / (2 * c2)
                    d_plus = abs(float(r_plus.evalf(30)) - float(v_mp))
                    d_minus = abs(float(r_minus.evalf(30)) - float(v_mp))
                    chosen = sp.simplify(r_plus if d_plus <= d_minus else r_minus)
                    if min(d_plus, d_minus) <= max(50.0 * eff_sigma, 1e-9):
                        return ScalarSnapResult(
                            field="Q(sqrt(d))",
                            expr=chosen,
                            min_poly=res.relation,
                            minkowski_gap=res.minkowski_gap,
                            residual=min(d_plus, d_minus),
                            abstained=False,
                            reason="ok",
                        )

        elif stage == "Q_cyclo":
            for deg in range(3, max_cyclo_deg + 1):
                with mp.workdps(work_dps):
                    powers = [v_mp**k for k in range(deg + 1)]
                scale_err = eff_sigma * max(1.0, deg * (abs(float(v_mp)) ** max(deg - 1, 0)))
                res = snap_relation(
                    powers,
                    sigma=scale_err,
                    max_norm=max_norm,
                    gap_ratio=gap_ratio,
                    scale_digits=scale_digits,
                )
                best_gap = max(best_gap, res.minkowski_gap)
                if not res.abstained and res.relation is not None and res.relation[-1] != 0:
                    x = sp.Symbol("x")
                    poly = sp.Poly(list(reversed(res.relation)), x)
                    cyclo_expr = _try_match_cyclotomic_cos(v_mp, res.relation, eff_sigma)
                    if cyclo_expr is not None:
                        return ScalarSnapResult(
                            field="Q(zeta_n)",
                            expr=cyclo_expr,
                            min_poly=res.relation,
                            minkowski_gap=res.minkowski_gap,
                            residual=res.residual,
                            abstained=False,
                            reason="cyclotomic_cos",
                        )
                    real_roots = sp.real_roots(poly)
                    if real_roots:
                        chosen_root = min(
                            real_roots,
                            key=lambda rt: abs(float(rt.evalf(30)) - float(v_mp)),
                        )
                        err = abs(float(chosen_root.evalf(30)) - float(v_mp))
                        if err <= max(100.0 * eff_sigma, 1e-8):
                            return ScalarSnapResult(
                                field="Q(zeta_n)",
                                expr=chosen_root,
                                min_poly=res.relation,
                                minkowski_gap=res.minkowski_gap,
                                residual=err,
                                abstained=False,
                                reason="algebraic_root",
                            )
        else:
            raise ValueError(f"Unknown field_ladder stage: {stage!r}")

    return ScalarSnapResult(
        field="none",
        expr=None,
        min_poly=None,
        minkowski_gap=best_gap,
        residual=float("inf"),
        abstained=True,
        reason="no_certified_field_match",
    )


def snap_vector_rational(
    vec: Sequence[float] | np.ndarray,
    sigma: float,
    max_norm: int = 200,
    gap_ratio: float = 5.0,
    zero_tol: float | None = None,
    projective: bool = False,
    scale_digits: int | None = None,
) -> tuple[list[sp.Rational] | None, float]:
    """Snap a vector of floats to exact rationals, optionally after projective pivot norm."""
    arr = np.asarray(vec, dtype=np.float64)
    if projective:
        arr, _, _ = projective_pivot_normalize(arr)
    ztol = max(8.0 * sigma, 1e-13) if zero_tol is None else zero_tol
    out: list[sp.Rational] = []
    min_gap = float("inf")
    for val in arr:
        fval = float(val)
        if abs(fval) <= ztol:
            out.append(sp.Rational(0))
            continue
        res = snap_scalar_field_ladder(
            fval,
            sigma=sigma,
            max_norm=max_norm,
            gap_ratio=gap_ratio,
            field_ladder=("Q",),
            scale_digits=scale_digits,
        )
        min_gap = min(min_gap, res.minkowski_gap)
        if res.abstained or not isinstance(res.expr, sp.Rational):
            return None, min_gap
        out.append(res.expr)
    return out, min_gap
