"""Exact integer SOS matrix reconstruction & PEP verifier for all 22 v2.1.0 schedules.

Mirrors `lean/NeuralDecompileCert/PepScheduleCore.lean` and `lean/NeuralDecompileCert/Pep/*.lean`
using 100% arbitrary-precision Python `int` and `fractions.Fraction` arithmetic (zero GPU,
zero floating-point tolerance in certificate verification):

  - Nonconvex L-smooth `F_{-1, 1}` GD (`T = 2, 3, 4, 5`) and Momentum (`T = 2, 3, 4, 5`),
    including strict certified rate wins of Momentum over BOTH constant `h = 1` GD and optimal
    variable-stepsize GD (`h = 2 / sqrt(3)`).
  - Convex L-smooth `F_{0, 1}` Optimal (`T = 4, 5`) schedules strictly beating constant `h = 3/2`.
  - Convex L-smooth `F_{0, 1}` Anytime schedules (`T = 3, K = 1..3` strictly beating Altschuler-
    Parrilo Silver `T = 3` at every horizon `K = 1, 2, 3`, `T = 4, K = 1..4`, and `T = 5, K = 1..5`
    near global optimum `8` at `K = 1` (`> 7.99`) and strictly beating `h = 3/2` at all `K = 2..5`).
"""

from __future__ import annotations

import copy
import json
import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

# Strict rational upper bounds safely above true analytical baselines (matching Lean certs)
OPTIMAL_GD_NONCONVEX_UB: dict[str, tuple[int, int]] = {
    "nonconvex_t2_mom": (407921, 100000),
    "nonconvex_t3_mom": (561881, 100000),
    "nonconvex_t4_mom": (715841, 100000),
    "nonconvex_t5_mom": (869801, 100000),
}

SILVER_T3_CONVEX_UB: dict[str, tuple[int, int]] = {
    "convex_anytime_t3_K1": (765686, 100000),
    "convex_anytime_t3_K2": (582843, 100000),
    "convex_anytime_t3_K3": (2231371, 100000),
    "convex_anytime_t5_K1": (765686, 100000),
}


def dot(u: list[int], v: list[int]) -> int:
    """Exact integer inner product matching `PepCore.dot`."""
    return sum(a * b for a, b in zip(u, v, strict=False))


def vec_add(u: list[int], v: list[int]) -> list[int]:
    """Exact integer vector addition matching `PepCore.vecAdd`."""
    return [a + b for a, b in zip(u, v, strict=False)]


def vec_scale(c: int, u: list[int]) -> list[int]:
    """Exact integer vector scaling matching `PepCore.vecScale`."""
    return [c * a for a in u]


def outer_mat(u: list[int], v: list[int]) -> list[list[int]]:
    """Exact integer outer product `u v^T` matching `PepCore.outerMat`."""
    return [[ui * vj for vj in v] for ui in u]


def mat_vec(mat: list[list[int]], z: list[int]) -> list[int]:
    """Exact integer matrix-vector product matching `PepCore.matVec`."""
    return [dot(row, z) for row in mat]


def quad_form(mat: list[list[int]], z: list[int]) -> int:
    """Exact integer quadratic form `z^T M z` matching `PepCore.quadForm`."""
    return dot(z, mat_vec(mat, z))


def build_sos_mat(dim: int, terms: list[tuple[int, list[int]]]) -> list[list[int]]:
    """Exact integer SOS matrix sum `sum_r c_r u_r u_r^T` matching `PepCore.buildSosMat`."""
    mat = [[0] * dim for _ in range(dim)]
    for coeff, u in terms:
        if len(u) != dim:
            raise ValueError(f"SOS vector length {len(u)} != dim {dim}")
        for i in range(dim):
            c_ui = coeff * u[i]
            for j in range(dim):
                mat[i][j] += c_ui * u[j]
    return mat


def weighted_sq_sum(ws: list[int], z: list[int]) -> int:
    """Exact weighted sum of squares `sum_k w_k z_k^2` matching `PepCore.weightedSqSum`."""
    return sum(w * x * x for w, x in zip(ws, z, strict=False))


def _pair_to_frac(p: list[int]) -> Fraction:
    return Fraction(int(p[0]), int(p[1]))


def _lcm_list(vals: list[int]) -> int:
    acc = 1
    for v in vals:
        if v != 0:
            acc = math.lcm(acc, abs(int(v)))
    return acc


def _exact_sym_outer(u: list[Fraction], v: list[Fraction]) -> list[list[Fraction]]:
    d = len(u)
    half = Fraction(1, 2)
    return [[half * (u[i] * v[j] + v[i] * u[j]) for j in range(d)] for i in range(d)]


def build_nonconvex_q_map(
    horizon_t: int, h_q: list[Fraction], beta_q: list[Fraction] | None
) -> dict[tuple[int, int], list[list[Fraction]]]:
    """Build exact rational `F_{-1, 1}` nonconvex interpolation matrices `Q_{i,j}`."""
    dim = horizon_t + 1
    zero, one = Fraction(0), Fraction(1)
    x_pts: list[list[Fraction]] = [[zero] * dim]
    for k in range(horizon_t):
        x_prev = x_pts[k - 1] if k >= 1 else x_pts[0]
        bk = beta_q[k] if (beta_q is not None and k >= 1) else zero
        row = [x_pts[k][c] + bk * (x_pts[k][c] - x_prev[c]) for c in range(dim)]
        row[k] -= h_q[k]
        x_pts.append(row)
    g_pts: list[list[Fraction]] = [
        [one if c == k else zero for c in range(dim)] for k in range(dim)
    ]
    half, quarter = Fraction(1, 2), Fraction(1, 4)
    out: dict[tuple[int, int], list[list[Fraction]]] = {}
    for i in range(dim):
        for j in range(dim):
            if i == j:
                continue
            dx = [x_pts[i][c] - x_pts[j][c] for c in range(dim)]
            dg = [g_pts[i][c] - g_pts[j][c] for c in range(dim)]
            sg = [g_pts[i][c] + g_pts[j][c] for c in range(dim)]
            q1 = _exact_sym_outer(sg, dx)
            q2 = _exact_sym_outer(dg, dg)
            q3 = _exact_sym_outer(dx, dx)
            out[(i, j)] = [
                [
                    -half * q1[a][b] - quarter * q2[a][b] + quarter * q3[a][b]
                    for b in range(dim)
                ]
                for a in range(dim)
            ]
    return out


def build_convex_q_map(
    horizon_t: int, h_q: list[Fraction]
) -> dict[tuple[int, int], list[list[Fraction]]]:
    """Build exact rational `F_{0, 1}` convex cocoercivity interpolation matrices `Q_{i,j}`."""
    dim = horizon_t + 2
    num_pts = horizon_t + 2
    zero, one = Fraction(0), Fraction(1)
    x_pts: list[list[Fraction]] = [[one if c == 0 else zero for c in range(dim)]]
    for k in range(horizon_t):
        row = list(x_pts[k])
        row[k + 1] -= h_q[k]
        x_pts.append(row)
    x_pts.append([zero] * dim)
    g_pts: list[list[Fraction]] = [
        [one if c == k + 1 else zero for c in range(dim)] for k in range(horizon_t + 1)
    ]
    g_pts.append([zero] * dim)
    half = Fraction(1, 2)
    out: dict[tuple[int, int], list[list[Fraction]]] = {}
    for i in range(num_pts):
        for j in range(num_pts):
            if i == j:
                continue
            dx = [x_pts[i][c] - x_pts[j][c] for c in range(dim)]
            dg = [g_pts[i][c] - g_pts[j][c] for c in range(dim)]
            q1 = _exact_sym_outer(g_pts[j], dx)
            q2 = _exact_sym_outer(dg, dg)
            out[(i, j)] = [
                [-q1[a][b] - half * q2[a][b] for b in range(dim)] for a in range(dim)
            ]
    return out


def clear_sos_to_int(
    m_q: list[list[Fraction]],
    d_q: list[Fraction],
    u_q: list[list[Fraction]],
) -> tuple[int, list[list[int]], list[tuple[int, list[int]]]]:
    """Clear denominators cleanly so `M_int == build_sos_mat(dim, sos_terms)` over `int`."""
    dim = len(m_q)
    u_ints: list[list[int]] = []
    d_scaled_fracs: list[Fraction] = []
    for d_r, u_r in zip(d_q, u_q, strict=True):
        s_u = _lcm_list([x.denominator for x in u_r])
        u_ints.append([int(x * s_u) for x in u_r])
        d_scaled_fracs.append(d_r / Fraction(s_u * s_u, 1))

    all_dens = [m_q[i][j].denominator for i in range(dim) for j in range(dim)] + [
        df.denominator for df in d_scaled_fracs
    ]
    scale = _lcm_list(all_dens)
    m_int = [[int(m_q[i][j] * scale) for j in range(dim)] for i in range(dim)]
    sos_terms = [(int(df * scale), ui) for df, ui in zip(d_scaled_fracs, u_ints, strict=True)]
    return scale, m_int, sos_terms


@dataclass(frozen=True)
class PepCertAudit:
    """Result of exact integer reconstruction and verification for one PEP schedule."""

    cert_id: str
    problem_class: str
    dim: int
    scale: int
    weights_nonneg: bool
    nus_nonneg: bool
    lams_nonneg: bool
    f_elim_zero: bool
    pivots_nonneg: bool
    sos_matches_dual: bool
    rate_exact: Fraction
    beats_constant: bool
    beats_optimal_gd: bool | None
    beats_silver_t3: bool | None
    dual_mat: list[list[int]]
    sos_terms: list[tuple[int, list[int]]]
    f_elim: list[int]

    @property
    def passed(self) -> bool:
        return (
            self.scale > 0
            and self.weights_nonneg
            and self.nus_nonneg
            and self.lams_nonneg
            and self.f_elim_zero
            and self.pivots_nonneg
            and self.sos_matches_dual
        )


def verify_nonconvex_certificate(cert: dict[str, Any]) -> PepCertAudit:
    """Reconstruct and audit exact integer PEP dual matrix, `f_elim`, and SOS factorization."""
    cid = str(cert["id"])
    horizon_t = int(cert["T"])
    dim = int(cert["dim"])
    h_q = [_pair_to_frac(x) for x in cert["h_q"]]
    beta_q = [_pair_to_frac(x) for x in cert["beta_q"]] if cert["beta_q"] is not None else None
    inv_c_q = _pair_to_frac(cert["inv_C_T_q"])
    c_t_q = _pair_to_frac(cert["C_T_exact_q"])
    base_const_q = _pair_to_frac(cert["baseline_const_q"])
    w_q = [_pair_to_frac(x) for x in cert["w_q"]]
    nu_q = [_pair_to_frac(x) for x in cert["nu_q"]]
    active_lams = [
        (int(a), int(b), Fraction(int(n), int(d))) for a, b, n, d in cert["active_lam_q"]
    ]
    d_q = [_pair_to_frac(x) for x in cert["sos_D_q"]]
    u_q = [[_pair_to_frac(x) for x in row] for row in cert["sos_U_q"]]

    q_map = build_nonconvex_q_map(horizon_t, h_q, beta_q)
    m_q: list[list[Fraction]] = [
        [(-w_q[i] + Fraction(1, 2) * nu_q[i]) if i == j else Fraction(0) for j in range(dim)]
        for i in range(dim)
    ]
    for i, j, lv in active_lams:
        qij = q_map[(i, j)]
        for a in range(dim):
            for b in range(dim):
                m_q[a][b] -= lv * qij[a][b]

    s_mul = _lcm_list(
        [x.denominator for x in w_q]
        + [x.denominator for x in nu_q]
        + [lv.denominator for _, _, lv in active_lams]
        + [(2 * inv_c_q).denominator]
    )
    w_int = [int(x * s_mul) for x in w_q]
    nu_int = [int(x * s_mul) for x in nu_q]
    two_inv_c_int = int((2 * inv_c_q) * s_mul)
    lam_int = [(i, j, int(lv * s_mul)) for i, j, lv in active_lams]

    f_elim = [0] * dim
    f_elim[0] += two_inv_c_int
    for k in range(dim):
        f_elim[k] -= nu_int[k]
    for i, j, l_i in lam_int:
        f_elim[i] -= l_i
        f_elim[j] += l_i

    s_sos, m_int, sos_terms = clear_sos_to_int(m_q, d_q, u_q)
    reconstructed = build_sos_mat(dim, sos_terms)

    opt_gd_ub = OPTIMAL_GD_NONCONVEX_UB.get(cid)
    beats_opt_gd: bool | None = None
    if opt_gd_ub is not None:
        beats_opt_gd = c_t_q > Fraction(opt_gd_ub[0], opt_gd_ub[1])

    return PepCertAudit(
        cert_id=cid,
        problem_class="nonconvex",
        dim=dim,
        scale=s_sos,
        weights_nonneg=all(w >= 0 for w in w_int) and sum(w_int) == s_mul and s_mul > 0,
        nus_nonneg=all(nu >= 0 for nu in nu_int),
        lams_nonneg=all(li >= 0 for _, _, li in lam_int),
        f_elim_zero=all(v == 0 for v in f_elim),
        pivots_nonneg=all(c >= 0 for c, _ in sos_terms),
        sos_matches_dual=(reconstructed == m_int),
        rate_exact=c_t_q,
        beats_constant=(c_t_q > base_const_q),
        beats_optimal_gd=beats_opt_gd,
        beats_silver_t3=None,
        dual_mat=m_int,
        sos_terms=sos_terms,
        f_elim=f_elim,
    )


def verify_convex_certificate(cert: dict[str, Any]) -> PepCertAudit:
    """Reconstruct and audit exact integer convex PEP dual matrix, `f_elim`, and SOS."""
    cid = str(cert["id"])
    horizon_t = int(cert["T"])
    target_k = int(cert["target_step"])
    dim = int(cert["dim"])
    h_q = [_pair_to_frac(x) for x in cert["h_q"]]
    tau_q = _pair_to_frac(cert["tau_q"])
    c_k_q = _pair_to_frac(cert["C_K_exact_q"])
    base_q = _pair_to_frac(cert["baseline_C_K_q"])
    active_lams = [
        (int(a), int(b), Fraction(int(n), int(d))) for a, b, n, d in cert["active_lam_q"]
    ]
    d_q = [_pair_to_frac(x) for x in cert["sos_D_q"]]
    u_q = [[_pair_to_frac(x) for x in row] for row in cert["sos_U_q"]]

    q_map = build_convex_q_map(horizon_t, h_q)
    m_q: list[list[Fraction]] = [
        [tau_q if (i == 0 and j == 0) else Fraction(0) for j in range(dim)]
        for i in range(dim)
    ]
    for i, j, lv in active_lams:
        qij = q_map[(i, j)]
        for a in range(dim):
            for b in range(dim):
                m_q[a][b] -= lv * qij[a][b]

    s_mul = _lcm_list([tau_q.denominator] + [lv.denominator for _, _, lv in active_lams])
    lam_int = [(i, j, int(lv * s_mul)) for i, j, lv in active_lams]

    f_elim = [0] * (horizon_t + 1)
    f_elim[target_k] -= s_mul
    for i, j, l_i in lam_int:
        if i <= horizon_t:
            f_elim[i] -= l_i
        if j <= horizon_t:
            f_elim[j] += l_i

    s_sos, m_int, sos_terms = clear_sos_to_int(m_q, d_q, u_q)
    reconstructed = build_sos_mat(dim, sos_terms)

    silver_ub = SILVER_T3_CONVEX_UB.get(cid)
    beats_silver: bool | None = None
    if silver_ub is not None:
        beats_silver = c_k_q > Fraction(silver_ub[0], silver_ub[1])

    return PepCertAudit(
        cert_id=cid,
        problem_class="convex",
        dim=dim,
        scale=s_sos,
        weights_nonneg=True,
        nus_nonneg=True,
        lams_nonneg=all(li >= 0 for _, _, li in lam_int),
        f_elim_zero=all(v == 0 for v in f_elim),
        pivots_nonneg=all(c >= 0 for c, _ in sos_terms),
        sos_matches_dual=(reconstructed == m_int),
        rate_exact=c_k_q,
        beats_constant=(c_k_q > base_q),
        beats_optimal_gd=None,
        beats_silver_t3=beats_silver,
        dual_mat=m_int,
        sos_terms=sos_terms,
        f_elim=f_elim,
    )


def verify_certificate(cert: dict[str, Any]) -> PepCertAudit:
    """Dispatch exact integer SOS verification by certificate `problem_class`."""
    pclass = str(cert["problem_class"])
    if pclass == "nonconvex":
        return verify_nonconvex_certificate(cert)
    if pclass == "convex":
        return verify_convex_certificate(cert)
    raise ValueError(f"Unknown problem_class: {pclass!r}")


def mutate_nonconvex_certificate(cert: dict[str, Any], mutation: str) -> dict[str, Any]:
    """Return a deep-copied mutated nonconvex certificate for hard-negative testing."""
    mut = copy.deepcopy(cert)
    if mutation == "overstated_rate":
        n, d = mut["inv_C_T_q"]
        mut["inv_C_T_q"] = [max(1, (int(n) * 95) // 100), int(d)]
    elif mutation == "negative_multiplier":
        a, b, n, d = mut["active_lam_q"][0]
        mut["active_lam_q"][0] = [a, b, -abs(int(n)) - 1, int(d)]
    elif mutation == "broken_f_elim":
        n, d = mut["nu_q"][0]
        mut["nu_q"][0] = [int(n) + 1, int(d)]
    elif mutation == "indefinite_pivot":
        n, d = mut["sos_D_q"][0]
        mut["sos_D_q"][0] = [-abs(int(n)) - 1, int(d)]
    else:
        raise ValueError(f"Unknown mutation kind: {mutation!r}")
    return mut


def load_pep_anytime_receipt(receipt_path: Path) -> dict[str, Any]:
    """Load the sanitized v2.0.0 PEP Anytime receipt JSON."""
    return json.loads(receipt_path.read_text(encoding="utf-8"))


def verify_all_pep_certificates(receipt_path: Path) -> list[PepCertAudit]:
    """Verify all exact integer PEP SOS certificates from a v2.0.0 or v2.1.0 receipt JSON."""
    data = load_pep_anytime_receipt(receipt_path)
    certs = data["exact_rational_certificates"]["certificates"]
    return [verify_certificate(c) for c in certs]
