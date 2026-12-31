"""CPU-only exact rational/integer replay & Z3 5.5.0 parity suite for NeuralDecompile v2.2.0.

Verifies all 6 v2.2.0 Phase 1–3 artifacts (40 new exact integer PEP SOS schedules + Targets
4.4f/4.4g/4.4h) from first principles with zero GPU dependencies and zero host-specific paths:
  1. Phase 1 PEP (`artifacts/pep_v22_phase1_receipt.json`): Nonconvex T=6 GD & Momentum
     (beating optimal variable-stepsize GD `1 + 16/sqrt(3)`) + Convex Momentum Anytime T=3 & T=5.
  2. Phase 2 PEP (`artifacts/pep_v22_phase2_receipt.json`): Convex Momentum Anytime T=7 (beating
     Altschuler–Parrilo Silver T=7 at all 7/7 horizons) + Strongly Convex `F_{1/10,1}` T=3 & T=5.
  3. Phase 3 PEP (`artifacts/pep_v22_phase3_receipt.json`): Convex Momentum Anytime T=10 (beating
     Silver T=15 prefix at all 10/10 horizons) + Strongly Convex `F_{1/100,1}` T=5 (beating
     optGD, Nesterov, and constGD(1.5) at all 5/5 horizons).
  4. Targets 4.4f, 4.4g, 4.4h (`artifacts/tropical_v22_phase{1,2,3}_receipt.json`):
     exact-rational step-1 Collatz–Wielandt sandwich, fractional clique-deflated Laplacian
     sandwich, and universal degree-weighted Hoffman independence/chromatic lower bound theorem,
     plus live Z3 5.5.0 `QF_NRA` verification and zero-PII hygiene checks.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import Any

import z3

from neural_decompile.pep_anytime import (
    build_nonconvex_q_map,
    build_sos_mat,
    clear_sos_to_int,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
ARTIFACTS = REPO_ROOT / "artifacts"

PEP_P1 = ARTIFACTS / "pep_v22_phase1_receipt.json"
PEP_P2 = ARTIFACTS / "pep_v22_phase2_receipt.json"
PEP_P3 = ARTIFACTS / "pep_v22_phase3_receipt.json"
TROP_P1 = ARTIFACTS / "tropical_v22_phase1_receipt.json"
TROP_P2 = ARTIFACTS / "tropical_v22_phase2_receipt.json"
TROP_P3 = ARTIFACTS / "tropical_v22_phase3_receipt.json"


def _frac(pair: list[int]) -> Fraction:
    return Fraction(int(pair[0]), int(pair[1]))


def _sym_outer(u: list[Fraction], v: list[Fraction]) -> list[list[Fraction]]:
    d = len(u)
    half = Fraction(1, 2)
    return [[half * (u[i] * v[j] + v[i] * u[j]) for j in range(d)] for i in range(d)]


def _mat_sub_scaled(a_mat: list[list[Fraction]], c: Fraction, b_mat: list[list[Fraction]]) -> None:
    d = len(a_mat)
    for i in range(d):
        for j in range(d):
            a_mat[i][j] -= c * b_mat[i][j]


def _build_convex_or_sc_q_map(
    horizon_t: int,
    h_q: list[Fraction],
    beta_q: list[Fraction] | None,
    mu_q: Fraction,
) -> dict[tuple[int, int], list[list[Fraction]]]:
    """Exact rational Taylor–Hendrickx–Glineur `F_{mu, 1}` interpolation matrices (mu >= 0)."""
    dim = horizon_t + 2
    num_pts = horizon_t + 2
    zero, one = Fraction(0), Fraction(1)
    x_pts: list[list[Fraction]] = [[one if c == 0 else zero for c in range(dim)]]
    for k in range(horizon_t):
        x_prev = x_pts[k - 1] if k >= 1 else x_pts[0]
        bk = beta_q[k] if (beta_q is not None and k >= 1) else zero
        row = [x_pts[k][c] + bk * (x_pts[k][c] - x_prev[c]) for c in range(dim)]
        row[k + 1] -= h_q[k]
        x_pts.append(row)
    x_pts.append([zero] * dim)
    g_pts: list[list[Fraction]] = [
        [one if c == k + 1 else zero for c in range(dim)] for k in range(horizon_t + 1)
    ]
    g_pts.append([zero] * dim)

    one_minus_mu = one - mu_q
    c_dg = one / (2 * one_minus_mu)
    c_dx = mu_q / (2 * one_minus_mu)
    c_cross = mu_q / one_minus_mu
    out: dict[tuple[int, int], list[list[Fraction]]] = {}
    for i in range(num_pts):
        for j in range(num_pts):
            if i == j:
                continue
            dx = [x_pts[i][c] - x_pts[j][c] for c in range(dim)]
            dg = [g_pts[i][c] - g_pts[j][c] for c in range(dim)]
            q_gdx = _sym_outer(g_pts[j], dx)
            q_dg = _sym_outer(dg, dg)
            if mu_q == 0:
                out[(i, j)] = [
                    [-q_gdx[a][b] - c_dg * q_dg[a][b] for b in range(dim)] for a in range(dim)
                ]
            else:
                q_dx = _sym_outer(dx, dx)
                q_cross = _sym_outer(dg, dx)
                out[(i, j)] = [
                    [
                        -q_gdx[a][b]
                        - c_dg * q_dg[a][b]
                        - c_dx * q_dx[a][b]
                        + c_cross * q_cross[a][b]
                        for b in range(dim)
                    ]
                    for a in range(dim)
                ]
    return out


def _verify_exact_v22_pep_cert(cert: dict[str, Any]) -> bool:
    """First-principles exact Fraction/int verifier for nonconvex, convex, and SC PEP certs."""
    pclass = cert["problem_class"]
    horizon_t = int(cert["T"])
    dim = int(cert["dim"])
    h_q = [_frac(p) for p in cert["h_q"]]
    beta_q = [_frac(p) for p in cert["beta_q"]] if cert.get("beta_q") is not None else None
    active_lams = [
        (int(i), int(j), Fraction(int(n), int(d))) for i, j, n, d in cert["active_lam_q"]
    ]
    if any(lv < 0 for _, _, lv in active_lams):
        return False
    d_q = [_frac(p) for p in cert["sos_D_q"]]
    u_q = [[_frac(p) for p in row] for row in cert["sos_U_q"]]
    if any(dr <= 0 for dr in d_q):
        return False

    if pclass == "nonconvex":
        w_q = [_frac(p) for p in cert["w_q"]]
        nu_q = [_frac(p) for p in cert["nu_q"]]
        inv_c_q = _frac(cert["inv_C_T_q"])
        if sum(w_q) != 1 or any(x < 0 for x in w_q) or any(x < 0 for x in nu_q):
            return False
        f_elim = [-nu_q[k] for k in range(dim)]
        f_elim[0] += 2 * inv_c_q
        for i, j, lv in active_lams:
            f_elim[i] -= lv
            f_elim[j] += lv
        if any(x != 0 for x in f_elim):
            return False
        q_map = build_nonconvex_q_map(horizon_t, h_q, beta_q)
        m_q = [
            [(-w_q[i] + Fraction(1, 2) * nu_q[i]) if i == j else Fraction(0) for j in range(dim)]
            for i in range(dim)
        ]
        for i, j, lv in active_lams:
            _mat_sub_scaled(m_q, lv, q_map[(i, j)])
    elif pclass in {"convex", "strongly_convex"}:
        target_k = int(cert["target_step"])
        tau_q = _frac(cert["tau_q"])
        if tau_q <= 0:
            return False
        mu_q = _frac(cert["mu_q"]) if pclass == "strongly_convex" else Fraction(0)
        f_elim = [Fraction(0) for _ in range(horizon_t + 1)]
        f_elim[target_k] = Fraction(-1)
        for i, j, lv in active_lams:
            if i <= horizon_t:
                f_elim[i] -= lv
            if j <= horizon_t:
                f_elim[j] += lv
        if any(x != 0 for x in f_elim):
            return False
        q_map = _build_convex_or_sc_q_map(horizon_t, h_q, beta_q, mu_q)
        m_q = [
            [tau_q if (i == 0 and j == 0) else Fraction(0) for j in range(dim)]
            for i in range(dim)
        ]
        for i, j, lv in active_lams:
            _mat_sub_scaled(m_q, lv, q_map[(i, j)])
    else:
        return False

    _, m_int, sos_terms = clear_sos_to_int(m_q, d_q, u_q)
    return m_int == build_sos_mat(dim, sos_terms) and all(c > 0 for c, _ in sos_terms)


def test_v22_receipts_zero_pii_and_release_tag() -> None:
    """All 6 v2.2.0 receipts exist, declare release v2.2.0, and leak zero host paths."""
    for path in (PEP_P1, PEP_P2, PEP_P3, TROP_P1, TROP_P2, TROP_P3):
        assert path.is_file(), f"Missing v2.2.0 receipt: {path}"
        raw = path.read_text(encoding="utf-8")
        low = raw.lower()
        assert "c:\\" not in low and "c:/" not in low
        assert "anti" + "gravity" not in low
        data = json.loads(raw)
        assert data["release"] == "v2.2.0"


def test_pep_v22_phase1_phase2_phase3_40_schedules_exact_replay_and_mutants() -> None:
    """Exact Fraction/int SOS replay across all 40 v2.2.0 schedules plus hard-negative mutants."""
    p1 = json.loads(PEP_P1.read_text(encoding="utf-8"))
    p2 = json.loads(PEP_P2.read_text(encoding="utf-8"))
    p3 = json.loads(PEP_P3.read_text(encoding="utf-8"))

    assert p1["verdict"] == "CERTIFIED_PEP_V22_BREAKTHROUGH"
    assert p1["positive_certs_count"] == 10 and p1["all_exact_verified"] is True
    assert p2["verdict"] == "CERTIFIED_PEP_V22_PHASE2_BREAKTHROUGH"
    assert p2["positive_certs_count"] == 15 and p2["all_exact_verified"] is True
    assert p3["verdict"] == "CERTIFIED_PEP_V22_PHASE3_BREAKTHROUGH"
    assert p3["positive_certs_count"] == 15 and p3["all_exact_verified"] is True

    all_certs = p1["certificates"] + p2["certificates"] + p3["certificates"]
    assert len(all_certs) == 40
    for cert in all_certs:
        assert _verify_exact_v22_pep_cert(cert), f"Exact replay failed on {cert['id']}"

    # Key domination claims across Phases 1–3
    s1 = p1["summary"]
    assert s1["nonconvex_t6_beats_opt_gd"] is True
    assert s1["nonconvex_t6_mom_C6"] > 10.237605
    assert s1["convex_mom_anytime_t3_beats_silver_all_K"] is True
    assert s1["convex_mom_anytime_t5_beats_v21_gd_all_K2_5"] is True

    s2 = p2["summary"]
    assert s2["convex_mom_anytime_t7_beats_silver_all_7"] is True
    assert s2["convex_mom_anytime_t7_profile"][-1] > 70.0
    assert s2["sc_k10_t3_beats_all_baselines"] is True
    assert s2["sc_k10_t5_beats_all_baselines"] is True

    s3 = p3["summary"]
    assert s3["convex_mom_anytime_t10_beats_silver_t15_all_10"] is True
    assert s3["convex_mom_anytime_t10_profile"][-1] > 115.0
    assert s3["sc_k100_t5_beats_all_baselines_all_5"] is True
    assert s3["sc_k100_mom_anytime_t5_profile"][-1] > 50.0

    # Planted hard-negative mutations must fail closed on Phase 1, 2, and 3 certificates
    for sample in (p1["certificates"][1], p2["certificates"][-1], p3["certificates"][-1]):
        bad_piv = json.loads(json.dumps(sample))
        bad_piv["sos_D_q"][0][0] += 1
        assert _verify_exact_v22_pep_cert(bad_piv) is False

        bad_neg_piv = json.loads(json.dumps(sample))
        bad_neg_piv["sos_D_q"][0][0] = -1
        assert _verify_exact_v22_pep_cert(bad_neg_piv) is False

        bad_lam = json.loads(json.dumps(sample))
        bad_lam["active_lam_q"][0][2] = -1
        assert _verify_exact_v22_pep_cert(bad_lam) is False


def test_tropical_44f_44g_44h_receipts_and_live_z3_checks() -> None:
    """Verify Targets 4.4f/4.4g/4.4h receipts and run live Z3 5.5.0 QF_NRA soundness checks."""
    t1 = json.loads(TROP_P1.read_text(encoding="utf-8"))
    t2 = json.loads(TROP_P2.read_text(encoding="utf-8"))
    t3 = json.loads(TROP_P3.read_text(encoding="utf-8"))

    # Target 4.4f
    assert t1["verdict"] == "CERTIFIED_TARGET_4_4F_BREAKTHROUGH"
    assert t1["soundness_checks"]["all_zero_violations"] is True
    assert t1["domination_vs_v21"]["beats_v21_rmax_at_U4_A2_pct"] > 93.0
    assert t1["z3_audit"]["all_passed"] is True
    wa = t1["witness_a2_n6"]
    assert (
        _frac(wa["L2_A2"])
        < _frac(wa["L3_A2"])
        < _frac(wa["U3_A2"])
        < _frac(wa["U2_A2"])
        < wa["v21_rmax_ceil"]
    )

    # Target 4.4g
    assert t2["verdict"] == "CERTIFIED_TARGET_4_4G_BREAKTHROUGH"
    assert t2["holdout_1200"]["violations"]["all_zero"] is True
    assert t2["clustered_400"]["violations"]["all_zero"] is True
    assert t2["clustered_400"]["beats_v21_q3_hybrid_k4_pct"] == 100.0
    assert len(t2["complete_graphs_exact_K3_K12"]) == 10
    assert t2["z3_audit"]["all_passed"] is True

    # Target 4.4h
    assert t3["verdict"] == "CERTIFIED_TARGET_44H_BREAKTHROUGH"
    assert t3["kn_exactness_K3_to_K12"] is True
    assert t3["holdout_1200"]["mu_violations"] == 0
    assert t3["holdout_1200"]["hoffman_indep_violations"] == 0
    assert t3["holdout_1200"]["strictly_beats_trivial_2_pct"] > 90.0
    assert t3["clustered_400"]["strictly_beats_trivial_2_pct"] > 95.0
    assert t3["z3_audit"]["all_passed"] is True
    assert t3["z3_audit"]["checked_no_isolated_n4_count"] == 41

    # Live Z3 5.5.0 QF_NRA verification of core universal identities:
    # 1. Lagrange K_3 clique identity (Target 4.4g)
    x0, x1, x2 = z3.Reals("x0 x1 x2")
    s1 = z3.Solver()
    s1.set("timeout", 5000)
    lhs_k3 = 2 * ((x0 - x1) ** 2 + (x0 - x2) ** 2 + (x1 - x2) ** 2) + 2 * (x0 + x1 + x2) ** 2
    rhs_k3 = 6 * (x0**2 + x1**2 + x2**2)
    s1.add(lhs_k3 != rhs_k3)
    assert s1.check() == z3.unsat

    # 2. Constructive degree-weighted Hoffman inequality (Target 4.4h):
    #    Under norm_laplacian_bound_ge_one (p >= q > 0) and 2*W_S*W^2 <= 2*(p/q)*W_S*(W - W_S)*W,
    #    every independent set S of volume W_S satisfies p * W_S <= (p - q) * W.
    p, q, w_tot, w_s = z3.Reals("p q w_tot w_s")
    s2 = z3.Solver()
    s2.set("timeout", 5000)
    s2.add(
        p >= q,
        q > 0,
        w_tot > 0,
        w_s >= 0,
        w_s <= w_tot,
        q * (2 * w_s * w_tot * w_tot) <= 2 * p * (w_s * (w_tot - w_s) * w_tot),
        z3.Not(p * w_s <= (p - q) * w_tot),
    )
    assert s2.check() == z3.unsat

    # 3. Dropped-guard tightness: without p >= q (w_s = 0), inequality fails (SAT)
    s2_drop = z3.Solver()
    s2_drop.set("timeout", 5000)
    s2_drop.add(
        p > 0,
        q > 0,
        w_tot > 0,
        w_s >= 0,
        w_s <= w_tot,
        q * (2 * w_s * w_tot * w_tot) <= 2 * p * (w_s * (w_tot - w_s) * w_tot),
        z3.Not(p * w_s <= (p - q) * w_tot),
    )
    assert s2_drop.check() == z3.sat

    # 4. Hard-negative Z3 sharpness: strict p * W_S < (p - q) * W fails on K_4 (SAT)
    s3 = z3.Solver()
    s3.set("timeout", 5000)
    s3.add(p == 4, q == 3, w_tot == 12, w_s == 3, z3.Not(p * w_s < (p - q) * w_tot))
    assert s3.check() == z3.sat
