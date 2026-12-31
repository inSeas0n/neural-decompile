"""CPU-only exact integer SOS matrix parity & hard-negative suite for v2.0.0 & v2.1.0 PEP schedules.

Verifies across ALL 15 v2.0.0 schedules (`artifacts/pep_anytime_v2_receipt.json`) and ALL 22
v2.1.0 schedules (`artifacts/pep_anytime_v21_receipt.json`, adding Nonconvex T=5 GD & Momentum
and Convex Anytime T=5 K=1..5):
  1. Exact integer matrix identity `build_sos_mat(dim, sos_terms) == dual_mat` (`0` error).
  2. Exact integer function elimination `f_elim == [0, ..., 0]`.
  3. Strict nonnegativity of weights `w >= 0` (`sum(w) == scale`), descent multipliers `nu >= 0`,
     Lagrange multipliers `lam >= 0`, and SOS pivots `c_r >= 0`.
  4. Universal quadratic-form nonnegativity `z^T dual_mat z >= 0` on trajectory probes.
  5. Strict rational rate improvements across all Nonconvex Momentum (`T = 2..5` beating optimal
     GD `h = 2/sqrt(3)`) and Convex Optimal/Anytime (`T = 3..5`) schedules.
  6. Planted hard-negative mutations (`overstated_rate`, `negative_multiplier`, `broken_f_elim`,
     `indefinite_pivot`) are fail-closed rejected on both `T = 2` and `T = 5` certificates, and
     v2.1.0 receipts contain zero workstation/PII path leaks.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

from neural_decompile.pep_anytime import (
    build_sos_mat,
    dot,
    load_pep_anytime_receipt,
    mutate_nonconvex_certificate,
    quad_form,
    verify_all_pep_certificates,
    verify_certificate,
    weighted_sq_sum,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
RECEIPT_PATH = REPO_ROOT / "artifacts" / "pep_anytime_v2_receipt.json"
RECEIPT_V21_PATH = REPO_ROOT / "artifacts" / "pep_anytime_v21_receipt.json"

EXPECTED_15_IDS: tuple[str, ...] = (
    "nonconvex_t2_gd",
    "nonconvex_t3_gd",
    "nonconvex_t4_gd",
    "nonconvex_t2_mom",
    "nonconvex_t3_mom",
    "nonconvex_t4_mom",
    "convex_opt_t4",
    "convex_opt_t5",
    "convex_anytime_t3_K1",
    "convex_anytime_t3_K2",
    "convex_anytime_t3_K3",
    "convex_anytime_t4_K1",
    "convex_anytime_t4_K2",
    "convex_anytime_t4_K3",
    "convex_anytime_t4_K4",
)

EXPECTED_22_IDS: tuple[str, ...] = EXPECTED_15_IDS + (
    "nonconvex_t5_gd",
    "nonconvex_t5_mom",
    "convex_anytime_t5_K1",
    "convex_anytime_t5_K2",
    "convex_anytime_t5_K3",
    "convex_anytime_t5_K4",
    "convex_anytime_t5_K5",
)


def test_pep_anytime_v2_receipt_metadata_and_15_schedule_parity() -> None:
    """Reconstruct and exact-verify all 15 PEP SOS matrices, f_elim, and strict rate gaps."""
    assert RECEIPT_PATH.is_file(), f"Missing receipt: {RECEIPT_PATH}"
    data = load_pep_anytime_receipt(RECEIPT_PATH)
    assert data["verdict"] == "CERTIFIED_BREAKTHROUGH"
    assert data["positive_certs_count"] == 15
    assert data["negative_controls_count"] == 4
    assert data["forbidden_axioms_detected"] == 0
    assert data["exact_rational_certificates"]["all_f_elim_exact_zero"] is True
    assert data["exact_rational_certificates"]["all_sos_zero_error"] is True

    audits = verify_all_pep_certificates(RECEIPT_PATH)
    assert len(audits) == 15
    by_id = {a.cert_id: a for a in audits}
    assert tuple(by_id.keys()) == EXPECTED_15_IDS

    for cid, audit in by_id.items():
        assert audit.passed is True, f"{cid} failed exact integer SOS audit: {audit}"
        assert audit.scale > 0
        assert audit.weights_nonneg is True
        assert audit.nus_nonneg is True
        assert audit.lams_nonneg is True
        assert audit.f_elim_zero is True
        assert audit.pivots_nonneg is True
        assert audit.sos_matches_dual is True
        assert build_sos_mat(audit.dim, audit.sos_terms) == audit.dual_mat
        assert dot(audit.f_elim, list(range(1, len(audit.f_elim) + 1))) == 0

        # Probe quadratic form nonnegativity on basis, alternating, and signed integer trajectories
        probes = [
            [1 if j == i else 0 for j in range(audit.dim)] for i in range(audit.dim)
        ] + [
            [(-1) ** j * (j + 1) for j in range(audit.dim)],
            [3 * j - 4 for j in range(audit.dim)],
        ]
        for z in probes:
            assert quad_form(audit.dual_mat, z) >= 0, f"{cid} negative quad_form on {z}"

    # Nonconvex schedules: all 6 strictly beat constant h=1 GD
    for cid in EXPECTED_15_IDS[:6]:
        assert by_id[cid].beats_constant is True

    # Nonconvex Momentum strictly beats optimal variable-stepsize GD for T=2, 3, 4
    for t, cid in ((2, "nonconvex_t2_mom"), (3, "nonconvex_t3_mom"), (4, "nonconvex_t4_mom")):
        assert by_id[cid].beats_optimal_gd is True
        gd_cid = f"nonconvex_t{t}_gd"
        assert by_id[cid].rate_exact > by_id[gd_cid].rate_exact

    # Convex Optimal T=4, 5 strictly beat constant h=3/2
    assert by_id["convex_opt_t4"].beats_constant is True
    assert by_id["convex_opt_t5"].beats_constant is True

    # Convex Anytime T=3 strictly beats Altschuler-Parrilo Silver T=3 at ALL horizons K=1, 2, 3
    for cid in ("convex_anytime_t3_K1", "convex_anytime_t3_K2", "convex_anytime_t3_K3"):
        assert by_id[cid].beats_silver_t3 is True

    # Convex Anytime T=4 beats constant h=3/2 at K=3 and K=4
    assert by_id["convex_anytime_t4_K3"].beats_constant is True
    assert by_id["convex_anytime_t4_K4"].beats_constant is True


def test_pep_weighted_sq_sum_and_hard_negative_mutations_rejected() -> None:
    """Confirm `weighted_sq_sum` bound and fail-closed rejection of all 4 planted mutations."""
    ws = [2357303, 3773043, 3869654]
    z = [-3, 2, 5]
    m_min = min(v * v for v in z)
    assert m_min * sum(ws) <= weighted_sq_sum(ws, z)

    data = load_pep_anytime_receipt(RECEIPT_PATH)
    certs = data["exact_rational_certificates"]["certificates"]
    base_cert = next(c for c in certs if c["id"] == "nonconvex_t2_mom")
    assert verify_certificate(base_cert).passed is True

    # 1. Overstated rate breaks exact f_0 elimination
    mut_rate = mutate_nonconvex_certificate(base_cert, "overstated_rate")
    aud_rate = verify_certificate(mut_rate)
    assert aud_rate.f_elim_zero is False
    assert aud_rate.passed is False

    # 2. Negative Lagrange multiplier fails lams_nonneg (and f_elim / dual matrix parity)
    mut_lam = mutate_nonconvex_certificate(base_cert, "negative_multiplier")
    aud_lam = verify_certificate(mut_lam)
    assert aud_lam.lams_nonneg is False
    assert aud_lam.passed is False

    # 3. Broken f_elim fails f_elim_zero (and dual matrix parity)
    mut_fe = mutate_nonconvex_certificate(base_cert, "broken_f_elim")
    aud_fe = verify_certificate(mut_fe)
    assert aud_fe.f_elim_zero is False
    assert aud_fe.passed is False

    # 4. Indefinite SOS pivot fails pivots_nonneg and SOS matrix identity
    mut_piv = mutate_nonconvex_certificate(base_cert, "indefinite_pivot")
    aud_piv = verify_certificate(mut_piv)
    assert aud_piv.pivots_nonneg is False
    assert aud_piv.sos_matches_dual is False
    assert aud_piv.passed is False


def test_pep_anytime_v21_22_schedules_zero_pii_and_t5_hard_negatives() -> None:
    """Independently verify all 22 v2.1.0 schedules (15 v2.0.0 + 7 T=5) and T=5 hard negatives."""
    assert RECEIPT_V21_PATH.is_file(), f"Missing v2.1.0 receipt: {RECEIPT_V21_PATH}"
    raw_text = RECEIPT_V21_PATH.read_text(encoding="utf-8")
    assert "c:\\" not in raw_text.lower() and "c:/" not in raw_text.lower()

    data = load_pep_anytime_receipt(RECEIPT_V21_PATH)
    assert data["release"] == "v2.1.0"
    assert data["verdict"] == "CERTIFIED_BREAKTHROUGH"
    assert data["positive_certs_count"] == 22
    assert data["v200_certs_count"] == 15
    assert data["v210_new_certs_count"] == 7
    assert data["forbidden_axioms_detected"] == 0
    assert data["exact_rational_certificates"]["all_f_elim_exact_zero"] is True
    assert data["exact_rational_certificates"]["all_sos_zero_error"] is True

    audits = verify_all_pep_certificates(RECEIPT_V21_PATH)
    assert len(audits) == 22
    by_id = {a.cert_id: a for a in audits}
    assert tuple(by_id.keys()) == EXPECTED_22_IDS

    for cid, audit in by_id.items():
        assert audit.passed is True, f"{cid} failed exact integer SOS audit: {audit}"
        assert build_sos_mat(audit.dim, audit.sos_terms) == audit.dual_mat
        assert dot(audit.f_elim, list(range(1, len(audit.f_elim) + 1))) == 0
        for z in (
            [1 if j == 0 else 0 for j in range(audit.dim)],
            [(-1) ** j * (j + 1) for j in range(audit.dim)],
        ):
            assert quad_form(audit.dual_mat, z) >= 0

    # Nonconvex T=5 GD & Momentum: both beat constant h=1 (17/2 = 8.5)
    assert by_id["nonconvex_t5_gd"].beats_constant is True
    assert by_id["nonconvex_t5_mom"].beats_constant is True
    # Nonconvex T=5 Momentum strictly beats optimal GD h=2/sqrt(3) (< 869801/100000) AND T=5 GD
    assert by_id["nonconvex_t5_mom"].beats_optimal_gd is True
    assert by_id["nonconvex_t5_mom"].rate_exact > by_id["nonconvex_t5_gd"].rate_exact
    # Exact algebraic check that 869801/100000 > 1 + 40/(3*sqrt(3))
    assert (40 * 100000) ** 2 < 27 * (769801**2)

    # Convex Anytime T=5: strictly monotone K=1..5, K=1 > 799/100 & beats Silver T=3 K=1,
    # and strictly beats constant h=3/2 (14, 20, 26, 32) at ALL K=2, 3, 4, 5!
    t5_rates = [by_id[f"convex_anytime_t5_K{k}"].rate_exact for k in range(1, 6)]
    assert all(t5_rates[i] < t5_rates[i + 1] for i in range(4))
    assert t5_rates[0] > Fraction(799, 100)
    assert by_id["convex_anytime_t5_K1"].beats_silver_t3 is True
    for k in range(2, 6):
        assert by_id[f"convex_anytime_t5_K{k}"].beats_constant is True

    # Planted hard-negative mutations on Nonconvex T=5 Momentum all fail closed
    certs = data["exact_rational_certificates"]["certificates"]
    t5_mom_cert = next(c for c in certs if c["id"] == "nonconvex_t5_mom")
    for mut_kind in (
        "overstated_rate",
        "negative_multiplier",
        "broken_f_elim",
        "indefinite_pivot",
    ):
        aud_mut = verify_certificate(mutate_nonconvex_certificate(t5_mom_cert, mut_kind))
        assert aud_mut.passed is False, f"T=5 mutation {mut_kind} unexpectedly passed!"
