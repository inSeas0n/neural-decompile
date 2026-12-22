"""Unit tests for the canonical `neural2lean-ir-v1` and `neural2lean-cegis-v1` schemas."""

from pathlib import Path

import pytest
from pydantic import ValidationError

from neural_decompile.ir import (
    CertificatePayload,
    LeanReceipt,
    Neural2LeanCegisV1,
    Neural2LeanIRv1,
    ParamSpec,
    PrecisionAudit,
    QuantifiedDomain,
)


def test_ir_constant_gram_roundtrip(tmp_path: Path) -> None:
    ir = Neural2LeanIRv1(
        target_id="scout1_e4_sym",
        target_class="matrix_invariant",
        quantified_domain=QuantifiedDomain(
            var="A",
            type="SymMatrix(n)",
            size_invariant=True,
            trained_n=[4, 5, 6],
            ood_verified_n=[8, 12],
        ),
        field="Q",
        ast_sexpr="(+ (* (rat 1 24) (pow (tr A) 4)) (* (rat -1 4) (tr (matmul A A A A))))",
        monomial_basis=["x^2", "x", "y"],
        certificate_payload=CertificatePayload(
            kind="constant_gram_q",
            L_exact=[["1", "0"], ["0", "1"], ["-1/2", "-1"]],
            D_exact=["4", "3"],
            boundary_psd_min_eig="0",
        ),
        precision_audit=PrecisionAudit(
            polish_tier="fp64_lbfgs",
            sigma_est=3.2e-14,
            min_minkowski_gap=18.4,
            spurious_guard_passed=True,
        ),
    )
    out = tmp_path / "ir.json"
    ir.to_json_file(out)
    loaded = Neural2LeanIRv1.from_json_file(out)
    assert loaded == ir


def test_ir_parametric_pep_roundtrip() -> None:
    ir = Neural2LeanIRv1(
        target_id="scout2a_nag_pep",
        target_class="parametric_pep_sos",
        quantified_domain=QuantifiedDomain(
            var="x",
            type="InnerProductTraj",
            params=[ParamSpec(name="s", interval=("0", "1"))],
            size_invariant=True,
        ),
        field="Q(s)",
        ast_sexpr="(>= (- (* (- 1 s) V_k) V_next) 0)",
        certificate_payload=CertificatePayload(
            kind="parametric_gram_qs",
            L_exact=[["1", "0"], ["(1-s)/(1+s)", "1"]],
            D_exact=["s+1", "(2-s)/(s+1)"],
            cleared_denom_poly="(s+1)^2",
            free_params=["s"],
        ),
        precision_audit=PrecisionAudit(
            polish_tier="fp64_lbfgs",
            sigma_est=1.1e-13,
            min_minkowski_gap=142.0,
            spurious_guard_passed=True,
        ),
    )
    assert ir.certificate_payload.free_params == ["s"]
    assert ir.schema_version == "neural2lean-ir-v1"


def test_certificate_payload_validation_rejects_mismatched_rank() -> None:
    with pytest.raises(ValidationError, match="column rank"):
        CertificatePayload(
            kind="constant_gram_q",
            L_exact=[["1", "0"], ["0", "1"]],
            D_exact=["1"],
        )


def test_parametric_gram_requires_free_params() -> None:
    with pytest.raises(ValidationError, match="free_params"):
        CertificatePayload(
            kind="parametric_gram_qs",
            L_exact=[["1"]],
            D_exact=["s"],
        )


def test_cegis_certified_blocks_dirty_axioms() -> None:
    dirty_receipt = LeanReceipt(
        theorem_name="bad_thm",
        tier="tier_a_init",
        lean_version="4.36.0",
        rc=0,
        elapsed_ms=1200.0,
        axioms=["propext", "Lean.ofReduceBool"],
        axioms_clean=True,
        non_vacuity_ok=True,
        negative_soundness_ok=True,
    )
    assert not dirty_receipt.is_promotable()
    with pytest.raises(ValidationError, match="promotable"):
        Neural2LeanCegisV1(
            target_id="scout1_e4_sym",
            status="certified",
            lean_receipt=dirty_receipt,
        )


def test_cegis_certified_accepts_clean_receipt(tmp_path: Path) -> None:
    clean_receipt = LeanReceipt(
        theorem_name="motzkin_sos",
        tier="tier_a_init",
        lean_version="4.36.0",
        rc=0,
        elapsed_ms=1470.0,
        axioms=["propext", "Classical.choice", "Quot.sound"],
        axioms_clean=True,
        non_vacuity_ok=True,
        negative_soundness_ok=True,
    )
    assert clean_receipt.is_promotable()
    fb = Neural2LeanCegisV1(
        target_id="scout2a_nag_pep",
        status="certified",
        z3_ms=7.9,
        lean_receipt=clean_receipt,
    )
    out = tmp_path / "cegis.json"
    fb.to_json_file(out)
    assert Neural2LeanCegisV1.from_json_file(out) == fb
