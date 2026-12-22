"""Canonical cross-stage IR and CEGIS feedback contracts (`neural2lean-ir-v1`)."""

from __future__ import annotations

from pathlib import Path
from typing import Any, Literal

from pydantic import BaseModel, ConfigDict, Field, model_validator

ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)


class ParamSpec(BaseModel):
    """Scalar parameter quantified over an exact interval or domain."""

    model_config = ConfigDict(extra="forbid")

    name: str = Field(min_length=1)
    interval: tuple[str, str] | None = None


class QuantifiedDomain(BaseModel):
    """Domain specification for universal Lean 4 theorem binding."""

    model_config = ConfigDict(extra="forbid")

    var: str = Field(min_length=1)
    extra_vars: list[str] = Field(default_factory=list)
    type: str = Field(min_length=1)
    params: list[ParamSpec] = Field(default_factory=list)
    size_invariant: bool = True
    trained_n: list[int] = Field(default_factory=list)
    ood_verified_n: list[int] = Field(default_factory=list)


class CertificatePayload(BaseModel):
    """Algebraic proof witness payload emitted by Stage 2 for Stage 3/4 certification."""

    model_config = ConfigDict(extra="forbid")

    kind: Literal[
        "none",
        "constant_gram_q",
        "parametric_gram_qs",
        "putinar",
        "flag_cs",
        "tensor_cp",
    ] = "none"
    Q_raw_f64_npz: str | None = None
    Q_rat_expr: list[list[str]] | None = None
    L_exact: list[list[str]] | None = None
    D_exact: list[str] | None = None
    multipliers: list[str] | None = None
    cleared_denom_poly: str | None = None
    free_params: list[str] = Field(default_factory=list)
    boundary_psd_min_eig: str | None = None

    @model_validator(mode="after")
    def _validate_consistency(self) -> CertificatePayload:
        if self.kind == "parametric_gram_qs" and not self.free_params:
            raise ValueError("parametric_gram_qs requires at least one entry in free_params")
        if self.L_exact is not None and self.D_exact is not None:
            if len(self.L_exact) == 0:
                raise ValueError("L_exact cannot be empty when provided alongside D_exact")
            n_cols = len(self.L_exact[0])
            if any(len(row) != n_cols for row in self.L_exact):
                raise ValueError("L_exact rows must all have identical column count")
            if n_cols != len(self.D_exact):
                raise ValueError(
                    f"L_exact column rank ({n_cols}) must match len(D_exact) ({len(self.D_exact)})"
                )
        if self.Q_rat_expr is not None:
            n_rows = len(self.Q_rat_expr)
            if n_rows == 0 or any(len(row) != n_rows for row in self.Q_rat_expr):
                raise ValueError("Q_rat_expr must be a non-empty square matrix")
        return self


class PrecisionAudit(BaseModel):
    """Precision polish and integer-LLL snapping diagnostics from Stage 2."""

    model_config = ConfigDict(extra="forbid")

    polish_tier: Literal[
        "fp32_only",
        "fp64_lbfgs",
        "mpmath_50",
        "rust_f128",
        "exact_symbolic",
    ]
    sigma_est: float = Field(ge=0.0)
    min_minkowski_gap: float | None = Field(default=None, ge=0.0)
    spurious_guard_passed: bool = True


class Neural2LeanIRv1(BaseModel):
    """Stage 2 -> Stage 3 exact algebraic discovery & proof-witness handoff contract."""

    model_config = ConfigDict(extra="forbid")

    schema_version: Literal["neural2lean-ir-v1"] = "neural2lean-ir-v1"
    target_id: str = Field(min_length=1)
    target_class: Literal[
        "matrix_invariant",
        "graph_bound",
        "sos_certificate",
        "parametric_pep_sos",
        "tensor_factorization",
        "tropical_pl",
    ]
    quantified_domain: QuantifiedDomain
    field: Literal["Q", "Q(sqrt(d))", "Q(s)", "Q(sqrt(d))(s)", "Q(zeta_n)"]
    ast_sexpr: str = Field(min_length=1)
    monomial_basis: list[str] = Field(default_factory=list)
    certificate_payload: CertificatePayload = Field(default_factory=CertificatePayload)
    precision_audit: PrecisionAudit
    guard_ast_sexpr: str | None = None
    metadata: dict[str, Any] = Field(default_factory=dict)

    def to_json_file(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(self.model_dump_json(indent=2), encoding="utf-8")

    @classmethod
    def from_json_file(cls, path: Path) -> Neural2LeanIRv1:
        return cls.model_validate_json(path.read_text(encoding="utf-8"))


class LeanReceipt(BaseModel):
    """Structured Lean 4.36.0 verification receipt enforcing the 5 soundness gates."""

    model_config = ConfigDict(extra="forbid")

    theorem_name: str = Field(min_length=1)
    tier: Literal["tier_a_init", "tier_b_mathlib"]
    lean_version: str = Field(min_length=1)
    mathlib_rev: str | None = None
    rc: int
    elapsed_ms: float = Field(ge=0.0)
    axioms: list[str] = Field(default_factory=list)
    axioms_clean: bool
    non_vacuity_ok: bool
    negative_soundness_ok: bool
    source_path: str | None = None

    def is_promotable(self) -> bool:
        """True iff all 5 automated Lean verification gates pass with clean standard axioms."""
        return (
            self.rc == 0
            and self.axioms_clean
            and self.non_vacuity_ok
            and self.negative_soundness_ok
            and set(self.axioms).issubset(ALLOWED_LEAN_AXIOMS)
        )


class Neural2LeanCegisV1(BaseModel):
    """Stage 4 -> Stage 1 closed-loop CEGIS feedback or certification receipt."""

    model_config = ConfigDict(extra="forbid")

    schema_version: Literal["neural2lean-cegis-v1"] = "neural2lean-cegis-v1"
    target_id: str = Field(min_length=1)
    status: Literal["retrain", "guard_synthesized", "constant_relaxed", "certified"]
    counterexamples: list[dict[str, Any]] = Field(default_factory=list)
    guard_ast_sexpr: str | None = None
    relaxed_const_q: str | None = None
    z3_ms: float | None = Field(default=None, ge=0.0)
    lean_receipt: LeanReceipt | None = None

    @model_validator(mode="after")
    def _validate_status_payload(self) -> Neural2LeanCegisV1:
        if self.status == "certified":
            if self.lean_receipt is None or not self.lean_receipt.is_promotable():
                raise ValueError("status='certified' requires a promotable LeanReceipt")
        elif self.status == "guard_synthesized":
            if not self.guard_ast_sexpr:
                raise ValueError("status='guard_synthesized' requires non-empty guard_ast_sexpr")
        elif self.status == "constant_relaxed":
            if not self.relaxed_const_q:
                raise ValueError("status='constant_relaxed' requires non-empty relaxed_const_q")
        return self

    def to_json_file(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(self.model_dump_json(indent=2), encoding="utf-8")

    @classmethod
    def from_json_file(cls, path: Path) -> Neural2LeanCegisV1:
        return cls.model_validate_json(path.read_text(encoding="utf-8"))
