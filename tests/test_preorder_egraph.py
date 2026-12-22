"""Unit & live Lean 4.36.0 integration tests for preorder / inequality e-graph saturation."""

from __future__ import annotations

import pytest

from neural_decompile.egraph import (
    DEFAULT_RUST_EGG_BIN,
    PreorderProofError,
    compile_preorder_to_lean_calc,
    emit_raw_inequality_snippet,
    saturate_preorder_with_rust_egg,
)
from neural_decompile.lean_harness import ALLOWED_LEAN_AXIOMS, DEFAULT_FORMAL_DIR, LeanHarness

HAS_MATHLIB_LANE1 = (
    DEFAULT_FORMAL_DIR / ".lake" / "build" / "lib" / "lean" / "NeuralDecompile" / "CertBase.olean"
).is_file()

PREORDER_CASES: list[tuple[str, str, str, tuple[str, ...], tuple[str, ...], tuple[str, ...]]] = [
    ("sq_nonneg_sum", "0", "(+ (sq a) (sq b))", (), (), ()),
    ("young_2ab", "(* 2 (* a b))", "(+ (sq a) (sq b))", (), (), ()),
    (
        "weighted_young",
        "(* 2 (* a b))",
        "(+ (* eps (sq a)) (* (/ 1 eps) (sq b)))",
        (),
        ("eps",),
        (),
    ),
    (
        "cs_2d",
        "(sq (+ (* a1 b1) (* a2 b2)))",
        "(* (+ (sq a1) (sq a2)) (+ (sq b1) (sq b2)))",
        (),
        (),
        (),
    ),
    (
        "cs_3d",
        "(sq (+ (+ (* a1 b1) (* a2 b2)) (* a3 b3)))",
        "(* (+ (+ (sq a1) (sq a2)) (sq a3)) (+ (+ (sq b1) (sq b2)) (sq b3)))",
        (),
        (),
        (),
    ),
    (
        "amgm_3_sq",
        "(+ (+ (* a b) (* b c)) (* c a))",
        "(+ (+ (sq a) (sq b)) (sq c))",
        (),
        (),
        (),
    ),
    (
        "schur_2x2_lower",
        "(* (- c (/ (sq b) a)) (sq y))",
        "(+ (+ (* a (sq x)) (* 2 (* b (* x y)))) (* c (sq y)))",
        (),
        ("a",),
        (),
    ),
    (
        "schur_2x2_psd",
        "0",
        "(+ (+ (* a (sq x)) (* 2 (* b (* x y)))) (* c (sq y)))",
        (),
        ("a",),
        ("(le (sq b) (* a c))",),
    ),
    ("abs_tri_3", "(abs (+ (+ a b) c))", "(+ (+ (abs a) (abs b)) (abs c))", (), (), ()),
    (
        "composite_nonneg_scale_add",
        "(+ (* c (* 2 (* a b))) d)",
        "(+ (* c (+ (sq a) (sq b))) d)",
        ("c",),
        (),
        (),
    ),
    ("add_mono_asm", "(+ a c)", "(+ b c)", (), (), ("(le a b)",)),
    ("div_pos_young", "(/ (* 2 (* a b)) d)", "(/ (+ (sq a) (sq b)) d)", (), ("d",), ()),
    ("neg_antimono_young", "(neg (+ (sq a) (sq b)))", "(neg (* 2 (* a b)))", (), (), ()),
]


def test_rust_preorder_saturation_all_families() -> None:
    """Rust egg_simplifier preorder mode proves all 13 algebraic/monotone inequality families."""
    assert DEFAULT_RUST_EGG_BIN.is_file(), f"Missing Rust binary: {DEFAULT_RUST_EGG_BIN}"
    for name, lhs, rhs, nn, pos, asms in PREORDER_CASES:
        proof = compile_preorder_to_lean_calc(
            lhs,
            rhs,
            theorem_name=f"test_pre_{name}",
            nonneg_vars=nn,
            pos_vars=pos,
            assumptions=asms,
            namespace="NeuralDecompile.PreorderTest",
        )
        assert proof.proved, f"{name} failed to prove: {proof.reason}"
        assert len(proof.collapsed_steps) >= 1
        assert "calc" in proof.lean_theorem_code
        assert "sorry" not in proof.lean_theorem_code
        assert f"#print axioms NeuralDecompile.PreorderTest.test_pre_{name}" in (
            proof.lean_theorem_code
        )


@pytest.mark.skipif(
    not HAS_MATHLIB_LANE1, reason="Mathlib4 Lane 1 formal/.lake olean cache not present"
)
def test_preorder_calc_batch_verified_in_lean4() -> None:
    """All 13 compiled Lean 4.36.0 `calc` blocks typecheck with 0 sorryAx & clean axioms."""
    decls: list[str] = [
        "module",
        "",
        "public import NeuralDecompile.CertBase",
        "",
        "namespace NeuralDecompile.PreorderBatch",
        "",
    ]
    print_lines: list[str] = []
    expected_thms: list[str] = []
    for name, lhs, rhs, nn, pos, asms in PREORDER_CASES:
        thm = f"pre_{name}"
        proof = compile_preorder_to_lean_calc(
            lhs,
            rhs,
            theorem_name=thm,
            nonneg_vars=nn,
            pos_vars=pos,
            assumptions=asms,
            namespace="NeuralDecompile.PreorderBatch",
        )
        assert proof.proved
        # Extract the theorem declaration between `public theorem` and `end `
        lines = proof.lean_theorem_code.splitlines()
        start = next(i for i, ln in enumerate(lines) if ln.startswith("public theorem "))
        end = next(i for i in range(start, len(lines)) if ln_is_footer(lines[i]))
        decls.append("\n".join(lines[start:end]))
        decls.append("")
        fq = f"NeuralDecompile.PreorderBatch.{thm}"
        expected_thms.append(fq)
        print_lines.append(f"#print axioms {fq}")

    decls.append("end NeuralDecompile.PreorderBatch")
    decls.append("")
    decls.extend(print_lines)
    batch_code = "\n".join(decls) + "\n"

    harness = LeanHarness()
    res = harness.compile_snippet(batch_code, tier="tier_b_mathlib", timeout_s=120.0)
    assert res.rc == 0, f"Batched preorder Lean calc failed:\n{res.stdout}\n{res.stderr}"
    for fq in expected_thms:
        ax = res.axioms_by_theorem.get(fq)
        assert ax is not None, f"Missing #print axioms for {fq}"
        assert "sorryAx" not in ax
        assert set(ax).issubset(ALLOWED_LEAN_AXIOMS), f"Unexpected axioms for {fq}: {ax}"


def ln_is_footer(line: str) -> bool:
    return line.startswith("end ") or line.startswith("#print axioms")


@pytest.mark.skipif(
    not HAS_MATHLIB_LANE1, reason="Mathlib4 Lane 1 formal/.lake olean cache not present"
)
def test_preorder_verify_5_gates_live() -> None:
    """LeanHarness.verify_preorder_proof executes all 5 soundness gates cleanly."""
    proof = compile_preorder_to_lean_calc(
        "(+ (* c (* 2 (* a b))) d)",
        "(+ (* c (+ (sq a) (sq b))) d)",
        theorem_name="preorder_5gate_young_scale_add",
        nonneg_vars=("c",),
        namespace="NeuralDecompile.PreorderGate",
    )
    harness = LeanHarness()
    receipt = harness.verify_preorder_proof(
        proof, theorem_name="preorder_5gate_young_scale_add"
    )
    assert receipt.is_promotable(), f"5-gate preorder receipt failed: {receipt}"
    assert receipt.axioms_clean
    assert receipt.negative_soundness_ok
    assert receipt.non_vacuity_ok
    assert set(receipt.axioms).issubset(ALLOWED_LEAN_AXIOMS)


@pytest.mark.parametrize(
    ("name", "lhs", "rhs", "nn", "pos"),
    [
        ("reversed_young", "(+ (sq a) (sq b))", "(* 2 (* a b))", (), ()),
        (
            "missing_nonneg_scale",
            "(* c (* 2 (* a b)))",
            "(* c (+ (sq a) (sq b)))",
            (),
            (),
        ),
        (
            "missing_pos_eps",
            "(* 2 (* a b))",
            "(+ (* eps (sq a)) (* (/ 1 eps) (sq b)))",
            (),
            (),
        ),
    ],
)
def test_preorder_negative_falsification_rejected_by_compiler_and_lean(
    name: str,
    lhs: str,
    rhs: str,
    nn: tuple[str, ...],
    pos: tuple[str, ...],
) -> None:
    """False inequalities & missing sign guards are rejected by compiler AND fail Lean."""
    raw = saturate_preorder_with_rust_egg(lhs, rhs, nonneg_vars=nn, pos_vars=pos)
    assert not raw.proved, f"Negative control {name} was unexpectedly proved!"

    with pytest.raises(PreorderProofError):
        compile_preorder_to_lean_calc(
            lhs,
            rhs,
            theorem_name=f"neg_{name}",
            nonneg_vars=nn,
            pos_vars=pos,
            raise_on_unproved=True,
        )

    # Confirm the raw unguarded Lean statement ALSO fails Lean 4.36.0 compilation (rc != 0)
    if HAS_MATHLIB_LANE1:
        raw_lean = emit_raw_inequality_snippet(
            lhs,
            rhs,
            theorem_name=f"neg_raw_{name}",
            nonneg_vars=nn,
            pos_vars=pos,
            tactic="first | linarith | nlinarith | positivity",
        )
        harness = LeanHarness()
        res = harness.compile_snippet(raw_lean, tier="tier_b_mathlib", timeout_s=90.0)
        assert res.rc != 0, f"False negative Lean control {name} unexpectedly compiled!"
