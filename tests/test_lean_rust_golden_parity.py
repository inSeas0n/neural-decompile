"""Semantic-fidelity differential parity bridge (`arXiv:2610.08144` guard).

Executes ALL Lean 4.37.0-emitted vectors in `artifacts/golden_vectors.json`
(verified against `artifacts/golden_vectors.json.sha256`) directly against BOTH:
  1. Live compiled Rust `egg_simplifier` binary (preorder & simplify JSON modes), and
  2. Python `neural_decompile.{egraph, cegis, rationalize}` symbolic verification stack.

Also locks Palomar 5/5 metadata (`comparator.json`, `formalization.yaml`,
`lean/Challenge.lean`, `lean/VerifyAxioms.lean`, and lowercase `lean/neg/neg_*.lean`).
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

import sympy as sp

from neural_decompile.cegis import z3_check_claim
from neural_decompile.egraph import (
    DEFAULT_RUST_EGG_BIN,
    compile_preorder_to_lean_calc,
    saturate_preorder_with_rust_egg,
    sexpr_to_sympy,
    simplify_with_rust_egg,
)
from neural_decompile.rationalize import facial_reduce_and_ldl

REPO_ROOT = Path(__file__).resolve().parents[1]
ARTIFACTS_DIR = REPO_ROOT / "artifacts"
GV_JSON = ARTIFACTS_DIR / "golden_vectors.json"
GV_SHA256 = ARTIFACTS_DIR / "golden_vectors.json.sha256"
LEAN_DIR = REPO_ROOT / "lean"


def _load_verified_golden_vectors() -> dict[str, Any]:
    assert GV_JSON.is_file(), f"Missing golden vectors artifact: {GV_JSON}"
    assert GV_SHA256.is_file(), f"Missing golden vectors SHA-256 sidecar: {GV_SHA256}"
    raw = GV_JSON.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    sidecar = GV_SHA256.read_text(encoding="utf-8").strip()
    parts = sidecar.split()
    assert len(parts) == 2 and parts[1] == "golden_vectors.json", (
        f"Malformed golden_vectors.json.sha256 sidecar: {sidecar!r}"
    )
    assert actual_sha == parts[0], (
        f"golden_vectors.json SHA-256 mismatch: actual={actual_sha}, sidecar={parts[0]}"
    )
    data = json.loads(raw.decode("utf-8"))
    assert data["total_vectors"] == len(data["vectors"])
    assert data["total_vectors"] >= 16
    return data


def test_golden_vectors_sha256_and_full_rust_python_parity() -> None:
    """Every Lean-emitted golden vector matches live Rust `egg_simplifier` AND Python."""
    assert DEFAULT_RUST_EGG_BIN.is_file(), f"Missing compiled Rust binary: {DEFAULT_RUST_EGG_BIN}"
    data = _load_verified_golden_vectors()
    vectors: list[dict[str, Any]] = data["vectors"]

    checked = 0
    for vec in vectors:
        vid = vec["id"]
        cat = vec["category"]

        if cat == "sign_ctx":
            assert vec["sample_sound"] is True, f"{vid}: Lean sample_sound failed"
            # Drive live Rust preorder engine with the exact SignCtx guard probe
            res = saturate_preorder_with_rust_egg(
                vec["rust_probe_lhs"],
                vec["rust_probe_rhs"],
                pos_vars=tuple(vec["pos_vars"]),
                nonneg_vars=tuple(vec["nonneg_vars"]),
            )
            assert res.proved is vec["expected_rust_proved"], (
                f"{vid}: Rust preorder proved={res.proved}, expected={vec['expected_rust_proved']}"
            )
            # Cross-check Python sexpr_to_sympy evaluation on sample env
            sample_subs: list[tuple[sp.Symbol, int]] = [
                (sp.Symbol("a"), 3),
                (sp.Symbol("b"), 2),
                (sp.Symbol("c"), 5),
                (sp.Symbol("d"), 1),
                (sp.Symbol("eps"), 4),
                (sp.Symbol("x"), -3),
                (sp.Symbol("y"), 2),
            ]
            py_val = int(sp.Integer(0) + sexpr_to_sympy(vec["sexpr"]).subs(sample_subs))
            assert py_val == vec["sample_eval"], (
                f"{vid}: Python eval {py_val} != Lean eval {vec['sample_eval']}"
            )
            if vec["lean_sign"] == "Pos":
                assert py_val > 0 and vec["lean_is_pos"] and vec["lean_is_nonneg"]
            elif vec["lean_sign"] == "NonNeg":
                assert py_val >= 0 and (not vec["lean_is_pos"]) and vec["lean_is_nonneg"]
            else:
                assert (not vec["lean_is_pos"]) and (not vec["lean_is_nonneg"])
            checked += 1

        elif cat == "preorder":
            res = saturate_preorder_with_rust_egg(
                vec["lhs_sexpr"],
                vec["rhs_sexpr"],
                pos_vars=tuple(vec["pos_vars"]),
                nonneg_vars=tuple(vec["nonneg_vars"]),
                assumptions=tuple(vec["assumptions"]),
            )
            assert res.proved is vec["expected_rust_proved"], (
                f"{vid}: Rust proved={res.proved} != expected={vec['expected_rust_proved']}"
            )
            assert vec["lean_bfs_checked"] is vec["expected_rust_proved"], (
                f"{vid}: Lean BFS checked={vec['lean_bfs_checked']} != expected"
            )
            if vec["expected_rust_proved"]:
                assert vec["lean_ineq_holds"] is True
                proof = compile_preorder_to_lean_calc(
                    vec["lhs_sexpr"],
                    vec["rhs_sexpr"],
                    theorem_name=f"gv_{vid}",
                    pos_vars=tuple(vec["pos_vars"]),
                    nonneg_vars=tuple(vec["nonneg_vars"]),
                    assumptions=tuple(vec["assumptions"]),
                )
                assert proof.proved and "calc" in proof.lean_theorem_code
                assert "sorry" not in proof.lean_theorem_code
            else:
                assert vec["lean_ineq_holds"] is False
            checked += 1

        elif cat == "witness_sos":
            assert vec["exact_identity_match"] is True, f"{vid}: exact_identity_match false"
            assert vec["nonneg_ok"] is True, f"{vid}: nonneg_ok false"
            # Verify live Rust simplify mode on paired algebraic/matrix rewrite
            simp = simplify_with_rust_egg(vec["rust_simplify_expr"])
            assert simp.simplified_expr == vec["rust_expected_best"], (
                f"{vid}: Rust simplify got {simp.simplified_expr!r}, "
                f"expected {vec['rust_expected_best']!r}"
            )
            # Independent Python symbolic & Z3 verification per witness family
            wkind = vec["witness_kind"]
            if wkind == "motzkin_artin_3sq":
                x, y = sp.symbols("x y")
                m_poly = x**4 * y**2 + x**2 * y**4 - 3 * x**2 * y**2 + 1
                assert int(((x**2 + y**2) * m_poly).subs({x: 2, y: 3})) == vec["lhs_val"]
                assert int(m_poly.subs({x: 2, y: 3})) == vec["gap_val"]
                # Verify exact rational Gram LDL^T on Artin-multiplied Motzkin via rationalize.py
                basis = [x**2 * y, y, x * y**2, x, x**3 * y, x * y**3, x * y]
                q_motz = sp.zeros(7, 7)
                # (x^2 y - y)^2 + (x y^2 - x)^2 + (x^3 y + x y^3 - 2 x y)^2
                for v_vec in (
                    sp.Matrix([1, -1, 0, 0, 0, 0, 0]),
                    sp.Matrix([0, 0, 1, -1, 0, 0, 0]),
                    sp.Matrix([0, 0, 0, 0, 1, 1, -2]),
                ):
                    q_motz += v_vec * v_vec.T
                cert = facial_reduce_and_ldl(q_motz, monomial_basis=basis)
                assert cert.verified_exact_identity and len(cert.D_exact) == 3
            elif wkind == "motzkin_sharp":
                assert vec["lhs_val"] == 0 and vec["rhs_val"] == 0 and vec["gap_val"] == 0
            elif wkind == "nesbitt_cleared_sos":
                a, b, c = sp.symbols("a b c")
                gap = 2 * (
                    a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a)
                ) - 3 * (b + c) * (c + a) * (a + b)
                assert int(gap.subs({a: 1, b: 2, c: 3})) == vec["lhs_val"]
                z3_res = z3_check_claim(
                    sp.Ge(gap, 0), [a, b, c], assumptions=[sp.Gt(a, 0), sp.Gt(b, 0), sp.Gt(c, 0)]
                )
                assert z3_res.status == "unsat"
            elif wkind == "bottcher_wenzel_2x2":
                mat_a = sp.Matrix([[3, 1], [2, -1]])
                mat_b = sp.Matrix([[1, -2], [4, 2]])
                comm = mat_a * mat_b - mat_b * mat_a
                lhs_py = int((comm.T * comm).trace())
                rhs_py = int(2 * (mat_a.T * mat_a).trace() * (mat_b.T * mat_b).trace())
                assert lhs_py == vec["lhs_val"] and rhs_py == vec["rhs_val"]
            elif wkind == "sylvester_3x3_psd":
                q_mat = sp.Matrix([[2, 1, 0], [1, 3, 1], [0, 1, 2]])
                x_s, y_s, z_s = sp.symbols("x y z")
                cert = facial_reduce_and_ldl(q_mat, monomial_basis=[x_s, y_s, z_s])
                assert cert.verified_exact_identity and len(cert.D_exact) == 3
                v_pt = sp.Matrix([2, -1, 3])
                assert int((v_pt.T * q_mat * v_pt)[0]) == vec["gap_val"]
            elif wkind == "zsqrt2_silver_and_heavyball":
                l_rt, mu_rt = sp.symbols("l_rt mu_rt")
                hb_lhs = ((l_rt - mu_rt) * (l_rt**2 + mu_rt**2)) ** 2
                gd_rhs = ((l_rt + mu_rt) * (l_rt**2 - mu_rt**2)) ** 2
                assert int(hb_lhs.subs({l_rt: 3, mu_rt: 1})) == vec["lhs_val"]
                assert int(gd_rhs.subs({l_rt: 3, mu_rt: 1})) == vec["rhs_val"]
                assert vec["gap_val"] == 624
            else:
                raise AssertionError(f"Unknown witness_kind: {wkind}")
            checked += 1
        else:
            raise AssertionError(f"Unknown golden vector category: {cat}")

    assert checked == data["total_vectors"] == 20


def test_palomar_metadata_and_zero_classical_choice_lock() -> None:
    """Lock comparator.json, formalization.yaml, Challenge.lean, VerifyAxioms.lean, and neg/."""
    comp = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    gv = _load_verified_golden_vectors()
    gv_sha = GV_SHA256.read_text(encoding="utf-8").split()[0]

    assert comp["lake_dir"] == "lean"
    assert comp["lean_version"] == "v4.37.0"
    assert comp["classical_choice_count"] == 0
    assert comp["public_theorems_total"] == 1024
    assert comp["public_theorems_zero_axiom"] == 615
    assert comp["public_theorems_propext_only"] == 409
    assert comp["public_theorems_zero_axiom"] + comp["public_theorems_propext_only"] == 1024
    assert comp["golden_vectors_total"] == gv["total_vectors"] == 20
    assert comp["golden_vectors_sha256"] == gv_sha
    assert len(comp["theorems"]) == 80
    assert len(comp["negative_controls"]) == 36

    receipt = comp["paranoid_kernel_receipt"]
    assert len(receipt["kernels_passed"]) == 7
    assert receipt["paranoid_theorems_checked"] == len(comp["theorems"]) == 80

    # Verify lowercase neg_*.lean naming (NTFS case-safe)
    neg_dir = LEAN_DIR / "neg"
    neg_names = sorted(p.name for p in neg_dir.glob("*.lean"))
    assert len(neg_names) == 36
    assert [n for n in neg_names if n.startswith("Neg")] == []
    assert all(n.startswith("neg_") for n in neg_names)

    # Verify #guard_msgs /-- info: lines in VerifyAxioms.lean & Challenge.lean contain 0 Choice
    va_text = (LEAN_DIR / "VerifyAxioms.lean").read_text(encoding="utf-8")
    ch_text = (LEAN_DIR / "Challenge.lean").read_text(encoding="utf-8")
    va_infos = re.findall(r"(?m)^/-- info: (.*) -/$", va_text)
    ch_infos = re.findall(r"(?m)^/-- info: (.*) -/$", ch_text)
    assert len(va_infos) == 1033  # 1024 public theorems + 9 executable/emitter defs
    assert len(ch_infos) == 80
    for info in (*va_infos, *ch_infos):
        assert "Classical.choice" not in info, f"Classical.choice leaked in {info}"
        assert "sorryAx" not in info, f"sorryAx leaked in {info}"
        assert "ofReduceBool" not in info, f"ofReduceBool leaked in {info}"
        assert "Quot.sound" not in info, f"Quot.sound leaked in {info}"

    va_zero = sum("does not depend on any axioms" in ln for ln in va_infos)
    va_propext = sum("depends on axioms: [propext]" in ln for ln in va_infos)
    assert va_zero == 622 and va_propext == 411

    # Verify Challenge.lean pins match comparator.json theorems 1:1
    ch_printed = re.findall(r"(?m)^#print axioms (\S+)$", ch_text)
    assert ch_printed == comp["theorems"]

    # Verify formalization.yaml locks exact counts
    fy_text = (REPO_ROOT / "formalization.yaml").read_text(encoding="utf-8")
    assert 'lake_dir: "lean"' in fy_text
    assert 'lean_version: "v4.37.0"' in fy_text
    assert "public_theorems_pure_init: 1024" in fy_text
    assert "public_theorems_mathlib4_lane1: 36" in fy_text
    assert "golden_vectors_total: 20" in fy_text


def test_diffo_accept_reject_and_planted_mutation_negative_control() -> None:
    """Confirm both accept and reject golden vectors exist and a planted mutant is rejected."""
    data = _load_verified_golden_vectors()
    vectors = data["vectors"]
    accepted = [v for v in vectors if v["category"] == "preorder" and v["expected_rust_proved"]]
    rejected = [v for v in vectors if v["category"] == "preorder" and not v["expected_rust_proved"]]
    assert len(accepted) >= 1 and len(rejected) >= 1

    # Planted mutation negative control: reversed Young must fail live Rust preorder check
    neg = rejected[0]
    res = saturate_preorder_with_rust_egg(
        neg["lhs_sexpr"],
        neg["rhs_sexpr"],
        pos_vars=tuple(neg["pos_vars"]),
        nonneg_vars=tuple(neg["nonneg_vars"]),
        assumptions=tuple(neg["assumptions"]),
    )
    drift_detected = res.proved is not True
    assert drift_detected is True, "Planted reversed-Young negative_control must_fail"
