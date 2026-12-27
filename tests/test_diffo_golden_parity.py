#!/usr/bin/env python3
"""Diffo C3/A Lean-to-Rust/Python golden-vector parity & mutation negative-control test."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
from typing import Any

import sympy as sp

from neural_decompile.egraph import (
    DEFAULT_RUST_EGG_BIN,
    saturate_preorder_with_rust_egg,
    sexpr_to_sympy,
    simplify_with_rust_egg,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
GOLDEN_PATH = REPO_ROOT / "artifacts" / "golden_vectors.json"
GOLDEN_SHA256_PATH = REPO_ROOT / "artifacts" / "golden_vectors.json.sha256"

_SAMPLE_ENV: list[tuple[sp.Symbol, int]] = [
    (sp.Symbol("a"), 3),
    (sp.Symbol("b"), 2),
    (sp.Symbol("c"), 5),
    (sp.Symbol("d"), 1),
    (sp.Symbol("eps"), 4),
    (sp.Symbol("x"), -3),
    (sp.Symbol("y"), 2),
]


def _evaluate_golden_vector_parity(doc: dict[str, Any]) -> list[str]:
    """Compare Lean-emitted golden vectors against the live Rust + Python reference evaluators."""
    mismatches: list[str] = []
    vectors = doc.get("vectors", [])
    if len(vectors) != int(doc.get("total_vectors", -1)):
        mismatches.append(f"total_vectors mismatch: {len(vectors)} != {doc.get('total_vectors')}")

    for vec in vectors:
        vid = str(vec.get("id", "<unknown>"))
        cat = str(vec.get("category", ""))
        if cat == "sign_ctx":
            if vec.get("sample_sound") is not True:
                mismatches.append(f"{vid}: lean sample_sound false")
            py_val = int(sp.Integer(0) + sexpr_to_sympy(vec["sexpr"]).subs(_SAMPLE_ENV))
            if py_val != int(vec["sample_eval"]):
                mismatches.append(f"{vid}: sample_eval drift {py_val} != {vec['sample_eval']}")
            rust_res = saturate_preorder_with_rust_egg(
                vec["rust_probe_lhs"],
                vec["rust_probe_rhs"],
                pos_vars=tuple(vec["pos_vars"]),
                nonneg_vars=tuple(vec["nonneg_vars"]),
            )
            exp_rust = vec["expected_rust_proved"]
            if rust_res.proved is not exp_rust:
                mismatches.append(f"{vid}: rust proved={rust_res.proved} != expected={exp_rust}")
        elif cat == "preorder":
            rust_res = saturate_preorder_with_rust_egg(
                vec["lhs_sexpr"],
                vec["rhs_sexpr"],
                pos_vars=tuple(vec["pos_vars"]),
                nonneg_vars=tuple(vec["nonneg_vars"]),
                assumptions=tuple(vec["assumptions"]),
            )
            exp_rust = vec["expected_rust_proved"]
            if rust_res.proved is not exp_rust:
                mismatches.append(
                    f"{vid}: rust preorder proved={rust_res.proved} != expected={exp_rust}"
                )
            if vec["lean_bfs_checked"] is not exp_rust:
                mismatches.append(
                    f"{vid}: lean_bfs_checked={vec['lean_bfs_checked']} != expected={exp_rust}"
                )
            if vec["lean_ineq_holds"] is not exp_rust:
                mismatches.append(
                    f"{vid}: lean_ineq_holds={vec['lean_ineq_holds']} != expected={exp_rust}"
                )
        elif cat == "witness_sos":
            if vec.get("exact_identity_match") is not True or vec.get("nonneg_ok") is not True:
                mismatches.append(f"{vid}: witness_sos soundness flags failed")
            simp = simplify_with_rust_egg(vec["rust_simplify_expr"])
            exp_best = vec["rust_expected_best"]
            if simp.simplified_expr != exp_best:
                mismatches.append(f"{vid}: rust simplify {simp.simplified_expr!r} != {exp_best!r}")
        else:
            mismatches.append(f"{vid}: unknown category {cat!r}")
    return mismatches


def test_diffo_lean_model_vs_rust_python_golden_vectors() -> None:
    """Verify Lean 4.37.0 golden_vectors.json accept + reject cases against live Rust & Python."""
    assert DEFAULT_RUST_EGG_BIN.is_file(), f"Missing compiled Rust binary: {DEFAULT_RUST_EGG_BIN}"
    assert GOLDEN_PATH.is_file(), f"Missing Lean-emitted {GOLDEN_PATH}"
    assert GOLDEN_SHA256_PATH.is_file(), f"Missing SHA-256 sidecar {GOLDEN_SHA256_PATH}"

    raw = GOLDEN_PATH.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    expected_sha = GOLDEN_SHA256_PATH.read_text(encoding="utf-8").strip().split()[0]
    assert actual_sha == expected_sha, (
        f"golden_vectors.json SHA-256 drift: {actual_sha} != {expected_sha}"
    )

    lean_doc = json.loads(raw.decode("utf-8"))
    vectors = lean_doc["vectors"]

    # Confirm both positive (accept) and negative (reject) cases exist across sign_ctx and preorder.
    accept_sign = [v for v in vectors if v["category"] == "sign_ctx" and v["expected_rust_proved"]]
    reject_sign = [
        v for v in vectors if v["category"] == "sign_ctx" and not v["expected_rust_proved"]
    ]
    accept_pre = [v for v in vectors if v["category"] == "preorder" and v["expected_rust_proved"]]
    reject_pre = [
        v for v in vectors if v["category"] == "preorder" and not v["expected_rust_proved"]
    ]
    accept_sos = [
        v for v in vectors if v["category"] == "witness_sos" and v["exact_identity_match"]
    ]

    assert len(accept_sign) >= 1 and len(reject_sign) >= 1
    assert len(accept_pre) >= 1 and len(reject_pre) >= 1
    assert len(accept_sos) >= 1

    mismatches = _evaluate_golden_vector_parity(lean_doc)
    assert mismatches == [], f"Live Lean-vs-Rust/Python golden parity drift: {mismatches}"


def test_diffo_planted_mutation_negative_control_must_fail(tmp_path: Path) -> None:
    """Mutation negative control: tampering Lean golden vectors MUST be caught as parity drift."""
    original = json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))
    mutant = copy.deepcopy(original)

    # Plant 4 orthogonal mutations: flip a sign_ctx reject -> accept, perturb sample_eval,
    # flip a preorder accept -> reject, and corrupt a witness_sos expected simplified output.
    sign_idx = next(
        i for i, v in enumerate(mutant["vectors"]) if v["id"] == "v06_sign_unknown_add_pos"
    )
    pre_idx = next(i for i, v in enumerate(mutant["vectors"]) if v["id"] == "v08_pre_young_2ab")
    sos_idx = next(i for i, v in enumerate(mutant["vectors"]) if v["id"] == "v15_sos_motzkin_2_3")

    mutant["vectors"][sign_idx]["expected_rust_proved"] = True
    mutant["vectors"][sign_idx]["sample_eval"] = (
        int(mutant["vectors"][sign_idx]["sample_eval"]) + 99
    )
    mutant["vectors"][pre_idx]["expected_rust_proved"] = False
    mutant["vectors"][sos_idx]["rust_expected_best"] = "(sq (+ a c))"
    mutant["total_vectors"] = int(mutant["total_vectors"]) + 1

    mutant_path = tmp_path / "tampered_golden_vectors.json"
    mutant_path.write_text(json.dumps(mutant, indent=2) + "\n", encoding="utf-8", newline="\n")
    tampered_loaded = json.loads(mutant_path.read_text(encoding="utf-8"))

    mismatches = _evaluate_golden_vector_parity(tampered_loaded)
    drift_detected = len(mismatches) >= 5
    assert drift_detected is True, (
        f"Planted golden-vector mutant must_fail parity check: {mismatches}"
    )
