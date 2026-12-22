"""End-to-end verification tests for the 8 Wave 2 zero-GPU certified Mathlib4 modules."""

from __future__ import annotations

import importlib.util
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

from neural_decompile.lean_harness import (
    ALLOWED_LEAN_AXIOMS,
    LeanHarness,
    parse_print_axioms,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
FORMAL_DIR = REPO_ROOT / "formal"
TIER_B_DIR = FORMAL_DIR / "NeuralDecompile" / "Discovered" / "TierB"
SPRINT_SCRIPT = REPO_ROOT / "scripts" / "run_symbolic_cert_sprint.py"

EXPECTED_MODULES: tuple[str, ...] = (
    "GdStrongConvexContraction",
    "SilverStepsizeT3Mathlib",
    "HeavyBallQuadraticLyapunov",
    "PolyakPlDescentMathlib",
    "BottcherWenzel2x2Mathlib",
    "SchurComplementPsdMathlib",
    "MotzkinAndNesbittSosMathlib",
    "GraphC4SpectralMathlib",
)

FORBIDDEN_TOKENS_RE = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*(?:private\s+|public\s+)?axiom\s+",
    re.MULTILINE,
)


def _load_sprint_module() -> Any:
    spec = importlib.util.spec_from_file_location("run_symbolic_cert_sprint", SPRINT_SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules["run_symbolic_cert_sprint"] = mod
    spec.loader.exec_module(mod)
    return mod


def test_all_eight_discovered_modules_present_imported_and_hygienic() -> None:
    """All 8 new Tier-B modules exist, are imported in NeuralDecompile.lean, and have 0 sorry."""
    root_text = (FORMAL_DIR / "NeuralDecompile.lean").read_text(encoding="utf-8")
    for mod_name in EXPECTED_MODULES:
        lean_file = TIER_B_DIR / f"{mod_name}.lean"
        assert lean_file.is_file(), f"Missing certified module: {lean_file}"
        raw_bytes = lean_file.read_bytes()
        assert not raw_bytes.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {lean_file}"
        text = raw_bytes.decode("utf-8")
        assert FORBIDDEN_TOKENS_RE.search(text) is None, f"Forbidden token in {lean_file}"
        assert "#print axioms " in text, f"Missing #print axioms in {lean_file}"
        assert f"NeuralDecompile.Discovered.TierB.{mod_name}" in root_text


def test_lake_build_verifies_all_modules_with_clean_axioms() -> None:
    """`lake build` succeeds with rc=0 and every theorem depends ONLY on standard Lean axioms."""
    harness = LeanHarness()
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    if harness.toolchain_bin_dir.exists():
        env["PATH"] = f"{harness.toolchain_bin_dir}{os.pathsep}{env.get('PATH', '')}"

    proc = subprocess.run(
        [str(harness.lake_exe), "build"],
        cwd=str(FORMAL_DIR),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=180.0,
        check=False,
    )
    assert proc.returncode == 0, f"lake build failed:\n{proc.stdout}\n{proc.stderr}"
    combined = f"{proc.stdout}\n{proc.stderr}"
    axioms_map = parse_print_axioms(combined)
    assert "sorryAx" not in combined

    expected_thms = [
        "NeuralDecompile.Discovered.TierB.cocoercive_grad_lower_FmuL",
        "NeuralDecompile.Discovered.TierB.gd_strong_convex_contraction_mathlib",
        "NeuralDecompile.Discovered.TierB.silver_stepsize_t3_mathlib",
        "NeuralDecompile.Discovered.TierB.heavy_ball_lyapunov_psd_mathlib",
        "NeuralDecompile.Discovered.TierB.heavy_ball_quadratic_lyapunov_mathlib",
        "NeuralDecompile.Discovered.TierB.heavy_ball_beats_gd_rate_mathlib",
        "NeuralDecompile.Discovered.TierB.polyak_pl_general_stepsize_mathlib",
        "NeuralDecompile.Discovered.TierB.polyak_pl_gd_descent_mathlib",
        "NeuralDecompile.Discovered.TierB.polyak_pl_optimal_stepsize_mathlib",
        "NeuralDecompile.Discovered.TierB.bottcher_wenzel_2x2_mathlib",
        "NeuralDecompile.Discovered.TierB.schur_complement_det_mathlib_universal",
        "NeuralDecompile.Discovered.TierB.schur_complement_det_mathlib",
        "NeuralDecompile.Discovered.TierB.schur_2x2_psd_quad_mathlib",
        "NeuralDecompile.Discovered.TierB.sylvester_3x3_psd_quad_mathlib",
        "NeuralDecompile.Discovered.TierB.motzkin_artin_rational_sos_mathlib",
        "NeuralDecompile.Discovered.TierB.nesbitt_inequality_mathlib",
        "NeuralDecompile.Discovered.TierB.preorder_weighted_young_calc",
        "NeuralDecompile.Discovered.TierB.preorder_cauchy_schwarz_3d_calc",
        "NeuralDecompile.Discovered.TierB.graph_c4_trace_identity_mathlib",
        "NeuralDecompile.Discovered.TierB.graph_c4_spectral_lower_bound_mathlib",
    ]
    for thm in expected_thms:
        ax = axioms_map.get(thm)
        assert ax is not None, f"Missing #print axioms output for {thm} in lake build"
        assert "sorryAx" not in ax
        assert set(ax).issubset(ALLOWED_LEAN_AXIOMS), f"Non-standard axioms for {thm}: {ax}"


def test_all_eight_modules_z3_and_negative_lean_falsification() -> None:
    """Every module passes Z3 unsat + negative sat counterexample AND fails negative Lean build."""
    mod = _load_sprint_module()
    harness = LeanHarness()
    specs = mod.build_all_modules(harness)
    assert len(specs) == 8

    for spec in specs:
        assert spec.z3_positive_status == "unsat", (
            f"{spec.module_name} Z3 positive != unsat: {spec.z3_positive_status}"
        )
        assert spec.z3_negative_status == "sat", (
            f"{spec.module_name} Z3 negative != sat: {spec.z3_negative_status}"
        )
        assert spec.z3_negative_witness, f"{spec.module_name} missing Z3 counterexample witness"

        # Paired negative Lean control MUST fail with non-zero exit code!
        neg_res = harness.compile_snippet(
            spec.negative_lean_code, tier="tier_b_mathlib", timeout_s=90.0
        )
        assert neg_res.rc != 0, (
            f"Negative control for {spec.module_name} unexpectedly compiled with rc=0!"
        )
