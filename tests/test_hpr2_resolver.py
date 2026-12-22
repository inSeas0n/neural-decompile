"""Unit & integration tests for the cold zero-RAM HPR2 Mathlib4 premise fallback resolver."""

from __future__ import annotations

from pathlib import Path

import pytest

from neural_decompile.egraph import resolve_rule_lemma
from neural_decompile.hpr2_resolver import (
    DEFAULT_HPR2_PATH,
    Hpr2PremiseResolver,
    discover_hpr2_path,
)
from neural_decompile.lean_harness import LeanHarness

LIVE_HPR2_PATH = discover_hpr2_path()
HAS_LIVE_HPR2 = LIVE_HPR2_PATH is not None and LIVE_HPR2_PATH.is_file()


def test_hpr2_default_is_zero_pii_and_env_opt_in(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Default HPR2 path is None (zero local paths) and honors NEURAL_DECOMPILE_HPR2_PATH."""
    assert DEFAULT_HPR2_PATH is None
    monkeypatch.delenv("NEURAL_DECOMPILE_HPR2_PATH", raising=False)
    monkeypatch.delenv("HPR2_MATHLIB_PREMISE_PATH", raising=False)
    assert discover_hpr2_path() is None
    with Hpr2PremiseResolver() as unconfigured:
        assert unconfigured.path is None
        assert not unconfigured.is_available()
        assert unconfigured.resolve_query("sq_nonneg") == []

    custom = tmp_path / "custom_mathlib_premise_v2.bin"
    monkeypatch.setenv("NEURAL_DECOMPILE_HPR2_PATH", str(custom))
    assert discover_hpr2_path() == custom
    with Hpr2PremiseResolver() as configured_missing:
        assert configured_missing.path == custom
        assert not configured_missing.is_available()
        assert configured_missing.resolve_rule("young-2ab") == []


def test_hpr2_missing_file_graceful_fallback(tmp_path: Path) -> None:
    """Absent HPR2 index degrades gracefully without raising or allocating."""
    missing = tmp_path / "does_not_exist.bin"
    with Hpr2PremiseResolver(missing) as resolver:
        assert not resolver.is_available()
        assert resolver.meta is None
        assert resolver.error is not None
        assert resolver.resolve_query("sq_nonneg") == []
        assert resolver.resolve_rule("young-2ab") == []


def test_hpr2_corrupt_file_graceful_fallback(tmp_path: Path) -> None:
    """Truncated or invalid-magic HPR2 binaries are rejected cleanly without crashing."""
    bad_small = tmp_path / "truncated.bin"
    bad_small.write_bytes(b"HPR2" + b"\x00" * 32)
    with Hpr2PremiseResolver(bad_small) as resolver:
        assert not resolver.is_available()
        assert resolver.resolve_query("sq_nonneg") == []

    bad_magic = tmp_path / "bad_magic.bin"
    bad_magic.write_bytes(b"NOPE" + b"\x00" * 1024)
    with Hpr2PremiseResolver(bad_magic) as resolver:
        assert not resolver.is_available()
        assert resolver.resolve_rule("sq-nonneg") == []


def test_egraph_and_harness_fallback_when_hpr2_unavailable(tmp_path: Path) -> None:
    """egraph.resolve_rule_lemma and LeanHarness degrade cleanly when HPR2 is absent."""
    offline = Hpr2PremiseResolver(tmp_path / "absent.bin")
    try:
        # Static rule still resolves deterministically from static table
        res_static = resolve_rule_lemma("young-2ab", is_preorder=True, resolver=offline)
        assert res_static.source == "static"
        assert res_static.lean_lemma == "two_mul_le_add_sq"

        # Unmapped rule falls back cleanly to deterministic tactic
        res_unknown = resolve_rule_lemma(
            "custom-unmapped-rule", is_preorder=True, resolver=offline
        )
        assert res_unknown.source == "fallback_tactic"
        assert res_unknown.lean_lemma == "nlinarith"

        harness = LeanHarness(hpr2_resolver=offline)
        assert harness.resolve_mathlib_premises("sq_nonneg") == []
        lemma, source, hits = harness.suggest_lemmas_for_rule(
            "custom-unmapped-rule", is_preorder=True
        )
        assert source == "fallback_tactic"
        assert lemma == "nlinarith"
        assert hits == []
    finally:
        offline.close()


@pytest.mark.skipif(not HAS_LIVE_HPR2, reason="NEURAL_DECOMPILE_HPR2_PATH not configured")
def test_hpr2_live_mathlib_resolution_and_determinism() -> None:
    """Live cold mmap lookup against mathlib_premise_v2.bin resolves real Mathlib4 lemmas."""
    assert LIVE_HPR2_PATH is not None
    with Hpr2PremiseResolver(LIVE_HPR2_PATH) as resolver:
        assert resolver.is_available()
        meta = resolver.meta
        assert meta is not None
        assert meta.num_decls > 200_000
        assert "mathlib4" in meta.corpus_tag.lower()

        expected_hits = [
            ("sq_nonneg", "sq_nonneg"),
            ("two_mul_le_add_sq", "two_mul_le_add_sq"),
            ("Matrix.trace_mul_comm", "Matrix.trace_mul_comm"),
            ("abs_add_le", "abs_add_le"),
            ("mul_le_mul_of_nonneg_left", "mul_le_mul_of_nonneg_left"),
            ("div_le_div_of_nonneg_right", "div_le_div_of_nonneg_right"),
            ("Finset.sum_mul_sq_le_sq_mul_sq", "Finset.sum_mul_sq_le_sq_mul_sq"),
            ("Matrix.det_fromBlocks₁₁", "Matrix.det_fromBlocks₁₁"),
        ]
        for query, expected_qualname in expected_hits:
            hits = resolver.resolve_query(query, top_k=3)
            assert hits, f"Expected HPR2 hit for {query!r}"
            assert hits[0].qualname == expected_qualname, (
                f"Expected #1 hit {expected_qualname!r} for {query!r}, got {hits[0].qualname!r}"
            )
            assert hits[0].signature != ""

        # Deterministic repeat query hits bounded LRU cache
        resolver.clear_cache()
        h1 = resolver.resolve_query("two_mul_le_add_sq", top_k=5)
        h2 = resolver.resolve_query("two_mul_le_add_sq", top_k=5)
        assert [(h.qualname, h.score) for h in h1] == [(h.qualname, h.score) for h in h2]
        assert resolver.cache_info().hits >= 1


@pytest.mark.skipif(not HAS_LIVE_HPR2, reason="NEURAL_DECOMPILE_HPR2_PATH not configured")
def test_hpr2_automated_fallback_in_egraph_and_lean_harness() -> None:
    """Rules absent from static RULE_TO_LEAN_LEMMA resolve dynamically via cold HPR2."""
    assert LIVE_HPR2_PATH is not None
    with Hpr2PremiseResolver(LIVE_HPR2_PATH) as resolver:
        # "det-fromBlocks" is intentionally NOT in static PREORDER_RULE_TO_LEAN_LEMMA
        res = resolve_rule_lemma(
            "det-fromBlocks",
            is_preorder=False,
            resolver=resolver,
            allow_hpr2_fallback=True,
        )
        assert res.source == "hpr2"
        assert "det_fromBlocks" in res.lean_lemma

        # Also test direct rule-name hyphen->underscore fallback ("norm-sub-rev")
        res_norm = resolve_rule_lemma(
            "norm-sub-rev",
            is_preorder=False,
            resolver=resolver,
            allow_hpr2_fallback=True,
        )
        assert res_norm.source == "hpr2"
        assert res_norm.lean_lemma == "norm_sub_rev"

        harness = LeanHarness(hpr2_resolver=resolver)
        lemma, source, hits = harness.suggest_lemmas_for_rule(
            "norm-sub-rev", is_preorder=False, top_k=3
        )
        assert source == "hpr2"
        assert lemma == "norm_sub_rev"
        assert len(hits) >= 1
        assert hits[0].qualname == "norm_sub_rev"
