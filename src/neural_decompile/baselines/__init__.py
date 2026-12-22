"""Matched-budget 5+1 baseline suite and scoreboard reporter for Mechanistic-Advantage evals."""

from neural_decompile.baselines.suite import (
    BaselineResult,
    BenchmarkScoreboard,
    ScoreboardEntry,
    export_blind_llm_prompt,
    run_basis_matched_equivariant_sindy,
    run_evolutionary_search_baseline,
    run_gp_sr_baseline,
    run_oracle_invariant_sr_ablation,
    run_pointwise_sdp_baseline,
    run_raw_poly_baseline,
)

__all__ = [
    "BaselineResult",
    "BenchmarkScoreboard",
    "ScoreboardEntry",
    "export_blind_llm_prompt",
    "run_basis_matched_equivariant_sindy",
    "run_evolutionary_search_baseline",
    "run_gp_sr_baseline",
    "run_oracle_invariant_sr_ablation",
    "run_pointwise_sdp_baseline",
    "run_raw_poly_baseline",
]
