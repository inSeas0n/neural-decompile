"""Deterministic unit and 1-seed end-to-end smoke tests for Fast Scouts and 5+1 Baselines."""

from __future__ import annotations

from pathlib import Path

import numpy as np
import sympy as sp
import torch

from neural_decompile.baselines.suite import (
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
from neural_decompile.scouts.problems import (
    check_symbolic_equivalence,
    compute_e4_sym,
    compute_graph_c4,
    compute_ood_errors,
    compute_schur_det,
    nag_exact_symbolic_oracle,
    nag_pep_lmi_loss,
    sample_bottcher_wenzel_2x2,
    sample_commutator_dataset,
    sample_d_regular_graphs,
    sample_e4_sym_dataset,
    sample_fixed_m_graphs,
    sample_randomized_hidden_trace_dataset,
    sample_schur_complement_dataset,
    sample_three_matrix_deg6_dataset,
    silver_pep_bmi_loss,
)


def test_nag_exact_symbolic_oracle_and_torch_lmi_zero_loss() -> None:
    oracle = nag_exact_symbolic_oracle()
    # Verify exact rank-1 factorization G == L diag(D) L^T symbolically
    recon = oracle.L_exact * sp.diag(*oracle.D_exact) * oracle.L_exact.T
    diff = (oracle.G_exact - recon).applyfunc(sp.simplify)
    assert diff == sp.zeros(3, 3)

    # Verify torch LMI loss vanishes identically on the exact parametric oracle
    s = torch.linspace(0.05, 0.95, 25, dtype=torch.float64)
    p00 = 0.5 * torch.ones_like(s)
    p01 = -0.5 * (1.0 - s)
    p11 = 0.5 * (1.0 - s) ** 2
    p_entries = torch.stack([p00, p01, p11], dim=-1)
    lam = torch.stack([1.0 - s, s, torch.ones_like(s)], dim=-1)

    L_fac = torch.zeros((s.shape[0], 3, 1), dtype=torch.float64)
    L_fac[:, 0, 0] = 1.0
    L_fac[:, 1, 0] = -1.0
    D_fac = (s * (1.0 - s) ** 3 / (2.0 * (1.0 + s))).unsqueeze(-1)

    losses = nag_pep_lmi_loss(s, p_entries, lam, L_fac, D_fac, nuclear_weight=0.0)
    assert float(losses["lmi_match"].item()) < 1e-28
    assert float(losses["f_elim"].item()) < 1e-28
    assert float(losses["max_lmi_err"].item()) < 1e-14


def test_silver_pep_bmi_loss_exact_t1_certificate() -> None:
    # For T=1 standard GD h=1 on L=1 smooth convex: c = 1/6, lam_{1->0}=1/2, lam_{0->*}=1/2,
    # lam_{1->*}=1/2 (indices: 0, 1, *=2). Verify exact PSD Gram matrix matches M!
    h = torch.tensor([1.0], dtype=torch.float64)
    lam = torch.zeros((3, 3), dtype=torch.float64)
    lam[1, 0] = 0.5
    lam[0, 2] = 0.5
    lam[1, 2] = 0.5
    c_rate = torch.tensor(1.0 / 6.0, dtype=torch.float64)

    # M at h=1, lam=1/2, c=1/6 is [[1/6, -1/4, -1/4], [-1/4, 1/2, 1/4], [-1/4, 1/4, 1/2]]
    M_true = torch.tensor(
        [[1.0 / 6.0, -0.25, -0.25], [-0.25, 0.5, 0.25], [-0.25, 0.25, 0.5]],
        dtype=torch.float64,
    )
    eigs, vecs = torch.linalg.eigh(M_true)
    assert float(eigs.min().item()) >= -1e-14
    losses = silver_pep_bmi_loss(h, lam, vecs, torch.clamp(eigs, min=0.0), c_rate, rate_weight=0.0)
    assert float(losses["lmi_match"].item()) < 1e-28
    assert float(losses["f_elim"].item()) < 1e-28


def test_matrix_and_graph_oracles_exactness() -> None:
    # Böttcher-Wenzel 2x2 exact SOS identity
    _, slack, witness = sample_bottcher_wenzel_2x2(128, seed=7)
    assert float(np.max(np.abs(slack - witness))) < 1e-12
    assert float(np.min(slack)) >= -1e-13

    # e_4(Sym_n) vanishes identically on rank-<=3 PSD matrices
    A_r3, _, y_r3 = sample_e4_sym_dataset(64, n=6, seed=1, rank3_fraction=1.0)
    assert float(np.max(np.abs(y_r3))) < 1e-13
    assert np.allclose(compute_e4_sym(A_r3), y_r3)

    # Fixed-m and d-regular graphs exact invariants
    A_fm, _, y_fm = sample_fixed_m_graphs(32, n_nodes=8, m_edges=14, seed=2)
    assert np.allclose(np.sum(A_fm, axis=(1, 2)), 28.0)
    assert np.allclose(y_fm, np.round(y_fm))

    A_reg, _, y_reg = sample_d_regular_graphs(24, n_nodes=10, degree=4, seed=3)
    assert np.allclose(np.sum(A_reg, axis=-1), 4.0)
    assert np.allclose(np.diagonal(A_reg, axis1=1, axis2=2), 0.0)
    assert np.allclose(compute_graph_c4(A_reg), np.round(y_reg))

    # Schur complement exact identity det(C - B^T A^{-1} B) == det(M) / det(A)
    A_s, B_s, C_s, y_s = sample_schur_complement_dataset(32, n=3, seed=4)
    M_block = np.block([[A_s, B_s], [np.swapaxes(B_s, -1, -2), C_s]])
    det_ratio = np.linalg.det(M_block) / np.linalg.det(A_s)
    assert float(np.max(np.abs(y_s - det_ratio))) < 1e-11
    assert np.allclose(compute_schur_det(A_s, B_s, C_s), y_s)

    # Randomized blind hidden trace law + 3-matrix degree-6 generator
    _, _, y_h1, spec1 = sample_randomized_hidden_trace_dataset(32, n=4, law_seed=99, data_seed=0)
    _, _, y_h2, spec2 = sample_randomized_hidden_trace_dataset(32, n=4, law_seed=99, data_seed=0)
    assert spec1.coeffs == spec2.coeffs
    assert np.allclose(y_h1, y_h2)
    A3, B3, C3, y3 = sample_three_matrix_deg6_dataset(16, n=4, seed=5)
    assert A3.shape == (16, 4, 4) and B3.shape == (16, 4, 4) and C3.shape == (16, 4, 4)
    assert np.all(np.isfinite(y3))


def test_symbolic_equivalence_and_ood_evaluator() -> None:
    x, y = sp.symbols("x y")
    assert check_symbolic_equivalence((x + y) ** 2 - 2 * x * y, x**2 + y**2)
    assert not check_symbolic_equivalence(x**2 + y**2, x**2 + 2 * y**2)

    A_ood, _, y_ood = sample_fixed_m_graphs(20, n_nodes=12, m_edges=30, seed=11)
    ood = compute_ood_errors(
        pred_fn=compute_graph_c4,
        oracle_fn=compute_graph_c4,
        ood_batches={"n12": A_ood},
    )
    assert ood["n12"]["ood_max_err"] == 0.0
    assert ood["n12"]["ood_r2"] == 1.0
    assert float(np.max(np.abs(compute_graph_c4(A_ood) - y_ood))) == 0.0


def test_baselines_gate1_controls_and_scoreboard(tmp_path: Path) -> None:
    # 1. Raw degree-2 Ridge fails on n=4 commutator (D=32) & fixed-m C4 (n=8, m=14)
    A_tr, B_tr, y_tr = sample_commutator_dataset(600, n=4, seed=0, fixed_norm=True)
    A_te, B_te, y_te = sample_commutator_dataset(200, n=4, seed=1, fixed_norm=True)
    X_tr = np.concatenate([A_tr.reshape(len(A_tr), -1), B_tr.reshape(len(B_tr), -1)], axis=1)
    X_te = np.concatenate([A_te.reshape(len(A_te), -1), B_te.reshape(len(B_te), -1)], axis=1)
    raw_res = run_raw_poly_baseline("scout2a_comm_n4", X_tr, y_tr, X_te, y_te, degree=2)
    assert raw_res.test_r2 is not None and raw_res.test_r2 < 0.75
    assert not raw_res.exact_symbolic_match

    # 2. Mandatory Baseline 2b (Basis-Matched Equivariant SINDy) DOES solve depth-2 C4
    # proving why Gate 1 requires Regime A (unstructured ABT) for C4 rather than EMABN!
    A_g_tr, E_g_tr, c4_tr = sample_fixed_m_graphs(250, n_nodes=8, m_edges=14, seed=10)
    A_g_te, E_g_te, c4_te = sample_fixed_m_graphs(100, n_nodes=8, m_edges=14, seed=11)
    raw_g_res = run_raw_poly_baseline("scout3_c4_n8_m14", E_g_tr, c4_tr, E_g_te, c4_te, degree=2)
    assert raw_g_res.test_r2 is not None and raw_g_res.test_r2 < 0.75

    def _c4_equiv_feats(A_batch: np.ndarray) -> np.ndarray:
        A2 = np.matmul(A_batch, A_batch)
        tr4 = np.trace(np.matmul(A2, A2), axis1=-2, axis2=-1)
        deg = np.sum(A_batch, axis=-1)
        return np.column_stack([tr4, np.sum(deg * deg, axis=-1), np.sum(deg, axis=-1)])

    t4, sd2, twom = sp.symbols("trA4 sum_d2 two_m")
    target_c4 = (t4 - 2 * sd2 + twom) / 8
    sindy_res = run_basis_matched_equivariant_sindy(
        "scout3_c4_n8_m14",
        _c4_equiv_feats(A_g_tr),
        c4_tr,
        _c4_equiv_feats(A_g_te),
        c4_te,
        ["trA4", "sum_d2", "two_m"],
        target_expr=target_c4,
    )
    assert sindy_res.exact_symbolic_match
    assert sindy_res.diagnostics["solves_without_nn"] is True

    # 3. Oracle ablation + Pure-Python GP-SR + Evolutionary search + Blind LLM export
    oracle_res = run_oracle_invariant_sr_ablation(
        "scout3_c4_n8_m14",
        _c4_equiv_feats(A_g_tr),
        c4_tr,
        _c4_equiv_feats(A_g_te),
        c4_te,
        ["trA4", "sum_d2", "two_m"],
        target_expr=target_c4,
    )
    assert oracle_res.exact_symbolic_match

    gp_res = run_gp_sr_baseline(
        "scout2a_comm_n4",
        X_tr[:120],
        y_tr[:120],
        X_te[:60],
        y_te[:60],
        var_names=[f"x{i}" for i in range(X_tr.shape[1])],
        time_budget_s=0.35,
        pop_size=24,
        seed=0,
    )
    assert not gp_res.exact_symbolic_match

    sym_a, sym_b = sp.symbols("a b")
    evo_res = run_evolutionary_search_baseline(
        "toy_evo",
        eval_fn=lambda e: float(abs(sp.N(e.subs([(sym_a, 2), (sym_b, 3)]) - 7))),
        primitive_names=["a", "b"],
        time_budget_s=0.2,
        n_islands=2,
        island_size=8,
        seed=0,
    )
    assert evo_res.diagnostics["evaluations"] > 0

    llm_out = tmp_path / "blind_llm.json"
    llm_spec = export_blind_llm_prompt(
        "scout2a_comm_n4", X_tr[:10], y_tr[:10], "R^32", out_path=llm_out
    )
    assert llm_out.exists() and "comm" not in llm_spec["prompt"].lower()

    # 4. Point-by-point Clarabel SDP baseline on NAG exhibits analytic-center rank inflation
    sdp_res = run_pointwise_sdp_baseline(np.linspace(0.15, 0.85, 8))
    assert sdp_res.diagnostics["solved_count"] == 8
    assert sdp_res.diagnostics["analytic_center_inflation"] is True
    assert not sdp_res.exact_symbolic_match

    # 5. Scoreboard JSON roundtrip
    sb = BenchmarkScoreboard(
        entries=[
            ScoreboardEntry(
                method="neural_decompile",
                target_id="scout1_nag_pep",
                seeds=1,
                esr_count=1,
                esr_rate=1.0,
                ood_max_err=0.0,
                z3_unsat=True,
                lean_promotable=True,
                parsimony_rank=1,
                active_params=8,
                wall_clock_s=1.2,
            )
        ],
        baselines=[raw_res, sindy_res, sdp_res],
    )
    sb_path = tmp_path / "scoreboard.json"
    sb.to_json_file(sb_path)
    assert sb_path.exists() and "neural2lean-scoreboard-v1" in sb_path.read_text(encoding="utf-8")


def test_scout1_pep_nag_e2e_1seed(tmp_path: Path) -> None:
    from neural_decompile.scouts.scout1_pep_nag import run_scout1

    out = tmp_path / "scout1.json"
    report = run_scout1(seeds=1, out_path=out, tier="tier_a_init", device="cpu", adam_steps=600)
    assert out.exists()
    oc = report["outcomes"][0]
    assert oc["exact_recovery"] is True, f"Scout 1 failed exact recovery: {oc}"
    assert oc["active_rank"] == 1
    assert oc["ood_max_err"] < 1e-12
    assert oc["lean_promotable"] is True
    assert report["cegis"]["status"] == "certified"


def test_scout2a_abt_matrix_e2e_1seed(tmp_path: Path) -> None:
    from neural_decompile.scouts.scout2a_abt_matrix import run_scout2a

    out = tmp_path / "scout2a.json"
    report = run_scout2a(seeds=1, out_path=out, device="cpu", adam_steps=400)
    assert out.exists()
    oc = report["outcomes"][0]
    assert oc["exact_sos_recovery"] is True, f"Scout 2A failed exact SOS recovery: {oc}"
    assert oc["extracted_rank"] == 1
    assert oc["ood_max_err"] < 1e-10
    assert oc["lean_promotable"] is True
    assert report["cegis"]["status"] == "certified"


def test_scout2b_emabn_rational_e2e_1seed(tmp_path: Path) -> None:
    from neural_decompile.scouts.scout2b_emabn_rational import run_scout2b

    out = tmp_path / "scout2b.json"
    report = run_scout2b(seeds=1, out_path=out, device="cpu", adam_steps=450)
    assert out.exists()
    oc = report["outcomes"][0]
    assert oc["exact_rational_recovery"] is True, f"Scout 2B failed rational recovery: {oc}"
    assert oc["ood_max_err"] < 1e-10
    assert oc["lean_promotable"] is True
    assert report["cegis"]["status"] == "certified"
    # Verify polynomial SINDy baseline could not solve the rational target
    assert report["scoreboard"]["baselines"][0]["exact_symbolic_match"] is False


def test_scout3_graph_c4_e2e_1seed(tmp_path: Path) -> None:
    from neural_decompile.scouts.scout3_graph_c4 import run_scout3

    out = tmp_path / "scout3.json"
    report = run_scout3(seeds=1, out_path=out, device="cpu", adam_steps=350)
    assert out.exists()
    oc = report["outcomes"][0]
    assert oc["exact_recovery"] is True, f"Scout 3 failed C4 recovery: {oc}"
    assert oc["ood_n12_max_err"] < 1e-10
    assert oc["ood_reg_max_err"] < 1e-10
    assert oc["raw_deg2_r2"] < 0.75
    assert oc["basis_matched_sindy_solved"] is True
    assert oc["max_ndep_weight"] < 1e-4
    assert oc["lean_promotable"] is True
    assert report["cegis"]["status"] == "certified"


def test_binding_fidelity_corrupted_candidates_fail_lean() -> None:
    """Negative binding-fidelity gate: corrupted candidates MUST fail Lean 4 certification."""
    from neural_decompile.lean_harness import LeanHarness
    from neural_decompile.rationalize import facial_reduce_and_ldl
    from neural_decompile.scouts.scout1_pep_nag import _emit_tier_a_nag_lyapunov_contraction
    from neural_decompile.scouts.scout2a_abt_matrix import _emit_tier_a_bw_bound_from_cert
    from neural_decompile.scouts.scout2b_emabn_rational import (
        _build_schur_bound_claim_from_cand,
        _emit_tier_a_schur_from_cand,
    )
    from neural_decompile.scouts.scout3_graph_c4 import _emit_tier_a_c4_from_cand

    harness = LeanHarness()

    # 1. Corrupted Scout 1 (P=0, lam=0, Q = s*xk^2) MUST fail full NAG Lyapunov contraction
    s_sym = sp.Symbol("s")
    xk, xkm1, gk = sp.symbols("xk xkm1 gk", real=True)
    bad_q = sp.Matrix([[s_sym, 0, 0], [0, 0, 0], [0, 0, 0]])
    bad_cert1 = facial_reduce_and_ldl(
        bad_q, monomial_basis=[xk, xkm1, gk], param_sym=s_sym, param_interval=(0, 1)
    )
    code1, _, _ = _emit_tier_a_nag_lyapunov_contraction(
        "bad_nag", sp.zeros(2, 2), [sp.Integer(0)] * 3, bad_cert1, s_sym
    )
    assert harness.compile_snippet(code1, tier="tier_a_init").rc != 0

    # 2. Corrupted Scout 2A SOS (2*u^2*x^2 != BW slack) MUST fail BW Lean binding
    u, v, w, x, y, z = sp.symbols("u v w x y z")
    bad_q2 = sp.zeros(9, 9)
    bad_q2[0, 0] = sp.Integer(2)
    bad_cert2 = facial_reduce_and_ldl(
        bad_q2, monomial_basis=[u * x, u * y, u * z, v * x, v * y, v * z, w * x, w * y, w * z]
    )
    code2, _, _ = _emit_tier_a_bw_bound_from_cert("bad_bw", bad_cert2)
    assert harness.compile_snippet(code2, tier="tier_a_init").rc != 0

    # 3. Corrupted Scout 2B cand_expr = 0 MUST fail Schur Lean binding
    detM, detA, trA, trC, trBtB = sp.symbols("detM detA trA trC trBtB")
    svars, lhs_b, rhs_b = _build_schur_bound_claim_from_cand(
        sp.Integer(0), detM, detA, trA, trC, trBtB
    )
    code3, _, _ = _emit_tier_a_schur_from_cand("bad_schur", svars, lhs_b, rhs_b)
    assert harness.compile_snippet(code3, tier="tier_a_init").rc != 0

    # 4. Corrupted Scout 3 cand_expr = (trA4 - sum_d2) / 8 MUST fail C4 Lean binding
    trA4, sum_d2, two_m, trA3 = sp.symbols("trA4 sum_d2 two_m trA3")
    _, _, _, code4, _, _ = _emit_tier_a_c4_from_cand(
        "bad_c4", (trA4 - sum_d2) / 8, trA4, sum_d2, two_m, trA3
    )
    assert harness.compile_snippet(code4, tier="tier_a_init").rc != 0
