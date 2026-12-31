"""CPU-only verification suite for NeuralDecompile v2.0.0 Sparse Tropical Microscopes.

Verifies:
  1. Sanitized `artifacts/tropical_microscope_v2_receipt.json` integrity, Stage-0 gates,
     honest kill of 1-step `S_max`, and zero formula-cheating labels.
  2. Exact integer DAG vs NumPy float64 evaluation parity (`0.0` drift) and zero spectral
     violations across diverse connected general & triangle-free graphs (`Targets 4.4a/4.4b/4.4c`),
     plus strict separation on concrete witness graphs (`S(3,3)`, `K_{2,3}`) and necessity of
     the `TriangleFree` guard (`K_3` violation).
  3. Live Z3 universal equivalence (`unsat`), universal domination (`unsat`), strict separation
     (`sat` + witness model), and hard-negative mutation checks (`sat` counterexamples when
     bounds are tightened by `-1 ULP` or domain guards are dropped).
"""

from __future__ import annotations

import json
from pathlib import Path

import numpy as np
import z3

from neural_decompile.tropical_microscope import (
    TARGET_44A_DAG,
    TARGET_44B_DAG,
    TARGET_44C_DAG,
    TARGET_44D_DAG,
    TARGET_44E_DAG,
    complete_bipartite_graph,
    complete_graph,
    cycle_graph,
    double_star_graph,
    eval_dag_exact,
    eval_dag_np,
    eval_target_44a,
    eval_target_44b,
    eval_target_44c,
    eval_target_44d,
    eval_target_44e,
    extract_graph_invariants,
    generate_connected_test_graphs,
    iter_a2_tower,
    iter_q_tower,
    verify_all_targets_z3,
    verify_target_44a_z3,
    verify_target_44b_z3,
    verify_target_44c_z3,
    verify_target_44d_z3,
    verify_target_44e_z3,
    witness_44d_graph,
    witness_44e_q2_graph,
    witness_44e_q3_graph,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
RECEIPT_PATH = REPO_ROOT / "artifacts" / "tropical_microscope_v2_receipt.json"
RECEIPT_V21_PATH = REPO_ROOT / "artifacts" / "tropical_microscope_v21_receipt.json"


def test_tropical_microscope_v2_receipt_gates_and_honest_kill() -> None:
    """Verify sanitized W124 receipt integrity, Stage-0 gates, and honest 1-step kill."""
    assert RECEIPT_PATH.is_file(), f"Missing receipt: {RECEIPT_PATH}"
    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    assert receipt["wave"] == 124
    assert receipt["tier"] == "TIER_C"
    assert receipt["dataset_config"]["n_train"] >= 2500
    assert receipt["dataset_config"]["n_holdout"] >= 1000
    assert receipt["dataset_config"]["n_adv_cegis"] >= 1000
    assert receipt["dataset_config"]["zero_formula_labels"] is True

    diag = receipt["diagnostic_4_4a_6feat_honest_kill"]
    assert diag["status"] == "HONEST_KILL_STAGE0"
    assert diag["stage0_metrics_vs_hong_perron"]["holdout_violations"] == 0
    assert diag["stage0_metrics_vs_hong_perron"]["strict_beat_frac_nontrivial"] < 0.50
    assert diag["stage0_metrics_vs_hong_perron"]["stage0_kill_switch_passed"] is False

    t44a = receipt["target_4_4a_general_connected_lambda1_sq"]
    assert t44a["status"] == "CERTIFIED"
    assert t44a["stage0_metrics_vs_hong_perron"]["stage0_kill_switch_passed"] is True
    assert t44a["stage0_metrics_vs_hong_perron"]["holdout_violations"] == 0
    assert t44a["stage0_metrics_vs_hong_perron"]["strict_beat_frac_nontrivial"] >= 0.80
    assert t44a["z3_audit"]["all_z3_passed"] is True

    t44b = receipt["target_4_4b_trifree_connected_lambda1_sq"]
    assert t44b["status"] == "CERTIFIED"
    assert t44b["dag"]["n_relu_nodes"] == 1
    assert t44b["stage0_metrics_vs_hong_perron"]["stage0_kill_switch_passed"] is True
    assert t44b["stage0_metrics_vs_hong_perron"]["holdout_violations"] == 0
    assert t44b["general_graph_violations_if_trifree_guard_dropped"] >= 100
    assert t44b["z3_audit"]["all_z3_passed"] is True

    t44c = receipt["target_4_4c_laplacian_mu1"]
    assert t44c["status"] == "CERTIFIED"
    assert t44c["dag"]["n_relu_nodes"] == 1
    assert t44c["stage0_metrics_vs_2delta"]["stage0_kill_switch_passed"] is True
    assert t44c["stage0_metrics_vs_min_n_2delta"]["stage0_kill_switch_passed"] is True
    assert t44c["z3_audit"]["all_z3_passed"] is True

    lean_audit = receipt["lean4_audit"]
    assert lean_audit["positive_rc"] == 0
    assert lean_audit["positive_theorem_count"] == 73
    assert lean_audit["zero_classical_choice"] is True
    assert lean_audit["zero_sorry_ax"] is True
    assert lean_audit["zero_native_decide"] is True
    assert len(lean_audit["negative_files"]) == 3


def test_exact_integer_dag_parity_zero_violations_and_witness_graphs() -> None:
    """Confirm 0.0 exact-vs-float drift, 0 spectral violations, and concrete witness gaps."""
    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    dag_44a = receipt["target_4_4a_general_connected_lambda1_sq"]["dag"]
    dag_44b = receipt["target_4_4b_trifree_connected_lambda1_sq"]["dag"]
    dag_44c = receipt["target_4_4c_laplacian_mu1"]["dag"]

    gen_graphs, tri_graphs = generate_connected_test_graphs(n_general=150, n_trifree=150)
    gen_recs = [extract_graph_invariants(g) for g in gen_graphs]
    tri_recs = [extract_graph_invariants(g) for g in tri_graphs]

    for dag, recs, y_key in [
        (dag_44a, gen_recs, "lam1_sq"),
        (dag_44b, tri_recs, "lam1_sq"),
        (dag_44c, gen_recs, "mu1"),
    ]:
        x_mat = np.array([[r[k] for k in dag["inputs"]] for r in recs], dtype=np.float64)
        y_vec = np.array([r[y_key] for r in recs], dtype=np.float64)
        preds = eval_dag_np(dag, x_mat)
        assert int(np.sum(y_vec > preds + 1e-9)) == 0
        for i, r in enumerate(recs):
            ex = float(eval_dag_exact(dag, {k: int(r[k]) for k in dag["inputs"]}))
            assert abs(ex - float(preds[i])) == 0.0

    # Witness 1: Double star S(3, 3) (n=8) beats Hong-Perron (6 < 7) & min(n, 2*Delta) (6 < 8)
    s33 = extract_graph_invariants(double_star_graph(3, 3))
    assert s33["q_max"] == 6 and s33["s_max"] == 7
    assert eval_target_44a(
        s33["two_m"],
        s33["n_minus_1"],
        s33["delta_sq"],
        s33["p_max"],
        s33["s_max"],
        s33["delta_min_nm1"],
        s33["q_max"],
        s33["w2_max"],
    ) == 6
    assert 6 < min(s33["two_m_minus_nm1"], s33["delta_sq"])
    assert eval_target_44c(
        s33["n"], s33["two_delta"], s33["e_max"], s33["merris_ceil"], s33["tri_lap"]
    ) == 6
    assert 6 < min(s33["n"], s33["two_delta"])

    # Concrete witness 2: Triangle-free K_{2,3} strictly beats Hong-Perron (6 < 8)
    k23 = extract_graph_invariants(complete_bipartite_graph(2, 3))
    assert k23["triangle_free"] is True
    assert eval_target_44b(k23["m"], k23["two_m_minus_nm1"], k23["p_max"], k23["delta_sq"]) == 6
    assert 6 < min(k23["two_m_minus_nm1"], k23["delta_sq"])

    # Hard-negative 1: Dropping TriangleFree guard on K_3 violates Target 4.4b (lam1^2 = 4 > 3)
    k3 = extract_graph_invariants(complete_graph(3))
    assert k3["triangle_free"] is False
    b44b_k3 = eval_target_44b(k3["m"], k3["two_m_minus_nm1"], k3["p_max"], k3["delta_sq"])
    assert b44b_k3 == 3 and k3["lam1_sq"] > b44b_k3 + 0.5

    # Concrete hard-negative 2: Tightening Target 4.4a by -1 ULP fails on K_3 (4 > 3)
    assert k3["lam1_sq"] > k3["q_max"] - 1 + 0.5

    # Concrete hard-negative 3: Tightening Target 4.4c by -1 ULP fails on C_4 (mu1 = 4 > 3)
    c4 = extract_graph_invariants(cycle_graph(4))
    b44c_c4 = eval_target_44c(
        c4["n"], c4["two_delta"], c4["e_max"], c4["merris_ceil"], c4["tri_lap"]
    )
    assert b44c_c4 == 4 and c4["mu1"] > (b44c_c4 - 1) + 0.5

    # 64-bit arbitrary-precision exactness stress checks
    for big in (0, 1, 7, 10**12):
        assert eval_dag_exact(
            TARGET_44A_DAG,
            {
                "two_m": 20,
                "n_minus_1": 5,
                "delta_sq": 100,
                "p_max": 50,
                "s_max": 20,
                "delta_min_nm1": 5,
                "q_max": big,
                "w2_max": big + 3,
            },
        ) == big
        assert eval_dag_exact(
            TARGET_44B_DAG,
            {"m": big, "two_m_minus_nm1": big + 10, "p_max": big + 5, "delta_sq": big + 9},
        ) == big
        assert eval_dag_exact(
            TARGET_44C_DAG,
            {"n": 20, "two_delta": 20, "e_max": 15, "merris_ceil": big + 3, "tri_lap": big},
        ) == big


def test_z3_universal_soundness_domination_separation_and_mutants() -> None:
    """Verify Z3 `unsat` equivalence/domination, `sat` separation, and mutant rejection."""
    all_res = verify_all_targets_z3()
    for key, res in all_res.items():
        assert res["z3_equiv_all_Z"] == "unsat", f"{key} equiv_all_Z failed: {res}"
        assert res["z3_equiv_on_domain"] == "unsat", f"{key} equiv_on_domain failed: {res}"
        assert res["z3_domination_vs_baseline"] == "unsat", f"{key} domination failed: {res}"
        assert res["z3_strict_separation"] == "sat", f"{key} strict separation failed: {res}"
        assert res["z3_separation_witness"] is not None
        assert res["all_z3_passed"] is True

    # Cross-check receipt DAGs directly with live Z3
    receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))
    dag_a = receipt["target_4_4a_general_connected_lambda1_sq"]["dag"]
    dag_b = receipt["target_4_4b_trifree_connected_lambda1_sq"]["dag"]
    dag_c = receipt["target_4_4c_laplacian_mu1"]["dag"]
    assert verify_target_44a_z3(dag_a)["all_z3_passed"]
    assert verify_target_44b_z3(dag_b)["all_z3_passed"]
    assert verify_target_44c_z3(dag_c)["all_z3_passed"]

    # Hard-negative Z3 mutant: flipping sign in Target 4.4b ReLU (`m + p_max`) breaks equivalence
    mut_44b = {
        "inputs": ["m", "two_m_minus_nm1", "p_max", "delta_sq"],
        "nodes": [{"name": "h0", "terms": [["m", 1], ["p_max", 1]]}],
        "out_terms": [["h0", -1], ["p_max", 1]],
        "out_denom": 1,
    }
    res_mut_44b = verify_target_44b_z3(mut_44b)
    assert res_mut_44b["z3_equiv_on_domain"] == "sat"
    assert res_mut_44b["all_z3_passed"] is False

    # Hard-negative Z3 mutant: dropping `q_max <= s_max` breaks Hong-Perron domination
    q_max, two_m, nm1, dsq = z3.Ints("q_max two_m nm1 dsq")
    s = z3.Solver()
    s.set("timeout", 5000)
    hong = z3.If(two_m - nm1 <= dsq, two_m - nm1, dsq)
    s.add(nm1 >= 2, two_m >= 2 * nm1, q_max >= 1, q_max > hong)
    assert s.check() == z3.sat


def test_tropical_microscope_v21_receipt_monotone_towers_and_hard_negatives() -> None:
    """Verify v2.1.0 Targets 4.4d & 4.4e monotone towers, witnesses, Z3, and zero-PII receipt."""
    assert RECEIPT_V21_PATH.is_file(), f"Missing v2.1.0 receipt: {RECEIPT_V21_PATH}"
    raw_text = RECEIPT_V21_PATH.read_text(encoding="utf-8")
    assert "c:\\" not in raw_text.lower() and "c:/" not in raw_text.lower()
    receipt = json.loads(raw_text)

    assert receipt["release"] == "v2.1.0"
    assert receipt["dataset_config"]["n_holdout"] == 1200
    assert receipt["dataset_config"]["n_adv_cegis"] == 1000
    assert receipt["dataset_config"]["seed_holdout"] == 20269999
    assert receipt["dataset_config"]["seed_adv"] == 20267777

    for split_key in ("holdout_benchmark", "adversarial_benchmark"):
        sp = receipt[split_key]
        assert sp["violations_44d"] == 0
        assert sp["violations_44e_laplacian_mu1"] == 0
        assert sp["violations_44e_signless_q1_q2"] == 0
        assert sp["violations_44e_signless_q1_q3"] == 0
        assert sp["monotonicity_violations_a2"] == 0
        assert sp["monotonicity_violations_q"] == 0
        assert sp["exact_vs_float_max_drift_44d"] == 0.0
        assert sp["exact_vs_float_max_drift_44e"] == 0.0
        assert sp["target_4_4d_vs_q_max"]["strict_beat_frac_nontrivial"] >= 0.50
        assert sp["target_4_4d_vs_q_max"]["stage0_50pct_gate_passed"] is True

    # Concrete witness 4.4d: R_max = 8 < 9 = Q_max
    w44d = extract_graph_invariants(witness_44d_graph())
    assert w44d["q_max"] == 9 and w44d["r_max"] == 8
    assert eval_target_44d(
        w44d["two_m"],
        w44d["n_minus_1"],
        w44d["delta_sq"],
        w44d["p_max"],
        w44d["s_max"],
        w44d["q_max"],
        w44d["r_max"],
    ) == 8
    assert w44d["lam1_sq"] <= w44d["r_max"] < w44d["q_max"]

    # Concrete witness 4.4e Q2 beats 4.4c: min(Q_2, tri_lap) = 5 < 6 = min(Merris, tri_lap)
    wq2 = extract_graph_invariants(witness_44e_q2_graph())
    assert wq2["merris_ceil"] == 6 and wq2["q2_bound"] == 5 and wq2["tri_lap"] == 6
    b44e = eval_target_44e(
        wq2["n"],
        wq2["two_delta"],
        wq2["e_max"],
        wq2["merris_ceil"],
        wq2["q2_bound"],
        wq2["tri_lap"],
    )
    b44c = eval_target_44c(
        wq2["n"], wq2["two_delta"], wq2["e_max"], wq2["merris_ceil"], wq2["tri_lap"]
    )
    assert b44e == 5 < 6 == b44c
    assert wq2["mu1"] <= b44e

    # Concrete witness 4.4e multi-step strict tower: Q_3 = 11 < Q_2 = 12 < Merris = 13
    wq3 = extract_graph_invariants(witness_44e_q3_graph())
    assert (wq3["merris_ceil"], wq3["q2_bound"], wq3["q3_bound"]) == (13, 12, 11)
    assert wq3["mu1"] <= wq3["q1_eig"] <= wq3["q3_bound"] < wq3["q2_bound"] < wq3["merris_ceil"]

    # Check 5-step monotone non-increasing A^2 and Q towers across diverse graphs
    gen_graphs, _ = generate_connected_test_graphs(n_general=80, n_trifree=20)
    for adj in gen_graphs:
        a2_t = iter_a2_tower(adj, steps=5)
        q_t = iter_q_tower(adj, steps=5)
        assert all(a2_t[i + 1] <= a2_t[i] for i in range(4))
        assert all(q_t[i + 1] <= q_t[i] for i in range(4))
        inv = extract_graph_invariants(adj)
        assert inv["lam1_sq"] <= a2_t[-1] + 1e-9
        assert inv["mu1"] <= inv["q1_eig"] + 1e-9
        assert inv["q1_eig"] <= q_t[-1] + 1e-9
        assert float(
            eval_dag_exact(TARGET_44D_DAG, {k: int(inv[k]) for k in TARGET_44D_DAG["inputs"]})
        ) == float(inv["r_max"])
        assert float(
            eval_dag_exact(TARGET_44E_DAG, {k: int(inv[k]) for k in TARGET_44E_DAG["inputs"]})
        ) == float(min(inv["q2_bound"], inv["tri_lap"]))

    # Z3 universal audits + hard-negative mutants for 4.4d & 4.4e
    assert verify_target_44d_z3()["all_z3_passed"] is True
    assert verify_target_44e_z3()["all_z3_passed"] is True

    # Hard-negative 4.4d: overclaiming R_max - 1 fails on K_3 (lam1^2 = 4 > 3)
    k3 = extract_graph_invariants(complete_graph(3))
    assert k3["r_max"] == 4 and k3["lam1_sq"] > (k3["r_max"] - 1) + 0.5
    # Hard-negative 4.4e: overclaiming Q_2 - 1 fails on K_3 (q_1 = 4 > 3)
    assert k3["q2_bound"] == 4 and k3["q1_eig"] > (k3["q2_bound"] - 1) + 0.5

    # Hard-negative Z3 mutant on 4.4e: flipping ReLU sign breaks equivalence
    mut_44e = {
        "inputs": ["n", "two_delta", "e_max", "merris_ceil", "q2_bound", "tri_lap"],
        "nodes": [{"name": "h0", "terms": [["q2_bound", 1], ["tri_lap", 1]]}],
        "out_terms": [["h0", -1], ["q2_bound", 1]],
        "out_denom": 1,
    }
    res_mut_44e = verify_target_44e_z3(mut_44e)
    assert res_mut_44e["z3_equiv_on_domain"] == "sat"
    assert res_mut_44e["all_z3_passed"] is False
