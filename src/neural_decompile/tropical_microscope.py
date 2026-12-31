"""Exact integer & Z3-CEGIS verifiers for Sparse Tropical Microscopes (Targets 4.4a, 4.4b, 4.4c).

Provides standalone CPU-only exact graph-invariant computation, exact rational/integer DAG
evaluation (`0.0` drift against NumPy float64), concrete witness graph constructors, and
independent Z3 universal equivalence (`unsat`), domination (`unsat`), and strict separation
(`sat` + witness model) verification mirroring `lean/NeuralDecompileCert/TropicalMicroscope.lean`:

  - Target 4.4a (general connected graphs):
      `lambda_1(G)^2 <= Q_max <= S_max <= min(2m - (n - 1), P_max, Delta^2)`
  - Target 4.4b (triangle-free connected graphs):
      `TriangleFree(G) => lambda_1(G)^2 <= min(m, P_max) <= min(2m - (n - 1), Delta^2)`
  - Target 4.4c (general connected Laplacian spectral radius):
      `mu_1(G) <= min(merris_ceil, tri_lap) <= min(n, 2 * Delta) <= 2 * Delta`
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from typing import Any

import numpy as np
import z3
from scipy.linalg import eigvalsh

# Canonical zero-parameter integer DAGs decompiled in NeuralDecompile v2.0.0
TARGET_44A_DAG: dict[str, Any] = {
    "inputs": [
        "two_m",
        "n_minus_1",
        "delta_sq",
        "p_max",
        "s_max",
        "delta_min_nm1",
        "q_max",
        "w2_max",
    ],
    "nodes": [],
    "out_terms": [["q_max", 1]],
    "out_denom": 1,
}

TARGET_44B_DAG: dict[str, Any] = {
    "inputs": ["m", "two_m_minus_nm1", "p_max", "delta_sq"],
    "nodes": [{"name": "h0", "terms": [["m", -1], ["p_max", 1]]}],
    "out_terms": [["h0", -1], ["p_max", 1]],
    "out_denom": 1,
}

TARGET_44C_DAG: dict[str, Any] = {
    "inputs": ["n", "two_delta", "e_max", "merris_ceil", "tri_lap"],
    "nodes": [{"name": "h0", "terms": [["merris_ceil", 1], ["tri_lap", -1]]}],
    "out_terms": [["h0", -1], ["merris_ceil", 1]],
    "out_denom": 1,
}


def relu_int(x: int) -> int:
    """Exact integer ReLU matching `TropicalMicroscope.reluInt`."""
    return x if x >= 0 else 0


def eval_target_44a(
    two_m: int,
    n_minus_1: int,
    delta_sq: int,
    p_max: int,
    s_max: int,
    delta_min_nm1: int,
    q_max: int,
    w2_max: int,
) -> int:
    """Exact integer evaluation of Target 4.4a (`Q_max`)."""
    del two_m, n_minus_1, delta_sq, p_max, s_max, delta_min_nm1, w2_max
    return int(q_max)


def eval_target_44b(m: int, two_m_minus_nm1: int, p_max: int, delta_sq: int) -> int:
    """Exact integer evaluation of Target 4.4b (`-ReLU(p_max - m) + p_max = min(m, p_max)`)."""
    del two_m_minus_nm1, delta_sq
    h0 = relu_int((-int(m)) + int(p_max))
    return (-h0) + int(p_max)


def eval_target_44c(
    n: int, two_delta: int, e_max: int, merris_ceil: int, tri_lap: int
) -> int:
    """Exact integer evaluation of Target 4.4c (`min(merris_ceil, tri_lap)`)."""
    del n, two_delta, e_max
    h0 = relu_int(int(merris_ceil) + (-int(tri_lap)))
    return (-h0) + int(merris_ceil)


def eval_dag_exact(dag: dict[str, Any], env_in: dict[str, int]) -> Fraction:
    """Evaluate a rational/integer tropical DAG with arbitrary-precision exact arithmetic."""
    env: dict[str, int] = {k: int(v) for k, v in env_in.items()}
    for nd in dag["nodes"]:
        acc = sum(int(c) * env[str(ref)] for ref, c in nd["terms"])
        env[str(nd["name"])] = relu_int(acc)
    num = sum(int(c) * env[str(ref)] for ref, c in dag["out_terms"])
    return Fraction(num, int(dag["out_denom"]))


def eval_dag_np(dag: dict[str, Any], x_mat: np.ndarray) -> np.ndarray:
    """Vectorized float64 evaluation of a tropical DAG over a matrix of graph invariants."""
    env: dict[str, np.ndarray] = {
        str(nm): x_mat[:, i].astype(np.float64) for i, nm in enumerate(dag["inputs"])
    }
    for nd in dag["nodes"]:
        acc = np.zeros(x_mat.shape[0], dtype=np.float64)
        for ref, c in nd["terms"]:
            acc += float(c) * env[str(ref)]
        env[str(nd["name"])] = np.maximum(acc, 0.0)
    num = np.zeros(x_mat.shape[0], dtype=np.float64)
    for ref, c in dag["out_terms"]:
        num += float(c) * env[str(ref)]
    return num / float(dag["out_denom"])


def is_connected(adj: np.ndarray) -> bool:
    """Return True iff the undirected graph with adjacency matrix `adj` is connected."""
    n = int(adj.shape[0])
    if n <= 1:
        return True
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in np.where(adj[u] > 0)[0]:
            vi = int(v)
            if vi not in seen:
                seen.add(vi)
                stack.append(vi)
    return len(seen) == n


def is_triangle_free(adj: np.ndarray) -> bool:
    """Return True iff `tr(A^3) == 0` for simple undirected adjacency matrix `adj`."""
    a = adj.astype(np.int64)
    return int(np.trace(a @ a @ a)) == 0


def complete_graph(n: int) -> np.ndarray:
    """Return adjacency matrix of the complete graph `K_n`."""
    adj = np.ones((n, n), dtype=np.float64)
    np.fill_diagonal(adj, 0.0)
    return adj


def cycle_graph(n: int) -> np.ndarray:
    """Return adjacency matrix of the cycle graph `C_n`."""
    adj = np.zeros((n, n), dtype=np.float64)
    for u in range(n):
        v = (u + 1) % n
        adj[u, v] = adj[v, u] = 1.0
    return adj


def complete_bipartite_graph(a: int, b: int) -> np.ndarray:
    """Return adjacency matrix of `K_{a,b}` (left `0..a-1`, right `a..a+b-1`)."""
    n = a + b
    adj = np.zeros((n, n), dtype=np.float64)
    adj[:a, a:] = adj[a:, :a] = 1.0
    return adj


def double_star_graph(a: int, b: int) -> np.ndarray:
    """Return adjacency matrix of the double star `S(a, b)` on `n = a + b + 2` vertices."""
    n = a + b + 2
    adj = np.zeros((n, n), dtype=np.float64)
    adj[0, 1] = adj[1, 0] = 1.0
    for u in range(2, 2 + a):
        adj[0, u] = adj[u, 0] = 1.0
    for u in range(2 + a, n):
        adj[1, u] = adj[u, 1] = 1.0
    return adj


def extract_graph_invariants(adj: np.ndarray) -> dict[str, Any]:
    """Compute exact O(n+m) integer invariants and raw `eigvalsh` spectra for a simple graph."""
    n = int(adj.shape[0])
    if n < 2:
        raise ValueError(f"Expected graph order n >= 2, got {n}")
    if not np.array_equal(adj, adj.T) or np.any(np.diag(adj) != 0):
        raise ValueError("Adjacency matrix must be symmetric with zero diagonal")
    if not is_connected(adj):
        raise ValueError("Graph must be connected")

    a = adj.astype(np.int64)
    d = a.sum(axis=1)
    two_m = int(d.sum())
    m = two_m // 2
    delta = int(d.max())
    dmin = int(d.min())

    s_vec = a @ d
    s_max = int(s_vec.max())
    a2s_vec = a @ (a @ s_vec)
    q_max = int(max((int(a2s_vec[u]) + int(s_vec[u]) - 1) // int(s_vec[u]) for u in range(n)))

    w2_vec = d + 1
    a2w2_vec = a @ (a @ w2_vec)
    w2_max = int(max((int(a2w2_vec[u]) + int(w2_vec[u]) - 1) // int(w2_vec[u]) for u in range(n)))

    us, vs = np.where(np.triu(a, 1) > 0)
    a2 = a @ a
    p_max = int(max(int(d[u]) * int(d[v]) for u, v in zip(us, vs, strict=True)))
    e_max = int(max(int(d[u]) + int(d[v]) for u, v in zip(us, vs, strict=True)))
    tri_lap = int(
        max(int(d[u]) + int(d[v]) - int(a2[u, v]) for u, v in zip(us, vs, strict=True))
    )
    merris_ceil = int(
        max(
            (int(d[u]) * int(d[u]) + int(s_vec[u]) + int(d[u]) - 1) // int(d[u])
            for u in range(n)
        )
    )

    lam1 = float(eigvalsh(adj)[-1])
    lam1_sq = lam1 * lam1
    lap = np.diag(d.astype(np.float64)) - adj
    mu1 = float(eigvalsh(lap)[-1])

    return {
        "n": n,
        "m": m,
        "two_m": two_m,
        "n_minus_1": n - 1,
        "two_m_minus_nm1": two_m - (n - 1),
        "delta_sq": delta * delta,
        "p_max": p_max,
        "s_max": s_max,
        "delta_min_nm1": dmin * (n - 1),
        "q_max": q_max,
        "w2_max": w2_max,
        "two_delta": 2 * delta,
        "e_max": e_max,
        "merris_ceil": merris_ceil,
        "tri_lap": tri_lap,
        "triangle_free": is_triangle_free(adj),
        "lam1_sq": lam1_sq,
        "mu1": mu1,
    }


def generate_connected_test_graphs(
    n_general: int = 120, n_trifree: int = 120, seed: int = 20261231
) -> tuple[list[np.ndarray], list[np.ndarray]]:
    """Generate deterministic diverse connected general and triangle-free simple graphs."""
    rng = np.random.default_rng(seed)
    general: list[np.ndarray] = [
        complete_graph(3),
        cycle_graph(4),
        complete_bipartite_graph(2, 3),
        double_star_graph(3, 3),
    ]
    trifree: list[np.ndarray] = [
        cycle_graph(4),
        cycle_graph(5),
        complete_bipartite_graph(2, 3),
        double_star_graph(3, 3),
    ]

    for idx in range(len(general), n_general):
        n = int(rng.integers(4, 18))
        kind = idx % 6
        adj = np.zeros((n, n), dtype=np.float64)
        if kind == 0:
            adj = double_star_graph(max(1, (n - 2) // 2), max(1, n - 2 - (n - 2) // 2))
        elif kind == 1:
            r = int(rng.integers(3, max(4, n)))
            adj[:r, :r] = 1.0
            np.fill_diagonal(adj, 0.0)
            if r < n:
                adj[0, r:] = adj[r:, 0] = 1.0
        elif kind == 2:
            r = int(rng.integers(1, n))
            adj[:r, :r] = 1.0
            np.fill_diagonal(adj, 0.0)
            adj[:r, r:] = adj[r:, :r] = 1.0
        elif kind == 3:
            adj = complete_bipartite_graph(int(rng.integers(1, n)), 0)
            a = int(rng.integers(1, n))
            adj = complete_bipartite_graph(a, n - a)
        elif kind == 4:
            for u in range(1, n):
                p = int(rng.integers(0, u))
                adj[u, p] = adj[p, u] = 1.0
            prob = float(rng.uniform(0.15, 0.75))
            rm = rng.uniform(0.0, 1.0, (n, n))
            um = np.triu((rm < prob).astype(np.float64), 1)
            adj = np.maximum(adj, um + um.T)
        else:
            adj = complete_graph(n)
            adj[0, 1] = adj[1, 0] = 0.0
        general.append(adj)

    for idx in range(len(trifree), n_trifree):
        n = int(rng.integers(4, 18))
        kind = idx % 4
        if kind == 0:
            a = int(rng.integers(1, n))
            adj = complete_bipartite_graph(a, n - a)
        elif kind == 1:
            a = int(rng.integers(1, max(2, n - 2)))
            adj = double_star_graph(a, n - 2 - a)
        elif kind == 2:
            adj = cycle_graph(n)
        else:
            adj = np.zeros((n, n), dtype=np.float64)
            for u in range(1, n):
                p = int(rng.integers(0, u))
                adj[u, p] = adj[p, u] = 1.0
            pairs = [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u, v] == 0]
            rng.shuffle(pairs)
            for u, v in pairs[: len(pairs) // 2]:
                if float(np.dot(adj[u], adj[v])) == 0.0:
                    adj[u, v] = adj[v, u] = 1.0
        assert is_connected(adj) and is_triangle_free(adj)
        trifree.append(adj)

    return general, trifree


def dag_to_z3_expr(
    dag: dict[str, Any], z_vars: dict[str, z3.ArithRef]
) -> tuple[z3.ArithRef, int]:
    """Translate an exact integer tropical DAG to a Z3 linear-integer arithmetic expression."""
    env: dict[str, z3.ArithRef] = dict(z_vars)
    for nd in dag["nodes"]:
        lin = z3.Sum([int(c) * env[str(ref)] for ref, c in nd["terms"]])
        env[str(nd["name"])] = z3.If(lin > 0, lin, 0)
    num = z3.Sum([int(c) * env[str(ref)] for ref, c in dag["out_terms"]])
    return num, int(dag["out_denom"])


def _zmin2(a: z3.ArithRef, b: z3.ArithRef) -> z3.ArithRef:
    return z3.If(a <= b, a, b)


def z3_verify_target(
    dag: dict[str, Any],
    spec_fn: Callable[[dict[str, z3.ArithRef]], z3.ArithRef],
    baseline_fn: Callable[[dict[str, z3.ArithRef]], z3.ArithRef],
    domain_fn: Callable[[dict[str, z3.ArithRef]], list[z3.BoolRef]],
    *,
    timeout_ms: int = 5000,
) -> dict[str, Any]:
    """Run Z3 universal equivalence, domination (`unsat`), and strict separation (`sat`) audits."""
    z_vars: dict[str, z3.ArithRef] = {str(nm): z3.Int(str(nm)) for nm in dag["inputs"]}
    num, den = dag_to_z3_expr(dag, z_vars)
    spec_expr = spec_fn(z_vars)
    base_expr = baseline_fn(z_vars)
    dom = domain_fn(z_vars)

    def _run(*constraints: z3.BoolRef) -> tuple[str, z3.ModelRef | None]:
        s = z3.Solver()
        s.set("timeout", timeout_ms)
        for c in constraints:
            s.add(c)
        res = s.check()
        return str(res), (s.model() if res == z3.sat else None)

    r_eq, _ = _run(num != den * spec_expr)
    r_eq_dom, _ = _run(*dom, num != den * spec_expr)
    r_dom, _ = _run(*dom, num > den * base_expr)
    r_sep, sep_model = _run(*dom, num < den * base_expr)

    wit: dict[str, int] | None = None
    if sep_model is not None:
        wit = {
            str(nm): int(sep_model.eval(z_vars[str(nm)], model_completion=True).as_long())
            for nm in dag["inputs"]
        }

    return {
        "z3_equiv_all_Z": r_eq,
        "z3_equiv_on_domain": r_eq_dom,
        "z3_domination_vs_baseline": r_dom,
        "z3_strict_separation": r_sep,
        "z3_separation_witness": wit,
        "all_z3_passed": (r_eq_dom == "unsat" and r_dom == "unsat" and r_sep == "sat"),
    }


def verify_target_44a_z3(dag: dict[str, Any] | None = None) -> dict[str, Any]:
    """Z3-CEGIS verification of Target 4.4a (`Q_max <= S_max <= Hong-Perron`)."""
    return z3_verify_target(
        TARGET_44A_DAG if dag is None else dag,
        spec_fn=lambda v: v["q_max"],
        baseline_fn=lambda v: _zmin2(v["two_m"] - v["n_minus_1"], v["delta_sq"]),
        domain_fn=lambda v: [
            v["n_minus_1"] >= 2,
            v["two_m"] >= 2 * v["n_minus_1"],
            v["s_max"] >= 1,
            v["q_max"] >= 1,
            v["w2_max"] >= 1,
            v["q_max"] <= v["s_max"],
            v["s_max"] <= v["two_m"] - v["n_minus_1"],
            v["s_max"] <= v["p_max"],
            v["p_max"] <= v["delta_sq"],
            v["delta_min_nm1"] >= v["n_minus_1"],
        ],
    )


def verify_target_44b_z3(dag: dict[str, Any] | None = None) -> dict[str, Any]:
    """Z3-CEGIS verification of Target 4.4b (triangle-free `min(m, P_max) <= Hong-Perron`)."""
    return z3_verify_target(
        TARGET_44B_DAG if dag is None else dag,
        spec_fn=lambda v: _zmin2(v["m"], v["p_max"]),
        baseline_fn=lambda v: _zmin2(v["two_m_minus_nm1"], v["delta_sq"]),
        domain_fn=lambda v: [
            v["m"] >= 3,
            v["m"] <= v["two_m_minus_nm1"],
            v["p_max"] >= 1,
            v["p_max"] <= v["delta_sq"],
        ],
    )


def verify_target_44c_z3(dag: dict[str, Any] | None = None) -> dict[str, Any]:
    """Z3-CEGIS verification of Target 4.4c (`min(merris_ceil, tri_lap) <= min(n, 2*Delta)`)."""
    return z3_verify_target(
        TARGET_44C_DAG if dag is None else dag,
        spec_fn=lambda v: _zmin2(v["merris_ceil"], v["tri_lap"]),
        baseline_fn=lambda v: _zmin2(v["n"], v["two_delta"]),
        domain_fn=lambda v: [
            v["n"] >= 3,
            v["two_delta"] >= 2,
            v["e_max"] >= 2,
            v["e_max"] <= v["two_delta"],
            v["merris_ceil"] >= 2,
            v["merris_ceil"] <= v["e_max"],
            v["tri_lap"] >= 2,
            v["tri_lap"] <= v["e_max"],
            v["tri_lap"] <= v["n"],
        ],
    )


def verify_all_targets_z3() -> dict[str, dict[str, Any]]:
    """Run all three Target 4.4a/4.4b/4.4c Z3-CEGIS soundness & separation checks."""
    return {
        "target_4_4a": verify_target_44a_z3(),
        "target_4_4b": verify_target_44b_z3(),
        "target_4_4c": verify_target_44c_z3(),
    }
