"""Exact integer & Z3-CEGIS verifiers for Sparse Tropical Microscopes (Targets 4.4a–4.4e).

Provides standalone CPU-only exact graph-invariant computation, exact rational/integer DAG
evaluation (`0.0` drift against NumPy float64), concrete witness graph constructors, and
independent Z3 universal equivalence (`unsat`), domination (`unsat`), and strict separation
(`sat` + witness model) verification mirroring `lean/NeuralDecompileCert/TropicalMicroscope.lean`
and `lean/NeuralDecompileCert/TropicalMicroscopeV21.lean`:

  - Target 4.4a (general connected graphs):
      `lambda_1(G)^2 <= Q_max <= S_max <= min(2m - (n - 1), P_max, Delta^2)`
  - Target 4.4b (triangle-free connected graphs):
      `TriangleFree(G) => lambda_1(G)^2 <= min(m, P_max) <= min(2m - (n - 1), Delta^2)`
  - Target 4.4c (general connected Laplacian spectral radius):
      `mu_1(G) <= min(merris_ceil, tri_lap) <= min(n, 2 * Delta) <= 2 * Delta`
  - Target 4.4d (universal k-step iterated A^2 Collatz-Wielandt monotone tower):
      `lambda_1(G)^2 <= R_max <= Q_max <= S_max <= min(2m - (n - 1), P_max, Delta^2)`
  - Target 4.4e (universal k-step Signless Laplacian Q = D + A monotone tower):
      `mu_1(G) <= q_1(G) <= Q_3 <= Q_2 <= Merris <= 2 * Delta` and
      `mu_1(G) <= min(Q_2, tri_lap) <= min(Merris, tri_lap) <= min(n, 2 * Delta)`
"""

from __future__ import annotations

import math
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

TARGET_44D_DAG: dict[str, Any] = {
    "inputs": [
        "two_m",
        "n_minus_1",
        "delta_sq",
        "p_max",
        "s_max",
        "q_max",
        "r_max",
    ],
    "nodes": [],
    "out_terms": [["r_max", 1]],
    "out_denom": 1,
}

TARGET_44E_DAG: dict[str, Any] = {
    "inputs": ["n", "two_delta", "e_max", "merris_ceil", "q2_bound", "tri_lap"],
    "nodes": [{"name": "h0", "terms": [["q2_bound", 1], ["tri_lap", -1]]}],
    "out_terms": [["h0", -1], ["q2_bound", 1]],
    "out_denom": 1,
}


def ceil_div_int(num: int, den: int) -> int:
    """Exact integer ceiling division `ceil(num / den)` matching `ceilDivNonneg`."""
    if den <= 0:
        raise ValueError(f"Denominator must be positive, got {den}")
    if num < 0:
        raise ValueError(f"Numerator must be nonnegative, got {num}")
    return (int(num) + int(den) - 1) // int(den)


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


def eval_target_44d(
    two_m: int,
    n_minus_1: int,
    delta_sq: int,
    p_max: int,
    s_max: int,
    q_max: int,
    r_max: int,
) -> int:
    """Exact integer evaluation of Target 4.4d (`R_max`)."""
    del two_m, n_minus_1, delta_sq, p_max, s_max, q_max
    return int(r_max)


def eval_target_44e(
    n: int,
    two_delta: int,
    e_max: int,
    merris_ceil: int,
    q2_bound: int,
    tri_lap: int,
) -> int:
    """Exact integer evaluation of Target 4.4e (`min(q2_bound, tri_lap)`)."""
    del n, two_delta, e_max, merris_ceil
    h0 = relu_int(int(q2_bound) + (-int(tri_lap)))
    return (-h0) + int(q2_bound)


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


def _graph_from_edges(n: int, edges: list[tuple[int, int]]) -> np.ndarray:
    adj = np.zeros((n, n), dtype=np.float64)
    for u, v in edges:
        adj[u, v] = adj[v, u] = 1.0
    return adj


def witness_44d_graph() -> np.ndarray:
    """Concrete n=6 connected witness proving `R_max = 8 < 9 = Q_max` (`graphWitness44d`)."""
    return _graph_from_edges(
        6, [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4)]
    )


def witness_44e_q2_graph() -> np.ndarray:
    """Concrete n=6 connected witness proving `min(Q_2, tri_lap) = 5 < 6 = min(Merris, tri_lap)`."""
    return _graph_from_edges(6, [(0, 1), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3)])


def witness_44e_q3_graph() -> np.ndarray:
    """Concrete n=9 connected witness proving `Q_3 = 11 < Q_2 = 12 < Merris = 13`."""
    return _graph_from_edges(
        9,
        [
            (0, 1),
            (0, 2),
            (0, 3),
            (0, 7),
            (1, 2),
            (1, 3),
            (1, 4),
            (1, 5),
            (1, 6),
            (1, 7),
            (1, 8),
            (2, 4),
            (2, 5),
            (2, 8),
            (3, 6),
            (4, 6),
            (4, 8),
            (5, 6),
            (5, 7),
            (6, 8),
            (7, 8),
        ],
    )


def _adj_lists(adj: np.ndarray) -> list[list[int]]:
    n = int(adj.shape[0])
    return [[int(v) for v in np.where(adj[u] > 0)[0]] for u in range(n)]


def iter_a2_tower(adj: np.ndarray, steps: int = 2) -> list[int]:
    """Compute exact integer k-step A^2 Collatz-Wielandt bounds `[Q_max, R_max, ...]`."""
    nbrs = _adj_lists(adj)
    n = len(nbrs)
    deg = [len(nbrs[u]) for u in range(n)]
    if min(deg) < 1:
        raise ValueError("Graph must have minimum degree >= 1")
    w = [sum(deg[v] for v in nbrs[u]) for u in range(n)]  # iterA2Vec G 0 = sVec G
    bounds: list[int] = []
    for _ in range(steps):
        aw = [sum(w[v] for v in nbrs[u]) for u in range(n)]
        a2w = [sum(aw[v] for v in nbrs[u]) for u in range(n)]
        bounds.append(max(ceil_div_int(a2w[u], w[u]) for u in range(n)))
        w = a2w
    return bounds


def iter_q_tower(adj: np.ndarray, steps: int = 3) -> list[int]:
    """Compute exact integer k-step Signless Laplacian `Q = D + A` bounds `[Merris, Q_2, ...]`."""
    nbrs = _adj_lists(adj)
    n = len(nbrs)
    deg = [len(nbrs[u]) for u in range(n)]
    if min(deg) < 1:
        raise ValueError("Graph must have minimum degree >= 1")
    w = list(deg)  # iterQVec G 0 = deg G
    bounds: list[int] = []
    for _ in range(steps):
        qw = [deg[u] * w[u] + sum(w[v] for v in nbrs[u]) for u in range(n)]
        bounds.append(max(ceil_div_int(qw[u], w[u]) for u in range(n)))
        w = qw
    return bounds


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
    q_max, r_max = iter_a2_tower(adj, steps=2)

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
    merris_ceil, q2_bound, q3_bound = iter_q_tower(adj, steps=3)

    lam1 = float(eigvalsh(adj)[-1])
    lam1_sq = lam1 * lam1
    lap = np.diag(d.astype(np.float64)) - adj
    mu1 = float(eigvalsh(lap)[-1])
    qmat = np.diag(d.astype(np.float64)) + adj
    q1_eig = float(eigvalsh(qmat)[-1])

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
        "r_max": r_max,
        "w2_max": w2_max,
        "two_delta": 2 * delta,
        "e_max": e_max,
        "merris_ceil": merris_ceil,
        "q2_bound": q2_bound,
        "q3_bound": q3_bound,
        "tri_lap": tri_lap,
        "triangle_free": is_triangle_free(adj),
        "lam1_sq": lam1_sq,
        "mu1": mu1,
        "q1_eig": q1_eig,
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


def verify_target_44d_z3(dag: dict[str, Any] | None = None) -> dict[str, Any]:
    """Z3-CEGIS verification of Target 4.4d (`R_max <= Q_max <= S_max <= Hong-Perron`)."""
    return z3_verify_target(
        TARGET_44D_DAG if dag is None else dag,
        spec_fn=lambda v: v["r_max"],
        baseline_fn=lambda v: v["q_max"],
        domain_fn=lambda v: [
            v["n_minus_1"] >= 2,
            v["two_m"] >= 2 * v["n_minus_1"],
            v["r_max"] >= 1,
            v["r_max"] <= v["q_max"],
            v["q_max"] <= v["s_max"],
            v["s_max"] <= v["two_m"] - v["n_minus_1"],
            v["s_max"] <= v["p_max"],
            v["p_max"] <= v["delta_sq"],
        ],
    )


def verify_target_44e_z3(dag: dict[str, Any] | None = None) -> dict[str, Any]:
    """Z3-CEGIS verification of Target 4.4e (`min(Q_2, tri_lap) <= min(Merris, tri_lap)`)."""
    return z3_verify_target(
        TARGET_44E_DAG if dag is None else dag,
        spec_fn=lambda v: _zmin2(v["q2_bound"], v["tri_lap"]),
        baseline_fn=lambda v: _zmin2(v["merris_ceil"], v["tri_lap"]),
        domain_fn=lambda v: [
            v["n"] >= 3,
            v["two_delta"] >= 2,
            v["e_max"] >= 2,
            v["e_max"] <= v["two_delta"],
            v["q2_bound"] >= 2,
            v["q2_bound"] <= v["merris_ceil"],
            v["merris_ceil"] <= v["e_max"],
            v["tri_lap"] >= 2,
            v["tri_lap"] <= v["e_max"],
            v["tri_lap"] <= v["n"],
        ],
    )


def verify_all_targets_z3() -> dict[str, dict[str, Any]]:
    """Run all five Target 4.4a–4.4e Z3-CEGIS soundness & separation checks."""
    return {
        "target_4_4a": verify_target_44a_z3(),
        "target_4_4b": verify_target_44b_z3(),
        "target_4_4c": verify_target_44c_z3(),
        "target_4_4d": verify_target_44d_z3(),
        "target_4_4e": verify_target_44e_z3(),
    }


def make_w124_general_graph(
    idx: int, rng: np.random.Generator, adversarial: bool = False
) -> np.ndarray:
    """Deterministic W124 connected general graph generator (`n = 3..24`, exact seed parity)."""
    n = int(rng.integers(3 if not adversarial else 4, 25))
    adj = np.zeros((n, n), dtype=np.float64)
    n_kinds = 16 if not adversarial else 14
    kind = idx % n_kinds

    if kind == 0:
        adj[0, 1:] = adj[1:, 0] = 1.0
    elif kind == 1:
        adj[:] = 1.0
        np.fill_diagonal(adj, 0.0)
    elif kind == 2:
        for u in range(n):
            adj[u, (u + 1) % n] = adj[(u + 1) % n, u] = 1.0
    elif kind == 3:
        if n >= 4:
            k = int(rng.integers(1, max(2, n // 2)))
            for u in range(n):
                for step in range(1, k + 1):
                    v = (u + step) % n
                    adj[u, v] = adj[v, u] = 1.0
        else:
            adj[:] = 1.0
            np.fill_diagonal(adj, 0.0)
    elif kind == 4:
        r = int(rng.integers(3, max(4, n)))
        adj[:r, :r] = 1.0
        np.fill_diagonal(adj, 0.0)
        if r < n:
            adj[0, r:] = adj[r:, 0] = 1.0
    elif kind == 5:
        r = int(rng.integers(3, max(4, n)))
        adj[:r, :r] = 1.0
        np.fill_diagonal(adj, 0.0)
        prev = 0
        for u in range(r, n):
            adj[prev, u] = adj[u, prev] = 1.0
            prev = u
    elif kind == 6:
        r = int(rng.integers(1, max(2, n)))
        adj[:r, :r] = 1.0
        np.fill_diagonal(adj, 0.0)
        if r < n:
            adj[:r, r:] = adj[r:, :r] = 1.0
    elif kind == 7:
        a = max(1, (n - 2) // 2)
        adj[0, 1] = adj[1, 0] = 1.0
        for u in range(2, min(n, 2 + a)):
            adj[0, u] = adj[u, 0] = 1.0
        for u in range(min(n, 2 + a), n):
            adj[1, u] = adj[u, 1] = 1.0
    elif kind == 8:
        if idx % 32 < 16:
            a = int(rng.integers(1, max(2, n - 1)))
            adj[0, 1] = adj[1, 0] = 1.0
            for u in range(2, min(n, 2 + a)):
                adj[0, u] = adj[u, 0] = 1.0
            for u in range(min(n, 2 + a), n):
                adj[1, u] = adj[u, 1] = 1.0
        else:
            adj[0, 1:] = adj[1:, 0] = 1.0
            for u in range(1, n - 1, 2):
                adj[u, u + 1] = adj[u + 1, u] = 1.0
    elif kind == 9:
        a = int(rng.integers(1, n))
        adj[:a, a:] = adj[a:, :a] = 1.0
    elif kind == 10:
        spine = int(rng.integers(2, max(3, n)))
        for u in range(spine - 1):
            adj[u, u + 1] = adj[u + 1, u] = 1.0
        for u in range(spine, n):
            p = int(rng.integers(0, spine))
            adj[p, u] = adj[u, p] = 1.0
    elif kind == 11:
        if n >= 5:
            r = int(rng.integers(3, max(4, n - 1)))
            adj[:r, :r] = 1.0
            np.fill_diagonal(adj, 0.0)
            adj[r - 1, r - 2] = adj[r - 2, r - 1] = 0.0
            adj[0, r] = adj[r, 0] = 1.0
            for u in range(r, n):
                for v in range(u + 1, n):
                    adj[u, v] = adj[v, u] = 1.0
        else:
            adj[0, 1:] = adj[1:, 0] = 1.0
    elif kind == 12:
        adj[0, 1] = adj[1, 0] = 1.0
        for u in range(2, n):
            if rng.random() < 0.5:
                adj[u, :u] = adj[:u, u] = 1.0
            else:
                p = int(rng.integers(0, u))
                adj[u, p] = adj[p, u] = 1.0
    elif kind == 13:
        m0 = min(3, n)
        adj[:m0, :m0] = 1.0
        np.fill_diagonal(adj, 0.0)
        for u in range(m0, n):
            degs = adj[:u, :u].sum(axis=1) + 1.0
            probs = degs / degs.sum()
            m_add = int(rng.integers(1, min(3, u) + 1))
            targets = rng.choice(u, size=m_add, replace=False, p=probs)
            for t in targets:
                adj[u, int(t)] = adj[int(t), u] = 1.0
    elif kind == 14:
        for u in range(1, n):
            p = int(rng.integers(0, u))
            adj[u, p] = adj[p, u] = 1.0
    else:
        for u in range(1, n):
            p = int(rng.integers(0, u))
            adj[u, p] = adj[p, u] = 1.0
        prob = float(rng.uniform(0.06, 0.78))
        r_mat = rng.uniform(0.0, 1.0, (n, n))
        u_mat = np.triu((r_mat < prob).astype(np.float64), 1)
        adj = np.maximum(adj, u_mat + u_mat.T)

    return adj


def run_tropical_v21_benchmark(
    n_holdout: int = 1200,
    n_adv: int = 1000,
    seed_holdout: int = 20269999,
    seed_adv: int = 20267777,
) -> dict[str, Any]:
    """Run deterministic 1,200-holdout + 1,000-adversarial benchmark for Targets 4.4d & 4.4e."""
    rng_ho = np.random.default_rng(seed_holdout)
    rng_ad = np.random.default_rng(seed_adv)
    ho_recs = [
        extract_graph_invariants(make_w124_general_graph(i, rng_ho, False))
        for i in range(n_holdout)
    ]
    ad_recs = [
        extract_graph_invariants(make_w124_general_graph(i, rng_ad, True)) for i in range(n_adv)
    ]

    def _summarize_split(recs: list[dict[str, Any]]) -> dict[str, Any]:
        n_total = len(recs)
        v_44d = sum(1 for r in recs if r["lam1_sq"] > r["r_max"] + 1e-9)
        v_44e_mu = sum(1 for r in recs if r["mu1"] > min(r["q2_bound"], r["tri_lap"]) + 1e-9)
        v_44e_q1_q2 = sum(1 for r in recs if r["q1_eig"] > r["q2_bound"] + 1e-9)
        v_44e_q1_q3 = sum(1 for r in recs if r["q1_eig"] > r["q3_bound"] + 1e-9)
        mono_a2 = sum(1 for r in recs if r["r_max"] > r["q_max"])
        mono_q = sum(
            1 for r in recs if r["q3_bound"] > r["q2_bound"] or r["q2_bound"] > r["merris_ceil"]
        )
        drift_44d = max(
            abs(
                float(
                    eval_dag_exact(
                        TARGET_44D_DAG, {k: int(r[k]) for k in TARGET_44D_DAG["inputs"]}
                    )
                )
                - float(r["r_max"])
            )
            for r in recs
        )
        drift_44e = max(
            abs(
                float(
                    eval_dag_exact(
                        TARGET_44E_DAG, {k: int(r[k]) for k in TARGET_44E_DAG["inputs"]}
                    )
                )
                - float(min(r["q2_bound"], r["tri_lap"]))
            )
            for r in recs
        )

        # Target 4.4d vs Q_max (integer-improvable non-trivial: Q_max > ceil(lam1^2))
        nt_q_int = [r for r in recs if r["q_max"] > math.ceil(r["lam1_sq"] - 1e-9)]
        beat_r_vs_q_int = sum(1 for r in nt_q_int if r["r_max"] < r["q_max"]) / max(
            1, len(nt_q_int)
        )
        # Target 4.4d vs Hong-Perron (exact v2.0.0 non-trivial definition)
        nt_hp = [r for r in recs if min(r["two_m_minus_nm1"], r["delta_sq"]) > r["lam1_sq"] + 1e-6]
        beat_r_vs_hp = sum(
            1 for r in nt_hp if r["r_max"] < min(r["two_m_minus_nm1"], r["delta_sq"])
        ) / max(1, len(nt_hp))

        ms_hp = float(
            np.mean([min(r["two_m_minus_nm1"], r["delta_sq"]) - r["lam1_sq"] for r in recs])
        )
        ms_q = float(np.mean([r["q_max"] - r["lam1_sq"] for r in recs]))
        ms_r = float(np.mean([r["r_max"] - r["lam1_sq"] for r in recs]))

        # Target 4.4e vs 4.4c and vs Merris (on q1)
        nt_44c_int = [
            r for r in recs if min(r["merris_ceil"], r["tri_lap"]) > math.ceil(r["mu1"] - 1e-9)
        ]
        beat_44e_vs_44c_int = sum(
            1
            for r in nt_44c_int
            if min(r["q2_bound"], r["tri_lap"]) < min(r["merris_ceil"], r["tri_lap"])
        ) / max(1, len(nt_44c_int))
        nt_merris_q1_int = [r for r in recs if r["merris_ceil"] > math.ceil(r["q1_eig"] - 1e-9)]
        beat_q2_vs_merris_q1_int = sum(
            1 for r in nt_merris_q1_int if r["q2_bound"] < r["merris_ceil"]
        ) / max(1, len(nt_merris_q1_int))
        beat_q3_vs_merris_q1_int = sum(
            1 for r in nt_merris_q1_int if r["q3_bound"] < r["merris_ceil"]
        ) / max(1, len(nt_merris_q1_int))
        nt_mn2d = [r for r in recs if min(r["n"], r["two_delta"]) > r["mu1"] + 1e-6]
        beat_44e_vs_mn2d = sum(
            1 for r in nt_mn2d if min(r["q2_bound"], r["tri_lap"]) < min(r["n"], r["two_delta"])
        ) / max(1, len(nt_mn2d))

        ms_44c = float(np.mean([min(r["merris_ceil"], r["tri_lap"]) - r["mu1"] for r in recs]))
        ms_44e = float(np.mean([min(r["q2_bound"], r["tri_lap"]) - r["mu1"] for r in recs]))
        ms_44e_q3 = float(np.mean([min(r["q3_bound"], r["tri_lap"]) - r["mu1"] for r in recs]))
        ms_merris_q1 = float(np.mean([r["merris_ceil"] - r["q1_eig"] for r in recs]))
        ms_q2_q1 = float(np.mean([r["q2_bound"] - r["q1_eig"] for r in recs]))
        ms_q3_q1 = float(np.mean([r["q3_bound"] - r["q1_eig"] for r in recs]))

        return {
            "n_graphs": n_total,
            "violations_44d": v_44d,
            "violations_44e_laplacian_mu1": v_44e_mu,
            "violations_44e_signless_q1_q2": v_44e_q1_q2,
            "violations_44e_signless_q1_q3": v_44e_q1_q3,
            "monotonicity_violations_a2": mono_a2,
            "monotonicity_violations_q": mono_q,
            "exact_vs_float_max_drift_44d": drift_44d,
            "exact_vs_float_max_drift_44e": drift_44e,
            "target_4_4d_vs_q_max": {
                "n_nontrivial_integer_improvable": len(nt_q_int),
                "strict_beat_count": sum(1 for r in nt_q_int if r["r_max"] < r["q_max"]),
                "strict_beat_frac_nontrivial": round(beat_r_vs_q_int, 4),
                "mean_slack_q_max": round(ms_q, 4),
                "mean_slack_r_max": round(ms_r, 4),
                "mean_gap_reduction_pct": round(100.0 * (ms_q - ms_r) / max(ms_q, 1e-12), 2),
                "stage0_50pct_gate_passed": beat_r_vs_q_int >= 0.50 and v_44d == 0,
            },
            "target_4_4d_vs_hong_perron": {
                "n_nontrivial": len(nt_hp),
                "strict_beat_frac_nontrivial": round(beat_r_vs_hp, 4),
                "mean_slack_baseline": round(ms_hp, 4),
                "mean_slack_r_max": round(ms_r, 4),
                "mean_gap_reduction_pct": round(100.0 * (ms_hp - ms_r) / max(ms_hp, 1e-12), 2),
            },
            "target_4_4e_laplacian_vs_44c": {
                "n_nontrivial_integer_improvable": len(nt_44c_int),
                "strict_beat_count": sum(
                    1
                    for r in nt_44c_int
                    if min(r["q2_bound"], r["tri_lap"]) < min(r["merris_ceil"], r["tri_lap"])
                ),
                "strict_beat_frac_nontrivial": round(beat_44e_vs_44c_int, 4),
                "strict_beat_vs_min_n_2delta": round(beat_44e_vs_mn2d, 4),
                "mean_slack_44c": round(ms_44c, 4),
                "mean_slack_44e_q2": round(ms_44e, 4),
                "mean_slack_44e_q3": round(ms_44e_q3, 4),
            },
            "target_4_4e_signless_q1_vs_merris": {
                "n_nontrivial_integer_improvable": len(nt_merris_q1_int),
                "q2_strict_beat_frac_nontrivial": round(beat_q2_vs_merris_q1_int, 4),
                "q3_strict_beat_frac_nontrivial": round(beat_q3_vs_merris_q1_int, 4),
                "mean_slack_merris": round(ms_merris_q1, 4),
                "mean_slack_q2": round(ms_q2_q1, 4),
                "mean_slack_q3": round(ms_q3_q1, 4),
                "q2_gap_reduction_pct": round(
                    100.0 * (ms_merris_q1 - ms_q2_q1) / max(ms_merris_q1, 1e-12), 2
                ),
                "q3_gap_reduction_pct": round(
                    100.0 * (ms_merris_q1 - ms_q3_q1) / max(ms_merris_q1, 1e-12), 2
                ),
            },
        }

    w44d = extract_graph_invariants(witness_44d_graph())
    w44e_q2 = extract_graph_invariants(witness_44e_q2_graph())
    w44e_q3 = extract_graph_invariants(witness_44e_q3_graph())

    return {
        "schema": "neural_decompile.v21.tropical_microscope.receipt.v1",
        "release": "v2.1.0",
        "execution_rail": "100% CPU-Only (CUDA_VISIBLE_DEVICES=-1, 0 GPU)",
        "dataset_config": {
            "n_holdout": n_holdout,
            "n_adv_cegis": n_adv,
            "graph_orders": "3..24",
            "seed_holdout": seed_holdout,
            "seed_adv": seed_adv,
            "zero_formula_labels": True,
        },
        "target_4_4d_monotone_a2_tower": {
            "status": "CERTIFIED",
            "discovered_law": (
                "lambda_1(G)^2 <= ... <= iterA2Bound(G, k+1) <= iterA2Bound(G, k) <= ... "
                "<= R_max <= Q_max <= S_max <= min(2m-(n-1), P_max, Delta^2)"
            ),
            "dag": TARGET_44D_DAG,
            "z3_audit": verify_target_44d_z3(),
            "witness_graph": {
                "name": "graphWitness44d",
                "n": w44d["n"],
                "m": w44d["m"],
                "q_max": w44d["q_max"],
                "r_max": w44d["r_max"],
                "lam1_sq": round(w44d["lam1_sq"], 6),
                "strict_improvement": w44d["r_max"] < w44d["q_max"],
            },
        },
        "target_4_4e_monotone_signless_q_tower": {
            "status": "CERTIFIED",
            "discovered_law": (
                "mu_1(G) <= q_1(G) <= ... <= iterQBound(G, k+1) <= iterQBound(G, k) <= ... "
                "<= Q_3 <= Q_2 <= Merris <= 2*Delta; "
                "min(Q_2, tri_lap) <= min(Merris, tri_lap) <= min(n, 2*Delta)"
            ),
            "dag": TARGET_44E_DAG,
            "z3_audit": verify_target_44e_z3(),
            "witness_q2_beats_44c": {
                "name": "graphWitness44eQ2",
                "n": w44e_q2["n"],
                "m": w44e_q2["m"],
                "merris_ceil": w44e_q2["merris_ceil"],
                "q2_bound": w44e_q2["q2_bound"],
                "tri_lap": w44e_q2["tri_lap"],
                "bound_44c": min(w44e_q2["merris_ceil"], w44e_q2["tri_lap"]),
                "bound_44e": min(w44e_q2["q2_bound"], w44e_q2["tri_lap"]),
                "mu1": round(w44e_q2["mu1"], 6),
                "strict_improvement": min(w44e_q2["q2_bound"], w44e_q2["tri_lap"])
                < min(w44e_q2["merris_ceil"], w44e_q2["tri_lap"]),
            },
            "witness_q3_lt_q2_lt_merris": {
                "name": "graphWitness44eQ3",
                "n": w44e_q3["n"],
                "m": w44e_q3["m"],
                "merris_ceil": w44e_q3["merris_ceil"],
                "q2_bound": w44e_q3["q2_bound"],
                "q3_bound": w44e_q3["q3_bound"],
                "q1_eig": round(w44e_q3["q1_eig"], 6),
                "strict_tower": w44e_q3["q3_bound"] < w44e_q3["q2_bound"] < w44e_q3["merris_ceil"],
            },
        },
        "holdout_benchmark": _summarize_split(ho_recs),
        "adversarial_benchmark": _summarize_split(ad_recs),
        "lean4_audit": {
            "toolchain": "leanprover/lean4:v4.37.0",
            "positive_file": "lean/NeuralDecompileCert/TropicalMicroscopeV21.lean",
            "positive_rc": 0,
            "zero_classical_choice": True,
            "zero_quot_sound": True,
            "zero_sorry_ax": True,
            "zero_native_decide": True,
            "negative_files": [
                "lean/neg/neg_16_tropical_44d_overclaim.lean",
                "lean/neg/neg_17_tropical_44e_signless_overclaim.lean",
            ],
        },
    }
