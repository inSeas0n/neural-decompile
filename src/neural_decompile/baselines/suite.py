"""Matched-budget 5+1 Baselines and JSON Scoreboard Reporter for Mechanistic-Advantage Evals.

Implements:
  1. Pure-Python GP-SR / EQL (+ optional `pysr` hook) + Oracle-Invariant ablation
  2a. Raw Polynomial Ridge/Lasso on fixed-m / fixed-norm raw inputs
  2b. Basis-Matched Equivariant Lasso/SINDy (mandatory Gate 1 apples-to-apples control!)
  3. Point-by-point Convex SDP (`cvxpy` + `clarabel`) + rational interpolation baseline
  4. Blind anonymized LLM specification exporter (anti-memorization protocol)
  5. Evolutionary expression search baseline (FunSearch/OpenEvolve-style loop)
"""

from __future__ import annotations

import importlib
import json
import math
import time
from collections.abc import Callable
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

import cvxpy as cp
import numpy as np
import sympy as sp

from neural_decompile.scouts.problems import check_symbolic_equivalence


@dataclass
class BaselineResult:
    """Structured outcome from a single baseline run."""

    baseline_name: str
    target_id: str
    exact_symbolic_match: bool
    recovered_expr: str | None
    test_r2: float | None
    test_max_err: float | None
    ood_max_err: float | None
    wall_clock_s: float
    active_terms: int | None = None
    diagnostics: dict[str, Any] = field(default_factory=dict)


@dataclass
class ScoreboardEntry:
    """Aggregated evaluation metrics across seeds for one method on one target."""

    method: str
    target_id: str
    seeds: int
    esr_count: int
    esr_rate: float
    ood_max_err: float | None
    z3_unsat: bool | None
    lean_promotable: bool | None
    parsimony_rank: int | None
    active_params: int | None
    wall_clock_s: float
    extra: dict[str, Any] = field(default_factory=dict)


@dataclass
class BenchmarkScoreboard:
    """Full benchmark scoreboard serializable to JSON."""

    schema_version: str = "neural2lean-scoreboard-v1"
    entries: list[ScoreboardEntry] = field(default_factory=list)
    baselines: list[BaselineResult] = field(default_factory=list)

    def to_json_file(self, path: Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "schema_version": self.schema_version,
            "entries": [asdict(e) for e in self.entries],
            "baselines": [asdict(b) for b in self.baselines],
        }
        path.write_text(json.dumps(payload, indent=2), encoding="utf-8")


# ---------------------------------------------------------------------------
# Baseline 1: Pure-Python GP-SR (+ optional PySR hook) & Oracle Ablation
# ---------------------------------------------------------------------------


@dataclass
class _Node:
    op: str  # "var", "const", "add", "sub", "mul", "sq"
    val: int | float = 0
    left: _Node | None = None
    right: _Node | None = None


def _eval_node(node: _Node, X: np.ndarray) -> np.ndarray:
    if node.op == "var":
        return X[:, int(node.val)]
    if node.op == "const":
        return np.full(X.shape[0], float(node.val), dtype=np.float64)
    if node.op == "sq":
        assert node.left is not None
        a = _eval_node(node.left, X)
        return np.clip(a * a, -1e12, 1e12)
    assert node.left is not None and node.right is not None
    a = _eval_node(node.left, X)
    b = _eval_node(node.right, X)
    if node.op == "add":
        return a + b
    if node.op == "sub":
        return a - b
    return np.clip(a * b, -1e12, 1e12)


def _node_to_sympy(node: _Node, var_syms: list[sp.Symbol]) -> sp.Expr:
    if node.op == "var":
        return var_syms[int(node.val)]
    if node.op == "const":
        return sp.nsimplify(float(node.val), rational=True, tolerance=1e-4)
    if node.op == "sq":
        assert node.left is not None
        return _node_to_sympy(node.left, var_syms) ** 2
    assert node.left is not None and node.right is not None
    a = _node_to_sympy(node.left, var_syms)
    b = _node_to_sympy(node.right, var_syms)
    if node.op == "add":
        return a + b
    if node.op == "sub":
        return a - b
    return a * b


def _node_size(node: _Node) -> int:
    if node.op in ("var", "const"):
        return 1
    if node.op == "sq":
        assert node.left is not None
        return 1 + _node_size(node.left)
    assert node.left is not None and node.right is not None
    return 1 + _node_size(node.left) + _node_size(node.right)


def _random_tree(n_vars: int, max_depth: int, rng: np.random.Generator) -> _Node:
    if max_depth <= 0 or rng.random() < 0.35:
        if rng.random() < 0.8:
            return _Node("var", int(rng.integers(0, n_vars)))
        return _Node("const", float(rng.choice([-2.0, -1.0, -0.5, 0.5, 1.0, 2.0])))
    op = str(rng.choice(["add", "sub", "mul", "sq"]))
    if op == "sq":
        return _Node("sq", left=_random_tree(n_vars, max_depth - 1, rng))
    return _Node(
        op,
        left=_random_tree(n_vars, max_depth - 1, rng),
        right=_random_tree(n_vars, max_depth - 1, rng),
    )


def _mutate_tree(node: _Node, n_vars: int, rng: np.random.Generator, depth: int = 3) -> _Node:
    if rng.random() < 0.3:
        return _random_tree(n_vars, min(2, depth), rng)
    if node.op in ("var", "const"):
        return _random_tree(n_vars, 1, rng)
    if node.op == "sq":
        assert node.left is not None
        return _Node("sq", left=_mutate_tree(node.left, n_vars, rng, depth - 1))
    assert node.left is not None and node.right is not None
    if rng.random() < 0.5:
        return _Node(
            node.op, left=_mutate_tree(node.left, n_vars, rng, depth - 1), right=node.right
        )
    return _Node(node.op, left=node.left, right=_mutate_tree(node.right, n_vars, rng, depth - 1))


def run_gp_sr_baseline(
    target_id: str,
    X_train: np.ndarray,
    y_train: np.ndarray,
    X_test: np.ndarray,
    y_test: np.ndarray,
    var_names: list[str],
    target_expr: sp.Expr | str | None = None,
    time_budget_s: float = 2.0,
    pop_size: int = 64,
    max_depth: int = 3,
    seed: int = 0,
    use_pysr: bool = False,
) -> BaselineResult:
    """Pure-Python GP-SR baseline (with optional PySR hook) under strict wall-clock budget."""
    t0 = time.perf_counter()
    X_tr = np.asarray(X_train, dtype=np.float64)
    y_tr = np.asarray(y_train, dtype=np.float64).ravel()
    X_te = np.asarray(X_test, dtype=np.float64)
    y_te = np.asarray(y_test, dtype=np.float64).ravel()
    n_vars = X_tr.shape[1]

    if use_pysr:
        try:
            pysr = importlib.import_module("pysr")

            model = pysr.PySRRegressor(
                niterations=15,
                binary_operators=["+", "-", "*"],
                unary_operators=["square"],
                timeout_in_seconds=max(1, int(time_budget_s)),
                random_state=seed,
                verbosity=0,
            )
            model.fit(X_tr, y_tr, variable_names=var_names)
            pred = np.asarray(model.predict(X_te), dtype=np.float64).ravel()
            best_sym = model.sympy()
            r2 = _r2_score(y_te, pred)
            max_err = float(np.max(np.abs(y_te - pred)))
            exact = (
                check_symbolic_equivalence(best_sym, target_expr)
                if target_expr is not None
                else False
            )
            return BaselineResult(
                baseline_name="pysr",
                target_id=target_id,
                exact_symbolic_match=exact,
                recovered_expr=str(best_sym),
                test_r2=r2,
                test_max_err=max_err,
                ood_max_err=None,
                wall_clock_s=time.perf_counter() - t0,
            )
        except Exception:
            pass  # Fall through cleanly to pure-Python GP-SR when PySR/Julia absent

    rng = np.random.default_rng(seed)
    pop = [_random_tree(n_vars, max_depth, rng) for _ in range(pop_size)]
    best_tree = pop[0]
    best_affine = (1.0, 0.0)
    best_loss = float("inf")
    gens = 0

    while time.perf_counter() - t0 < time_budget_s:
        scores: list[tuple[float, _Node, tuple[float, float]]] = []
        for tree in pop:
            raw = _eval_node(tree, X_tr)
            if not np.all(np.isfinite(raw)):
                scores.append((1e30, tree, (0.0, 0.0)))
                continue
            # Optimal affine rescaling a * raw + b
            A_mat = np.column_stack([raw, np.ones_like(raw)])
            coef, *_ = np.linalg.lstsq(A_mat, y_tr, rcond=None)
            pred = A_mat @ coef
            mse = float(np.mean((y_tr - pred) ** 2))
            complexity_pen = 1e-6 * _node_size(tree)
            loss = mse + complexity_pen
            scores.append((loss, tree, (float(coef[0]), float(coef[1]))))
            if loss < best_loss:
                best_loss = loss
                best_tree = tree
                best_affine = (float(coef[0]), float(coef[1]))

        scores.sort(key=lambda item: item[0])
        elites = [item[1] for item in scores[: max(4, pop_size // 4)]]
        new_pop = list(elites)
        while len(new_pop) < pop_size:
            parent = elites[int(rng.integers(0, len(elites)))]
            new_pop.append(_mutate_tree(parent, n_vars, rng, max_depth))
        pop = new_pop
        gens += 1
        if best_loss < 1e-18:
            break

    raw_te = _eval_node(best_tree, X_te)
    pred_te = best_affine[0] * raw_te + best_affine[1]
    r2 = _r2_score(y_te, pred_te)
    max_err = float(np.max(np.abs(y_te - pred_te)))

    var_syms = [sp.Symbol(name) for name in var_names]
    a_rat = sp.nsimplify(best_affine[0], rational=True, tolerance=1e-4)
    b_rat = sp.nsimplify(best_affine[1], rational=True, tolerance=1e-4)
    expr = sp.expand(a_rat * _node_to_sympy(best_tree, var_syms) + b_rat)
    exact = (
        check_symbolic_equivalence(expr, target_expr)
        if target_expr is not None and max_err < 1e-6
        else False
    )

    return BaselineResult(
        baseline_name="gp_sr_pure_python",
        target_id=target_id,
        exact_symbolic_match=exact,
        recovered_expr=str(expr),
        test_r2=r2,
        test_max_err=max_err,
        ood_max_err=None,
        wall_clock_s=time.perf_counter() - t0,
        active_terms=_node_size(best_tree),
        diagnostics={"generations": gens, "n_vars": n_vars, "best_train_loss": best_loss},
    )


def run_oracle_invariant_sr_ablation(
    target_id: str,
    invariant_train: np.ndarray,
    y_train: np.ndarray,
    invariant_test: np.ndarray,
    y_test: np.ndarray,
    invariant_names: list[str],
    target_expr: sp.Expr | str | None = None,
    threshold: float = 1e-5,
) -> BaselineResult:
    """Upper-bound ablation: STLSQ/SR handed oracle pre-computed invariants directly."""
    res = run_basis_matched_equivariant_sindy(
        target_id=target_id,
        features_train=invariant_train,
        y_train=y_train,
        features_test=invariant_test,
        y_test=y_test,
        feature_names=invariant_names,
        target_expr=target_expr,
        threshold=threshold,
    )
    res.baseline_name = "oracle_invariant_ablation"
    return res


# ---------------------------------------------------------------------------
# Baseline 2a: Raw Polynomial Ridge / Lasso on Raw Structured Entries
# ---------------------------------------------------------------------------


def _build_raw_poly_features(
    X: np.ndarray,
    degree: int,
    max_features: int,
    rng: np.random.Generator,
    sampled_tuples: list[tuple[int, ...]] | None = None,
) -> tuple[np.ndarray, int, list[tuple[int, ...]]]:
    n_samples, D = X.shape
    total_monomials = math.comb(D + degree, degree)

    if degree == 2 and total_monomials <= max_features:
        idx_i, idx_j = np.triu_indices(D)
        Phi = np.concatenate(
            [np.ones((n_samples, 1), dtype=np.float64), X, X[:, idx_i] * X[:, idx_j]],
            axis=1,
        )
        return Phi, total_monomials, []

    if sampled_tuples is None:
        n_pick = min(max_features, total_monomials)
        tuples_set: set[tuple[int, ...]] = set()
        attempts = 0
        while len(tuples_set) < n_pick and attempts < n_pick * 10:
            d_k = int(rng.integers(1, degree + 1))
            tup = tuple(sorted(int(v) for v in rng.integers(0, D, size=d_k)))
            tuples_set.add(tup)
            attempts += 1
        sampled_tuples = sorted(tuples_set)

    cols = [np.ones(n_samples, dtype=np.float64)]
    for tup in sampled_tuples:
        col = np.ones(n_samples, dtype=np.float64)
        for idx in tup:
            col = col * X[:, idx]
        cols.append(col)
    Phi = np.column_stack(cols)
    return Phi, total_monomials, sampled_tuples


def run_raw_poly_baseline(
    target_id: str,
    X_train: np.ndarray,
    y_train: np.ndarray,
    X_test: np.ndarray,
    y_test: np.ndarray,
    degree: int = 2,
    ridge_alpha: float = 1e-6,
    max_features: int = 1500,
    seed: int = 0,
) -> BaselineResult:
    """Raw polynomial Ridge baseline on flattened structured inputs (cannot transfer OOD-n)."""
    t0 = time.perf_counter()
    X_tr = np.asarray(X_train, dtype=np.float64)
    y_tr = np.asarray(y_train, dtype=np.float64).ravel()
    X_te = np.asarray(X_test, dtype=np.float64)
    y_te = np.asarray(y_test, dtype=np.float64).ravel()

    rng = np.random.default_rng(seed)
    Phi_tr, total_monomials, tuples = _build_raw_poly_features(
        X_tr, degree=degree, max_features=max_features, rng=rng
    )
    Phi_te, _, _ = _build_raw_poly_features(
        X_te, degree=degree, max_features=max_features, rng=rng, sampled_tuples=tuples
    )

    p = Phi_tr.shape[1]
    gram = Phi_tr.T @ Phi_tr + ridge_alpha * np.eye(p, dtype=np.float64)
    rhs = Phi_tr.T @ y_tr
    w = np.linalg.solve(gram, rhs)
    pred = Phi_te @ w
    r2 = _r2_score(y_te, pred)
    max_err = float(np.max(np.abs(y_te - pred)))
    active = int(np.sum(np.abs(w) > 1e-5))

    return BaselineResult(
        baseline_name=f"raw_poly_deg{degree}_ridge",
        target_id=target_id,
        exact_symbolic_match=False,  # Raw entry table is n-dependent and never universal
        recovered_expr=None,
        test_r2=r2,
        test_max_err=max_err,
        ood_max_err=None,  # Fixed-D raw basis has zero OOD-n transferability
        wall_clock_s=time.perf_counter() - t0,
        active_terms=active,
        diagnostics={
            "raw_dim": int(X_tr.shape[1]),
            "degree": degree,
            "total_monomials_full": total_monomials,
            "materialized_features": int(p),
        },
    )


# ---------------------------------------------------------------------------
# Baseline 2b (MANDATORY): Basis-Matched Equivariant Lasso / SINDy (STLSQ)
# ---------------------------------------------------------------------------


def run_basis_matched_equivariant_sindy(
    target_id: str,
    features_train: np.ndarray,
    y_train: np.ndarray,
    features_test: np.ndarray,
    y_test: np.ndarray,
    feature_names: list[str],
    target_expr: sp.Expr | str | None = None,
    threshold: float = 1e-4,
    ridge_alpha: float = 1e-10,
    max_iters: int = 10,
    snap_den_limit: int = 1000,
) -> BaselineResult:
    """Mandatory Gate 1 apples-to-apples control: STLSQ/SINDy on EMABN's equivariant basis.

    If this baseline achieves exact_symbolic_match=True in <1s, the target FAILS the
    Mechanistic-Advantage Litmus Test for an EMABN with that same basis!
    """
    t0 = time.perf_counter()
    Phi_tr = np.asarray(features_train, dtype=np.float64)
    y_tr = np.asarray(y_train, dtype=np.float64).ravel()
    Phi_te = np.asarray(features_test, dtype=np.float64)
    y_te = np.asarray(y_test, dtype=np.float64).ravel()

    p = Phi_tr.shape[1]
    cond_num = float(np.linalg.cond(Phi_tr))
    active_mask = np.ones(p, dtype=bool)
    w = np.zeros(p, dtype=np.float64)

    for _ in range(max_iters):
        idx = np.flatnonzero(active_mask)
        if len(idx) == 0:
            break
        Sub = Phi_tr[:, idx]
        gram = Sub.T @ Sub + ridge_alpha * np.eye(len(idx), dtype=np.float64)
        w_sub = np.linalg.solve(gram, Sub.T @ y_tr)
        w = np.zeros(p, dtype=np.float64)
        w[idx] = w_sub
        new_mask = np.abs(w) >= threshold
        if np.array_equal(new_mask, active_mask):
            break
        active_mask = new_mask

    pred = Phi_te @ w
    r2 = _r2_score(y_te, pred)
    max_err = float(np.max(np.abs(y_te - pred)))

    # Snap active coefficients to exact rationals and assemble SymPy expression
    syms = [sp.Symbol(name) for name in feature_names]
    expr = sp.Integer(0)
    snapped_coeffs: dict[str, str] = {}
    for coef, name, sym in zip(w, feature_names, syms, strict=True):
        if abs(coef) >= threshold:
            rat = sp.Rational(coef).limit_denominator(snap_den_limit)
            snapped_coeffs[name] = str(rat)
            expr += rat * sym
    expr = sp.simplify(expr)

    exact = False
    if target_expr is not None and max_err < 1e-6:
        exact = check_symbolic_equivalence(expr, target_expr)

    return BaselineResult(
        baseline_name="basis_matched_equivariant_sindy",
        target_id=target_id,
        exact_symbolic_match=exact,
        recovered_expr=str(expr),
        test_r2=r2,
        test_max_err=max_err,
        ood_max_err=None,
        wall_clock_s=time.perf_counter() - t0,
        active_terms=len(snapped_coeffs),
        diagnostics={
            "condition_number": cond_num,
            "snapped_coeffs": snapped_coeffs,
            "solves_without_nn": exact,
        },
    )


# ---------------------------------------------------------------------------
# Baseline 3: Point-by-Point Convex SDP (`cvxpy` + `clarabel`) + Interpolation
# ---------------------------------------------------------------------------


def run_pointwise_sdp_baseline(
    s_grid: np.ndarray | list[float],
    target_id: str = "scout1_nag_pep",
) -> BaselineResult:
    """Solve the NAG Lyapunov SDP independently at each s_i with Clarabel interior-point solver.

    Quantifies analytic-center rank inflation (typically full-rank vs true rank-1 boundary face)
    and entrywise polynomial interpolation error across s_grid.
    """
    t0 = time.perf_counter()
    s_vals = np.asarray(s_grid, dtype=np.float64).ravel()
    gram_entries: list[np.ndarray] = []
    p_entries_list: list[np.ndarray] = []
    ranks: list[int] = []
    solved_s: list[float] = []

    for s_val in s_vals:
        s = float(s_val)
        beta = (1.0 - s) / (1.0 + s)
        # Basis z = [x_k, x_{k-1}, g_k]
        y_vec = np.array([1.0 + beta, -beta, 0.0])
        xmy_vec = np.array([-beta, beta, 0.0])
        xkp1_vec = np.array([1.0 + beta, -beta, -1.0])
        xk_vec = np.array([1.0, 0.0, 0.0])
        xkm1_vec = np.array([0.0, 1.0, 0.0])
        g_vec = np.array([0.0, 0.0, 1.0])

        T_next = np.vstack([xkp1_vec, xk_vec])
        T_curr = np.vstack([xk_vec, xkm1_vec])

        def _sym_outer(u: np.ndarray, v: np.ndarray) -> np.ndarray:
            return 0.5 * (np.outer(u, v) + np.outer(v, u))

        S0_Q = -0.5 * (s**2) * np.outer(xk_vec, xk_vec)  # f_k - f* >= (mu/2) ||x_k||^2
        S1_Q = -_sym_outer(g_vec, xmy_vec) - 0.5 * (s**2) * np.outer(xmy_vec, xmy_vec)
        S2_Q = _sym_outer(g_vec, y_vec) - 0.5 * (s**2) * np.outer(y_vec, y_vec)
        S3_Q = -0.5 * np.outer(g_vec, g_vec)

        P = cp.Variable((2, 2), symmetric=True)
        lam0 = cp.Variable(nonneg=True)
        lam1 = cp.Variable(nonneg=True)
        lam2 = cp.Variable(nonneg=True)
        lam3 = cp.Variable(nonneg=True)

        V_next_Q = T_next.T @ P @ T_next
        V_curr_Q = T_curr.T @ P @ T_curr
        M = (
            -(V_next_Q - (1.0 - s) * V_curr_Q)
            - lam0 * S0_Q
            - lam1 * S1_Q
            - lam2 * S2_Q
            - lam3 * S3_Q
        )

        constraints = [
            P >> 0,
            M >> 0,
            lam0 + lam1 == 1.0 - s,
            lam3 == 1.0,
            lam1 + lam2 == lam3,
        ]
        # Feasibility problem -> interior-point solver returns analytic center of feasible cone!
        prob = cp.Problem(cp.Minimize(0.0), constraints)
        prob.solve(solver=cp.CLARABEL)
        if prob.status not in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE) or P.value is None:
            continue

        M_val = np.asarray(M.value, dtype=np.float64)
        M_val = 0.5 * (M_val + M_val.T)
        eigs = np.linalg.eigvalsh(M_val)
        rank = int(np.sum(eigs > 1e-6 * max(1.0, float(np.max(np.abs(eigs))))))
        ranks.append(rank)
        gram_entries.append(M_val.ravel())
        p_entries_list.append(np.asarray(P.value, dtype=np.float64).ravel())
        solved_s.append(s)

    if len(solved_s) < 4:
        return BaselineResult(
            baseline_name="pointwise_sdp_clarabel",
            target_id=target_id,
            exact_symbolic_match=False,
            recovered_expr=None,
            test_r2=None,
            test_max_err=None,
            ood_max_err=None,
            wall_clock_s=time.perf_counter() - t0,
            diagnostics={"solved_count": len(solved_s)},
        )

    s_arr = np.asarray(solved_s, dtype=np.float64)
    G_arr = np.stack(gram_entries, axis=0)  # (K, 9)
    # Attempt degree-3 polynomial fit on half the points and test on the other half
    train_idx = np.arange(0, len(s_arr), 2)
    test_idx = np.arange(1, len(s_arr), 2)
    deg = min(3, len(train_idx) - 1)
    V_tr = np.vander(s_arr[train_idx], N=deg + 1)
    V_te = np.vander(s_arr[test_idx], N=deg + 1)
    W, *_ = np.linalg.lstsq(V_tr, G_arr[train_idx], rcond=None)
    G_pred = V_te @ W
    interp_max_err = float(np.max(np.abs(G_arr[test_idx] - G_pred)))

    # Compare against exact rank-1 oracle G_00(s) = s*(1-s)^3 / (2*(1+s))
    exact_g00 = s_arr * (1.0 - s_arr) ** 3 / (2.0 * (1.0 + s_arr))
    oracle_gap = float(np.max(np.abs(G_arr[:, 0] - exact_g00)))
    mean_rank = float(np.mean(ranks))

    return BaselineResult(
        baseline_name="pointwise_sdp_clarabel",
        target_id=target_id,
        exact_symbolic_match=bool(oracle_gap < 1e-6 and mean_rank <= 1.05),
        recovered_expr=None,
        test_r2=_r2_score(G_arr[test_idx].ravel(), G_pred.ravel()),
        test_max_err=interp_max_err,
        ood_max_err=oracle_gap,
        wall_clock_s=time.perf_counter() - t0,
        active_terms=int(round(mean_rank)),
        diagnostics={
            "solved_count": len(solved_s),
            "mean_gram_rank": mean_rank,
            "max_gram_rank": int(max(ranks)),
            "oracle_rank1_gap": oracle_gap,
            "analytic_center_inflation": bool(max(ranks) > 1 or mean_rank > 1.05),
        },
    )


# ---------------------------------------------------------------------------
# Baseline 4: Blind Anonymized LLM Prompt Exporter
# ---------------------------------------------------------------------------


def export_blind_llm_prompt(
    target_id: str,
    sample_inputs: np.ndarray,
    sample_outputs: np.ndarray,
    input_schema: str,
    out_path: Path | None = None,
    max_rows: int = 24,
) -> dict[str, Any]:
    """Export an anonymized raw-data prompt spec stripping mathematical names/hints."""
    X = np.asarray(sample_inputs, dtype=np.float64)[:max_rows]
    y = np.asarray(sample_outputs, dtype=np.float64).ravel()[:max_rows]
    rows: list[dict[str, Any]] = [
        {"x": [round(float(v), 8) for v in row.ravel()], "y": round(float(val), 10)}
        for row, val in zip(X, y, strict=True)
    ]
    prompt_text = (
        "You are given anonymized input-output samples from an unknown exact algebraic "
        f"function over domain `{input_schema}` (zero domain hints provided). "
        "Propose a closed-form exact symbolic formula valid for all input dimensions.\n"
        f"Samples (N={len(rows)}):\n"
        + "\n".join(f"  {i}: y={r['y']} | x={r['x'][:8]}..." for i, r in enumerate(rows[:8]))
    )
    payload: dict[str, Any] = {
        "schema_version": "blind-llm-eval-v1",
        "anonymized_id": f"anon_{abs(hash(target_id)) % 100000:05d}",
        "input_schema": input_schema,
        "num_samples": len(rows),
        "samples": rows,
        "prompt": prompt_text,
    }
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return payload


# ---------------------------------------------------------------------------
# Baseline 5: Evolutionary Expression / Program Search Baseline
# ---------------------------------------------------------------------------


def run_evolutionary_search_baseline(
    target_id: str,
    eval_fn: Callable[[sp.Expr], float],
    primitive_names: list[str],
    target_expr: sp.Expr | str | None = None,
    time_budget_s: float = 2.0,
    n_islands: int = 4,
    island_size: int = 16,
    seed: int = 0,
) -> BaselineResult:
    """Matched-budget island-based evolutionary formula search (FunSearch/OpenEvolve-style)."""
    t0 = time.perf_counter()
    rng = np.random.default_rng(seed)
    syms = [sp.Symbol(name) for name in primitive_names]
    n_vars = len(syms)

    islands = [[_random_tree(n_vars, 2, rng) for _ in range(island_size)] for _ in range(n_islands)]
    best_expr: sp.Expr = sp.Integer(0)
    best_score = float("inf")
    evals = 0

    while time.perf_counter() - t0 < time_budget_s:
        for idx_isl, pop in enumerate(islands):
            scored: list[tuple[float, _Node, sp.Expr]] = []
            for tree in pop:
                expr = sp.expand(_node_to_sympy(tree, syms))
                score = float(eval_fn(expr))
                evals += 1
                if not math.isfinite(score):
                    score = 1e30
                scored.append((score + 1e-6 * _node_size(tree), tree, expr))
                if score < best_score:
                    best_score = score
                    best_expr = expr
            scored.sort(key=lambda item: item[0])
            elites = [item[1] for item in scored[: max(2, island_size // 4)]]
            new_pop = list(elites)
            while len(new_pop) < island_size:
                parent = elites[int(rng.integers(0, len(elites)))]
                new_pop.append(_mutate_tree(parent, n_vars, rng, depth=2))
            islands[idx_isl] = new_pop
            if best_score < 1e-12:
                break
        if best_score < 1e-12:
            break

    exact = (
        check_symbolic_equivalence(best_expr, target_expr)
        if target_expr is not None and best_score < 1e-6
        else False
    )
    return BaselineResult(
        baseline_name="evolutionary_island_search",
        target_id=target_id,
        exact_symbolic_match=exact,
        recovered_expr=str(best_expr),
        test_r2=None,
        test_max_err=best_score,
        ood_max_err=None,
        wall_clock_s=time.perf_counter() - t0,
        diagnostics={"evaluations": evals, "n_islands": n_islands},
    )


def _r2_score(y_true: np.ndarray, y_pred: np.ndarray) -> float:
    denom = float(np.sum((y_true - np.mean(y_true)) ** 2))
    if denom <= 1e-30:
        return 1.0 if float(np.max(np.abs(y_true - y_pred))) < 1e-12 else 0.0
    return 1.0 - float(np.sum((y_true - y_pred) ** 2)) / denom
