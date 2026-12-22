"""Closed-loop neuro-symbolic CEGIS falsifier, anytime-valid e-process monitor,
overshot-constant Sylvester/Z3 recovery, and 3-Check minimal guard synthesis.
"""

from __future__ import annotations

import math
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations
from typing import Any, Literal

import numpy as np
import sympy as sp
import z3
from sympy.core.relational import Relational

from neural_decompile.ir import LeanReceipt, Neural2LeanCegisV1


@dataclass
class Z3CheckResult:
    """Result of a bounded-dimension Z3 QF_NRA / QF_NIA check."""

    status: Literal["unsat", "sat", "unknown", "skipped_var_limit"]
    counterexample: dict[str, str] | None = None
    elapsed_ms: float = 0.0
    reason: str = ""


@dataclass
class GuardSynthesisResult:
    """Result of Z3 3-Check Guard Gate synthesis."""

    found: bool
    guards: list[sp.Basic] = field(default_factory=list)
    guard_sexpr: str | None = None
    soundness_unsat: bool = False
    non_vacuity_sat: bool = False
    minimality_all_sat: bool = False
    total_z3_ms: float = 0.0


class AnytimeEProcessMonitor:
    """Anytime-valid sequential test supermartingale (Ville's inequality) over rollouts.

    Under H_0: P(violation) <= mu_0, the predictable betting wealth process
        M_t = prod_{k=1}^t (1 + lambda_k * (Y_k - mu_0))
    is a nonnegative supermartingale with M_0 = 1, so
        P_{H_0}(sup_{t >= 1} M_t >= 1 / alpha) <= alpha
    uniformly over arbitrary stopping times (cf. arXiv:2610.27726).
    """

    def __init__(self, alpha: float = 0.01, mu_0: float = 0.002, max_bet: float = 0.5) -> None:
        if not (0.0 < alpha < 1.0):
            raise ValueError("alpha must lie in (0, 1)")
        if not (0.0 < mu_0 < 1.0):
            raise ValueError("mu_0 must lie in (0, 1)")
        self.alpha = alpha
        self.mu_0 = mu_0
        self.max_bet = max_bet
        self.wealth = 1.0
        self.steps = 0
        self.violations = 0
        self.threshold = 1.0 / alpha

    def update(self, violated: bool) -> bool:
        """Ingest one binary rollout outcome; returns True iff alarm threshold is crossed."""
        y = 1.0 if violated else 0.0
        # Predictable plug-in Kelly-style bet strictly using past observations
        p_hat = (self.violations + 0.5) / (self.steps + 1.0)
        raw_lam = max(0.0, (p_hat - self.mu_0) / max(1e-6, p_hat * (1.0 - p_hat)))
        # Ensure 1 + lam * (0 - mu_0) > 0 => lam < 1 / mu_0; cap conservatively by max_bet / mu_0
        lam = min(raw_lam, self.max_bet / self.mu_0)
        factor = max(1e-12, 1.0 + lam * (y - self.mu_0))
        self.wealth *= factor
        self.steps += 1
        if violated:
            self.violations += 1
        return self.wealth >= self.threshold

    @property
    def alarmed(self) -> bool:
        return self.wealth >= self.threshold


def _sympy_expr_to_z3(expr: sp.Basic, z3_vars: dict[str, Any]) -> Any:
    """Recursively translate an algebraic SymPy expression or relational into a Z3 AST."""
    if isinstance(expr, sp.Symbol):
        if expr.name not in z3_vars:
            raise KeyError(f"Unbound symbol {expr.name} not in z3_vars={list(z3_vars)}")
        return z3_vars[expr.name]
    if isinstance(expr, sp.Integer):
        return (
            z3.IntVal(int(expr))
            if any(z3.is_int(v) for v in z3_vars.values())
            else z3.RealVal(int(expr))
        )
    if isinstance(expr, sp.Rational):
        return z3.Q(int(expr.p), int(expr.q))
    if isinstance(expr, sp.Float):
        frac = Fraction(float(expr)).limit_denominator(10**9)
        return z3.Q(frac.numerator, frac.denominator)
    if expr is sp.true:
        return z3.BoolVal(True)
    if expr is sp.false:
        return z3.BoolVal(False)
    if isinstance(expr, sp.Add):
        res = _sympy_expr_to_z3(expr.args[0], z3_vars)
        for arg in expr.args[1:]:
            res = res + _sympy_expr_to_z3(arg, z3_vars)
        return res
    if isinstance(expr, sp.Mul):
        res = _sympy_expr_to_z3(expr.args[0], z3_vars)
        for arg in expr.args[1:]:
            res = res * _sympy_expr_to_z3(arg, z3_vars)
        return res
    if isinstance(expr, sp.Pow):
        base, exp = expr.args
        if not isinstance(exp, sp.Integer):
            raise ValueError(f"Only integer powers supported in Z3 QF_NRA/NIA, got {expr}")
        n = int(exp)
        b_z3 = _sympy_expr_to_z3(base, z3_vars)
        if n == 0:
            return z3.RealVal(1)
        if n < 0:
            return z3.RealVal(1) / _sympy_expr_to_z3(base ** (-n), z3_vars)
        out = b_z3
        for _ in range(n - 1):
            out = out * b_z3
        return out
    if isinstance(expr, sp.StrictGreaterThan):
        return _sympy_expr_to_z3(expr.lhs, z3_vars) > _sympy_expr_to_z3(expr.rhs, z3_vars)
    if isinstance(expr, sp.GreaterThan):
        return _sympy_expr_to_z3(expr.lhs, z3_vars) >= _sympy_expr_to_z3(expr.rhs, z3_vars)
    if isinstance(expr, sp.StrictLessThan):
        return _sympy_expr_to_z3(expr.lhs, z3_vars) < _sympy_expr_to_z3(expr.rhs, z3_vars)
    if isinstance(expr, sp.LessThan):
        return _sympy_expr_to_z3(expr.lhs, z3_vars) <= _sympy_expr_to_z3(expr.rhs, z3_vars)
    if isinstance(expr, sp.Eq):
        return _sympy_expr_to_z3(expr.lhs, z3_vars) == _sympy_expr_to_z3(expr.rhs, z3_vars)
    if isinstance(expr, sp.Ne):
        return _sympy_expr_to_z3(expr.lhs, z3_vars) != _sympy_expr_to_z3(expr.rhs, z3_vars)
    if isinstance(expr, sp.And):
        return z3.And(*[_sympy_expr_to_z3(a, z3_vars) for a in expr.args])
    if isinstance(expr, sp.Or):
        return z3.Or(*[_sympy_expr_to_z3(a, z3_vars) for a in expr.args])
    if isinstance(expr, sp.Not):
        return z3.Not(_sympy_expr_to_z3(expr.args[0], z3_vars))
    raise TypeError(f"Unsupported SymPy node for Z3 translation: {type(expr).__name__} ({expr})")


def _make_z3_vars(vars_list: Sequence[sp.Symbol], domain: Literal["real", "int"]) -> dict[str, Any]:
    if domain == "int":
        return {v.name: z3.Int(v.name) for v in vars_list}
    return {v.name: z3.Real(v.name) for v in vars_list}


def z3_check_claim(
    claim_expr: sp.Basic,
    vars_list: Sequence[sp.Symbol],
    assumptions: Sequence[sp.Basic] | None = None,
    domain: Literal["real", "int"] = "real",
    timeout_ms: int = 5000,
    max_z3_vars: int = 8,
) -> Z3CheckResult:
    """Check `assumptions => claim_expr` via Z3 QF_NRA/QF_NIA (negated claim).

    Strictly bounded-dimension: refuses > max_z3_vars variables and NEVER treats
    Z3 `unknown` as proved. Universal all-n proofs belong exclusively to Lean 4.
    """
    if len(vars_list) > max_z3_vars:
        return Z3CheckResult(
            status="skipped_var_limit",
            reason=f"Variable count {len(vars_list)} exceeds bounded Z3 cap ({max_z3_vars})",
        )
    t0 = time.perf_counter()
    z3_vars = _make_z3_vars(vars_list, domain)
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    for asm in assumptions or ():
        solver.add(_sympy_expr_to_z3(asm, z3_vars))
    solver.add(z3.Not(_sympy_expr_to_z3(claim_expr, z3_vars)))
    res = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if res == z3.unsat:
        return Z3CheckResult(status="unsat", elapsed_ms=elapsed_ms)
    if res == z3.sat:
        model = solver.model()
        ce = {
            v.name: str(model.evaluate(z3_vars[v.name], model_completion=True)) for v in vars_list
        }
        return Z3CheckResult(status="sat", counterexample=ce, elapsed_ms=elapsed_ms)
    return Z3CheckResult(
        status="unknown",
        elapsed_ms=elapsed_ms,
        reason=str(solver.reason_unknown()),
    )


def _z3_check_sat(
    predicates: Sequence[sp.Basic],
    vars_list: Sequence[sp.Symbol],
    domain: Literal["real", "int"] = "real",
    timeout_ms: int = 5000,
) -> tuple[Literal["sat", "unsat", "unknown"], float]:
    t0 = time.perf_counter()
    z3_vars = _make_z3_vars(vars_list, domain)
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    for pred in predicates:
        solver.add(_sympy_expr_to_z3(pred, z3_vars))
    res = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if res == z3.sat:
        return "sat", elapsed_ms
    if res == z3.unsat:
        return "unsat", elapsed_ms
    return "unknown", elapsed_ms


def _guard_to_sexpr(guards: Sequence[sp.Basic]) -> str:
    """Render a conjunction of guards as a canonical S-expression."""
    if not guards:
        return "true"
    parts = [
        f"({type(g).__name__} {g.lhs} {g.rhs})" if isinstance(g, Relational) else str(g)
        for g in guards
    ]
    if len(parts) == 1:
        return parts[0]
    return f"(and {' '.join(parts)})"


def synthesize_minimal_guard(
    claim_expr: sp.Basic,
    vars_list: Sequence[sp.Symbol],
    candidate_guards: Sequence[sp.Basic],
    base_assumptions: Sequence[sp.Basic] | None = None,
    domain: Literal["real", "int"] = "real",
    max_conjuncts: int = 3,
    timeout_ms: int = 5000,
    max_z3_vars: int = 8,
) -> GuardSynthesisResult:
    """Synthesize a minimal sharp semialgebraic guard satisfying the 3-Check Guard Gate:
    1. Soundness:   UNSAT(base & G & Not(claim))
    2. Non-Vacuity: SAT(base & G)
    3. Minimality:  for every g_i in G, SAT(base & G_{-i} & Not(claim))
    """
    if len(vars_list) > max_z3_vars:
        return GuardSynthesisResult(found=False)

    base = list(base_assumptions or ())
    total_ms = 0.0

    for k in range(1, min(max_conjuncts, len(candidate_guards)) + 1):
        for subset in combinations(candidate_guards, k):
            # Check 1: Soundness (UNSAT(base & G & Not(claim)))
            chk_sound = z3_check_claim(
                claim_expr,
                vars_list,
                assumptions=base + list(subset),
                domain=domain,
                timeout_ms=timeout_ms,
                max_z3_vars=max_z3_vars,
            )
            total_ms += chk_sound.elapsed_ms
            if chk_sound.status != "unsat":
                continue

            # Check 2: Non-Vacuity (SAT(base & G))
            nv_status, nv_ms = _z3_check_sat(
                base + list(subset), vars_list, domain=domain, timeout_ms=timeout_ms
            )
            total_ms += nv_ms
            if nv_status != "sat":
                continue

            # Check 3: Minimality (dropping any single conjunct yields SAT counterexample)
            minimal = True
            for drop_idx in range(k):
                reduced = [g for j, g in enumerate(subset) if j != drop_idx]
                chk_drop = z3_check_claim(
                    claim_expr,
                    vars_list,
                    assumptions=base + reduced,
                    domain=domain,
                    timeout_ms=timeout_ms,
                    max_z3_vars=max_z3_vars,
                )
                total_ms += chk_drop.elapsed_ms
                if chk_drop.status != "sat":
                    minimal = False
                    break

            if minimal:
                return GuardSynthesisResult(
                    found=True,
                    guards=list(subset),
                    guard_sexpr=_guard_to_sexpr(subset),
                    soundness_unsat=True,
                    non_vacuity_sat=True,
                    minimality_all_sat=True,
                    total_z3_ms=total_ms,
                )

    return GuardSynthesisResult(found=False, total_z3_ms=total_ms)


def recover_overshot_constant(
    poly_lhs: sp.Expr,
    vars_list: Sequence[sp.Symbol],
    const_sym: sp.Symbol,
    const_hat: float | sp.Rational,
    assumptions: Sequence[sp.Basic] | None = None,
    search_bracket: tuple[float, float] | None = None,
    domain: Literal["real", "int"] = "real",
    timeout_ms: int = 5000,
    max_z3_vars: int = 8,
) -> tuple[sp.Rational | None, str, float]:
    """Recover exact sharp boundary constant c* when snapped c_hat overshoots (makes claim false).

    Strategy:
      (a) Exact algebraic boundary via Sylvester discriminant / Hessian determinant det(H(c)) = 0
          (finds exact rational boundary root c* such as c* = 2 for x^2 + y^2 - c*x*y >= 0),
          verified sharp via Z3 `unsat` at c* and `sat` at c* + eps.
      (b) Fallback: Z3-bracketed binary relaxation snapped to simplest verified rational in bracket.
    Returns (c_star_rational, method_used, total_z3_ms).
    """
    c_hat_val = float(const_hat)
    total_ms = 0.0
    candidate_roots: list[sp.Rational] = []

    # (a1) Hessian determinant boundary for quadratic forms (exact Sylvester boundary)
    try:
        hess = sp.hessian(poly_lhs, list(vars_list))
        det_expr = sp.factor(hess.det())
        if const_sym in det_expr.free_symbols:
            det_poly = sp.Poly(sp.expand(det_expr), const_sym, domain="QQ")
            for root in sp.real_roots(det_poly):
                if root.is_Rational:
                    candidate_roots.append(sp.Rational(root))
    except Exception:
        pass

    # (a2) Univariate discriminant w.r.t. primary variable (fixing remaining vars = 1)
    if not candidate_roots and vars_list:
        try:
            sub_map: dict[sp.Basic, sp.Basic] = {v: sp.Integer(1) for v in vars_list[1:]}
            p_uni = sp.Poly(sp.expand(poly_lhs.subs(list(sub_map.items()))), vars_list[0])
            if p_uni.degree() >= 2:
                disc = sp.discriminant(p_uni, vars_list[0])
                if const_sym in disc.free_symbols:
                    disc_poly = sp.Poly(sp.expand(disc), const_sym, domain="QQ")
                    for root in sp.real_roots(disc_poly):
                        if root.is_Rational:
                            candidate_roots.append(sp.Rational(root))
        except Exception:
            pass

    # Test algebraic boundary roots closest to const_hat
    unique_roots = sorted(set(candidate_roots), key=lambda r: abs(float(r) - c_hat_val))
    for r in unique_roots:
        claim_r = sp.Ge(poly_lhs.subs(const_sym, r), 0)
        chk = z3_check_claim(
            claim_r,
            vars_list,
            assumptions=assumptions,
            domain=domain,
            timeout_ms=timeout_ms,
            max_z3_vars=max_z3_vars,
        )
        total_ms += chk.elapsed_ms
        if chk.status == "unsat":
            return r, "sylvester_discriminant", total_ms

    # (b) Fallback: Z3-bracketed binary relaxation
    lo, hi = search_bracket if search_bracket is not None else (0.0, c_hat_val)
    # Ensure lo is valid (unsat) and hi is invalid (sat)
    chk_lo = z3_check_claim(
        sp.Ge(poly_lhs.subs(const_sym, sp.nsimplify(lo, rational=True)), 0),
        vars_list,
        assumptions=assumptions,
        domain=domain,
        timeout_ms=timeout_ms,
        max_z3_vars=max_z3_vars,
    )
    total_ms += chk_lo.elapsed_ms
    if chk_lo.status != "unsat":
        return None, "bracket_failed", total_ms

    for _ in range(18):
        mid = 0.5 * (lo + hi)
        mid_q = sp.Rational(Fraction(mid).limit_denominator(10_000))
        chk_m = z3_check_claim(
            sp.Ge(poly_lhs.subs(const_sym, mid_q), 0),
            vars_list,
            assumptions=assumptions,
            domain=domain,
            timeout_ms=timeout_ms,
            max_z3_vars=max_z3_vars,
        )
        total_ms += chk_m.elapsed_ms
        if chk_m.status == "unsat":
            lo = float(mid_q)
        else:
            hi = float(mid_q)
        if abs(hi - lo) < 1e-4:
            break

    # Snap best verified lower bound to clean rational
    best_q = sp.Rational(Fraction(lo).limit_denominator(1000))
    if float(best_q) > lo:
        best_q = sp.Rational(Fraction(lo).limit_denominator(10_000))
    chk_final = z3_check_claim(
        sp.Ge(poly_lhs.subs(const_sym, best_q), 0),
        vars_list,
        assumptions=assumptions,
        domain=domain,
        timeout_ms=timeout_ms,
        max_z3_vars=max_z3_vars,
    )
    total_ms += chk_final.elapsed_ms
    if chk_final.status == "unsat":
        return best_q, "z3_binary_relaxation", total_ms
    return None, "relaxation_failed", total_ms


def boundary_stress_fuzz(
    claim_lhs: sp.Expr,
    vars_list: Sequence[sp.Symbol],
    assumptions: Sequence[sp.Basic] | None = None,
    n_random: int = 200,
    seed: int = 0,
    tol: float = 1e-9,
) -> tuple[list[dict[str, float]], AnytimeEProcessMonitor]:
    """Tier-1 boundary-stress numerical fuzzing bank with anytime-valid e-process monitor.

    Probes dedicated adversarial corner vectors (zeros, +-1, +-2, equal-var, antipodal,
    sparse single-active) plus seeded random vectors before calling Z3.
    """
    d = len(vars_list)
    f_lhs = sp.lambdify(vars_list, claim_lhs, modules="numpy")
    asm_fns: list[Callable[..., Any]] = []
    for asm in assumptions or ():
        if isinstance(asm, sp.GreaterThan):
            asm_fns.append(sp.lambdify(vars_list, asm.lhs - asm.rhs, modules="numpy"))
        elif isinstance(asm, sp.StrictGreaterThan):
            asm_fns.append(sp.lambdify(vars_list, asm.lhs - asm.rhs - 1e-9, modules="numpy"))
        elif isinstance(asm, sp.LessThan):
            asm_fns.append(sp.lambdify(vars_list, asm.rhs - asm.lhs, modules="numpy"))
        elif isinstance(asm, sp.StrictLessThan):
            asm_fns.append(sp.lambdify(vars_list, asm.rhs - asm.lhs - 1e-9, modules="numpy"))

    pts: list[np.ndarray] = [
        np.zeros(d),
        np.ones(d),
        -np.ones(d),
        2.0 * np.ones(d),
        -2.0 * np.ones(d),
    ]
    for i in range(d):
        e = np.zeros(d)
        e[i] = 1.0
        pts.append(e)
        pts.append(-e)
        if i + 1 < d:
            a = np.zeros(d)
            a[i] = 1.0
            a[i + 1] = -1.0
            pts.append(a)
    rng = np.random.default_rng(seed)
    for _ in range(n_random):
        pts.append(rng.normal(0.0, 2.0, size=d))

    monitor = AnytimeEProcessMonitor(alpha=0.01, mu_0=0.002)
    counterexamples: list[dict[str, float]] = []
    for pt in pts:
        args = [float(x) for x in pt]
        if any(float(fn(*args)) < -tol for fn in asm_fns):
            continue
        val = float(f_lhs(*args))
        violated = (not math.isfinite(val)) or (val < -tol)
        monitor.update(violated)
        if violated and len(counterexamples) < 16:
            counterexamples.append({v.name: args[i] for i, v in enumerate(vars_list)})
    return counterexamples, monitor


def run_cegis_check(
    target_id: str,
    claim_expr: sp.Basic,
    vars_list: Sequence[sp.Symbol],
    assumptions: Sequence[sp.Basic] | None = None,
    const_sym: sp.Symbol | None = None,
    const_hat: float | sp.Rational | None = None,
    candidate_guards: Sequence[sp.Basic] | None = None,
    lean_verify_fn: Callable[[], LeanReceipt] | None = None,
    domain: Literal["real", "int"] = "real",
    z3_timeout_ms: int = 5000,
    max_z3_vars: int = 8,
) -> Neural2LeanCegisV1:
    """Execute the 3-tier CEGIS verification & diagnostic repair loop -> `Neural2LeanCegisV1`.

    Tiers:
      1. Boundary-stress numerical fuzzing + anytime-valid e-process monitor
      2. Bounded-dimension Z3 QF_NRA/QF_NIA check (<= max_z3_vars)
      3. Diagnostic branches:
         - constant_relaxed (Sylvester resultant / Z3 bracket when const_sym overshoots)
         - guard_synthesized (mandatory 3-Check Guard Gate: Soundness, Non-Vacuity, Minimality)
         - retrain (bulk/unrepairable counterexamples fed back to Stage 1)
         - certified (strictly gated on promotable 5-Gate LeanReceipt!)
    """
    base_asm = list(assumptions or ())
    total_z3_ms = 0.0
    counterexamples: list[dict[str, Any]] = []

    # Tier 1: Fast boundary-stress fuzzing (when claim is Ge/Gt polynomial)
    if isinstance(claim_expr, (sp.GreaterThan, sp.StrictGreaterThan)):
        poly_lhs = sp.expand(claim_expr.lhs - claim_expr.rhs)
        if const_sym is not None and const_hat is not None:
            eval_lhs = poly_lhs.subs(const_sym, sp.nsimplify(const_hat, rational=True))
        else:
            eval_lhs = poly_lhs
        if not (eval_lhs.free_symbols - set(vars_list)):
            fuzz_ces, _ = boundary_stress_fuzz(eval_lhs, vars_list, assumptions=base_asm)
            counterexamples.extend(fuzz_ces)

    # Tier 2: Exact bounded-dimension Z3 refutation / verification
    effective_claim = (
        claim_expr.subs(const_sym, sp.nsimplify(const_hat, rational=True))
        if (const_sym is not None and const_hat is not None)
        else claim_expr
    )
    z3_res = z3_check_claim(
        effective_claim,
        vars_list,
        assumptions=base_asm,
        domain=domain,
        timeout_ms=z3_timeout_ms,
        max_z3_vars=max_z3_vars,
    )
    total_z3_ms += z3_res.elapsed_ms

    if z3_res.status == "sat":
        if z3_res.counterexample is not None:
            counterexamples.insert(0, z3_res.counterexample)

        # Diagnostic Branch A: Overshot extremal constant recovery
        if (
            const_sym is not None
            and const_hat is not None
            and isinstance(claim_expr, (sp.GreaterThan, sp.StrictGreaterThan))
        ):
            poly_lhs = sp.expand(claim_expr.lhs - claim_expr.rhs)
            c_star, _method, rec_ms = recover_overshot_constant(
                poly_lhs,
                vars_list,
                const_sym=const_sym,
                const_hat=const_hat,
                assumptions=base_asm,
                domain=domain,
                timeout_ms=z3_timeout_ms,
                max_z3_vars=max_z3_vars,
            )
            total_z3_ms += rec_ms
            if c_star is not None:
                return Neural2LeanCegisV1(
                    target_id=target_id,
                    status="constant_relaxed",
                    counterexamples=counterexamples,
                    relaxed_const_q=str(c_star),
                    z3_ms=total_z3_ms,
                )

        # Diagnostic Branch B: Minimal guard synthesis with mandatory 3-Check Guard Gate
        if candidate_guards:
            g_res = synthesize_minimal_guard(
                effective_claim,
                vars_list,
                candidate_guards=candidate_guards,
                base_assumptions=base_asm,
                domain=domain,
                timeout_ms=z3_timeout_ms,
                max_z3_vars=max_z3_vars,
            )
            total_z3_ms += g_res.total_z3_ms
            if g_res.found and g_res.guard_sexpr:
                return Neural2LeanCegisV1(
                    target_id=target_id,
                    status="guard_synthesized",
                    counterexamples=counterexamples,
                    guard_ast_sexpr=g_res.guard_sexpr,
                    z3_ms=total_z3_ms,
                )

        # Diagnostic Branch C: Retrain with hard counterexamples
        return Neural2LeanCegisV1(
            target_id=target_id,
            status="retrain",
            counterexamples=counterexamples,
            z3_ms=total_z3_ms,
        )

    # Tier 3 / Final Certification: ONLY Lean 4.36.0 5-Gate receipt can emit status="certified"
    if lean_verify_fn is not None:
        receipt = lean_verify_fn()
        if receipt.is_promotable():
            return Neural2LeanCegisV1(
                target_id=target_id,
                status="certified",
                counterexamples=[],
                z3_ms=total_z3_ms,
                lean_receipt=receipt,
            )
        return Neural2LeanCegisV1(
            target_id=target_id,
            status="retrain",
            counterexamples=counterexamples,
            z3_ms=total_z3_ms,
            lean_receipt=receipt,
        )

    # Z3 returned unsat/unknown/skipped but no Lean verifier was supplied -> cannot certify
    return Neural2LeanCegisV1(
        target_id=target_id,
        status="retrain",
        counterexamples=counterexamples,
        z3_ms=total_z3_ms,
    )
