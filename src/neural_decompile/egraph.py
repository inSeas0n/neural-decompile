"""Proof-producing e-graph simplification (`egg` Rust binary + `egglog` relational lattices)
and zero-trust Lean 4.36.0 replay emitters (Tier-1 `by grind`, Tier-2 AC-collapsed `calc`).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
from dataclasses import dataclass, field
from functools import reduce
from pathlib import Path
from typing import Any, Literal

import sympy as sp

try:
    from egglog import (
        EGraph,
        Expr,
        StringLike,
        eq,
        function,
        i64,
        i64Like,
        rewrite,
        rule,
        ruleset,
        set_,
    )

    HAS_EGGLOG = True
except ImportError:  # pragma: no cover - optional in lightweight CPU CI
    HAS_EGGLOG = False

from neural_decompile.hpr2_resolver import (
    Hpr2PremiseResolver,
    get_default_hpr2_resolver,
)

_EGG_BIN_NAME = "egg_simplifier.exe" if os.name == "nt" else "egg_simplifier"
_ENV_EGG_BIN = os.environ.get("NEURAL_DECOMPILE_EGG_BIN", "").strip()
DEFAULT_RUST_EGG_BIN = (
    Path(_ENV_EGG_BIN)
    if _ENV_EGG_BIN
    else Path(__file__).resolve().parents[2]
    / "rust"
    / "egg_simplifier"
    / "target"
    / "release"
    / _EGG_BIN_NAME
)

# Soundness-indexed 1-to-1 mapping from e-graph rewrite rule IDs to Lean 4 tactics/lemmas.
# Rules labeled "AC_RING" are pure commutative-ring / AC hops collapsible into one `by grind`.
RULE_TO_LEAN_LEMMA: dict[str, str] = {
    # Pure commutative ring / AC rules (collapsible into `by grind` / `by ring`)
    "add-comm": "AC_RING",
    "add-assoc": "AC_RING",
    "add-assoc-rev": "AC_RING",
    "mul-comm": "AC_RING",
    "mul-assoc": "AC_RING",
    "mul-assoc-rev": "AC_RING",
    "add-zero": "AC_RING",
    "zero-add": "AC_RING",
    "sub-zero": "AC_RING",
    "zero-sub": "AC_RING",
    "sub-self": "AC_RING",
    "mul-zero": "AC_RING",
    "zero-mul": "AC_RING",
    "mul-one": "AC_RING",
    "one-mul": "AC_RING",
    "div-one": "AC_RING",
    "neg-zero": "AC_RING",
    "neg-neg": "AC_RING",
    "sub-to-add-neg": "AC_RING",
    "sub-to-add-neg-rev": "AC_RING",
    "add-neg-self": "AC_RING",
    "sq-neg": "AC_RING",
    "inv-to-div": "AC_RING",
    "inv-to-div-rev": "AC_RING",
    "one-div-mul": "AC_RING",
    "one-div-mul-rev": "AC_RING",
    "abs-neg": "abs_neg",
    "abs-abs": "abs_abs",
    "abs-sq": "sq_abs",
    "distrib-l": "AC_RING",
    "distrib-l-rev": "AC_RING",
    "distrib-sub": "AC_RING",
    "distrib-sub-rev": "AC_RING",
    "factor-l": "AC_RING",
    "factor-sub": "AC_RING",
    "double-add": "AC_RING",
    "double-add-rev": "AC_RING",
    "sq-def": "AC_RING",
    "sq-def-rev": "AC_RING",
    "pow-two": "AC_RING",
    "pow-two-rev": "AC_RING",
    "pow-two-sq": "AC_RING",
    "pow-one": "AC_RING",
    "pow-zero": "AC_RING",
    "sq-add": "AC_RING",
    "sq-add-rev": "AC_RING",
    "sq-sub": "AC_RING",
    "sq-sub-rev": "AC_RING",
    "sq-sub-sq": "AC_RING",
    "sq-sub-sq-rev": "AC_RING",
    "rat-one": "AC_RING",
    "rat-zero": "AC_RING",
    "congruence": "AC_RING",
    # Non-commutative Matrix / Trace / Determinant rules -> exact Mathlib4 v4.36.0 lemmas
    "matmul-assoc": "Matrix.mul_assoc",
    "matmul-assoc-rev": "Matrix.mul_assoc",
    "tr-add": "Matrix.trace_add",
    "tr-add-rev": "Matrix.trace_add",
    "tr-sub": "Matrix.trace_sub",
    "tr-sub-rev": "Matrix.trace_sub",
    "tr-scale": "Matrix.trace_smul",
    "tr-scale-rev": "Matrix.trace_smul",
    "tr-mul-comm": "Matrix.trace_mul_comm",
    "tr-transpose": "Matrix.trace_transpose",
    "trans-trans": "Matrix.transpose_transpose",
    "trans-matmul": "Matrix.transpose_mul",
    "trans-matmul-rev": "Matrix.transpose_mul",
    "det-mul": "Matrix.det_mul",
    "det-mul-rev": "Matrix.det_mul",
    "det-transpose": "Matrix.det_transpose",
    "comm-def": "AC_RING",
    "comm-def-rev": "AC_RING",
    "frob2-def": "AC_RING",
    "frob2-def-rev": "AC_RING",
}

# Soundness-indexed 1-to-1 mapping from directed preorder rules to Mathlib4 v4.36.0 lemmas.
PREORDER_RULE_TO_LEAN_LEMMA: dict[str, str] = {
    "sq-nonneg": "sq_nonneg",
    "abs-nonneg": "abs_nonneg",
    "le-abs-self": "le_abs_self",
    "neg-le-abs": "neg_le_abs",
    "abs-triangle": "abs_add_le",
    "abs-sub-triangle": "abs_sub",
    "young-2ab": "two_mul_le_add_sq",
    "young-neg-2ab": "sq_nonneg",
    "young-ab-half": "two_mul_le_add_sq",
    "weighted-young": "sq_nonneg",
    "weighted-young-half": "sq_nonneg",
    "cauchy-schwarz-2d": "sq_nonneg",
    "cauchy-schwarz-3d": "sq_nonneg",
    "amgm-3-sq": "sq_nonneg",
    "schur-2x2-lower": "sq_nonneg",
    "schur-2x2-psd": "sq_nonneg",
    "schur-2x2-det": "div_le_iff₀",
    "le-add-nonneg-right": "le_add_of_nonneg_right",
    "sub-nonneg-le-self": "sub_le_self",
    "add-mono-left": "add_le_add_left",
    "add-mono-right": "add_le_add_right",
    "sub-mono-left": "sub_le_sub_right",
    "sub-antimono-right": "sub_le_sub_left",
    "neg-antimono": "neg_le_neg",
    "mul-nonneg-left": "mul_le_mul_of_nonneg_left",
    "mul-nonneg-right": "mul_le_mul_of_nonneg_right",
    "div-pos-left": "div_le_div_of_nonneg_right",
    "assumption": "ASSUMPTION",
}


class PreorderProofError(ValueError):
    """Raised when a requested preorder inequality cannot be soundly proved or compiled."""


@dataclass(frozen=True)
class ResolvedRuleLemma:
    """Result of resolving a rewrite/preorder rule to a Mathlib4 lemma name."""

    rule: str
    lean_lemma: str
    source: Literal["static", "hpr2", "fallback_tactic"]
    hpr2_hits: tuple[str, ...] = ()


def resolve_rule_lemma(
    rule_name: str,
    *,
    expr_hint: str | None = None,
    is_preorder: bool = False,
    resolver: Hpr2PremiseResolver | None = None,
    allow_hpr2_fallback: bool = True,
) -> ResolvedRuleLemma:
    """Resolve an e-graph or preorder rule name to a Mathlib4 lemma.

    Lookup order:
      1. Static ``PREORDER_RULE_TO_LEAN_LEMMA`` / ``RULE_TO_LEAN_LEMMA`` table.
      2. Cold zero-RAM ``HPR2`` Mathlib4 premise resolver (when available).
      3. Deterministic tactic fallback (``AC_RING`` or ``nlinarith``).
    """
    head = rule_name.split(":", 1)[0] if is_preorder else rule_name
    table = PREORDER_RULE_TO_LEAN_LEMMA if is_preorder else RULE_TO_LEAN_LEMMA
    static_hit = table.get(head)
    if static_hit is not None:
        return ResolvedRuleLemma(rule=rule_name, lean_lemma=static_hit, source="static")

    if allow_hpr2_fallback:
        res = resolver if resolver is not None else get_default_hpr2_resolver()
        if res.is_available():
            hits = res.resolve_rule(rule_name, expr_hint=expr_hint, top_k=3)
            if hits:
                return ResolvedRuleLemma(
                    rule=rule_name,
                    lean_lemma=hits[0].qualname,
                    source="hpr2",
                    hpr2_hits=tuple(h.qualname for h in hits),
                )

    fallback = "nlinarith" if is_preorder else "AC_RING"
    return ResolvedRuleLemma(rule=rule_name, lean_lemma=fallback, source="fallback_tactic")


@dataclass(frozen=True)
class EGraphRewriteStep:
    """One proof-producing rewrite hop from an external e-graph explanation."""

    rule: str
    direction: Literal["fwd", "rev"]
    term: str
    lean_lemma: str = "AC_RING"


@dataclass(frozen=True)
class InequalityStep:
    """One directed equational (`=`) or inequality (`<=`) hop in a preorder proof trace."""

    relation: Literal["=", "<="]
    rule: str
    direction: Literal["fwd", "rev"]
    lhs: str
    rhs: str
    lean_lemma: str
    lemma_source: Literal["static", "hpr2", "fallback_tactic"] = "static"
    side_conditions: tuple[str, ...] = ()


@dataclass
class PreorderProof:
    """Structured preorder saturation proof trace + compiled Lean 4.36.0 `calc` certificate."""

    lhs_expr: str
    rhs_expr: str
    proved: bool
    reason: str
    saturated: bool
    egraph_nodes: int
    egraph_classes: int
    preorder_edges: int
    nonneg_vars: tuple[str, ...] = ()
    pos_vars: tuple[str, ...] = ()
    assumptions: tuple[str, ...] = ()
    side_conditions: list[str] = field(default_factory=list)
    raw_steps: list[InequalityStep] = field(default_factory=list)
    collapsed_steps: list[InequalityStep] = field(default_factory=list)
    lean_calc_block: str = ""
    lean_theorem_code: str = ""
    resolved_via_hpr2: dict[str, str] = field(default_factory=dict)


@dataclass
class EGraphSimplificationResult:
    """Output of untrusted external e-graph minimization + Lean 4 replay emission."""

    raw_expr: str
    simplified_expr: str
    engine: Literal["rust_egg", "egglog"]
    raw_cost: int
    simplified_cost: int
    saturated: bool
    egraph_nodes: int
    egraph_classes: int
    steps: list[EGraphRewriteStep] = field(default_factory=list)
    ac_collapsed_steps: list[EGraphRewriteStep] = field(default_factory=list)
    lean_tactic_tier: Literal["tier1_grind", "tier2_calc"] = "tier1_grind"
    lean_proof_block: str = ""
    side_conditions: list[str] = field(default_factory=list)
    flat_explanation: str = ""
    resolved_via_hpr2: dict[str, str] = field(default_factory=dict)


def _tokenize_sexpr(sexpr: str) -> list[str]:
    return sexpr.replace("(", " ( ").replace(")", " ) ").split()


def parse_sexpr(sexpr: str) -> Any:
    """Parse an S-expression string into nested Python lists/atoms."""
    tokens = _tokenize_sexpr(sexpr)
    if not tokens:
        raise ValueError("Empty S-expression")

    pos = 0

    def _parse() -> Any:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError(f"Unexpected EOF in S-expression: {sexpr}")
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            lst: list[Any] = []
            while pos < len(tokens) and tokens[pos] != ")":
                lst.append(_parse())
            if pos >= len(tokens):
                raise ValueError(f"Unclosed '(' in S-expression: {sexpr}")
            pos += 1
            return lst
        if tok == ")":
            raise ValueError(f"Unexpected ')' in S-expression: {sexpr}")
        return tok

    ast = _parse()
    if pos != len(tokens):
        raise ValueError(f"Trailing tokens in S-expression: {tokens[pos:]}")
    return ast


def sympy_to_sexpr(expr: sp.Expr) -> str:
    """Convert an algebraic SymPy expression into binary `MathLang` S-expression syntax."""
    if isinstance(expr, sp.Integer):
        val = int(expr)
        return f"(neg {-val})" if val < 0 else str(val)
    if isinstance(expr, sp.Rational):
        p, q = int(expr.p), int(expr.q)
        if q == 1:
            return f"(neg {-p})" if p < 0 else str(p)
        p_s = f"(neg {-p})" if p < 0 else str(p)
        return f"(rat {p_s} {q})"
    if isinstance(expr, sp.Symbol):
        return expr.name
    if isinstance(expr, sp.Add):
        acc = sympy_to_sexpr(expr.args[0])
        for arg in expr.args[1:]:
            acc = f"(+ {acc} {sympy_to_sexpr(arg)})"
        return acc
    if isinstance(expr, sp.Mul):
        # Detect unary negation (-1 * x)
        if expr.args[0] == sp.Integer(-1) and len(expr.args) == 2:
            return f"(neg {sympy_to_sexpr(expr.args[1])})"
        acc = sympy_to_sexpr(expr.args[0])
        for arg in expr.args[1:]:
            acc = f"(* {acc} {sympy_to_sexpr(arg)})"
        return acc
    if isinstance(expr, sp.Pow):
        base, exp = expr.args
        if exp == sp.Integer(2):
            return f"(sq {sympy_to_sexpr(base)})"
        if isinstance(exp, sp.Integer) and int(exp) < 0:
            denom = sympy_to_sexpr(base ** (-int(exp)))
            return f"(/ 1 {denom})"
        return f"(pow {sympy_to_sexpr(base)} {sympy_to_sexpr(exp)})"
    raise TypeError(f"Unsupported SymPy expression for sexpr conversion: {expr}")


def binarize_sexpr(sexpr: str) -> str:
    """Fold n-ary `+`, `*`, `matmul` left-associatively into strict binary `MathLang` S-exprs."""
    ast = parse_sexpr(sexpr)

    def _conv(node: Any) -> str:
        if isinstance(node, str):
            # Convert negative integer literal tokens `-k` into `(neg k)` for MathLang
            if node.startswith("-") and len(node) > 1 and node[1:].isdigit():
                return f"(neg {node[1:]})"
            return node
        op = node[0]
        args = [_conv(a) for a in node[1:]]
        if op in {"+", "*", "matmul"} and len(args) > 2:
            return reduce(lambda a, b: f"({op} {a} {b})", args)
        if op in {"+", "*"} and len(args) == 1:
            return args[0]
        if not args:
            return f"({op})"
        return f"({op} {' '.join(args)})"

    return _conv(ast)


def sexpr_to_sympy(sexpr: str) -> sp.Expr:
    """Convert a scalar `MathLang` S-expression (binary or n-ary) back to a SymPy expression."""
    ast = parse_sexpr(sexpr)

    def _conv(node: Any) -> sp.Expr:
        if isinstance(node, str):
            try:
                return sp.Integer(int(node))
            except ValueError:
                return sp.Symbol(node)
        op = node[0]
        args = [_conv(a) for a in node[1:]]
        if op == "+":
            return reduce(lambda a, b: a + b, args)
        if op == "-":
            if len(args) == 1:
                return -args[0]
            return reduce(lambda a, b: a - b, args)
        if op == "*":
            return reduce(lambda a, b: a * b, args)
        if op == "/":
            return reduce(lambda a, b: a / b, args)
        if op == "rat":
            return sp.Rational(int(args[0]), int(args[1]))
        if op == "neg":
            return -args[0]
        if op == "inv":
            return sp.Integer(1) / args[0]
        if op == "abs":
            return sp.Abs(args[0])
        if op == "sq":
            return args[0] ** 2
        if op == "pow":
            return args[0] ** args[1]
        return sp.Function(op)(*args)

    return _conv(ast)


def sexpr_to_lean(sexpr: str, domain: Literal["Int", "Real"] = "Int") -> str:
    """Render a `MathLang` S-expression (binary or n-ary) into Lean 4 syntax."""
    ast = parse_sexpr(sexpr)

    def _conv(node: Any) -> str:
        if isinstance(node, str):
            return node
        op = node[0]
        args = [_conv(a) for a in node[1:]]
        if op in {"+", "-", "*"}:
            if op == "-" and len(args) == 1:
                return f"(-{args[0]})"
            return reduce(lambda a, b: f"({a} {op} {b})", args)
        if op == "/":
            return reduce(lambda a, b: f"({a} / {b})", args)
        if op == "rat":
            if domain == "Real":
                return f"(({args[0]} : ℝ) / ({args[1]} : ℝ))"
            return f"({args[0]} / {args[1]})"
        if op == "neg":
            return f"(-{args[0]})"
        if op == "inv":
            if domain == "Real":
                return f"((1 : ℝ) / ({args[0]}))"
            return f"(1 / {args[0]})"
        if op == "abs":
            return f"(|{args[0]}|)"
        if op == "sq":
            return f"(({args[0]}) ^ 2)"
        if op == "pow":
            return f"(({args[0]}) ^ {args[1]})"
        if op == "le":
            return f"({args[0]} ≤ {args[1]})"
        if op == "matmul":
            return reduce(lambda a, b: f"({a} * {b})", args)
        if op == "tr":
            return f"(Matrix.trace {args[0]})"
        if op == "det":
            return f"(Matrix.det {args[0]})"
        if op == "trans":
            return f"(Matrix.transpose {args[0]})"
        if op == "comm":
            return f"({args[0]} * {args[1]} - {args[1]} * {args[0]})"
        if op == "frob2":
            return f"(Matrix.trace (Matrix.transpose {args[0]} * {args[0]}))"
        raise ValueError(f"Unknown MathLang op for Lean emission: {op}")

    return _conv(ast)


def collapse_ac_steps(steps: list[EGraphRewriteStep]) -> list[EGraphRewriteStep]:
    """Collapse consecutive pure AC/ring/distributive hops into single `by grind` hops.

    Eliminates e-graph AC proof bloat (10x-50x proof-term compression) while keeping
    every non-commutative matrix/trace lemma hop explicit for deterministic `calc` replay.
    """
    collapsed: list[EGraphRewriteStep] = []
    pending_ac_term: str | None = None
    for step in steps:
        lemma = RULE_TO_LEAN_LEMMA.get(step.rule, "AC_RING")
        if lemma == "AC_RING":
            pending_ac_term = step.term
        else:
            if pending_ac_term is not None:
                collapsed.append(
                    EGraphRewriteStep(
                        rule="ac-ring-collapse",
                        direction="fwd",
                        term=pending_ac_term,
                        lean_lemma="AC_RING",
                    )
                )
                pending_ac_term = None
            collapsed.append(
                EGraphRewriteStep(
                    rule=step.rule,
                    direction=step.direction,
                    term=step.term,
                    lean_lemma=lemma,
                )
            )
    if pending_ac_term is not None:
        collapsed.append(
            EGraphRewriteStep(
                rule="ac-ring-collapse",
                direction="fwd",
                term=pending_ac_term,
                lean_lemma="AC_RING",
            )
        )
    return collapsed


def _emit_lean_proof_from_steps(
    raw_sexpr: str,
    simplified_sexpr: str,
    collapsed_steps: list[EGraphRewriteStep],
    domain: Literal["Int", "Real"] = "Int",
) -> tuple[Literal["tier1_grind", "tier2_calc"], str]:
    """Emit either Tier-1 `by grind` or Tier-2 AC-collapsed `calc` proof block."""
    raw_lean = sexpr_to_lean(raw_sexpr, domain=domain)
    min_lean = sexpr_to_lean(simplified_sexpr, domain=domain)

    non_ac = [s for s in collapsed_steps if s.lean_lemma != "AC_RING"]
    if not non_ac:
        tactic = "grind" if domain == "Int" else "ring"
        return "tier1_grind", f"have h_eq : {raw_lean} = {min_lean} := by {tactic}"

    lines = [f"have h_eq : {raw_lean} = {min_lean} := by", "  calc"]
    lines.append(f"    {raw_lean}")
    for step in collapsed_steps:
        step_lean = sexpr_to_lean(step.term, domain=domain)
        if step.lean_lemma == "AC_RING":
            tactic = "grind" if domain == "Int" else "ring"
            lines.append(f"      _ = {step_lean} := by {tactic}")
        else:
            arrow = "← " if step.direction == "rev" else ""
            tactic_chain = (
                f"first | rw [{arrow}{step.lean_lemma}] "
                f"| simp only [{step.lean_lemma}] | grind [{step.lean_lemma}]"
            )
            lines.append(f"      _ = {step_lean} := by {tactic_chain}")
    if not collapsed_steps or collapsed_steps[-1].term != simplified_sexpr:
        tactic = "grind" if domain == "Int" else "ring"
        lines.append(f"      _ = {min_lean} := by {tactic}")
    return "tier2_calc", "\n".join(lines)


def simplify_with_rust_egg(
    sexpr: str,
    node_limit: int = 2_000,
    iter_limit: int = 12,
    time_limit_secs: float = 2.0,
    rules: tuple[str, ...] = ("ring", "matrix_trace"),
    domain: Literal["Int", "Real"] = "Int",
    binary_path: Path | None = None,
    hpr2_resolver: Hpr2PremiseResolver | None = None,
    allow_hpr2_fallback: bool = True,
) -> EGraphSimplificationResult:
    """Run the compiled local Rust `egg_simplifier.exe` binary (untrusted AST minimizer)."""
    exe = Path(binary_path) if binary_path else DEFAULT_RUST_EGG_BIN
    if not exe.exists():
        raise FileNotFoundError(
            f"Compiled Rust egg_simplifier binary not found at {exe}; run `cargo build --release`."
        )
    binary_sexpr = binarize_sexpr(sexpr)
    payload = json.dumps(
        {
            "expr": binary_sexpr,
            "node_limit": min(node_limit, 5_000),
            "iter_limit": min(iter_limit, 20),
            "time_limit_secs": time_limit_secs,
            "rules": list(rules),
        }
    )
    proc = subprocess.run(
        [str(exe)],
        input=payload,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=max(10.0, time_limit_secs + 5.0),
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"egg_simplifier failed (rc={proc.returncode}): {proc.stderr.strip()}")
    data = json.loads(proc.stdout)
    resolved_via_hpr2: dict[str, str] = {}
    steps: list[EGraphRewriteStep] = []
    for s in data.get("steps", []):
        res = resolve_rule_lemma(
            s["rule"],
            expr_hint=s["term"],
            is_preorder=False,
            resolver=hpr2_resolver,
            allow_hpr2_fallback=allow_hpr2_fallback,
        )
        if res.source == "hpr2":
            resolved_via_hpr2[s["rule"]] = res.lean_lemma
        steps.append(
            EGraphRewriteStep(
                rule=s["rule"],
                direction="rev" if s["direction"] == "rev" else "fwd",
                term=s["term"],
                lean_lemma=res.lean_lemma,
            )
        )
    collapsed = collapse_ac_steps(steps)
    tier, proof_block = _emit_lean_proof_from_steps(
        data["input_expr"], data["best_expr"], collapsed, domain=domain
    )
    return EGraphSimplificationResult(
        raw_expr=data["input_expr"],
        simplified_expr=data["best_expr"],
        engine="rust_egg",
        raw_cost=int(data["input_cost"]),
        simplified_cost=int(data["best_cost"]),
        saturated=bool(data["saturated"]),
        egraph_nodes=int(data["egraph_nodes"]),
        egraph_classes=int(data["egraph_classes"]),
        steps=steps,
        ac_collapsed_steps=collapsed,
        lean_tactic_tier=tier,
        lean_proof_block=proof_block,
        flat_explanation=str(data.get("flat_explanation", "")),
        resolved_via_hpr2=resolved_via_hpr2,
    )


# --- Egglog relational lattice simplifier (guards division/cancellation by NonZero/NonNeg) ---
if HAS_EGGLOG:

    class Alg(Expr):
        """Algebraic expression sort inside `egglog` with relational domain-lattice guards."""

        def __init__(self, value: i64Like) -> None: ...

        @classmethod
        def var(cls, name: StringLike) -> Alg: ...  # ty: ignore[invalid-implicit-return-in-function-with-stub-body]

        def __add__(self, other: Alg) -> Alg: ...  # ty: ignore[invalid-implicit-return-in-function-with-stub-body]

        def __sub__(self, other: Alg) -> Alg: ...  # ty: ignore[invalid-implicit-return-in-function-with-stub-body]

        def __mul__(self, other: Alg) -> Alg: ...  # ty: ignore[invalid-implicit-return-in-function-with-stub-body]

        def __truediv__(self, other: Alg) -> Alg: ...  # ty: ignore[invalid-implicit-return-in-function-with-stub-body]

    @function
    def is_nonzero(x: Alg) -> i64: ...  # ty: ignore[invalid-implicit-return-in-function-with-stub-body]

    @function
    def is_nonneg(x: Alg) -> i64: ...  # ty: ignore[invalid-implicit-return-in-function-with-stub-body]

    @ruleset
    def _egglog_ring_and_lattice(a: Alg, b: Alg, c: Alg) -> Any:
        # Unconditional ring simplifications
        yield rewrite(a + Alg(0)).to(a)
        yield rewrite(Alg(0) + a).to(a)
        yield rewrite(a - Alg(0)).to(a)
        yield rewrite(a - a).to(Alg(0))
        yield rewrite(a * Alg(1)).to(a)
        yield rewrite(Alg(1) * a).to(a)
        yield rewrite(a * Alg(0)).to(Alg(0))
        yield rewrite(Alg(0) * a).to(Alg(0))
        yield rewrite(a * b + a * c).to(a * (b + c))
        yield rewrite(b * a + c * a).to((b + c) * a)
        # Lattice propagation over EXISTING product e-nodes only (prevents Datalog term explosion!)
        yield rule(eq(c).to(a * b), is_nonzero(a) == i64(1), is_nonzero(b) == i64(1)).then(
            set_(is_nonzero(c)).to(i64(1))
        )
        # Guarded division cancellation: ONLY fires when `is_nonzero(b) == 1`!
        yield rewrite((a * b) / b).to(a, is_nonzero(b) == i64(1))
        yield rewrite(b / b).to(Alg(1), is_nonzero(b) == i64(1))

    def _sexpr_to_egglog(node: Any) -> Alg:
        if isinstance(node, str):
            try:
                return Alg(int(node))
            except ValueError:
                return Alg.var(node)
        op = node[0]
        args = [_sexpr_to_egglog(a) for a in node[1:]]
        if op == "+":
            return reduce(lambda a, b: a + b, args)
        if op == "-":
            return reduce(lambda a, b: a - b, args)
        if op == "*":
            return reduce(lambda a, b: a * b, args)
        if op == "/":
            return reduce(lambda a, b: a / b, args)
        if op == "sq":
            return args[0] * args[0]
        raise ValueError(f"Unsupported op for egglog relational simplifier: {op}")


def _egglog_str_to_sexpr(egg_repr: str) -> str:
    """Convert `egglog`'s extracted Pythonic `Alg(...)` repr into canonical S-expr."""
    # Parse via Python AST cleanly for `Alg(k)`, `Alg.var("x")`, `+`, `-`, `*`, `/`
    import ast as py_ast

    tree = py_ast.parse(egg_repr, mode="eval").body

    def _walk(node: py_ast.AST) -> str:
        if isinstance(node, py_ast.Call):
            if isinstance(node.func, py_ast.Name) and node.func.id == "Alg":
                arg = node.args[0]
                if isinstance(arg, py_ast.Constant) and isinstance(arg.value, int):
                    return str(arg.value)
            if (
                isinstance(node.func, py_ast.Attribute)
                and node.func.attr == "var"
                and isinstance(node.args[0], py_ast.Constant)
            ):
                return str(node.args[0].value)
        if isinstance(node, py_ast.BinOp):
            left = _walk(node.left)
            right = _walk(node.right)
            op_map = {
                py_ast.Add: "+",
                py_ast.Sub: "-",
                py_ast.Mult: "*",
                py_ast.Div: "/",
            }
            op_sym = op_map.get(type(node.op))
            if op_sym:
                return f"({op_sym} {left} {right})"
        raise ValueError(f"Unrecognized egglog extracted node: {py_ast.dump(node)}")

    return _walk(tree)


def simplify_with_egglog(
    sexpr: str,
    nonzero_vars: tuple[str, ...] = (),
    nonneg_vars: tuple[str, ...] = (),
    domain: Literal["Int", "Real"] = "Real",
    max_iters: int = 12,
) -> EGraphSimplificationResult:
    """Run `egglog` relational lattice simplification guarding division rewrites by NonZero."""
    if not HAS_EGGLOG:
        raise ImportError("egglog is required for simplify_with_egglog")
    ast = parse_sexpr(sexpr)
    eg = EGraph()
    for v in nonzero_vars:
        eg.register(set_(is_nonzero(Alg.var(v))).to(i64(1)))
    for v in nonneg_vars:
        eg.register(set_(is_nonneg(Alg.var(v))).to(i64(1)))
    expr_ref = eg.let("target", _sexpr_to_egglog(ast))
    eg.run(_egglog_ring_and_lattice * max_iters)
    extracted = eg.extract(expr_ref)
    simplified_sexpr = _egglog_str_to_sexpr(str(extracted))

    side_conds = [f"({v} ≠ 0)" for v in nonzero_vars] + [f"(0 ≤ {v})" for v in nonneg_vars]
    raw_lean = sexpr_to_lean(sexpr, domain=domain)
    min_lean = sexpr_to_lean(simplified_sexpr, domain=domain)
    if nonzero_vars and "/" in sexpr:
        nz_hyps = ", ".join(f"h_{v}_ne" for v in nonzero_vars)
        proof_block = f"have h_eq : {raw_lean} = {min_lean} := by field_simp [{nz_hyps}]; ring"
    else:
        tactic = "grind" if domain == "Int" else "ring"
        proof_block = f"have h_eq : {raw_lean} = {min_lean} := by {tactic}"

    return EGraphSimplificationResult(
        raw_expr=sexpr,
        simplified_expr=simplified_sexpr,
        engine="egglog",
        raw_cost=len(_tokenize_sexpr(sexpr)),
        simplified_cost=len(_tokenize_sexpr(simplified_sexpr)),
        saturated=True,
        egraph_nodes=0,
        egraph_classes=0,
        lean_tactic_tier="tier1_grind",
        lean_proof_block=proof_block,
        side_conditions=side_conds,
    )


def simplify_and_emit_lean_eq(
    raw_sexpr: str,
    domain: Literal["Int", "Real"] = "Int",
    nonzero_vars: tuple[str, ...] = (),
    prefer_engine: Literal["rust_egg", "egglog"] = "rust_egg",
    rules: tuple[str, ...] = ("ring", "matrix_trace"),
    hpr2_resolver: Hpr2PremiseResolver | None = None,
) -> EGraphSimplificationResult:
    """High-level Stage 3 entrypoint: simplify AST externally and emit zero-trust Lean 4 proof."""
    if prefer_engine == "egglog" or (nonzero_vars and "/" in raw_sexpr):
        return simplify_with_egglog(raw_sexpr, nonzero_vars=nonzero_vars, domain=domain)
    return simplify_with_rust_egg(
        raw_sexpr, rules=rules, domain=domain, hpr2_resolver=hpr2_resolver
    )


# ---------------------------------------------------------------------------
# Preorder / Inequality E-Graph Saturation & Verified Lean 4.36.0 `calc` Compiler
# ---------------------------------------------------------------------------

_SEXPR_OPERATORS = frozenset(
    {
        "+",
        "-",
        "*",
        "/",
        "rat",
        "neg",
        "inv",
        "abs",
        "pow",
        "sq",
        "le",
        "matmul",
        "tr",
        "det",
        "trans",
        "comm",
        "frob2",
    }
)
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


def _collect_sexpr_vars(sexpr: str) -> set[str]:
    ast = parse_sexpr(sexpr)
    found: set[str] = set()

    def _walk(node: Any) -> None:
        if isinstance(node, str):
            if node not in _SEXPR_OPERATORS and _IDENT_RE.match(node):
                found.add(node)
            return
        for child in node[1:]:
            _walk(child)

    _walk(ast)
    return found


def _ast_to_lean_real(node: Any) -> str:
    if isinstance(node, str):
        return node
    op = node[0]
    args = [_ast_to_lean_real(a) for a in node[1:]]
    if op in {"+", "-", "*"}:
        if op == "-" and len(args) == 1:
            return f"(-{args[0]})"
        return reduce(lambda a, b: f"({a} {op} {b})", args)
    if op == "/":
        return reduce(lambda a, b: f"({a} / {b})", args)
    if op == "rat":
        return f"(({args[0]} : ℝ) / ({args[1]} : ℝ))"
    if op == "neg":
        return f"(-{args[0]})"
    if op == "inv":
        return f"((1 : ℝ) / ({args[0]}))"
    if op == "abs":
        return f"(|{args[0]}|)"
    if op == "sq":
        return f"(({args[0]}) ^ 2)"
    if op == "pow":
        return f"(({args[0]}) ^ {args[1]})"
    if op == "le":
        return f"({args[0]} ≤ {args[1]})"
    raise ValueError(f"Unsupported AST op in preorder Lean emitter: {op}")


def _collapse_preorder_steps(steps: list[InequalityStep]) -> list[InequalityStep]:
    """Collapse consecutive pure AC/ring `=` hops while preserving every `<=` step."""
    collapsed: list[InequalityStep] = []
    eq_start_lhs: str | None = None
    eq_last_rhs: str | None = None

    def _flush_eq() -> None:
        nonlocal eq_start_lhs, eq_last_rhs
        if eq_start_lhs is not None and eq_last_rhs is not None and eq_start_lhs != eq_last_rhs:
            collapsed.append(
                InequalityStep(
                    relation="=",
                    rule="ac-ring-collapse",
                    direction="fwd",
                    lhs=eq_start_lhs,
                    rhs=eq_last_rhs,
                    lean_lemma="AC_RING",
                    lemma_source="static",
                )
            )
        eq_start_lhs = None
        eq_last_rhs = None

    for step in steps:
        if step.relation == "=" and step.lean_lemma == "AC_RING":
            if eq_start_lhs is None:
                eq_start_lhs = step.lhs
            eq_last_rhs = step.rhs
        else:
            _flush_eq()
            collapsed.append(step)
    _flush_eq()
    return collapsed


def _emit_preorder_le_tactic(
    rule: str,
    lhs_ast: Any,
    rhs_ast: Any,
    asm_index: dict[tuple[str, str], str],
    resolved_lemma: str,
) -> str:
    """Recursively compile one directed preorder `<=` step into a Lean 4.36.0 tactic."""
    if ":" in rule:
        outer, inner = rule.split(":", 1)
        if (
            outer == "add-mono-left"
            and isinstance(lhs_ast, list)
            and isinstance(rhs_ast, list)
            and lhs_ast[0] == "+"
            and rhs_ast[0] == "+"
        ):
            inner_tac = _emit_preorder_le_tactic(
                inner, lhs_ast[1], rhs_ast[1], asm_index, resolved_lemma
            )
            return f"apply add_le_add_left; {inner_tac}"
        if (
            outer == "add-mono-right"
            and isinstance(lhs_ast, list)
            and isinstance(rhs_ast, list)
            and lhs_ast[0] == "+"
            and rhs_ast[0] == "+"
        ):
            inner_tac = _emit_preorder_le_tactic(
                inner, lhs_ast[2], rhs_ast[2], asm_index, resolved_lemma
            )
            return f"apply add_le_add_right; {inner_tac}"
        if (
            outer == "sub-mono-left"
            and isinstance(lhs_ast, list)
            and isinstance(rhs_ast, list)
            and lhs_ast[0] == "-"
            and rhs_ast[0] == "-"
        ):
            inner_tac = _emit_preorder_le_tactic(
                inner, lhs_ast[1], rhs_ast[1], asm_index, resolved_lemma
            )
            return f"apply sub_le_sub_right; {inner_tac}"
        if (
            outer == "sub-antimono-right"
            and isinstance(lhs_ast, list)
            and isinstance(rhs_ast, list)
            and lhs_ast[0] == "-"
            and rhs_ast[0] == "-"
        ):
            # a - v <= a - u reduces to u <= v
            inner_tac = _emit_preorder_le_tactic(
                inner, rhs_ast[2], lhs_ast[2], asm_index, resolved_lemma
            )
            return f"apply sub_le_sub_left; {inner_tac}"
        if (
            outer == "neg-antimono"
            and isinstance(lhs_ast, list)
            and isinstance(rhs_ast, list)
            and lhs_ast[0] == "neg"
            and rhs_ast[0] == "neg"
        ):
            inner_tac = _emit_preorder_le_tactic(
                inner, rhs_ast[1], lhs_ast[1], asm_index, resolved_lemma
            )
            return f"apply neg_le_neg; {inner_tac}"
        if (
            outer == "mul-nonneg-left"
            and isinstance(lhs_ast, list)
            and isinstance(rhs_ast, list)
            and lhs_ast[0] == "*"
            and rhs_ast[0] == "*"
        ):
            inner_tac = _emit_preorder_le_tactic(
                inner, lhs_ast[2], rhs_ast[2], asm_index, resolved_lemma
            )
            return f"refine mul_le_mul_of_nonneg_left (by {inner_tac}) (by positivity)"
        if (
            outer == "mul-nonneg-right"
            and isinstance(lhs_ast, list)
            and isinstance(rhs_ast, list)
            and lhs_ast[0] == "*"
            and rhs_ast[0] == "*"
        ):
            inner_tac = _emit_preorder_le_tactic(
                inner, lhs_ast[1], rhs_ast[1], asm_index, resolved_lemma
            )
            return f"refine mul_le_mul_of_nonneg_right (by {inner_tac}) (by positivity)"
        if (
            outer == "div-pos-left"
            and isinstance(lhs_ast, list)
            and isinstance(rhs_ast, list)
            and lhs_ast[0] == "/"
            and rhs_ast[0] == "/"
        ):
            inner_tac = _emit_preorder_le_tactic(
                inner, lhs_ast[1], rhs_ast[1], asm_index, resolved_lemma
            )
            return f"refine div_le_div_of_nonneg_right (by {inner_tac}) (by positivity)"

    if rule == "sq-nonneg":
        return "positivity"
    if rule == "abs-nonneg":
        return "exact abs_nonneg _"
    if rule == "le-abs-self":
        return "exact le_abs_self _"
    if rule == "neg-le-abs":
        return "exact neg_le_abs _"
    if rule == "abs-triangle":
        return "exact abs_add_le _ _"
    if rule == "abs-sub-triangle":
        return "exact abs_sub _ _"
    if rule == "young-2ab":
        if (
            isinstance(lhs_ast, list)
            and lhs_ast[0] == "*"
            and isinstance(lhs_ast[2], list)
            and lhs_ast[2][0] == "*"
        ):
            a_l = _ast_to_lean_real(lhs_ast[2][1])
            b_l = _ast_to_lean_real(lhs_ast[2][2])
            return f"linarith [two_mul_le_add_sq ({a_l}) ({b_l})]"
        return "nlinarith"
    if rule == "young-neg-2ab":
        if (
            isinstance(lhs_ast, list)
            and lhs_ast[0] == "neg"
            and isinstance(lhs_ast[1], list)
            and lhs_ast[1][0] == "*"
            and isinstance(lhs_ast[1][2], list)
            and lhs_ast[1][2][0] == "*"
        ):
            a_l = _ast_to_lean_real(lhs_ast[1][2][1])
            b_l = _ast_to_lean_real(lhs_ast[1][2][2])
            return f"nlinarith [sq_nonneg (({a_l}) + ({b_l}))]"
        return "nlinarith"
    if rule == "young-ab-half":
        if isinstance(lhs_ast, list) and lhs_ast[0] == "*":
            a_l = _ast_to_lean_real(lhs_ast[1])
            b_l = _ast_to_lean_real(lhs_ast[2])
            return f"linarith [two_mul_le_add_sq ({a_l}) ({b_l})]"
        return "nlinarith"
    if rule in {"weighted-young", "weighted-young-half"}:
        if (
            isinstance(rhs_ast, list)
            and rhs_ast[0] == "+"
            and isinstance(rhs_ast[1], list)
            and rhs_ast[1][0] == "*"
        ):
            if rule == "weighted-young":
                eps_l = _ast_to_lean_real(rhs_ast[1][1])
                a_l = _ast_to_lean_real(lhs_ast[2][1])
                b_l = _ast_to_lean_real(lhs_ast[2][2])
            else:
                eps_l = _ast_to_lean_real(rhs_ast[1][1][1])
                a_l = _ast_to_lean_real(lhs_ast[1])
                b_l = _ast_to_lean_real(lhs_ast[2])
            return (
                f"have h_sq := sq_nonneg (({eps_l}) * ({a_l}) - ({b_l})); "
                f"field_simp; nlinarith"
            )
        return "field_simp; nlinarith"
    if rule == "cauchy-schwarz-2d":
        if (
            isinstance(lhs_ast, list)
            and lhs_ast[0] == "sq"
            and isinstance(lhs_ast[1], list)
            and lhs_ast[1][0] == "+"
        ):
            ac, bd = lhs_ast[1][1], lhs_ast[1][2]
            a_l, c_l = _ast_to_lean_real(ac[1]), _ast_to_lean_real(ac[2])
            b_l, d_l = _ast_to_lean_real(bd[1]), _ast_to_lean_real(bd[2])
            return f"nlinarith [sq_nonneg (({a_l}) * ({d_l}) - ({b_l}) * ({c_l}))]"
        return "nlinarith"
    if rule == "cauchy-schwarz-3d":
        if (
            isinstance(lhs_ast, list)
            and lhs_ast[0] == "sq"
            and isinstance(lhs_ast[1], list)
            and lhs_ast[1][0] == "+"
        ):
            ad_be, cf = lhs_ast[1][1], lhs_ast[1][2]
            ad, be = ad_be[1], ad_be[2]
            a_l, d_l = _ast_to_lean_real(ad[1]), _ast_to_lean_real(ad[2])
            b_l, e_l = _ast_to_lean_real(be[1]), _ast_to_lean_real(be[2])
            c_l, f_l = _ast_to_lean_real(cf[1]), _ast_to_lean_real(cf[2])
            return (
                f"nlinarith ["
                f"sq_nonneg (({a_l}) * ({e_l}) - ({b_l}) * ({d_l})), "
                f"sq_nonneg (({a_l}) * ({f_l}) - ({c_l}) * ({d_l})), "
                f"sq_nonneg (({b_l}) * ({f_l}) - ({c_l}) * ({e_l}))]"
            )
        return "nlinarith"
    if rule == "amgm-3-sq":
        if isinstance(rhs_ast, list) and rhs_ast[0] == "+":
            a_l = _ast_to_lean_real(rhs_ast[1][1][1])
            b_l = _ast_to_lean_real(rhs_ast[1][2][1])
            c_l = _ast_to_lean_real(rhs_ast[2][1])
            return (
                f"nlinarith ["
                f"sq_nonneg (({a_l}) - ({b_l})), "
                f"sq_nonneg (({b_l}) - ({c_l})), "
                f"sq_nonneg (({c_l}) - ({a_l}))]"
            )
        return "nlinarith"
    if rule == "schur-2x2-lower":
        if isinstance(rhs_ast, list) and rhs_ast[0] == "+":
            a_l = _ast_to_lean_real(rhs_ast[1][1][1])
            x_l = _ast_to_lean_real(rhs_ast[1][1][2][1])
            b_l = _ast_to_lean_real(rhs_ast[1][2][2][1])
            y_l = _ast_to_lean_real(rhs_ast[2][2][1])
            return (
                f"have h_sq := sq_nonneg (({a_l}) * ({x_l}) + ({b_l}) * ({y_l})); "
                f"field_simp; nlinarith"
            )
        return "field_simp; nlinarith"
    if rule == "schur-2x2-psd":
        if isinstance(rhs_ast, list) and rhs_ast[0] == "+":
            a_l = _ast_to_lean_real(rhs_ast[1][1][1])
            x_l = _ast_to_lean_real(rhs_ast[1][1][2][1])
            b_l = _ast_to_lean_real(rhs_ast[1][2][2][1])
            y_l = _ast_to_lean_real(rhs_ast[2][2][1])
            return (
                f"apply NeuralDecompile.nonneg_of_mul_nonneg_left (m := ({a_l})) (by positivity); "
                f"nlinarith [sq_nonneg (({a_l}) * ({x_l}) + ({b_l}) * ({y_l})), sq_nonneg ({y_l})]"
            )
        return "nlinarith"
    if rule == "schur-2x2-det":
        return "rw [div_le_iff₀ (by positivity)]; linarith"
    if rule == "le-add-nonneg-right":
        return "exact le_add_of_nonneg_right (by positivity)"
    if rule == "sub-nonneg-le-self":
        return "exact sub_le_self _ (by positivity)"
    if rule == "assumption":
        lhs_l = _ast_to_lean_real(lhs_ast)
        rhs_l = _ast_to_lean_real(rhs_ast)
        h_name = asm_index.get((lhs_l, rhs_l))
        if h_name is not None:
            return f"exact {h_name}"
        return "linarith"
    if resolved_lemma and resolved_lemma not in {"AC_RING", "nlinarith", "ASSUMPTION"}:
        return f"first | exact {resolved_lemma} _ _ | nlinarith [{resolved_lemma}] | nlinarith"
    return "nlinarith"


def _emit_preorder_eq_tactic(step: InequalityStep) -> str:
    if step.lean_lemma != "AC_RING":
        arrow = "← " if step.direction == "rev" else ""
        return f"rw [{arrow}{step.lean_lemma}]"
    lhs_ast = parse_sexpr(step.lhs)
    rhs_ast = parse_sexpr(step.rhs)
    if (
        isinstance(lhs_ast, list)
        and isinstance(rhs_ast, list)
        and lhs_ast[0] == "abs"
        and rhs_ast[0] == "abs"
    ):
        return "congr 1; ring"
    return "ring"


def _build_preorder_lean_header(
    theorem_name: str,
    lhs_sexpr: str,
    rhs_sexpr: str,
    nonneg_vars: tuple[str, ...],
    pos_vars: tuple[str, ...],
    assumptions: tuple[str, ...],
    namespace: str = "NeuralDecompile.Preorder",
) -> tuple[list[str], dict[tuple[str, str], str]]:
    """Build Lean 4.36.0 theorem header lines and assumption hypothesis map."""
    all_vars: set[str] = set()
    all_vars |= _collect_sexpr_vars(lhs_sexpr)
    all_vars |= _collect_sexpr_vars(rhs_sexpr)
    all_vars.update(nonneg_vars)
    all_vars.update(pos_vars)

    asm_pairs: list[tuple[str, str]] = []
    for asm in assumptions:
        ast = parse_sexpr(binarize_sexpr(asm))
        if not (isinstance(ast, list) and len(ast) == 3 and ast[0] == "le"):
            raise PreorderProofError(f"Assumption must be `(le lhs rhs)`, got: {asm}")
        all_vars |= _collect_sexpr_vars(asm)
        asm_pairs.append((_ast_to_lean_real(ast[1]), _ast_to_lean_real(ast[2])))

    ordered_vars = sorted(all_vars)
    var_binder = f"({' '.join(ordered_vars)} : ℝ)" if ordered_vars else ""

    hyp_binders: list[str] = []
    for v in nonneg_vars:
        hyp_binders.append(f"(h_nn_{v} : (0 : ℝ) ≤ {v})")
    for v in pos_vars:
        hyp_binders.append(f"(h_pos_{v} : (0 : ℝ) < {v})")
    asm_index: dict[tuple[str, str], str] = {}
    for idx, (al, ar) in enumerate(asm_pairs):
        h_name = f"h_asm_{idx}"
        hyp_binders.append(f"({h_name} : {al} ≤ {ar})")
        asm_index[(al, ar)] = h_name

    lhs_lean = sexpr_to_lean(lhs_sexpr, domain="Real")
    rhs_lean = sexpr_to_lean(rhs_sexpr, domain="Real")
    if lhs_sexpr.strip().lstrip("-").isdigit():
        lhs_lean = f"({lhs_lean} : ℝ)"
    if rhs_sexpr.strip().lstrip("-").isdigit():
        rhs_lean = f"({rhs_lean} : ℝ)"

    binders = " ".join(b for b in [var_binder, *hyp_binders] if b)
    header = [
        "module",
        "",
        "public import NeuralDecompile.CertBase",
        "",
        f"namespace {namespace}",
        "",
        f"public theorem {theorem_name} {binders} :",
        f"    {lhs_lean} ≤ {rhs_lean} := by",
    ]
    return header, asm_index


def saturate_preorder_with_rust_egg(
    lhs_sexpr: str,
    target_sexpr: str | None = None,
    *,
    direction: Literal["upper", "lower"] = "upper",
    nonneg_vars: tuple[str, ...] = (),
    pos_vars: tuple[str, ...] = (),
    assumptions: tuple[str, ...] = (),
    preorder_rounds: int = 3,
    node_limit: int = 2_500,
    iter_limit: int = 8,
    time_limit_secs: float = 3.0,
    rules: tuple[str, ...] = ("ring",),
    binary_path: Path | None = None,
    hpr2_resolver: Hpr2PremiseResolver | None = None,
    allow_hpr2_fallback: bool = True,
) -> PreorderProof:
    """Run directed preorder/inequality e-graph saturation via Rust ``egg_simplifier.exe``."""
    exe = Path(binary_path) if binary_path else DEFAULT_RUST_EGG_BIN
    if not exe.exists():
        raise FileNotFoundError(
            f"Compiled Rust egg_simplifier binary not found at {exe}; run `cargo build --release`."
        )
    lhs_bin = binarize_sexpr(lhs_sexpr)
    tgt_bin = binarize_sexpr(target_sexpr) if target_sexpr is not None else None
    asm_bins = [binarize_sexpr(a) for a in assumptions]

    payload = json.dumps(
        {
            "mode": "preorder",
            "expr": lhs_bin,
            "target_expr": tgt_bin,
            "direction": direction,
            "nonneg_vars": list(nonneg_vars),
            "pos_vars": list(pos_vars),
            "assumptions": asm_bins,
            "preorder_rounds": preorder_rounds,
            "node_limit": min(node_limit, 5_000),
            "iter_limit": min(iter_limit, 12),
            "time_limit_secs": time_limit_secs,
            "rules": list(rules),
        }
    )
    proc = subprocess.run(
        [str(exe)],
        input=payload,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=max(10.0, time_limit_secs + 5.0),
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"egg_simplifier preorder mode failed (rc={proc.returncode}): {proc.stderr.strip()}"
        )
    data = json.loads(proc.stdout)

    resolved_via_hpr2: dict[str, str] = {}
    raw_steps: list[InequalityStep] = []
    for s in data.get("steps", []):
        rel: Literal["=", "<="] = "<=" if s["relation"] == "<=" else "="
        res = resolve_rule_lemma(
            s["rule"],
            expr_hint=f"{s['lhs']} {s['rhs']}",
            is_preorder=(rel == "<="),
            resolver=hpr2_resolver,
            allow_hpr2_fallback=allow_hpr2_fallback,
        )
        if res.source == "hpr2":
            resolved_via_hpr2[s["rule"]] = res.lean_lemma
        raw_steps.append(
            InequalityStep(
                relation=rel,
                rule=s["rule"],
                direction="rev" if s["direction"] == "rev" else "fwd",
                lhs=s["lhs"],
                rhs=s["rhs"],
                lean_lemma=res.lean_lemma,
                lemma_source=res.source,
                side_conditions=tuple(s.get("side_conditions", ())),
            )
        )

    collapsed = _collapse_preorder_steps(raw_steps)
    return PreorderProof(
        lhs_expr=data["lhs_expr"],
        rhs_expr=data["rhs_expr"],
        proved=bool(data["proved"]),
        reason=str(data.get("reason", "")),
        saturated=bool(data["saturated"]),
        egraph_nodes=int(data["egraph_nodes"]),
        egraph_classes=int(data["egraph_classes"]),
        preorder_edges=int(data["preorder_edges"]),
        nonneg_vars=tuple(nonneg_vars),
        pos_vars=tuple(pos_vars),
        assumptions=tuple(asm_bins),
        side_conditions=list(data.get("side_conditions", ())),
        raw_steps=raw_steps,
        collapsed_steps=collapsed,
        resolved_via_hpr2=resolved_via_hpr2,
    )


def compile_preorder_to_lean_calc(
    lhs_sexpr: str,
    rhs_sexpr: str,
    *,
    theorem_name: str = "preorder_calc_thm",
    namespace: str = "NeuralDecompile.Preorder",
    nonneg_vars: tuple[str, ...] = (),
    pos_vars: tuple[str, ...] = (),
    assumptions: tuple[str, ...] = (),
    preorder_rounds: int = 3,
    node_limit: int = 2_500,
    iter_limit: int = 8,
    time_limit_secs: float = 3.0,
    binary_path: Path | None = None,
    hpr2_resolver: Hpr2PremiseResolver | None = None,
    allow_hpr2_fallback: bool = True,
    raise_on_unproved: bool = True,
) -> PreorderProof:
    """Saturate a preorder goal and compile the proof trace into a verified Lean 4.36.0 `calc`."""
    proof = saturate_preorder_with_rust_egg(
        lhs_sexpr,
        rhs_sexpr,
        nonneg_vars=nonneg_vars,
        pos_vars=pos_vars,
        assumptions=assumptions,
        preorder_rounds=preorder_rounds,
        node_limit=node_limit,
        iter_limit=iter_limit,
        time_limit_secs=time_limit_secs,
        binary_path=binary_path,
        hpr2_resolver=hpr2_resolver,
        allow_hpr2_fallback=allow_hpr2_fallback,
    )
    if not proof.proved:
        if raise_on_unproved:
            raise PreorderProofError(
                f"Preorder inequality rejected ({proof.reason}): "
                f"{proof.lhs_expr} <= {proof.rhs_expr} "
                f"(nonneg={nonneg_vars}, pos={pos_vars}, assumptions={assumptions})"
            )
        return proof

    header, asm_index = _build_preorder_lean_header(
        theorem_name,
        proof.lhs_expr,
        proof.rhs_expr,
        proof.nonneg_vars,
        proof.pos_vars,
        proof.assumptions,
        namespace=namespace,
    )

    lhs_lean = sexpr_to_lean(proof.lhs_expr, domain="Real")
    rhs_lean = sexpr_to_lean(proof.rhs_expr, domain="Real")
    if proof.lhs_expr.strip().lstrip("-").isdigit():
        lhs_lean = f"({lhs_lean} : ℝ)"
    if proof.rhs_expr.strip().lstrip("-").isdigit():
        rhs_lean = f"({rhs_lean} : ℝ)"

    calc_lines: list[str] = ["  calc"]
    if not proof.collapsed_steps:
        if lhs_lean == rhs_lean:
            calc_lines.append(f"    {lhs_lean} ≤ {rhs_lean} := le_rfl")
        else:
            calc_lines.append(f"    {lhs_lean} = {rhs_lean} := by ring")
    else:
        for idx, step in enumerate(proof.collapsed_steps):
            step_rhs_lean = sexpr_to_lean(step.rhs, domain="Real")
            if step.rhs.strip().lstrip("-").isdigit():
                step_rhs_lean = f"({step_rhs_lean} : ℝ)"
            prefix = f"    {lhs_lean}" if idx == 0 else "    _"
            if step.relation == "=":
                tac = _emit_preorder_eq_tactic(step)
                calc_lines.append(f"{prefix} = {step_rhs_lean} := by {tac}")
            else:
                tac = _emit_preorder_le_tactic(
                    step.rule,
                    parse_sexpr(step.lhs),
                    parse_sexpr(step.rhs),
                    asm_index,
                    step.lean_lemma,
                )
                calc_lines.append(f"{prefix} ≤ {step_rhs_lean} := by {tac}")

    calc_block = "\n".join(calc_lines)
    full_lines = [
        *header,
        calc_block,
        "",
        f"end {namespace}",
        "",
        f"#print axioms {namespace}.{theorem_name}",
        "",
    ]
    proof.lean_calc_block = calc_block
    proof.lean_theorem_code = "\n".join(full_lines)
    return proof


def emit_raw_inequality_snippet(
    lhs_sexpr: str,
    rhs_sexpr: str,
    *,
    theorem_name: str = "preorder_neg_check",
    namespace: str = "NeuralDecompile.Preorder",
    nonneg_vars: tuple[str, ...] = (),
    pos_vars: tuple[str, ...] = (),
    assumptions: tuple[str, ...] = (),
    tactic: str = "nlinarith",
) -> str:
    """Emit a Lean 4.36.0 snippet attempting an inequality (for negative falsification tests)."""
    lhs_bin = binarize_sexpr(lhs_sexpr)
    rhs_bin = binarize_sexpr(rhs_sexpr)
    asm_bins = tuple(binarize_sexpr(a) for a in assumptions)
    header, _ = _build_preorder_lean_header(
        theorem_name,
        lhs_bin,
        rhs_bin,
        nonneg_vars,
        pos_vars,
        asm_bins,
        namespace=namespace,
    )
    lines = [
        *header,
        f"  {tactic}",
        "",
        f"end {namespace}",
        "",
    ]
    return "\n".join(lines)
