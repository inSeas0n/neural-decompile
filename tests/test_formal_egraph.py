"""End-to-end verification tests for Stage 3 & Stage 4 (`formal-egraph`).

Covers:
  - Boundary PSD facial reduction + exact weighted Frobenius projection + LDL^T
  - Parametric Q(s) LDL^T + square-denominator clearing + Markov-Lukacs / Bernstein-Polya
  - Live compiled Rust `egg_simplifier.exe` + `egglog` relational lattice + AC-collapsed `calc`
  - Z3 3-Check Guard Gate + overshot constant c=2.001 Sylvester recovery + anytime e-process
  - Live Tier-A (`Init`-only) & Tier-B (`NeuralDecompile.CertBase` + Mathlib4 v4.36.0)
    5-Gate Lean 4.36.0 verification including negative soundness and `native_decide` rejection.
"""

from __future__ import annotations

import numpy as np
import pytest
import sympy as sp

from neural_decompile.cegis import (
    AnytimeEProcessMonitor,
    recover_overshot_constant,
    run_cegis_check,
    synthesize_minimal_guard,
    z3_check_claim,
)
from neural_decompile.egraph import (
    DEFAULT_RUST_EGG_BIN,
    EGraphRewriteStep,
    collapse_ac_steps,
    sexpr_to_lean,
    simplify_and_emit_lean_eq,
    simplify_with_egglog,
    simplify_with_rust_egg,
)
from neural_decompile.lean_harness import LeanHarness
from neural_decompile.rationalize import (
    NegativePivotError,
    exact_frobenius_project,
    facial_reduce_and_ldl,
    markov_lukacs_certify_univariate,
)


def test_exact_frobenius_project_nonexpansive() -> None:
    """Weighted W = diag(1, 1/2) projection stays in QQ and satisfies Pythagoras in F-norm."""
    # Constrain tr(Q) = 4 and Q[0,1] = -1 for 2x2 symmetric Q -> svec_u = [q00, q01, q11]
    A = sp.Matrix([[1, 0, 1], [0, 1, 0]])
    p = sp.Matrix([4, -1])
    Q_star = sp.Matrix([[2, -1], [-1, 2]])
    Q_tilde = sp.Matrix(
        [[sp.Rational(21, 10), sp.Rational(-9, 10)], [sp.Rational(-9, 10), sp.Rational(22, 10)]]
    )
    Q_proj = exact_frobenius_project(Q_tilde, A, p)

    assert Q_proj[0, 0] + Q_proj[1, 1] == 4
    assert Q_proj[0, 1] == -1
    assert Q_proj[1, 0] == -1
    # Pythagoras: ||Q_proj - Q*||_F^2 + ||Q_proj - Q_tilde||_F^2 == ||Q_tilde - Q*||_F^2
    d1 = ((Q_proj - Q_star).T * (Q_proj - Q_star)).trace()
    d2 = ((Q_proj - Q_tilde).T * (Q_proj - Q_tilde)).trace()
    d3 = ((Q_tilde - Q_star).T * (Q_tilde - Q_star)).trace()
    assert sp.simplify(d1 + d2 - d3) == 0
    assert d1 <= d3


def test_boundary_psd_facial_reduction_from_indefinite_float32_noise() -> None:
    """Boundary rank-2 polynomial (2x^2 - y)^2 + 3(x - y)^2 with noisy indefinite float32 Gram."""
    x, y = sp.symbols("x y")
    p_target = sp.expand((2 * x**2 - y) ** 2 + 3 * (x - y) ** 2)
    basis = [x**2, x, y]

    Q_true = np.array([[4.0, 0.0, -2.0], [0.0, 3.0, -3.0], [-2.0, -3.0, 4.0]])
    rng = np.random.default_rng(42)
    noise = rng.normal(0.0, 1e-3, (3, 3))
    noise = 0.5 * (noise + noise.T)
    Q_hat = Q_true + noise
    assert float(np.min(np.linalg.eigvalsh(Q_hat))) < 0.0  # Strictly indefinite noisy input!

    cert = facial_reduce_and_ldl(Q_hat, monomial_basis=basis, p_rhs=p_target, null_tol=1e-2)
    assert cert.verified_exact_identity
    assert cert.nullspace_V is not None and cert.nullspace_V.cols == 1
    assert len(cert.D_exact) == 2
    assert all(d > 0 for d in cert.D_exact)
    recon = sp.expand(
        sum(
            w * lf**2 for w, lf in zip(cert.cleared_weights, cert.cleared_linear_forms, strict=True)
        )
    )
    assert sp.expand(cert.cleared_denom_poly * p_target - recon) == 0
    payload = cert.to_certificate_payload()
    assert payload.kind == "constant_gram_q"
    assert payload.L_exact is not None and payload.D_exact is not None


def test_overshot_constant_triggers_negative_pivot_error() -> None:
    """Overshot constant c = 2.001 on x^2 + y^2 - c*x*y makes Gram infeasible (det < 0)."""
    x, y = sp.symbols("x y")
    Q_bad = sp.Matrix([[1, sp.Rational(-2001, 2000)], [sp.Rational(-2001, 2000), 1]])
    with pytest.raises(NegativePivotError):
        facial_reduce_and_ldl(Q_bad, monomial_basis=[x, y])


def test_rank1_constant_sos_and_immutable_dense_matrix() -> None:
    """Rank-1 constant SOS and `ImmutableDenseMatrix` inputs work without `ilcm` arity errors."""
    x, y = sp.symbols("x y")
    v = sp.Matrix([2, 1])
    Q_imm = sp.ImmutableDenseMatrix(2 * v * v.T)
    cert = facial_reduce_and_ldl(Q_imm, monomial_basis=[x, y])
    assert cert.verified_exact_identity
    assert len(cert.D_exact) == 1
    assert sp.expand(cert.cleared_denom_poly * cert.poly_expr - 2 * (2 * x + y) ** 2) == 0


def test_parametric_qs_nag_ldl_square_denom_and_markov_lukacs() -> None:
    """Parametric Q(s) over QQ(s) on s in (0, 1) with nontrivial rank-deficiency + square denom."""
    s, x, y, z = sp.symbols("s x y z")
    # NAG-like parametric rational LDL^T with rank 2 embedded in 3x3 (rank-deficient boundary!)
    L_true = sp.Matrix(
        [
            [sp.Integer(1), sp.Integer(0)],
            [(1 - s) / (1 + s), sp.Integer(1)],
            [sp.Rational(1, 2), -(2 - s) / (s + 1)],
        ]
    )
    D_true = sp.diag(s + 1, (2 - s) / (s + 1))
    Q_s = (L_true * D_true * L_true.T).applyfunc(sp.cancel)
    basis = [x, y, z]

    cert = facial_reduce_and_ldl(
        Q_s,
        monomial_basis=basis,
        param_sym=s,
        param_interval=(0, 1),
    )
    assert cert.is_parametric
    assert cert.verified_exact_identity
    assert cert.nullspace_V is not None and cert.nullspace_V.cols == 1
    assert len(cert.D_exact) == 2
    # Square-denominator clearing: M(s) == B(s)^2 identically
    assert sp.expand(cert.cleared_denom_poly - cert.cleared_denom_root**2) == 0
    assert len(cert.markov_lukacs_certs) == 2
    assert all(c.verified for c in cert.markov_lukacs_certs)
    payload = cert.to_certificate_payload()
    assert payload.kind == "parametric_gram_qs"
    assert payload.free_params == ["s"]


def test_markov_lukacs_univariate_rejects_sign_change() -> None:
    s = sp.Symbol("s")
    good = markov_lukacs_certify_univariate((s + 1) * (2 - s), s, interval=(0, 1))
    assert good.verified
    with pytest.raises(NegativePivotError):
        markov_lukacs_certify_univariate(s - sp.Rational(1, 2), s, interval=(0, 1))


def test_rust_egg_simplifier_and_ac_collapse() -> None:
    """Live compiled Rust `egg_simplifier.exe` minimizes ASTs and collapses AC hops."""
    assert DEFAULT_RUST_EGG_BIN.exists(), "Rust egg_simplifier.exe must be compiled in release mode"

    res_ring = simplify_with_rust_egg("(+ (+ (* a a) (* 2 (* a b))) (* b b))", rules=("ring",))
    assert res_ring.simplified_expr == "(sq (+ a b))"
    assert res_ring.simplified_cost < res_ring.raw_cost
    assert res_ring.lean_tactic_tier == "tier1_grind"
    assert "by grind" in res_ring.lean_proof_block

    res_mat = simplify_with_rust_egg(
        "(- (tr (matmul A B)) (tr (matmul B A)))", rules=("ring", "matrix_trace")
    )
    assert res_mat.simplified_expr == "0"
    assert res_mat.lean_tactic_tier == "tier2_calc"
    assert "Matrix.trace_mul_comm" in res_mat.lean_proof_block

    # Verify multi-hop AC compression
    synthetic = [
        EGraphRewriteStep("add-comm", "fwd", "t1"),
        EGraphRewriteStep("add-assoc", "fwd", "t2"),
        EGraphRewriteStep("mul-comm", "fwd", "t3"),
        EGraphRewriteStep("tr-mul-comm", "fwd", "t4"),
        EGraphRewriteStep("sub-self", "fwd", "0"),
    ]
    collapsed = collapse_ac_steps(synthetic)
    assert len(collapsed) == 3
    assert collapsed[0].lean_lemma == "AC_RING"
    assert collapsed[1].lean_lemma == "Matrix.trace_mul_comm"
    assert collapsed[2].lean_lemma == "AC_RING"


def test_egglog_relational_lattice_guards_division() -> None:
    """`egglog` cancels `(a * b) / b -> a` ONLY when `NonZero(b)` fact is asserted."""
    res_guarded = simplify_with_egglog("(/ (* a b) b)", nonzero_vars=("b",), domain="Real")
    assert res_guarded.simplified_expr == "a"
    assert "field_simp [h_b_ne]" in res_guarded.lean_proof_block

    res_unguarded = simplify_with_egglog("(/ (* a b) b)", nonzero_vars=(), domain="Real")
    assert res_unguarded.simplified_expr != "a"


def test_rust_egg_liveness_and_cross_stage_nary_seam() -> None:
    """Verify default-arg Rust `egg` terminates fast (<2s) and handles n-ary / Stage 2 S-exprs."""
    import time

    from neural_decompile.egraph import sexpr_to_sympy
    from neural_decompile.extract import sympy_to_sexpr as extract_sympy_to_sexpr

    # 1. Exact reproducer from verifier Gate-5 liveness audit
    t0 = time.perf_counter()
    res = simplify_with_rust_egg("(+ (* x 0) (tr (matmul A B)))")
    elapsed = time.perf_counter() - t0
    assert elapsed < 2.0, f"egg_simplifier too slow: {elapsed:.3f}s"
    assert res.simplified_expr == "(tr (matmul A B))"

    # 2. Defensive n-ary S-expression handling (never silently drops args[2:])
    x, y, z = sp.symbols("x y z")
    nary = "(+ z (pow x 2) (pow y 2) (* 2 x y))"
    parsed = sexpr_to_sympy(nary)
    assert sp.expand(parsed - (x**2 + 2 * x * y + y**2 + z)) == 0
    assert "z" in sexpr_to_lean(nary) and "y" in sexpr_to_lean(nary)
    res_nary = simplify_with_rust_egg(nary, rules=("ring",))
    assert sp.expand(sexpr_to_sympy(res_nary.simplified_expr) - (x**2 + 2 * x * y + y**2 + z)) == 0

    # 3. Cross-stage Stage 2 -> Stage 3 roundtrip via `extract.sympy_to_sexpr`
    expr = x**2 + 2 * x * y + y**2 + z
    stage2_sexpr = extract_sympy_to_sexpr(expr)
    res_s2 = simplify_with_rust_egg(stage2_sexpr, rules=("ring",))
    assert sp.expand(sexpr_to_sympy(res_s2.simplified_expr) - expr) == 0


def test_cegis_overshot_constant_sylvester_recovery() -> None:
    """Z3 + Sylvester discriminant recovers exact c* = 2 from overshot c_hat = 2.001."""
    x, y, c = sp.symbols("x y c")
    poly = x**2 + y**2 - c * x * y
    c_star, method, _ms = recover_overshot_constant(poly, [x, y], c, const_hat=2.001)
    assert c_star == sp.Integer(2)
    assert method == "sylvester_discriminant"

    fb = run_cegis_check(
        target_id="test_overshot",
        claim_expr=sp.Ge(poly, 0),
        vars_list=[x, y],
        const_sym=c,
        const_hat=2.001,
    )
    assert fb.status == "constant_relaxed"
    assert fb.relaxed_const_q == "2"


def test_cegis_3_check_minimal_guard_gate_and_var_cap() -> None:
    """Missing positivity guard on a*c - b^2 >= 0 => a + c >= 0 passes all 3 Z3 guard checks."""
    a, b, c = sp.symbols("a b c")
    claim = sp.Ge(a + c, 0)
    base = [sp.Ge(a * c - b**2, 0)]
    candidates = [sp.Ge(a, 0), sp.Gt(a, 0), sp.Ge(c, 0), sp.Gt(b, 0)]

    g_res = synthesize_minimal_guard(claim, [a, b, c], candidates, base_assumptions=base)
    assert g_res.found
    assert g_res.soundness_unsat
    assert g_res.non_vacuity_sat
    assert g_res.minimality_all_sat
    assert g_res.guard_sexpr is not None

    # Bounded-n Z3 scope cap (> 8 variables refuses to extrapolate!)
    many_vars = list(sp.symbols("v0:10"))
    cap_res = z3_check_claim(sp.Ge(sum(v**2 for v in many_vars), 0), many_vars, max_z3_vars=8)
    assert cap_res.status == "skipped_var_limit"


def test_anytime_eprocess_monitor() -> None:
    """Ville's inequality supermartingale alarms on faulty stream and stays calm on clean stream."""
    calm = AnytimeEProcessMonitor(alpha=0.01, mu_0=0.002)
    for _ in range(100):
        calm.update(False)
    assert not calm.alarmed

    faulty = AnytimeEProcessMonitor(alpha=0.01, mu_0=0.002)
    alarmed = any(faulty.update(True) for _ in range(10))
    assert alarmed


def test_lean_tier_a_5_gates_and_native_decide_rejection() -> None:
    """Live Lean 4.36.0 Tier-A 5-Gate test (SOS + e-graph replay + `native_decide` rejection)."""
    harness = LeanHarness()

    # 1. Facial-reduced boundary SOS certificate compiled & checked by Lean 4.36.0 core
    x, y = sp.symbols("x y")
    p_target = sp.expand((2 * x**2 - y) ** 2 + 3 * (x - y) ** 2)
    Q_true = np.array([[4.0, 0.0, -2.0], [0.0, 3.0, -3.0], [-2.0, -3.0, 4.0]])
    cert = facial_reduce_and_ldl(Q_true, monomial_basis=[x**2, x, y], p_rhs=p_target)
    code, neg_code, nv_code = harness.emit_tier_a_int_sos("boundary_sos_cert", cert, [x, y])
    receipt = harness.verify_5_gates(
        "boundary_sos_cert", code, neg_code, nv_code, tier="tier_a_init"
    )
    assert receipt.is_promotable(), f"Tier-A 5-gate receipt failed: {receipt}"

    # 2. Live e-graph Tier-1 replay check in Lean 4.36.0
    eg_res = simplify_and_emit_lean_eq("(+ (+ (* a a) (* 2 (* a b))) (* b b))", domain="Int")
    raw_l = sexpr_to_lean(eg_res.raw_expr, domain="Int")
    min_l = sexpr_to_lean(eg_res.simplified_expr, domain="Int")
    eg_lean = (
        f"theorem egraph_sq_id (a b : Int) : {raw_l} = {min_l} := by\n"
        f"  {eg_res.lean_proof_block}\n"
        "  exact h_eq\n"
        "#print axioms egraph_sq_id\n"
    )
    eg_neg = f"theorem egraph_sq_id_neg (a b : Int) : {raw_l} = {min_l} + 1 := by grind\n"
    eg_nv = "example : ∃ a b : Int, a = b := ⟨0, 0, rfl⟩\n"
    eg_receipt = harness.verify_5_gates("egraph_sq_id", eg_lean, eg_neg, eg_nv, tier="tier_a_init")
    assert eg_receipt.is_promotable()

    # 3. Hard-reject `native_decide` (Lean.ofReduceBool / Lean.trustCompiler)
    bad_code = "theorem bad_native : 2 + 2 = 4 := by native_decide\n#print axioms bad_native\n"
    bad_neg = "theorem bad_native_neg : 2 + 2 = 5 := by decide\n"
    bad_nv = "example : True := trivial\n"
    bad_receipt = harness.verify_5_gates(
        "bad_native", bad_code, bad_neg, bad_nv, tier="tier_a_init"
    )
    assert not bad_receipt.is_promotable()
    assert not bad_receipt.axioms_clean


def test_lean_tier_b_parametric_qs_5_gates() -> None:
    """Live Lean 4.36.0 Tier-B (`NeuralDecompile.CertBase` + `ℝ`) parametric Q(s) SOS proof."""
    harness = LeanHarness()
    s, x, y, z = sp.symbols("s x y z")
    L_true = sp.Matrix(
        [
            [sp.Integer(1), sp.Integer(0)],
            [(1 - s) / (1 + s), sp.Integer(1)],
            [sp.Rational(1, 2), -(2 - s) / (s + 1)],
        ]
    )
    D_true = sp.diag(s + 1, (2 - s) / (s + 1))
    Q_s = (L_true * D_true * L_true.T).applyfunc(sp.cancel)
    cert = facial_reduce_and_ldl(Q_s, monomial_basis=[x, y, z], param_sym=s, param_interval=(0, 1))

    code, neg_code, nv_code = harness.emit_tier_b_parametric_sos(
        "nag_parametric_sos_demo", cert, [x, y, z], param_sym=s, interval=(0, 1)
    )
    receipt = harness.verify_5_gates(
        "nag_parametric_sos_demo", code, neg_code, nv_code, tier="tier_b_mathlib"
    )
    assert receipt.is_promotable(), f"Tier-B 5-gate receipt failed: {receipt}"


def test_lean_tier_b_nag_lyapunov_mathlib_5_gates() -> None:
    """Live Lean 4.36.0 Tier-B 5-Gate test for `emit_tier_b_nag_lyapunov_mathlib`."""
    harness = LeanHarness()
    s = sp.Symbol("s")
    p_mat = sp.Matrix(
        [
            [sp.Rational(1, 2), (s - 1) / 2],
            [(s - 1) / 2, (1 - s) ** 2 / 2],
        ]
    )
    lam_exprs: list[sp.Expr] = [1 - s, s, sp.Integer(1)]
    rho_sq_expr: sp.Expr = 1 - s
    sos_weights: list[sp.Expr] = [s * (1 - s) ** 3 / (2 * (1 + s))]
    sos_vecs: list[list[sp.Expr]] = [[sp.Integer(1), sp.Integer(-1), sp.Integer(0)]]

    code, neg_code, nv_code = harness.emit_tier_b_nag_lyapunov_mathlib(
        "nag_lyapunov_mathlib",
        p_matrix=p_mat,
        lam_exprs=lam_exprs,
        rho_sq_expr=rho_sq_expr,
        sos_weights=sos_weights,
        sos_vecs=sos_vecs,
        param_sym=s,
    )
    receipt = harness.verify_5_gates(
        "nag_lyapunov_mathlib", code, neg_code, nv_code, tier="tier_b_mathlib"
    )
    assert receipt.is_promotable(), f"Tier-B NAG Lyapunov 5-gate receipt failed: {receipt}"

