import NeuralDecompileCert

/-!
# Palomar Challenge Surface — `NeuralDecompileCert` (Pure-`Init` Lean `4.37.0`)

Restates the 24 headline theorems spanning `SignLattice`, `PreorderSoundness`, and
`WitnessSOS` as anonymous `example`s and pins `#print axioms` strictly `⊆ {propext}`
(zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`, zero `native_decide`).
-/

-- 1. SignLattice headline claims (6)
example {a b : NeuralDecompileCert.Sign} {v : Int}
    (hle : NeuralDecompileCert.Sign.le a b = true) (hv : a.holds v) : b.holds v :=
  NeuralDecompileCert.sign_le_sound hle hv

example {a b : NeuralDecompileCert.Sign} {x y : Int}
    (hx : a.holds x) (hy : b.holds y) : (NeuralDecompileCert.Sign.add a b).holds (x + y) :=
  NeuralDecompileCert.sign_add_sound hx hy

example {a b : NeuralDecompileCert.Sign} {x y : Int}
    (hx : a.holds x) (hy : b.holds y) : (NeuralDecompileCert.Sign.mul a b).holds (x * y) :=
  NeuralDecompileCert.sign_mul_sound hx hy

example {a : NeuralDecompileCert.Sign} {x : Int}
    (hx : a.holds x) (k : Nat) :
    (NeuralDecompileCert.Sign.pow a k).holds (NeuralDecompileCert.intPow x k) :=
  NeuralDecompileCert.sign_pow_sound hx k

example (ctx : NeuralDecompileCert.SignCtx) (env : Nat → Int)
    (hctx : NeuralDecompileCert.CtxSound ctx env) (e : NeuralDecompileCert.SExpr) :
    (NeuralDecompileCert.evalSign ctx e).holds (NeuralDecompileCert.evalExpr env e) :=
  NeuralDecompileCert.evalSign_sound ctx env hctx e

example {ctx1 ctx2 : NeuralDecompileCert.SignCtx}
    (hsub : ∀ i, NeuralDecompileCert.Sign.le (ctx1.lookup i) (ctx2.lookup i) = true)
    (e : NeuralDecompileCert.SExpr) :
    NeuralDecompileCert.Sign.le (NeuralDecompileCert.evalSign ctx1 e)
      (NeuralDecompileCert.evalSign ctx2 e) = true :=
  NeuralDecompileCert.evalSign_ctx_mono hsub e

-- 2. PreorderSoundness headline claims (10)
example (a b : Int) :
    NeuralDecompileCert.intAbs (a + b) ≤
      NeuralDecompileCert.intAbs a + NeuralDecompileCert.intAbs b :=
  NeuralDecompileCert.rule_abs_triangle a b

example (a b : Int) : 2 * a * b ≤ a * a + b * b :=
  NeuralDecompileCert.rule_young_2ab a b

example {eps : Int} (heps : (0 : Int) < eps) (a b : Int) :
    2 * eps * a * b ≤ eps * eps * (a * a) + b * b :=
  NeuralDecompileCert.rule_weighted_young_cleared heps a b

example (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) :=
  NeuralDecompileCert.rule_cauchy_schwarz_2d a b c d

example (a b c d e f : Int) :
    (a * d + b * e + c * f) * (a * d + b * e + c * f) ≤
      (a * a + b * b + c * c) * (d * d + e * e + f * f) :=
  NeuralDecompileCert.rule_cauchy_schwarz_3d a b c d e f

example (a b c : Int) : a * b + b * c + c * a ≤ a * a + b * b + c * c :=
  NeuralDecompileCert.rule_amgm_3_sq a b c

example {a b c : Int} (ha : (0 : Int) < a) (hdet : (0 : Int) ≤ a * c - b * b) (x y : Int) :
    (0 : Int) ≤ a * (x * x) + 2 * b * x * y + c * (y * y) :=
  NeuralDecompileCert.rule_schur_2x2_psd ha hdet x y

example {a b d : Int} (hd : (0 : Int) < d) : a ≤ b ↔ a * d ≤ b * d :=
  NeuralDecompileCert.rule_div_pos_cleared_iff hd

example (ctx : NeuralDecompileCert.SignCtx) (env : Nat → Int)
    (hctx : NeuralDecompileCert.CtxSound ctx env) (r : NeuralDecompileCert.PreorderRule)
    (lhs rhs : NeuralDecompileCert.SExpr)
    (h : NeuralDecompileCert.checkRuleStep ctx r lhs rhs = true) :
    NeuralDecompileCert.evalExpr env lhs ≤ NeuralDecompileCert.evalExpr env rhs :=
  NeuralDecompileCert.checkRuleStep_sound ctx env hctx r lhs rhs h

example (ctx : NeuralDecompileCert.SignCtx) (env : Nat → Int)
    (hctx : NeuralDecompileCert.CtxSound ctx env)
    (steps : List (NeuralDecompileCert.PreorderRule × NeuralDecompileCert.SExpr))
    (start goal : NeuralDecompileCert.SExpr)
    (h : NeuralDecompileCert.checkBfsPath ctx start steps goal = true) :
    NeuralDecompileCert.evalExpr env start ≤ NeuralDecompileCert.evalExpr env goal :=
  NeuralDecompileCert.bfs_path_sound ctx env hctx steps start goal h

-- 3. WitnessSOS headline claims (8)
example (x y : Int) :
    (x * x + y * y) * NeuralDecompileCert.motzkinPoly x y =
      NeuralDecompileCert.motzkinArtinSos x y :=
  NeuralDecompileCert.motzkin_artin_sos_identity x y

example (x y : Int) : (0 : Int) ≤ NeuralDecompileCert.motzkinPoly x y :=
  NeuralDecompileCert.motzkin_global_nonneg x y

example {a b c : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) (hc : (0 : Int) < c) :
    3 * (b + c) * (c + a) * (a + b) ≤
      2 * (a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a)) :=
  NeuralDecompileCert.nesbitt_cleared_ineq ha hb hc

example (A B : NeuralDecompileCert.Mat2) (hA : A.trace = 0) (hB : B.trace = 0) :
    2 * A.frobSq * B.frobSq - (NeuralDecompileCert.Mat2.comm A B).frobSq =
      NeuralDecompileCert.bw2x2TracelessSos A B :=
  NeuralDecompileCert.bw2x2_traceless_sos_identity A B hA hB

example (A B : NeuralDecompileCert.Mat2) :
    (NeuralDecompileCert.Mat2.comm A B).frobSq ≤ 2 * A.frobSq * B.frobSq :=
  NeuralDecompileCert.bw2x2_general_ineq A B

example {a b c d e f : Int} (ha : (0 : Int) < a)
    (hD2 : (0 : Int) < NeuralDecompileCert.sylvesterD2 a b d)
    (hD3 : (0 : Int) ≤ NeuralDecompileCert.sylvesterD3 a b c d e f) (x y z : Int) :
    (0 : Int) ≤ NeuralDecompileCert.quad3 a b c d e f x y z :=
  NeuralDecompileCert.sylvester_3x3_psd_nonneg ha hD2 hD3 x y z

example :
    (⟨5, 4⟩ : NeuralDecompileCert.ZSqrt2).isPosProp ∧
    (⟨17, -6⟩ : NeuralDecompileCert.ZSqrt2).isPosProp ∧
    (⟨7, 28⟩ : NeuralDecompileCert.ZSqrt2).isPosProp ∧
    (⟨13, 16⟩ : NeuralDecompileCert.ZSqrt2).isPosProp :=
  NeuralDecompileCert.silver_t3_all_pivots_pos

example {l_rt mu_rt : Int} (hmu : (0 : Int) < mu_rt) (hlt : mu_rt < l_rt) :
    ((l_rt - mu_rt) * (l_rt * l_rt + mu_rt * mu_rt)) *
      ((l_rt - mu_rt) * (l_rt * l_rt + mu_rt * mu_rt)) <
    ((l_rt + mu_rt) * (l_rt * l_rt - mu_rt * mu_rt)) *
      ((l_rt + mu_rt) * (l_rt * l_rt - mu_rt * mu_rt)) :=
  NeuralDecompileCert.heavy_ball_beats_gd_strict hmu hlt

/-! ### Axiom Pins (`1:1` with `comparator.json`, strictly `⊆ {propext}`) -/

/-- info: 'NeuralDecompileCert.sign_le_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_le_sound

/-- info: 'NeuralDecompileCert.sign_add_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_add_sound

/-- info: 'NeuralDecompileCert.sign_mul_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_mul_sound

/-- info: 'NeuralDecompileCert.sign_pow_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_pow_sound

/-- info: 'NeuralDecompileCert.evalSign_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.evalSign_sound

/-- info: 'NeuralDecompileCert.evalSign_ctx_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.evalSign_ctx_mono

/-- info: 'NeuralDecompileCert.rule_abs_triangle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_abs_triangle

/-- info: 'NeuralDecompileCert.rule_young_2ab' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_young_2ab

/-- info: 'NeuralDecompileCert.rule_weighted_young_cleared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_weighted_young_cleared

/-- info: 'NeuralDecompileCert.rule_cauchy_schwarz_2d' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_cauchy_schwarz_2d

/-- info: 'NeuralDecompileCert.rule_cauchy_schwarz_3d' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_cauchy_schwarz_3d

/-- info: 'NeuralDecompileCert.rule_amgm_3_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_amgm_3_sq

/-- info: 'NeuralDecompileCert.rule_schur_2x2_psd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_schur_2x2_psd

/-- info: 'NeuralDecompileCert.rule_div_pos_cleared_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_div_pos_cleared_iff

/-- info: 'NeuralDecompileCert.checkRuleStep_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.checkRuleStep_sound

/-- info: 'NeuralDecompileCert.bfs_path_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bfs_path_sound

/-- info: 'NeuralDecompileCert.motzkin_artin_sos_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.motzkin_artin_sos_identity

/-- info: 'NeuralDecompileCert.motzkin_global_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.motzkin_global_nonneg

/-- info: 'NeuralDecompileCert.nesbitt_cleared_ineq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.nesbitt_cleared_ineq

/-- info: 'NeuralDecompileCert.bw2x2_traceless_sos_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_traceless_sos_identity

/-- info: 'NeuralDecompileCert.bw2x2_general_ineq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_general_ineq

/-- info: 'NeuralDecompileCert.sylvester_3x3_psd_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sylvester_3x3_psd_nonneg

/-- info: 'NeuralDecompileCert.silver_t3_all_pivots_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.silver_t3_all_pivots_pos

/-- info: 'NeuralDecompileCert.heavy_ball_beats_gd_strict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.heavy_ball_beats_gd_strict
