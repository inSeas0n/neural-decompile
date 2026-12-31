import NeuralDecompileCert

/-!
# Palomar Challenge Surface — `NeuralDecompileCert` (Pure-`Init` Lean `4.37.0`)

Restates the 80 headline theorems spanning `SignLattice`, `PreorderSoundness`,
`WitnessSOS`, `TropicalMicroscope`, `TropicalMicroscopeV21`, `PepCore`, and `Pep`
(Nonconvex T=2..5 GD/Momentum, Convex Optimal, and Convex Anytime T=3..5 schedules)
as anonymous `example`s and pins `#print axioms` strictly `⊆ {propext}` (zero
`Classical.choice`, zero `Quot.sound`, zero `sorryAx`, zero `native_decide`).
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

-- 4. TropicalMicroscope headline claims (9)
example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (w : Nat → Int) (hw : ∀ u, u < n → 0 < w u)
    (B : Int) (hB : ∀ u, u < n → NeuralDecompileCert.TropicalMicroscope.matMulA2 G w u ≤ B * w u)
    (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormA G x *
      NeuralDecompileCert.TropicalMicroscope.quadFormA G x ≤
      B * (NeuralDecompileCert.TropicalMicroscope.sumSq n x *
        NeuralDecompileCert.TropicalMicroscope.sumSq n x) :=
  NeuralDecompileCert.TropicalMicroscope.rayleigh_a2_weighted_bound G w hw B hB x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (u : Nat) (hu : u < n) :
    NeuralDecompileCert.TropicalMicroscope.sVec G u ≤
      NeuralDecompileCert.TropicalMicroscope.twoM G - (Int.ofNat n - 1) :=
  NeuralDecompileCert.TropicalMicroscope.sVec_le_hong_universal G hconn u hu

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (Delta Pmax Smax Qmax W2max dmin_nm1 : Int)
    (hD : ∀ u, u < n → NeuralDecompileCert.TropicalMicroscope.deg G u ≤ Delta)
    (hP : ∀ u v, u < n → v < n → G.adj u v = true →
      NeuralDecompileCert.TropicalMicroscope.deg G u *
        NeuralDecompileCert.TropicalMicroscope.deg G v ≤ Pmax)
    (hS : ∀ u, u < n → NeuralDecompileCert.TropicalMicroscope.sVec G u ≤ Smax)
    (hQ : ∀ u, u < n →
      NeuralDecompileCert.TropicalMicroscope.matMulA2 G
        (NeuralDecompileCert.TropicalMicroscope.sVec G) u ≤
      Qmax * NeuralDecompileCert.TropicalMicroscope.sVec G u)
    (hQS : Qmax ≤ Smax) (hSP : Smax ≤ Pmax)
    (hSH : Smax ≤ NeuralDecompileCert.TropicalMicroscope.twoM G - (Int.ofNat n - 1))
    (hPD : Pmax ≤ Delta * Delta) (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormA G x *
      NeuralDecompileCert.TropicalMicroscope.quadFormA G x ≤
      NeuralDecompileCert.TropicalMicroscope.decompiledTarget44a
        (NeuralDecompileCert.TropicalMicroscope.twoM G) (Int.ofNat n - 1)
        (Delta * Delta) Pmax Smax dmin_nm1 Qmax W2max *
      (NeuralDecompileCert.TropicalMicroscope.sumSq n x *
        NeuralDecompileCert.TropicalMicroscope.sumSq n x) ∧
    NeuralDecompileCert.TropicalMicroscope.decompiledTarget44a
      (NeuralDecompileCert.TropicalMicroscope.twoM G) (Int.ofNat n - 1)
      (Delta * Delta) Pmax Smax dmin_nm1 Qmax W2max ≤
      NeuralDecompileCert.TropicalMicroscope.minInt
        (NeuralDecompileCert.TropicalMicroscope.twoM G - (Int.ofNat n - 1)) (Delta * Delta) :=
  NeuralDecompileCert.TropicalMicroscope.decompiled_44a_sound_and_dominates_hong_perron
    G hconn Delta Pmax Smax Qmax W2max dmin_nm1 hD hP hS hQ hQS hSP hSH hPD x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (htf : NeuralDecompileCert.TropicalMicroscope.TriangleFree G)
    (p : Nat → Int) (hp : ∀ u, u < n → 0 ≤ p u) :
    2 * NeuralDecompileCert.TropicalMicroscope.sumFin n
      (fun u => NeuralDecompileCert.TropicalMicroscope.sumFin n
        (fun v => NeuralDecompileCert.TropicalMicroscope.adjInt G u v * (p u * p v))) ≤
    NeuralDecompileCert.TropicalMicroscope.sumFin n p *
      NeuralDecompileCert.TropicalMicroscope.sumFin n p :=
  NeuralDecompileCert.TropicalMicroscope.weighted_mantel_universal G htf p hp

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (htf : NeuralDecompileCert.TropicalMicroscope.TriangleFree G)
    (m : Int) (hm : NeuralDecompileCert.TropicalMicroscope.twoM G = 2 * m) (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormA G x *
      NeuralDecompileCert.TropicalMicroscope.quadFormA G x ≤
      m * (NeuralDecompileCert.TropicalMicroscope.sumSq n x *
        NeuralDecompileCert.TropicalMicroscope.sumSq n x) :=
  NeuralDecompileCert.TropicalMicroscope.rayleigh_nosal_trifree_universal G htf m hm x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (htf : NeuralDecompileCert.TropicalMicroscope.TriangleFree G)
    (m Delta Pmax : Int) (hm : NeuralDecompileCert.TropicalMicroscope.twoM G = 2 * m)
    (hm_conn : Int.ofNat n - 1 ≤ m)
    (hP : ∀ u v, u < n → v < n → G.adj u v = true →
      NeuralDecompileCert.TropicalMicroscope.deg G u *
        NeuralDecompileCert.TropicalMicroscope.deg G v ≤ Pmax)
    (hPD : Pmax ≤ Delta * Delta) (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormA G x *
      NeuralDecompileCert.TropicalMicroscope.quadFormA G x ≤
      NeuralDecompileCert.TropicalMicroscope.decompiledTarget44b m
        (NeuralDecompileCert.TropicalMicroscope.twoM G - (Int.ofNat n - 1)) Pmax (Delta * Delta) *
      (NeuralDecompileCert.TropicalMicroscope.sumSq n x *
        NeuralDecompileCert.TropicalMicroscope.sumSq n x) ∧
    NeuralDecompileCert.TropicalMicroscope.decompiledTarget44b m
      (NeuralDecompileCert.TropicalMicroscope.twoM G - (Int.ofNat n - 1)) Pmax (Delta * Delta) ≤
      NeuralDecompileCert.TropicalMicroscope.minInt
        (NeuralDecompileCert.TropicalMicroscope.twoM G - (Int.ofNat n - 1)) (Delta * Delta) :=
  NeuralDecompileCert.TropicalMicroscope.decompiled_44b_sound_and_dominates_hong_perron
    G hconn htf m Delta Pmax hm hm_conn hP hPD x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (B : Int) (hB : ∀ u, u < n →
      NeuralDecompileCert.TropicalMicroscope.deg G u *
        NeuralDecompileCert.TropicalMicroscope.deg G u +
        NeuralDecompileCert.TropicalMicroscope.sVec G u ≤
      B * NeuralDecompileCert.TropicalMicroscope.deg G u)
    (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormL2 G x ≤
      2 * B * NeuralDecompileCert.TropicalMicroscope.sumSq n x :=
  NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_merris_universal G hconn B hB x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (T : Int) (hT0 : 0 ≤ T)
    (hT : ∀ u v, u < n → v < n → G.adj u v = true →
      NeuralDecompileCert.TropicalMicroscope.deg G u +
        NeuralDecompileCert.TropicalMicroscope.deg G v -
        NeuralDecompileCert.TropicalMicroscope.commonNbrs G u v ≤ T)
    (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormL2 G x ≤
      2 * T * NeuralDecompileCert.TropicalMicroscope.sumSq n x :=
  NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_das_trilap_universal G T hT0 hT x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (Delta Emax Mceil Tmax : Int) (hT0 : 0 ≤ Tmax)
    (hM : ∀ u, u < n →
      NeuralDecompileCert.TropicalMicroscope.deg G u *
        NeuralDecompileCert.TropicalMicroscope.deg G u +
        NeuralDecompileCert.TropicalMicroscope.sVec G u ≤
      Mceil * NeuralDecompileCert.TropicalMicroscope.deg G u)
    (hT : ∀ u v, u < n → v < n → G.adj u v = true →
      NeuralDecompileCert.TropicalMicroscope.deg G u +
        NeuralDecompileCert.TropicalMicroscope.deg G v -
        NeuralDecompileCert.TropicalMicroscope.commonNbrs G u v ≤ Tmax)
    (hTn : Tmax ≤ Int.ofNat n) (hTD : Tmax ≤ 2 * Delta) (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormL2 G x ≤
      2 * NeuralDecompileCert.TropicalMicroscope.decompiledTarget44c
        (Int.ofNat n) (2 * Delta) Emax Mceil Tmax *
        NeuralDecompileCert.TropicalMicroscope.sumSq n x ∧
    NeuralDecompileCert.TropicalMicroscope.decompiledTarget44c
      (Int.ofNat n) (2 * Delta) Emax Mceil Tmax ≤
      NeuralDecompileCert.TropicalMicroscope.minInt (Int.ofNat n) (2 * Delta) :=
  NeuralDecompileCert.TropicalMicroscope.decompiled_44c_sound_and_dominates_universal
    G hconn Delta Emax Mceil Tmax hT0 hM hT hTn hTD x

-- 5. PepCore & PepSchedules headline claims (9)
example (d : Nat) (M : List (List Int)) (terms : List (Int × List Int))
    (h_eq : M = NeuralDecompileCert.PepCore.buildSosMat d terms)
    (h_len : NeuralDecompileCert.PepCore.allTermsLen d terms = true)
    (h_pos : NeuralDecompileCert.PepCore.allTermsNonneg terms = true) :
    ∀ (z : List Int), 0 ≤ NeuralDecompileCert.PepCore.quadForm M z :=
  NeuralDecompileCert.PepCore.quadForm_nonneg_of_sos_cert d M terms h_eq h_len h_pos

example (S_f : Int) (F z : List Int)
    (pairs : List (Nat × Nat × Int × List (List Int)))
    (hlam : NeuralDecompileCert.PepCore.allPairsLamNonneg pairs = true)
    (hslack : ∀ p ∈ pairs,
      0 ≤ S_f * (NeuralDecompileCert.PepCore.getAt F p.1 -
        NeuralDecompileCert.PepCore.getAt F p.2.1) +
        NeuralDecompileCert.PepCore.quadForm p.2.2.2 z) :
    0 ≤ NeuralDecompileCert.PepCore.weightedSumPairs pairs S_f F z :=
  NeuralDecompileCert.PepCore.weightedSumPairs_nonneg S_f F z pairs hlam hslack

example (ws z : List Int) (m : Int)
    (hlen : ws.length = z.length)
    (hpos : NeuralDecompileCert.PepCore.allNonneg ws = true)
    (hmin : ∀ k, k < z.length →
      m ≤ NeuralDecompileCert.PepCore.getAt z k * NeuralDecompileCert.PepCore.getAt z k) :
    m * NeuralDecompileCert.PepCore.sumList ws ≤
      NeuralDecompileCert.PepCore.weightedSqSum ws z :=
  NeuralDecompileCert.PepCore.min_sq_le_weightedSqSum ws z m hlen hpos hmin

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.NonconvexT2Mom.dualMat z :=
  NeuralDecompileCert.Pep.NonconvexT2Mom.dual_quadForm_nonneg

example : 407921 * 4902129 < 20000000 * 100000 :=
  NeuralDecompileCert.Pep.NonconvexT2Mom.beats_optimal_gd

example : 561881 * 711723 < 4000000 * 100000 :=
  NeuralDecompileCert.Pep.NonconvexT3Mom.beats_optimal_gd

example : 715841 * 349139 < 2500000 * 100000 :=
  NeuralDecompileCert.Pep.NonconvexT4Mom.beats_optimal_gd

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.ConvexOptT5.dualMat z :=
  NeuralDecompileCert.Pep.ConvexOptT5.dual_quadForm_nonneg

example : 2231371 * 438543 < 10000000 * 100000 :=
  NeuralDecompileCert.Pep.ConvexAnytimeT3K3.beats_silver_t3_at_K

-- 6. TropicalMicroscopeV21 headline claims (10)
example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (k : Nat) (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormA G x *
      NeuralDecompileCert.TropicalMicroscope.quadFormA G x ≤
      NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound G k *
      (NeuralDecompileCert.TropicalMicroscope.sumSq n x *
        NeuralDecompileCert.TropicalMicroscope.sumSq n x) :=
  NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_iterA2_universal G hconn k x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (k : Nat) :
    NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound G (k + 1) ≤
      NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound G k :=
  NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_antitone_step G hconn k

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hn : 0 < n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (Delta Pmax : Int)
    (hP : ∀ u v, u < n → v < n → G.adj u v = true →
      NeuralDecompileCert.TropicalMicroscope.deg G u *
        NeuralDecompileCert.TropicalMicroscope.deg G v ≤ Pmax)
    (hPD : Pmax ≤ Delta * Delta) :
    NeuralDecompileCert.TropicalMicroscopeV21.rMaxBound G ≤
      NeuralDecompileCert.TropicalMicroscopeV21.qMaxBound G ∧
    NeuralDecompileCert.TropicalMicroscopeV21.qMaxBound G ≤
      NeuralDecompileCert.TropicalMicroscopeV21.sMaxBound G ∧
    NeuralDecompileCert.TropicalMicroscopeV21.sMaxBound G ≤
      NeuralDecompileCert.TropicalMicroscope.minInt
        (NeuralDecompileCert.TropicalMicroscope.twoM G - (Int.ofNat n - 1))
        (NeuralDecompileCert.TropicalMicroscope.minInt Pmax (Delta * Delta)) :=
  NeuralDecompileCert.TropicalMicroscopeV21.rMax_le_qMax_universal G hn hconn Delta Pmax hP hPD

example :
    (∀ u, u < 6 → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44d u) ∧
    NeuralDecompileCert.TropicalMicroscopeV21.qMaxBound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44d = 9 ∧
    NeuralDecompileCert.TropicalMicroscopeV21.rMaxBound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44d = 8 ∧
    NeuralDecompileCert.TropicalMicroscopeV21.rMaxBound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44d <
    NeuralDecompileCert.TropicalMicroscopeV21.qMaxBound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44d :=
  NeuralDecompileCert.TropicalMicroscopeV21.witness_44d_strict_improvement

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n) (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormL2 G x ≤
      NeuralDecompileCert.TropicalMicroscopeV21.quadFormQ2 G
        (fun u => NeuralDecompileCert.TropicalMicroscopeV21.absInt (x u)) :=
  NeuralDecompileCert.TropicalMicroscopeV21.quadFormL_le_quadFormQ_abs G x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (k : Nat) (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormL2 G x ≤
      2 * NeuralDecompileCert.TropicalMicroscopeV21.iterQBound G k *
        NeuralDecompileCert.TropicalMicroscope.sumSq n x :=
  NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_laplacian_le_iterQ_universal G hconn k x

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (k : Nat) :
    NeuralDecompileCert.TropicalMicroscopeV21.iterQBound G (k + 1) ≤
      NeuralDecompileCert.TropicalMicroscopeV21.iterQBound G k :=
  NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_antitone_step G hconn k

example {n : Nat} (G : NeuralDecompileCert.TropicalMicroscope.SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg G u)
    (Delta Emax Tmax : Int) (hT0 : 0 ≤ Tmax)
    (hT : ∀ u v, u < n → v < n → G.adj u v = true →
      NeuralDecompileCert.TropicalMicroscope.deg G u +
        NeuralDecompileCert.TropicalMicroscope.deg G v -
        NeuralDecompileCert.TropicalMicroscope.commonNbrs G u v ≤ Tmax)
    (hTn : Tmax ≤ Int.ofNat n) (hTD : Tmax ≤ 2 * Delta) (x : Nat → Int) :
    NeuralDecompileCert.TropicalMicroscope.quadFormL2 G x ≤
      2 * NeuralDecompileCert.TropicalMicroscopeV21.decompiledTarget44e
        (NeuralDecompileCert.TropicalMicroscopeV21.q2Bound G) Tmax *
        NeuralDecompileCert.TropicalMicroscope.sumSq n x ∧
    NeuralDecompileCert.TropicalMicroscopeV21.decompiledTarget44e
      (NeuralDecompileCert.TropicalMicroscopeV21.q2Bound G) Tmax ≤
      NeuralDecompileCert.TropicalMicroscope.decompiledTarget44c
        (Int.ofNat n) (2 * Delta) Emax
        (NeuralDecompileCert.TropicalMicroscopeV21.merrisBound G) Tmax ∧
    NeuralDecompileCert.TropicalMicroscope.decompiledTarget44c
      (Int.ofNat n) (2 * Delta) Emax
      (NeuralDecompileCert.TropicalMicroscopeV21.merrisBound G) Tmax ≤
      NeuralDecompileCert.TropicalMicroscope.minInt (Int.ofNat n) (2 * Delta) :=
  NeuralDecompileCert.TropicalMicroscopeV21.decompiled_44e_sound_and_dominates_44c
    G hconn Delta Emax Tmax hT0 hT hTn hTD x

example :
    (∀ u, u < 6 → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2 u) ∧
    (∀ u v, u < 6 → v < 6 →
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2.adj u v = true →
      NeuralDecompileCert.TropicalMicroscope.deg
        NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2 u +
      NeuralDecompileCert.TropicalMicroscope.deg
        NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2 v -
      NeuralDecompileCert.TropicalMicroscope.commonNbrs
        NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2 u v ≤ 6) ∧
    NeuralDecompileCert.TropicalMicroscopeV21.merrisBound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2 = 6 ∧
    NeuralDecompileCert.TropicalMicroscopeV21.q2Bound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2 = 5 ∧
    NeuralDecompileCert.TropicalMicroscopeV21.decompiledTarget44e
      (NeuralDecompileCert.TropicalMicroscopeV21.q2Bound
        NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2) 6 <
    NeuralDecompileCert.TropicalMicroscope.decompiledTarget44c 6 6 6
      (NeuralDecompileCert.TropicalMicroscopeV21.merrisBound
        NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ2) 6 :=
  NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q2_beats_44c

example :
    (∀ u, u < 9 → 1 ≤ NeuralDecompileCert.TropicalMicroscope.deg
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ3 u) ∧
    NeuralDecompileCert.TropicalMicroscopeV21.merrisBound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ3 = 13 ∧
    NeuralDecompileCert.TropicalMicroscopeV21.q2Bound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ3 = 12 ∧
    NeuralDecompileCert.TropicalMicroscopeV21.q3Bound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ3 = 11 ∧
    NeuralDecompileCert.TropicalMicroscopeV21.q3Bound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ3 <
    NeuralDecompileCert.TropicalMicroscopeV21.q2Bound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ3 ∧
    NeuralDecompileCert.TropicalMicroscopeV21.q2Bound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ3 <
    NeuralDecompileCert.TropicalMicroscopeV21.merrisBound
      NeuralDecompileCert.TropicalMicroscopeV21.graphWitness44eQ3 :=
  NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q3_strict_lt_q2

-- 7. Pep T=5 Nonconvex GD/Momentum & Convex Anytime headline claims (6)
example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.NonconvexT5Gd.dualMat z :=
  NeuralDecompileCert.Pep.NonconvexT5Gd.dual_quadForm_nonneg

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.NonconvexT5Mom.dualMat z :=
  NeuralDecompileCert.Pep.NonconvexT5Mom.dual_quadForm_nonneg

example : 869801 * 459729 < 4000000 * 100000 :=
  NeuralDecompileCert.Pep.NonconvexT5Mom.beats_optimal_gd

example : 14 * 349471 < 5000000 * 1 :=
  NeuralDecompileCert.Pep.ConvexAnytimeT5K2.beats_constant_h15

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.ConvexAnytimeT5K5.dualMat z :=
  NeuralDecompileCert.Pep.ConvexAnytimeT5K5.dual_quadForm_nonneg

example : 32 * 259491 < 10000000 * 1 :=
  NeuralDecompileCert.Pep.ConvexAnytimeT5K5.beats_constant_h15

-- 8. v2.2.0 Split-SOS, Nonconvex T=6, Convex Anytime T=3/5/7/10, SC kappa=10/100 & Tropical 4.4f/4.4g/4.4h (22)
example (d : Nat) (M : List (List Int)) (termsA termsB : List (Int × List Int))
    (h_eq : M = NeuralDecompileCert.PepCore.matAdd
      (NeuralDecompileCert.PepCore.buildSosMat d termsA)
      (NeuralDecompileCert.PepCore.buildSosMat d termsB))
    (h_lenA : NeuralDecompileCert.PepCore.allTermsLen d termsA = true)
    (h_posA : NeuralDecompileCert.PepCore.allTermsNonneg termsA = true)
    (h_lenB : NeuralDecompileCert.PepCore.allTermsLen d termsB = true)
    (h_posB : NeuralDecompileCert.PepCore.allTermsNonneg termsB = true) :
    ∀ (z : List Int), 0 ≤ NeuralDecompileCert.PepCore.quadForm M z :=
  NeuralDecompileCert.PepCore.quadForm_nonneg_of_split_sos_cert
    d M termsA termsB h_eq h_lenA h_posA h_lenB h_posB

example : (16 * 1000000) * (16 * 1000000) < 3 * (9237605 * 9237605) :=
  NeuralDecompileCert.Pep.opt_gd_t6_ub_sound

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.NonconvexT6Mom.dualMat z :=
  NeuralDecompileCert.Pep.NonconvexT6Mom.dual_quadForm_nonneg

example : 10237605 * 976557 < 10000000 * 1000000 :=
  NeuralDecompileCert.Pep.NonconvexT6Mom.beats_optimal_gd

example : 2231371 * 406101 < 10000000 * 100000 :=
  NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_silver_t3

example : 3853699 * 13207 < 625000 * 100000 :=
  NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.beats_v21_gd_anytime

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.dualMat z :=
  NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.dual_quadForm_nonneg

example : 5867900 * 68017 < 5000000 * 100000 :=
  NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.beats_silver_t7

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.dualMat z :=
  NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.dual_quadForm_nonneg

example : 778008 * 55719 < 10000000 * 10000 :=
  NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_const_gd145_sc

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.dualMat z :=
  NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.dual_quadForm_nonneg

example : 6795 * 41843 < 5000000 * 100 :=
  NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.beats_silver_t15

example : ∀ (z : List Int),
    0 ≤ NeuralDecompileCert.PepCore.quadForm
      NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.dualMat z :=
  NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.dual_quadForm_nonneg

example : 346311 * 23999 < 1250000 * 10000 :=
  NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_const_gd15_sc100

example (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hv : ∀ i, i < n → 0 < v i)
    (hub : ∀ i, i < n → q * NeuralDecompileCert.TropicalMicroscopeV22F.matVecNat n M v i ≤ p * v i)
    (x : Nat → Int) :
    Int.ofNat q * NeuralDecompileCert.TropicalMicroscopeV22F.quadFormInt n M x ≤
      Int.ofNat p * NeuralDecompileCert.TropicalMicroscopeV22F.normSqInt n x :=
  NeuralDecompileCert.TropicalMicroscopeV22F.cw_quad_upper_sound n M v p q hsym hv hub x

example (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (hub : ∀ j, j < n →
      q * NeuralDecompileCert.TropicalMicroscopeV22F.matVecNat n
        (NeuralDecompileCert.TropicalMicroscopeV22F.matMulNat n A A) v j ≤ p * v j) :
    ∀ i, i < n →
      q * NeuralDecompileCert.TropicalMicroscopeV22F.matVecNat n
        (NeuralDecompileCert.TropicalMicroscopeV22F.matMulNat n A A)
        (NeuralDecompileCert.TropicalMicroscopeV22F.matVecNat n A v) i ≤
      p * NeuralDecompileCert.TropicalMicroscopeV22F.matVecNat n A v i :=
  NeuralDecompileCert.TropicalMicroscopeV22F.cw_a2_step1_upper_monotone n A v p q hub

example : 53 * 3 < 23 * 7 ∧ 23 * 1 < 8 * 3 ∧ 8 * 9 < 73 * 1 ∧ 73 < 9 * 9 :=
  NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_strict_sandwich_beats_v21_rmax

example (n : Nat) (c : Nat → Nat) (x : Nat → Int) :
    (NeuralDecompileCert.TropicalMicroscopeV22G.sumInt n fun i =>
      NeuralDecompileCert.TropicalMicroscopeV22G.sumInt n fun j =>
        Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j))) +
    2 * ((NeuralDecompileCert.TropicalMicroscopeV22G.sumInt n fun i => Int.ofNat (c i) * x i) *
         (NeuralDecompileCert.TropicalMicroscopeV22G.sumInt n fun j => Int.ofNat (c j) * x j)) =
    2 * Int.ofNat (NeuralDecompileCert.TropicalMicroscopeV22G.sumNat n c) *
      (NeuralDecompileCert.TropicalMicroscopeV22G.sumInt n fun i => Int.ofNat (c i) * (x i * x i)) :=
  NeuralDecompileCert.TropicalMicroscopeV22G.clique_edgeSum_eq_lagrange n c x

example (n : Nat) (A : Nat → Nat → Nat) (dScale : Nat)
    (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat)
    (hrem_sym : ∀ i j, i < n → j < n → rem i j = rem j i)
    (hrem_diag : ∀ i, i < n → rem i i = 0)
    (hsplit : ∀ i j, i < n → j < n → i ≠ j →
      dScale * A i j = NeuralDecompileCert.TropicalMicroscopeV22G.cliqueCov cliques i j + rem i j)
    (v : Nat → Nat) (p q : Nat)
    (hv : ∀ i, i < n → 0 < v i)
    (hub : ∀ i, i < n →
      q * NeuralDecompileCert.TropicalMicroscopeV22G.matVecNat n
        (NeuralDecompileCert.TropicalMicroscopeV22G.deflatedMat n cliques rem) v i ≤ p * v i)
    (x : Nat → Int) :
    Int.ofNat q * (Int.ofNat dScale *
      NeuralDecompileCert.TropicalMicroscopeV22G.laplacianEdgeSum n A x) ≤
    2 * (Int.ofNat p * NeuralDecompileCert.TropicalMicroscopeV22G.normSqInt n x) :=
  NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_cw_cliqueDeflated_upper
    n A dScale cliques rem hrem_sym hrem_diag hsplit v p q hv hub x

example (n : Nat) (A : Nat → Nat → Nat) (d : Nat → Nat) (dScale : Nat)
    (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat)
    (hrem_sym : ∀ i j, i < n → j < n → rem i j = rem j i)
    (hrem_diag : ∀ i, i < n → rem i i = 0)
    (hsplit : ∀ i j, i < n → j < n → i ≠ j →
      dScale * A i j = NeuralDecompileCert.TropicalMicroscopeV22H.cliqueCov cliques i j + rem i j)
    (v : Nat → Nat) (p q : Nat)
    (hv : ∀ i, i < n → 0 < v i)
    (hub : ∀ i, i < n →
      q * NeuralDecompileCert.TropicalMicroscopeV22H.matVecNat n
        (NeuralDecompileCert.TropicalMicroscopeV22H.deflatedMat n cliques rem) v i ≤
      p * (d i * v i))
    (x : Nat → Int) :
    Int.ofNat (q * dScale) * NeuralDecompileCert.TropicalMicroscopeV22H.laplacianEdgeSum n A x ≤
    2 * (Int.ofNat p * NeuralDecompileCert.TropicalMicroscopeV22H.degNormSqInt n d x) :=
  NeuralDecompileCert.TropicalMicroscopeV22H.norm_laplacian_cw_cliqueDeflated_upper
    n A d dScale cliques rem hrem_sym hrem_diag hsplit v p q hv hub x

example (n : Nat) (A : Nat → Nat → Nat) (p q : Nat)
    (hA_sym : ∀ i j, i < n → j < n → A i j = A j i)
    (hA_diag : ∀ i, i < n → A i i = 0)
    (hvol : 0 < NeuralDecompileCert.TropicalMicroscopeV22H.volNat n A)
    (hub : ∀ x : Nat → Int,
      Int.ofNat q * NeuralDecompileCert.TropicalMicroscopeV22H.laplacianEdgeSum n A x ≤
      2 * (Int.ofNat p * NeuralDecompileCert.TropicalMicroscopeV22H.degNormSqInt n
        (NeuralDecompileCert.TropicalMicroscopeV22H.degNat n A) x))
    (ind : Nat → Bool)
    (hind : NeuralDecompileCert.TropicalMicroscopeV22H.IsIndepSet n A ind) :
    p * NeuralDecompileCert.TropicalMicroscopeV22H.indVolNat n A ind ≤
      (p - q) * NeuralDecompileCert.TropicalMicroscopeV22H.volNat n A :=
  NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_indep_vol_bound
    n A p q hA_sym hA_diag hvol hub ind hind

example (n : Nat) (A : Nat → Nat → Nat) (p q c : Nat) (col : Nat → Nat)
    (hA_sym : ∀ i j, i < n → j < n → A i j = A j i)
    (hA_diag : ∀ i, i < n → A i i = 0)
    (hvol : 0 < NeuralDecompileCert.TropicalMicroscopeV22H.volNat n A)
    (hub : ∀ x : Nat → Int,
      Int.ofNat q * NeuralDecompileCert.TropicalMicroscopeV22H.laplacianEdgeSum n A x ≤
      2 * (Int.ofNat p * NeuralDecompileCert.TropicalMicroscopeV22H.degNormSqInt n
        (NeuralDecompileCert.TropicalMicroscopeV22H.degNat n A) x))
    (hcol : NeuralDecompileCert.TropicalMicroscopeV22H.ProperColoring n A c col) :
    p ≤ c * (p - q) :=
  NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_chromatic_lower_bound
    n A p q c col hA_sym hA_diag hvol hub hcol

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

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_a2_weighted_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_a2_weighted_bound

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sVec_le_hong_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sVec_le_hong_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.decompiled_44a_sound_and_dominates_hong_perron' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.decompiled_44a_sound_and_dominates_hong_perron

/-- info: 'NeuralDecompileCert.TropicalMicroscope.weighted_mantel_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.weighted_mantel_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_nosal_trifree_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_nosal_trifree_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.decompiled_44b_sound_and_dominates_hong_perron' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.decompiled_44b_sound_and_dominates_hong_perron

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_merris_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_merris_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_das_trilap_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_das_trilap_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.decompiled_44c_sound_and_dominates_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.decompiled_44c_sound_and_dominates_universal

/-- info: 'NeuralDecompileCert.PepCore.quadForm_nonneg_of_sos_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_nonneg_of_sos_cert

/-- info: 'NeuralDecompileCert.PepCore.weightedSumPairs_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.weightedSumPairs_nonneg

/-- info: 'NeuralDecompileCert.PepCore.min_sq_le_weightedSqSum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.min_sq_le_weightedSqSum

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.beats_silver_t3_at_K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.beats_silver_t3_at_K

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_iterA2_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_iterA2_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_antitone_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_antitone_step

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.rMax_le_qMax_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.rMax_le_qMax_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.witness_44d_strict_improvement' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.witness_44d_strict_improvement

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.quadFormL_le_quadFormQ_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.quadFormL_le_quadFormQ_abs

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_laplacian_le_iterQ_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_laplacian_le_iterQ_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_antitone_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_antitone_step

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.decompiled_44e_sound_and_dominates_44c' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.decompiled_44e_sound_and_dominates_44c

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q2_beats_44c' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q2_beats_44c

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q3_strict_lt_q2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q3_strict_lt_q2

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.beats_constant_h15
/-- info: 'NeuralDecompileCert.PepCore.quadForm_nonneg_of_split_sos_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_nonneg_of_split_sos_cert

/-- info: 'NeuralDecompileCert.Pep.opt_gd_t6_ub_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.opt_gd_t6_ub_sound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_silver_t3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_silver_t3

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.beats_v21_gd_anytime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.beats_v21_gd_anytime

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.beats_silver_t7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.beats_silver_t7

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_const_gd145_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_const_gd145_sc

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_const_gd15_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_const_gd15_sc100

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_quad_upper_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_quad_upper_sound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_a2_step1_upper_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_a2_step1_upper_monotone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_strict_sandwich_beats_v21_rmax' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_strict_sandwich_beats_v21_rmax

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.clique_edgeSum_eq_lagrange' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.clique_edgeSum_eq_lagrange

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_cw_cliqueDeflated_upper' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_cw_cliqueDeflated_upper

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.norm_laplacian_cw_cliqueDeflated_upper' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.norm_laplacian_cw_cliqueDeflated_upper

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_indep_vol_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_indep_vol_bound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_chromatic_lower_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_chromatic_lower_bound
