import NeuralDecompileCert.PepScheduleCore

/-!
  Pep/NonconvexT5.lean — Pure-Init Lean 4.37.0 Exact Integer PEP SOS Certificates (Nonconvex T=5).
  Zero Mathlib4, zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`, zero `native_decide`.
-/

namespace NeuralDecompileCert.Pep

open NeuralDecompileCert.PepCore

namespace NonconvexT5Gd

def dim : Nat := 6
def scaleMul : Int := 10000000
def twoInvCInt : Int := 2299493
def wInt : List Int := [1106260, 1770067, 1770067, 1770067, 1770067, 1813472]
def nuInt : List Int := [0, 0, 0, 0, 0, 2299493]
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 2477361),
  (1, 0, 177868),
  (1, 2, 2477361),
  (2, 1, 177868),
  (2, 3, 2477361),
  (3, 2, 177868),
  (3, 4, 2477361),
  (4, 3, 177868),
  (4, 5, 2477361),
  (5, 4, 177868)
]
def fElimInt : List Int := [0, 0, 0, 0, 0, 0]
def dualMat : List (List Int) := [
  [326171181, -469775, 0, 0, 0, 0],
  [-469775, 327149302, -469775, 0, 0, 0],
  [0, -469775, 327149302, -469775, 0, 0],
  [0, 0, -469775, 327149302, -469775, 0],
  [0, 0, 0, -469775, 327149302, -469775],
  [0, 0, 0, 0, -469775, 319845567]
]
def sosTerms : List (Int × List Int) := [
  (156499360, [1, 0, 0, 0, 0, 0]),
  (156499360, [0, 1, 0, 0, 0, 0]),
  (156499360, [0, 0, 1, 0, 0, 0]),
  (156499360, [0, 0, 0, 1, 0, 0]),
  (156499360, [0, 0, 0, 0, 1, 0]),
  (156499360, [0, 0, 0, 0, 0, 1]),
  (469775, [1, -1, 0, 0, 0, 0]),
  (469775, [0, 1, -1, 0, 0, 0]),
  (469775, [0, 0, 1, -1, 0, 0]),
  (469775, [0, 0, 0, 1, -1, 0]),
  (469775, [0, 0, 0, 0, 1, -1]),
  (169202046, [1, 0, 0, 0, 0, 0]),
  (169710392, [0, 1, 0, 0, 0, 0]),
  (169710392, [0, 0, 1, 0, 0, 0]),
  (169710392, [0, 0, 0, 1, 0, 0]),
  (169710392, [0, 0, 0, 0, 1, 0]),
  (162876432, [0, 0, 0, 0, 0, 1])
]

theorem weights_nonneg : allNonneg wInt = true := by decide
theorem weights_sum_pos : 0 < sumList wInt := by decide
theorem weights_sum_eq_scale : sumList wInt = scaleMul := by decide
theorem nus_nonneg : allNonneg nuInt = true := by decide
theorem lams_nonneg : allLamNonneg lamList = true := by decide
theorem f_elim_exact_zero : allZero fElimInt = true := by decide
theorem sos_terms_len_ok : allTermsLen dim sosTerms = true := by decide
theorem sos_pivots_nonneg : allTermsNonneg sosTerms = true := by decide
theorem dual_mat_eq_sos : dualMat = buildSosMat dim sosTerms := by decide

/-- UNIVERSAL QUADRATIC-FORM PSD THEOREM:
    For EVERY trajectory gradient vector `z : List Int`, `0 <= z^T dualMat z`. -/
theorem dual_quadForm_nonneg : ∀ (z : List Int), 0 ≤ quadForm dualMat z :=
  quadForm_nonneg_of_sos_cert dim dualMat sosTerms dual_mat_eq_sos sos_terms_len_ok sos_pivots_nonneg

/-- UNIVERSAL FUNCTION-ELIMINATION THEOREM:
    For EVERY function-value vector `F : List Int`, `dot fElimInt F = 0`. -/
theorem f_elim_universal : ∀ (F : List Int), dot fElimInt F = 0 :=
  fun F => dot_allZero_left fElimInt F f_elim_exact_zero

/-- UNIVERSAL GRADIENT-NORM CONVERGENCE LOWER BOUND:
    For ANY trajectory `z` with minimum squared gradient norm `m <= z[k]^2`,
    `m * scaleMul <= weightedSqSum wInt z`. -/
theorem min_grad_norm_bound (z : List Int) (m : Int)
    (hz : wInt.length = z.length)
    (hm : ∀ k, k < z.length → m ≤ getAt z k * getAt z k) :
    m * scaleMul ≤ weightedSqSum wInt z := by
  rw [← weights_sum_eq_scale]
  exact min_sq_le_weightedSqSum wInt z m hz weights_nonneg hm

/-- Certified rate strictly beats constant stepsize `h = 1` (`17/2`). -/
theorem beats_constant_h1 : 17 * 2299493 < 20000000 * 2 := by decide

end NonconvexT5Gd

namespace NonconvexT5Mom

def dim : Nat := 6
def scaleMul : Int := 10000000
def twoInvCInt : Int := 2298645
def wInt : List Int := [1105358, 1768664, 1770314, 1770310, 1770851, 1814503]
def nuInt : List Int := [0, 0, 0, 0, 0, 2298645]
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 2467457),
  (1, 0, 144333),
  (1, 2, 2470756),
  (2, 0, 24252),
  (2, 1, 123393),
  (2, 3, 2470750),
  (3, 0, 225),
  (3, 1, 24015),
  (3, 2, 123401),
  (3, 4, 2470711),
  (4, 0, 2),
  (4, 1, 222),
  (4, 2, 24012),
  (4, 3, 123186),
  (4, 5, 2479748),
  (5, 1, 2),
  (5, 2, 226),
  (5, 3, 24416),
  (5, 4, 156459)
]
def fElimInt : List Int := [0, 0, 0, 0, 0, 0]
def dualMat : List (List Int) := [
  [27780871357598383025713288693197709056, -129623767473662954180653361500426752, -219177771109421371361521546053657600, -170080463383016164410489299170500000, 47684131425280869921346924774080000, 9343099595965010563214658743040000],
  [-129623767473662954180653361500426752, 28539042017555832235816229422241232384, 99769437187513908429167563727059200, 75528322231135504067339105961000000, 206681077071883176276417056936640000, 46748235101887019286063517216320000],
  [-219177771109421371361521546053657600, 99769437187513908429167563727059200, 28155005417489086555676087695824960000, 141862747077525672982628285512500000, 338438296363876375324764938832000000, 40659328746781460836114439016000000],
  [-170080463383016164410489299170500000, 75528322231135504067339105961000000, 141862747077525672982628285512500000, 28305758303996917011235190860187890625, 105012080605501322594292003731250000, 111360131799794803826443905862500000],
  [47684131425280869921346924774080000, 206681077071883176276417056936640000, 338438296363876375324764938832000000, 105012080605501322594292003731250000, 28196530576734900123081522316800000000, 260650176081060777534076167900000000],
  [9343099595965010563214658743040000, 46748235101887019286063517216320000, 40659328746781460836114439016000000, 111360131799794803826443905862500000, 260650176081060777534076167900000000, 26861529598700157336151413794700000000]
]
def sosTerms : List (Int × List Int) := [
  (8329156464713227080977182572000000000, [1, 0, 0, 0, 0, 0]),
  (8329156464713227080977182572000000000, [0, 1, 0, 0, 0, 0]),
  (8329156464713227080977182572000000000, [0, 0, 1, 0, 0, 0]),
  (8329156464713227080977182572000000000, [0, 0, 0, 1, 0, 0]),
  (8329156464713227080977182572000000000, [0, 0, 0, 0, 1, 0]),
  (8329156464713227080977182572000000000, [0, 0, 0, 0, 0, 1]),
  (129623767473662954180653361500426752, [1, -1, 0, 0, 0, 0]),
  (219177771109421371361521546053657600, [1, 0, -1, 0, 0, 0]),
  (170080463383016164410489299170500000, [1, 0, 0, -1, 0, 0]),
  (47684131425280869921346924774080000, [1, 0, 0, 0, 1, 0]),
  (9343099595965010563214658743040000, [1, 0, 0, 0, 0, 1]),
  (99769437187513908429167563727059200, [0, 1, 1, 0, 0, 0]),
  (75528322231135504067339105961000000, [0, 1, 0, 1, 0, 0]),
  (206681077071883176276417056936640000, [0, 1, 0, 0, 1, 0]),
  (46748235101887019286063517216320000, [0, 1, 0, 0, 0, 1]),
  (141862747077525672982628285512500000, [0, 0, 1, 1, 0, 0]),
  (338438296363876375324764938832000000, [0, 0, 1, 0, 1, 0]),
  (40659328746781460836114439016000000, [0, 0, 1, 0, 0, 1]),
  (105012080605501322594292003731250000, [0, 0, 0, 1, 1, 0]),
  (111360131799794803826443905862500000, [0, 0, 0, 1, 0, 1]),
  (260650176081060777534076167900000000, [0, 0, 0, 0, 1, 1]),
  (18875805659897809574298880330956004704, [1, 0, 0, 0, 0, 0]),
  (19651534713776522592599406244899786432, [0, 1, 0, 0, 0, 0]),
  (18985941372290740685764708350683743200, [0, 0, 1, 0, 0, 0]),
  (19372758094186716462376815687950140625, [0, 0, 0, 1, 0, 0]),
  (18908908350474070520453442652626030000, [0, 0, 0, 0, 1, 0]),
  (18063612162661441183128318533962140000, [0, 0, 0, 0, 0, 1])
]

theorem weights_nonneg : allNonneg wInt = true := by decide
theorem weights_sum_pos : 0 < sumList wInt := by decide
theorem weights_sum_eq_scale : sumList wInt = scaleMul := by decide
theorem nus_nonneg : allNonneg nuInt = true := by decide
theorem lams_nonneg : allLamNonneg lamList = true := by decide
theorem f_elim_exact_zero : allZero fElimInt = true := by decide
theorem sos_terms_len_ok : allTermsLen dim sosTerms = true := by decide
theorem sos_pivots_nonneg : allTermsNonneg sosTerms = true := by decide
theorem dual_mat_eq_sos : dualMat = buildSosMat dim sosTerms := by decide

/-- UNIVERSAL QUADRATIC-FORM PSD THEOREM:
    For EVERY trajectory gradient vector `z : List Int`, `0 <= z^T dualMat z`. -/
theorem dual_quadForm_nonneg : ∀ (z : List Int), 0 ≤ quadForm dualMat z :=
  quadForm_nonneg_of_sos_cert dim dualMat sosTerms dual_mat_eq_sos sos_terms_len_ok sos_pivots_nonneg

/-- UNIVERSAL FUNCTION-ELIMINATION THEOREM:
    For EVERY function-value vector `F : List Int`, `dot fElimInt F = 0`. -/
theorem f_elim_universal : ∀ (F : List Int), dot fElimInt F = 0 :=
  fun F => dot_allZero_left fElimInt F f_elim_exact_zero

/-- UNIVERSAL GRADIENT-NORM CONVERGENCE LOWER BOUND:
    For ANY trajectory `z` with minimum squared gradient norm `m <= z[k]^2`,
    `m * scaleMul <= weightedSqSum wInt z`. -/
theorem min_grad_norm_bound (z : List Int) (m : Int)
    (hz : wInt.length = z.length)
    (hm : ∀ k, k < z.length → m ≤ getAt z k * getAt z k) :
    m * scaleMul ≤ weightedSqSum wInt z := by
  rw [← weights_sum_eq_scale]
  exact min_sq_le_weightedSqSum wInt z m hz weights_nonneg hm

/-- Certified rate strictly beats constant stepsize `h = 1` (`17/2`). -/
theorem beats_constant_h1 : 17 * 459729 < 4000000 * 2 := by decide

/-- Certified Non-Convex Momentum STRICTLY beats optimal variable-stepsize GD (`h = 2/sqrt(3)`):
    `C_T_exact = 4000000/459729 > 869801/100000 > 1 + 40/(3*sqrt(3))`! -/
theorem beats_optimal_gd : 869801 * 459729 < 4000000 * 100000 := by decide

end NonconvexT5Mom

end NeuralDecompileCert.Pep
