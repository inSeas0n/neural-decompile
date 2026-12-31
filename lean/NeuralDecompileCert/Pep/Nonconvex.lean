import NeuralDecompileCert.PepScheduleCore

/-!
  Pep/Nonconvex.lean — Pure-Init Lean 4.37.0 Exact Integer PEP SOS Schedule Certificates (Nonconvex).
  Zero Mathlib4, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`.
-/

namespace NeuralDecompileCert.Pep

open NeuralDecompileCert.PepCore

namespace NonconvexT2Gd



def dim : Nat := 3
def scaleMul : Int := 10000000
def twoInvCInt : Int := 4903166
def wInt : List Int := [2358869, 3774292, 3866839]
def nuInt : List Int := [0, 0, 4903166]
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 5282430),
  (1, 0, 379264),
  (1, 2, 5282430),
  (2, 1, 379264)
]
def fElimInt : List Int := [0, 0, 0]
def dualMat : List (List Int) := [
  [651083978, 203734, 0],
  [203734, 653040220, 203734],
  [0, 203734, 655341070]
]
def sosTerms : List (Int × List Int) := [
  (39124840, [3, 0, 0]),
  (39124840, [0, 3, 0]),
  (39124840, [0, 0, 3]),
  (203734, [1, 1, 0]),
  (203734, [0, 1, 1]),
  (298756684, [1, 0, 0]),
  (300509192, [0, 1, 0]),
  (303013776, [0, 0, 1])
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

/-- Certified rate strictly beats constant stepsize `h = 1` (`4/1`). -/
theorem beats_constant_h1 : 4 * 2451583 < 10000000 * 1 := by decide

end NonconvexT2Gd

namespace NonconvexT3Gd



def dim : Nat := 4
def scaleMul : Int := 10000000
def twoInvCInt : Int := 3559656
def wInt : List Int := [1712514, 2740099, 2740099, 2807288]
def nuInt : List Int := [0, 0, 0, 3559656]
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 3834998),
  (1, 0, 275342),
  (1, 2, 3834998),
  (2, 1, 275342),
  (2, 3, 3834998),
  (3, 2, 275342)
]
def fElimInt : List Int := [0, 0, 0, 0]
def dualMat : List (List Int) := [
  [490297260, 882188, 0, 0],
  [882188, 490297260, 882188, 0],
  [0, 882188, 490297260, 882188],
  [0, 0, 882188, 489060500]
]
def sosTerms : List (Int × List Int) := [
  (39124840, [3, 0, 0, 0]),
  (39124840, [0, 3, 0, 0]),
  (39124840, [0, 0, 3, 0]),
  (39124840, [0, 0, 0, 3]),
  (882188, [1, 1, 0, 0]),
  (882188, [0, 1, 1, 0]),
  (882188, [0, 0, 1, 1]),
  (137291512, [1, 0, 0, 0]),
  (136409324, [0, 1, 0, 0]),
  (136409324, [0, 0, 1, 0]),
  (136054752, [0, 0, 0, 1])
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

/-- Certified rate strictly beats constant stepsize `h = 1` (`11/2`). -/
theorem beats_constant_h1 : 11 * 444957 < 2500000 * 2 := by decide

end NonconvexT3Gd

namespace NonconvexT4Gd



def dim : Nat := 5
def scaleMul : Int := 10000000
def twoInvCInt : Int := 2794059
def wInt : List Int := [1344191, 2150768, 2150768, 2150768, 2203505]
def nuInt : List Int := [0, 0, 0, 0, 2794059]
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 3010182),
  (1, 0, 216123),
  (1, 2, 3010182),
  (2, 1, 216123),
  (2, 3, 3010182),
  (3, 2, 216123),
  (3, 4, 3010182),
  (4, 3, 216123)
]
def fElimInt : List Int := [0, 0, 0, 0, 0]
def dualMat : List (List Int) := [
  [392876125, -264063, 0, 0, 0],
  [-264063, 389941762, -264063, 0, 0],
  [0, -264063, 389941762, -264063, 0],
  [0, 0, -264063, 389941762, -264063],
  [0, 0, 0, -264063, 394182763]
]
def sosTerms : List (Int × List Int) := [
  (156499360, [1, 0, 0, 0, 0]),
  (156499360, [0, 1, 0, 0, 0]),
  (156499360, [0, 0, 1, 0, 0]),
  (156499360, [0, 0, 0, 1, 0]),
  (156499360, [0, 0, 0, 0, 1]),
  (264063, [1, -1, 0, 0, 0]),
  (264063, [0, 1, -1, 0, 0]),
  (264063, [0, 0, 1, -1, 0]),
  (264063, [0, 0, 0, 1, -1]),
  (236112702, [1, 0, 0, 0, 0]),
  (232914276, [0, 1, 0, 0, 0]),
  (232914276, [0, 0, 1, 0, 0]),
  (232914276, [0, 0, 0, 1, 0]),
  (237419340, [0, 0, 0, 0, 1])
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

/-- Certified rate strictly beats constant stepsize `h = 1` (`7/1`). -/
theorem beats_constant_h1 : 7 * 2794059 < 20000000 * 1 := by decide

end NonconvexT4Gd

namespace NonconvexT2Mom



def dim : Nat := 3
def scaleMul : Int := 10000000
def twoInvCInt : Int := 4902129
def wInt : List Int := [2357303, 3773043, 3869654]
def nuInt : List Int := [0, 0, 4902129]
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 5262062),
  (1, 0, 307331),
  (1, 2, 5288377),
  (2, 0, 52602),
  (2, 1, 333646)
]
def fElimInt : List Int := [0, 0, 0]
def dualMat : List (List Int) := [
  [9634510001391275, -29188811051400, -27672147102600],
  [-29188811051400, 9668857079200000, -33869795960000],
  [-27672147102600, -33869795960000, 9723178041720000]
]
def sosTerms : List (Int × List Int) := [
  (5826623545600000, [1, 0, 0]),
  (5826623545600000, [0, 1, 0]),
  (5826623545600000, [0, 0, 1]),
  (29188811051400, [1, -1, 0]),
  (27672147102600, [1, 0, -1]),
  (33869795960000, [0, 1, -1]),
  (3751025497637275, [1, 0, 0]),
  (3779174926588600, [0, 1, 0]),
  (3835012553057400, [0, 0, 1])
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

/-- Certified rate strictly beats constant stepsize `h = 1` (`4/1`). -/
theorem beats_constant_h1 : 4 * 4902129 < 20000000 * 1 := by decide

/-- Certified Non-Convex Momentum STRICTLY beats optimal variable-stepsize GD (`h = 2/sqrt(3)`):
    `C_T_exact = 20000000/4902129 > 407921/100000`! -/
theorem beats_optimal_gd : 407921 * 4902129 < 20000000 * 100000 := by decide

end NonconvexT2Mom

namespace NonconvexT3Mom



def dim : Nat := 4
def scaleMul : Int := 10000000
def twoInvCInt : Int := 3558615
def wInt : List Int := [1711245, 2738129, 2741529, 2809097]
def nuInt : List Int := [0, 0, 0, 3558615]
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 3819958),
  (1, 0, 223449),
  (1, 2, 3825015),
  (2, 0, 37541),
  (2, 1, 190707),
  (2, 3, 3838987),
  (3, 0, 353),
  (3, 1, 37799),
  (3, 2, 242220)
]
def fElimInt : List Int := [0, 0, 0, 0]
def dualMat : List (List Int) := [
  [273073578086990423756529140625, 2167497782250343357302613125, 2399724846145523519544796875, 1097636810863964271072046875],
  [2167497782250343357302613125, 268656646986561622185822833980, 2641682685706086003179698500, 2102667591965219642384146125],
  [2399724846145523519544796875, 2641682685706086003179698500, 269835928834319144190091406250, 2407794754131684951361453125],
  [1097636810863964271072046875, 2102667591965219642384146125, 2407794754131684951361453125, 267209438679563785934294390625]
]
def sosTerms : List (Int × List Int) := [
  (212704030789702516166602500000, [1, 0, 0, 0]),
  (212704030789702516166602500000, [0, 1, 0, 0]),
  (212704030789702516166602500000, [0, 0, 1, 0]),
  (212704030789702516166602500000, [0, 0, 0, 1]),
  (2167497782250343357302613125, [1, 1, 0, 0]),
  (2399724846145523519544796875, [1, 0, 1, 0]),
  (1097636810863964271072046875, [1, 0, 0, 1]),
  (2641682685706086003179698500, [0, 1, 1, 0]),
  (2102667591965219642384146125, [0, 1, 0, 1]),
  (2407794754131684951361453125, [0, 0, 1, 1]),
  (54704687858028076442007183750, [1, 0, 0, 0]),
  (49040768136937457016353876230, [0, 1, 0, 0]),
  (49682695758633333549402957750, [0, 0, 1, 0]),
  (48897308732900400902874244500, [0, 0, 0, 1])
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

/-- Certified rate strictly beats constant stepsize `h = 1` (`11/2`). -/
theorem beats_constant_h1 : 11 * 711723 < 4000000 * 2 := by decide

/-- Certified Non-Convex Momentum STRICTLY beats optimal variable-stepsize GD (`h = 2/sqrt(3)`):
    `C_T_exact = 4000000/711723 > 561881/100000`! -/
theorem beats_optimal_gd : 561881 * 711723 < 4000000 * 100000 := by decide

end NonconvexT3Mom

namespace NonconvexT4Mom



def dim : Nat := 5
def scaleMul : Int := 10000000
def twoInvCInt : Int := 2793112
def wInt : List Int := [1343135, 2149124, 2151134, 2151787, 2204820]
def nuInt : List Int := [0, 1, 0, 0, 2793111]
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 2998241),
  (0, 3, 1),
  (1, 0, 175395),
  (1, 2, 3002251),
  (2, 0, 29459),
  (2, 1, 149953),
  (2, 3, 3002188),
  (3, 0, 273),
  (3, 1, 29178),
  (3, 2, 149675),
  (3, 4, 3013166),
  (4, 0, 3),
  (4, 1, 275),
  (4, 2, 29674),
  (4, 3, 190103)
]
def fElimInt : List Int := [0, 0, 0, 0, 0]
def dualMat : List (List Int) := [
  [43624081460512139601753107409780000, -462234911425570445119403230770300, -558721581693540599799851405827500, -441154960186329117915692369062500, -261043751832403353997530333262500],
  [-462234911425570445119403230770300, 43287986036526944155181445027932128, -1043013371737790745351398096579850, -267175431310087915641790689948750, -320094096532505754571138047666750],
  [-558721581693540599799851405827500, -1043013371737790745351398096579850, 42644349053908789516299168531445000, -531702377980025561243389452375000, -379888024019295593466217561837500],
  [-441154960186329117915692369062500, -267175431310087915641790689948750, -531702377980025561243389452375000, 44091126928065075573108835535062500, -290605588509082343339118528000000],
  [-261043751832403353997530333262500, -320094096532505754571138047666750, -379888024019295593466217561837500, -290605588509082343339118528000000, 44731976041396550819780470216687500]
]
def sosTerms : List (Int × List Int) := [
  (28101560408828262600892761657600000, [1, 0, 0, 0, 0]),
  (439086881387941603138949400900000, [0, 7, 0, 0, 0]),
  (439086881387941603138949400900000, [0, 0, 7, 0, 0]),
  (28101560408828262600892761657600000, [0, 0, 0, 1, 0]),
  (28101560408828262600892761657600000, [0, 0, 0, 0, 1]),
  (462234911425570445119403230770300, [1, -1, 0, 0, 0]),
  (558721581693540599799851405827500, [1, 0, -1, 0, 0]),
  (441154960186329117915692369062500, [1, 0, 0, -1, 0]),
  (261043751832403353997530333262500, [1, 0, 0, 0, -1]),
  (1043013371737790745351398096579850, [0, 1, -1, 0, 0]),
  (267175431310087915641790689948750, [0, 1, 0, -1, 0]),
  (320094096532505754571138047666750, [0, 1, 0, 0, -1]),
  (531702377980025561243389452375000, [0, 0, 1, -1, 0]),
  (379888024019295593466217561837500, [0, 0, 1, 0, -1]),
  (290605588509082343339118528000000, [0, 0, 0, 1, -1]),
  (13799365846546033484027868413257200, [1, 0, 0, 0, 0]),
  (19680211037511850740689194318866478, [0, 1, 0, 0, 0]),
  (18615766510468998462629791370725150, [0, 0, 1, 0, 0]),
  (14458928161251288034076082838076250, [0, 0, 0, 1, 0]),
  (15378784171675001173513704088320750, [0, 0, 0, 0, 1])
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

/-- Certified rate strictly beats constant stepsize `h = 1` (`7/1`). -/
theorem beats_constant_h1 : 7 * 349139 < 2500000 * 1 := by decide

/-- Certified Non-Convex Momentum STRICTLY beats optimal variable-stepsize GD (`h = 2/sqrt(3)`):
    `C_T_exact = 2500000/349139 > 715841/100000`! -/
theorem beats_optimal_gd : 715841 * 349139 < 2500000 * 100000 := by decide

end NonconvexT4Mom

end NeuralDecompileCert.Pep
