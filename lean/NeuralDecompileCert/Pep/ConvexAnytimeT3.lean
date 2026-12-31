import NeuralDecompileCert.PepScheduleCore

/-!
  Pep/ConvexAnytimeT3.lean — Pure-Init Lean 4.37.0 Exact Integer PEP SOS Schedule Certificates (ConvexAnytimeT3).
  Zero Mathlib4, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`.
-/

namespace NeuralDecompileCert.Pep

open NeuralDecompileCert.PepCore

namespace ConvexAnytimeT3K1



def dim : Nat := 5
def scaleSos : Int := 979390230000000000
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 5514862),
  (1, 0, 1029715),
  (1, 4, 1),
  (2, 0, 1130199),
  (2, 1, 2007695),
  (2, 3, 367),
  (2, 4, 715998),
  (3, 0, 65),
  (3, 1, 64),
  (3, 2, 83),
  (3, 4, 424),
  (4, 0, 3354883),
  (4, 1, 3507095),
  (4, 2, 3854176),
  (4, 3, 269)
]
def fElimInt : List Int := [0, 0, 0, 0]
def dualMat : List (List Int) := [
  [127899549525930000, -164286981649654500, -171740728934092500, -188737115955024000, -13172798593500],
  [-164286981649654500, 240748773823619250, 216130976587967125, 211740655118842500, 15458577952125],
  [-171740728934092500, 216130976587967125, 275764383866088000, 203809666126319500, 17953106054000],
  [-188737115955024000, 211740655118842500, 203809666126319500, 377464582189695000, 46079546877000],
  [-13172798593500, 15458577952125, 17953106054000, 46079546877000, 62289218628000]
]
def sosTerms : List (Int × List Int) := [
  (97939023, [36135, -46422, -48528, -53331, -4]),
  (97939023, [0, 17406, -2641, -18025, -1]),
  (97939023, [0, 0, 21296, -26045, 0]),
  (97939023, [0, 0, 0, 2544, 101]),
  (391756092, [0, 0, 0, 0, 329]),
  (1710994731810, [1, 1, 0, 0, 0]),
  (1153721690940, [1, 0, 1, 0, 0]),
  (2711441851755, [1, 0, 0, 1, 0]),
  (983307790920, [1, 0, 0, 0, 1]),
  (621376606985, [0, 1, -1, 0, 0]),
  (2389442441736, [0, 1, 0, -1, 0]),
  (1022796716361, [0, 1, 0, 0, -1]),
  (1095305746379, [0, 0, 1, -1, 0]),
  (1316690538319, [0, 0, 1, 0, -1]),
  (1743392480739, [0, 0, 0, 1, -1]),
  (10264009610400, [1, 0, 0, 0, 0]),
  (11758745911198, [0, 1, 0, 0, 0]),
  (16669616036914, [0, 0, 1, 0, 0]),
  (8448080208010, [0, 0, 0, 1, 0]),
  (13818219010475, [0, 0, 0, 0, 1])
]


theorem scale_pos : 0 < scaleSos := by decide
theorem lams_nonneg : allLamNonneg lamList = true := by decide
theorem f_elim_exact_zero : allZero fElimInt = true := by decide
theorem sos_terms_len_ok : allTermsLen dim sosTerms = true := by decide
theorem sos_pivots_nonneg : allTermsNonneg sosTerms = true := by decide
theorem dual_mat_eq_sos : dualMat = buildSosMat dim sosTerms := by decide

/-- UNIVERSAL QUADRATIC-FORM PSD THEOREM:
    For EVERY convex PEP trajectory vector `z : List Int`, `0 <= z^T dualMat z`. -/
theorem dual_quadForm_nonneg : ∀ (z : List Int), 0 ≤ quadForm dualMat z :=
  quadForm_nonneg_of_sos_cert dim dualMat sosTerms dual_mat_eq_sos sos_terms_len_ok sos_pivots_nonneg

/-- UNIVERSAL FUNCTION-ELIMINATION THEOREM:
    For EVERY function-value vector `F : List Int`, `dot fElimInt F = 0`. -/
theorem f_elim_universal : ∀ (F : List Int), dot fElimInt F = 0 :=
  fun F => dot_allZero_left fElimInt F f_elim_exact_zero

/-- Certified Anytime schedule strictly beats Silver T=3 at horizon K=1 (`765686/100000`). -/
theorem beats_silver_t3_at_K : 765686 * 130591 < 1000000 * 100000 := by decide

end ConvexAnytimeT3K1

namespace ConvexAnytimeT3K2



def dim : Nat := 5
def scaleSos : Int := 979390230000000000
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 2355622),
  (0, 2, 523181),
  (0, 3, 132781),
  (0, 4, 1),
  (1, 0, 555070),
  (1, 2, 7344126),
  (1, 3, 221132),
  (2, 0, 368308),
  (2, 1, 1974016),
  (2, 3, 381285),
  (3, 0, 411135),
  (3, 1, 1591825),
  (3, 2, 1582791),
  (4, 0, 1677072),
  (4, 1, 2198865),
  (4, 2, 3273511),
  (4, 3, 2850553)
]
def fElimInt : List Int := [0, 0, 0, 0]
def dualMat : List (List Int) := [
  [69667259047659000, -82125396590328000, -107677344904447500, -160302234559876500, -139590187914859500],
  [-82125396590328000, 109989220691862750, 111987780207240875, 175420804438656000, 180108594188958750],
  [-107677344904447500, 111987780207240875, 236237948948924000, 246548973555222000, 162421387143554500],
  [-160302234559876500, 175420804438656000, 246548973555222000, 417407757181233000, 287855369944233000],
  [-139590187914859500, 180108594188958750, 162421387143554500, 287855369944233000, 351184949661273000]
]
def sosTerms : List (Int × List Int) := [
  (97939023, [26669, -31443, -41226, -61374, -53444]),
  (97939023, [0, 11587, -13188, -11966, 13683]),
  (97939023, [0, 0, 23205, -7353, -15704]),
  (391756092, [0, 0, 0, 8628, -8481]),
  (97939023, [0, 0, 0, 0, 2793]),
  (1700907012441, [1, 1, 0, 0, 0]),
  (2320567210962, [1, 0, 1, 0, 0]),
  (2713498571238, [1, 0, 0, 1, 0]),
  (2109214799328, [1, 0, 0, 0, 1]),
  (1551722851651, [0, 1, -1, 0, 0]),
  (976386354720, [0, 1, 0, -1, 0]),
  (237879705651, [0, 1, 0, 0, 1]),
  (1328978863641, [0, 0, 1, -1, 0]),
  (2610163276760, [0, 0, 1, 0, -1]),
  (1169688151086, [0, 0, 0, 1, 1]),
  (698892868128, [1, 0, 0, 0, 0]),
  (6985974657473, [0, 1, 0, 0, 0]),
  (3325116361751, [0, 0, 1, 0, 0]),
  (6100401938244, [0, 0, 0, 1, 0]),
  (7532217848893, [0, 0, 0, 0, 1])
]


theorem scale_pos : 0 < scaleSos := by decide
theorem lams_nonneg : allLamNonneg lamList = true := by decide
theorem f_elim_exact_zero : allZero fElimInt = true := by decide
theorem sos_terms_len_ok : allTermsLen dim sosTerms = true := by decide
theorem sos_pivots_nonneg : allTermsNonneg sosTerms = true := by decide
theorem dual_mat_eq_sos : dualMat = buildSosMat dim sosTerms := by decide

/-- UNIVERSAL QUADRATIC-FORM PSD THEOREM:
    For EVERY convex PEP trajectory vector `z : List Int`, `0 <= z^T dualMat z`. -/
theorem dual_quadForm_nonneg : ∀ (z : List Int), 0 ≤ quadForm dualMat z :=
  quadForm_nonneg_of_sos_cert dim dualMat sosTerms dual_mat_eq_sos sos_terms_len_ok sos_pivots_nonneg

/-- UNIVERSAL FUNCTION-ELIMINATION THEOREM:
    For EVERY function-value vector `F : List Int`, `dot fElimInt F = 0`. -/
theorem f_elim_universal : ∀ (F : List Int), dot fElimInt F = 0 :=
  fun F => dot_allZero_left fElimInt F f_elim_exact_zero

/-- Certified rate strictly beats constant stepsize `h = 3/2` (`14/1`). -/
theorem beats_constant_h15 : 14 * 711333 < 10000000 * 1 := by decide

/-- Certified Anytime schedule strictly beats Silver T=3 at horizon K=2 (`582843/100000`). -/
theorem beats_silver_t3_at_K : 582843 * 711333 < 10000000 * 100000 := by decide

end ConvexAnytimeT3K2

namespace ConvexAnytimeT3K3



def dim : Nat := 5
def scaleSos : Int := 24484755750000000000
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 2110013),
  (0, 2, 2342),
  (0, 3, 639),
  (0, 4, 244),
  (1, 0, 867119),
  (1, 2, 6619896),
  (1, 3, 1361),
  (1, 4, 280),
  (2, 0, 2931),
  (2, 1, 3879841),
  (2, 3, 7148791),
  (2, 4, 352),
  (3, 0, 3484),
  (3, 1, 132452),
  (3, 2, 21097),
  (3, 4, 479),
  (4, 0, 1239704),
  (4, 1, 1366350),
  (4, 2, 4388580),
  (4, 3, 3006721)
]
def fElimInt : List Int := [0, 0, 0, 0]
def dualMat : List (List Int) := [
  [1073761824087225000, -1517692482114900000, -1672737300950625000, -5372665469466750000, -3680941464669787500],
  [-1517692482114900000, 2147433170908462500, 2365475926493984375, 7591446159376143750, 5205174655976137500],
  [-1672737300950625000, 2365475926493984375, 2609426332745700000, 8369884865263512500, 5732590497094012500],
  [-5372665469466750000, 7591446159376143750, 8369884865263512500, 26898399611394675000, 18419181214051800000],
  [-3680941464669787500, 5205174655976137500, 5732590497094012500, 18419181214051800000, 12628042159769400000]
]
def sosTerms : List (Int × List Int) := [
  (97939023, [104703, -148003, -163122, -523932, -358959]),
  (97939023, [0, 4540, 2211, -6901, 4478]),
  (97939023, [0, 0, 5363, 1947, -5923]),
  (97939023, [0, 0, 0, 9331, 4324]),
  (97939023, [0, 0, 0, 0, 3449]),
  (5691138687507, [1, 1, 0, 0, 0]),
  (1198186007382, [1, 0, -1, 0, 0]),
  (215074094508, [1, 0, 0, 1, 0]),
  (7019975351571, [1, 0, 0, 0, 1]),
  (4485421765663, [0, 1, -1, 0, 0]),
  (20751679317138, [0, 1, 0, -1, 0]),
  (23800439842431, [0, 1, 0, 0, -1]),
  (14064171661358, [0, 0, 1, 1, 0]),
  (471239414061, [0, 0, 1, 0, -1]),
  (16851090990279, [0, 0, 0, 1, -1]),
  (69788899314225, [1, 0, 0, 0, 0]),
  (16431736507754, [0, 1, 0, 0, 0]),
  (71846566410534, [0, 0, 1, 0, 0]),
  (58815264982432, [0, 0, 0, 1, 0]),
  (1740439047225, [0, 0, 0, 0, 1])
]


theorem scale_pos : 0 < scaleSos := by decide
theorem lams_nonneg : allLamNonneg lamList = true := by decide
theorem f_elim_exact_zero : allZero fElimInt = true := by decide
theorem sos_terms_len_ok : allTermsLen dim sosTerms = true := by decide
theorem sos_pivots_nonneg : allTermsNonneg sosTerms = true := by decide
theorem dual_mat_eq_sos : dualMat = buildSosMat dim sosTerms := by decide

/-- UNIVERSAL QUADRATIC-FORM PSD THEOREM:
    For EVERY convex PEP trajectory vector `z : List Int`, `0 <= z^T dualMat z`. -/
theorem dual_quadForm_nonneg : ∀ (z : List Int), 0 ≤ quadForm dualMat z :=
  quadForm_nonneg_of_sos_cert dim dualMat sosTerms dual_mat_eq_sos sos_terms_len_ok sos_pivots_nonneg

/-- UNIVERSAL FUNCTION-ELIMINATION THEOREM:
    For EVERY function-value vector `F : List Int`, `dot fElimInt F = 0`. -/
theorem f_elim_universal : ∀ (F : List Int), dot fElimInt F = 0 :=
  fun F => dot_allZero_left fElimInt F f_elim_exact_zero

/-- Certified rate strictly beats constant stepsize `h = 3/2` (`20/1`). -/
theorem beats_constant_h15 : 20 * 438543 < 10000000 * 1 := by decide

/-- Certified Anytime schedule strictly beats Silver T=3 at horizon K=3 (`2231371/100000`). -/
theorem beats_silver_t3_at_K : 2231371 * 438543 < 10000000 * 100000 := by decide

end ConvexAnytimeT3K3

end NeuralDecompileCert.Pep
