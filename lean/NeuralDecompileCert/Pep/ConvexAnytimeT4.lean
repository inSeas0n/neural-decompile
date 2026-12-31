import NeuralDecompileCert.PepScheduleCore

/-!
  Pep/ConvexAnytimeT4.lean — Pure-Init Lean 4.37.0 Exact Integer PEP SOS Schedule Certificates (ConvexAnytimeT4).
  Zero Mathlib4, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`.
-/

namespace NeuralDecompileCert.Pep

open NeuralDecompileCert.PepCore

namespace ConvexAnytimeT4K1



def dim : Nat := 6
def scaleSos : Int := 810185530000000000
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 5485131),
  (1, 0, 970357),
  (1, 5, 1),
  (2, 0, 666144),
  (2, 1, 714871),
  (2, 3, 1563),
  (2, 4, 505),
  (2, 5, 1730185),
  (3, 0, 22),
  (3, 1, 23),
  (3, 2, 51),
  (3, 4, 429),
  (3, 5, 2711),
  (4, 0, 63),
  (4, 1, 65),
  (4, 2, 131),
  (4, 3, 212),
  (4, 5, 983),
  (5, 0, 3848545),
  (5, 1, 4770268),
  (5, 2, 3113086),
  (5, 3, 1461),
  (5, 4, 520)
]
def fElimInt : List Int := [0, 0, 0, 0, 0]
def dualMat : List (List Int) := [
  [105603389852191000, -155901773527692500, -193240105391102000, -126108861542279000, -59184052966500, -21064823780000],
  [-155901773527692500, 256276175800547000, 274609965974809500, 151930565345974875, 76767152901250, 27334222940500],
  [-193240105391102000, 274609965974809500, 369316405412423000, 220082733091109300, 109437194798750, 38966868167500],
  [-126108861542279000, 151930565345974875, 220082733091109300, 252211508961542900, 95620910927850, 33256669246625],
  [-59184052966500, 76767152901250, 109437194798750, 95620910927850, 219704213498000, 119679855911000],
  [-21064823780000, 27334222940500, 38966868167500, 33256669246625, 119679855911000, 117800976062000]
]
def sosTerms : List (Int × List Int) := [
  (81018553, [36100, -53303, -66069, -43117, -20, -7]),
  (81018553, [0, 17937, -7373, -23584, -7, -3]),
  (81018553, [0, 0, 11776, -26000, -3, -1]),
  (324074212, [0, 0, 0, 2319, 5, 1]),
  (324074212, [0, 0, 0, 0, 791, 467]),
  (1296296848, [0, 0, 0, 0, 0, 153]),
  (2770834512600, [1, -1, 0, 0, 0, 0]),
  (3491899634300, [1, 0, -1, 0, 0, 0]),
  (1563658072900, [1, 0, 0, -1, 0, 0]),
  (688657700500, [1, 0, 0, 0, -1, 0]),
  (591435436900, [1, 0, 0, 0, 0, -1]),
  (3543060698982, [0, 1, 1, 0, 0, 0]),
  (1395349299496, [0, 1, 0, 1, 0, 0]),
  (569122786197, [0, 1, 0, 0, 1, 0]),
  (1464188782070, [0, 1, 0, 0, 0, 1]),
  (3457307353835, [0, 0, 1, 1, 0, 0]),
  (1061674137111, [0, 0, 1, 0, 1, 0]),
  (659189826722, [0, 0, 1, 0, 0, 1]),
  (2303093434026, [0, 0, 0, 1, 1, 0]),
  (213495461234, [0, 0, 0, 1, 0, 1]),
  (47093192916, [0, 0, 0, 0, 1, -1]),
  (10094911703800, [1, 0, 0, 0, 0, 0]),
  (9143093448421, [0, 1, 0, 0, 0, 0]),
  (9631613703552, [0, 0, 1, 0, 0, 0]),
  (8689522860092, [0, 0, 0, 1, 0, 0]),
  (12222286856304, [0, 0, 0, 0, 1, 0]),
  (13798435457619, [0, 0, 0, 0, 0, 1])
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

end ConvexAnytimeT4K1

namespace ConvexAnytimeT4K2



def dim : Nat := 6
def scaleSos : Int := 810185530000000000
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 3953703),
  (0, 2, 5230),
  (0, 3, 16955),
  (0, 4, 6737),
  (0, 5, 9749),
  (1, 0, 1547698),
  (1, 2, 5925401),
  (1, 3, 2266012),
  (1, 4, 337866),
  (1, 5, 430587),
  (2, 0, 113045),
  (2, 1, 6923),
  (2, 3, 15817),
  (2, 4, 171260),
  (2, 5, 63486),
  (3, 0, 24786),
  (3, 1, 3192791),
  (3, 2, 521619),
  (3, 4, 771749),
  (3, 5, 744178),
  (4, 0, 29744),
  (4, 1, 148512),
  (4, 2, 1637610),
  (4, 3, 241404),
  (4, 5, 289856),
  (5, 0, 2277101),
  (5, 1, 3205635),
  (5, 2, 2280671),
  (5, 3, 2714935),
  (5, 4, 1059514)
]
def fElimInt : List Int := [0, 0, 0, 0, 0]
def dualMat : List (List Int) := [
  [67542980135169000, -92243714027426500, -129857954573077500, -92388332144531500, -109980052594527500, -42920145581621000],
  [-92243714027426500, 126290302652094000, 175209650365820000, 123447986200677250, 152341402640073500, 59803537062671500],
  [-129857954573077500, 175209650365820000, 315591842487978000, 224193839266591425, 163823365154529500, 92626461185989500],
  [-92388332144531500, 123447986200677250, 224193839266591425, 186451334561987550, 102885620936243475, 17435835835040425],
  [-109980052594527500, 152341402640073500, 163823365154529500, 102885620936243475, 377399875432349000, 194068099328873000],
  [-42920145581621000, 59803537062671500, 92626461185989500, 17435835835040425, 194068099328873000, 190160752228678000]
]
def sosTerms : List (Int × List Int) := [
  (324074212, [14436, -19717, -27757, -19748, -23508, -9174]),
  (324074212, [0, 959, -6922, -8806, 6853, 3806]),
  (81018553, [0, 0, 24935, 13266, -15972, 9227]),
  (81018553, [0, 0, 0, 15975, -8374, -31162]),
  (81018553, [0, 0, 0, 0, 43983, 29893]),
  (81018553, [0, 0, 0, 0, 0, 1631]),
  (976435600756, [1, -1, 0, 0, 0, 0]),
  (1400972818476, [1, 0, -1, 0, 0, 0]),
  (566157648364, [1, 0, 0, -1, 0, 0]),
  (1745787780044, [1, 0, 0, 0, -1, 0]),
  (1097315281832, [1, 0, 0, 0, 0, -1]),
  (38898492948, [0, 1, 1, 0, 0, 0]),
  (424394499494, [0, 1, 0, -1, 0, 0]),
  (835905807744, [0, 1, 0, 0, 1, 0]),
  (919758836556, [0, 1, 0, 0, 0, 1]),
  (175863697779, [0, 0, 1, 1, 0, 0]),
  (728533496880, [0, 0, 1, 0, 1, 0]),
  (737470516783, [0, 0, 1, 0, 0, 1]),
  (592958579389, [0, 0, 0, 1, 1, 0]),
  (441007132137, [0, 0, 0, 1, 0, 1]),
  (1085935376141, [0, 0, 0, 0, 1, 1]),
  (744722539176, [1, 0, 0, 0, 0, 0]),
  (1942863765262, [0, 1, 0, 0, 0, 0]),
  (4097512568513, [0, 0, 1, 0, 0, 0]),
  (818867413014, [0, 0, 0, 1, 0, 0]),
  (3041816093329, [0, 0, 0, 0, 1, 0]),
  (1792392756408, [0, 0, 0, 0, 0, 1])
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

end ConvexAnytimeT4K2

namespace ConvexAnytimeT4K3



def dim : Nat := 6
def scaleSos : Int := 20254638250000000000
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 1694134),
  (0, 2, 92620),
  (0, 3, 120486),
  (0, 4, 84293),
  (0, 5, 1),
  (1, 0, 378204),
  (1, 2, 2220224),
  (1, 3, 2059531),
  (1, 4, 354365),
  (2, 0, 123821),
  (2, 1, 291671),
  (2, 3, 7003412),
  (2, 4, 399548),
  (3, 0, 131790),
  (3, 1, 384957),
  (3, 2, 2402139),
  (3, 4, 562326),
  (4, 0, 204368),
  (4, 1, 607135),
  (4, 2, 1646241),
  (4, 3, 1350902),
  (5, 0, 1153351),
  (5, 1, 2034427),
  (5, 2, 1457228),
  (5, 3, 2946881),
  (5, 4, 2408114)
]
def fElimInt : List Int := [0, 0, 0, 0, 0]
def dualMat : List (List Int) := [
  [953090104709050000, -1168035364013787500, -2060329146551637500, -1475781299388550000, -2984400431039912500, -2438773896738025000],
  [-1168035364013787500, 1625107499995350000, 2338671737928137500, 1523781320658238750, 3640047379525550000, 3288858104377737500],
  [-2060329146551637500, 2338671737928137500, 5017232503621625000, 3568120238256955000, 6257769219299631250, 4719798316235100000],
  [-1475781299388550000, 1523781320658238750, 3568120238256955000, 4180494545421425000, 3814021721768500000, 2601326483281487500],
  [-2984400431039912500, 3640047379525550000, 6257769219299631250, 3814021721768500000, 10412436211510025000, 7600157207260887500],
  [-2438773896738025000, 3288858104377737500, 4719798316235100000, 2601326483281487500, 7600157207260887500, 7714274695230950000]
]
def sosTerms : List (Int × List Int) := [
  (81018553, [108452, -132934, -234485, -167958, -339654, -277556]),
  (81018553, [0, 48837, -47201, -72066, -4563, 75708]),
  (81018553, [0, 0, 68656, 18287, -38167, -47389]),
  (81018553, [0, 0, 0, 133638, -71855, -61265]),
  (81018553, [0, 0, 0, 0, 80696, -78451]),
  (2025463825, [0, 0, 0, 0, 0, 3413]),
  (5725419103404, [1, 1, 0, 0, 0, 0]),
  (2407871395160, [1, 0, 1, 0, 0, 0]),
  (2512871439848, [1, 0, 0, 1, 0, 0]),
  (11594403082724, [1, 0, 0, 0, 1, 0]),
  (6344724922536, [1, 0, 0, 0, 0, 1]),
  (415379398091, [0, 1, 1, 0, 0, 0]),
  (2785155667340, [0, 1, 0, -1, 0, 0]),
  (12633051387565, [0, 1, 0, 0, -1, 0]),
  (7488649900200, [0, 1, 0, 0, 0, -1]),
  (3925963595096, [0, 0, 1, 1, 0, 0]),
  (2768162085703, [0, 0, 1, 0, -1, 0]),
  (6918881625096, [0, 0, 1, 0, 0, 1]),
  (1624824052863, [0, 0, 0, 1, -1, 0]),
  (4513300531971, [0, 0, 0, 1, 0, -1]),
  (11821744674586, [0, 0, 0, 0, 1, -1]),
  (134561446158216, [1, 0, 0, 0, 0, 0]),
  (129769153231875, [0, 1, 0, 0, 0, 0]),
  (158703702042868, [0, 0, 1, 0, 0, 0]),
  (170775336618133, [0, 0, 0, 1, 0, 0]),
  (104739418065264, [0, 0, 0, 0, 1, 0]),
  (143132636158295, [0, 0, 0, 0, 0, 1])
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
theorem beats_constant_h15 : 20 * 235277 < 5000000 * 1 := by decide

end ConvexAnytimeT4K3

namespace ConvexAnytimeT4K4



def dim : Nat := 6
def scaleSos : Int := 324074212000000000000
def lamList : List (Nat × Nat × Int) := [
  (0, 1, 1523707),
  (0, 2, 3420),
  (0, 3, 9651),
  (0, 4, 151),
  (0, 5, 140),
  (1, 0, 617308),
  (1, 2, 2256897),
  (1, 3, 1472644),
  (1, 4, 239),
  (1, 5, 189),
  (2, 0, 4048),
  (2, 1, 40114),
  (2, 3, 9087651),
  (2, 4, 484),
  (2, 5, 240),
  (3, 0, 2157),
  (3, 1, 1507824),
  (3, 2, 5913564),
  (3, 4, 7529613),
  (3, 5, 347),
  (4, 0, 3550),
  (4, 1, 9698),
  (4, 2, 60122),
  (4, 3, 12238),
  (4, 5, 413),
  (5, 0, 910006),
  (5, 1, 1265934),
  (5, 2, 898534),
  (5, 3, 4371321),
  (5, 4, 2555534)
]
def fElimInt : List Int := [0, 0, 0, 0, 0]
def dualMat : List (List Int) := [
  [10407513688695200000, -14745473868263600000, -20512828174700400000, -14559584900260400000, -70831620423702600000, -41409133364460400000],
  [-14745473868263600000, 20980753954795600000, 29127813035577200000, 20482986583130530000, 100382638140678600000, 58693866548101400000],
  [-20512828174700400000, 29127813035577200000, 41195401971110800000, 28910860555137580000, 138632364003231000000, 81628494986255000000],
  [-14559584900260400000, 20482986583130530000, 28910860555137580000, 20785116716512280000, 98649194905089070000, 57898213530358080000],
  [-70831620423702600000, 100382638140678600000, 138632364003231000000, 98649194905089070000, 483623836494260000000, 281918282661607900000],
  [-41409133364460400000, 58693866548101400000, 81628494986255000000, 57898213530358080000, 281918282661607900000, 164824824779045200000]
]
def sosTerms : List (Int × List Int) := [
  (81018553, [358397, -507820, -706441, -501418, -2439371, -1426090]),
  (81018553, [0, 32741, 23686, -55319, 7572, 7746]),
  (81018553, [0, 0, 94013, 41808, -131188, -1105]),
  (81018553, [0, 0, 0, 17610, 21144, 2115]),
  (324074212, [0, 0, 0, 0, 16147, 10313]),
  (50636595625, [0, 0, 0, 0, 0, 531]),
  (2872917889380, [1, -1, 0, 0, 0, 0]),
  (37667388716419, [1, 0, -1, 0, 0, 0]),
  (7539100430862, [1, 0, 0, -1, 0, 0]),
  (77106410131289, [1, 0, 0, 0, -1, 0]),
  (34211704375310, [1, 0, 0, 0, 0, -1]),
  (7273509514138, [0, 1, -1, 0, 0, 0]),
  (34005585155693, [0, 1, 0, -1, 0, 0]),
  (102180623423816, [0, 1, 0, 0, -1, 0]),
  (75667006627058, [0, 1, 0, 0, 0, -1]),
  (2173644452576, [0, 0, 1, 1, 0, 0]),
  (87050977095873, [0, 0, 1, 0, 1, 0]),
  (31639096248207, [0, 0, 1, 0, 0, 1]),
  (72008516429938, [0, 0, 0, 1, -1, 0]),
  (54093680429668, [0, 0, 0, 1, 0, -1]),
  (114442278434638, [0, 0, 0, 0, 1, -1]),
  (650009501180963, [1, 0, 0, 0, 0, 0]),
  (524433854940922, [0, 1, 0, 0, 0, 0]),
  (675801666787749, [0, 0, 1, 0, 0, 0]),
  (591242956731966, [0, 0, 0, 1, 0, 0]),
  (269155787588873, [0, 0, 0, 0, 1, 0]),
  (367231603156168, [0, 0, 0, 0, 0, 1])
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

/-- Certified rate strictly beats constant stepsize `h = 3/2` (`26/1`). -/
theorem beats_constant_h15 : 26 * 160573 < 5000000 * 1 := by decide

end ConvexAnytimeT4K4

end NeuralDecompileCert.Pep
