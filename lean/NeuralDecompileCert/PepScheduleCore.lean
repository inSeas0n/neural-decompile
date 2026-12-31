/-
  PepScheduleCore.lean — Pure-Init Lean 4.37.0 Universal Bilinear Matrix & PEP SOS Soundness Engine.

  Zero Mathlib4, zero `Classical.choice`, zero `sorryAx`, zero `native_decide` (`Lean.ofReduceBool`).
  Every core algebraic theorem below is constructive (`[]` zero axioms) and universally quantified
  over arbitrary trajectory vectors `z F : List Int`!
-/

namespace NeuralDecompileCert.PepCore

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a + b) :: vecAdd as bs

def vecScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: vecScale c as

def vecZero : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: vecZero n

def matZero (d : Nat) : Nat → List (List Int)
  | 0 => []
  | r + 1 => vecZero d :: matZero d r

def matAdd : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | _, [] => []
  | r1 :: rs1, r2 :: rs2 => vecAdd r1 r2 :: matAdd rs1 rs2

def matScale (c : Int) : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => vecScale c r :: matScale c rs

def outerMat (u v : List Int) : List (List Int) :=
  u.map (fun ui => vecScale ui v)

def matVec (M : List (List Int)) (z : List Int) : List Int :=
  M.map (fun row => dot row z)

def quadForm (M : List (List Int)) (z : List Int) : Int :=
  dot z (matVec M z)

def buildSosMat (d : Nat) : List (Int × List Int) → List (List Int)
  | [] => matZero d d
  | (c, u) :: rest => matAdd (matScale c (outerMat u u)) (buildSosMat d rest)

def getAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => getAt xs n

def allNonneg : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonneg xs

def allZero : List Int → Bool
  | [] => true
  | x :: xs => decide (x = 0) && allZero xs

def allTermsNonneg : List (Int × List Int) → Bool
  | [] => true
  | (c, _) :: rest => decide (0 ≤ c) && allTermsNonneg rest

def allTermsLen (d : Nat) : List (Int × List Int) → Bool
  | [] => true
  | (_, u) :: rest => decide (u.length = d) && allTermsLen d rest

def matEq (A B : List (List Int)) : Bool :=
  A == B

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-! ### Constructive Integer & Vector Lemmas -/

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change (0 : Int) ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

private theorem int_add_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

theorem mul_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb

theorem dot_comm : ∀ (u v : List Int), dot u v = dot v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    change a * b + dot as bs = b * a + dot bs as
    rw [Int.mul_comm a b, dot_comm as bs]

theorem dot_zero_right : ∀ (z : List Int) (n : Nat), dot z (vecZero n) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: as, n + 1 => by
    change a * 0 + dot as (vecZero n) = 0
    rw [Int.mul_zero, Int.zero_add, dot_zero_right as n]

theorem dot_zero_left : ∀ (n : Nat) (z : List Int), dot (vecZero n) z = 0 := by
  intro n z
  rw [dot_comm]
  exact dot_zero_right z n

theorem dot_scale_left : ∀ (c : Int) (u v : List Int), dot (vecScale c u) v = c * dot u v
  | c, [], [] => (Int.mul_zero c).symm
  | c, [], _ :: _ => (Int.mul_zero c).symm
  | c, _ :: _, [] => (Int.mul_zero c).symm
  | c, a :: as, b :: bs => by
    change (c * a) * b + dot (vecScale c as) bs = c * (a * b + dot as bs)
    rw [Int.mul_assoc, dot_scale_left c as bs, Int.mul_add]

theorem dot_scale_right (c : Int) (u v : List Int) : dot u (vecScale c v) = c * dot u v := by
  rw [dot_comm u (vecScale c v), dot_scale_left, dot_comm]

theorem dot_add_left : ∀ (u v w : List Int), u.length = v.length →
    dot (vecAdd u v) w = dot u w + dot v w
  | [], [], _, _ => rfl
  | _ :: _, [], _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | _ :: _, _ :: _, [], _ => rfl
  | a :: as, b :: bs, c :: cs, h => by
    have hlen : as.length = bs.length := Nat.succ.inj h
    change (a + b) * c + dot (vecAdd as bs) cs = (a * c + dot as cs) + (b * c + dot bs cs)
    rw [Int.add_mul, dot_add_left as bs cs hlen]
    exact int_add_swap (a * c) (b * c) (dot as cs) (dot bs cs)

theorem dot_add_right (w u v : List Int) (h : u.length = v.length) :
    dot w (vecAdd u v) = dot w u + dot w v := by
  rw [dot_comm w (vecAdd u v), dot_add_left u v w h, dot_comm u w, dot_comm v w]

theorem matVec_zero (d : Nat) : ∀ (r : Nat) (z : List Int), matVec (matZero d r) z = vecZero r
  | 0, _ => rfl
  | r + 1, z => by
    change dot (vecZero d) z :: matVec (matZero d r) z = 0 :: vecZero r
    rw [dot_zero_left, matVec_zero d r z]

theorem quadForm_zero (d : Nat) (z : List Int) : quadForm (matZero d d) z = 0 := by
  change dot z (matVec (matZero d d) z) = 0
  rw [matVec_zero, dot_zero_right]

theorem matVec_scale (c : Int) : ∀ (M : List (List Int)) (z : List Int),
    matVec (matScale c M) z = vecScale c (matVec M z)
  | [], _ => rfl
  | r :: rs, z => by
    change dot (vecScale c r) z :: matVec (matScale c rs) z = c * dot r z :: vecScale c (matVec rs z)
    rw [dot_scale_left, matVec_scale c rs z]

theorem quadForm_scale (c : Int) (M : List (List Int)) (z : List Int) :
    quadForm (matScale c M) z = c * quadForm M z := by
  change dot z (matVec (matScale c M) z) = c * dot z (matVec M z)
  rw [matVec_scale, dot_scale_right]

theorem matVec_add : ∀ (A B : List (List Int)) (z : List Int),
    (∀ r1 ∈ A, ∀ r2 ∈ B, r1.length = r2.length) →
    matVec (matAdd A B) z = vecAdd (matVec A z) (matVec B z)
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | r1 :: rs1, r2 :: rs2, z, h => by
    have hr : r1.length = r2.length := h r1 (.head _) r2 (.head _)
    have hrs : ∀ a ∈ rs1, ∀ b ∈ rs2, a.length = b.length := fun a ha b hb =>
      h a (.tail _ ha) b (.tail _ hb)
    change dot (vecAdd r1 r2) z :: matVec (matAdd rs1 rs2) z =
      (dot r1 z + dot r2 z) :: vecAdd (matVec rs1 z) (matVec rs2 z)
    rw [dot_add_left r1 r2 z hr, matVec_add rs1 rs2 z hrs]

theorem list_map_len {α β : Type} (f : α → β) : ∀ (xs : List α), (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (list_map_len f xs)

theorem matVec_len (M : List (List Int)) (z : List Int) : (matVec M z).length = M.length :=
  list_map_len (fun row => dot row z) M

theorem quadForm_add (A B : List (List Int)) (z : List Int)
    (hRows : A.length = B.length)
    (hCols : ∀ r1 ∈ A, ∀ r2 ∈ B, r1.length = r2.length) :
    quadForm (matAdd A B) z = quadForm A z + quadForm B z := by
  change dot z (matVec (matAdd A B) z) = dot z (matVec A z) + dot z (matVec B z)
  rw [matVec_add A B z hCols]
  apply dot_add_right
  rw [matVec_len, matVec_len, hRows]

theorem matVec_outer (u v z : List Int) :
    matVec (outerMat u v) z = vecScale (dot v z) u := by
  induction u with
  | nil => rfl
  | cons a as ih =>
    change dot (vecScale a v) z :: matVec (outerMat as v) z =
      (dot v z * a) :: vecScale (dot v z) as
    rw [dot_scale_left, Int.mul_comm a (dot v z), ih]

theorem quadForm_outer_self (u z : List Int) :
    quadForm (outerMat u u) z = dot u z * dot u z := by
  change dot z (matVec (outerMat u u) z) = dot u z * dot u z
  rw [matVec_outer, dot_scale_right, dot_comm z u]

theorem vecZero_len (d : Nat) : (vecZero d).length = d := by
  induction d with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem matZero_len (d r : Nat) : (matZero d r).length = r := by
  induction r with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem matZero_row_len (d r : Nat) : ∀ row ∈ matZero d r, row.length = d := by
  induction r with
  | zero => intro row h; cases h
  | succ n ih =>
    intro row h
    cases h with
    | head _ => exact vecZero_len d
    | tail _ h2 => exact ih row h2

theorem vecScale_len (c : Int) (u : List Int) : (vecScale c u).length = u.length := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem matScale_len (c : Int) (M : List (List Int)) : (matScale c M).length = M.length := by
  induction M with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem matScale_row_len (c : Int) (M : List (List Int)) (d : Nat)
    (h : ∀ row ∈ M, row.length = d) : ∀ row ∈ matScale c M, row.length = d := by
  induction M with
  | nil => intro row hm; cases hm
  | cons r rs ih =>
    intro row hm
    cases hm with
    | head _ => rw [vecScale_len]; exact h r (.head _)
    | tail _ h2 => exact ih (fun x hx => h x (.tail _ hx)) row h2

theorem vecAdd_len : ∀ (u v : List Int), u.length = v.length → (vecAdd u v).length = u.length
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | _ :: as, _ :: bs, h => congrArg Nat.succ (vecAdd_len as bs (Nat.succ.inj h))

theorem matAdd_len : ∀ (A B : List (List Int)), A.length = B.length → (matAdd A B).length = A.length
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | _ :: rs1, _ :: rs2, h => congrArg Nat.succ (matAdd_len rs1 rs2 (Nat.succ.inj h))

theorem matAdd_row_len : ∀ (A B : List (List Int)) (d : Nat),
    (∀ r ∈ A, r.length = d) → (∀ r ∈ B, r.length = d) →
    ∀ r ∈ matAdd A B, r.length = d
  | [], _, _, _, _, _, hm => nomatch hm
  | _ :: _, [], _, _, _, _, hm => nomatch hm
  | r1 :: rs1, r2 :: rs2, d, hA, hB, r, hm => by
    cases hm with
    | head _ =>
      have hl1 := hA r1 (.head _)
      have hl2 := hB r2 (.head _)
      rw [vecAdd_len r1 r2 (hl1.trans hl2.symm), hl1]
    | tail _ h2 =>
      exact matAdd_row_len rs1 rs2 d
        (fun x hx => hA x (.tail _ hx))
        (fun x hx => hB x (.tail _ hx)) r h2

theorem outerMat_len (u v : List Int) : (outerMat u v).length = u.length :=
  list_map_len (fun ui => vecScale ui v) u

theorem outerMat_row_len : ∀ (u v : List Int) (r : List Int), r ∈ outerMat u v → r.length = v.length
  | [], _, _, hm => nomatch hm
  | ui :: us, v, r, hm => by
    cases hm with
    | head _ => exact vecScale_len ui v
    | tail _ h2 => exact outerMat_row_len us v r h2

theorem buildSosMat_shape (d : Nat) : ∀ (terms : List (Int × List Int)),
    allTermsLen d terms = true →
    (buildSosMat d terms).length = d ∧ ∀ r ∈ buildSosMat d terms, r.length = d
  | [], _ => ⟨matZero_len d d, matZero_row_len d d⟩
  | (c, u) :: rest, hlen => by
    have hu : u.length = d := of_decide_eq_true (bool_and_left hlen)
    have hrest := buildSosMat_shape d rest (bool_and_right hlen)
    have h1_len : (matScale c (outerMat u u)).length = d := by
      rw [matScale_len, outerMat_len, hu]
    have h1_rows : ∀ r ∈ matScale c (outerMat u u), r.length = d :=
      matScale_row_len c (outerMat u u) d (fun r hr => (outerMat_row_len u u r hr).trans hu)
    refine ⟨?_, ?_⟩
    · rw [buildSosMat, matAdd_len _ _ (h1_len.trans hrest.1.symm), h1_len]
    · exact matAdd_row_len _ _ d h1_rows hrest.2

/-- UNIVERSAL SOS NONNEGATIVITY THEOREM:
    For EVERY `z : List Int`, any conic sum `sum_r c_r (u_r u_r^T)` with `c_r >= 0`
    evaluates to a nonnegative quadratic form `0 <= z^T (buildSosMat d terms) z`. -/
theorem quadForm_buildSosMat_nonneg (d : Nat) : ∀ (terms : List (Int × List Int)) (z : List Int),
    allTermsLen d terms = true →
    allTermsNonneg terms = true →
    0 ≤ quadForm (buildSosMat d terms) z
  | [], z, _, _ => by
    rw [buildSosMat, quadForm_zero]
    exact Int.le_refl 0
  | (c, u) :: rest, z, hlen, hpos => by
    have hu : u.length = d := of_decide_eq_true (bool_and_left hlen)
    have hc : 0 ≤ c := of_decide_eq_true (bool_and_left hpos)
    have hrest_shape := buildSosMat_shape d rest (bool_and_right hlen)
    have h1_len : (matScale c (outerMat u u)).length = d := by
      rw [matScale_len, outerMat_len, hu]
    have h1_rows : ∀ r ∈ matScale c (outerMat u u), r.length = d :=
      matScale_row_len c (outerMat u u) d (fun r hr => (outerMat_row_len u u r hr).trans hu)
    have h_add := quadForm_add (matScale c (outerMat u u)) (buildSosMat d rest) z
      (h1_len.trans hrest_shape.1.symm)
      (fun r1 hr1 r2 hr2 => (h1_rows r1 hr1).trans (hrest_shape.2 r2 hr2).symm)
    rw [buildSosMat, h_add, quadForm_scale, quadForm_outer_self]
    have hterm : 0 ≤ c * (dot u z * dot u z) := mul_nonneg_of_nonneg hc (sq_nonneg (dot u z))
    have htail : 0 ≤ quadForm (buildSosMat d rest) z :=
      quadForm_buildSosMat_nonneg d rest z (bool_and_right hlen) (bool_and_right hpos)
    exact Int.add_nonneg hterm htail

/-- Matrix equality bridge: if `M == buildSosMat d terms`, then `0 <= quadForm M z` for ALL `z`. -/
theorem quadForm_nonneg_of_sos_cert (d : Nat) (M : List (List Int)) (terms : List (Int × List Int))
    (h_eq : M = buildSosMat d terms)
    (h_len : allTermsLen d terms = true)
    (h_pos : allTermsNonneg terms = true) :
    ∀ (z : List Int), 0 ≤ quadForm M z := by
  intro z
  rw [h_eq]
  exact quadForm_buildSosMat_nonneg d terms z h_len h_pos

/-- Split-SOS matrix equality bridge: splits large SOS decompositions (`> 70` terms, e.g. `T = 10`)
    into two bounded halves joined by `matAdd` so `decide` stays well within default `maxRecDepth`. -/
theorem quadForm_nonneg_of_split_sos_cert (d : Nat) (M : List (List Int))
    (termsA termsB : List (Int × List Int))
    (h_eq : M = matAdd (buildSosMat d termsA) (buildSosMat d termsB))
    (h_lenA : allTermsLen d termsA = true)
    (h_posA : allTermsNonneg termsA = true)
    (h_lenB : allTermsLen d termsB = true)
    (h_posB : allTermsNonneg termsB = true) :
    ∀ (z : List Int), 0 ≤ quadForm M z := by
  intro z
  have hA := buildSosMat_shape d termsA h_lenA
  have hB := buildSosMat_shape d termsB h_lenB
  rw [h_eq, quadForm_add (buildSosMat d termsA) (buildSosMat d termsB) z
        (hA.1.trans hB.1.symm)
        (fun r1 hr1 r2 hr2 => (hA.2 r1 hr1).trans (hB.2 r2 hr2).symm)]
  exact Int.add_nonneg (quadForm_buildSosMat_nonneg d termsA z h_lenA h_posA)
                       (quadForm_buildSosMat_nonneg d termsB z h_lenB h_posB)

/-! ### Universal PEP Function-Elimination & Conic Combination Soundness -/

def weightedSumPairs (pairs : List (Nat × Nat × Int × List (List Int)))
    (S_f : Int) (F z : List Int) : Int :=
  match pairs with
  | [] => 0
  | (i, j, lam, Q) :: rest =>
      lam * (S_f * (getAt F i - getAt F j) + quadForm Q z) + weightedSumPairs rest S_f F z

def weightedSumDescent (nus : List (Nat × Int)) (S_f S_g : Int) (F z : List Int) : Int :=
  match nus with
  | [] => 0
  | (k, nu) :: rest =>
      nu * (2 * S_f * getAt F k - S_g * (getAt z k * getAt z k)) + weightedSumDescent rest S_f S_g F z

def allPairsLamNonneg : List (Nat × Nat × Int × List (List Int)) → Bool
  | [] => true
  | (_, _, lam, _) :: rest => decide (0 ≤ lam) && allPairsLamNonneg rest

def allNusNonneg : List (Nat × Int) → Bool
  | [] => true
  | (_, nu) :: rest => decide (0 ≤ nu) && allNusNonneg rest

/-- Conic sum of nonnegative interpolation slacks is nonnegative for ALL `(F, z)`. -/
theorem weightedSumPairs_nonneg (S_f : Int) (F z : List Int) :
    ∀ (pairs : List (Nat × Nat × Int × List (List Int))),
    allPairsLamNonneg pairs = true →
    (∀ p ∈ pairs, 0 ≤ S_f * (getAt F p.1 - getAt F p.2.1) + quadForm p.2.2.2 z) →
    0 ≤ weightedSumPairs pairs S_f F z
  | [], _, _ => Int.le_refl 0
  | (i, j, lam, Q) :: rest, hlam, hslack => by
    have hl : 0 ≤ lam := of_decide_eq_true (bool_and_left hlam)
    have hs : 0 ≤ S_f * (getAt F i - getAt F j) + quadForm Q z :=
      hslack (i, j, lam, Q) (.head _)
    have hrest : 0 ≤ weightedSumPairs rest S_f F z :=
      weightedSumPairs_nonneg S_f F z rest (bool_and_right hlam)
        (fun p hp => hslack p (.tail _ hp))
    have hprod : 0 ≤ lam * (S_f * (getAt F i - getAt F j) + quadForm Q z) :=
      mul_nonneg_of_nonneg hl hs
    exact Int.add_nonneg hprod hrest

/-- Conic sum of nonnegative descent slacks `2*F_k - ||g_k||^2 >= 0` is nonnegative for ALL `(F, z)`. -/
theorem weightedSumDescent_nonneg (S_f S_g : Int) (F z : List Int) :
    ∀ (nus : List (Nat × Int)),
    allNusNonneg nus = true →
    (∀ p ∈ nus, 0 ≤ 2 * S_f * getAt F p.1 - S_g * (getAt z p.1 * getAt z p.1)) →
    0 ≤ weightedSumDescent nus S_f S_g F z
  | [], _, _ => Int.le_refl 0
  | (k, nu) :: rest, hnu, hslack => by
    have hn : 0 ≤ nu := of_decide_eq_true (bool_and_left hnu)
    have hs : 0 ≤ 2 * S_f * getAt F k - S_g * (getAt z k * getAt z k) :=
      hslack (k, nu) (.head _)
    have hrest : 0 ≤ weightedSumDescent rest S_f S_g F z :=
      weightedSumDescent_nonneg S_f S_g F z rest (bool_and_right hnu)
        (fun p hp => hslack p (.tail _ hp))
    have hprod : 0 ≤ nu * (2 * S_f * getAt F k - S_g * (getAt z k * getAt z k)) :=
      mul_nonneg_of_nonneg hn hs
    exact Int.add_nonneg hprod hrest

/-- Linear combination of `dot fElim F` vanishes when `allZero fElim = true`. -/
theorem dot_allZero_left : ∀ (u F : List Int), allZero u = true → dot u F = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, hz => by
    have ha : a = 0 := of_decide_eq_true (bool_and_left hz)
    change a * b + dot as bs = 0
    rw [ha, Int.zero_mul, Int.zero_add, dot_allZero_left as bs (bool_and_right hz)]

def weightedSqSum (ws z : List Int) : Int :=
  match ws, z with
  | [], _ => 0
  | _, [] => 0
  | w :: ws', x :: xs => w * (x * x) + weightedSqSum ws' xs

/-- Helper: Nonnegative linear combination of `z_k^2` bounds `min_k z_k^2 * sum(w)`. -/
theorem min_sq_le_weightedSqSum : ∀ (ws z : List Int) (m : Int),
    ws.length = z.length →
    allNonneg ws = true →
    (∀ k, k < z.length → m ≤ getAt z k * getAt z k) →
    m * sumList ws ≤ weightedSqSum ws z
  | [], [], m, _, _, _ => by
    change m * 0 ≤ 0
    rw [Int.mul_zero]
    exact Int.le_refl 0
  | _ :: _, [], _, hlen, _, _ => nomatch hlen
  | [], _ :: _, _, hlen, _, _ => nomatch hlen
  | w :: ws', x :: xs, m, hlen, hpos, hmin => by
    have hw : 0 ≤ w := of_decide_eq_true (bool_and_left hpos)
    have hx : m ≤ x * x := hmin 0 (Nat.zero_lt_succ _)
    have htail := min_sq_le_weightedSqSum ws' xs m (Nat.succ.inj hlen) (bool_and_right hpos)
      (fun k hk => hmin (k + 1) (Nat.succ_lt_succ hk))
    have hwx : m * w ≤ w * (x * x) := by
      have hdiff : 0 ≤ w * (x * x - m) := mul_nonneg_of_nonneg hw (Int.sub_nonneg.mpr hx)
      rw [Int.mul_sub] at hdiff
      have hle : w * m ≤ w * (x * x) := Int.sub_nonneg.mp hdiff
      rw [Int.mul_comm m w]
      exact hle
    change m * (w + sumList ws') ≤ w * (x * x) + weightedSqSum ws' xs
    rw [Int.mul_add]
    exact Int.add_le_add hwx htail


def allLamNonneg : List (Nat × Nat × Int) → Bool
  | [] => true
  | (_, _, l) :: rest => decide (0 ≤ l) && allLamNonneg rest

end NeuralDecompileCert.PepCore
