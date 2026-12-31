/-
  TropicalV22Phase2Cert.lean — Standalone Pure-Init Lean 4.37.0 Universal Fractional
  Clique-Deflated Collatz-Wielandt Laplacian Sandwich (NeuralDecompile v2.2 Phase 2, Target 4.4g).

  ZERO Mathlib, ZERO Classical.choice, ZERO Quot.sound, ZERO sorryAx, ZERO native_decide.
  Proves for ARBITRARY graph order `n : Nat`, ARBITRARY simple undirected graph `A : Nat → Nat → Nat`,
  ARBITRARY fractional scaled clique packing `(dScale, cliques, rem)`, ARBITRARY positive walk
  vector `v : Nat → Nat`, and ARBITRARY `x : Nat → Int`:
    1. Exact Lagrange Clique Identity (`clique_edgeSum_eq_lagrange`) and Diagonal Majorant
       (`clique_edgeSum_le_diag`): `sum_{i,j} c_i c_j (x_i - x_j)^2 <= 2 * |C| * sum_i c_i x_i^2`.
    2. Arbitrary-List Clique Packing Majorant (`cliquePacking_edgeSum_le_diag`).
    3. Universal Clique-Deflated Laplacian Domination (`laplacian_le_cliqueDeflated_quad`):
       `dScale * laplacianEdgeSum n A x <= 2 * quadFormInt n (deflatedMat n cliques rem) |x|`.
    4. Full Target 4.4g Master Theorem (`laplacian_cw_cliqueDeflated_upper`):
       `q * dScale * laplacianEdgeSum n A x <= 2 * p * normSqInt n x` (zero-division `prodExcept2`
       Collatz-Wielandt composition + `cw_upper_step_monotone` step-1 walk tightening).
    5. Universal Two-Sided Rayleigh Sandwich Consistency (`laplacian_rayleigh_sandwich_consistent`)
       and Canonical Fractional Triangle Packing Validity (`canonical_triangle_edge_valid`).
    6. Kernel-checked concrete witnesses (`[]` zero axioms):
       - `K_4` exactness (`mu_1(L(K_4)) <= 4 < 6 = v2.1 Q_3`)
       - `Two_K3_bridge_n6` (`41/9 <= mu_1(L) <= 5 < 6 = min(Q_3, tri_lap, n)`)
       - `Diamond_plus_leaf_n5` fractional `dScale = 2` overlapping-triangle witness strictly
         tightening from `U_0 = 11/2` to `U_1 = 49/10 < 5 = min(Q_3, tri_lap, n)`.
-/

namespace NeuralDecompileCert.TropicalMicroscopeV22G

/-! ### 1. Pure-Init Finite Sums, Products, and Integer Algebra -/

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def prodNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodNat n f * f n

def prodExcept1 : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _ => 1
  | n + 1, v, i => prodExcept1 n v i * (if n = i then 1 else v n)

def prodExcept2 : Nat → (Nat → Nat) → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n + 1, v, i, j => prodExcept2 n v i j * (if n = i ∨ n = j then 1 else v n)

def absInt (x : Int) : Int :=
  match decide (0 ≤ x) with
  | true => x
  | false => -x

private theorem my_ite_pos {p : Prop} [Decidable p] {α : Type} {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases ‹Decidable p› with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem my_ite_neg {p : Prop} [Decidable p] {α : Type} {a b : α} (hnp : ¬ p) :
    (if p then a else b) = b := by
  cases ‹Decidable p› with
  | isTrue hp => exact False.elim (hnp hp)
  | isFalse _ => rfl

private theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
private theorem int_ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
private theorem int_ofNat_nonneg (k : Nat) : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k

private theorem int_ofNat_lt_ofNat {a b : Nat} (h : a < b) : Int.ofNat a < Int.ofNat b :=
  Int.ofNat_lt.mpr h

private theorem int_two_mul (x : Int) : 2 * x = x + x := by
  change (1 + 1) * x = x + x
  rw [Int.add_mul, Int.one_mul]

private theorem int_add_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change (0 : Int) ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

private theorem absInt_sq (x : Int) : absInt x * absInt x = x * x := by
  dsimp only [absInt]
  cases decide (0 ≤ x) with
  | true => rfl
  | false => exact Int.neg_mul_neg x x

private theorem neg_mul_le_absInt_mul (a b : Int) : -(a * b) ≤ absInt a * absInt b := by
  dsimp only [absInt]
  cases ha : decide (0 ≤ a) with
  | true =>
    have ha0 : 0 ≤ a := of_decide_eq_true ha
    cases hb : decide (0 ≤ b) with
    | true =>
      have hab : 0 ≤ a * b := Int.mul_nonneg ha0 (of_decide_eq_true hb)
      exact Int.le_trans (Int.neg_nonpos_of_nonneg hab) hab
    | false =>
      rw [Int.mul_neg]
      exact Int.le_refl (-(a * b))
  | false =>
    have haneg : 0 ≤ -a := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false ha)))
    cases hb : decide (0 ≤ b) with
    | true =>
      rw [Int.neg_mul]
      exact Int.le_refl (-(a * b))
    | false =>
      have hbneg : 0 ≤ -b := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false hb)))
      have hpos : 0 ≤ (-a) * (-b) := Int.mul_nonneg haneg hbneg
      rw [Int.neg_mul_neg] at hpos
      rw [Int.neg_mul_neg]
      exact Int.le_trans (Int.neg_nonpos_of_nonneg hpos) hpos

private theorem sq_sub_le_sq_abs_add (a b : Int) :
    (a - b) * (a - b) ≤ (absInt a + absInt b) * (absInt a + absInt b) := by
  have hlhs : (a - b) * (a - b) = (a * a + b * b) + 2 * (-(a * b)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a, int_two_mul (-(a * b))]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
    rw [← Int.add_assoc (-(a * b)) (-(a * b)) (b * b)]
    rw [Int.add_comm (-(a * b) + -(a * b)) (b * b)]
    rw [← Int.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]
  have hrhs : (absInt a + absInt b) * (absInt a + absInt b) =
      (a * a + b * b) + 2 * (absInt a * absInt b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, absInt_sq a, absInt_sq b,
        Int.mul_comm (absInt b) (absInt a), int_two_mul (absInt a * absInt b)]
    rw [Int.add_assoc (a * a) (absInt a * absInt b) (absInt a * absInt b + b * b)]
    rw [← Int.add_assoc (absInt a * absInt b) (absInt a * absInt b) (b * b)]
    rw [Int.add_comm (absInt a * absInt b + absInt a * absInt b) (b * b)]
    rw [← Int.add_assoc (a * a) (b * b) (absInt a * absInt b + absInt a * absInt b)]
  rw [hlhs, hrhs]
  have h2 : 2 * (-(a * b)) ≤ 2 * (absInt a * absInt b) := by
    rw [int_two_mul, int_two_mul]
    exact Int.add_le_add (neg_mul_le_absInt_mul a b) (neg_mul_le_absInt_mul a b)
  exact Int.add_le_add_left h2 (a * a + b * b)

private theorem sq_sub_add_two_mul (a b : Int) :
    (a - b) * (a - b) + 2 * (a * b) = a * a + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a, int_two_mul (a * b)]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
  rw [← Int.add_assoc (-(a * b)) (-(a * b)) (b * b)]
  rw [Int.add_comm (-(a * b) + -(a * b)) (b * b)]
  rw [← Int.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]
  rw [Int.add_assoc (a * a + b * b) (-(a * b) + -(a * b)) (a * b + a * b)]
  have hcancel : (-(a * b) + -(a * b)) + (a * b + a * b) = 0 := by
    rw [int_add_swap, Int.add_left_neg, Int.add_zero]
  rw [hcancel, Int.add_zero]

private theorem sq_add_expand (a b : Int) :
    (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a, int_two_mul (a * b)]
  rw [Int.add_assoc (a * a) (a * b) (a * b + b * b)]
  rw [← Int.add_assoc (a * b) (a * b) (b * b)]
  rw [Int.add_comm (a * b + a * b) (b * b)]
  rw [← Int.add_assoc (a * a) (b * b) (a * b + a * b)]

/-! ### 2. Sum & Product Algebraic Lemmas -/

private theorem sumNat_le : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ k, k < n → f k ≤ g k) → sumNat n f ≤ sumNat n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h =>
      Nat.add_le_add (sumNat_le n f g (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

private theorem sumNat_congr : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ k, k < n → f k = g k) → sumNat n f = sumNat n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      change sumNat n f + f n = sumNat n g + g n
      rw [sumNat_congr n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem sumNat_mul_left (c : Nat) : ∀ (n : Nat) (f : Nat → Nat),
    c * sumNat n f = sumNat n (fun k => c * f k)
  | 0, _ => Nat.mul_zero c
  | n + 1, f => by
      change c * (sumNat n f + f n) = sumNat n (fun k => c * f k) + c * f n
      rw [Nat.mul_add, sumNat_mul_left c n f]

private theorem sumNat_mul_right (c : Nat) (n : Nat) (f : Nat → Nat) :
    sumNat n f * c = sumNat n (fun k => f k * c) := by
  rw [Nat.mul_comm, sumNat_mul_left]
  exact sumNat_congr n _ _ (fun k _ => Nat.mul_comm c (f k))

private theorem sumNat_add : ∀ (n : Nat) (f g : Nat → Nat),
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      change sumNat n (fun k => f k + g k) + (f n + g n) = (sumNat n f + f n) + (sumNat n g + g n)
      rw [sumNat_add n f g]
      rw [Nat.add_assoc (sumNat n f) (sumNat n g) (f n + g n)]
      rw [← Nat.add_assoc (sumNat n g) (f n) (g n), Nat.add_comm (sumNat n g) (f n)]
      rw [Nat.add_assoc (f n) (sumNat n g) (g n), ← Nat.add_assoc (sumNat n f) (f n) (sumNat n g + g n)]

private theorem sumInt_le : ∀ (n : Nat) (f g : Nat → Int),
    (∀ k, k < n → f k ≤ g k) → sumInt n f ≤ sumInt n g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, h =>
      Int.add_le_add (sumInt_le n f g (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

private theorem sumInt_congr : ∀ (n : Nat) (f g : Nat → Int),
    (∀ k, k < n → f k = g k) → sumInt n f = sumInt n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      change sumInt n f + f n = sumInt n g + g n
      rw [sumInt_congr n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem sumInt_mul_left (c : Int) : ∀ (n : Nat) (f : Nat → Int),
    c * sumInt n f = sumInt n (fun k => c * f k)
  | 0, _ => Int.mul_zero c
  | n + 1, f => by
      change c * (sumInt n f + f n) = sumInt n (fun k => c * f k) + c * f n
      rw [Int.mul_add, sumInt_mul_left c n f]

theorem sumInt_mul_right (c : Int) (n : Nat) (f : Nat → Int) :
    sumInt n f * c = sumInt n (fun k => f k * c) := by
  rw [Int.mul_comm, sumInt_mul_left]
  exact sumInt_congr n _ _ (fun k _ => Int.mul_comm c (f k))

private theorem sumInt_add : ∀ (n : Nat) (f g : Nat → Int),
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      change sumInt n (fun k => f k + g k) + (f n + g n) = (sumInt n f + f n) + (sumInt n g + g n)
      rw [sumInt_add n f g]
      exact int_add_swap (sumInt n f) (sumInt n g) (f n) (g n)

private theorem sumInt_zero (n : Nat) : sumInt n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumInt k (fun _ => (0 : Int)) + 0 = 0
    rw [ih, Int.add_zero]

private theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) = sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumInt_zero n).symm
  | succ k ih =>
    change sumInt k (fun i => sumInt n (fun j => f i j)) + sumInt n (fun j => f k j) =
      sumInt n (fun j => sumInt k (fun i => f i j) + f k j)
    rw [ih, sumInt_add]

private theorem sumInt_ofNat : ∀ (n : Nat) (f : Nat → Nat),
    Int.ofNat (sumNat n f) = sumInt n (fun k => Int.ofNat (f k))
  | 0, _ => rfl
  | n + 1, f => by
      change Int.ofNat (sumNat n f + f n) = sumInt n (fun k => Int.ofNat (f k)) + Int.ofNat (f n)
      rw [← sumInt_ofNat n f]
      rfl

theorem sumInt_single_ite : ∀ (n : Nat) (i : Nat) (a : Int),
    i < n → sumInt n (fun j => if i = j then a else 0) = a
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, i, a, hi => by
      change sumInt n (fun j => if i = j then a else 0) + (if i = n then a else 0) = a
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt =>
        have hne : i ≠ n := Nat.ne_of_lt hlt
        rw [my_ite_neg hne, Int.add_zero, sumInt_single_ite n i a hlt]
      | inr heq =>
        rw [my_ite_pos heq]
        have hzero : sumInt n (fun j => if i = j then a else 0) = 0 := by
          rw [sumInt_congr n _ (fun _ => (0 : Int))]
          · exact sumInt_zero n
          · intro j hj
            have hne : i ≠ j := by
              rw [heq]
              exact Nat.ne_of_gt hj
            exact my_ite_neg hne
        rw [hzero, Int.zero_add]

private theorem int_le_of_mul_le_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  if hle : a ≤ b then
    exact hle
  else
    have hgt : b < a := Int.lt_of_not_ge hle
    have hpos_mul : 0 < c * (a - b) := Int.mul_pos hc (Int.sub_pos.mpr hgt)
    have hnonpos : c * (a - b) ≤ 0 := by
      rw [Int.mul_sub]
      have hsub := Int.sub_nonneg.mpr h
      have hadd := Int.add_le_add_left hsub (c * a - c * b)
      rw [Int.add_zero] at hadd
      have hcancel : (c * a - c * b) + (c * b - c * a) = 0 := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, ← Int.add_assoc (-(c * b)) (c * b),
            Int.add_left_neg, Int.zero_add, Int.add_right_neg]
      rw [hcancel] at hadd
      exact hadd
    exact False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le hpos_mul hnonpos))

private theorem prodNat_pos : ∀ (n : Nat) (v : Nat → Nat),
    (∀ k, k < n → 0 < v k) → 0 < prodNat n v
  | 0, _, _ => Nat.zero_lt_one
  | n + 1, v, h =>
      Nat.mul_pos (prodNat_pos n v (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

private theorem prodExcept1_eq_prod_of_ge : ∀ (n : Nat) (v : Nat → Nat) (i : Nat),
    n ≤ i → prodExcept1 n v i = prodNat n v
  | 0, _, _, _ => rfl
  | n + 1, v, i, hle => by
      have hne : n ≠ i := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
      have hle' : n ≤ i := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
      change prodExcept1 n v i * (if n = i then 1 else v n) = prodNat n v * v n
      rw [my_ite_neg hne, prodExcept1_eq_prod_of_ge n v i hle']

private theorem prodExcept1_mul : ∀ (n : Nat) (v : Nat → Nat) (i : Nat),
    i < n → prodExcept1 n v i * v i = prodNat n v
  | 0, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, v, i, hi => by
      change (prodExcept1 n v i * (if n = i then 1 else v n)) * v i = prodNat n v * v n
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt =>
        have hne : n ≠ i := Nat.ne_of_gt hlt
        rw [my_ite_neg hne, Nat.mul_right_comm, prodExcept1_mul n v i hlt]
      | inr heq =>
        have hni : n = i := heq.symm
        rw [my_ite_pos hni, Nat.mul_one, ← hni, prodExcept1_eq_prod_of_ge n v n (Nat.le_refl n)]

private theorem prodExcept2_eq_except1_of_ge : ∀ (n : Nat) (v : Nat → Nat) (i j : Nat),
    n ≤ i → prodExcept2 n v i j = prodExcept1 n v j
  | 0, _, _, _, _ => rfl
  | n + 1, v, i, j, hle => by
      have hne : n ≠ i := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
      have hle' : n ≤ i := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
      change prodExcept2 n v i j * (if n = i ∨ n = j then 1 else v n) =
        prodExcept1 n v j * (if n = j then 1 else v n)
      rw [prodExcept2_eq_except1_of_ge n v i j hle']
      if hnj : n = j then
        rw [my_ite_pos (Or.inr hnj), my_ite_pos hnj]
      else
        have hnot : ¬ (n = i ∨ n = j) := fun h => h.elim hne hnj
        rw [my_ite_neg hnot, my_ite_neg hnj]

private theorem prodExcept2_mul_left : ∀ (n : Nat) (v : Nat → Nat) (i j : Nat),
    i < n → i ≠ j → prodExcept2 n v i j * v i = prodExcept1 n v j
  | 0, _, _, _, hi, _ => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, v, i, j, hi, hij => by
      change (prodExcept2 n v i j * (if n = i ∨ n = j then 1 else v n)) * v i =
        prodExcept1 n v j * (if n = j then 1 else v n)
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt =>
        have hni : n ≠ i := Nat.ne_of_gt hlt
        if hnj : n = j then
          rw [my_ite_pos (Or.inr hnj), my_ite_pos hnj, Nat.mul_one, Nat.mul_one]
          exact prodExcept2_mul_left n v i j hlt hij
        else
          have hnot : ¬ (n = i ∨ n = j) := fun h => h.elim hni hnj
          rw [my_ite_neg hnot, my_ite_neg hnj, Nat.mul_right_comm, prodExcept2_mul_left n v i j hlt hij]
      | inr heq =>
        have hni : n = i := heq.symm
        have hnj : n ≠ j := fun h => hij (hni.symm.trans h)
        rw [my_ite_pos (Or.inl hni), my_ite_neg hnj, Nat.mul_one, ← hni,
            prodExcept2_eq_except1_of_ge n v n j (Nat.le_refl n)]

private theorem prodExcept2_symm (n : Nat) (v : Nat → Nat) (i j : Nat) :
    prodExcept2 n v i j = prodExcept2 n v j i := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change prodExcept2 k v i j * (if k = i ∨ k = j then 1 else v k) =
      prodExcept2 k v j i * (if k = j ∨ k = i then 1 else v k)
    rw [ih]
    if h : k = i ∨ k = j then
      have h' : k = j ∨ k = i := h.elim Or.inr Or.inl
      rw [my_ite_pos h, my_ite_pos h']
    else
      have h' : ¬ (k = j ∨ k = i) := fun hc => h (hc.elim Or.inr Or.inl)
      rw [my_ite_neg h, my_ite_neg h']

private theorem prodExcept2_mul_right (n : Nat) (v : Nat → Nat) (i j : Nat)
    (hj : j < n) (hij : i ≠ j) : prodExcept2 n v i j * v j = prodExcept1 n v i := by
  rw [prodExcept2_symm]
  exact prodExcept2_mul_left n v j i hj hij.symm

private theorem prodExcept2_mul_both (n : Nat) (v : Nat → Nat) (i j : Nat)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    prodExcept2 n v i j * (v i * v j) = prodNat n v := by
  rw [← Nat.mul_assoc, prodExcept2_mul_left n v i j hi hij, prodExcept1_mul n v j hj]

/-! ### 3. Zero-Division Collatz-Wielandt Engine (Self-Contained Pure-Init) -/

def matVecNat (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat :=
  sumNat n (fun j => M i j * v j)

def quadFormInt (n : Nat) (M : Nat → Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (M i j) * (x i * x j)))

def normSqInt (n : Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => x i * x i)

def laplacianEdgeSum (n : Nat) (A : Nat → Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (A i j) * ((x i - x j) * (x i - x j))))

def signlessEdgeSum (n : Nat) (A : Nat → Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (A i j) * ((x i + x j) * (x i + x j))))

theorem normSqInt_abs (n : Nat) (x : Nat → Int) :
    normSqInt n (fun i => absInt (x i)) = normSqInt n x :=
  sumInt_congr n _ _ (fun i _ => absInt_sq (x i))

private theorem cw_upper_step_monotone (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (h : ∀ j, j < n → q * matVecNat n M v j ≤ p * v j) :
    ∀ i, i < n → q * matVecNat n M (matVecNat n M v) i ≤ p * matVecNat n M v i := by
  intro i _
  dsimp only [matVecNat]
  rw [sumNat_mul_left q, sumNat_mul_left p]
  apply sumNat_le n
  intro j hj
  rw [Nat.mul_left_comm q (M i j), Nat.mul_left_comm p (M i j)]
  exact Nat.mul_le_mul_left (M i j) (h j hj)

private theorem amgm_weighted_pair (a b : Nat) (xi xj : Int) :
    2 * (Int.ofNat a * Int.ofNat b * (xi * xj)) ≤
      Int.ofNat b * Int.ofNat b * (xi * xi) + Int.ofNat a * Int.ofNat a * (xj * xj) := by
  have hsq : 0 ≤ (Int.ofNat b * xi - Int.ofNat a * xj) * (Int.ofNat b * xi - Int.ofNat a * xj) :=
    sq_nonneg _
  have hexp : (Int.ofNat b * xi - Int.ofNat a * xj) * (Int.ofNat b * xi - Int.ofNat a * xj) =
      (Int.ofNat b * Int.ofNat b * (xi * xi) + Int.ofNat a * Int.ofNat a * (xj * xj)) -
      2 * (Int.ofNat a * Int.ofNat b * (xi * xj)) := by
    have t1 : (Int.ofNat b * xi) * (Int.ofNat b * xi) = Int.ofNat b * Int.ofNat b * (xi * xi) := by
      rw [Int.mul_assoc, Int.mul_left_comm xi (Int.ofNat b), ← Int.mul_assoc]
    have t2 : (Int.ofNat a * xj) * (Int.ofNat a * xj) = Int.ofNat a * Int.ofNat a * (xj * xj) := by
      rw [Int.mul_assoc, Int.mul_left_comm xj (Int.ofNat a), ← Int.mul_assoc]
    have t3 : (Int.ofNat b * xi) * (Int.ofNat a * xj) = Int.ofNat a * Int.ofNat b * (xi * xj) := by
      rw [Int.mul_assoc, Int.mul_left_comm xi (Int.ofNat a), ← Int.mul_assoc, Int.mul_comm (Int.ofNat b) (Int.ofNat a)]
    have t4 : (Int.ofNat a * xj) * (Int.ofNat b * xi) = Int.ofNat a * Int.ofNat b * (xi * xj) := by
      rw [Int.mul_assoc, Int.mul_left_comm xj (Int.ofNat b), ← Int.mul_assoc, Int.mul_comm xj xi]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, t1, t2, t3, t4, int_two_mul]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add, Int.neg_neg, Int.neg_add]
    rw [Int.add_assoc (Int.ofNat b * Int.ofNat b * (xi * xi)) (-(Int.ofNat a * Int.ofNat b * (xi * xj)))]
    rw [← Int.add_assoc (-(Int.ofNat a * Int.ofNat b * (xi * xj))) (-(Int.ofNat a * Int.ofNat b * (xi * xj)))]
    rw [Int.add_comm (-(Int.ofNat a * Int.ofNat b * (xi * xj)) + -(Int.ofNat a * Int.ofNat b * (xi * xj)))
        (Int.ofNat a * Int.ofNat a * (xj * xj))]
    rw [← Int.add_assoc (Int.ofNat b * Int.ofNat b * (xi * xi)) (Int.ofNat a * Int.ofNat a * (xj * xj))]
  rw [hexp] at hsq
  exact Int.sub_nonneg.mp hsq

private theorem pair_term_bound (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (x : Nat → Int)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    2 * Int.ofNat (prodNat n v) * (Int.ofNat (M i j) * (x i * x j)) ≤
      Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i) +
      Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j) := by
  if hij : i = j then
    rw [hij]
    have hmul : prodExcept1 n v j * (M j j * v j) = prodNat n v * M j j := by
      rw [Nat.mul_left_comm, prodExcept1_mul n v j hj, Nat.mul_comm]
    rw [hmul, int_ofNat_mul, int_two_mul, Int.add_mul, Int.mul_assoc]
    exact Int.le_refl _
  else
    have hbase := amgm_weighted_pair (v i) (v j) (x i) (x j)
    have hcoeff : 0 ≤ Int.ofNat (M i j * prodExcept2 n v i j) := Int.natCast_nonneg _
    have hscaled := Int.mul_le_mul_of_nonneg_left hbase hcoeff
    have hlhs : Int.ofNat (M i j * prodExcept2 n v i j) * (2 * (Int.ofNat (v i) * Int.ofNat (v j) * (x i * x j))) =
        2 * Int.ofNat (prodNat n v) * (Int.ofNat (M i j) * (x i * x j)) := by
      have hp : prodExcept2 n v i j * (v i * v j) = prodNat n v :=
        prodExcept2_mul_both n v i j hi hj hij
      rw [int_ofNat_mul, Int.mul_left_comm _ 2]
      rw [← Int.mul_assoc (Int.ofNat (M i j) * Int.ofNat (prodExcept2 n v i j)) (Int.ofNat (v i) * Int.ofNat (v j)) (x i * x j)]
      rw [Int.mul_assoc (Int.ofNat (M i j)) (Int.ofNat (prodExcept2 n v i j)) (Int.ofNat (v i) * Int.ofNat (v j))]
      rw [← int_ofNat_mul (v i) (v j), ← int_ofNat_mul (prodExcept2 n v i j), hp]
      rw [Int.mul_comm (Int.ofNat (M i j)) (Int.ofNat (prodNat n v))]
      rw [Int.mul_assoc (Int.ofNat (prodNat n v)) (Int.ofNat (M i j)) (x i * x j)]
      rw [← Int.mul_assoc 2 (Int.ofNat (prodNat n v)) (Int.ofNat (M i j) * (x i * x j))]
    have hr1 : Int.ofNat (M i j * prodExcept2 n v i j) * (Int.ofNat (v j) * Int.ofNat (v j) * (x i * x i)) =
        Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i) := by
      have hp := prodExcept2_mul_right n v i j hj hij
      rw [← Int.mul_assoc, ← int_ofNat_mul (v j) (v j), ← int_ofNat_mul (M i j * prodExcept2 n v i j)]
      have hnat : (M i j * prodExcept2 n v i j) * (v j * v j) = prodExcept1 n v i * (M i j * v j) := by
        rw [Nat.mul_assoc (M i j), ← Nat.mul_assoc (prodExcept2 n v i j) (v j) (v j), hp]
        rw [Nat.mul_left_comm (M i j) (prodExcept1 n v i) (v j)]
      rw [hnat]
    have hr2 : Int.ofNat (M i j * prodExcept2 n v i j) * (Int.ofNat (v i) * Int.ofNat (v i) * (x j * x j)) =
        Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j) := by
      have hp := prodExcept2_mul_left n v i j hi hij
      rw [← Int.mul_assoc, ← int_ofNat_mul (v i) (v i), ← int_ofNat_mul (M i j * prodExcept2 n v i j)]
      have hnat : (M i j * prodExcept2 n v i j) * (v i * v i) = prodExcept1 n v j * (M i j * v i) := by
        rw [Nat.mul_assoc (M i j), ← Nat.mul_assoc (prodExcept2 n v i j) (v i) (v i), hp]
        rw [Nat.mul_left_comm (M i j) (prodExcept1 n v j) (v i)]
      rw [hnat]
    rw [hlhs, Int.mul_add, hr1, hr2] at hscaled
    exact hscaled

private theorem cw_quad_upper_sound (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hvpos : ∀ i, i < n → 0 < v i)
    (hbound : ∀ i, i < n → q * matVecNat n M v i ≤ p * v i)
    (x : Nat → Int) :
    Int.ofNat q * quadFormInt n M x ≤ Int.ofNat p * normSqInt n x := by
  have hpi_pos : 0 < prodNat n v := prodNat_pos n v hvpos
  have h2pi_pos : (0 : Int) < 2 * Int.ofNat (prodNat n v) :=
    Int.mul_pos (by decide : (0 : Int) < 2) (int_ofNat_lt_ofNat hpi_pos)
  have hstep1 : 2 * Int.ofNat (prodNat n v) * quadFormInt n M x ≤
      2 * sumInt n (fun i => Int.ofNat (prodExcept1 n v i * matVecNat n M v i) * (x i * x i)) := by
    dsimp only [quadFormInt]
    rw [sumInt_mul_left]
    have hinner : sumInt n (fun i => 2 * Int.ofNat (prodNat n v) * sumInt n (fun j => Int.ofNat (M i j) * (x i * x j))) =
        sumInt n (fun i => sumInt n (fun j => 2 * Int.ofNat (prodNat n v) * (Int.ofNat (M i j) * (x i * x j)))) :=
      sumInt_congr n _ _ (fun i _ => sumInt_mul_left _ n _)
    rw [hinner]
    have hle_sum :
        sumInt n (fun i => sumInt n (fun j => 2 * Int.ofNat (prodNat n v) * (Int.ofNat (M i j) * (x i * x j)))) ≤
        sumInt n (fun i => sumInt n (fun j =>
          Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i) +
          Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j))) :=
      sumInt_le n _ _ (fun i hi => sumInt_le n _ _ (fun j hj => pair_term_bound n M v x i j hi hj))
    refine Int.le_trans hle_sum ?_
    have hsplit :
        sumInt n (fun i => sumInt n (fun j =>
          Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i) +
          Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j))) =
        sumInt n (fun i => sumInt n (fun j => Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i))) +
        sumInt n (fun i => sumInt n (fun j => Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j))) := by
      rw [sumInt_congr n _ _ (fun i _ => sumInt_add n _ _), sumInt_add]
    rw [hsplit]
    have hpart1 :
        sumInt n (fun i => sumInt n (fun j => Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i))) =
        sumInt n (fun i => Int.ofNat (prodExcept1 n v i * matVecNat n M v i) * (x i * x i)) := by
      apply sumInt_congr n
      intro i _
      have hfac : sumInt n (fun j => Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i)) =
          (x i * x i) * sumInt n (fun j => Int.ofNat (prodExcept1 n v i * (M i j * v j))) := by
        rw [sumInt_mul_left]
        exact sumInt_congr n _ _ (fun j _ => Int.mul_comm _ _)
      rw [hfac, ← sumInt_ofNat, ← sumNat_mul_left (prodExcept1 n v i) n (fun j => M i j * v j),
          Int.mul_comm (x i * x i)]
      rfl
    have hpart2 :
        sumInt n (fun i => sumInt n (fun j => Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j))) =
        sumInt n (fun i => Int.ofNat (prodExcept1 n v i * matVecNat n M v i) * (x i * x i)) := by
      rw [sumInt_swap]
      have hsym_eq :
          sumInt n (fun j => sumInt n (fun i => Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j))) =
          sumInt n (fun j => sumInt n (fun i => Int.ofNat (prodExcept1 n v j * (M j i * v i)) * (x j * x j))) :=
        sumInt_congr n _ _ (fun j hj => sumInt_congr n _ _ (fun i hi => by rw [hsym i j hi hj]))
      rw [hsym_eq]
      exact hpart1
    rw [hpart1, hpart2, ← int_two_mul]
    exact Int.le_refl _
  have hstep2 : 2 * Int.ofNat (prodNat n v) * (Int.ofNat q * quadFormInt n M x) ≤
      2 * Int.ofNat (prodNat n v) * (Int.ofNat p * normSqInt n x) := by
    have hmul_q := Int.mul_le_mul_of_nonneg_left hstep1 (int_ofNat_nonneg q)
    rw [Int.mul_left_comm (Int.ofNat q)] at hmul_q
    refine Int.le_trans hmul_q ?_
    rw [Int.mul_left_comm (Int.ofNat q) 2, sumInt_mul_left (Int.ofNat q)]
    have hbound_sum :
        sumInt n (fun i => Int.ofNat q * (Int.ofNat (prodExcept1 n v i * matVecNat n M v i) * (x i * x i))) ≤
        sumInt n (fun i => Int.ofNat (prodNat n v) * (Int.ofNat p * (x i * x i))) := by
      apply sumInt_le n
      intro i hi
      rw [← Int.mul_assoc (Int.ofNat q), ← int_ofNat_mul q,
          ← Int.mul_assoc (Int.ofNat (prodNat n v)), ← int_ofNat_mul (prodNat n v) p]
      have hnat_le : q * (prodExcept1 n v i * matVecNat n M v i) ≤ prodNat n v * p := by
        rw [Nat.mul_left_comm q (prodExcept1 n v i)]
        have h1 := Nat.mul_le_mul_left (prodExcept1 n v i) (hbound i hi)
        rw [Nat.mul_left_comm (prodExcept1 n v i) p (v i), prodExcept1_mul n v i hi,
            Nat.mul_comm p (prodNat n v)] at h1
        exact h1
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hnat_le) (sq_nonneg (x i))
    have hmul2 := Int.mul_le_mul_of_nonneg_left hbound_sum (by decide : (0 : Int) ≤ 2)
    refine Int.le_trans hmul2 ?_
    rw [← sumInt_mul_left (Int.ofNat (prodNat n v)), ← sumInt_mul_left (Int.ofNat p)]
    rw [← Int.mul_assoc 2 (Int.ofNat (prodNat n v))]
    exact Int.le_refl _
  exact int_le_of_mul_le_mul_left_pos h2pi_pos hstep2

/-! ### 4. Target 4.4g: Exact Lagrange Clique Identity & Fractional Clique-Deflated Laplacian -/

/-- Exact Constructive Lagrange Clique Identity (Arbitrary `n`, Arbitrary Nonnegative Weight Vector `c`):
    `sum_{i,j} c_i c_j (x_i - x_j)^2 + 2 * (sum_i c_i x_i)^2 = 2 * (sum_j c_j) * (sum_i c_i x_i^2)`. -/
theorem clique_edgeSum_eq_lagrange (n : Nat) (c : Nat → Nat) (x : Nat → Int) :
    sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j)))) +
      2 * (sumInt n (fun i => Int.ofNat (c i) * x i) * sumInt n (fun j => Int.ofNat (c j) * x j)) =
    2 * Int.ofNat (sumNat n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i)) := by
  have hsq :
      2 * (sumInt n (fun i => Int.ofNat (c i) * x i) * sumInt n (fun j => Int.ofNat (c j) * x j)) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (2 * (x i * x j)))) := by
    rw [sumInt_mul_right (sumInt n (fun j => Int.ofNat (c j) * x j))]
    rw [sumInt_mul_left 2]
    apply sumInt_congr n
    intro i _
    rw [sumInt_mul_left (Int.ofNat (c i) * x i), sumInt_mul_left 2]
    apply sumInt_congr n
    intro j _
    rw [int_ofNat_mul (c i) (c j)]
    rw [Int.mul_assoc (Int.ofNat (c i)) (x i), Int.mul_left_comm (x i) (Int.ofNat (c j)) (x j),
        ← Int.mul_assoc (Int.ofNat (c i)) (Int.ofNat (c j)),
        Int.mul_left_comm 2 (Int.ofNat (c i) * Int.ofNat (c j)) (x i * x j)]
  rw [hsq, ← sumInt_add]
  have hcomb :
      sumInt n (fun i =>
        sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j))) +
        sumInt n (fun j => Int.ofNat (c i * c j) * (2 * (x i * x j)))) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x i * x i))) +
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x j * x j))) := by
    have hrow : ∀ i, i < n →
        sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j))) +
        sumInt n (fun j => Int.ofNat (c i * c j) * (2 * (x i * x j))) =
        sumInt n (fun j => Int.ofNat (c i * c j) * (x i * x i)) +
        sumInt n (fun j => Int.ofNat (c i * c j) * (x j * x j)) := by
      intro i _
      rw [← sumInt_add, ← sumInt_add]
      apply sumInt_congr n
      intro j _
      rw [← Int.mul_add, sq_sub_add_two_mul, Int.mul_add]
    rw [sumInt_congr n _ _ hrow, sumInt_add]
  rw [hcomb]
  have hleft :
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x i * x i))) =
      Int.ofNat (sumNat n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i)) := by
    rw [sumInt_mul_left]
    apply sumInt_congr n
    intro i _
    rw [sumInt_ofNat, sumInt_mul_right (Int.ofNat (c i) * (x i * x i))]
    apply sumInt_congr n
    intro j _
    rw [int_ofNat_mul, Int.mul_comm (Int.ofNat (c j)) (Int.ofNat (c i) * (x i * x i)),
        Int.mul_right_comm (Int.ofNat (c i)) (x i * x i) (Int.ofNat (c j))]
  have hright :
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x j * x j))) =
      Int.ofNat (sumNat n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i)) := by
    rw [sumInt_swap]
    have hsw :
        sumInt n (fun j => sumInt n (fun i => Int.ofNat (c i * c j) * (x j * x j))) =
        sumInt n (fun j => sumInt n (fun i => Int.ofNat (c j * c i) * (x j * x j))) :=
      sumInt_congr n _ _ (fun j _ => sumInt_congr n _ _ (fun i _ => by rw [Nat.mul_comm (c i) (c j)]))
    rw [hsw]
    exact hleft
  rw [hleft, hright, ← int_two_mul, ← Int.mul_assoc]

/-- Universal Clique Quadratic Upper Bound: for EVERY `n`, `c`, `x`,
    `sum_{i,j} c_i c_j (x_i - x_j)^2 <= 2 * |C| * sum_i c_i x_i^2`. -/
theorem clique_edgeSum_le_diag (n : Nat) (c : Nat → Nat) (x : Nat → Int) :
    sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j)))) ≤
      2 * Int.ofNat (sumNat n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i)) := by
  have h0 : (0 : Int) ≤
      2 * (sumInt n (fun i => Int.ofNat (c i) * x i) * sumInt n (fun j => Int.ofNat (c j) * x j)) :=
    Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (sq_nonneg _)
  have hadd := Int.add_le_add_left h0
    (sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j)))))
  rw [Int.add_zero, clique_edgeSum_eq_lagrange] at hadd
  exact hadd

def cliqueCov : List (Nat × (Nat → Nat)) → Nat → Nat → Nat
  | [], _, _ => 0
  | (w, c) :: rest, i, j => w * (c i * c j) + cliqueCov rest i j

def cliqueDiag (n : Nat) : List (Nat × (Nat → Nat)) → Nat → Nat
  | [], _ => 0
  | (w, c) :: rest, i => w * (sumNat n c * c i) + cliqueDiag n rest i

/-- Universal Arbitrary-List Weighted Clique Packing Majorant (Structural Induction on `cliques`). -/
theorem cliquePacking_edgeSum_le_diag (n : Nat) (cliques : List (Nat × (Nat → Nat))) (x : Nat → Int) :
    laplacianEdgeSum n (cliqueCov cliques) x ≤
      2 * sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i) * (x i * x i)) := by
  induction cliques with
  | nil =>
    dsimp only [laplacianEdgeSum, cliqueCov, cliqueDiag]
    have hl : sumInt n (fun i => sumInt n (fun j => Int.ofNat 0 * ((x i - x j) * (x i - x j)))) = 0 := by
      rw [sumInt_congr n _ (fun _ => (0 : Int))]
      · exact sumInt_zero n
      · intro i _
        rw [sumInt_congr n _ (fun _ => (0 : Int))]
        · exact sumInt_zero n
        · intro j _; exact Int.zero_mul _
    have hr : sumInt n (fun i => Int.ofNat 0 * (x i * x i)) = 0 := by
      rw [sumInt_congr n _ (fun _ => (0 : Int))]
      · exact sumInt_zero n
      · intro i _; exact Int.zero_mul _
    rw [hl, hr, Int.mul_zero]
    exact Int.le_refl 0
  | cons wc rest ih =>
    cases wc with
    | mk w c =>
      have hlhs : laplacianEdgeSum n (cliqueCov ((w, c) :: rest)) x =
          Int.ofNat w * sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j)))) +
          laplacianEdgeSum n (cliqueCov rest) x := by
        dsimp only [laplacianEdgeSum, cliqueCov]
        have hrow : ∀ i, i < n →
            sumInt n (fun j => Int.ofNat (w * (c i * c j) + cliqueCov rest i j) * ((x i - x j) * (x i - x j))) =
            Int.ofNat w * sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j))) +
            sumInt n (fun j => Int.ofNat (cliqueCov rest i j) * ((x i - x j) * (x i - x j))) := by
          intro i _
          rw [sumInt_mul_left (Int.ofNat w), ← sumInt_add]
          apply sumInt_congr n
          intro j _
          rw [int_ofNat_add, int_ofNat_mul, Int.add_mul, Int.mul_assoc]
        rw [sumInt_congr n _ _ hrow, sumInt_add, ← sumInt_mul_left (Int.ofNat w)]
      have hrhs : 2 * sumInt n (fun i => Int.ofNat (cliqueDiag n ((w, c) :: rest) i) * (x i * x i)) =
          Int.ofNat w * (2 * Int.ofNat (sumNat n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i))) +
          2 * sumInt n (fun i => Int.ofNat (cliqueDiag n rest i) * (x i * x i)) := by
        dsimp only [cliqueDiag]
        have hsp : sumInt n (fun i => Int.ofNat (w * (sumNat n c * c i) + cliqueDiag n rest i) * (x i * x i)) =
            sumInt n (fun i => Int.ofNat (w * (sumNat n c * c i)) * (x i * x i)) +
            sumInt n (fun i => Int.ofNat (cliqueDiag n rest i) * (x i * x i)) := by
          rw [← sumInt_add]
          apply sumInt_congr n
          intro i _
          rw [int_ofNat_add, Int.add_mul]
        rw [hsp, Int.mul_add]
        have hterm : 2 * sumInt n (fun i => Int.ofNat (w * (sumNat n c * c i)) * (x i * x i)) =
            Int.ofNat w * (2 * Int.ofNat (sumNat n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i))) := by
          rw [sumInt_mul_left (2 * Int.ofNat (sumNat n c)), sumInt_mul_left (Int.ofNat w), sumInt_mul_left 2]
          apply sumInt_congr n
          intro i _
          rw [int_ofNat_mul w, int_ofNat_mul (sumNat n c)]
          rw [Int.mul_assoc (Int.ofNat w) (Int.ofNat (sumNat n c) * Int.ofNat (c i)) (x i * x i)]
          rw [Int.mul_left_comm 2 (Int.ofNat w)]
          rw [Int.mul_assoc (Int.ofNat (sumNat n c)) (Int.ofNat (c i)) (x i * x i)]
          rw [← Int.mul_assoc 2 (Int.ofNat (sumNat n c)) (Int.ofNat (c i) * (x i * x i))]
        rw [hterm]
      rw [hlhs, hrhs]
      have hhead := Int.mul_le_mul_of_nonneg_left (clique_edgeSum_le_diag n c x) (Int.natCast_nonneg w)
      exact Int.add_le_add hhead ih

def deflatedMat (n : Nat) (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat) (i j : Nat) : Nat :=
  if i = j then cliqueDiag n cliques i + sumNat n (fun k => rem i k) else rem i j

theorem deflatedMat_symm (n : Nat) (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat)
    (hrem_sym : ∀ i j, i < n → j < n → rem i j = rem j i) :
    ∀ i j, i < n → j < n → deflatedMat n cliques rem i j = deflatedMat n cliques rem j i := by
  intro i j hi hj
  dsimp only [deflatedMat]
  if hij : i = j then
    rw [hij]
  else
    have hji : j ≠ i := fun h => hij h.symm
    rw [my_ite_neg hij, my_ite_neg hji]
    exact hrem_sym i j hi hj

/-- Exact Identity Expanding `2 * |x|^T M_C |x|` into Clique Diagonal + Residual Signless Edge Sum. -/
theorem two_quadForm_deflatedMat_eq (n : Nat) (cliques : List (Nat × (Nat → Nat)))
    (rem : Nat → Nat → Nat)
    (hrem_sym : ∀ i j, i < n → j < n → rem i j = rem j i)
    (hrem_diag : ∀ i, i < n → rem i i = 0)
    (y : Nat → Int) :
    2 * quadFormInt n (deflatedMat n cliques rem) y =
      2 * sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i) * (y i * y i)) +
      signlessEdgeSum n rem y := by
  have hquad_split : quadFormInt n (deflatedMat n cliques rem) y =
      sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i + sumNat n (fun k => rem i k)) * (y i * y i)) +
      quadFormInt n rem y := by
    dsimp only [quadFormInt, deflatedMat]
    rw [← sumInt_add]
    apply sumInt_congr n
    intro i hi
    have hrow :
        sumInt n (fun j => Int.ofNat (if i = j then cliqueDiag n cliques i + sumNat n (fun k => rem i k) else rem i j) * (y i * y j)) =
        sumInt n (fun j =>
          (if i = j then Int.ofNat (cliqueDiag n cliques i + sumNat n (fun k => rem i k)) * (y i * y i) else 0) +
          Int.ofNat (rem i j) * (y i * y j)) := by
      apply sumInt_congr n
      intro j hj
      if hij : i = j then
        rw [hij, my_ite_pos rfl, my_ite_pos rfl, hrem_diag j hj]
        change Int.ofNat (cliqueDiag n cliques j + sumNat n (fun k => rem j k)) * (y j * y j) =
          Int.ofNat (cliqueDiag n cliques j + sumNat n (fun k => rem j k)) * (y j * y j) + 0 * (y j * y j)
        rw [Int.zero_mul, Int.add_zero]
      else
        rw [my_ite_neg hij, my_ite_neg hij, Int.zero_add]
    rw [hrow, sumInt_add, sumInt_single_ite n i _ hi]
  rw [hquad_split, Int.mul_add]
  have hdiag_split :
      2 * sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i + sumNat n (fun k => rem i k)) * (y i * y i)) =
      2 * sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i) * (y i * y i)) +
      2 * sumInt n (fun i => Int.ofNat (sumNat n (fun k => rem i k)) * (y i * y i)) := by
    rw [← Int.mul_add, ← sumInt_add]
    apply congrArg (2 * ·)
    apply sumInt_congr n
    intro i _
    rw [int_ofNat_add, Int.add_mul]
  rw [hdiag_split, Int.add_assoc]
  apply congrArg (2 * sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i) * (y i * y i)) + ·)
  -- Show 2 * sum_i (sum_j rem i j) y_i^2 + 2 * sum_{i,j} rem i j y_i y_j = sum_{i,j} rem i j (y_i + y_j)^2
  have hd1 : sumInt n (fun i => Int.ofNat (sumNat n (fun j => rem i j)) * (y i * y i)) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (rem i j) * (y i * y i))) := by
    apply sumInt_congr n
    intro i _
    rw [sumInt_ofNat, sumInt_mul_right (y i * y i)]
  have hd2 : sumInt n (fun i => Int.ofNat (sumNat n (fun j => rem i j)) * (y i * y i)) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (rem i j) * (y j * y j))) := by
    rw [hd1, sumInt_swap]
    apply sumInt_congr n
    intro i hi
    apply sumInt_congr n
    intro j hj
    rw [hrem_sym j i hj hi]
  rw [int_two_mul (sumInt n (fun i => Int.ofNat (sumNat n (fun k => rem i k)) * (y i * y i)))]
  conv => lhs; arg 1; arg 1; rw [hd1]
  conv => lhs; arg 1; arg 2; rw [hd2]
  dsimp only [quadFormInt, signlessEdgeSum]
  rw [sumInt_mul_left 2]
  have hq2 : sumInt n (fun i => 2 * sumInt n (fun j => Int.ofNat (rem i j) * (y i * y j))) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (rem i j) * (2 * (y i * y j)))) :=
    sumInt_congr n _ _ (fun i _ => by
      rw [sumInt_mul_left 2]
      exact sumInt_congr n _ _ (fun j _ => Int.mul_left_comm 2 (Int.ofNat (rem i j)) (y i * y j)))
  rw [hq2, ← sumInt_add, ← sumInt_add]
  apply sumInt_congr n
  intro i _
  rw [← sumInt_add, ← sumInt_add]
  apply sumInt_congr n
  intro j _
  rw [← Int.mul_add, ← Int.mul_add, sq_add_expand]

/-- Universal Fractional Clique-Deflated Laplacian Domination (Arbitrary `n`, Arbitrary Packing):
    `dScale * (2 x^T L(G) x) <= 2 * |x|^T M_C(G) |x|`. -/
theorem laplacian_le_cliqueDeflated_quad (n : Nat) (A : Nat → Nat → Nat)
    (dScale : Nat) (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat)
    (hrem_sym : ∀ i j, i < n → j < n → rem i j = rem j i)
    (hrem_diag : ∀ i, i < n → rem i i = 0)
    (hsplit : ∀ i j, i < n → j < n → i ≠ j → dScale * A i j = cliqueCov cliques i j + rem i j)
    (x : Nat → Int) :
    Int.ofNat dScale * laplacianEdgeSum n A x ≤
      2 * quadFormInt n (deflatedMat n cliques rem) (fun i => absInt (x i)) := by
  have hdecomp : Int.ofNat dScale * laplacianEdgeSum n A x =
      laplacianEdgeSum n (cliqueCov cliques) x + laplacianEdgeSum n rem x := by
    dsimp only [laplacianEdgeSum]
    rw [sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr n
    intro i hi
    rw [sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr n
    intro j hj
    if hij : i = j then
      rw [hij, Int.sub_self, Int.zero_mul, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]
    else
      rw [← Int.mul_assoc, ← int_ofNat_mul, hsplit i j hi hj hij, int_ofNat_add, Int.add_mul]
  rw [hdecomp, two_quadForm_deflatedMat_eq n cliques rem hrem_sym hrem_diag (fun i => absInt (x i))]
  have habs_diag :
      sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i) * (absInt (x i) * absInt (x i))) =
      sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i) * (x i * x i)) :=
    sumInt_congr n _ _ (fun i _ => by rw [absInt_sq])
  rw [habs_diag]
  have hrem_le : laplacianEdgeSum n rem x ≤ signlessEdgeSum n rem (fun i => absInt (x i)) := by
    dsimp only [laplacianEdgeSum, signlessEdgeSum]
    exact sumInt_le n _ _ (fun i _ => sumInt_le n _ _ (fun j _ =>
      Int.mul_le_mul_of_nonneg_left (sq_sub_le_sq_abs_add (x i) (x j)) (Int.natCast_nonneg (rem i j))))
  exact Int.add_le_add (cliquePacking_edgeSum_le_diag n cliques x) hrem_le

/-- TARGET 4.4g MASTER THEOREM (ARBITRARY `n`, ARBITRARY GRAPH `A`, ARBITRARY CLIQUE PACKING):
    If `v_i > 0` and `q * (M_C v)_i <= p * v_i` for all `i < n`, then for EVERY `x : Nat → Int`,
    `q * dScale * (2 * x^T L(G) x) <= 2 * p * (x^T x)`, i.e. `mu_1(L(G)) <= p / (q * dScale)`! -/
theorem laplacian_cw_cliqueDeflated_upper (n : Nat) (A : Nat → Nat → Nat)
    (dScale : Nat) (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat)
    (hrem_sym : ∀ i j, i < n → j < n → rem i j = rem j i)
    (hrem_diag : ∀ i, i < n → rem i i = 0)
    (hsplit : ∀ i j, i < n → j < n → i ≠ j → dScale * A i j = cliqueCov cliques i j + rem i j)
    (v : Nat → Nat) (p q : Nat)
    (hvpos : ∀ i, i < n → 0 < v i)
    (hbound : ∀ i, i < n → q * matVecNat n (deflatedMat n cliques rem) v i ≤ p * v i)
    (x : Nat → Int) :
    Int.ofNat q * (Int.ofNat dScale * laplacianEdgeSum n A x) ≤ 2 * (Int.ofNat p * normSqInt n x) := by
  have h1 := Int.mul_le_mul_of_nonneg_left
    (laplacian_le_cliqueDeflated_quad n A dScale cliques rem hrem_sym hrem_diag hsplit x)
    (int_ofNat_nonneg q)
  have hcw := cw_quad_upper_sound n (deflatedMat n cliques rem) v p q
    (deflatedMat_symm n cliques rem hrem_sym) hvpos hbound (fun i => absInt (x i))
  rw [normSqInt_abs] at hcw
  have h2 := Int.mul_le_mul_of_nonneg_left hcw (by decide : (0 : Int) ≤ 2)
  rw [Int.mul_left_comm (Int.ofNat q) 2] at h1
  exact Int.le_trans h1 h2

/-- Universal Two-Sided Exact-Rational Laplacian Rayleigh Sandwich Consistency:
    Any constructive Rayleigh witness `L_ray = pLo / qLo` and Target 4.4g upper certificate
    `U_k(M_C) / dScale = pHi / (qHi * dScale)` satisfy `pLo * (qHi * dScale) <= pHi * qLo`. -/
theorem laplacian_rayleigh_sandwich_consistent (n : Nat) (A : Nat → Nat → Nat)
    (pLo qLo pHi qHi dScale : Nat) (z : Nat → Int)
    (hzpos : (0 : Int) < normSqInt n z)
    (hray : Int.ofNat pLo * (2 * normSqInt n z) ≤ Int.ofNat qLo * laplacianEdgeSum n A z)
    (hup : Int.ofNat qHi * (Int.ofNat dScale * laplacianEdgeSum n A z) ≤ 2 * (Int.ofNat pHi * normSqInt n z)) :
    pLo * (qHi * dScale) ≤ pHi * qLo := by
  have h2z_pos : (0 : Int) < 2 * normSqInt n z := Int.mul_pos (by decide : (0 : Int) < 2) hzpos
  have hA := Int.mul_le_mul_of_nonneg_left hray (int_ofNat_nonneg (qHi * dScale))
  have hB := Int.mul_le_mul_of_nonneg_left hup (int_ofNat_nonneg qLo)
  have hmid : Int.ofNat (qHi * dScale) * (Int.ofNat qLo * laplacianEdgeSum n A z) =
      Int.ofNat qLo * (Int.ofNat qHi * (Int.ofNat dScale * laplacianEdgeSum n A z)) := by
    rw [int_ofNat_mul, Int.mul_assoc, Int.mul_left_comm (Int.ofNat dScale) (Int.ofNat qLo),
        Int.mul_left_comm (Int.ofNat qHi) (Int.ofNat qLo)]
  rw [hmid] at hA
  have hcomb := Int.le_trans hA hB
  have hlhs : Int.ofNat (qHi * dScale) * (Int.ofNat pLo * (2 * normSqInt n z)) =
      (2 * normSqInt n z) * Int.ofNat (pLo * (qHi * dScale)) := by
    rw [Int.mul_left_comm (Int.ofNat (qHi * dScale)) (Int.ofNat pLo) (2 * normSqInt n z),
        Int.mul_comm (Int.ofNat (qHi * dScale)) (2 * normSqInt n z),
        Int.mul_left_comm (Int.ofNat pLo) (2 * normSqInt n z) (Int.ofNat (qHi * dScale)),
        int_ofNat_mul pLo (qHi * dScale)]
  have hrhs : Int.ofNat qLo * (2 * (Int.ofNat pHi * normSqInt n z)) =
      (2 * normSqInt n z) * Int.ofNat (pHi * qLo) := by
    rw [Int.mul_left_comm (Int.ofNat qLo) 2 (Int.ofNat pHi * normSqInt n z),
        Int.mul_left_comm (Int.ofNat qLo) (Int.ofNat pHi) (normSqInt n z),
        Int.mul_comm (Int.ofNat qLo) (normSqInt n z),
        Int.mul_left_comm (Int.ofNat pHi) (normSqInt n z) (Int.ofNat qLo),
        ← Int.mul_assoc 2 (normSqInt n z) (Int.ofNat pHi * Int.ofNat qLo),
        int_ofNat_mul pHi qLo]
  rw [hlhs, hrhs] at hcomb
  exact Int.ofNat_le.mp (int_le_of_mul_le_mul_left_pos h2z_pos hcomb)

/-- Universal Canonical Fractional Triangle Packing Edge Validity:
    If edge `(i, j)` participates in `tau = sum_k flag(k)` triangles (`tau > 0`) and each
    triangle gets weight `w(k)` with `tau * w(k) <= dScale`, then total edge weight `<= dScale`. -/
theorem canonical_triangle_edge_valid (n : Nat) (flag w : Nat → Nat) (dScale : Nat)
    (hflag : ∀ k, k < n → flag k ≤ 1)
    (htau_pos : 0 < sumNat n flag)
    (hw : ∀ k, k < n → sumNat n flag * w k ≤ dScale) :
    sumNat n (fun k => flag k * w k) ≤ dScale := by
  have hmul : sumNat n flag * sumNat n (fun k => flag k * w k) ≤ sumNat n flag * dScale := by
    rw [sumNat_mul_left (sumNat n flag), sumNat_mul_right dScale]
    apply sumNat_le n
    intro k hk
    rw [Nat.mul_left_comm (sumNat n flag) (flag k) (w k)]
    have _ := hflag k hk
    exact Nat.mul_le_mul_left (flag k) (hw k hk)
  exact Nat.le_of_mul_le_mul_left hmul htau_pos

/-! ### 5. Concrete Kernel-Checked Witnesses (`[]` Zero Axioms) -/

-- Witness 1: Exactness on K_4 (mu_1(L(K_4)) = 4 < 6 = v2.1.0 Q_3(K_4))
def k4Adj (i j : Nat) : Nat := if i = j then 0 else if i < 4 ∧ j < 4 then 1 else 0
def k4Cliques : List (Nat × (Nat → Nat)) := [(1, fun i => if i < 4 then 1 else 0)]
def k4Rem (_ _ : Nat) : Nat := 0

theorem k4_packing_split : ∀ i < 4, ∀ j < 4, i ≠ j →
    1 * k4Adj i j = cliqueCov k4Cliques i j + k4Rem i j := by decide

theorem k4_cw_exact_4 : ∀ i < 4,
    1 * matVecNat 4 (deflatedMat 4 k4Cliques k4Rem) (fun _ => 1) i ≤ 4 * (1 : Nat) := by decide

theorem k4_beats_v21_q3 : (4 : Nat) < 6 := by decide

-- Witness 2: Two_K3_bridge_n6 (`n = 6`, two triangles joined by bridge `(2, 3)`):
-- Exact Rayleigh lower bound `41/9 <= mu_1(L) <= U_0(M_C) = 5 < 6 = min(Q_3, tri_lap, n)`!
def b6Adj (i j : Nat) : Nat :=
  match i, j with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => 1
  | 2, 3 | 3, 2 => 1
  | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => 1
  | _, _ => 0

def b6Cliques : List (Nat × (Nat → Nat)) :=
  [(1, fun i => if i < 3 then 1 else 0),
   (1, fun i => if 3 ≤ i ∧ i < 6 then 1 else 0)]

def b6Rem (i j : Nat) : Nat :=
  match i, j with
  | 2, 3 | 3, 2 => 1
  | _, _ => 0

def b6RayZ : Nat → Int
  | 0 => -1 | 1 => -1 | 2 => 4 | 3 => -4 | 4 => 1 | 5 => 1 | _ => 0

theorem b6_rem_sym : ∀ i < 6, ∀ j < 6, b6Rem i j = b6Rem j i := by decide
theorem b6_rem_diag : ∀ i < 6, b6Rem i i = 0 := by decide
theorem b6_packing_split : ∀ i < 6, ∀ j < 6, i ≠ j →
    1 * b6Adj i j = cliqueCov b6Cliques i j + b6Rem i j := by decide
theorem b6_cw_upper_5 : ∀ i < 6,
    1 * matVecNat 6 (deflatedMat 6 b6Cliques b6Rem) (fun _ => 1) i ≤ 5 * (1 : Nat) := by decide
theorem b6_rayleigh_41_9 :
    (41 : Int) * (2 * normSqInt 6 b6RayZ) ≤ (9 : Int) * laplacianEdgeSum 6 b6Adj b6RayZ := by decide
theorem b6_strict_sandwich_beats_v21 : (41 : Nat) < 5 * 9 ∧ (5 : Nat) < 6 := by decide

-- Witness 3: Fractional `dScale = 2` Overlapping-Triangle Witness (`Diamond_plus_leaf_n5`):
-- Triangles `{0, 1, 2}` and `{1, 2, 3}` share edge `(1, 2)` (`w = 1/2` each!), plus pendant `(3, 4)`.
-- Step-1 Collatz-Wielandt STRICTLY tightens `U_0 = 11/2 = 5.5` down to `U_1 = 49/10 = 4.9 < 5 = min(Q_3, tri_lap, n)`!
def d5Adj (i j : Nat) : Nat :=
  match i, j with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => 1
  | 1, 3 | 3, 1 | 2, 3 | 3, 2 => 1
  | 3, 4 | 4, 3 => 1
  | _, _ => 0

def d5Cliques : List (Nat × (Nat → Nat)) :=
  [(1, fun i => if i = 0 ∨ i = 1 ∨ i = 2 then 1 else 0),
   (1, fun i => if i = 1 ∨ i = 2 ∨ i = 3 then 1 else 0)]

def d5Rem (i j : Nat) : Nat :=
  match i, j with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => 1
  | 3, 4 | 4, 3 => 2
  | _, _ => 0

def d5V1 : Nat → Nat := matVecNat 5 (deflatedMat 5 d5Cliques d5Rem) (fun _ => 1)

theorem d5_rem_sym : ∀ i < 5, ∀ j < 5, d5Rem i j = d5Rem j i := by decide
theorem d5_rem_diag : ∀ i < 5, d5Rem i i = 0 := by decide
theorem d5_packing_split_dScale2 : ∀ i < 5, ∀ j < 5, i ≠ j →
    2 * d5Adj i j = cliqueCov d5Cliques i j + d5Rem i j := by decide
theorem d5_v1_pos : ∀ i < 5, 0 < d5V1 i := by decide
theorem d5_cw_step1_49_10 : ∀ i < 5,
    5 * matVecNat 5 (deflatedMat 5 d5Cliques d5Rem) d5V1 i ≤ 49 * d5V1 i := by decide
theorem d5_fractional_strict_beat_v21_min :
    (49 : Nat) < 5 * (5 * 2) ∧ (49 : Nat) * 2 < 11 * 10 := by decide

/-- Full Instantiated Universal Laplacian Bound on `Diamond_plus_leaf_n5`:
    For EVERY `x : Nat → Int`, `10 * (2 * x^T L x) <= 2 * 49 * (x^T x)`, i.e. `mu_1(L) <= 49/10 < 5`! -/
theorem d5_universal_laplacian_le_49_10 (x : Nat → Int) :
    (5 : Int) * ((2 : Int) * laplacianEdgeSum 5 d5Adj x) ≤ 2 * ((49 : Int) * normSqInt 5 x) :=
  laplacian_cw_cliqueDeflated_upper 5 d5Adj 2 d5Cliques d5Rem
    (fun i j hi hj => d5_rem_sym i hi j hj)
    (fun i hi => d5_rem_diag i hi)
    (fun i j hi hj hij => d5_packing_split_dScale2 i hi j hj hij)
    d5V1 49 5
    (fun i hi => d5_v1_pos i hi)
    (fun i hi => d5_cw_step1_49_10 i hi)
    x

end NeuralDecompileCert.TropicalMicroscopeV22G
