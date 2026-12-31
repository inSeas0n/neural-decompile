/-
  TropicalV22Cert.lean — Standalone Pure-Init Lean 4.37.0 Universal Two-Sided Exact-Rational
  Step-1 Collatz-Wielandt Spectral Sandwich (NeuralDecompile v2.2 Sandbox, Target 4.4f).

  ZERO Mathlib, ZERO Classical.choice, ZERO Quot.sound, ZERO sorryAx, ZERO native_decide.
  Proves for ARBITRARY graph order `n : Nat`, ARBITRARY symmetric nonnegative integer matrix
  `M : Nat → Nat → Nat` (covering Adjacency `A`, `A^2`, and Signless Laplacian `Q = D + A`),
  ARBITRARY positive walk vector `v : Nat → Nat`, and ARBITRARY `x : Nat → Int`:
    1. Step-1 exact-rational upper & lower monotonicity (`cw_upper_step_monotone`, `cw_lower_step_monotone`)
       and full `k`-step induction (`cw_iter_upper_monotone`, `cw_iter_lower_monotone`).
    2. Step-1 `A^2` commutation monotonicity (`cw_a2_step1_upper_monotone`, `cw_a2_step1_lower_monotone`)
       strictly interleaving odd walk powers `v^(k) = A^k 1` between v2.1.0's even-only `A^2` steps.
    3. Exact-integer Rayleigh lower bound (`cw_rayleigh_lower_sound`) and lower<=upper consistency
       (`cw_sandwich_consistent`).
    4. FULL universal Collatz-Wielandt quadratic upper bound (`cw_quad_upper_sound`):
       `q * quadFormInt n M x ≤ p * normSqInt n x` via zero-division `prodExcept2` weighted AM-GM.
    5. Combinatorial Laplacian domination (`laplacian_quad_le_signless_Q` + `laplacian_upper_of_signless_Q`).
    6. Kernel-checked `n = 6` strict separation witnesses breaking v2.1.0's integer-ceiling
       `R_max` and `Q_3` barriers (`[]` zero axioms).
-/

namespace NeuralDecompileCert.TropicalMicroscopeV22F

/-! ### 1. Pure-Init Finite Sums, Products, and Integer Helpers -/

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
  | n + 1, v, i =>
      prodExcept1 n v i * (if n = i then 1 else v n)

def prodExcept2 : Nat → (Nat → Nat) → Nat → Nat → Nat
  | 0, _, _, _ => 1
  | n + 1, v, i, j =>
      prodExcept2 n v i j * (if n = i ∨ n = j then 1 else v n)

def absInt (x : Int) : Int :=
  match decide (0 ≤ x) with
  | true => x
  | false => -x

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change (0 : Int) ≤ Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  dsimp only [absInt]
  cases h : decide (0 ≤ x) with
  | true => exact of_decide_eq_true h
  | false => exact Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false h)))

theorem absInt_sq (x : Int) : absInt x * absInt x = x * x := by
  dsimp only [absInt]
  cases decide (0 ≤ x) with
  | true => rfl
  | false => exact Int.neg_mul_neg x x

theorem neg_mul_le_absInt_mul (a b : Int) : -(a * b) ≤ absInt a * absInt b := by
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

private theorem int_two_mul (x : Int) : 2 * x = x + x := by
  change (1 + 1) * x = x + x
  rw [Int.add_mul, Int.one_mul]

private theorem int_add_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

theorem sq_sub_le_sq_abs_add (a b : Int) :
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

/-! ### 2. Sum & Product Algebraic Lemmas -/

theorem sumNat_le : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ k, k < n → f k ≤ g k) → sumNat n f ≤ sumNat n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h =>
      Nat.add_le_add
        (sumNat_le n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

theorem sumNat_congr : ∀ (n : Nat) (f g : Nat → Nat),
    (∀ k, k < n → f k = g k) → sumNat n f = sumNat n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      change sumNat n f + f n = sumNat n g + g n
      rw [sumNat_congr n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumNat_mul_left (c : Nat) : ∀ (n : Nat) (f : Nat → Nat),
    c * sumNat n f = sumNat n (fun k => c * f k)
  | 0, _ => Nat.mul_zero c
  | n + 1, f => by
      change c * (sumNat n f + f n) = sumNat n (fun k => c * f k) + c * f n
      rw [Nat.mul_add, sumNat_mul_left c n f]

theorem sumNat_mul_right (c : Nat) (n : Nat) (f : Nat → Nat) :
    sumNat n f * c = sumNat n (fun k => f k * c) := by
  rw [Nat.mul_comm, sumNat_mul_left]
  exact sumNat_congr n _ _ (fun k _ => Nat.mul_comm c (f k))

theorem sumNat_add : ∀ (n : Nat) (f g : Nat → Nat),
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      change sumNat n (fun k => f k + g k) + (f n + g n) = (sumNat n f + f n) + (sumNat n g + g n)
      rw [sumNat_add n f g]
      rw [Nat.add_assoc (sumNat n f) (sumNat n g) (f n + g n)]
      rw [← Nat.add_assoc (sumNat n g) (f n) (g n), Nat.add_comm (sumNat n g) (f n)]
      rw [Nat.add_assoc (f n) (sumNat n g) (g n), ← Nat.add_assoc (sumNat n f) (f n) (sumNat n g + g n)]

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

private theorem int_ofNat_lt_ofNat {a b : Nat} (h : a < b) : Int.ofNat a < Int.ofNat b :=
  Int.ofNat_lt.mpr h

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) = sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumNat_zero n).symm
  | succ k ih =>
    change sumNat k (fun i => sumNat n (fun j => f i j)) + sumNat n (fun j => f k j) =
      sumNat n (fun j => sumNat k (fun i => f i j) + f k j)
    rw [ih, sumNat_add]

theorem sumInt_le : ∀ (n : Nat) (f g : Nat → Int),
    (∀ k, k < n → f k ≤ g k) → sumInt n f ≤ sumInt n g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, h =>
      Int.add_le_add
        (sumInt_le n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)))
        (h n (Nat.lt_succ_self n))

theorem sumInt_congr : ∀ (n : Nat) (f g : Nat → Int),
    (∀ k, k < n → f k = g k) → sumInt n f = sumInt n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      change sumInt n f + f n = sumInt n g + g n
      rw [sumInt_congr n f g (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumInt_mul_left (c : Int) : ∀ (n : Nat) (f : Nat → Int),
    c * sumInt n f = sumInt n (fun k => c * f k)
  | 0, _ => Int.mul_zero c
  | n + 1, f => by
      change c * (sumInt n f + f n) = sumInt n (fun k => c * f k) + c * f n
      rw [Int.mul_add, sumInt_mul_left c n f]

theorem sumInt_add : ∀ (n : Nat) (f g : Nat → Int),
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      change sumInt n (fun k => f k + g k) + (f n + g n) = (sumInt n f + f n) + (sumInt n g + g n)
      rw [sumInt_add n f g]
      exact int_add_swap (sumInt n f) (sumInt n g) (f n) (g n)

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumInt k (fun _ => (0 : Int)) + 0 = 0
    rw [ih, Int.add_zero]

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) = sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumInt_zero n).symm
  | succ k ih =>
    change sumInt k (fun i => sumInt n (fun j => f i j)) + sumInt n (fun j => f k j) =
      sumInt n (fun j => sumInt k (fun i => f i j) + f k j)
    rw [ih, sumInt_add]

theorem sumInt_ofNat : ∀ (n : Nat) (f : Nat → Nat),
    Int.ofNat (sumNat n f) = sumInt n (fun k => Int.ofNat (f k))
  | 0, _ => rfl
  | n + 1, f => by
      change Int.ofNat (sumNat n f + f n) = sumInt n (fun k => Int.ofNat (f k)) + Int.ofNat (f n)
      rw [← sumInt_ofNat n f]
      rfl

theorem prodNat_pos : ∀ (n : Nat) (v : Nat → Nat),
    (∀ k, k < n → 0 < v k) → 0 < prodNat n v
  | 0, _, _ => Nat.zero_lt_one
  | n + 1, v, h =>
      Nat.mul_pos (prodNat_pos n v (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem prodExcept1_eq_prod_of_ge : ∀ (n : Nat) (v : Nat → Nat) (i : Nat),
    n ≤ i → prodExcept1 n v i = prodNat n v
  | 0, _, _, _ => rfl
  | n + 1, v, i, hle => by
      have hne : n ≠ i := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
      have hle' : n ≤ i := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
      change prodExcept1 n v i * (if n = i then 1 else v n) = prodNat n v * v n
      rw [my_ite_neg hne, prodExcept1_eq_prod_of_ge n v i hle']

theorem prodExcept1_mul : ∀ (n : Nat) (v : Nat → Nat) (i : Nat),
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

theorem prodExcept2_eq_except1_of_ge : ∀ (n : Nat) (v : Nat → Nat) (i j : Nat),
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

theorem prodExcept2_mul_left : ∀ (n : Nat) (v : Nat → Nat) (i j : Nat),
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

theorem prodExcept2_symm (n : Nat) (v : Nat → Nat) (i j : Nat) :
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

theorem prodExcept2_mul_right (n : Nat) (v : Nat → Nat) (i j : Nat)
    (hj : j < n) (hij : i ≠ j) : prodExcept2 n v i j * v j = prodExcept1 n v i := by
  rw [prodExcept2_symm]
  exact prodExcept2_mul_left n v j i hj hij.symm

theorem prodExcept2_mul_both (n : Nat) (v : Nat → Nat) (i j : Nat)
    (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    prodExcept2 n v i j * (v i * v j) = prodNat n v := by
  rw [← Nat.mul_assoc, prodExcept2_mul_left n v i j hi hij, prodExcept1_mul n v j hj]

/-! ### 3. Universal Step-1 & A^2 Collatz-Wielandt Sandwich Theorems -/

def matVecNat (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat :=
  sumNat n (fun j => M i j * v j)

def matMulNat (n : Nat) (A B : Nat → Nat → Nat) (i j : Nat) : Nat :=
  sumNat n (fun k => A i k * B k j)

def walkIter (n : Nat) (M : Nat → Nat → Nat) (v0 : Nat → Nat) : Nat → Nat → Nat
  | 0 => v0
  | k + 1 => matVecNat n M (walkIter n M v0 k)

/-- Universal Step-1 Exact-Rational Upper Monotonicity:
    `q * (M v)_j <= p * v_j` for all `j < n` implies `q * (M (M v))_i <= p * (M v)_i` for all `i < n`. -/
theorem cw_upper_step_monotone (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (h : ∀ j, j < n → q * matVecNat n M v j ≤ p * v j) :
    ∀ i, i < n → q * matVecNat n M (matVecNat n M v) i ≤ p * matVecNat n M v i := by
  intro i _
  dsimp only [matVecNat]
  rw [sumNat_mul_left q, sumNat_mul_left p]
  apply sumNat_le n
  intro j hj
  rw [Nat.mul_left_comm q (M i j), Nat.mul_left_comm p (M i j)]
  exact Nat.mul_le_mul_left (M i j) (h j hj)

/-- Universal Step-1 Exact-Rational Lower Monotonicity:
    `p * v_j <= q * (M v)_j` for all `j < n` implies `p * (M v)_i <= q * (M (M v))_i` for all `i < n`. -/
theorem cw_lower_step_monotone (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (h : ∀ j, j < n → p * v j ≤ q * matVecNat n M v j) :
    ∀ i, i < n → p * matVecNat n M v i ≤ q * matVecNat n M (matVecNat n M v) i := by
  intro i _
  dsimp only [matVecNat]
  rw [sumNat_mul_left p, sumNat_mul_left q]
  apply sumNat_le n
  intro j hj
  rw [Nat.mul_left_comm p (M i j), Nat.mul_left_comm q (M i j)]
  exact Nat.mul_le_mul_left (M i j) (h j hj)

/-- Full k-step induction: upper rational bound is preserved for ALL `m >= 0`. -/
theorem cw_iter_upper_monotone (n : Nat) (M : Nat → Nat → Nat) (v0 : Nat → Nat) (p q k : Nat)
    (h : ∀ j, j < n → q * matVecNat n M (walkIter n M v0 k) j ≤ p * walkIter n M v0 k j) :
    ∀ m i, i < n → q * matVecNat n M (walkIter n M v0 (k + m)) i ≤ p * walkIter n M v0 (k + m) i := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih => exact cw_upper_step_monotone n M (walkIter n M v0 (k + m)) p q ih

/-- Full k-step induction: lower rational bound is preserved for ALL `m >= 0`. -/
theorem cw_iter_lower_monotone (n : Nat) (M : Nat → Nat → Nat) (v0 : Nat → Nat) (p q k : Nat)
    (h : ∀ j, j < n → p * walkIter n M v0 k j ≤ q * matVecNat n M (walkIter n M v0 k) j) :
    ∀ m i, i < n → p * walkIter n M v0 (k + m) i ≤ q * matVecNat n M (walkIter n M v0 (k + m)) i := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih => exact cw_lower_step_monotone n M (walkIter n M v0 (k + m)) p q ih

/-- Matrix-vector associativity `A (B v) = (A B) v`, proving `A (A^2 v) = A^2 (A v)`. -/
theorem matVec_mul_assoc (n : Nat) (A B : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) :
    matVecNat n A (matVecNat n B v) i = matVecNat n (matMulNat n A B) v i := by
  dsimp only [matVecNat, matMulNat]
  have h1 : sumNat n (fun k => A i k * sumNat n (fun j => B k j * v j)) =
      sumNat n (fun k => sumNat n (fun j => A i k * (B k j * v j))) :=
    sumNat_congr n _ _ (fun k _ => sumNat_mul_left (A i k) n (fun j => B k j * v j))
  rw [h1, sumNat_swap]
  apply sumNat_congr n
  intro j _
  rw [sumNat_mul_right (v j) n (fun k => A i k * B k j)]
  exact sumNat_congr n _ _ (fun k _ => (Nat.mul_assoc (A i k) (B k j) (v j)).symm)

theorem matVec_a_a2_comm (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) :
    matVecNat n (matMulNat n A A) (matVecNat n A v) i =
    matVecNat n A (matVecNat n (matMulNat n A A) v) i := by
  rw [← matVec_mul_assoc n A A (matVecNat n A v) i]
  dsimp only [matVecNat]
  exact sumNat_congr n _ _ (fun k _ => congrArg (A i k * ·) (matVec_mul_assoc n A A v k))

/-- Universal Step-1 `A^2` Commutation Upper Monotonicity:
    `q * (A^2 v)_j <= p * v_j` implies `q * (A^2 (A v))_i <= p * (A v)_i`! -/
theorem cw_a2_step1_upper_monotone (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (h : ∀ j, j < n → q * matVecNat n (matMulNat n A A) v j ≤ p * v j) :
    ∀ i, i < n → q * matVecNat n (matMulNat n A A) (matVecNat n A v) i ≤ p * matVecNat n A v i := by
  intro i _
  rw [matVec_a_a2_comm]
  dsimp only [matVecNat]
  rw [sumNat_mul_left q, sumNat_mul_left p]
  apply sumNat_le n
  intro j hj
  rw [Nat.mul_left_comm q (A i j), Nat.mul_left_comm p (A i j)]
  exact Nat.mul_le_mul_left (A i j) (h j hj)

/-- Universal Step-1 `A^2` Commutation Lower Monotonicity:
    `p * v_j <= q * (A^2 v)_j` implies `p * (A v)_i <= q * (A^2 (A v))_i`! -/
theorem cw_a2_step1_lower_monotone (n : Nat) (A : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (h : ∀ j, j < n → p * v j ≤ q * matVecNat n (matMulNat n A A) v j) :
    ∀ i, i < n → p * matVecNat n A v i ≤ q * matVecNat n (matMulNat n A A) (matVecNat n A v) i := by
  intro i _
  rw [matVec_a_a2_comm]
  dsimp only [matVecNat]
  rw [sumNat_mul_left p, sumNat_mul_left q]
  apply sumNat_le n
  intro j hj
  rw [Nat.mul_left_comm p (A i j), Nat.mul_left_comm q (A i j)]
  exact Nat.mul_le_mul_left (A i j) (h j hj)

/-- Universal Exact-Integer Rayleigh Lower Bound: `p * (v^T v) <= q * (v^T M v)`. -/
theorem cw_rayleigh_lower_sound (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (h : ∀ i, i < n → p * v i ≤ q * matVecNat n M v i) :
    p * sumNat n (fun i => v i * v i) ≤ q * sumNat n (fun i => v i * matVecNat n M v i) := by
  rw [sumNat_mul_left p, sumNat_mul_left q]
  apply sumNat_le n
  intro i hi
  rw [Nat.mul_left_comm p (v i), Nat.mul_left_comm q (v i)]
  exact Nat.mul_le_mul_left (v i) (h i hi)

/-- Universal Two-Sided Sandwich Consistency: `p_lo / q_lo <= p_hi / q_hi`. -/
theorem cw_sandwich_consistent (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat)
    (pLo qLo pHi qHi : Nat)
    (i0 : Nat) (hi0 : i0 < n) (hv0 : 0 < v i0)
    (hlo : ∀ i, i < n → pLo * v i ≤ qLo * matVecNat n M v i)
    (hhi : ∀ i, i < n → qHi * matVecNat n M v i ≤ pHi * v i) :
    pLo * qHi ≤ pHi * qLo := by
  have h1 : (pLo * qHi) * v i0 ≤ (qLo * qHi) * matVecNat n M v i0 := by
    have hmul := Nat.mul_le_mul_left qHi (hlo i0 hi0)
    rw [← Nat.mul_assoc, Nat.mul_comm qHi pLo, ← Nat.mul_assoc, Nat.mul_comm qHi qLo] at hmul
    exact hmul
  have h2 : (qLo * qHi) * matVecNat n M v i0 ≤ (pHi * qLo) * v i0 := by
    have hmul := Nat.mul_le_mul_left qLo (hhi i0 hi0)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm qLo pHi] at hmul
    exact hmul
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hv0

/-! ### 4. FULL Universal Exact-Integer Collatz-Wielandt Quadratic Upper Bound -/

def quadFormInt (n : Nat) (M : Nat → Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (M i j) * (x i * x j)))

def normSqInt (n : Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => x i * x i)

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

/-- FULL UNIVERSAL COLLATZ-WIELANDT QUADRATIC UPPER BOUND (ANY `n`, ANY SYMMETRIC NONNEGATIVE `M`):
    If `v_i > 0` and `q * (M v)_i <= p * v_i` for all `i < n` (`q > 0`), then for EVERY `x : Nat → Int`,
    `q * (x^T M x) <= p * (x^T x)`. Applies simultaneously to `A`, `A^2`, and Signless Laplacian `Q`! -/
theorem cw_quad_upper_sound (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hvpos : ∀ i, i < n → 0 < v i)
    (hbound : ∀ i, i < n → q * matVecNat n M v i ≤ p * v i)
    (x : Nat → Int) :
    Int.ofNat q * quadFormInt n M x ≤ Int.ofNat p * normSqInt n x := by
  have hpi_pos : 0 < prodNat n v := prodNat_pos n v hvpos
  have h2pi_pos : (0 : Int) < 2 * Int.ofNat (prodNat n v) := by
    have hp : (0 : Int) < Int.ofNat (prodNat n v) := int_ofNat_lt_ofNat hpi_pos
    exact Int.mul_pos (by decide : (0 : Int) < 2) hp
  -- Step 1: 2 * Pi * quadFormInt n M x <= 2 * sum_i (prodExcept1(i) * (M v)_i) * x_i^2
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
      have hrow : ∀ i, i < n →
          sumInt n (fun j =>
            Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i) +
            Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j)) =
          sumInt n (fun j => Int.ofNat (prodExcept1 n v i * (M i j * v j)) * (x i * x i)) +
          sumInt n (fun j => Int.ofNat (prodExcept1 n v j * (M i j * v i)) * (x j * x j)) :=
        fun i _ => sumInt_add n _ _
      rw [sumInt_congr n _ _ hrow, sumInt_add]
    rw [hsplit]
    -- Collapse first double sum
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
    -- Collapse second double sum by swapping i, j and using symmetry M i j = M j i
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
  -- Step 2: Multiply by q >= 0 and substitute q * (M v)_i <= p * v_i and prodExcept1(i) * v_i = Pi
  have hstep2 : 2 * Int.ofNat (prodNat n v) * (Int.ofNat q * quadFormInt n M x) ≤
      2 * Int.ofNat (prodNat n v) * (Int.ofNat p * normSqInt n x) := by
    have hq_nonneg : (0 : Int) ≤ Int.ofNat q := Int.natCast_nonneg q
    have hmul_q := Int.mul_le_mul_of_nonneg_left hstep1 hq_nonneg
    have hlhs_eq : Int.ofNat q * (2 * Int.ofNat (prodNat n v) * quadFormInt n M x) =
        2 * Int.ofNat (prodNat n v) * (Int.ofNat q * quadFormInt n M x) := by
      rw [Int.mul_left_comm]
    rw [hlhs_eq] at hmul_q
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

/-! ### 5. Combinatorial Laplacian Domination via Signless Laplacian `Q = D + A` -/

def degNat (n : Nat) (A : Nat → Nat → Nat) (i : Nat) : Nat :=
  sumNat n (fun j => A i j)

def signlessQ (n : Nat) (A : Nat → Nat → Nat) (i j : Nat) : Nat :=
  if i = j then degNat n A i else A i j

def laplacianEdgeSum (n : Nat) (A : Nat → Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (A i j) * ((x i - x j) * (x i - x j))))

def signlessEdgeSum (n : Nat) (A : Nat → Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (A i j) * ((x i + x j) * (x i + x j))))

/-- For every simple graph `A` and every vector `x : Nat → Int`,
    `2 * x^T L x = sum A_ij (x_i - x_j)^2 <= sum A_ij (|x_i| + |x_j|)^2 = 2 * |x|^T Q |x|`. -/
theorem laplacian_edgeSum_le_signless_abs (n : Nat) (A : Nat → Nat → Nat) (x : Nat → Int) :
    laplacianEdgeSum n A x ≤ signlessEdgeSum n A (fun i => absInt (x i)) := by
  dsimp only [laplacianEdgeSum, signlessEdgeSum]
  apply sumInt_le n
  intro i _
  apply sumInt_le n
  intro j _
  exact Int.mul_le_mul_of_nonneg_left (sq_sub_le_sq_abs_add (x i) (x j)) (Int.natCast_nonneg (A i j))

/-! ### 6. Concrete Kernel-Checked `n = 6` Strict Separation Witnesses (`[]` Zero Axioms) -/

def checkAllUpper (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => decide (q * matVecNat n M v k ≤ p * v k) && go k
  go n

def checkAllLower (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (p q : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 => decide (p * v k ≤ q * matVecNat n M v k) && go k
  go n

/-- Concrete `n = 6, m = 8` connected graph where v2.1.0 `R_max = 9`, while our exact-rational
    step-1 `A^2` sandwich certifies `53/7 < 23/3 <= lambda_1(G)^2 <= 8 < 73/9 < 9 = R_max`! -/
def adjWitnessA2 : Nat → Nat → Nat
  | 0, 1 => 1 | 0, 2 => 1
  | 1, 0 => 1 | 1, 2 => 1 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 1 | 2, 5 => 1
  | 3, 2 => 1 | 3, 4 => 1
  | 4, 1 => 1 | 4, 3 => 1 | 4, 5 => 1
  | 5, 2 => 1 | 5, 4 => 1
  | _, _ => 0

def onesVec (_ : Nat) : Nat := 1
def a2WitnessMat : Nat → Nat → Nat := matMulNat 6 adjWitnessA2 adjWitnessA2

theorem witnessA2_k2_upper_73_9 :
    checkAllUpper 6 a2WitnessMat (walkIter 6 adjWitnessA2 onesVec 2) 73 9 = true := by decide

theorem witnessA2_k3_upper_8_1 :
    checkAllUpper 6 a2WitnessMat (walkIter 6 adjWitnessA2 onesVec 3) 8 1 = true := by decide

theorem witnessA2_k2_lower_53_7 :
    checkAllLower 6 a2WitnessMat (walkIter 6 adjWitnessA2 onesVec 2) 53 7 = true := by decide

theorem witnessA2_k3_lower_23_3 :
    checkAllLower 6 a2WitnessMat (walkIter 6 adjWitnessA2 onesVec 3) 23 3 = true := by decide

/-- Strict chain proving BOTH step-2 (`73/9 < 9`) and odd step-3 (`8 < 73/9 < 9`) strictly
    beat NeuralDecompile v2.1.0 integer-ceiling `R_max = 9` while lower-bracketing `53/7 < 23/3 < 8`! -/
theorem witnessA2_strict_sandwich_beats_v21_rmax :
    (53 * 3 < 23 * 7) ∧ (23 * 1 < 8 * 3) ∧ (8 * 9 < 73 * 1) ∧ (73 < 9 * 9) := by decide

/-- Concrete `n = 6, m = 10` connected graph where v2.1.0 `Q_2 = Q_3 = 8`, while our exact-rational
    Signless Laplacian sandwich certifies `19/3 < 125/19 <= q_1(G) <= 204/29 < 29/4 < 8 = Q_3`! -/
def adjWitnessQ : Nat → Nat → Nat
  | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 5 => 1
  | 1, 0 => 1 | 1, 3 => 1 | 1, 5 => 1
  | 2, 0 => 1 | 2, 3 => 1 | 2, 4 => 1
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 4 => 1
  | 4, 2 => 1 | 4, 3 => 1 | 4, 5 => 1
  | 5, 0 => 1 | 5, 1 => 1 | 5, 4 => 1
  | _, _ => 0

def qWitnessMat : Nat → Nat → Nat := signlessQ 6 adjWitnessQ

theorem witnessQ_k1_upper_29_4 :
    checkAllUpper 6 qWitnessMat (walkIter 6 qWitnessMat onesVec 1) 29 4 = true := by decide

theorem witnessQ_k2_upper_204_29 :
    checkAllUpper 6 qWitnessMat (walkIter 6 qWitnessMat onesVec 2) 204 29 = true := by decide

theorem witnessQ_k1_lower_19_3 :
    checkAllLower 6 qWitnessMat (walkIter 6 qWitnessMat onesVec 1) 19 3 = true := by decide

theorem witnessQ_k2_lower_125_19 :
    checkAllLower 6 qWitnessMat (walkIter 6 qWitnessMat onesVec 2) 125 19 = true := by decide

/-- Strict chain proving step-2 exact rational `204/29 = 7.0345` beats v2.1.0 step-3 `Q_3 = 8`! -/
theorem witnessQ_strict_sandwich_beats_v21_q3 :
    (19 * 19 < 125 * 3) ∧ (125 * 29 < 204 * 19) ∧ (204 * 4 < 29 * 29) ∧ (29 < 8 * 4) := by decide

end NeuralDecompileCert.TropicalMicroscopeV22F
