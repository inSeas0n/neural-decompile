/-
  TropicalMicroscope.lean — Pure-Init Lean 4.37.0 Universal Graph-Spectral Certificates
  NeuralDecompile v2.0.0 Sparse Tropical Microscopes (Targets 4.4a, 4.4b, 4.4c).

  ZERO Mathlib. ZERO Classical.choice. ZERO sorryAx. ZERO native_decide.
  Proves universal finite-graph Rayleigh spectral bounds, universal domination over Hong-Perron
  and Laplacian 2*Delta / min(n, 2*Delta), and concrete strict-improvement witness graphs directly
  over exact integer graph structures.
-/

namespace NeuralDecompileCert.TropicalMicroscope

-- ============================================================================
-- 1. PURE-INIT ZERO-CLASSICAL.CHOICE INTEGER ALGEBRA & CONSTRUCTIVE FINITE SUMS
-- ============================================================================

def reluInt (x : Int) : Int :=
  match decide (0 ≤ x) with
  | true => x
  | false => 0

def minInt (a b : Int) : Int :=
  match decide (a ≤ b) with
  | true => a
  | false => b

theorem minInt_le_left (a b : Int) : minInt a b ≤ a := by
  dsimp only [minInt]
  cases h : decide (a ≤ b) with
  | true => exact Int.le_refl a
  | false => exact Int.le_of_lt (Int.lt_of_not_ge (of_decide_eq_false h))

theorem minInt_le_right (a b : Int) : minInt a b ≤ b := by
  dsimp only [minInt]
  cases h : decide (a ≤ b) with
  | true => exact of_decide_eq_true h
  | false => exact Int.le_refl b

theorem le_minInt {x a b : Int} (ha : x ≤ a) (hb : x ≤ b) : x ≤ minInt a b := by
  dsimp only [minInt]
  cases decide (a ≤ b) with
  | true => exact ha
  | false => exact hb

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases h : decide (0 ≤ a) with
  | true =>
    have ha : 0 ≤ a := of_decide_eq_true h
    exact Int.mul_nonneg ha ha
  | false =>
    have hlt : a < 0 := Int.lt_of_not_ge (of_decide_eq_false h)
    have hneg : 0 ≤ -a := Int.neg_nonneg_of_nonpos (Int.le_of_lt hlt)
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b :=
  Int.sub_nonneg.mp h

theorem int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a :=
  Int.sub_nonneg.mpr h

theorem int_pos_of_nonneg_of_ne {a : Int} (h0 : 0 ≤ a) (hne : a ≠ 0) : 0 < a := by
  cases hd : decide (0 < a) with
  | true => exact of_decide_eq_true hd
  | false =>
    have hle : a ≤ 0 := Int.le_of_not_gt (of_decide_eq_false hd)
    exact False.elim (hne (Int.le_antisymm hle h0))

theorem int_two_mul_eq_add (x : Int) : 2 * x = x + x := by
  have : (2 : Int) = 1 + 1 := rfl
  rw [this, Int.add_mul, Int.one_mul]

theorem int_two_mul_le_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    rw [int_two_mul_eq_add (a * b)]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add, Int.neg_neg, Int.neg_add]
    rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
    rw [← Int.add_assoc (-(a * b)) (-(a * b)) (b * b)]
    rw [Int.add_comm (-(a * b) + -(a * b)) (b * b)]
    rw [← Int.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]
  rw [hexp] at hsq
  exact int_le_of_sub_nonneg hsq

theorem int_neg_two_mul_le_sq (a b : Int) : -(2 * (a * b)) ≤ a * a + b * b := by
  have h := int_two_mul_le_sq a (-b)
  rw [Int.mul_neg, Int.mul_neg, Int.neg_mul_neg] at h
  exact h

theorem int_four_mul_le_sq_add (a b : Int) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have h1 : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm b a]
    have h4 : (4 : Int) * (a * b) = (a * b + a * b) + (a * b + a * b) := by
      have : (4 : Int) = (1 + 1) + (1 + 1) := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.one_mul]
    rw [h4, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
    rw [Int.add_assoc (a * a) (a * b) (a * b + b * b)]
    rw [← Int.add_assoc (a * b) (a * b) (b * b)]
    rw [Int.add_comm (a * b + a * b) (b * b)]
    rw [← Int.add_assoc (a * a) (b * b) (a * b + a * b)]
    rw [Int.add_assoc (a * a + b * b) (a * b + a * b) ((-(a * b) + -(a * b)) + (-(a * b) + -(a * b)))]
    rw [← Int.add_assoc (a * b + a * b) (-(a * b) + -(a * b)) (-(a * b) + -(a * b))]
    have hcan : (a * b + a * b) + (-(a * b) + -(a * b)) = 0 := by
      rw [Int.add_assoc (a * b) (a * b) (-(a * b) + -(a * b))]
      rw [← Int.add_assoc (a * b) (-(a * b)) (-(a * b))]
      rw [Int.add_right_neg, Int.zero_add, Int.add_right_neg]
    rw [hcan, Int.zero_add]
    rw [Int.add_assoc (a * a) (b * b) (-(a * b) + -(a * b))]
    rw [Int.add_comm (b * b) (-(a * b) + -(a * b))]
    rw [Int.add_assoc (-(a * b)) (-(a * b)) (b * b)]
    rw [← Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
  rw [← h1] at hsq
  exact int_le_of_sub_nonneg hsq

theorem int_le_of_mul_le_mul_left_pos {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases hd : decide (a ≤ b) with
  | true => exact of_decide_eq_true hd
  | false =>
    have hlt : b < a := Int.lt_of_not_ge (of_decide_eq_false hd)
    have hmul : c * b < c * a := Int.mul_lt_mul_of_pos_left hlt hc
    exact False.elim (Int.not_le.mpr hmul h)

theorem int_le_of_mul_le_mul_right_pos {c a b : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rw [Int.mul_comm a c, Int.mul_comm b c] at h
  exact int_le_of_mul_le_mul_left_pos hc h

theorem int_mul_le_mul_of_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ a * d := Int.mul_le_mul_of_nonneg_left hcd ha
  have h2 : a * d ≤ b * d := Int.mul_le_mul_of_nonneg_right hab hd
  exact Int.le_trans h1 h2

theorem int_mul4 (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), Int.mul_left_comm b c d, ← Int.mul_assoc a c (b * d)]

def sumFin : (k : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin k f + f k

theorem sumFin_zero (k : Nat) : sumFin k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp only [sumFin]; rw [ih, Int.add_zero]

theorem sumFin_const (k : Nat) (c : Int) : sumFin k (fun _ => c) = Int.ofNat k * c := by
  induction k with
  | zero =>
    dsimp only [sumFin]
    change (0 : Int) = 0 * c
    rw [Int.zero_mul]
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih]
    have hsucc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hsucc, Int.add_mul, Int.one_mul]

theorem sumFin_congr (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i = g i) :
    sumFin k f = sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_add (k : Nat) (f g : Nat → Int) :
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih]
    rw [Int.add_assoc (sumFin k f) (sumFin k g) (f k + g k)]
    rw [← Int.add_assoc (sumFin k g) (f k) (g k)]
    rw [Int.add_comm (sumFin k g) (f k)]
    rw [Int.add_assoc (f k) (sumFin k g) (g k)]
    rw [← Int.add_assoc (sumFin k f) (f k) (sumFin k g + g k)]

theorem sumFin_sub (k : Nat) (f g : Nat → Int) :
    sumFin k (fun i => f i - g i) = sumFin k f - sumFin k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [sumFin]
    rw [ih]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
    rw [Int.add_assoc (sumFin k f) (-(sumFin k g)) (f k + -(g k))]
    rw [← Int.add_assoc (-(sumFin k g)) (f k) (-(g k))]
    rw [Int.add_comm (-(sumFin k g)) (f k)]
    rw [Int.add_assoc (f k) (-(sumFin k g)) (-(g k))]
    rw [← Int.add_assoc (sumFin k f) (f k) (-(sumFin k g) + -(g k))]

theorem sumFin_mul_left (k : Nat) (c : Int) (f : Nat → Int) :
    sumFin k (fun i => c * f i) = c * sumFin k f := by
  induction k with
  | zero => dsimp only [sumFin]; rw [Int.mul_zero]
  | succ k ih => dsimp only [sumFin]; rw [ih, ← Int.mul_add]

theorem sumFin_mul_right (k : Nat) (f : Nat → Int) (c : Int) :
    sumFin k (fun i => f i * c) = sumFin k f * c := by
  induction k with
  | zero => dsimp only [sumFin]; rw [Int.zero_mul]
  | succ k ih => dsimp only [sumFin]; rw [ih, ← Int.add_mul]

theorem sumFin_le (k : Nat) (f g : Nat → Int) (h : ∀ i, i < k → f i ≤ g i) :
    sumFin k f ≤ sumFin k g := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    dsimp only [sumFin]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumFin_nonneg (k : Nat) (f : Nat → Int) (h : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ sumFin k f := by
  have h0 : sumFin k (fun _ => 0) ≤ sumFin k f := sumFin_le k (fun _ => 0) f h
  rw [sumFin_zero] at h0
  exact h0

theorem sumFin_swap (m k : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin k (fun j => f i j)) =
    sumFin k (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero => dsimp only [sumFin]; rw [sumFin_zero]
  | succ m ih => dsimp only [sumFin]; rw [ih, ← sumFin_add]

theorem nat_beq_true_eq (a b : Nat) (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

theorem nat_beq_false_ne (a b : Nat) (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  rw [heq] at h
  have htr : Nat.beq b b = true := Nat.beq_refl b
  rw [htr] at h
  exact Bool.noConfusion h

theorem sumFin_delta (k : Nat) (u : Nat) (hu : u < k) (c : Int) :
    sumFin k (fun v => match Nat.beq v u with | true => c | false => 0) = c := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero u hu)
  | succ k ih =>
    dsimp only [sumFin]
    cases hb : Nat.beq k u with
    | true =>
      have heq : k = u := nat_beq_true_eq k u hb
      have h0 : sumFin k (fun v => match Nat.beq v u with | true => c | false => 0) =
          sumFin k (fun _ => 0) := by
        apply sumFin_congr
        intro v hv
        cases hvu : Nat.beq v u with
        | true =>
          have hveq : v = u := nat_beq_true_eq v u hvu
          rw [← heq] at hveq
          rw [hveq] at hv
          exact False.elim (Nat.lt_irrefl k hv)
        | false => rfl
      rw [h0, sumFin_zero, Int.zero_add]
    | false =>
      have hne : k ≠ u := nat_beq_false_ne k u hb
      have hlt : u < k := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with
        | inl h => exact h
        | inr h => exact False.elim (hne h.symm)
      rw [ih hlt, Int.add_zero]

theorem int_cs_term_expand (x y u v : Int) :
    (x * v - u * y) * (x * v - u * y) =
    ((x * x) * (v * v) + (u * u) * (y * y)) - 2 * ((x * y) * (u * v)) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [int_mul4 x v x v, int_mul4 u y u y, int_mul4 x v u y, int_mul4 u y x v]
  rw [Int.mul_comm v y, Int.mul_comm u x]
  have hc : (x * u) * (y * v) = (x * y) * (u * v) := int_mul4 x u y v
  rw [hc, int_two_mul_eq_add ((x * y) * (u * v))]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_neg, Int.neg_add]
  rw [Int.add_assoc ((x * x) * (v * v)) (-((x * y) * (u * v)))]
  rw [← Int.add_assoc (-((x * y) * (u * v))) (-((x * y) * (u * v))) ((u * u) * (y * y))]
  rw [Int.add_comm (-((x * y) * (u * v)) + -((x * y) * (u * v))) ((u * u) * (y * y))]
  rw [← Int.add_assoc ((x * x) * (v * v)) ((u * u) * (y * y))]

theorem cauchy_schwarz_sumFin (k : Nat) (a b : Nat → Int) :
    sumFin k (fun i => a i * b i) * sumFin k (fun i => a i * b i) ≤
    sumFin k (fun i => a i * a i) * sumFin k (fun i => b i * b i) := by
  have hdouble :
      0 ≤ sumFin k (fun i => sumFin k (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumFin_nonneg k _ (fun i _ => sumFin_nonneg k _ (fun j _ => int_sq_nonneg _))
  have hexp :
      sumFin k (fun i => sumFin k (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (sumFin k (fun i => a i * a i) * sumFin k (fun j => b j * b j) -
           sumFin k (fun i => a i * b i) * sumFin k (fun j => a j * b j)) := by
    have h1 : ∀ i,
        sumFin k (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)) =
        ((a i * a i) * sumFin k (fun j => b j * b j) +
         sumFin k (fun j => (a j * a j) * (b i * b i))) -
        2 * ((a i * b i) * sumFin k (fun j => a j * b j)) := by
      intro i
      rw [sumFin_congr k _ _ (fun j _ => int_cs_term_expand (a i) (b i) (a j) (b j))]
      rw [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_congr k _ _ (fun i _ => h1 i), sumFin_sub, sumFin_add]
    rw [sumFin_mul_right, sumFin_mul_left, sumFin_mul_right]
    have hsw :
        sumFin k (fun i => sumFin k (fun j => (a j * a j) * (b i * b i))) =
        sumFin k (fun j => a j * a j) * sumFin k (fun i => b i * b i) := by
      rw [sumFin_swap]
      rw [sumFin_congr k _ _ (fun j _ => sumFin_mul_left k (a j * a j) (fun i => b i * b i))]
      rw [sumFin_mul_right]
    rw [hsw, ← int_two_mul_eq_add, ← Int.mul_sub]
  rw [hexp] at hdouble
  have h2pos : (0 : Int) < 2 := by decide
  have h0 : 2 * (0 : Int) ≤ 2 * (sumFin k (fun i => a i * a i) * sumFin k (fun j => b j * b j) -
      sumFin k (fun i => a i * b i) * sumFin k (fun j => a j * b j)) := by
    rw [Int.mul_zero]; exact hdouble
  exact int_le_of_sub_nonneg (int_le_of_mul_le_mul_left_pos h2pos h0)

theorem cauchy_schwarz_double (n : Nat) (a b : Nat → Nat → Int) :
    sumFin n (fun u => sumFin n (fun v => a u v * b u v)) *
    sumFin n (fun u => sumFin n (fun v => a u v * b u v)) ≤
    sumFin n (fun u => sumFin n (fun v => a u v * a u v)) *
    sumFin n (fun u => sumFin n (fun v => b u v * b u v)) := by
  let S : Int := sumFin n (fun u1 => sumFin n (fun v1 =>
    sumFin n (fun u2 => sumFin n (fun v2 =>
      (a u1 v1 * b u2 v2 - a u2 v2 * b u1 v1) * (a u1 v1 * b u2 v2 - a u2 v2 * b u1 v1)))))
  have hS_nonneg : 0 ≤ S :=
    sumFin_nonneg n _ (fun _ _ => sumFin_nonneg n _ (fun _ _ =>
      sumFin_nonneg n _ (fun _ _ => sumFin_nonneg n _ (fun _ _ => int_sq_nonneg _))))
  let A2 := sumFin n (fun u => sumFin n (fun v => a u v * a u v))
  let B2 := sumFin n (fun u => sumFin n (fun v => b u v * b u v))
  let AB := sumFin n (fun u => sumFin n (fun v => a u v * b u v))
  have hinner : ∀ u1 v1,
      sumFin n (fun u2 => sumFin n (fun v2 =>
        (a u1 v1 * b u2 v2 - a u2 v2 * b u1 v1) * (a u1 v1 * b u2 v2 - a u2 v2 * b u1 v1))) =
      ((a u1 v1 * a u1 v1) * B2 + A2 * (b u1 v1 * b u1 v1)) - 2 * ((a u1 v1 * b u1 v1) * AB) := by
    intro u1 v1
    have hrow : ∀ u2,
        sumFin n (fun v2 =>
          (a u1 v1 * b u2 v2 - a u2 v2 * b u1 v1) * (a u1 v1 * b u2 v2 - a u2 v2 * b u1 v1)) =
        ((a u1 v1 * a u1 v1) * sumFin n (fun v2 => b u2 v2 * b u2 v2) +
         sumFin n (fun v2 => a u2 v2 * a u2 v2) * (b u1 v1 * b u1 v1)) -
        2 * ((a u1 v1 * b u1 v1) * sumFin n (fun v2 => a u2 v2 * b u2 v2)) := by
      intro u2
      rw [sumFin_congr n _ _ (fun v2 _ => int_cs_term_expand (a u1 v1) (b u1 v1) (a u2 v2) (b u2 v2))]
      rw [sumFin_sub, sumFin_add, sumFin_mul_left, sumFin_mul_right, sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_congr n _ _ (fun u2 _ => hrow u2), sumFin_sub, sumFin_add]
    rw [sumFin_mul_left, sumFin_mul_right, sumFin_mul_left, sumFin_mul_left]
  have hS_eq : S = 2 * (A2 * B2 - AB * AB) := by
    dsimp only [S]
    have houter : ∀ u1,
        sumFin n (fun v1 => sumFin n (fun u2 => sumFin n (fun v2 =>
          (a u1 v1 * b u2 v2 - a u2 v2 * b u1 v1) * (a u1 v1 * b u2 v2 - a u2 v2 * b u1 v1)))) =
        (sumFin n (fun v1 => a u1 v1 * a u1 v1) * B2 +
         A2 * sumFin n (fun v1 => b u1 v1 * b u1 v1)) -
        2 * (sumFin n (fun v1 => a u1 v1 * b u1 v1) * AB) := by
      intro u1
      rw [sumFin_congr n _ _ (fun v1 _ => hinner u1 v1), sumFin_sub, sumFin_add]
      rw [sumFin_mul_right, sumFin_mul_left, sumFin_mul_left, sumFin_mul_right]
    rw [sumFin_congr n _ _ (fun u1 _ => houter u1), sumFin_sub, sumFin_add]
    rw [sumFin_mul_right, sumFin_mul_left, sumFin_mul_left, sumFin_mul_right]
    rw [← int_two_mul_eq_add, ← Int.mul_sub]
  rw [hS_eq] at hS_nonneg
  have h2pos : (0 : Int) < 2 := by decide
  have h0 : 2 * (0 : Int) ≤ 2 * (A2 * B2 - AB * AB) := by rw [Int.mul_zero]; exact hS_nonneg
  exact int_le_of_sub_nonneg (int_le_of_mul_le_mul_left_pos h2pos h0)

def prodFin : (k : Nat) → (Nat → Int) → Int
  | 0, _ => 1
  | k + 1, w => prodFin k w * w k

def prodFinSkip : (k : Nat) → (Nat → Int) → Nat → Int
  | 0, _, _ => 1
  | k + 1, w, target =>
    match Nat.beq k target with
    | true => prodFin k w
    | false => prodFinSkip k w target * w k

theorem prodFin_pos (k : Nat) (w : Nat → Int) (hw : ∀ i, i < k → 0 < w i) :
    0 < prodFin k w := by
  induction k with
  | zero => dsimp only [prodFin]; decide
  | succ k ih =>
    dsimp only [prodFin]
    exact Int.mul_pos (ih (fun i hi => hw i (Nat.lt_succ_of_lt hi))) (hw k (Nat.lt_succ_self k))

theorem prodFinSkip_pos (k : Nat) (w : Nat → Int) (hw : ∀ i, i < k → 0 < w i) (u : Nat) :
    0 < prodFinSkip k w u := by
  induction k with
  | zero => dsimp only [prodFinSkip]; decide
  | succ k ih =>
    dsimp only [prodFinSkip]
    cases Nat.beq k u with
    | true => exact prodFin_pos k w (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    | false => exact Int.mul_pos (ih (fun i hi => hw i (Nat.lt_succ_of_lt hi))) (hw k (Nat.lt_succ_self k))

theorem prodFinSkip_mul (k : Nat) (w : Nat → Int) (u : Nat) (hu : u < k) :
    prodFinSkip k w u * w u = prodFin k w := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero u hu)
  | succ k ih =>
    dsimp only [prodFinSkip, prodFin]
    cases hb : Nat.beq k u with
    | true =>
      have heq : k = u := nat_beq_true_eq k u hb
      rw [heq]
    | false =>
      have hne : k ≠ u := nat_beq_false_ne k u hb
      have hlt : u < k := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with
        | inl h => exact h
        | inr h => exact False.elim (hne h.symm)
      rw [Int.mul_right_comm, ih hlt]

def argmaxFin : (k : Nat) → (Nat → Int) → Nat
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, f =>
    let best := argmaxFin (k + 1) f
    match decide (f best ≤ f (k + 1)) with
    | true => k + 1
    | false => best

theorem argmaxFin_lt (k : Nat) (f : Nat → Int) : argmaxFin (k + 1) f < k + 1 := by
  induction k with
  | zero => exact Nat.lt_succ_self 0
  | succ k ih =>
    dsimp only [argmaxFin]
    cases decide (f (argmaxFin (k + 1) f) ≤ f (k + 1)) with
    | true => exact Nat.lt_succ_self (k + 1)
    | false => exact Nat.lt_succ_of_lt ih

theorem argmaxFin_ge (k : Nat) (f : Nat → Int) (i : Nat) (hi : i < k + 1) :
    f i ≤ f (argmaxFin (k + 1) f) := by
  induction k with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hi)
    rw [hi0]; exact Int.le_refl (f 0)
  | succ k ih =>
    dsimp only [argmaxFin]
    cases hd : decide (f (argmaxFin (k + 1) f) ≤ f (k + 1)) with
    | true =>
      have hge : f (argmaxFin (k + 1) f) ≤ f (k + 1) := of_decide_eq_true hd
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact Int.le_trans (ih hlt) hge
      | inr heq => rw [heq]; exact Int.le_refl (f (k + 1))
    | false =>
      have hgt : f (k + 1) < f (argmaxFin (k + 1) f) := Int.lt_of_not_ge (of_decide_eq_false hd)
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt => exact ih hlt
      | inr heq => rw [heq]; exact Int.le_of_lt hgt

-- ============================================================================
-- 2. FINITE UNDIRECTED SIMPLE GRAPH & SPECTRAL QUADRATIC FORMS
-- ============================================================================

structure SimpleGraph (n : Nat) where
  adj : Nat → Nat → Bool
  symm : ∀ u v, u < n → v < n → adj u v = adj v u
  irrefl : ∀ u, u < n → adj u u = false

def adjInt {n : Nat} (G : SimpleGraph n) (u v : Nat) : Int :=
  match G.adj u v with
  | true => 1
  | false => 0

theorem adjInt_symm {n : Nat} (G : SimpleGraph n) {u v : Nat} (hu : u < n) (hv : v < n) :
    adjInt G u v = adjInt G v u := by
  dsimp only [adjInt]; rw [G.symm u v hu hv]

theorem adjInt_irrefl {n : Nat} (G : SimpleGraph n) {u : Nat} (hu : u < n) :
    adjInt G u u = 0 := by
  dsimp only [adjInt]; rw [G.irrefl u hu]

theorem adjInt_nonneg {n : Nat} (G : SimpleGraph n) (u v : Nat) : 0 ≤ adjInt G u v := by
  dsimp only [adjInt]; cases G.adj u v with | true => decide | false => decide

theorem adjInt_le_one {n : Nat} (G : SimpleGraph n) (u v : Nat) : adjInt G u v ≤ 1 := by
  dsimp only [adjInt]; cases G.adj u v with | true => decide | false => decide

theorem adjInt_sq {n : Nat} (G : SimpleGraph n) (u v : Nat) :
    adjInt G u v * adjInt G u v = adjInt G u v := by
  dsimp only [adjInt]; cases G.adj u v with | true => rfl | false => rfl

def deg {n : Nat} (G : SimpleGraph n) (u : Nat) : Int :=
  sumFin n (fun v => adjInt G u v)

def twoM {n : Nat} (G : SimpleGraph n) : Int :=
  sumFin n (fun u => deg G u)

def sVec {n : Nat} (G : SimpleGraph n) (u : Nat) : Int :=
  sumFin n (fun v => adjInt G u v * deg G v)

def matMulA {n : Nat} (G : SimpleGraph n) (x : Nat → Int) (u : Nat) : Int :=
  sumFin n (fun v => adjInt G u v * x v)

def matMulA2 {n : Nat} (G : SimpleGraph n) (x : Nat → Int) (u : Nat) : Int :=
  matMulA G (matMulA G x) u

def quadFormA {n : Nat} (G : SimpleGraph n) (x : Nat → Int) : Int :=
  sumFin n (fun u => x u * matMulA G x u)

def sumSq (n : Nat) (x : Nat → Int) : Int :=
  sumFin n (fun u => x u * x u)

def matMulL {n : Nat} (G : SimpleGraph n) (x : Nat → Int) (u : Nat) : Int :=
  sumFin n (fun v => adjInt G u v * (x u - x v))

def quadFormL2 {n : Nat} (G : SimpleGraph n) (x : Nat → Int) : Int :=
  sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * (x u - x v))))

def commonNbrs {n : Nat} (G : SimpleGraph n) (u v : Nat) : Int :=
  sumFin n (fun w => adjInt G u w * adjInt G v w)

def TriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v w, u < n → v < n → w < n →
    G.adj u v = true → G.adj v w = true → G.adj u w = false

theorem sumSq_nonneg (n : Nat) (x : Nat → Int) : 0 ≤ sumSq n x :=
  sumFin_nonneg n (fun u => x u * x u) (fun u _ => int_sq_nonneg (x u))

theorem quadFormL2_nonneg {n : Nat} (G : SimpleGraph n) (x : Nat → Int) : 0 ≤ quadFormL2 G x :=
  sumFin_nonneg n _ (fun u _ => sumFin_nonneg n _ (fun v _ =>
    Int.mul_nonneg (adjInt_nonneg G u v) (int_sq_nonneg (x u - x v))))

theorem deg_nonneg {n : Nat} (G : SimpleGraph n) (u : Nat) : 0 ≤ deg G u :=
  sumFin_nonneg n (fun v => adjInt G u v) (fun v _ => adjInt_nonneg G u v)

-- ============================================================================
-- 3. AUTO-DECOMPILED ZERO-PARAMETER TROPICAL CIRCUITS (TARGETS 4.4a / 4.4b / 4.4c)
-- ============================================================================

def decompiledTarget44a (_two_m : Int) (_n_minus_1 : Int) (_delta_sq : Int) (_p_max : Int) (_s_max : Int) (_delta_min_nm1 : Int) (q_max : Int) (_w2_max : Int) : Int :=
  q_max

def decompiledTarget44b (m : Int) (_two_m_minus_nm1 : Int) (p_max : Int) (_delta_sq : Int) : Int :=
  let h0 := reluInt ((-m) + p_max)
  (-h0) + p_max

def decompiledTarget44c (_n : Int) (_two_delta : Int) (_e_max : Int) (merris_ceil : Int) (tri_lap : Int) : Int :=
  let h0 := reluInt (merris_ceil + (-tri_lap))
  (-h0) + merris_ceil

theorem decompiledTarget44b_eq_min (m t p d : Int) :
    decompiledTarget44b m t p d = minInt m p := by
  dsimp only [decompiledTarget44b, reluInt, minInt]
  cases hm : decide (m ≤ p) with
  | true =>
    have hle : m ≤ p := of_decide_eq_true hm
    have hsub : 0 ≤ (-m) + p := by
      rw [Int.add_comm, ← Int.sub_eq_add_neg]; exact int_sub_nonneg_of_le hle
    rw [decide_eq_true hsub]
    rw [Int.neg_add, Int.neg_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]
  | false =>
    have hgt : p < m := Int.lt_of_not_ge (of_decide_eq_false hm)
    have hneg : ¬ (0 ≤ (-m) + p) := by
      intro h0
      rw [Int.add_comm, ← Int.sub_eq_add_neg] at h0
      exact Int.not_le.mpr hgt (int_le_of_sub_nonneg h0)
    rw [decide_eq_false hneg, Int.neg_zero, Int.zero_add]

theorem decompiledTarget44c_eq_min (n td em mc tl : Int) :
    decompiledTarget44c n td em mc tl = minInt mc tl := by
  dsimp only [decompiledTarget44c, reluInt, minInt]
  cases hm : decide (mc ≤ tl) with
  | true =>
    have hle : mc ≤ tl := of_decide_eq_true hm
    cases h0 : decide (0 ≤ mc + (-tl)) with
    | true =>
      have hge : tl ≤ mc := by
        have h' : 0 ≤ mc - tl := by rw [Int.sub_eq_add_neg]; exact of_decide_eq_true h0
        exact int_le_of_sub_nonneg h'
      have heq : mc = tl := Int.le_antisymm hle hge
      rw [heq, Int.add_right_neg, Int.neg_zero, Int.zero_add]
    | false => rw [Int.neg_zero, Int.zero_add]
  | false =>
    have hgt : tl < mc := Int.lt_of_not_ge (of_decide_eq_false hm)
    have hpos : 0 ≤ mc + (-tl) := by
      rw [← Int.sub_eq_add_neg]; exact int_sub_nonneg_of_le (Int.le_of_lt hgt)
    rw [decide_eq_true hpos, Int.neg_add, Int.neg_neg, Int.add_comm (-mc) tl, Int.add_assoc, Int.add_left_neg, Int.add_zero]

-- ============================================================================
-- 4. TARGET 4.4a: UNIVERSAL COLLATZ-WIELANDT A^2 RAYLEIGH BOUND & DOMINATION
-- ============================================================================

def entryA2 {n : Nat} (G : SimpleGraph n) (u v : Nat) : Int :=
  sumFin n (fun k => adjInt G u k * adjInt G k v)

theorem entryA2_nonneg {n : Nat} (G : SimpleGraph n) (u v : Nat) : 0 ≤ entryA2 G u v :=
  sumFin_nonneg n _ (fun k _ => Int.mul_nonneg (adjInt_nonneg G u k) (adjInt_nonneg G k v))

theorem entryA2_symm {n : Nat} (G : SimpleGraph n) {u v : Nat} (hu : u < n) (hv : v < n) :
    entryA2 G u v = entryA2 G v u := by
  dsimp only [entryA2]
  apply sumFin_congr
  intro k hk
  rw [adjInt_symm G hu hk, adjInt_symm G hk hv, Int.mul_comm]

theorem matMulA2_eq_entryA2 {n : Nat} (G : SimpleGraph n) (w : Nat → Int) (u : Nat) :
    matMulA2 G w u = sumFin n (fun v => entryA2 G u v * w v) := by
  dsimp only [matMulA2, matMulA, entryA2]
  have h1 : ∀ k, adjInt G u k * sumFin n (fun v => adjInt G k v * w v) =
      sumFin n (fun v => (adjInt G u k * adjInt G k v) * w v) := by
    intro k; rw [← sumFin_mul_left]; apply sumFin_congr; intro v _; rw [Int.mul_assoc]
  rw [sumFin_congr n _ _ (fun k _ => h1 k), sumFin_swap]
  apply sumFin_congr; intro v _; rw [sumFin_mul_right]

theorem sumSq_matMulA_eq_quadA2 {n : Nat} (G : SimpleGraph n) (x : Nat → Int) :
    sumFin n (fun k => matMulA G x k * matMulA G x k) =
    sumFin n (fun u => sumFin n (fun v => entryA2 G u v * (x u * x v))) := by
  have hstep : ∀ k, k < n →
      matMulA G x k * matMulA G x k =
      sumFin n (fun u => sumFin n (fun v => (adjInt G u k * adjInt G k v) * (x u * x v))) := by
    intro k hk
    dsimp only [matMulA]
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro u hu
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro v _
    rw [adjInt_symm G hk hu]
    exact int_mul4 (adjInt G u k) (x u) (adjInt G k v) (x v)
  rw [sumFin_congr n _ _ hstep, sumFin_swap]
  apply sumFin_congr
  intro u _
  rw [sumFin_swap]
  apply sumFin_congr
  intro v _
  rw [sumFin_mul_right]
  rfl

-- Weighted cleared-denominator AM-GM: for q_u * w_u = D > 0, q_v * w_v = D,
-- 2 * D * (x_u * x_v) <= q_u * w_v * x_u^2 + q_v * w_u * x_v^2
theorem cleared_amgm_pos {D wu wv qu qv xu xv : Int}
    (hD : 0 < D) (hqu : 0 < qu) (hqv : 0 < qv)
    (hmu : qu * wu = D) (hmv : qv * wv = D) :
    2 * D * (xu * xv) ≤ qu * wv * (xu * xu) + qv * wu * (xv * xv) := by
  have h0 : 0 ≤ (qu * qv) * ((wv * xu - wu * xv) * (wv * xu - wu * xv)) :=
    Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hqu hqv)) (int_sq_nonneg _)
  have hsq : (wv * xu - wu * xv) * (wv * xu - wu * xv) =
      ((wv * wv) * (xu * xu) + (wu * wu) * (xv * xv)) - 2 * ((wu * wv) * (xu * xv)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [int_mul4 wv xu wv xu, int_mul4 wu xv wu xv, int_mul4 wv xu wu xv, int_mul4 wu xv wv xu]
    rw [Int.mul_comm wv wu, Int.mul_comm xv xu]
    rw [int_two_mul_eq_add ((wu * wv) * (xu * xv))]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.neg_add, Int.neg_neg, Int.neg_add]
    rw [Int.add_assoc ((wv * wv) * (xu * xu)) (-((wu * wv) * (xu * xv)))]
    rw [← Int.add_assoc (-((wu * wv) * (xu * xv))) (-((wu * wv) * (xu * xv))) ((wu * wu) * (xv * xv))]
    rw [Int.add_comm (-((wu * wv) * (xu * xv)) + -((wu * wv) * (xu * xv))) ((wu * wu) * (xv * xv))]
    rw [← Int.add_assoc ((wv * wv) * (xu * xu)) ((wu * wu) * (xv * xv))]
  have ht1 : (qu * qv) * ((wv * wv) * (xu * xu)) = D * (qu * wv * (xu * xu)) := by
    rw [← Int.mul_assoc (qu * qv) (wv * wv) (xu * xu), int_mul4 qu qv wv wv, hmv]
    rw [Int.mul_comm (qu * wv) D, Int.mul_assoc]
  have ht2 : (qu * qv) * ((wu * wu) * (xv * xv)) = D * (qv * wu * (xv * xv)) := by
    rw [← Int.mul_assoc (qu * qv) (wu * wu) (xv * xv), int_mul4 qu qv wu wu, hmu, Int.mul_assoc]
  have ht3 : (qu * qv) * (2 * ((wu * wv) * (xu * xv))) = D * (2 * D * (xu * xv)) := by
    rw [Int.mul_left_comm (qu * qv) 2 ((wu * wv) * (xu * xv))]
    rw [← Int.mul_assoc (qu * qv) (wu * wv) (xu * xv), int_mul4 qu qv wu wv, hmu, hmv]
    rw [Int.mul_assoc D D (xu * xv), Int.mul_left_comm 2 D (D * (xu * xv)), ← Int.mul_assoc 2 D (xu * xv)]
  have hexp :
      (qu * qv) * ((wv * xu - wu * xv) * (wv * xu - wu * xv)) =
      D * (qu * wv * (xu * xu) + qv * wu * (xv * xv) - 2 * D * (xu * xv)) := by
    rw [hsq, Int.mul_sub, Int.mul_add, ht1, ht2, ht3, ← Int.mul_add, ← Int.mul_sub]
  rw [hexp] at h0
  have h0' : D * 0 ≤ D * (qu * wv * (xu * xu) + qv * wu * (xv * xv) - 2 * D * (xu * xv)) := by
    rw [Int.mul_zero]; exact h0
  exact int_le_of_sub_nonneg (int_le_of_mul_le_mul_left_pos hD h0')

-- UNIVERSAL COLLATZ-WIELANDT A^2 RAYLEIGH THEOREM (covers Q_max, R_max, S_max, P_max, Delta^2!)
theorem rayleigh_a2_weighted_bound {n : Nat} (G : SimpleGraph n)
    (w : Nat → Int) (hw : ∀ u, u < n → 0 < w u)
    (B : Int) (hB : ∀ u, u < n → matMulA2 G w u ≤ B * w u)
    (x : Nat → Int) :
    quadFormA G x * quadFormA G x ≤ B * (sumSq n x * sumSq n x) := by
  let D := prodFin n w
  let q := fun u => prodFinSkip n w u
  have hD : 0 < D := prodFin_pos n w hw
  have h2D : 0 < 2 * D := Int.mul_pos (by decide) hD
  have hnormA2 : sumFin n (fun k => matMulA G x k * matMulA G x k) ≤ B * sumSq n x := by
    have hmul_le : 2 * D * sumFin n (fun k => matMulA G x k * matMulA G x k) ≤ 2 * D * (B * sumSq n x) := by
      rw [sumSq_matMulA_eq_quadA2 G x]
      rw [← sumFin_mul_left]
      have hpush :
          sumFin n (fun u => 2 * D * sumFin n (fun v => entryA2 G u v * (x u * x v))) =
          sumFin n (fun u => sumFin n (fun v => entryA2 G u v * (2 * D * (x u * x v)))) := by
        apply sumFin_congr; intro u _
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro v _
        rw [Int.mul_left_comm]
      rw [hpush]
      have hstep1 :
          sumFin n (fun u => sumFin n (fun v => entryA2 G u v * (2 * D * (x u * x v)))) ≤
          sumFin n (fun u => sumFin n (fun v => entryA2 G u v * (q u * w v * (x u * x u) + q v * w u * (x v * x v)))) := by
        apply sumFin_le; intro u hu
        apply sumFin_le; intro v hv
        exact Int.mul_le_mul_of_nonneg_left
          (cleared_amgm_pos hD (prodFinSkip_pos n w hw u) (prodFinSkip_pos n w hw v)
            (prodFinSkip_mul n w u hu) (prodFinSkip_mul n w v hv))
          (entryA2_nonneg G u v)
      have hsplit :
          sumFin n (fun u => sumFin n (fun v => entryA2 G u v * (q u * w v * (x u * x u) + q v * w u * (x v * x v)))) =
          2 * sumFin n (fun u => (q u * matMulA2 G w u) * (x u * x u)) := by
        have hrow : ∀ u,
            sumFin n (fun v => entryA2 G u v * (q u * w v * (x u * x u) + q v * w u * (x v * x v))) =
            sumFin n (fun v => entryA2 G u v * (q u * w v * (x u * x u))) +
            sumFin n (fun v => entryA2 G u v * (q v * w u * (x v * x v))) := by
          intro u; rw [← sumFin_add]; apply sumFin_congr; intro v _; rw [Int.mul_add]
        rw [sumFin_congr n _ _ (fun u _ => hrow u), sumFin_add]
        have hsym :
            sumFin n (fun u => sumFin n (fun v => entryA2 G u v * (q v * w u * (x v * x v)))) =
            sumFin n (fun u => sumFin n (fun v => entryA2 G u v * (q u * w v * (x u * x u)))) := by
          rw [sumFin_swap]
          apply sumFin_congr; intro v hv
          apply sumFin_congr; intro u hu
          rw [entryA2_symm G hu hv]
        rw [hsym, ← int_two_mul_eq_add]
        apply congrArg (fun z => 2 * z)
        apply sumFin_congr; intro u _
        rw [matMulA2_eq_entryA2 G w u, ← sumFin_mul_left, ← sumFin_mul_right]
        apply sumFin_congr; intro v _
        rw [← Int.mul_assoc (entryA2 G u v) (q u * w v) (x u * x u)]
        rw [Int.mul_left_comm (entryA2 G u v) (q u) (w v)]
      have hbound :
          2 * sumFin n (fun u => (q u * matMulA2 G w u) * (x u * x u)) ≤ 2 * D * (B * sumSq n x) := by
        have hinner :
            sumFin n (fun u => (q u * matMulA2 G w u) * (x u * x u)) ≤ D * (B * sumSq n x) := by
          dsimp only [sumSq]
          rw [← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_le; intro u hu
          have hqu : 0 ≤ q u := Int.le_of_lt (prodFinSkip_pos n w hw u)
          have h1 : q u * matMulA2 G w u ≤ q u * (B * w u) :=
            Int.mul_le_mul_of_nonneg_left (hB u hu) hqu
          have h2 : q u * (B * w u) = D * B := by
            rw [Int.mul_left_comm (q u) B (w u), prodFinSkip_mul n w u hu, Int.mul_comm B D]
          rw [h2] at h1
          rw [← Int.mul_assoc D B (x u * x u)]
          exact Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg (x u))
        rw [Int.mul_assoc 2 D (B * sumSq n x)]
        exact Int.mul_le_mul_of_nonneg_left hinner (by decide)
      exact Int.le_trans hstep1 (by rw [hsplit]; exact hbound)
    exact int_le_of_mul_le_mul_left_pos h2D hmul_le
  have hcs : quadFormA G x * quadFormA G x ≤
      sumSq n x * sumFin n (fun k => matMulA G x k * matMulA G x k) :=
    cauchy_schwarz_sumFin n x (matMulA G x)
  have hmul : sumSq n x * sumFin n (fun k => matMulA G x k * matMulA G x k) ≤
      sumSq n x * (B * sumSq n x) :=
    Int.mul_le_mul_of_nonneg_left hnormA2 (sumSq_nonneg n x)
  rw [Int.mul_left_comm (sumSq n x) B (sumSq n x)] at hmul
  exact Int.le_trans hcs hmul

-- Universal graph-theoretic hierarchy: Q_max <= S_max <= min(2m - (n-1), P_max, Delta^2)!
theorem sVec_le_hong_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u) (u : Nat) (hu : u < n) :
    sVec G u ≤ twoM G - (Int.ofNat n - 1) := by
  have hdiff : Int.ofNat n - 1 ≤ twoM G - sVec G u := by
    have hrew : twoM G - sVec G u = sumFin n (fun v => (1 - adjInt G u v) * deg G v) := by
      dsimp only [twoM, sVec]
      rw [← sumFin_sub]
      apply sumFin_congr; intro v _
      rw [Int.sub_mul, Int.one_mul]
    rw [hrew]
    have hlb :
        sumFin n (fun v => (1 - adjInt G u v) + (match Nat.beq v u with | true => deg G u - 1 | false => 0)) ≤
        sumFin n (fun v => (1 - adjInt G u v) * deg G v) := by
      apply sumFin_le; intro v hv
      cases hb : Nat.beq v u with
      | true =>
        have heq : v = u := nat_beq_true_eq v u hb
        rw [heq, adjInt_irrefl G hu, Int.sub_zero, Int.one_mul]
        rw [Int.sub_eq_add_neg, Int.add_comm (deg G u) (-1), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
        exact Int.le_refl (deg G u)
      | false =>
        rw [Int.add_zero]
        have h1a : 0 ≤ 1 - adjInt G u v := int_sub_nonneg_of_le (adjInt_le_one G u v)
        have hmul := Int.mul_le_mul_of_nonneg_left (hconn v hv) h1a
        rw [Int.mul_one] at hmul
        exact hmul
    have hlhs :
        sumFin n (fun v => (1 - adjInt G u v) + (match Nat.beq v u with | true => deg G u - 1 | false => 0)) =
        Int.ofNat n - 1 := by
      rw [sumFin_add, sumFin_sub, sumFin_const, Int.mul_one, sumFin_delta n u hu]
      dsimp only [deg]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      rw [Int.add_assoc (Int.ofNat n) (-(sumFin n (fun v => adjInt G u v))) (sumFin n (fun v => adjInt G u v) + -1)]
      rw [← Int.add_assoc (-(sumFin n (fun v => adjInt G u v))) (sumFin n (fun v => adjInt G u v)) (-1)]
      rw [Int.add_left_neg, Int.zero_add]
    rw [hlhs] at hlb
    exact hlb
  have h1 := int_sub_nonneg_of_le hdiff
  have h2 : twoM G - sVec G u - (Int.ofNat n - 1) = twoM G - (Int.ofNat n - 1) - sVec G u := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [Int.add_assoc, Int.add_comm (-sVec G u), ← Int.add_assoc]
  rw [h2] at h1
  exact int_le_of_sub_nonneg h1

theorem sVec_le_pMax_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (Pmax : Int) (hP : ∀ u v, u < n → v < n → G.adj u v = true → deg G u * deg G v ≤ Pmax)
    (u : Nat) (hu : u < n) : sVec G u ≤ Pmax := by
  have hdpos : 0 < deg G u := Int.lt_of_lt_of_le (by decide) (hconn u hu)
  have hmul : deg G u * sVec G u ≤ deg G u * Pmax := by
    dsimp only [sVec, deg]
    rw [← sumFin_mul_left, ← sumFin_mul_right]
    apply sumFin_le; intro v hv
    dsimp only [adjInt]
    cases hadj : G.adj u v with
    | true =>
      rw [Int.one_mul, Int.one_mul]
      exact hP u v hu hv hadj
    | false =>
      rw [Int.zero_mul, Int.zero_mul, Int.mul_zero]
      exact Int.le_refl 0
  exact int_le_of_mul_le_mul_left_pos hdpos hmul

theorem qMax_dom_sMax_universal {n : Nat} (G : SimpleGraph n)
    (Smax : Int) (hS : ∀ u, u < n → sVec G u ≤ Smax) (u : Nat) :
    matMulA2 G (sVec G) u ≤ Smax * sVec G u := by
  dsimp only [matMulA2, matMulA, sVec]
  rw [← sumFin_mul_left]
  apply sumFin_le; intro v hv
  have hinner : sumFin n (fun w => adjInt G v w * sVec G w) ≤ deg G v * Smax := by
    dsimp only [deg]
    rw [← sumFin_mul_right]
    apply sumFin_le; intro w hw
    exact Int.mul_le_mul_of_nonneg_left (hS w hw) (adjInt_nonneg G v w)
  have hmul := Int.mul_le_mul_of_nonneg_left hinner (adjInt_nonneg G u v)
  rw [Int.mul_comm (deg G v) Smax, ← Int.mul_assoc, Int.mul_comm (adjInt G u v) Smax, Int.mul_assoc] at hmul
  exact hmul

theorem decompiled_44a_sound_and_dominates_hong_perron {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (Delta Pmax Smax Qmax W2max dmin_nm1 : Int)
    (hD : ∀ u, u < n → deg G u ≤ Delta)
    (hP : ∀ u v, u < n → v < n → G.adj u v = true → deg G u * deg G v ≤ Pmax)
    (hS : ∀ u, u < n → sVec G u ≤ Smax)
    (hQ : ∀ u, u < n → matMulA2 G (sVec G) u ≤ Qmax * sVec G u)
    (hQS : Qmax ≤ Smax)
    (hSP : Smax ≤ Pmax)
    (hSH : Smax ≤ twoM G - (Int.ofNat n - 1))
    (hPD : Pmax ≤ Delta * Delta)
    (x : Nat → Int) :
    quadFormA G x * quadFormA G x ≤
      decompiledTarget44a (twoM G) (Int.ofNat n - 1) (Delta * Delta) Pmax Smax dmin_nm1 Qmax W2max *
      (sumSq n x * sumSq n x) ∧
    decompiledTarget44a (twoM G) (Int.ofNat n - 1) (Delta * Delta) Pmax Smax dmin_nm1 Qmax W2max ≤
      minInt (twoM G - (Int.ofNat n - 1)) (Delta * Delta) := by
  have hspos : ∀ u, u < n → 0 < sVec G u := by
    intro u hu
    have h1 : deg G u ≤ sVec G u := by
      dsimp only [deg, sVec]
      apply sumFin_le; intro v hv
      have hm := Int.mul_le_mul_of_nonneg_left (hconn v hv) (adjInt_nonneg G u v)
      rw [Int.mul_one] at hm; exact hm
    exact Int.lt_of_lt_of_le (by decide) (Int.le_trans (hconn u hu) h1)
  have _ := hD; have _ := hP; have _ := hS
  dsimp only [decompiledTarget44a]
  refine ⟨rayleigh_a2_weighted_bound G (sVec G) hspos Qmax hQ x, ?_⟩
  exact le_minInt (Int.le_trans hQS hSH) (Int.le_trans hQS (Int.le_trans hSP hPD))

-- ============================================================================
-- 5. TARGET 4.4b: UNIVERSAL WEIGHTED MANTEL + NOSAL THEOREM (TRIANGLE-FREE)
-- ============================================================================

theorem weighted_mantel_universal {n : Nat} (G : SimpleGraph n)
    (htf : TriangleFree G) (p : Nat → Int) (hp : ∀ u, u < n → 0 ≤ p u) :
    2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (p u * p v))) ≤
    sumFin n p * sumFin n p := by
  cases n with
  | zero =>
    dsimp only [sumFin]; decide
  | succ k =>
    let W := fun u => sumFin (k + 1) (fun v => adjInt G u v * p v)
    let uStar := argmaxFin (k + 1) W
    have huStar : uStar < k + 1 := argmaxFin_lt k W
    let inN := fun v => adjInt G uStar v
    let inR := fun v => 1 - adjInt G uStar v
    let SN := sumFin (k + 1) (fun v => inN v * p v)
    let SR := sumFin (k + 1) (fun v => inR v * p v)
    have hsum_split : SR + SN = sumFin (k + 1) p := by
      dsimp only [SR, SN, inR, inN]
      rw [← sumFin_add]
      apply sumFin_congr; intro v _
      rw [← Int.add_mul, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.one_mul]
    have hSN_eq : SN = W uStar := rfl
    have hterm1 :
        sumFin (k + 1) (fun u => inR u * p u * W u) ≤ SR * SN := by
      dsimp only [SR]
      rw [← sumFin_mul_right]
      apply sumFin_le; intro u hu
      have hnonneg : 0 ≤ inR u * p u :=
        Int.mul_nonneg (int_sub_nonneg_of_le (adjInt_le_one G uStar u)) (hp u hu)
      rw [hSN_eq]
      exact Int.mul_le_mul_of_nonneg_left (argmaxFin_ge k W u hu) hnonneg
    have hterm2 :
        sumFin (k + 1) (fun u => inN u * p u * W u) ≤ SN * SR := by
      dsimp only [SN]
      rw [← sumFin_mul_right]
      apply sumFin_le; intro u hu
      dsimp only [inN, adjInt]
      cases hadj_su : G.adj uStar u with
      | false =>
        rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]; exact Int.le_refl 0
      | true =>
        rw [Int.one_mul]
        have hWu : W u ≤ SR := by
          dsimp only [W, SR, inR]
          apply sumFin_le; intro v hv
          have hadj_le : adjInt G u v ≤ 1 - adjInt G uStar v := by
            dsimp only [adjInt]
            cases hadj_sv : G.adj uStar v with
            | false =>
              rw [Int.sub_zero]; cases G.adj u v with | true => decide | false => decide
            | true =>
              have hu_s : G.adj u uStar = true := by rw [G.symm u uStar hu huStar]; exact hadj_su
              have huv_f : G.adj u v = false := htf u uStar v hu huStar hv hu_s hadj_sv
              rw [huv_f, Int.sub_self]; decide
          exact Int.mul_le_mul_of_nonneg_right hadj_le (hp v hv)
        exact Int.mul_le_mul_of_nonneg_left hWu (hp u hu)
    have hquad_eq :
        sumFin (k + 1) (fun u => sumFin (k + 1) (fun v => adjInt G u v * (p u * p v))) =
        sumFin (k + 1) (fun u => inR u * p u * W u) +
        sumFin (k + 1) (fun u => inN u * p u * W u) := by
      rw [← sumFin_add]
      apply sumFin_congr; intro u _
      rw [← Int.add_mul, ← Int.add_mul]
      dsimp only [inR, inN, W]
      rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.one_mul]
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro v _
      rw [Int.mul_left_comm]
    have hle2 :
        sumFin (k + 1) (fun u => sumFin (k + 1) (fun v => adjInt G u v * (p u * p v))) ≤
        2 * (SR * SN) := by
      rw [hquad_eq, int_two_mul_eq_add (SR * SN)]
      rw [Int.mul_comm SN SR] at hterm2
      exact Int.add_le_add hterm1 hterm2
    have hmul2 :
        2 * sumFin (k + 1) (fun u => sumFin (k + 1) (fun v => adjInt G u v * (p u * p v))) ≤
        4 * (SR * SN) := by
      have hm := Int.mul_le_mul_of_nonneg_left hle2 (show (0 : Int) ≤ 2 by decide)
      have h4 : (2 : Int) * (2 * (SR * SN)) = 4 * (SR * SN) := by
        rw [← Int.mul_assoc]; rfl
      rw [h4] at hm; exact hm
    rw [← hsum_split]
    exact Int.le_trans hmul2 (int_four_mul_le_sq_add SR SN)

-- UNIVERSAL NOSAL SPECTRAL THEOREM (1970): lambda_1(G)^2 <= m for ALL triangle-free graphs!
theorem rayleigh_nosal_trifree_universal {n : Nat} (G : SimpleGraph n)
    (htf : TriangleFree G) (m : Int) (hm : twoM G = 2 * m) (x : Nat → Int) :
    quadFormA G x * quadFormA G x ≤ m * (sumSq n x * sumSq n x) := by
  have hm_nonneg : 0 ≤ m := by
    have h2m : 0 ≤ twoM G := sumFin_nonneg n _ (fun u _ => deg_nonneg G u)
    rw [hm] at h2m
    have h0 : 2 * (0 : Int) ≤ 2 * m := by rw [Int.mul_zero]; exact h2m
    exact int_le_of_mul_le_mul_left_pos (c := 2) (by decide) h0
  have hqA_eq :
      quadFormA G x = sumFin n (fun u => sumFin n (fun v => adjInt G u v * (adjInt G u v * (x u * x v)))) := by
    dsimp only [quadFormA, matMulA]
    apply sumFin_congr; intro u _
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro v _
    rw [← Int.mul_assoc, Int.mul_comm (x u) (adjInt G u v), Int.mul_assoc (adjInt G u v) (x u) (x v)]
    rw [← Int.mul_assoc (adjInt G u v) (adjInt G u v) (x u * x v), adjInt_sq G u v]
  have hcs := cauchy_schwarz_double n (fun u v => adjInt G u v) (fun u v => adjInt G u v * (x u * x v))
  rw [← hqA_eq] at hcs
  have ha2_eq : sumFin n (fun u => sumFin n (fun v => adjInt G u v * adjInt G u v)) = 2 * m := by
    rw [← hm]
    dsimp only [twoM, deg]
    apply sumFin_congr; intro u _; apply sumFin_congr; intro v _; exact adjInt_sq G u v
  have hb2_eq :
      sumFin n (fun u => sumFin n (fun v => (adjInt G u v * (x u * x v)) * (adjInt G u v * (x u * x v)))) =
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u * x u) * (x v * x v)))) := by
    apply sumFin_congr; intro u _; apply sumFin_congr; intro v _
    rw [int_mul4 (adjInt G u v) (x u * x v) (adjInt G u v) (x u * x v), adjInt_sq G u v]
    rw [int_mul4 (x u) (x v) (x u) (x v)]
  rw [ha2_eq, hb2_eq] at hcs
  have hmantel := weighted_mantel_universal G htf (fun u => x u * x u) (fun u _ => int_sq_nonneg (x u))
  have hmul :
      (2 * m) * sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u * x u) * (x v * x v)))) ≤
      m * (sumSq n x * sumSq n x) := by
    rw [Int.mul_comm 2 m, Int.mul_assoc m 2]
    exact Int.mul_le_mul_of_nonneg_left hmantel hm_nonneg
  exact Int.le_trans hcs hmul

theorem rayleigh_pMax_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (Pmax : Int) (hP : ∀ u v, u < n → v < n → G.adj u v = true → deg G u * deg G v ≤ Pmax)
    (x : Nat → Int) :
    quadFormA G x * quadFormA G x ≤ Pmax * (sumSq n x * sumSq n x) := by
  have h1 : ∀ u, u < n → matMulA2 G (fun _ => 1) u ≤ Pmax * 1 := by
    intro u hu
    rw [Int.mul_one]
    have hmeq : matMulA2 G (fun _ => 1) u = sVec G u := by
      dsimp only [matMulA2, matMulA, sVec, deg]
      apply sumFin_congr; intro v _
      have hm1 : sumFin n (fun w => adjInt G v w * 1) = sumFin n (fun w => adjInt G v w) :=
        sumFin_congr n _ _ (fun w _ => Int.mul_one _)
      rw [hm1]
    rw [hmeq]
    exact sVec_le_pMax_universal G hconn Pmax hP u hu
  exact rayleigh_a2_weighted_bound G (fun _ => 1) (fun _ _ => by decide) Pmax h1 x

theorem decompiled_44b_sound_and_dominates_hong_perron {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (htf : TriangleFree G)
    (m Delta Pmax : Int) (hm : twoM G = 2 * m)
    (hm_conn : Int.ofNat n - 1 ≤ m)
    (hP : ∀ u v, u < n → v < n → G.adj u v = true → deg G u * deg G v ≤ Pmax)
    (hPD : Pmax ≤ Delta * Delta)
    (x : Nat → Int) :
    quadFormA G x * quadFormA G x ≤
      decompiledTarget44b m (twoM G - (Int.ofNat n - 1)) Pmax (Delta * Delta) *
      (sumSq n x * sumSq n x) ∧
    decompiledTarget44b m (twoM G - (Int.ofNat n - 1)) Pmax (Delta * Delta) ≤
      minInt (twoM G - (Int.ofNat n - 1)) (Delta * Delta) := by
  rw [decompiledTarget44b_eq_min]
  have hm_le_hong : m ≤ twoM G - (Int.ofNat n - 1) := by
    rw [hm, int_two_mul_eq_add m]
    have h0 := int_sub_nonneg_of_le hm_conn
    have heq : m + m - (Int.ofNat n - 1) - m = m - (Int.ofNat n - 1) := by
      rw [@Int.sub_eq_add_neg (m + m), @Int.sub_eq_add_neg _ m, @Int.sub_eq_add_neg m]
      rw [Int.add_assoc, Int.add_comm (-(Int.ofNat n - 1)) (-m), ← Int.add_assoc]
      rw [Int.add_assoc m m (-m), Int.add_right_neg, Int.add_zero]
    rw [← heq] at h0
    exact int_le_of_sub_nonneg h0
  refine ⟨?_, ?_⟩
  · cases hd : decide (m ≤ Pmax) with
    | true =>
      dsimp only [minInt]; rw [hd]
      exact rayleigh_nosal_trifree_universal G htf m hm x
    | false =>
      dsimp only [minInt]; rw [hd]
      exact rayleigh_pMax_universal G hconn Pmax hP x
  · exact le_minInt (Int.le_trans (minInt_le_left m Pmax) hm_le_hong)
      (Int.le_trans (minInt_le_right m Pmax) hPD)

-- ============================================================================
-- 6. TARGET 4.4c: UNIVERSAL LAPLACIAN MERRIS (1998) & DAS (2004) / LI-ZHANG (1997)
-- ============================================================================

-- Merris cleared-denominator AM-GM: (d_v x_u + d_u x_v)^2 >= 0
theorem cleared_merris_edge {D du dv qu qv xu xv : Int}
    (hD : 0 < D) (hqu : 0 < qu) (hqv : 0 < qv)
    (hmu : qu * du = D) (hmv : qv * dv = D) :
    D * ((xu - xv) * (xu - xv)) ≤
    (D + qu * dv) * (xu * xu) + (D + qv * du) * (xv * xv) := by
  have ham := cleared_amgm_pos hD hqu hqv hmu hmv (xu := xu) (xv := -xv)
  rw [Int.mul_neg, Int.neg_mul_neg] at ham
  have hsq : D * ((xu - xv) * (xu - xv)) = D * (xu * xu) + D * (xv * xv) + 2 * D * (-(xu * xv)) := by
    have h1 : (xu - xv) * (xu - xv) = xu * xu + xv * xv + -(2 * (xu * xv)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm xv xu]
      rw [int_two_mul_eq_add (xu * xv)]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      rw [Int.add_assoc (xu * xu) (-(xu * xv)) (-(xu * xv) + xv * xv)]
      rw [← Int.add_assoc (-(xu * xv)) (-(xu * xv)) (xv * xv)]
      rw [Int.add_comm (-(xu * xv) + -(xu * xv)) (xv * xv)]
      rw [← Int.add_assoc (xu * xu) (xv * xv), ← Int.neg_add]
    rw [h1, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg]
    rw [Int.mul_left_comm D 2 (xu * xv), ← Int.mul_assoc 2 D (xu * xv)]
  rw [hsq, Int.add_mul, Int.add_mul]
  have hrhs :
      (D * (xu * xu) + qu * dv * (xu * xu)) + (D * (xv * xv) + qv * du * (xv * xv)) =
      (D * (xu * xu) + D * (xv * xv)) + (qu * dv * (xu * xu) + qv * du * (xv * xv)) := by
    rw [Int.add_assoc (D * (xu * xu)) (qu * dv * (xu * xu))]
    rw [← Int.add_assoc (qu * dv * (xu * xu)) (D * (xv * xv))]
    rw [Int.add_comm (qu * dv * (xu * xu)) (D * (xv * xv))]
    rw [Int.add_assoc (D * (xv * xv)) (qu * dv * (xu * xu))]
    rw [← Int.add_assoc (D * (xu * xu)) (D * (xv * xv))]
  rw [hrhs]
  exact Int.add_le_add_left ham (D * (xu * xu) + D * (xv * xv))

-- UNIVERSAL MERRIS (1998) THEOREM: x^T L x <= M_ceil * ||x||^2 (in exact Int form: 2 x^T L x <= 2 B ||x||^2)
theorem rayleigh_laplacian_le_merris_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (B : Int) (hB : ∀ u, u < n → deg G u * deg G u + sVec G u ≤ B * deg G u)
    (x : Nat → Int) :
    quadFormL2 G x ≤ 2 * B * sumSq n x := by
  let D := prodFin n (deg G)
  let q := fun u => prodFinSkip n (deg G) u
  have hdpos : ∀ u, u < n → 0 < deg G u := fun u hu => Int.lt_of_lt_of_le (by decide) (hconn u hu)
  have hD : 0 < D := prodFin_pos n (deg G) hdpos
  have hmul_le : D * quadFormL2 G x ≤ D * (2 * B * sumSq n x) := by
    dsimp only [quadFormL2]
    rw [← sumFin_mul_left]
    have hpush :
        sumFin n (fun u => D * sumFin n (fun v => adjInt G u v * ((x u - x v) * (x u - x v)))) =
        sumFin n (fun u => sumFin n (fun v => adjInt G u v * (D * ((x u - x v) * (x u - x v))))) := by
      apply sumFin_congr; intro u _; rw [← sumFin_mul_left]; apply sumFin_congr; intro v _; rw [Int.mul_left_comm]
    rw [hpush]
    have hstep1 :
        sumFin n (fun u => sumFin n (fun v => adjInt G u v * (D * ((x u - x v) * (x u - x v))))) ≤
        sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((D + q u * deg G v) * (x u * x u) + (D + q v * deg G u) * (x v * x v)))) := by
      apply sumFin_le; intro u hu; apply sumFin_le; intro v hv
      exact Int.mul_le_mul_of_nonneg_left
        (cleared_merris_edge hD (prodFinSkip_pos n (deg G) hdpos u) (prodFinSkip_pos n (deg G) hdpos v)
          (prodFinSkip_mul n (deg G) u hu) (prodFinSkip_mul n (deg G) v hv))
        (adjInt_nonneg G u v)
    have hsplit :
        sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((D + q u * deg G v) * (x u * x u) + (D + q v * deg G u) * (x v * x v)))) =
        2 * sumFin n (fun u => (D * deg G u + q u * sVec G u) * (x u * x u)) := by
      have hrow : ∀ u,
          sumFin n (fun v => adjInt G u v * ((D + q u * deg G v) * (x u * x u) + (D + q v * deg G u) * (x v * x v))) =
          sumFin n (fun v => adjInt G u v * ((D + q u * deg G v) * (x u * x u))) +
          sumFin n (fun v => adjInt G u v * ((D + q v * deg G u) * (x v * x v))) := by
        intro u; rw [← sumFin_add]; apply sumFin_congr; intro v _; rw [Int.mul_add]
      rw [sumFin_congr n _ _ (fun u _ => hrow u), sumFin_add]
      have hsym :
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((D + q v * deg G u) * (x v * x v)))) =
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((D + q u * deg G v) * (x u * x u)))) := by
        rw [sumFin_swap]; apply sumFin_congr; intro v hv; apply sumFin_congr; intro u hu; rw [adjInt_symm G hu hv]
      rw [hsym, ← int_two_mul_eq_add]
      apply congrArg (fun z => 2 * z)
      apply sumFin_congr; intro u _
      have hrow2 :
          sumFin n (fun v => adjInt G u v * ((D + q u * deg G v) * (x u * x u))) =
          sumFin n (fun v => adjInt G u v * (D + q u * deg G v)) * (x u * x u) := by
        rw [← sumFin_mul_right]; apply sumFin_congr; intro v _; rw [Int.mul_assoc]
      rw [hrow2]
      apply congrArg (fun z => z * (x u * x u))
      have hrow3 :
          sumFin n (fun v => adjInt G u v * (D + q u * deg G v)) =
          sumFin n (fun v => D * adjInt G u v) + sumFin n (fun v => q u * (adjInt G u v * deg G v)) := by
        rw [← sumFin_add]; apply sumFin_congr; intro v _
        rw [Int.mul_add, Int.mul_comm (adjInt G u v) D, Int.mul_left_comm (adjInt G u v) (q u) (deg G v)]
      rw [hrow3, sumFin_mul_left, sumFin_mul_left]
      rfl
    have hbound :
        2 * sumFin n (fun u => (D * deg G u + q u * sVec G u) * (x u * x u)) ≤ D * (2 * B * sumSq n x) := by
      have hinner : sumFin n (fun u => (D * deg G u + q u * sVec G u) * (x u * x u)) ≤ D * B * sumSq n x := by
        dsimp only [sumSq]
        rw [← sumFin_mul_left]
        apply sumFin_le; intro u hu
        have hqu : 0 ≤ q u := Int.le_of_lt (prodFinSkip_pos n (deg G) hdpos u)
        have h1 := Int.mul_le_mul_of_nonneg_left (hB u hu) hqu
        rw [Int.mul_add, ← Int.mul_assoc (q u) (deg G u) (deg G u), prodFinSkip_mul n (deg G) u hu] at h1
        rw [Int.mul_left_comm (q u) B (deg G u), prodFinSkip_mul n (deg G) u hu, Int.mul_comm B D] at h1
        exact Int.mul_le_mul_of_nonneg_right h1 (int_sq_nonneg (x u))
      have hr : D * (2 * B * sumSq n x) = 2 * (D * B * sumSq n x) := by
        rw [Int.mul_assoc 2 B (sumSq n x), Int.mul_left_comm D 2 (B * sumSq n x), ← Int.mul_assoc D B (sumSq n x)]
      rw [hr]
      exact Int.mul_le_mul_of_nonneg_left hinner (by decide)
    exact Int.le_trans hstep1 (by rw [hsplit]; exact hbound)
  exact int_le_of_mul_le_mul_left_pos hD hmul_le

-- Exact Laplacian quadratic & L^2 identities
theorem quadFormL2_eq_two_xLx {n : Nat} (G : SimpleGraph n) (x : Nat → Int) :
    quadFormL2 G x = 2 * sumFin n (fun u => x u * matMulL G x u) := by
  dsimp only [quadFormL2, matMulL]
  have h1 :
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * (x u - x v)))) =
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * (x u * (x u - x v)))) +
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((-x v) * (x u - x v)))) := by
    rw [← sumFin_add]; apply sumFin_congr; intro u _
    rw [← sumFin_add]; apply sumFin_congr; intro v _
    rw [← Int.mul_add, ← Int.add_mul, Int.sub_eq_add_neg]
  have h2 :
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((-x v) * (x u - x v)))) =
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * (x u * (x u - x v)))) := by
    rw [sumFin_swap]
    apply sumFin_congr; intro v hv
    apply sumFin_congr; intro u hu
    rw [adjInt_symm G hu hv]
    have hneg : (-x v) * (x u - x v) = x v * (x v - x u) := by
      rw [Int.neg_mul, Int.mul_sub, Int.mul_sub, Int.neg_sub]
    rw [hneg]
  rw [h1, h2, ← int_two_mul_eq_add]
  apply congrArg (fun z => 2 * z)
  apply sumFin_congr; intro u _
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro v _
  rw [Int.mul_left_comm]

theorem two_sumSq_matMulL_eq {n : Nat} (G : SimpleGraph n) (x : Nat → Int) :
    2 * sumFin n (fun u => matMulL G x u * matMulL G x u) =
    sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * (matMulL G x u - matMulL G x v)))) := by
  have h1 :
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * (matMulL G x u - matMulL G x v)))) =
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * matMulL G x u))) +
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * (-matMulL G x v)))) := by
    rw [← sumFin_add]; apply sumFin_congr; intro u _
    rw [← sumFin_add]; apply sumFin_congr; intro v _
    rw [← Int.mul_add, ← Int.mul_add, @Int.sub_eq_add_neg (matMulL G x u)]
  have h2 :
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * (-matMulL G x v)))) =
      sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * matMulL G x u))) := by
    rw [sumFin_swap]
    apply sumFin_congr; intro v hv
    apply sumFin_congr; intro u hu
    rw [adjInt_symm G hu hv]
    have hneg : (x u - x v) * (-matMulL G x v) = (x v - x u) * matMulL G x v := by
      rw [Int.mul_neg, ← Int.neg_mul, Int.neg_sub]
    rw [hneg]
  rw [h1, h2, ← int_two_mul_eq_add]
  apply congrArg (fun z => 2 * z)
  apply sumFin_congr; intro u _
  dsimp only [matMulL]
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro v _
  rw [Int.mul_assoc]

-- Exact common-neighbor cancellation identity (zero w!=v case splits!)
theorem matMulL_diff_identity {n : Nat} (G : SimpleGraph n) (x : Nat → Int) (u v : Nat) :
    matMulL G x u - matMulL G x v =
    commonNbrs G u v * (x u - x v) +
    sumFin n (fun w => adjInt G u w * (1 - adjInt G v w) * (x u - x w)) -
    sumFin n (fun w => adjInt G v w * (1 - adjInt G u w) * (x v - x w)) := by
  dsimp only [matMulL, commonNbrs]
  rw [← sumFin_mul_right, ← sumFin_sub, ← sumFin_add, ← sumFin_sub]
  apply sumFin_congr; intro w _
  have hcancel : (x u - x w) - (x v - x w) = x u - x v := by
    rw [@Int.sub_eq_add_neg (x u - x w), @Int.sub_eq_add_neg (x u), @Int.sub_eq_add_neg (x v), Int.neg_add, Int.neg_neg]
    rw [Int.add_assoc (x u) (-x w), ← Int.add_assoc (-x w) (-x v) (x w)]
    rw [Int.add_comm (-x w) (-x v), Int.add_assoc (-x v) (-x w) (x w), Int.add_left_neg, Int.add_zero]
    rw [← Int.sub_eq_add_neg]
  rw [← hcancel]
  have hterm :
      adjInt G u w * adjInt G v w * ((x u - x w) - (x v - x w)) +
      adjInt G u w * (1 - adjInt G v w) * (x u - x w) -
      adjInt G v w * (1 - adjInt G u w) * (x v - x w) =
      adjInt G u w * (x u - x w) - adjInt G v w * (x v - x w) := by
    rw [Int.mul_sub (adjInt G u w * adjInt G v w), Int.mul_sub (adjInt G u w) 1 (adjInt G v w), Int.mul_one]
    rw [Int.mul_sub (adjInt G v w) 1 (adjInt G u w), Int.mul_one]
    rw [Int.sub_mul (adjInt G u w) (adjInt G u w * adjInt G v w) (x u - x w)]
    rw [Int.sub_mul (adjInt G v w) (adjInt G v w * adjInt G u w) (x v - x w)]
    rw [Int.mul_comm (adjInt G v w) (adjInt G u w)]
    have hcan : ∀ a b c d : Int, (a - b) + (c - a) - (d - b) = c - d := by
      intro a b c d
      rw [@Int.sub_eq_add_neg a b, @Int.sub_eq_add_neg c a, @Int.sub_eq_add_neg d b, @Int.sub_eq_add_neg _ (d + -b), @Int.sub_eq_add_neg c d]
      rw [Int.neg_add, Int.neg_neg]
      rw [Int.add_assoc a (-b) (c + -a), Int.add_comm (-b) (c + -a), ← Int.add_assoc a (c + -a) (-b)]
      rw [Int.add_comm c (-a), ← Int.add_assoc a (-a) c, Int.add_right_neg, Int.zero_add]
      rw [Int.add_assoc c (-b) (-d + b), Int.add_comm (-d) b, ← Int.add_assoc (-b) b (-d), Int.add_left_neg, Int.zero_add]
    exact hcan (adjInt G u w * adjInt G v w * (x u - x w))
               (adjInt G u w * adjInt G v w * (x v - x w))
               (adjInt G u w * (x u - x w))
               (adjInt G v w * (x v - x w))
  exact hterm.symm

theorem sum_nonedge_amgm {n : Nat} (G : SimpleGraph n) (x : Nat → Int) :
    2 * sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
      adjInt G u v * (adjInt G u w * (1 - adjInt G v w)) * ((x u - x v) * (x u - x w))))) ≤
    2 * sumFin n (fun u => sumFin n (fun v =>
      adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) := by
  rw [← sumFin_mul_left]
  have hpush :
      sumFin n (fun u => 2 * sumFin n (fun v => sumFin n (fun w =>
        adjInt G u v * (adjInt G u w * (1 - adjInt G v w)) * ((x u - x v) * (x u - x w))))) =
      sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
        (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) * (2 * ((x u - x v) * (x u - x w)))))) := by
    apply sumFin_congr; intro u _
    rw [← sumFin_mul_left]; apply sumFin_congr; intro v _
    rw [← sumFin_mul_left]; apply sumFin_congr; intro w _
    rw [Int.mul_left_comm]
  rw [hpush]
  have hle1 :
      sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
        (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) * (2 * ((x u - x v) * (x u - x w)))))) ≤
      sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
        (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) *
        ((x u - x v) * (x u - x v) + (x u - x w) * (x u - x w))))) := by
    apply sumFin_le; intro u _
    apply sumFin_le; intro v _
    apply sumFin_le; intro w _
    have hcoeff : 0 ≤ adjInt G u v * (adjInt G u w * (1 - adjInt G v w)) :=
      Int.mul_nonneg (adjInt_nonneg G u v)
        (Int.mul_nonneg (adjInt_nonneg G u w) (int_sub_nonneg_of_le (adjInt_le_one G v w)))
    exact Int.mul_le_mul_of_nonneg_left (int_two_mul_le_sq (x u - x v) (x u - x w)) hcoeff
  have hrhs_eq :
      sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
        (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) *
        ((x u - x v) * (x u - x v) + (x u - x w) * (x u - x w))))) =
      2 * sumFin n (fun u => sumFin n (fun v =>
        adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) := by
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro u _
    have hsplit :
        sumFin n (fun v => sumFin n (fun w =>
          (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) *
          ((x u - x v) * (x u - x v) + (x u - x w) * (x u - x w)))) =
        sumFin n (fun v => sumFin n (fun w =>
          (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) * ((x u - x v) * (x u - x v)))) +
        sumFin n (fun v => sumFin n (fun w =>
          (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) * ((x u - x w) * (x u - x w)))) := by
      rw [← sumFin_add]; apply sumFin_congr; intro v _
      rw [← sumFin_add]; apply sumFin_congr; intro w _; rw [Int.mul_add]
    have hsym_vw :
        sumFin n (fun v => sumFin n (fun w =>
          (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) * ((x u - x w) * (x u - x w)))) =
        sumFin n (fun v => sumFin n (fun w =>
          (adjInt G u v * (adjInt G u w * (1 - adjInt G v w))) * ((x u - x v) * (x u - x v)))) := by
      rw [sumFin_swap]
      apply sumFin_congr; intro w hw
      apply sumFin_congr; intro v hv
      rw [adjInt_symm G hv hw, Int.mul_left_comm (adjInt G u v) (adjInt G u w) (1 - adjInt G w v)]
    rw [hsplit, hsym_vw, ← int_two_mul_eq_add]
    apply congrArg (fun z => 2 * z)
    apply sumFin_congr; intro v _
    rw [sumFin_mul_right]
    apply congrArg (fun z => z * ((x u - x v) * (x u - x v)))
    rw [sumFin_mul_left]
    apply congrArg (fun z => adjInt G u v * z)
    dsimp only [deg, commonNbrs]
    rw [← sumFin_sub]
    apply sumFin_congr; intro w _
    rw [Int.mul_sub, Int.mul_one]
  rw [← hrhs_eq]
  exact hle1

-- UNIVERSAL DAS (2004) / LI-ZHANG (1997) RAYLEIGH THEOREM:
-- x^T L x <= max_{uv in E}(d_u + d_v - |N(u) ∩ N(v)|) * ||x||^2
theorem rayleigh_laplacian_le_das_trilap_universal {n : Nat} (G : SimpleGraph n)
    (T : Int) (hT0 : 0 ≤ T)
    (hT : ∀ u v, u < n → v < n → G.adj u v = true → deg G u + deg G v - commonNbrs G u v ≤ T)
    (x : Nat → Int) :
    quadFormL2 G x ≤ 2 * T * sumSq n x := by
  have hL2_le : 2 * sumFin n (fun u => matMulL G x u * matMulL G x u) ≤ T * quadFormL2 G x := by
    have h4L2 : 2 * (2 * sumFin n (fun u => matMulL G x u * matMulL G x u)) ≤ 2 * (T * quadFormL2 G x) := by
      rw [two_sumSq_matMulL_eq G x]
      have hdecomp :
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * ((x u - x v) * (matMulL G x u - matMulL G x v)))) =
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * commonNbrs G u v * ((x u - x v) * (x u - x v)))) +
          sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
            adjInt G u v * (adjInt G u w * (1 - adjInt G v w)) * ((x u - x v) * (x u - x w))))) +
          sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
            adjInt G u v * (adjInt G v w * (1 - adjInt G u w)) * ((x v - x u) * (x v - x w))))) := by
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro u _
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro v _
        rw [matMulL_diff_identity G x u v, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
        have hA : adjInt G u v * ((x u - x v) * (commonNbrs G u v * (x u - x v))) =
            adjInt G u v * commonNbrs G u v * ((x u - x v) * (x u - x v)) := by
          rw [Int.mul_left_comm (x u - x v) (commonNbrs G u v) (x u - x v), ← Int.mul_assoc]
        have hB : adjInt G u v * ((x u - x v) * sumFin n (fun w => adjInt G u w * (1 - adjInt G v w) * (x u - x w))) =
            sumFin n (fun w => adjInt G u v * (adjInt G u w * (1 - adjInt G v w)) * ((x u - x v) * (x u - x w))) := by
          rw [← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro w _
          rw [Int.mul_left_comm (x u - x v) (adjInt G u w * (1 - adjInt G v w)) (x u - x w), ← Int.mul_assoc]
        have hC : -(adjInt G u v * ((x u - x v) * sumFin n (fun w => adjInt G v w * (1 - adjInt G u w) * (x v - x w)))) =
            sumFin n (fun w => adjInt G u v * (adjInt G v w * (1 - adjInt G u w)) * ((x v - x u) * (x v - x w))) := by
          have hneg_in : ∀ a b c : Int, -(a * (b * c)) = a * ((-b) * c) := by
            intro a b c; rw [Int.neg_mul, Int.mul_neg]
          rw [hneg_in, Int.neg_sub, ← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro w _
          rw [Int.mul_left_comm (x v - x u) (adjInt G v w * (1 - adjInt G u w)) (x v - x w), ← Int.mul_assoc]
        rw [hA, hB, Int.sub_eq_add_neg, hC]
      have hsym_C :
          sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
            adjInt G u v * (adjInt G v w * (1 - adjInt G u w)) * ((x v - x u) * (x v - x w))))) =
          sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
            adjInt G u v * (adjInt G u w * (1 - adjInt G v w)) * ((x u - x v) * (x u - x w))))) := by
        rw [sumFin_swap]
        apply sumFin_congr; intro v hv
        apply sumFin_congr; intro u hu
        apply sumFin_congr; intro w _
        rw [adjInt_symm G hu hv]
      rw [hdecomp, hsym_C, Int.mul_add, Int.mul_add]
      have hbc := sum_nonedge_amgm G x
      have hle_sum :
          2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * commonNbrs G u v * ((x u - x v) * (x u - x v)))) +
          2 * sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
            adjInt G u v * (adjInt G u w * (1 - adjInt G v w)) * ((x u - x v) * (x u - x w))))) +
          2 * sumFin n (fun u => sumFin n (fun v => sumFin n (fun w =>
            adjInt G u v * (adjInt G u w * (1 - adjInt G v w)) * ((x u - x v) * (x u - x w))))) ≤
          2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * commonNbrs G u v * ((x u - x v) * (x u - x v)))) +
          2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) +
          2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) :=
        Int.add_le_add (Int.add_le_add_left hbc _) hbc
      have hsym_deg :
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) =
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G v - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) := by
        rw [sumFin_swap]
        apply sumFin_congr; intro v hv
        apply sumFin_congr; intro u hu
        rw [adjInt_symm G hu hv]
        have hc_sym : commonNbrs G v u = commonNbrs G u v := by
          dsimp only [commonNbrs]; apply sumFin_congr; intro w _; rw [Int.mul_comm]
        have hsq_sym : (x v - x u) * (x v - x u) = (x u - x v) * (x u - x v) := by
          have : x v - x u = -(x u - x v) := (Int.neg_sub (x u) (x v)).symm
          rw [this, Int.neg_mul_neg]
        rw [hc_sym, hsq_sym]
      have hcomb :
          2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * commonNbrs G u v * ((x u - x v) * (x u - x v)))) +
          2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) +
          2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) =
          2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u + deg G v - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) := by
        have hstep_sym :
            2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * commonNbrs G u v * ((x u - x v) * (x u - x v)))) +
            2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) +
            2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) =
            2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * commonNbrs G u v * ((x u - x v) * (x u - x v)))) +
            2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) +
            2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G v - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) :=
          congrArg (fun z =>
            (2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * commonNbrs G u v * ((x u - x v) * (x u - x v)))) +
             2 * sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u - commonNbrs G u v) * ((x u - x v) * (x u - x v))))) +
            2 * z) hsym_deg
        rw [hstep_sym, ← Int.mul_add, ← Int.mul_add]
        apply congrArg (fun z => 2 * z)
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro u _
        rw [← sumFin_add, ← sumFin_add]
        apply sumFin_congr; intro v _
        rw [← Int.add_mul, ← Int.add_mul, ← Int.mul_add, ← Int.mul_add]
        have halg : commonNbrs G u v + (deg G u - commonNbrs G u v) + (deg G v - commonNbrs G u v) =
            deg G u + deg G v - commonNbrs G u v := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
          rw [Int.add_comm (deg G u) (-commonNbrs G u v), ← Int.add_assoc (commonNbrs G u v) (-commonNbrs G u v)]
          rw [Int.add_right_neg, Int.zero_add, Int.add_assoc]
        rw [halg]
      have hT_le :
          sumFin n (fun u => sumFin n (fun v => adjInt G u v * (deg G u + deg G v - commonNbrs G u v) * ((x u - x v) * (x u - x v)))) ≤
          T * quadFormL2 G x := by
        dsimp only [quadFormL2]
        rw [← sumFin_mul_left]
        apply sumFin_le; intro u hu
        rw [← sumFin_mul_left]
        apply sumFin_le; intro v hv
        dsimp only [adjInt]
        cases hadj : G.adj u v with
        | false =>
          rw [Int.zero_mul, Int.zero_mul, Int.mul_zero]; exact Int.le_refl 0
        | true =>
          rw [Int.one_mul, Int.one_mul]
          exact Int.mul_le_mul_of_nonneg_right (hT u v hu hv hadj) (int_sq_nonneg (x u - x v))
      exact Int.le_trans hle_sum (by rw [hcomb]; exact Int.mul_le_mul_of_nonneg_left hT_le (by decide))
    exact int_le_of_mul_le_mul_left_pos (by decide) h4L2
  have hcs := cauchy_schwarz_sumFin n x (matMulL G x)
  have hq2 : quadFormL2 G x * quadFormL2 G x ≤ (2 * T * sumSq n x) * quadFormL2 G x := by
    rw [quadFormL2_eq_two_xLx G x]
    have h4cs : (2 * sumFin n (fun u => x u * matMulL G x u)) * (2 * sumFin n (fun u => x u * matMulL G x u)) ≤
        (2 * sumSq n x) * (2 * sumFin n (fun u => matMulL G x u * matMulL G x u)) := by
      rw [int_mul4 2 _ 2 _, int_mul4 2 (sumSq n x) 2 _]
      exact Int.mul_le_mul_of_nonneg_left hcs (by decide)
    have hstep :
        (2 * sumSq n x) * (2 * sumFin n (fun u => matMulL G x u * matMulL G x u)) ≤
        (2 * sumSq n x) * (T * (2 * sumFin n (fun u => x u * matMulL G x u))) := by
      rw [← quadFormL2_eq_two_xLx G x]
      exact Int.mul_le_mul_of_nonneg_left hL2_le (Int.mul_nonneg (by decide) (sumSq_nonneg n x))
    have hrhs :
        (2 * sumSq n x) * (T * (2 * sumFin n (fun u => x u * matMulL G x u))) =
        (2 * T * sumSq n x) * (2 * sumFin n (fun u => x u * matMulL G x u)) := by
      rw [← Int.mul_assoc (2 * sumSq n x) T, Int.mul_assoc 2 (sumSq n x) T, Int.mul_comm (sumSq n x) T, ← Int.mul_assoc 2 T (sumSq n x)]
    rw [hrhs] at hstep
    exact Int.le_trans h4cs hstep
  cases h0 : decide (quadFormL2 G x = 0) with
  | true =>
    rw [of_decide_eq_true h0]
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) hT0) (sumSq_nonneg n x)
  | false =>
    have hpos : 0 < quadFormL2 G x := int_pos_of_nonneg_of_ne (quadFormL2_nonneg G x) (of_decide_eq_false h0)
    exact int_le_of_mul_le_mul_right_pos hpos hq2

-- Universal identity: d_u + d_v - |N(u) ∩ N(v)| = |N(u) ∪ N(v)| <= n AND <= 2 * Delta!
theorem triLap_le_n_and_twoDelta_universal {n : Nat} (G : SimpleGraph n)
    (Delta : Int) (hD : ∀ u, u < n → deg G u ≤ Delta) (u v : Nat) (hu : u < n) (hv : v < n) :
    deg G u + deg G v - commonNbrs G u v ≤ Int.ofNat n ∧
    deg G u + deg G v - commonNbrs G u v ≤ 2 * Delta := by
  refine ⟨?_, ?_⟩
  · dsimp only [deg, commonNbrs]
    rw [← sumFin_add, ← sumFin_sub]
    have h1 : sumFin n (fun w => adjInt G u w + adjInt G v w - adjInt G u w * adjInt G v w) ≤
        sumFin n (fun _ => 1) := by
      apply sumFin_le; intro w _
      dsimp only [adjInt]
      cases G.adj u w with
      | true => cases G.adj v w with | true => decide | false => decide
      | false => cases G.adj v w with | true => decide | false => decide
    rw [sumFin_const, Int.mul_one] at h1
    exact h1
  · have hc0 : 0 ≤ commonNbrs G u v :=
      sumFin_nonneg n _ (fun w _ => Int.mul_nonneg (adjInt_nonneg G u w) (adjInt_nonneg G v w))
    have hsub : deg G u + deg G v - commonNbrs G u v ≤ deg G u + deg G v := by
      rw [Int.sub_eq_add_neg]
      have hneg : -commonNbrs G u v ≤ 0 := Int.neg_nonpos_of_nonneg hc0
      have hadd := Int.add_le_add_left hneg (deg G u + deg G v)
      rw [Int.add_zero] at hadd; exact hadd
    rw [int_two_mul_eq_add Delta]
    exact Int.le_trans hsub (Int.add_le_add (hD u hu) (hD v hv))

theorem decompiled_44c_sound_and_dominates_universal {n : Nat} (G : SimpleGraph n)
    (hconn : ∀ u, u < n → 1 ≤ deg G u)
    (Delta Emax Mceil Tmax : Int)
    (hT0 : 0 ≤ Tmax)
    (hM : ∀ u, u < n → deg G u * deg G u + sVec G u ≤ Mceil * deg G u)
    (hT : ∀ u v, u < n → v < n → G.adj u v = true → deg G u + deg G v - commonNbrs G u v ≤ Tmax)
    (hTn : Tmax ≤ Int.ofNat n)
    (hTD : Tmax ≤ 2 * Delta)
    (x : Nat → Int) :
    quadFormL2 G x ≤
      2 * decompiledTarget44c (Int.ofNat n) (2 * Delta) Emax Mceil Tmax * sumSq n x ∧
    decompiledTarget44c (Int.ofNat n) (2 * Delta) Emax Mceil Tmax ≤
      minInt (Int.ofNat n) (2 * Delta) := by
  rw [decompiledTarget44c_eq_min]
  refine ⟨?_, ?_⟩
  · cases hd : decide (Mceil ≤ Tmax) with
    | true =>
      dsimp only [minInt]; rw [hd]
      exact rayleigh_laplacian_le_merris_universal G hconn Mceil hM x
    | false =>
      dsimp only [minInt]; rw [hd]
      exact rayleigh_laplacian_le_das_trilap_universal G Tmax hT0 hT x
  · exact le_minInt (Int.le_trans (minInt_le_right Mceil Tmax) hTn)
      (Int.le_trans (minInt_le_right Mceil Tmax) hTD)

-- ============================================================================
-- 7. CONCRETE STRICT-IMPROVEMENT WITNESS GRAPHS & GUARD-NECESSITY COUNTEREXAMPLE
-- ============================================================================

-- Double star S(3, 3) on n = 8 vertices: hubs 0--1, leaves {2,3,4} on 0, {5,6,7} on 1.
-- Adjacency invariants: twoM=14, n-1=7, Delta^2=16 -> HongPerron = min(7, 16) = 7; S_max = 7; Q_max = 6 < 7!
-- Laplacian invariants: n=8, 2*Delta=8, min(n, 2*Delta)=8, tri_lap=8, merris_ceil=6 -> min(6, 8) = 6 < 8!
def adjDoubleStar8 (u v : Nat) : Bool :=
  (Nat.beq u 0 && (Nat.beq v 1 || Nat.beq v 2 || Nat.beq v 3 || Nat.beq v 4)) ||
  (Nat.beq u 1 && (Nat.beq v 0 || Nat.beq v 5 || Nat.beq v 6 || Nat.beq v 7)) ||
  ((Nat.beq u 2 || Nat.beq u 3 || Nat.beq u 4) && Nat.beq v 0) ||
  ((Nat.beq u 5 || Nat.beq u 6 || Nat.beq u 7) && Nat.beq v 1)

def graphDoubleStar8 : SimpleGraph 8 where
  adj := adjDoubleStar8
  symm := by
    intro u v hu hv
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  irrefl := by
    intro u hu
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem witness_44a_strict_improvement :
    twoM graphDoubleStar8 = 14 ∧
    (∀ u, u < 8 → matMulA2 graphDoubleStar8 (sVec graphDoubleStar8) u ≤ 6 * sVec graphDoubleStar8 u) ∧
    decompiledTarget44a 14 7 16 16 7 7 6 7 < minInt (14 - 7) 16 := by
  refine ⟨rfl, ?_, by decide⟩
  intro u hu
  match u, hu with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

theorem witness_44c_strict_improvement :
    (∀ u, u < 8 → deg graphDoubleStar8 u * deg graphDoubleStar8 u + sVec graphDoubleStar8 u ≤
      6 * deg graphDoubleStar8 u) ∧
    decompiledTarget44c 8 8 8 6 8 < minInt 8 8 := by
  refine ⟨?_, by decide⟩
  intro u hu
  match u, hu with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide

-- Complete bipartite K_{2,3} on n = 5 vertices: left {0,1}, right {2,3,4}.
-- Triangle-free! m = 6, twoM = 12, n-1 = 4, Hong = 8, Delta^2 = 9 -> HongPerron = 8;
-- decompiledTarget44b = min(m=6, P_max=6) = 6 < 8 = HongPerron!
def adjK23 (u v : Nat) : Bool :=
  ((Nat.beq u 0 || Nat.beq u 1) && (Nat.beq v 2 || Nat.beq v 3 || Nat.beq v 4)) ||
  ((Nat.beq u 2 || Nat.beq u 3 || Nat.beq u 4) && (Nat.beq v 0 || Nat.beq v 1))

def graphK23 : SimpleGraph 5 where
  adj := adjK23
  symm := by
    intro u v hu hv
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl
  irrefl := by
    intro u hu
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem witness_44b_strict_improvement :
    twoM graphK23 = 12 ∧
    TriangleFree graphK23 ∧
    decompiledTarget44b 6 8 6 9 < minInt 8 9 := by
  refine ⟨rfl, ?_, by decide⟩
  intro u v w hu hv hw huv hvw
  match u, hu with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      match w, hw with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
        first | exact Bool.noConfusion huv | exact Bool.noConfusion hvw | rfl

-- Triangle K_3 counterexample proving TriangleFree guard is strictly necessary for Target 4.4b:
-- m = 3, P_max = 4 -> decompiledTarget44b = 3, but for x = (1,1,1): (x^T A x)^2 = 36 > 27 = 3 * ||x||^4!
def adjK3 (u v : Nat) : Bool :=
  !Nat.beq u v

def graphK3 : SimpleGraph 3 where
  adj := adjK3
  symm := by
    intro u v hu hv
    match u, hu with
    | 0, _ | 1, _ | 2, _ =>
      match v, hv with
      | 0, _ | 1, _ | 2, _ => rfl
  irrefl := by
    intro u hu
    match u, hu with
    | 0, _ | 1, _ | 2, _ => rfl

theorem witness_44b_trifree_guard_necessary :
    twoM graphK3 = 6 ∧
    decompiledTarget44b 3 4 4 4 * (sumSq 3 (fun _ => 1) * sumSq 3 (fun _ => 1)) <
    quadFormA graphK3 (fun _ => 1) * quadFormA graphK3 (fun _ => 1) := by
  exact ⟨rfl, by decide⟩

end NeuralDecompileCert.TropicalMicroscope
