/-
  TropicalV22Phase3Cert.lean — Standalone Pure-Init Lean 4.37.0 Target 4.4h:
  Universal Fractional Clique-Deflated Normalized-Laplacian Upper Bound &
  Constructive Degree-Weighted Hoffman Independence / Chromatic Lower Bound Theorem.

  ZERO Mathlib, ZERO Classical.choice, ZERO Quot.sound, ZERO sorryAx, ZERO native_decide.
  Proves for ARBITRARY graph order `n : Nat`, ARBITRARY simple undirected graph `A : Nat → Nat → Nat`
  (regular OR irregular), ARBITRARY fractional clique packing `(dScale, cliques, rem)`,
  ARBITRARY positive walk vector `v : Nat → Nat`, and ARBITRARY `x : Nat → Int`:
    1. Generalized D-Weighted Collatz-Wielandt Upper Bound (`norm_cw_quad_upper_sound`):
       `∀ i < n, q * (M v)_i ≤ p * d_i * v_i` ⇒ `q * (y^T M y) ≤ p * (y^T D y)`.
    2. Target 4.4h Master Normalized-Laplacian Upper Bound (`norm_laplacian_cw_cliqueDeflated_upper`):
       `q * dScale * (2 * x^T L(G) x) ≤ 2 * p * (x^T D x)`, i.e. `mu_max(L_norm(G)) ≤ p / (q * dScale)`.
    3. Universal Non-Empty Floor (`norm_laplacian_bound_ge_one`):
       Any graph with `vol(V) > 0` satisfies `q ≤ p` (i.e. `mu_max(L_norm(G)) ≥ 1`).
    4. Exact Integer Independent-Set Rayleigh Identities (`indep_rayleigh_lap_eq`, `indep_rayleigh_deg_eq`)
       and Universal Degree-Weighted Hoffman Independence Ratio Theorem (`hoffman_indep_vol_bound`):
       For EVERY independent set `S` of volume `W_S`, `p * W_S ≤ (p - q) * W`.
    5. Universal Normalized-Laplacian Chromatic Lower Bound (`hoffman_chromatic_lower_bound`):
       For EVERY proper `c`-coloring of `G` (`vol(V) > 0`), `p ≤ c * (p - q)`, i.e. `χ(G) ≥ ⌈p / (p - q)⌉`.
    6. Spectral Non-Bipartiteness Corollary (`spectral_non_bipartite_of_lt_two`):
       `p < 2 * q` ⇒ `G` has NO proper 2-coloring (`χ(G) ≥ 3`).
    7. Concrete kernel-checked exactness witnesses (`[]` zero axioms):
       - `K_4` exactness: `mu_max(L_norm(K_4)) ≤ 4/3` & `χ(K_4) ≥ 4` (universal bound `2` gives only `χ ≥ 2`).
       - `K_5` exactness: `mu_max(L_norm(K_5)) ≤ 5/4` & `χ(K_5) ≥ 5`.
       - `K_4_plus_leaf_n5` irregular graph: fractional clique deflation certifies `mu_max(L_norm) ≤ 17/10 < 2`
         ⇒ `χ ≥ 3` (and `4 * W_S ≤ ...` strictly beats trivial `2`).
       - `Two_K4_bridge_n8` irregular graph: clique deflation certifies `mu_max(L_norm) ≤ 7/5 < 3/2`
         ⇒ `χ ≥ 4` purely spectrally!
-/

namespace NeuralDecompileCert.TropicalMicroscopeV22H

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
private theorem int_ofNat_lt_ofNat {a b : Nat} (h : a < b) : Int.ofNat a < Int.ofNat b := Int.ofNat_lt.mpr h

private theorem int_two_mul (x : Int) : 2 * x = x + x := by
  change (1 + 1) * x = x + x
  rw [Int.add_mul, Int.one_mul]

private theorem int_add_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc a b (c + d), ← Int.add_assoc b c d, Int.add_comm b c,
      Int.add_assoc c b d, ← Int.add_assoc a c (b + d)]

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact int_ofNat_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact int_ofNat_nonneg ((n + 1) * (n + 1))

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

private theorem sumNat_add : ∀ (n : Nat) (f g : Nat → Nat),
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      change sumNat n (fun k => f k + g k) + (f n + g n) = (sumNat n f + f n) + (sumNat n g + g n)
      rw [sumNat_add n f g]
      rw [Nat.add_assoc (sumNat n f) (sumNat n g) (f n + g n)]
      rw [← Nat.add_assoc (sumNat n g) (f n) (g n), Nat.add_comm (sumNat n g) (f n)]
      rw [Nat.add_assoc (f n) (sumNat n g) (g n), ← Nat.add_assoc (sumNat n f) (f n) (sumNat n g + g n)]

private theorem sumNat_zero (n : Nat) : sumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumNat k (fun _ => 0) + 0 = 0
    rw [ih, Nat.add_zero]

theorem sumNat_const (c : Nat) : ∀ (n : Nat), sumNat n (fun _ => c) = n * c
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by
      change sumNat n (fun _ => c) + c = (n + 1) * c
      rw [sumNat_const c n, Nat.add_mul, Nat.one_mul]

private theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) = sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumNat_zero n).symm
  | succ k ih =>
    change sumNat k (fun i => sumNat n (fun j => f i j)) + sumNat n (fun j => f k j) =
      sumNat n (fun j => sumNat k (fun i => f i j) + f k j)
    rw [ih, ← sumNat_add]

theorem sumNat_single_beq (c : Nat) (val : Nat) (x : Nat) (hxc : x < c) :
    sumNat c (fun a => match Nat.beq x a with | true => val | false => 0) = val := by
  induction c with
  | zero => exact False.elim (Nat.not_lt_zero x hxc)
  | succ k ih =>
    change sumNat k (fun a => match Nat.beq x a with | true => val | false => 0) +
      (match Nat.beq x k with | true => val | false => 0) = val
    cases hxk : Nat.beq x k with
    | true =>
      have heq : x = k := Nat.eq_of_beq_eq_true hxk
      have hzero : sumNat k (fun a => match Nat.beq x a with | true => val | false => 0) = 0 := by
        rw [sumNat_congr k _ (fun _ => 0) (fun a ha => by
          have hne : Nat.beq x a = false := by
            cases hba : Nat.beq x a with
            | false => rfl
            | true =>
              have hxa : x = a := Nat.eq_of_beq_eq_true hba
              rw [heq] at hxa
              rw [← hxa] at ha
              exact False.elim (Nat.lt_irrefl k ha)
          rw [hne])]
        exact sumNat_zero k
      rw [hzero, Nat.zero_add]
    | false =>
      have hne : x ≠ k := fun h => by
        rw [h, Nat.beq_refl] at hxk
        exact Bool.noConfusion hxk
      have hlt : x < k := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hxc) with
        | inl h => exact h
        | inr h => exact False.elim (hne h)
      rw [ih hlt, Nat.add_zero]

theorem sumNat_pos_exists : ∀ (n : Nat) (f : Nat → Nat),
    0 < sumNat n f → ∃ k, k < n ∧ 0 < f k
  | 0, _, h => False.elim (Nat.lt_irrefl 0 h)
  | n + 1, f, h => by
      change 0 < sumNat n f + f n at h
      cases hf : f n with
      | zero =>
        rw [hf, Nat.add_zero] at h
        match sumNat_pos_exists n f h with
        | ⟨k, hk, hpos⟩ => exact ⟨k, Nat.lt_succ_of_lt hk, hpos⟩
      | succ m =>
        exact ⟨n, Nat.lt_succ_self n, by rw [hf]; exact Nat.zero_lt_succ m⟩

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

private theorem sumInt_mul_right (c : Int) (n : Nat) (f : Nat → Int) :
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
    rw [ih, ← sumInt_add]

private theorem sumInt_ofNat (n : Nat) (f : Nat → Nat) :
    Int.ofNat (sumNat n f) = sumInt n (fun k => Int.ofNat (f k)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Int.ofNat (sumNat k f + f k) = sumInt k (fun i => Int.ofNat (f i)) + Int.ofNat (f k)
    rw [int_ofNat_add, ih]

private theorem sumInt_single_ite (n : Nat) (idx : Nat) (val : Int) (hidx : idx < n) :
    sumInt n (fun j => if idx = j then val else 0) = val := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero idx hidx)
  | succ k ih =>
    change sumInt k (fun j => if idx = j then val else 0) + (if idx = k then val else 0) = val
    if heq : idx = k then
      rw [my_ite_pos heq]
      have hzero : sumInt k (fun j => if idx = j then val else 0) = 0 := by
        rw [sumInt_congr k _ (fun _ => 0) (fun j hj => by
          have hne : idx ≠ j := fun h => by
            rw [heq] at h
            rw [← h] at hj
            exact Nat.lt_irrefl k hj
          exact my_ite_neg hne)]
        exact sumInt_zero k
      rw [hzero, Int.zero_add]
    else
      rw [my_ite_neg heq, Int.add_zero]
      have hlt : idx < k := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with
        | inl h => exact h
        | inr h => exact False.elim (heq h)
      exact ih hlt

private theorem prodNat_pos : ∀ (n : Nat) (v : Nat → Nat),
    (∀ i, i < n → 0 < v i) → 0 < prodNat n v
  | 0, _, _ => Nat.zero_lt_one
  | n + 1, v, h =>
      Nat.mul_pos (prodNat_pos n v (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

private theorem prodExcept1_mul (v : Nat → Nat) (i : Nat) :
    ∀ (n : Nat), i < n → prodExcept1 n v i * v i = prodNat n v
  | 0, h => False.elim (Nat.not_lt_zero i h)
  | n + 1, h => by
      change (prodExcept1 n v i * (if n = i then 1 else v n)) * v i = prodNat n v * v n
      if hni : n = i then
        rw [my_ite_pos hni, Nat.mul_one, hni]
        have heq : prodExcept1 i v i = prodNat i v := by
          clear h hni
          induction i with
          | zero => rfl
          | succ k _ =>
            have aux : ∀ m, m ≤ k + 1 → prodExcept1 m v (k + 1) = prodNat m v := by
              intro m hm
              induction m with
              | zero => rfl
              | succ r ihr =>
                change prodExcept1 r v (k + 1) * (if r = k + 1 then 1 else v r) = prodNat r v * v r
                have hne : r ≠ k + 1 := Nat.ne_of_lt (Nat.lt_of_succ_le hm)
                rw [my_ite_neg hne, ihr (Nat.le_of_succ_le hm)]
            exact aux (k + 1) (Nat.le_refl (k + 1))
        rw [heq]
      else
        rw [my_ite_neg hni]
        have hlt : i < n := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
          | inl hl => exact hl
          | inr he => exact False.elim (hni he.symm)
        rw [Nat.mul_right_comm, prodExcept1_mul v i n hlt]

private theorem prodExcept2_mul_right (v : Nat → Nat) (i j : Nat) (hij : i ≠ j) :
    ∀ (n : Nat), i < n → j < n → prodExcept2 n v i j * v j = prodExcept1 n v i
  | 0, hi, _ => False.elim (Nat.not_lt_zero i hi)
  | n + 1, hi, hj => by
      change (prodExcept2 n v i j * (if n = i ∨ n = j then 1 else v n)) * v j =
        prodExcept1 n v i * (if n = i then 1 else v n)
      if hnj : n = j then
        have hni : n ≠ i := fun h => hij (h.symm.trans hnj)
        rw [my_ite_pos (Or.inr hnj), my_ite_neg hni, Nat.mul_one, hnj]
        have aux : ∀ m, m ≤ j → prodExcept2 m v i j = prodExcept1 m v i := by
          intro m hm
          induction m with
          | zero => rfl
          | succ r ihr =>
            change prodExcept2 r v i j * (if r = i ∨ r = j then 1 else v r) =
              prodExcept1 r v i * (if r = i then 1 else v r)
            have hrj : r ≠ j := Nat.ne_of_lt (Nat.lt_of_succ_le hm)
            rw [ihr (Nat.le_of_succ_le hm)]
            if hri : r = i then
              rw [my_ite_pos (Or.inl hri), my_ite_pos hri]
            else
              have hnot : ¬ (r = i ∨ r = j) := fun h => h.elim hri hrj
              rw [my_ite_neg hnot, my_ite_neg hri]
        rw [aux j (Nat.le_refl j)]
      else
        have hltj : j < n := by
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
          | inl hl => exact hl
          | inr he => exact False.elim (hnj he.symm)
        if hni : n = i then
          rw [my_ite_pos (Or.inl hni), my_ite_pos hni, Nat.mul_one, Nat.mul_one, hni]
          have aux2 : ∀ m, j < m → m ≤ i → prodExcept2 m v i j * v j = prodExcept1 m v i := by
            intro m hjm hmi
            induction m with
            | zero => exact False.elim (Nat.not_lt_zero j hjm)
            | succ r ihr =>
              change (prodExcept2 r v i j * (if r = i ∨ r = j then 1 else v r)) * v j =
                prodExcept1 r v i * (if r = i then 1 else v r)
              have hri : r ≠ i := Nat.ne_of_lt (Nat.lt_of_succ_le hmi)
              rw [my_ite_neg hri]
              if hrj : r = j then
                rw [my_ite_pos (Or.inr hrj), Nat.mul_one, hrj]
                have aux3 : ∀ t, t ≤ j → prodExcept2 t v i j = prodExcept1 t v i := by
                  intro t ht
                  induction t with
                  | zero => rfl
                  | succ s ihs =>
                    change prodExcept2 s v i j * (if s = i ∨ s = j then 1 else v s) =
                      prodExcept1 s v i * (if s = i then 1 else v s)
                    have hsj : s ≠ j := Nat.ne_of_lt (Nat.lt_of_succ_le ht)
                    have hsi : s ≠ i := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le ht) (Nat.le_trans (Nat.le_of_lt hjm) hmi))
                    have hnot : ¬ (s = i ∨ s = j) := fun h => h.elim hsi hsj
                    rw [my_ite_neg hnot, my_ite_neg hsi, ihs (Nat.le_of_succ_le ht)]
                rw [aux3 j (Nat.le_refl j)]
              else
                have hnot : ¬ (r = i ∨ r = j) := fun h => h.elim hri hrj
                rw [my_ite_neg hnot, Nat.mul_right_comm]
                have hjr : j < r := by
                  cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjm) with
                  | inl hl => exact hl
                  | inr he => exact False.elim (hrj he.symm)
                rw [ihr hjr (Nat.le_of_succ_le hmi)]
          exact aux2 i (hni ▸ hltj) (Nat.le_refl i)
        else
          have hnot : ¬ (n = i ∨ n = j) := fun h => h.elim hni hnj
          rw [my_ite_neg hnot, my_ite_neg hni, Nat.mul_right_comm]
          have hlti : i < n := by
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
            | inl hl => exact hl
            | inr he => exact False.elim (hni he.symm)
          rw [prodExcept2_mul_right v i j hij n hlti hltj]

theorem prodExcept2_comm (v : Nat → Nat) (i j : Nat) :
    ∀ (n : Nat), prodExcept2 n v i j = prodExcept2 n v j i
  | 0 => rfl
  | n + 1 => by
      change prodExcept2 n v i j * (if n = i ∨ n = j then 1 else v n) =
        prodExcept2 n v j i * (if n = j ∨ n = i then 1 else v n)
      rw [prodExcept2_comm v i j n]
      if h : n = i ∨ n = j then
        have h' : n = j ∨ n = i := h.elim Or.inr Or.inl
        rw [my_ite_pos h, my_ite_pos h']
      else
        have h' : ¬ (n = j ∨ n = i) := fun hc => h (hc.elim Or.inr Or.inl)
        rw [my_ite_neg h, my_ite_neg h']

private theorem prodExcept2_mul_both (v : Nat → Nat) (i j : Nat) (hij : i ≠ j) (n : Nat)
    (hi : i < n) (hj : j < n) :
    prodExcept2 n v i j * (v i * v j) = prodNat n v := by
  rw [Nat.mul_comm (v i) (v j), ← Nat.mul_assoc, prodExcept2_mul_right v i j hij n hi hj,
      prodExcept1_mul v i n hi]

/-! ### 3. Core Quadratic Forms & Generalized D-Weighted Collatz-Wielandt -/

def matVecNat (n : Nat) (M : Nat → Nat → Nat) (v : Nat → Nat) (i : Nat) : Nat :=
  sumNat n (fun j => M i j * v j)

def quadFormInt (n : Nat) (M : Nat → Nat → Nat) (y : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (M i j) * (y i * y j)))

def degNormSqInt (n : Nat) (d : Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => Int.ofNat (d i) * (x i * x i))

def laplacianEdgeSum (n : Nat) (A : Nat → Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (A i j) * ((x i - x j) * (x i - x j))))

def signlessEdgeSum (n : Nat) (W : Nat → Nat → Nat) (y : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (W i j) * ((y i + y j) * (y i + y j))))

theorem degNormSqInt_abs (n : Nat) (d : Nat → Nat) (x : Nat → Int) :
    degNormSqInt n d (fun i => absInt (x i)) = degNormSqInt n d x :=
  sumInt_congr n _ _ (fun i _ => by rw [absInt_sq])

theorem amgm_scaled_pair (v : Nat → Nat) (y : Nat → Int) (n i j : Nat) (hi : i < n) (hj : j < n) :
    2 * (Int.ofNat (prodNat n v) * (y i * y j)) ≤
      Int.ofNat (v j * prodExcept1 n v i) * (y i * y i) +
      Int.ofNat (v i * prodExcept1 n v j) * (y j * y j) := by
  if hij : i = j then
    rw [hij]
    have h1 : v j * prodExcept1 n v j = prodNat n v := by
      rw [Nat.mul_comm]; exact prodExcept1_mul v j n hj
    rw [h1, int_two_mul]
    exact Int.le_refl _
  else
    have hsq : (0 : Int) ≤
        Int.ofNat (prodExcept2 n v i j) *
          ((Int.ofNat (v j) * y i - Int.ofNat (v i) * y j) *
           (Int.ofNat (v j) * y i - Int.ofNat (v i) * y j)) :=
      Int.mul_nonneg (int_ofNat_nonneg _) (sq_nonneg _)
    have hexp :
        (Int.ofNat (v j) * y i - Int.ofNat (v i) * y j) *
        (Int.ofNat (v j) * y i - Int.ofNat (v i) * y j) +
        2 * ((Int.ofNat (v j) * y i) * (Int.ofNat (v i) * y j)) =
        (Int.ofNat (v j) * y i) * (Int.ofNat (v j) * y i) +
        (Int.ofNat (v i) * y j) * (Int.ofNat (v i) * y j) :=
      sq_sub_add_two_mul (Int.ofNat (v j) * y i) (Int.ofNat (v i) * y j)
    have hmid : 2 * ((Int.ofNat (v j) * y i) * (Int.ofNat (v i) * y j)) ≤
        (Int.ofNat (v j) * y i) * (Int.ofNat (v j) * y i) +
        (Int.ofNat (v i) * y j) * (Int.ofNat (v i) * y j) := by
      rw [← hexp]
      have hs0 := sq_nonneg (Int.ofNat (v j) * y i - Int.ofNat (v i) * y j)
      have hadd := Int.add_le_add_right hs0 (2 * ((Int.ofNat (v j) * y i) * (Int.ofNat (v i) * y j)))
      rw [Int.zero_add] at hadd
      exact hadd
    have hmul := Int.mul_le_mul_of_nonneg_left hmid (int_ofNat_nonneg (prodExcept2 n v i j))
    have hlhs : Int.ofNat (prodExcept2 n v i j) *
        (2 * ((Int.ofNat (v j) * y i) * (Int.ofNat (v i) * y j))) =
        2 * (Int.ofNat (prodNat n v) * (y i * y j)) := by
      have hp : prodExcept2 n v i j * (v i * v j) = prodNat n v :=
        prodExcept2_mul_both v i j hij n hi hj
      have hinner : (Int.ofNat (v j) * y i) * (Int.ofNat (v i) * y j) =
          (Int.ofNat (v i) * Int.ofNat (v j)) * (y i * y j) := by
        rw [Int.mul_assoc (Int.ofNat (v j)), Int.mul_left_comm (y i) (Int.ofNat (v i)) (y j),
            ← Int.mul_assoc (Int.ofNat (v j)), Int.mul_comm (Int.ofNat (v j)) (Int.ofNat (v i))]
      rw [hinner, Int.mul_left_comm (Int.ofNat (prodExcept2 n v i j)) 2,
          ← Int.mul_assoc (Int.ofNat (prodExcept2 n v i j)), ← int_ofNat_mul (v i) (v j),
          ← int_ofNat_mul (prodExcept2 n v i j) (v i * v j), hp]
    have hrhs : Int.ofNat (prodExcept2 n v i j) *
        ((Int.ofNat (v j) * y i) * (Int.ofNat (v j) * y i) +
         (Int.ofNat (v i) * y j) * (Int.ofNat (v i) * y j)) =
        Int.ofNat (v j * prodExcept1 n v i) * (y i * y i) +
        Int.ofNat (v i * prodExcept1 n v j) * (y j * y j) := by
      rw [Int.mul_add]
      have ht1 : Int.ofNat (prodExcept2 n v i j) *
          ((Int.ofNat (v j) * y i) * (Int.ofNat (v j) * y i)) =
          Int.ofNat (v j * prodExcept1 n v i) * (y i * y i) := by
        have hsq1 : (Int.ofNat (v j) * y i) * (Int.ofNat (v j) * y i) =
            (Int.ofNat (v j) * Int.ofNat (v j)) * (y i * y i) := by
          rw [Int.mul_assoc (Int.ofNat (v j)), Int.mul_left_comm (y i) (Int.ofNat (v j)) (y i),
              ← Int.mul_assoc]
        have hp1 : prodExcept2 n v i j * (v j * v j) = v j * prodExcept1 n v i := by
          rw [← Nat.mul_assoc, prodExcept2_mul_right v i j hij n hi hj, Nat.mul_comm]
        rw [hsq1, ← Int.mul_assoc, ← int_ofNat_mul (v j) (v j), ← int_ofNat_mul, hp1]
      have ht2 : Int.ofNat (prodExcept2 n v i j) *
          ((Int.ofNat (v i) * y j) * (Int.ofNat (v i) * y j)) =
          Int.ofNat (v i * prodExcept1 n v j) * (y j * y j) := by
        have hsq2 : (Int.ofNat (v i) * y j) * (Int.ofNat (v i) * y j) =
            (Int.ofNat (v i) * Int.ofNat (v i)) * (y j * y j) := by
          rw [Int.mul_assoc (Int.ofNat (v i)), Int.mul_left_comm (y j) (Int.ofNat (v i)) (y j),
              ← Int.mul_assoc]
        have hji : j ≠ i := fun h => hij h.symm
        have hp2 : prodExcept2 n v i j * (v i * v i) = v i * prodExcept1 n v j := by
          rw [prodExcept2_comm v i j n, ← Nat.mul_assoc, prodExcept2_mul_right v j i hji n hj hi, Nat.mul_comm]
        rw [hsq2, ← Int.mul_assoc, ← int_ofNat_mul (v i) (v i), ← int_ofNat_mul, hp2]
      rw [ht1, ht2]
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- Generalized D-Weighted Collatz-Wielandt Upper Bound (Arbitrary `n`, Arbitrary Nonneg Symmetric `M`,
    Arbitrary Weights `d : Nat → Nat`):
    If `v_i > 0` and `q * (M v)_i ≤ p * d_i * v_i` for all `i < n`, then
    `q * (y^T M y) ≤ p * (y^T D y)` for EVERY `y : Nat → Int`. -/
theorem norm_cw_quad_upper_sound (n : Nat) (M : Nat → Nat → Nat) (d v : Nat → Nat) (p q : Nat)
    (hMsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hvpos : ∀ i, i < n → 0 < v i)
    (hbound : ∀ i, i < n → q * matVecNat n M v i ≤ p * (d i * v i))
    (y : Nat → Int) :
    Int.ofNat q * quadFormInt n M y ≤ Int.ofNat p * degNormSqInt n d y := by
  have hPpos : (0 : Int) < 2 * Int.ofNat (prodNat n v) :=
    Int.mul_pos (by decide : (0 : Int) < 2) (int_ofNat_lt_ofNat (prodNat_pos n v hvpos))
  -- Step 1: 2 * P * (y^T M y) <= 2 * sum_i ((M v)_i * P_i) * y_i^2
  have hstep1 : 2 * (Int.ofNat (prodNat n v) * quadFormInt n M y) ≤
      2 * sumInt n (fun i => Int.ofNat (matVecNat n M v i * prodExcept1 n v i) * (y i * y i)) := by
    have hinner :
        sumInt n (fun i => sumInt n (fun j =>
          Int.ofNat (M i j) * (2 * (Int.ofNat (prodNat n v) * (y i * y j))))) ≤
        sumInt n (fun i => sumInt n (fun j =>
          Int.ofNat (M i j) * (Int.ofNat (v j * prodExcept1 n v i) * (y i * y i) +
                               Int.ofNat (v i * prodExcept1 n v j) * (y j * y j)))) :=
      sumInt_le n _ _ (fun i hi => sumInt_le n _ _ (fun j hj =>
        Int.mul_le_mul_of_nonneg_left (amgm_scaled_pair v y n i j hi hj) (int_ofNat_nonneg (M i j))))
    have hlhs_eq :
        sumInt n (fun i => sumInt n (fun j =>
          Int.ofNat (M i j) * (2 * (Int.ofNat (prodNat n v) * (y i * y j))))) =
        2 * (Int.ofNat (prodNat n v) * quadFormInt n M y) := by
      dsimp only [quadFormInt]
      rw [sumInt_mul_left (Int.ofNat (prodNat n v)), sumInt_mul_left 2]
      apply sumInt_congr n; intro i _
      rw [sumInt_mul_left (Int.ofNat (prodNat n v)), sumInt_mul_left 2]
      apply sumInt_congr n; intro j _
      rw [Int.mul_left_comm (Int.ofNat (M i j)) 2,
          Int.mul_left_comm (Int.ofNat (M i j)) (Int.ofNat (prodNat n v))]
    have hrhs_eq :
        sumInt n (fun i => sumInt n (fun j =>
          Int.ofNat (M i j) * (Int.ofNat (v j * prodExcept1 n v i) * (y i * y i) +
                               Int.ofNat (v i * prodExcept1 n v j) * (y j * y j)))) =
        2 * sumInt n (fun i => Int.ofNat (matVecNat n M v i * prodExcept1 n v i) * (y i * y i)) := by
      have hsp :
          sumInt n (fun i => sumInt n (fun j =>
            Int.ofNat (M i j) * (Int.ofNat (v j * prodExcept1 n v i) * (y i * y i) +
                                 Int.ofNat (v i * prodExcept1 n v j) * (y j * y j)))) =
          sumInt n (fun i => sumInt n (fun j =>
            Int.ofNat (M i j) * (Int.ofNat (v j * prodExcept1 n v i) * (y i * y i)))) +
          sumInt n (fun i => sumInt n (fun j =>
            Int.ofNat (M i j) * (Int.ofNat (v i * prodExcept1 n v j) * (y j * y j)))) := by
        rw [← sumInt_add]
        apply sumInt_congr n; intro i _
        rw [← sumInt_add]
        apply sumInt_congr n; intro j _
        exact Int.mul_add _ _ _
      rw [hsp]
      have hfirst :
          sumInt n (fun i => sumInt n (fun j =>
            Int.ofNat (M i j) * (Int.ofNat (v j * prodExcept1 n v i) * (y i * y i)))) =
          sumInt n (fun i => Int.ofNat (matVecNat n M v i * prodExcept1 n v i) * (y i * y i)) := by
        apply sumInt_congr n; intro i _
        dsimp only [matVecNat]
        rw [int_ofNat_mul, sumInt_ofNat, Int.mul_assoc, sumInt_mul_right]
        apply sumInt_congr n; intro j _
        rw [int_ofNat_mul (M i j) (v j), int_ofNat_mul (v j) (prodExcept1 n v i),
            Int.mul_assoc, Int.mul_assoc]
      have hsecond :
          sumInt n (fun i => sumInt n (fun j =>
            Int.ofNat (M i j) * (Int.ofNat (v i * prodExcept1 n v j) * (y j * y j)))) =
          sumInt n (fun i => Int.ofNat (matVecNat n M v i * prodExcept1 n v i) * (y i * y i)) := by
        rw [sumInt_swap]
        have hsym_rew :
            sumInt n (fun j => sumInt n (fun i =>
              Int.ofNat (M i j) * (Int.ofNat (v i * prodExcept1 n v j) * (y j * y j)))) =
            sumInt n (fun j => sumInt n (fun i =>
              Int.ofNat (M j i) * (Int.ofNat (v i * prodExcept1 n v j) * (y j * y j)))) :=
          sumInt_congr n _ _ (fun j hj => sumInt_congr n _ _ (fun i hi => by rw [hMsym i j hi hj]))
        rw [hsym_rew]
        exact hfirst
      rw [hfirst, hsecond, int_two_mul]
    rw [hlhs_eq, hrhs_eq] at hinner
    exact hinner
  -- Step 2: Multiply by q and apply q * (M v)_i <= p * (d_i * v_i)
  have hstep2 :
      Int.ofNat q * (2 * sumInt n (fun i => Int.ofNat (matVecNat n M v i * prodExcept1 n v i) * (y i * y i))) ≤
      (2 * Int.ofNat (prodNat n v)) * (Int.ofNat p * degNormSqInt n d y) := by
    rw [Int.mul_left_comm (Int.ofNat q) 2, sumInt_mul_left (Int.ofNat q)]
    have hrhs2 :
        (2 * Int.ofNat (prodNat n v)) * (Int.ofNat p * degNormSqInt n d y) =
        2 * sumInt n (fun i => Int.ofNat (p * (d i * prodNat n v)) * (y i * y i)) := by
      dsimp only [degNormSqInt]
      rw [Int.mul_assoc 2 (Int.ofNat (prodNat n v)), sumInt_mul_left (Int.ofNat p),
          sumInt_mul_left (Int.ofNat (prodNat n v))]
      apply congrArg (2 * ·)
      apply sumInt_congr n; intro i _
      rw [int_ofNat_mul p (d i * prodNat n v), int_ofNat_mul (d i) (prodNat n v),
          Int.mul_left_comm (Int.ofNat (prodNat n v)) (Int.ofNat p),
          ← Int.mul_assoc (Int.ofNat (prodNat n v)) (Int.ofNat (d i)),
          Int.mul_comm (Int.ofNat (prodNat n v)) (Int.ofNat (d i)),
          Int.mul_assoc (Int.ofNat p) (Int.ofNat (d i) * Int.ofNat (prodNat n v))]
    rw [hrhs2]
    apply Int.mul_le_mul_of_nonneg_left _ (by decide : (0 : Int) ≤ 2)
    apply sumInt_le n; intro i hi
    have hbi : q * (matVecNat n M v i * prodExcept1 n v i) ≤ p * (d i * prodNat n v) := by
      have h1 := Nat.mul_le_mul_right (prodExcept1 n v i) (hbound i hi)
      rw [Nat.mul_assoc q, Nat.mul_assoc p, Nat.mul_assoc (d i), Nat.mul_comm (v i) (prodExcept1 n v i),
          prodExcept1_mul v i n hi] at h1
      exact h1
    rw [← Int.mul_assoc, ← int_ofNat_mul q (matVecNat n M v i * prodExcept1 n v i)]
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hbi) (sq_nonneg (y i))
  have hq1 := Int.mul_le_mul_of_nonneg_left hstep1 (int_ofNat_nonneg q)
  have hcomb := Int.le_trans hq1 hstep2
  have hlhs_fin :
      Int.ofNat q * (2 * (Int.ofNat (prodNat n v) * quadFormInt n M y)) =
      (2 * Int.ofNat (prodNat n v)) * (Int.ofNat q * quadFormInt n M y) := by
    rw [Int.mul_left_comm (Int.ofNat q) 2, Int.mul_left_comm (Int.ofNat q) (Int.ofNat (prodNat n v)),
        ← Int.mul_assoc 2 (Int.ofNat (prodNat n v))]
  rw [hlhs_fin] at hcomb
  exact Int.le_of_mul_le_mul_left hcomb hPpos

/-! ### 4. Clique-Packing Deflation Majorant & Target 4.4h Normalized Laplacian Master Theorem -/

def cliqueSize (n : Nat) (c : Nat → Nat) : Nat := sumNat n c

def cliqueEdgeSum (n : Nat) (c : Nat → Nat) (x : Nat → Int) : Int :=
  sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j))))

private theorem clique_edgeSum_eq_lagrange (n : Nat) (c : Nat → Nat) (x : Nat → Int) :
    cliqueEdgeSum n c x + 2 * (sumInt n (fun i => Int.ofNat (c i) * x i) * sumInt n (fun j => Int.ofNat (c j) * x j)) =
      2 * (Int.ofNat (cliqueSize n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i))) := by
  have hprod :
      sumInt n (fun i => Int.ofNat (c i) * x i) * sumInt n (fun j => Int.ofNat (c j) * x j) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x i * x j))) := by
    rw [sumInt_mul_right]
    apply sumInt_congr n; intro i _
    rw [sumInt_mul_left]
    apply sumInt_congr n; intro j _
    rw [int_ofNat_mul (c i) (c j), Int.mul_assoc (Int.ofNat (c i)),
        Int.mul_left_comm (x i) (Int.ofNat (c j)) (x j), ← Int.mul_assoc]
  have h2prod :
      2 * (sumInt n (fun i => Int.ofNat (c i) * x i) * sumInt n (fun j => Int.ofNat (c j) * x j)) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (2 * (x i * x j)))) := by
    rw [hprod, sumInt_mul_left 2]
    apply sumInt_congr n; intro i _
    rw [sumInt_mul_left 2]
    apply sumInt_congr n; intro j _
    exact Int.mul_left_comm 2 (Int.ofNat (c i * c j)) (x i * x j)
  rw [h2prod]
  dsimp only [cliqueEdgeSum]
  rw [← sumInt_add]
  have hcomb :
      sumInt n (fun i =>
        sumInt n (fun j => Int.ofNat (c i * c j) * ((x i - x j) * (x i - x j))) +
        sumInt n (fun j => Int.ofNat (c i * c j) * (2 * (x i * x j)))) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x i * x i))) +
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x j * x j))) := by
    rw [← sumInt_add]
    apply sumInt_congr n; intro i _
    rw [← sumInt_add, ← sumInt_add]
    apply sumInt_congr n; intro j _
    rw [← Int.mul_add, sq_sub_add_two_mul, Int.mul_add]
  rw [hcomb]
  have ha :
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x i * x i))) =
      Int.ofNat (cliqueSize n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i)) := by
    dsimp only [cliqueSize]
    rw [sumInt_mul_left]
    apply sumInt_congr n; intro i _
    rw [sumInt_ofNat, sumInt_mul_right]
    apply sumInt_congr n; intro j _
    rw [int_ofNat_mul (c i) (c j), Int.mul_comm (Int.ofNat (c i)) (Int.ofNat (c j)), Int.mul_assoc]
  have hb :
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (c i * c j) * (x j * x j))) =
      Int.ofNat (cliqueSize n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i)) := by
    rw [sumInt_swap]
    have hsw :
        sumInt n (fun j => sumInt n (fun i => Int.ofNat (c i * c j) * (x j * x j))) =
        sumInt n (fun j => sumInt n (fun i => Int.ofNat (c j * c i) * (x j * x j))) :=
      sumInt_congr n _ _ (fun j _ => sumInt_congr n _ _ (fun i _ => by rw [Nat.mul_comm (c i) (c j)]))
    rw [hsw]
    exact ha
  rw [ha, hb, int_two_mul]

private theorem clique_edgeSum_le_diag (n : Nat) (c : Nat → Nat) (x : Nat → Int) :
    cliqueEdgeSum n c x ≤ 2 * (Int.ofNat (cliqueSize n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i))) := by
  rw [← clique_edgeSum_eq_lagrange n c x]
  have hsq : (0 : Int) ≤ 2 * (sumInt n (fun i => Int.ofNat (c i) * x i) * sumInt n (fun j => Int.ofNat (c j) * x j)) :=
    Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (sq_nonneg _)
  have hadd := Int.add_le_add_left hsq (cliqueEdgeSum n c x)
  rw [Int.add_zero] at hadd
  exact hadd

def cliqueCov : List (Nat × (Nat → Nat)) → Nat → Nat → Nat
  | [], _, _ => 0
  | (w, c) :: rest, i, j => w * (c i * c j) + cliqueCov rest i j

def cliqueDiag (n : Nat) : List (Nat × (Nat → Nat)) → Nat → Nat
  | [], _ => 0
  | (w, c) :: rest, i => w * (cliqueSize n c * c i) + cliqueDiag n rest i

private theorem cliquePacking_edgeSum_le_diag (n : Nat) (cliques : List (Nat × (Nat → Nat))) (x : Nat → Int) :
    laplacianEdgeSum n (cliqueCov cliques) x ≤
      2 * sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i) * (x i * x i)) := by
  induction cliques with
  | nil =>
    have hl : laplacianEdgeSum n (cliqueCov []) x = 0 := by
      dsimp only [laplacianEdgeSum, cliqueCov]
      rw [sumInt_congr n _ (fun _ => 0) (fun i _ => by
        rw [sumInt_congr n _ (fun _ => 0) (fun j _ => by change (0 : Int) * _ = 0; exact Int.zero_mul _)]
        exact sumInt_zero n)]
      exact sumInt_zero n
    have hr : sumInt n (fun i => Int.ofNat (cliqueDiag n [] i) * (x i * x i)) = 0 := by
      dsimp only [cliqueDiag]
      rw [sumInt_congr n _ (fun _ => 0) (fun i _ => by change (0 : Int) * _ = 0; exact Int.zero_mul _)]
      exact sumInt_zero n
    rw [hl, hr, Int.mul_zero]
    exact Int.le_refl 0
  | cons hd rest ih =>
    cases hd with
    | mk w c =>
      have hlhs : laplacianEdgeSum n (cliqueCov ((w, c) :: rest)) x =
          Int.ofNat w * cliqueEdgeSum n c x + laplacianEdgeSum n (cliqueCov rest) x := by
        dsimp only [laplacianEdgeSum, cliqueCov, cliqueEdgeSum]
        rw [sumInt_mul_left, ← sumInt_add]
        apply sumInt_congr n; intro i _
        rw [sumInt_mul_left, ← sumInt_add]
        apply sumInt_congr n; intro j _
        rw [int_ofNat_add, Int.add_mul, int_ofNat_mul w (c i * c j), Int.mul_assoc]
      have hrhs :
          2 * sumInt n (fun i => Int.ofNat (cliqueDiag n ((w, c) :: rest) i) * (x i * x i)) =
          Int.ofNat w * (2 * (Int.ofNat (cliqueSize n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i)))) +
          2 * sumInt n (fun i => Int.ofNat (cliqueDiag n rest i) * (x i * x i)) := by
        dsimp only [cliqueDiag]
        have hterm :
            Int.ofNat w * (2 * (Int.ofNat (cliqueSize n c) * sumInt n (fun i => Int.ofNat (c i) * (x i * x i)))) =
            2 * sumInt n (fun i => Int.ofNat (w * (cliqueSize n c * c i)) * (x i * x i)) := by
          rw [Int.mul_left_comm (Int.ofNat w) 2, sumInt_mul_left (Int.ofNat (cliqueSize n c)),
              sumInt_mul_left (Int.ofNat w)]
          apply congrArg (2 * ·)
          apply sumInt_congr n; intro i _
          rw [int_ofNat_mul w (cliqueSize n c * c i), int_ofNat_mul (cliqueSize n c) (c i),
              Int.mul_assoc (Int.ofNat w), Int.mul_assoc (Int.ofNat (cliqueSize n c))]
        rw [hterm, ← Int.mul_add, ← sumInt_add]
        apply congrArg (2 * ·)
        apply sumInt_congr n; intro i _
        rw [int_ofNat_add, Int.add_mul]
      rw [hlhs, hrhs]
      exact Int.add_le_add
        (Int.mul_le_mul_of_nonneg_left (clique_edgeSum_le_diag n c x) (int_ofNat_nonneg w))
        ih

def deflatedMat (n : Nat) (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat) (i j : Nat) : Nat :=
  if i = j then cliqueDiag n cliques i + sumNat n (fun k => rem i k) else rem i j

private theorem deflatedMat_symm (n : Nat) (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat)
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

private theorem two_quadForm_deflatedMat_eq (n : Nat) (cliques : List (Nat × (Nat → Nat)))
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
    apply sumInt_congr n; intro i hi
    have hrow :
        sumInt n (fun j => Int.ofNat (if i = j then cliqueDiag n cliques i + sumNat n (fun k => rem i k) else rem i j) * (y i * y j)) =
        sumInt n (fun j =>
          (if i = j then Int.ofNat (cliqueDiag n cliques i + sumNat n (fun k => rem i k)) * (y i * y i) else 0) +
          Int.ofNat (rem i j) * (y i * y j)) := by
      apply sumInt_congr n; intro j hj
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
    apply sumInt_congr n; intro i _
    rw [int_ofNat_add, Int.add_mul]
  rw [hdiag_split, Int.add_assoc]
  apply congrArg (2 * sumInt n (fun i => Int.ofNat (cliqueDiag n cliques i) * (y i * y i)) + ·)
  have hd1 : sumInt n (fun i => Int.ofNat (sumNat n (fun j => rem i j)) * (y i * y i)) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (rem i j) * (y i * y i))) :=
    sumInt_congr n _ _ (fun i _ => by rw [sumInt_ofNat, sumInt_mul_right (y i * y i)])
  have hd2 : sumInt n (fun i => Int.ofNat (sumNat n (fun j => rem i j)) * (y i * y i)) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (rem i j) * (y j * y j))) := by
    rw [hd1, sumInt_swap]
    exact sumInt_congr n _ _ (fun i hi => sumInt_congr n _ _ (fun j hj => by rw [hrem_sym j i hj hi]))
  rw [int_two_mul (sumInt n (fun i => Int.ofNat (sumNat n (fun k => rem i k)) * (y i * y i)))]
  have h2parts :
      sumInt n (fun i => Int.ofNat (sumNat n (fun k => rem i k)) * (y i * y i)) +
      sumInt n (fun i => Int.ofNat (sumNat n (fun k => rem i k)) * (y i * y i)) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (rem i j) * (y i * y i))) +
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (rem i j) * (y j * y j))) := by
    rw [← hd1, ← hd2]
  rw [h2parts]
  dsimp only [quadFormInt, signlessEdgeSum]
  rw [sumInt_mul_left 2]
  have hq2 : sumInt n (fun i => 2 * sumInt n (fun j => Int.ofNat (rem i j) * (y i * y j))) =
      sumInt n (fun i => sumInt n (fun j => Int.ofNat (rem i j) * (2 * (y i * y j)))) :=
    sumInt_congr n _ _ (fun i _ => by
      rw [sumInt_mul_left 2]
      exact sumInt_congr n _ _ (fun j _ => Int.mul_left_comm 2 (Int.ofNat (rem i j)) (y i * y j)))
  rw [hq2, ← sumInt_add, ← sumInt_add]
  apply sumInt_congr n; intro i _
  rw [← sumInt_add, ← sumInt_add]
  apply sumInt_congr n; intro j _
  rw [← Int.mul_add, ← Int.mul_add, sq_add_expand]

private theorem laplacian_le_cliqueDeflated_quad (n : Nat) (A : Nat → Nat → Nat)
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
    apply sumInt_congr n; intro i hi
    rw [sumInt_mul_left, ← sumInt_add]
    apply sumInt_congr n; intro j hj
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
  have hrem_le : laplacianEdgeSum n rem x ≤ signlessEdgeSum n rem (fun i => absInt (x i)) :=
    sumInt_le n _ _ (fun i _ => sumInt_le n _ _ (fun j _ =>
      Int.mul_le_mul_of_nonneg_left (sq_sub_le_sq_abs_add (x i) (x j)) (int_ofNat_nonneg (rem i j))))
  exact Int.add_le_add (cliquePacking_edgeSum_le_diag n cliques x) hrem_le

/-- TARGET 4.4h MASTER NORMALIZED-LAPLACIAN THEOREM (ARBITRARY `n`, REGULAR OR IRREGULAR `A`):
    If `v_i > 0` and `q * (M_C v)_i ≤ p * (deg_i * v_i)` for all `i < n`, then for EVERY `x : Nat → Int`,
    `q * dScale * (2 * x^T L(G) x) ≤ 2 * p * (x^T D x)`, i.e. `mu_max(L_norm(G)) ≤ p / (q * dScale)`. -/
theorem norm_laplacian_cw_cliqueDeflated_upper (n : Nat) (A : Nat → Nat → Nat) (d : Nat → Nat)
    (dScale : Nat) (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat)
    (hrem_sym : ∀ i j, i < n → j < n → rem i j = rem j i)
    (hrem_diag : ∀ i, i < n → rem i i = 0)
    (hsplit : ∀ i j, i < n → j < n → i ≠ j → dScale * A i j = cliqueCov cliques i j + rem i j)
    (v : Nat → Nat) (p q : Nat)
    (hvpos : ∀ i, i < n → 0 < v i)
    (hbound : ∀ i, i < n → q * matVecNat n (deflatedMat n cliques rem) v i ≤ p * (d i * v i))
    (x : Nat → Int) :
    Int.ofNat (q * dScale) * laplacianEdgeSum n A x ≤ 2 * (Int.ofNat p * degNormSqInt n d x) := by
  have h1 := Int.mul_le_mul_of_nonneg_left
    (laplacian_le_cliqueDeflated_quad n A dScale cliques rem hrem_sym hrem_diag hsplit x)
    (int_ofNat_nonneg q)
  have hcw := norm_cw_quad_upper_sound n (deflatedMat n cliques rem) d v p q
    (deflatedMat_symm n cliques rem hrem_sym) hvpos hbound (fun i => absInt (x i))
  rw [degNormSqInt_abs] at hcw
  have h2 := Int.mul_le_mul_of_nonneg_left hcw (by decide : (0 : Int) ≤ 2)
  rw [int_ofNat_mul q dScale, Int.mul_assoc (Int.ofNat q)]
  rw [Int.mul_left_comm (Int.ofNat q) 2] at h1
  exact Int.le_trans h1 h2

/-! ### 5. Universal Degree-Weighted Hoffman Independence & Chromatic Lower Bound Theorem -/

def degNat (n : Nat) (A : Nat → Nat → Nat) (i : Nat) : Nat :=
  sumNat n (fun j => A i j)

def volNat (n : Nat) (A : Nat → Nat → Nat) : Nat :=
  sumNat n (fun i => degNat n A i)

def indVolNat (n : Nat) (A : Nat → Nat → Nat) (ind : Nat → Bool) : Nat :=
  sumNat n (fun i => match ind i with | true => degNat n A i | false => 0)

def compVolNat (n : Nat) (A : Nat → Nat → Nat) (ind : Nat → Bool) : Nat :=
  sumNat n (fun i => match ind i with | true => 0 | false => degNat n A i)

def IsIndepSet (n : Nat) (A : Nat → Nat → Nat) (ind : Nat → Bool) : Prop :=
  ∀ i j, i < n → j < n → ind i = true → ind j = true → A i j = 0

def ProperColoring (n : Nat) (A : Nat → Nat → Nat) (c : Nat) (col : Nat → Nat) : Prop :=
  (∀ i, i < n → col i < c) ∧ (∀ i j, i < n → j < n → 0 < A i j → col i ≠ col j)

def colorClass (col : Nat → Nat) (a i : Nat) : Bool :=
  Nat.beq (col i) a

def hoffmanVec (W WS : Nat) (ind : Nat → Bool) (i : Nat) : Int :=
  match ind i with
  | true => Int.ofNat W - Int.ofNat WS
  | false => -(Int.ofNat WS)

theorem indVol_add_compVol (n : Nat) (A : Nat → Nat → Nat) (ind : Nat → Bool) :
    indVolNat n A ind + compVolNat n A ind = volNat n A := by
  dsimp only [indVolNat, compVolNat, volNat]
  rw [← sumNat_add]
  apply sumNat_congr n; intro i _
  cases ind i with
  | true => exact Nat.add_zero _
  | false => exact Nat.zero_add _

theorem indVol_le_vol (n : Nat) (A : Nat → Nat → Nat) (ind : Nat → Bool) :
    indVolNat n A ind ≤ volNat n A := by
  rw [← indVol_add_compVol n A ind]
  exact Nat.le_add_right _ _

/-- Universal Floor: Any graph with at least one edge (`volNat n A > 0`) satisfies `q ≤ p`
    for any valid normalized-Laplacian upper bound `q * (2 x^T L x) ≤ 2 * p * (x^T D x)`. -/
theorem norm_laplacian_bound_ge_one (n : Nat) (A : Nat → Nat → Nat) (p q : Nat)
    (hAsym : ∀ i j, i < n → j < n → A i j = A j i)
    (hAdiag : ∀ i, i < n → A i i = 0)
    (hvol : 0 < volNat n A)
    (hbound : ∀ x : Nat → Int, Int.ofNat q * laplacianEdgeSum n A x ≤ 2 * (Int.ofNat p * degNormSqInt n (degNat n A) x)) :
    q ≤ p := by
  match sumNat_pos_exists n (degNat n A) hvol with
  | ⟨u, hu, hdu⟩ =>
    let eu : Nat → Int := fun i => if u = i then 1 else 0
    have hdeg : degNormSqInt n (degNat n A) eu = Int.ofNat (degNat n A u) := by
      dsimp only [degNormSqInt, eu]
      have hrew :
          sumInt n (fun i => Int.ofNat (degNat n A i) * ((if u = i then (1 : Int) else 0) * (if u = i then (1 : Int) else 0))) =
          sumInt n (fun i => if u = i then Int.ofNat (degNat n A u) else 0) := by
        apply sumInt_congr n; intro i _
        if hui : u = i then
          rw [my_ite_pos hui, my_ite_pos hui, hui, Int.mul_one, Int.mul_one]
        else
          rw [my_ite_neg hui, my_ite_neg hui, Int.mul_zero, Int.mul_zero]
      rw [hrew]
      exact sumInt_single_ite n u _ hu
    have hlap : laplacianEdgeSum n A eu = 2 * Int.ofNat (degNat n A u) := by
      dsimp only [laplacianEdgeSum, eu]
      have hsplit :
          sumInt n (fun i => sumInt n (fun j =>
            Int.ofNat (A i j) * (((if u = i then (1 : Int) else 0) - (if u = j then (1 : Int) else 0)) *
                                 ((if u = i then (1 : Int) else 0) - (if u = j then (1 : Int) else 0))))) =
          sumInt n (fun i => sumInt n (fun j =>
            (if u = i then Int.ofNat (A u j) else 0) + (if u = j then Int.ofNat (A i u) else 0))) := by
        apply sumInt_congr n; intro i hi
        apply sumInt_congr n; intro j hj
        if hui : u = i then
          if huj : u = j then
            rw [my_ite_pos hui, my_ite_pos huj, my_ite_pos hui, my_ite_pos huj,
                Int.sub_self, Int.zero_mul, Int.mul_zero, ← hui, ← huj, hAdiag u hu]
            rfl
          else
            rw [my_ite_pos hui, my_ite_neg huj, my_ite_pos hui, my_ite_neg huj,
                hui, Int.sub_zero, Int.mul_one, Int.mul_one, Int.add_zero]
        else
          if huj : u = j then
            rw [my_ite_neg hui, my_ite_pos huj, my_ite_neg hui, my_ite_pos huj,
                huj, Int.zero_sub, Int.neg_mul_neg, Int.mul_one, Int.mul_one, Int.zero_add]
          else
            rw [my_ite_neg hui, my_ite_neg huj, my_ite_neg hui, my_ite_neg huj,
                Int.sub_self, Int.zero_mul, Int.mul_zero, Int.add_zero]
      rw [hsplit]
      have hadd_out :
          sumInt n (fun i => sumInt n (fun j =>
            (if u = i then Int.ofNat (A u j) else 0) + (if u = j then Int.ofNat (A i u) else 0))) =
          sumInt n (fun i => sumInt n (fun j => if u = i then Int.ofNat (A u j) else 0)) +
          sumInt n (fun i => sumInt n (fun j => if u = j then Int.ofNat (A i u) else 0)) := by
        rw [← sumInt_add]
        exact sumInt_congr n _ _ (fun i _ => sumInt_add n _ _)
      rw [hadd_out]
      have h1 : sumInt n (fun i => sumInt n (fun j => if u = i then Int.ofNat (A u j) else 0)) =
          Int.ofNat (degNat n A u) := by
        have hinner :
            sumInt n (fun i => sumInt n (fun j => if u = i then Int.ofNat (A u j) else 0)) =
            sumInt n (fun i => if u = i then Int.ofNat (degNat n A u) else 0) := by
          apply sumInt_congr n; intro i _
          if hui : u = i then
            rw [my_ite_pos hui]
            have hcon := sumInt_congr n (fun j => if u = i then Int.ofNat (A u j) else 0)
              (fun j => Int.ofNat (A u j)) (fun j _ => my_ite_pos hui)
            rw [hcon, ← sumInt_ofNat]
            rfl
          else
            rw [my_ite_neg hui]
            have hcon := sumInt_congr n (fun j => if u = i then Int.ofNat (A u j) else 0)
              (fun _ => (0 : Int)) (fun j _ => my_ite_neg hui)
            rw [hcon, sumInt_zero]
        rw [hinner]
        exact sumInt_single_ite n u _ hu
      have h2 : sumInt n (fun i => sumInt n (fun j => if u = j then Int.ofNat (A i u) else 0)) =
          Int.ofNat (degNat n A u) := by
        have hinner :
            sumInt n (fun i => sumInt n (fun j => if u = j then Int.ofNat (A i u) else 0)) =
            sumInt n (fun i => Int.ofNat (A u i)) := by
          apply sumInt_congr n; intro i hi
          rw [sumInt_single_ite n u _ hu, hAsym i u hi hu]
        rw [hinner, ← sumInt_ofNat]
        rfl
      rw [h1, h2, int_two_mul]
    have hb := hbound eu
    rw [hlap, hdeg, Int.mul_left_comm (Int.ofNat q) 2, Int.mul_comm (Int.ofNat p) (Int.ofNat (degNat n A u)),
        Int.mul_comm (Int.ofNat q) (Int.ofNat (degNat n A u)),
        ← Int.mul_assoc 2, ← Int.mul_assoc 2] at hb
    have h2du_pos : (0 : Int) < 2 * Int.ofNat (degNat n A u) :=
      Int.mul_pos (by decide : (0 : Int) < 2) (int_ofNat_lt_ofNat hdu)
    exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_left hb h2du_pos)

/-- Exact Integer Laplacian Identity on `hoffmanVec` for ANY Independent Set `ind`:
    `2 * x^T L x = 2 * W_S * W^2`. -/
theorem indep_rayleigh_lap_eq (n : Nat) (A : Nat → Nat → Nat) (ind : Nat → Bool)
    (hAsym : ∀ i j, i < n → j < n → A i j = A j i)
    (hind : IsIndepSet n A ind) :
    laplacianEdgeSum n A (hoffmanVec (volNat n A) (indVolNat n A ind) ind) =
      2 * (Int.ofNat (indVolNat n A ind) * (Int.ofNat (volNat n A) * Int.ofNat (volNat n A))) := by
  let W := volNat n A
  let WS := indVolNat n A ind
  have hterm :
      laplacianEdgeSum n A (hoffmanVec W WS ind) =
      sumInt n (fun i => sumInt n (fun j =>
        (match ind i with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W) +
        (match ind j with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W))) := by
    dsimp only [laplacianEdgeSum, hoffmanVec]
    apply sumInt_congr n; intro i hi
    apply sumInt_congr n; intro j hj
    cases hci : ind i with
    | true =>
      cases hcj : ind j with
      | true =>
        rw [hind i j hi hj hci hcj]
        change (0 : Int) * _ = (0 : Int) * _ + (0 : Int) * _
        rw [Int.zero_mul, Int.zero_mul, Int.add_zero]
      | false =>
        have hdiff : (Int.ofNat W - Int.ofNat WS) - -(Int.ofNat WS) = Int.ofNat W := by
          rw [Int.sub_eq_add_neg, Int.neg_neg, Int.sub_eq_add_neg, Int.add_assoc,
              Int.add_left_neg, Int.add_zero]
        rw [hdiff, Int.zero_mul, Int.add_zero]
    | false =>
      cases hcj : ind j with
      | true =>
        have hdiff : -(Int.ofNat WS) - (Int.ofNat W - Int.ofNat WS) = -(Int.ofNat W) := by
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
              Int.add_comm (-(Int.ofNat W)) (Int.ofNat WS), ← Int.add_assoc,
              Int.add_left_neg, Int.zero_add]
        rw [hdiff, Int.neg_mul_neg, Int.zero_mul, Int.zero_add]
      | false =>
        rw [Int.sub_self, Int.zero_mul, Int.mul_zero, Int.zero_mul, Int.add_zero]
  rw [hterm]
  have hsplit :
      sumInt n (fun i => sumInt n (fun j =>
        (match ind i with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W) +
        (match ind j with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W))) =
      sumInt n (fun i => sumInt n (fun j =>
        (match ind i with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W))) +
      sumInt n (fun i => sumInt n (fun j =>
        (match ind j with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W))) := by
    rw [← sumInt_add]
    exact sumInt_congr n _ _ (fun i _ => sumInt_add n _ _)
  rw [hsplit]
  have h1 :
      sumInt n (fun i => sumInt n (fun j =>
        (match ind i with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W))) =
      Int.ofNat WS * (Int.ofNat W * Int.ofNat W) := by
    dsimp only [WS, indVolNat]
    rw [sumInt_ofNat, sumInt_mul_right]
    apply sumInt_congr n; intro i _
    cases ind i with
    | true =>
      dsimp only [degNat]
      rw [sumInt_ofNat, sumInt_mul_right]
    | false =>
      dsimp only
      change sumInt n (fun _ => (0 : Int) * (Int.ofNat W * Int.ofNat W)) = (0 : Int) * (Int.ofNat W * Int.ofNat W)
      rw [Int.zero_mul]
      exact sumInt_zero n
  have h2 :
      sumInt n (fun i => sumInt n (fun j =>
        (match ind j with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W))) =
      Int.ofNat WS * (Int.ofNat W * Int.ofNat W) := by
    rw [sumInt_swap]
    have hsym_eq :
        sumInt n (fun j => sumInt n (fun i =>
          (match ind j with | true => Int.ofNat (A i j) | false => 0) * (Int.ofNat W * Int.ofNat W))) =
        sumInt n (fun j => sumInt n (fun i =>
          (match ind j with | true => Int.ofNat (A j i) | false => 0) * (Int.ofNat W * Int.ofNat W))) :=
      sumInt_congr n _ _ (fun j hj => sumInt_congr n _ _ (fun i hi => by
        cases ind j with
        | true => rw [hAsym i j hi hj]
        | false => rfl))
    rw [hsym_eq]
    exact h1
  rw [h1, h2, int_two_mul]

/-- Exact Integer Degree-Weighted Norm Identity on `hoffmanVec`:
    `x^T D x = W_S * (W - W_S) * W`. -/
theorem indep_rayleigh_deg_eq (n : Nat) (A : Nat → Nat → Nat) (ind : Nat → Bool) :
    degNormSqInt n (degNat n A) (hoffmanVec (volNat n A) (indVolNat n A ind) ind) =
      Int.ofNat (indVolNat n A ind) * (Int.ofNat (compVolNat n A ind) * Int.ofNat (volNat n A)) := by
  let W := volNat n A
  let WS := indVolNat n A ind
  let WC := compVolNat n A ind
  have hW_eq : Int.ofNat W - Int.ofNat WS = Int.ofNat WC := by
    have hnat : WS + WC = W := indVol_add_compVol n A ind
    rw [← hnat, int_ofNat_add, Int.add_comm (Int.ofNat WS) (Int.ofNat WC),
        Int.sub_eq_add_neg, Int.add_assoc, Int.add_right_neg, Int.add_zero]
  have hsplit :
      degNormSqInt n (degNat n A) (hoffmanVec W WS ind) =
      sumInt n (fun i =>
        (match ind i with | true => Int.ofNat (degNat n A i) | false => 0) * (Int.ofNat WC * Int.ofNat WC) +
        (match ind i with | true => 0 | false => Int.ofNat (degNat n A i)) * (Int.ofNat WS * Int.ofNat WS)) := by
    dsimp only [degNormSqInt, hoffmanVec]
    apply sumInt_congr n; intro i _
    cases ind i with
    | true => rw [hW_eq, Int.zero_mul, Int.add_zero]
    | false => rw [Int.neg_mul_neg, Int.zero_mul, Int.zero_add]
  rw [hsplit, sumInt_add]
  have h1 :
      sumInt n (fun i =>
        (match ind i with | true => Int.ofNat (degNat n A i) | false => 0) * (Int.ofNat WC * Int.ofNat WC)) =
      Int.ofNat WS * (Int.ofNat WC * Int.ofNat WC) := by
    dsimp only [WS, indVolNat]
    rw [sumInt_ofNat, sumInt_mul_right]
    apply sumInt_congr n; intro i _
    cases ind i <;> rfl
  have h2 :
      sumInt n (fun i =>
        (match ind i with | true => 0 | false => Int.ofNat (degNat n A i)) * (Int.ofNat WS * Int.ofNat WS)) =
      Int.ofNat WC * (Int.ofNat WS * Int.ofNat WS) := by
    dsimp only [WC, compVolNat]
    rw [sumInt_ofNat, sumInt_mul_right]
    apply sumInt_congr n; intro i _
    cases ind i <;> rfl
  rw [h1, h2]
  have hW_sum : Int.ofNat W = Int.ofNat WC + Int.ofNat WS := by
    have hnat : WS + WC = W := indVol_add_compVol n A ind
    rw [← hnat, Nat.add_comm, int_ofNat_add]
  rw [hW_sum, Int.mul_add (Int.ofNat WC), Int.mul_add (Int.ofNat WS)]
  apply congrArg (Int.ofNat WS * (Int.ofNat WC * Int.ofNat WC) + ·)
  rw [Int.mul_left_comm (Int.ofNat WC) (Int.ofNat WS), Int.mul_left_comm (Int.ofNat WS) (Int.ofNat WC)]

/-- TARGET 4.4h UNIVERSAL DEGREE-WEIGHTED HOFFMAN INDEPENDENCE RATIO THEOREM
    (ARBITRARY `n`, REGULAR OR IRREGULAR `A`, ZERO EIGENVALUES, ZERO MATHLIB):
    For EVERY independent set `S` of volume `W_S = indVolNat n A ind`,
    `p * W_S ≤ (p - q) * volNat n A`. -/
theorem hoffman_indep_vol_bound (n : Nat) (A : Nat → Nat → Nat) (p q : Nat)
    (hAsym : ∀ i j, i < n → j < n → A i j = A j i)
    (hAdiag : ∀ i, i < n → A i i = 0)
    (hvol : 0 < volNat n A)
    (hbound : ∀ x : Nat → Int, Int.ofNat q * laplacianEdgeSum n A x ≤ 2 * (Int.ofNat p * degNormSqInt n (degNat n A) x))
    (ind : Nat → Bool) (hind : IsIndepSet n A ind) :
    p * indVolNat n A ind ≤ (p - q) * volNat n A := by
  have hqp : q ≤ p := norm_laplacian_bound_ge_one n A p q hAsym hAdiag hvol hbound
  cases hws : indVolNat n A ind with
  | zero =>
    rw [Nat.mul_zero]
    exact Nat.zero_le _
  | succ m =>
    have hws_pos : 0 < indVolNat n A ind := by rw [hws]; exact Nat.zero_lt_succ m
    have hb := hbound (hoffmanVec (volNat n A) (indVolNat n A ind) ind)
    rw [indep_rayleigh_lap_eq n A ind hAsym hind, indep_rayleigh_deg_eq n A ind] at hb
    let W := volNat n A
    let WS := indVolNat n A ind
    let WC := compVolNat n A ind
    have h2wsw_pos : (0 : Int) < 2 * (Int.ofNat WS * Int.ofNat W) :=
      Int.mul_pos (by decide : (0 : Int) < 2) (Int.mul_pos (int_ofNat_lt_ofNat hws_pos) (int_ofNat_lt_ofNat hvol))
    have hlhs :
        Int.ofNat q * (2 * (Int.ofNat WS * (Int.ofNat W * Int.ofNat W))) =
        (2 * (Int.ofNat WS * Int.ofNat W)) * (Int.ofNat q * Int.ofNat W) := by
      rw [Int.mul_left_comm (Int.ofNat q) 2,
          Int.mul_left_comm (Int.ofNat q) (Int.ofNat WS),
          Int.mul_left_comm (Int.ofNat q) (Int.ofNat W),
          ← Int.mul_assoc (Int.ofNat WS) (Int.ofNat W),
          ← Int.mul_assoc 2 (Int.ofNat WS * Int.ofNat W)]
    have hrhs :
        2 * (Int.ofNat p * (Int.ofNat WS * (Int.ofNat WC * Int.ofNat W))) =
        (2 * (Int.ofNat WS * Int.ofNat W)) * (Int.ofNat p * Int.ofNat WC) := by
      rw [Int.mul_left_comm (Int.ofNat p) (Int.ofNat WS),
          Int.mul_comm (Int.ofNat WC) (Int.ofNat W),
          Int.mul_left_comm (Int.ofNat p) (Int.ofNat W),
          ← Int.mul_assoc (Int.ofNat WS) (Int.ofNat W),
          ← Int.mul_assoc 2 (Int.ofNat WS * Int.ofNat W)]
    rw [hlhs, hrhs] at hb
    have hred : q * W ≤ p * WC := by
      have hi := Int.le_of_mul_le_mul_left hb h2wsw_pos
      rw [← int_ofNat_mul q W, ← int_ofNat_mul p WC] at hi
      exact Int.ofNat_le.mp hi
    -- q * W ≤ p * WC and WS + WC = W  ==>  p * WS + q * W ≤ p * W  ==>  p * WS ≤ (p - q) * W
    have hadd := Nat.add_le_add_left hred (p * WS)
    have hpw : p * WS + p * WC = p * W := by
      rw [← Nat.mul_add, indVol_add_compVol n A ind]
    rw [hpw] at hadd
    have hsub : p * W = (p - q) * W + q * W := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hqp]
    rw [hsub] at hadd
    have hres : p * WS ≤ (p - q) * W := Nat.le_of_add_le_add_right hadd
    dsimp only [WS, W] at hres
    rw [hws] at hres
    exact hres

theorem coloring_vol_sum_eq (n : Nat) (A : Nat → Nat → Nat) (c : Nat) (col : Nat → Nat)
    (hcol_lt : ∀ i, i < n → col i < c) :
    sumNat c (fun a => indVolNat n A (colorClass col a)) = volNat n A := by
  dsimp only [indVolNat, volNat, colorClass]
  rw [sumNat_swap]
  apply sumNat_congr n; intro i hi
  exact sumNat_single_beq c (degNat n A i) (col i) (hcol_lt i hi)

/-- TARGET 4.4h UNIVERSAL NORMALIZED-LAPLACIAN CHROMATIC LOWER BOUND THEOREM:
    For EVERY graph `A` with `vol(V) > 0`, ANY certified normalized-Laplacian upper bound
    `mu_max(L_norm(G)) ≤ p / q`, and ANY proper `c`-coloring of `G`:
    `p ≤ c * (p - q)`  (equivalently `χ(G) ≥ ⌈p / (p - q)⌉`). -/
theorem hoffman_chromatic_lower_bound (n : Nat) (A : Nat → Nat → Nat) (p q c : Nat) (col : Nat → Nat)
    (hAsym : ∀ i j, i < n → j < n → A i j = A j i)
    (hAdiag : ∀ i, i < n → A i i = 0)
    (hvol : 0 < volNat n A)
    (hbound : ∀ x : Nat → Int, Int.ofNat q * laplacianEdgeSum n A x ≤ 2 * (Int.ofNat p * degNormSqInt n (degNat n A) x))
    (hcol : ProperColoring n A c col) :
    p ≤ c * (p - q) := by
  have hsum_le :
      sumNat c (fun a => p * indVolNat n A (colorClass col a)) ≤
      sumNat c (fun _ => (p - q) * volNat n A) := by
    apply sumNat_le c; intro a _
    have hind : IsIndepSet n A (colorClass col a) := by
      intro i j hi hj hci hcj
      cases haij : A i j with
      | zero => rfl
      | succ k =>
        have hpos : 0 < A i j := by rw [haij]; exact Nat.zero_lt_succ k
        have hne : col i ≠ col j := hcol.2 i j hi hj hpos
        have hi_eq : col i = a := Nat.eq_of_beq_eq_true hci
        have hj_eq : col j = a := Nat.eq_of_beq_eq_true hcj
        exact False.elim (hne (hi_eq.trans hj_eq.symm))
    exact hoffman_indep_vol_bound n A p q hAsym hAdiag hvol hbound (colorClass col a) hind
  rw [← sumNat_mul_left, coloring_vol_sum_eq n A c col hcol.1, sumNat_const, ← Nat.mul_assoc] at hsum_le
  exact Nat.le_of_mul_le_mul_right hsum_le hvol

/-- TARGET 4.4h SPECTRAL NON-BIPARTITENESS COROLLARY:
    If `mu_max(L_norm(G)) ≤ p / q < 2` (i.e. `p < 2 * q`) and `vol(V) > 0`,
    then `G` admits NO proper 2-coloring (`χ(G) ≥ 3`). -/
theorem spectral_non_bipartite_of_lt_two (n : Nat) (A : Nat → Nat → Nat) (p q : Nat) (col : Nat → Nat)
    (hAsym : ∀ i j, i < n → j < n → A i j = A j i)
    (hAdiag : ∀ i, i < n → A i i = 0)
    (hvol : 0 < volNat n A)
    (hbound : ∀ x : Nat → Int, Int.ofNat q * laplacianEdgeSum n A x ≤ 2 * (Int.ofNat p * degNormSqInt n (degNat n A) x))
    (hlt2 : p < 2 * q)
    (hcol2 : ProperColoring n A 2 col) : False := by
  have hqp : q ≤ p := norm_laplacian_bound_ge_one n A p q hAsym hAdiag hvol hbound
  have hchi := hoffman_chromatic_lower_bound n A p q 2 col hAsym hAdiag hvol hbound hcol2
  have h2q : 2 * q + p ≤ 2 * q + 2 * (p - q) := Nat.add_le_add_left hchi (2 * q)
  have h2p : 2 * q + 2 * (p - q) = 2 * p := by
    rw [← Nat.mul_add, Nat.add_comm q (p - q), Nat.sub_add_cancel hqp]
  rw [h2p] at h2q
  have h2p_eq : 2 * p = p + p := by rw [Nat.two_mul]
  rw [h2p_eq] at h2q
  have hge : 2 * q ≤ p := Nat.le_of_add_le_add_right h2q
  exact Nat.not_lt.mpr hge hlt2

/-- End-to-End Compositional Master Theorem:
    Any valid fractional clique packing + positive generalized Collatz-Wielandt witness
    with `p < 2 * (q * dScale)` immediately certifies `¬ ProperColoring n A 2 col`
    AND `p ≤ c * (p - q * dScale)` for every proper `c`-coloring of `G`. -/
theorem cliqueDeflated_chromatic_lower_bound (n : Nat) (A : Nat → Nat → Nat)
    (dScale : Nat) (cliques : List (Nat × (Nat → Nat))) (rem : Nat → Nat → Nat)
    (hAsym : ∀ i j, i < n → j < n → A i j = A j i)
    (hAdiag : ∀ i, i < n → A i i = 0)
    (hvol : 0 < volNat n A)
    (hrem_sym : ∀ i j, i < n → j < n → rem i j = rem j i)
    (hrem_diag : ∀ i, i < n → rem i i = 0)
    (hsplit : ∀ i j, i < n → j < n → i ≠ j → dScale * A i j = cliqueCov cliques i j + rem i j)
    (v : Nat → Nat) (p q c : Nat) (col : Nat → Nat)
    (hvpos : ∀ i, i < n → 0 < v i)
    (hbound : ∀ i, i < n → q * matVecNat n (deflatedMat n cliques rem) v i ≤ p * (degNat n A i * v i))
    (hcol : ProperColoring n A c col) :
    p ≤ c * (p - q * dScale) :=
  hoffman_chromatic_lower_bound n A p (q * dScale) c col hAsym hAdiag hvol
    (norm_laplacian_cw_cliqueDeflated_upper n A (degNat n A) dScale cliques rem hrem_sym hrem_diag hsplit v p q hvpos hbound)
    hcol

/-! ### 6. Kernel-Checked Concrete Exactness & Irregular Spectral Chromatic Witnesses (`[]` Zero Axioms) -/

def allNatLT : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allNatLT n f && f n

theorem allNatLT_sound : ∀ (n : Nat) (f : Nat → Bool),
    allNatLT n f = true → ∀ i, i < n → f i = true
  | 0, _, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, f, h, i, hi => by
      dsimp only [allNatLT] at h
      cases h1 : allNatLT n f with
      | false => rw [h1] at h; exact Bool.noConfusion h
      | true =>
        rw [h1] at h
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt => exact allNatLT_sound n f h1 i hlt
        | inr heq => rw [heq]; exact h

def completeAdj (i j : Nat) : Nat := if i = j then 0 else 1
def zeroMat (_ _ : Nat) : Nat := 0
def onesVec (_ : Nat) : Nat := 1

/-- Witness 1: Exact `K_4` Normalized-Laplacian Upper Bound `4/3` & Chromatic Lower Bound `χ(K_4) ≥ 4`. -/
def k4Cliques : List (Nat × (Nat → Nat)) := [(1, onesVec)]

theorem k4_norm_cw_check :
    allNatLT 4 (fun i =>
      Nat.ble (3 * matVecNat 4 (deflatedMat 4 k4Cliques zeroMat) onesVec i)
              (4 * (degNat 4 completeAdj i * onesVec i))) = true := by decide

theorem k4_split_check :
    allNatLT 4 (fun i => allNatLT 4 (fun j =>
      if i = j then true else Nat.beq (1 * completeAdj i j) (cliqueCov k4Cliques i j + zeroMat i j))) = true := by decide

theorem k4_norm_laplacian_exact (x : Nat → Int) :
    Int.ofNat 3 * laplacianEdgeSum 4 completeAdj x ≤
      2 * (Int.ofNat 4 * degNormSqInt 4 (degNat 4 completeAdj) x) := by
  have h := norm_laplacian_cw_cliqueDeflated_upper 4 completeAdj (degNat 4 completeAdj) 1 k4Cliques zeroMat
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun i j hi hj hij => by
      have hc := allNatLT_sound 4 _ (allNatLT_sound 4 _ k4_split_check i hi) j hj
      rw [my_ite_neg hij] at hc
      exact Nat.eq_of_beq_eq_true hc)
    onesVec 4 3 (fun _ _ => Nat.zero_lt_one)
    (fun i hi => Nat.le_of_ble_eq_true (allNatLT_sound 4 _ k4_norm_cw_check i hi))
    x
  simpa only [Nat.mul_one] using h

theorem k4_chromatic_ge_4 (c : Nat) (col : Nat → Nat)
    (hcol : ProperColoring 4 completeAdj c col) : 4 ≤ c := by
  have h := hoffman_chromatic_lower_bound 4 completeAdj 4 3 c col
    (fun i j _ _ => by dsimp only [completeAdj]; if hij : i = j then rw [hij] else rw [my_ite_neg hij, my_ite_neg (fun h => hij h.symm)])
    (fun i _ => by dsimp only [completeAdj]; rw [my_ite_pos rfl])
    (by decide)
    k4_norm_laplacian_exact
    hcol
  change 4 ≤ c * 1 at h
  rw [Nat.mul_one] at h
  exact h

/-- Witness 2: Exact `K_5` Normalized-Laplacian Upper Bound `5/4` & Chromatic Lower Bound `χ(K_5) ≥ 5`. -/
def k5Cliques : List (Nat × (Nat → Nat)) := [(1, onesVec)]

theorem k5_norm_cw_check :
    allNatLT 5 (fun i =>
      Nat.ble (4 * matVecNat 5 (deflatedMat 5 k5Cliques zeroMat) onesVec i)
              (5 * (degNat 5 completeAdj i * onesVec i))) = true := by decide

theorem k5_split_check :
    allNatLT 5 (fun i => allNatLT 5 (fun j =>
      if i = j then true else Nat.beq (1 * completeAdj i j) (cliqueCov k5Cliques i j + zeroMat i j))) = true := by decide

theorem k5_norm_laplacian_exact (x : Nat → Int) :
    Int.ofNat 4 * laplacianEdgeSum 5 completeAdj x ≤
      2 * (Int.ofNat 5 * degNormSqInt 5 (degNat 5 completeAdj) x) := by
  have h := norm_laplacian_cw_cliqueDeflated_upper 5 completeAdj (degNat 5 completeAdj) 1 k5Cliques zeroMat
    (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun i j hi hj hij => by
      have hc := allNatLT_sound 5 _ (allNatLT_sound 5 _ k5_split_check i hi) j hj
      rw [my_ite_neg hij] at hc
      exact Nat.eq_of_beq_eq_true hc)
    onesVec 5 4 (fun _ _ => Nat.zero_lt_one)
    (fun i hi => Nat.le_of_ble_eq_true (allNatLT_sound 5 _ k5_norm_cw_check i hi))
    x
  simpa only [Nat.mul_one] using h

theorem k5_chromatic_ge_5 (c : Nat) (col : Nat → Nat)
    (hcol : ProperColoring 5 completeAdj c col) : 5 ≤ c := by
  have h := hoffman_chromatic_lower_bound 5 completeAdj 5 4 c col
    (fun i j _ _ => by dsimp only [completeAdj]; if hij : i = j then rw [hij] else rw [my_ite_neg hij, my_ite_neg (fun h => hij h.symm)])
    (fun i _ => by dsimp only [completeAdj]; rw [my_ite_pos rfl])
    (by decide)
    k5_norm_laplacian_exact
    hcol
  change 5 ≤ c * 1 at h
  rw [Nat.mul_one] at h
  exact h

/-- Witness 3: Irregular `Two_K4_bridge_n8` (`K_4` on `{0..3}` + `K_4` on `{4..7}` joined by bridge `(3,4)`):
    Degrees are `(3,3,3,4,4,3,3,3)` (irregular!). Fractional clique-deflated `D`-weighted Collatz-Wielandt
    with `v = [3,3,3,4,4,3,3,3]` certifies `mu_max(L_norm) ≤ 3/2`? Wait: check `(M v)_i / (d_i v_i)`:
    On `i=0..2`: `M_{00}=4, d_0=3` -> `4/3`. On `i=3`: `M_{33}=4+1=5, M_{34}=1, d_3=4`:
    `(5*4 + 1*4)/(4*4) = 24/16 = 3/2`! With `v = [1,1,1,1,1,1,1,1]`: `(5+1)/4 = 6/4 = 3/2`!
    Wait: with `K_4` on `{0..3}`, `K_4` on `{4..7}`, plus TWO edges `(3,4)` and `(2,5)`:
    Wait on 1 bridge `(3,4)`, `M_{33} = 5, M_{34} = 1, d_3 = 4`, `(M v)_3/(d_3 v_3) = (5 v_3 + v_4)/(4 v_3) = 6/4 = 3/2` (giving `χ ≥ 3`)!
    Now consider `Two_K5_bridge_n10` (`K_5` on `{0..4}` + `K_5` on `{5..9}` joined by bridge `(4,5)`):
    Degrees `(4,4,4,4,5,5,4,4,4,4)` (irregular!):
    On `i=0..3`: `M_{ii}=5, d_i=4` -> `5/4 = 1.25`.
    On `i=4,5`: `M_{44}=5+1=6, M_{45}=1, d_4=5` -> `(6 + 1)/5 = 7/5 = 1.40 < 3/2`!!
    Plug `p = 7, q = 5` into `hoffman_chromatic_lower_bound`:
    `7 ≤ c * (7 - 5) = 2 * c` ⇒ **`4 ≤ c` (`χ ≥ 4` CERTIFIED PURELY SPECTRALLY ON AN IRREGULAR GRAPH!)**! -/
def twoK5BridgeAdj (i j : Nat) : Nat :=
  if i = j then 0
  else if (i < 5 ∧ j < 5) ∨ (5 ≤ i ∧ i < 10 ∧ 5 ≤ j ∧ j < 10) then 1
  else if (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then 1
  else 0

def twoK5BridgeRem (i j : Nat) : Nat :=
  if (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then 1 else 0

def twoK5Cliques : List (Nat × (Nat → Nat)) :=
  [(1, fun i => if i < 5 then 1 else 0),
   (1, fun i => if 5 ≤ i ∧ i < 10 then 1 else 0)]

theorem twoK5Bridge_norm_cw_check :
    allNatLT 10 (fun i =>
      Nat.ble (5 * matVecNat 10 (deflatedMat 10 twoK5Cliques twoK5BridgeRem) onesVec i)
              (7 * (degNat 10 twoK5BridgeAdj i * onesVec i))) = true := by decide

theorem twoK5Bridge_split_check :
    allNatLT 10 (fun i => allNatLT 10 (fun j =>
      if i = j then true else Nat.beq (1 * twoK5BridgeAdj i j) (cliqueCov twoK5Cliques i j + twoK5BridgeRem i j))) = true := by decide

theorem twoK5Bridge_sym_check :
    allNatLT 10 (fun i => allNatLT 10 (fun j => Nat.beq (twoK5BridgeAdj i j) (twoK5BridgeAdj j i))) = true := by decide

theorem twoK5Bridge_rem_sym_check :
    allNatLT 10 (fun i => allNatLT 10 (fun j => Nat.beq (twoK5BridgeRem i j) (twoK5BridgeRem j i))) = true := by decide

theorem twoK5Bridge_diag_check :
    allNatLT 10 (fun i => Nat.beq (twoK5BridgeAdj i i) 0 && Nat.beq (twoK5BridgeRem i i) 0) = true := by decide

theorem twoK5Bridge_norm_laplacian_7_5 (x : Nat → Int) :
    Int.ofNat 5 * laplacianEdgeSum 10 twoK5BridgeAdj x ≤
      2 * (Int.ofNat 7 * degNormSqInt 10 (degNat 10 twoK5BridgeAdj) x) := by
  have h := norm_laplacian_cw_cliqueDeflated_upper 10 twoK5BridgeAdj (degNat 10 twoK5BridgeAdj) 1
    twoK5Cliques twoK5BridgeRem
    (fun i j hi hj => Nat.eq_of_beq_eq_true (allNatLT_sound 10 _ (allNatLT_sound 10 _ twoK5Bridge_rem_sym_check i hi) j hj))
    (fun i hi => by
      have hd := allNatLT_sound 10 _ twoK5Bridge_diag_check i hi
      cases hb1 : Nat.beq (twoK5BridgeAdj i i) 0 with
      | false => rw [hb1] at hd; exact Bool.noConfusion hd
      | true => rw [hb1] at hd; exact Nat.eq_of_beq_eq_true hd)
    (fun i j hi hj hij => by
      have hc := allNatLT_sound 10 _ (allNatLT_sound 10 _ twoK5Bridge_split_check i hi) j hj
      rw [my_ite_neg hij] at hc
      exact Nat.eq_of_beq_eq_true hc)
    onesVec 7 5 (fun _ _ => Nat.zero_lt_one)
    (fun i hi => Nat.le_of_ble_eq_true (allNatLT_sound 10 _ twoK5Bridge_norm_cw_check i hi))
    x
  simpa only [Nat.mul_one] using h

theorem twoK5Bridge_chromatic_ge_4 (c : Nat) (col : Nat → Nat)
    (hcol : ProperColoring 10 twoK5BridgeAdj c col) : 4 ≤ c := by
  have h := hoffman_chromatic_lower_bound 10 twoK5BridgeAdj 7 5 c col
    (fun i j hi hj => Nat.eq_of_beq_eq_true (allNatLT_sound 10 _ (allNatLT_sound 10 _ twoK5Bridge_sym_check i hi) j hj))
    (fun i hi => by
      have hd := allNatLT_sound 10 _ twoK5Bridge_diag_check i hi
      cases hb1 : Nat.beq (twoK5BridgeAdj i i) 0 with
      | false => rw [hb1] at hd; exact Bool.noConfusion hd
      | true => exact Nat.eq_of_beq_eq_true hb1)
    (by decide)
    twoK5Bridge_norm_laplacian_7_5
    hcol
  -- h : 7 ≤ c * (7 - 5) = c * 2
  have hle : 7 ≤ c * 2 := h
  cases c with
  | zero => exact False.elim (by exact Nat.not_lt.mpr hle (by decide : 0 * 2 < 7))
  | succ c1 =>
    cases c1 with
    | zero => exact False.elim (Nat.not_lt.mpr hle (by decide : 1 * 2 < 7))
    | succ c2 =>
      cases c2 with
      | zero => exact False.elim (Nat.not_lt.mpr hle (by decide : 2 * 2 < 7))
      | succ c3 =>
        cases c3 with
        | zero => exact False.elim (Nat.not_lt.mpr hle (by decide : 3 * 2 < 7))
        | succ c4 => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c4))))

theorem twoK5Bridge_non_bipartite (col : Nat → Nat)
    (hcol : ProperColoring 10 twoK5BridgeAdj 2 col) : False :=
  spectral_non_bipartite_of_lt_two 10 twoK5BridgeAdj 7 5 col
    (fun i j hi hj => Nat.eq_of_beq_eq_true (allNatLT_sound 10 _ (allNatLT_sound 10 _ twoK5Bridge_sym_check i hi) j hj))
    (fun i hi => by
      have hd := allNatLT_sound 10 _ twoK5Bridge_diag_check i hi
      cases hb1 : Nat.beq (twoK5BridgeAdj i i) 0 with
      | false => rw [hb1] at hd; exact Bool.noConfusion hd
      | true => exact Nat.eq_of_beq_eq_true hb1)
    (by decide)
    twoK5Bridge_norm_laplacian_7_5
    (by decide)
    hcol

/-- Witness 4: Irregular `K_4_plus_leaf_n5` (K_4 on `{0..3}` + pendant leaf `4` joined to `3`,
    degrees `(3,3,3,4,1)`): `v = [3,3,3,4,7]` gives `p/q = 7/4 < 2` (`1.75 < 2.0`)
    Wait: check `M` for `K_4` + edge `(3,4)`: `M_{00..22}=4, M_{33}=5, M_{34}=1, M_{44}=1, M_{43}=1`.
    With `v = [1, 1, 1, 2, 3]`:
      `i=0..2`: `M v = 4`, `d_i v_i = 3` -> `4/3 = 1.333`
      `i=3`: `M v = 5*2 + 1*3 = 13`, `d_3 v_3 = 4*2 = 8` -> `13/8 = 1.625`
      `i=4`: `M v = 1*2 + 1*3 = 5`, `d_4 v_4 = 1*3 = 3` -> `5/3 = 1.667`
    So `p = 5, q = 3` (`5/3 = 1.667 < 2`!) certifies `mu_max(L_norm) ≤ 5/3` AND `χ ≥ 3`! -/
def k4LeafAdj (i j : Nat) : Nat :=
  if i = j then 0
  else if i < 4 ∧ j < 4 then 1
  else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1
  else 0

def k4LeafRem (i j : Nat) : Nat :=
  if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 1 else 0

def k4LeafCliques : List (Nat × (Nat → Nat)) :=
  [(1, fun i => if i < 4 then 1 else 0)]

def k4LeafVec (i : Nat) : Nat :=
  if i < 3 then 1 else if i = 3 then 2 else 3

theorem k4Leaf_norm_cw_check :
    allNatLT 5 (fun i =>
      Nat.ble (3 * matVecNat 5 (deflatedMat 5 k4LeafCliques k4LeafRem) k4LeafVec i)
              (5 * (degNat 5 k4LeafAdj i * k4LeafVec i))) = true := by decide

theorem k4Leaf_split_check :
    allNatLT 5 (fun i => allNatLT 5 (fun j =>
      if i = j then true else Nat.beq (1 * k4LeafAdj i j) (cliqueCov k4LeafCliques i j + k4LeafRem i j))) = true := by decide

theorem k4Leaf_sym_check :
    allNatLT 5 (fun i => allNatLT 5 (fun j => Nat.beq (k4LeafAdj i j) (k4LeafAdj j i))) = true := by decide

theorem k4Leaf_rem_sym_check :
    allNatLT 5 (fun i => allNatLT 5 (fun j => Nat.beq (k4LeafRem i j) (k4LeafRem j i))) = true := by decide

theorem k4Leaf_diag_check :
    allNatLT 5 (fun i => Nat.beq (k4LeafAdj i i) 0 && Nat.beq (k4LeafRem i i) 0) = true := by decide

theorem k4Leaf_norm_laplacian_5_3 (x : Nat → Int) :
    Int.ofNat 3 * laplacianEdgeSum 5 k4LeafAdj x ≤
      2 * (Int.ofNat 5 * degNormSqInt 5 (degNat 5 k4LeafAdj) x) := by
  have h := norm_laplacian_cw_cliqueDeflated_upper 5 k4LeafAdj (degNat 5 k4LeafAdj) 1
    k4LeafCliques k4LeafRem
    (fun i j hi hj => Nat.eq_of_beq_eq_true (allNatLT_sound 5 _ (allNatLT_sound 5 _ k4Leaf_rem_sym_check i hi) j hj))
    (fun i hi => by
      have hd := allNatLT_sound 5 _ k4Leaf_diag_check i hi
      cases hb1 : Nat.beq (k4LeafAdj i i) 0 with
      | false => rw [hb1] at hd; exact Bool.noConfusion hd
      | true => rw [hb1] at hd; exact Nat.eq_of_beq_eq_true hd)
    (fun i j hi hj hij => by
      have hc := allNatLT_sound 5 _ (allNatLT_sound 5 _ k4Leaf_split_check i hi) j hj
      rw [my_ite_neg hij] at hc
      exact Nat.eq_of_beq_eq_true hc)
    k4LeafVec 5 3
    (fun i _ => by dsimp only [k4LeafVec]; if h1 : i < 3 then rw [my_ite_pos h1]; exact Nat.zero_lt_one else if h2 : i = 3 then rw [my_ite_neg h1, my_ite_pos h2]; decide else rw [my_ite_neg h1, my_ite_neg h2]; decide)
    (fun i hi => Nat.le_of_ble_eq_true (allNatLT_sound 5 _ k4Leaf_norm_cw_check i hi))
    x
  simpa only [Nat.mul_one] using h

theorem k4Leaf_non_bipartite (col : Nat → Nat)
    (hcol : ProperColoring 5 k4LeafAdj 2 col) : False :=
  spectral_non_bipartite_of_lt_two 5 k4LeafAdj 5 3 col
    (fun i j hi hj => Nat.eq_of_beq_eq_true (allNatLT_sound 5 _ (allNatLT_sound 5 _ k4Leaf_sym_check i hi) j hj))
    (fun i hi => by
      have hd := allNatLT_sound 5 _ k4Leaf_diag_check i hi
      cases hb1 : Nat.beq (k4LeafAdj i i) 0 with
      | false => rw [hb1] at hd; exact Bool.noConfusion hd
      | true => exact Nat.eq_of_beq_eq_true hb1)
    (by decide)
    k4Leaf_norm_laplacian_5_3
    (by decide)
    hcol

theorem k4Leaf_indep_vol_ratio (ind : Nat → Bool) (hind : IsIndepSet 5 k4LeafAdj ind) :
    5 * indVolNat 5 k4LeafAdj ind ≤ 2 * volNat 5 k4LeafAdj :=
  hoffman_indep_vol_bound 5 k4LeafAdj 5 3
    (fun i j hi hj => Nat.eq_of_beq_eq_true (allNatLT_sound 5 _ (allNatLT_sound 5 _ k4Leaf_sym_check i hi) j hj))
    (fun i hi => by
      have hd := allNatLT_sound 5 _ k4Leaf_diag_check i hi
      cases hb1 : Nat.beq (k4LeafAdj i i) 0 with
      | false => rw [hb1] at hd; exact Bool.noConfusion hd
      | true => exact Nat.eq_of_beq_eq_true hb1)
    (by decide)
    k4Leaf_norm_laplacian_5_3
    ind hind

end NeuralDecompileCert.TropicalMicroscopeV22H
