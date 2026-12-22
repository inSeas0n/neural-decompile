/-
  NeuralDecompileCert.PreorderSoundness — Pure-Init Lean 4.37.0 Soundness of
  Preorder E-Graph Rewrite Rules, Contextual Lifting, and BFS Path Extraction.

  Mirrors `rust/egg_simplifier/src/preorder.rs` (`L648-L1192`, `bfs_edge_path`).
  Zero Mathlib4, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`, zero `grind`.
-/
import NeuralDecompileCert.SignLattice

namespace NeuralDecompileCert

/-! ### Internal Constructive Ring & Order Helpers -/

private theorem neg_negSucc_eq (n : Nat) : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl

private theorem intAbs_le_of_bounds {x b : Int} (h1 : x ≤ b) (h2 : -x ≤ b) : intAbs x ≤ b := by
  cases x with
  | ofNat _ => exact h1
  | negSucc n =>
    rw [neg_negSucc_eq n] at h2
    exact h2

private theorem int_two_mul (x : Int) : (2 : Int) * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, Int.add_mul, Int.one_mul]

private theorem int_add_cancel_sub (p q r : Int) : (p + q) + (r - q) = p + r := by
  rw [Int.sub_eq_add_neg, Int.add_assoc p q (r + -q), Int.add_comm r (-q),
      ← Int.add_assoc q (-q) r, Int.add_right_neg, Int.zero_add]

private theorem int_sq_sub_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_neg]
  rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
  rw [← Int.add_assoc (-(a * b)) (-(a * b)) (b * b)]
  have h2ab : -(a * b) + -(a * b) = -(2 * a * b) := by
    rw [← Int.neg_add, ← int_two_mul (a * b), ← Int.mul_assoc]
  rw [h2ab, ← Int.add_assoc]

private theorem int_sq_add_expand (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  rw [Int.add_assoc (a * a) (a * b) (a * b + b * b)]
  rw [← Int.add_assoc (a * b) (a * b) (b * b)]
  rw [← int_two_mul (a * b), ← Int.mul_assoc, ← Int.add_assoc]

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact Bool.noConfusion h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-! ### 1. Base Preorder Rewrite Rules (`preorder.rs:648-949`) -/

/-- `sq-nonneg`: `0 ≤ a^2`. -/
theorem rule_sq_nonneg (a : Int) : (0 : Int) ≤ a * a :=
  int_sq_nonneg a

/-- `abs-nonneg`: `0 ≤ |a|`. -/
theorem rule_abs_nonneg (a : Int) : (0 : Int) ≤ intAbs a :=
  intAbs_nonneg a

/-- `le-abs-self`: `a ≤ |a|`. -/
theorem rule_le_abs_self (a : Int) : a ≤ intAbs a := by
  cases a with
  | ofNat n => exact Int.le_refl (Int.ofNat n)
  | negSucc n =>
    exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg (n + 1))

/-- `neg-le-abs`: `-a ≤ |a|`. -/
theorem rule_neg_le_abs (a : Int) : -a ≤ intAbs a := by
  cases a with
  | ofNat n =>
    have h0 : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    have h1 : -(Int.ofNat n) ≤ (0 : Int) := Int.neg_le_neg h0
    exact Int.le_trans h1 h0
  | negSucc n =>
    rw [neg_negSucc_eq n]
    exact Int.le_refl (Int.ofNat (n + 1))

/-- `abs-neg`: `|-a| = |a|`. -/
theorem rule_abs_neg (a : Int) : intAbs (-a) = intAbs a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => rfl
  | negSucc _ => rfl

/-- `abs-triangle`: `|a + b| ≤ |a| + |b|`. -/
theorem rule_abs_triangle (a b : Int) : intAbs (a + b) ≤ intAbs a + intAbs b := by
  have h1 : a + b ≤ intAbs a + intAbs b :=
    int_add_le_add (rule_le_abs_self a) (rule_le_abs_self b)
  have h2 : -(a + b) ≤ intAbs a + intAbs b := by
    rw [Int.neg_add]
    exact int_add_le_add (rule_neg_le_abs a) (rule_neg_le_abs b)
  exact intAbs_le_of_bounds h1 h2

/-- `abs-sub-triangle`: `|a - b| ≤ |a| + |b|`. -/
theorem rule_abs_sub_triangle (a b : Int) : intAbs (a - b) ≤ intAbs a + intAbs b := by
  rw [Int.sub_eq_add_neg]
  have h := rule_abs_triangle a (-b)
  rw [rule_abs_neg] at h
  exact h

/-- `young-2ab`: `2 * a * b ≤ a^2 + b^2`. -/
theorem rule_young_2ab (a b : Int) : 2 * a * b ≤ a * a + b * b := by
  have hsq : (0 : Int) ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  rw [int_sq_sub_expand] at hsq
  have hre : a * a - 2 * a * b + b * b = (a * a + b * b) - 2 * a * b := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm (-(2 * a * b)) (b * b),
        ← Int.add_assoc]
  rw [hre] at hsq
  exact int_le_of_sub_nonneg hsq

/-- `young-neg-2ab`: `-(2 * a * b) ≤ a^2 + b^2`. -/
theorem rule_young_neg_2ab (a b : Int) : -(2 * a * b) ≤ a * a + b * b := by
  have hsq : (0 : Int) ≤ (a + b) * (a + b) := int_sq_nonneg (a + b)
  rw [int_sq_add_expand] at hsq
  have hre : a * a + 2 * a * b + b * b = (a * a + b * b) - (-(2 * a * b)) := by
    rw [Int.sub_eq_add_neg, Int.neg_neg, Int.add_assoc, Int.add_comm (2 * a * b) (b * b),
        ← Int.add_assoc]
  rw [hre] at hsq
  exact int_le_of_sub_nonneg hsq

/-- `weighted-young` (cleared denominator): `eps > 0 → 2*eps*a*b ≤ eps^2*a^2 + b^2`. -/
theorem rule_weighted_young_cleared {eps : Int} (_heps : (0 : Int) < eps) (a b : Int) :
    2 * eps * a * b ≤ eps * eps * (a * a) + b * b := by
  have h := rule_young_2ab (eps * a) b
  rw [int_mul4 eps a eps a, ← Int.mul_assoc 2 eps a] at h
  exact h

/-- `cauchy-schwarz-2d`: `(a*c + b*d)^2 ≤ (a^2 + b^2) * (c^2 + d^2)`. -/
theorem rule_cauchy_schwarz_2d (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have hsq : (0 : Int) ≤ (a * d - b * c) * (a * d - b * c) := int_sq_nonneg (a * d - b * c)
  have hid :
      (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
        (a * d - b * c) * (a * d - b * c) := by
    have hL : (a * a + b * b) * (c * c + d * d) =
        ((a * c) * (a * c) + (b * d) * (b * d)) + ((a * d) * (a * d) + (b * c) * (b * c)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      rw [int_mul4 a a c c, int_mul4 a a d d, int_mul4 b b c c, int_mul4 b b d d]
      rw [Int.add_assoc ((a * c) * (a * c)) ((a * d) * (a * d)) ((b * c) * (b * c) + (b * d) * (b * d))]
      rw [Int.add_comm ((b * c) * (b * c)) ((b * d) * (b * d))]
      rw [← Int.add_assoc ((a * d) * (a * d)) ((b * d) * (b * d)) ((b * c) * (b * c))]
      rw [Int.add_comm ((a * d) * (a * d)) ((b * d) * (b * d))]
      rw [Int.add_assoc ((b * d) * (b * d)) ((a * d) * (a * d)) ((b * c) * (b * c))]
      rw [← Int.add_assoc ((a * c) * (a * c)) ((b * d) * (b * d)) ((a * d) * (a * d) + (b * c) * (b * c))]
    have hcross : 2 * (a * c) * (b * d) = 2 * (a * d) * (b * c) := by
      rw [Int.mul_assoc 2 (a * c) (b * d), Int.mul_assoc 2 (a * d) (b * c)]
      congr 1
      rw [int_mul4 a c b d, int_mul4 a d b c, Int.mul_comm c d]
    have hR : (a * c + b * d) * (a * c + b * d) =
        ((a * c) * (a * c) + (b * d) * (b * d)) + 2 * (a * d) * (b * c) := by
      rw [int_sq_add_expand, hcross, Int.add_assoc, Int.add_comm (2 * (a * d) * (b * c)) ((b * d) * (b * d)),
          ← Int.add_assoc]
    have hS : (a * d - b * c) * (a * d - b * c) =
        ((a * d) * (a * d) + (b * c) * (b * c)) - 2 * (a * d) * (b * c) := by
      rw [int_sq_sub_expand, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
          Int.add_assoc, Int.add_comm (-(2 * (a * d) * (b * c))) ((b * c) * (b * c)),
          ← Int.add_assoc]
    rw [hL, hR, hS]
    have hsub (u v w : Int) : (u + v) - (u + w) = v - w := by
      rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc u v (-u + -w),
          Int.add_comm v (-u + -w), Int.add_assoc (-u) (-w) v,
          ← Int.add_assoc u (-u) (-w + v), Int.add_right_neg, Int.zero_add,
          Int.add_comm (-w) v, ← Int.sub_eq_add_neg]
    exact hsub _ _ _
  rw [← hid] at hsq
  exact int_le_of_sub_nonneg hsq

/-- `cauchy-schwarz-3d`: `(a*d + b*e + c*f)^2 ≤ (a^2 + b^2 + c^2) * (d^2 + e^2 + f^2)`. -/
theorem rule_cauchy_schwarz_3d (a b c d e f : Int) :
    (a * d + b * e + c * f) * (a * d + b * e + c * f) ≤
      (a * a + b * b + c * c) * (d * d + e * e + f * f) := by
  have h12 := rule_cauchy_schwarz_2d a b d e
  have h13 := rule_cauchy_schwarz_2d a c d f
  have h23 := rule_cauchy_schwarz_2d b c e f
  have hsum :
      (a * d + b * e) * (a * d + b * e) +
      (a * d + c * f) * (a * d + c * f) +
      (b * e + c * f) * (b * e + c * f) ≤
      (a * a + b * b) * (d * d + e * e) +
      (a * a + c * c) * (d * d + f * f) +
      (b * b + c * c) * (e * e + f * f) :=
    int_add_le_add (int_add_le_add h12 h13) h23
  have hL :
      (a * d + b * e) * (a * d + b * e) +
      (a * d + c * f) * (a * d + c * f) +
      (b * e + c * f) * (b * e + c * f) =
      (a * d + b * e + c * f) * (a * d + b * e + c * f) +
      ((a * d) * (a * d) + (b * e) * (b * e) + (c * f) * (c * f)) := by
    generalize a * d = p
    generalize b * e = q
    generalize c * f = r
    rw [int_sq_add_expand p q, int_sq_add_expand p r, int_sq_add_expand q r]
    rw [int_sq_add_expand (p + q) r, int_sq_add_expand p q]
    rw [Int.mul_add 2 p q, Int.add_mul (2 * p) (2 * q) r]
    have h2 (x y z w : Int) : (x + y) + (z + w) = (x + z) + (y + w) := by
      rw [Int.add_assoc x y (z + w), ← Int.add_assoc y z w, Int.add_comm y z,
          Int.add_assoc z y w, ← Int.add_assoc x z (y + w)]
    have hlhs :
        (p * p + 2 * p * q + q * q) + (p * p + 2 * p * r + r * r) + (q * q + 2 * q * r + r * r) =
        ((p * p + q * q + r * r) + (p * p + q * q + r * r)) +
        (2 * p * q + 2 * p * r + 2 * q * r) := by
      have step1 : (p * p + 2 * p * q + q * q) = (p * p + q * q) + 2 * p * q := by
        rw [Int.add_assoc, Int.add_comm (2 * p * q) (q * q), ← Int.add_assoc]
      have step2 : (p * p + 2 * p * r + r * r) = (p * p + r * r) + 2 * p * r := by
        rw [Int.add_assoc, Int.add_comm (2 * p * r) (r * r), ← Int.add_assoc]
      have step3 : (q * q + 2 * q * r + r * r) = (q * q + r * r) + 2 * q * r := by
        rw [Int.add_assoc, Int.add_comm (2 * q * r) (r * r), ← Int.add_assoc]
      rw [step1, step2, step3]
      rw [h2 (p * p + q * q) (2 * p * q) (p * p + r * r) (2 * p * r)]
      rw [h2 ((p * p + q * q) + (p * p + r * r)) (2 * p * q + 2 * p * r) (q * q + r * r) (2 * q * r)]
      congr 1
      rw [Int.add_assoc (p * p + q * q) (p * p + r * r) (q * q + r * r)]
      rw [h2 (p * p) (r * r) (q * q) (r * r)]
      rw [← Int.add_assoc (p * p + q * q) (p * p + q * q) (r * r + r * r)]
      rw [Int.add_assoc (p * p + q * q) (p * p + q * q) (r * r + r * r)]
      rw [Int.add_comm (p * p + q * q) (r * r + r * r)]
      rw [← Int.add_assoc (p * p + q * q) (r * r + r * r) (p * p + q * q)]
      rw [← Int.add_assoc (p * p + q * q) (r * r) (r * r)]
      rw [Int.add_assoc ((p * p + q * q) + r * r) (r * r) (p * p + q * q)]
      rw [Int.add_comm (r * r) (p * p + q * q)]
    have hrhs :
        (p * p + 2 * p * q + q * q + (2 * p * r + 2 * q * r) + r * r) +
        (p * p + q * q + r * r) =
        ((p * p + q * q + r * r) + (p * p + q * q + r * r)) +
        (2 * p * q + 2 * p * r + 2 * q * r) := by
      have s1 : p * p + 2 * p * q + q * q = (p * p + q * q) + 2 * p * q := by
        rw [Int.add_assoc, Int.add_comm (2 * p * q) (q * q), ← Int.add_assoc]
      have hmid :
          p * p + 2 * p * q + q * q + (2 * p * r + 2 * q * r) + r * r =
          (p * p + q * q + r * r) + (2 * p * q + 2 * p * r + 2 * q * r) := by
        rw [s1, Int.add_assoc (p * p + q * q) (2 * p * q) (2 * p * r + 2 * q * r)]
        rw [← Int.add_assoc (2 * p * q) (2 * p * r) (2 * q * r)]
        rw [Int.add_assoc (p * p + q * q) (2 * p * q + 2 * p * r + 2 * q * r) (r * r)]
        rw [Int.add_comm (2 * p * q + 2 * p * r + 2 * q * r) (r * r)]
        rw [← Int.add_assoc (p * p + q * q) (r * r) (2 * p * q + 2 * p * r + 2 * q * r)]
      rw [hmid, Int.add_assoc, Int.add_comm (2 * p * q + 2 * p * r + 2 * q * r) (p * p + q * q + r * r),
          ← Int.add_assoc]
    rw [hlhs, hrhs]
  have hR :
      (a * a + b * b) * (d * d + e * e) +
      (a * a + c * c) * (d * d + f * f) +
      (b * b + c * c) * (e * e + f * f) =
      (a * a + b * b + c * c) * (d * d + e * e + f * f) +
      ((a * d) * (a * d) + (b * e) * (b * e) + (c * f) * (c * f)) := by
    have had : (a * d) * (a * d) = (a * a) * (d * d) := int_mul4 a d a d
    have hbe : (b * e) * (b * e) = (b * b) * (e * e) := int_mul4 b e b e
    have hcf : (c * f) * (c * f) = (c * c) * (f * f) := int_mul4 c f c f
    rw [had, hbe, hcf]
    generalize a * a = A
    generalize b * b = B
    generalize c * c = C
    generalize d * d = D
    generalize e * e = E
    generalize f * f = F
    rw [Int.add_mul A B (D + E), Int.mul_add A D E, Int.mul_add B D E]
    rw [Int.add_mul A C (D + F), Int.mul_add A D F, Int.mul_add C D F]
    rw [Int.add_mul B C (E + F), Int.mul_add B E F, Int.mul_add C E F]
    rw [Int.add_mul (A + B) C (D + E + F), Int.add_mul A B (D + E + F)]
    rw [Int.mul_add A (D + E) F, Int.mul_add A D E]
    rw [Int.mul_add B (D + E) F, Int.mul_add B D E]
    rw [Int.mul_add C (D + E) F, Int.mul_add C D E]
    have h2 (x y z w : Int) : (x + y) + (z + w) = (x + z) + (y + w) := by
      rw [Int.add_assoc x y (z + w), ← Int.add_assoc y z w, Int.add_comm y z,
          Int.add_assoc z y w, ← Int.add_assoc x z (y + w)]
    have p1 : (A * D + A * E) + (A * D + A * F) = (A * D + A * E + A * F) + A * D := by
      rw [Int.add_comm (A * D) (A * F), ← Int.add_assoc (A * D + A * E) (A * F) (A * D)]
    have p2 : (B * D + B * E) + (B * E + B * F) = (B * D + B * E + B * F) + B * E := by
      rw [Int.add_comm (B * E) (B * F), ← Int.add_assoc (B * D + B * E) (B * F) (B * E)]
    have p3 : (C * D + C * F) + (C * E + C * F) = (C * D + C * E + C * F) + C * F := by
      rw [h2 (C * D) (C * F) (C * E) (C * F), ← Int.add_assoc (C * D + C * E) (C * F) (C * F)]
    rw [h2 (A * D + A * E) (B * D + B * E) (A * D + A * F) (C * D + C * F)]
    rw [p1]
    rw [Int.add_assoc ((A * D + A * E + A * F) + A * D) ((B * D + B * E) + (C * D + C * F))
        ((B * E + B * F) + (C * E + C * F))]
    rw [h2 (B * D + B * E) (C * D + C * F) (B * E + B * F) (C * E + C * F)]
    rw [p2, p3]
    rw [h2 (B * D + B * E + B * F) (B * E) (C * D + C * E + C * F) (C * F)]
    rw [h2 (A * D + A * E + A * F) (A * D)
        ((B * D + B * E + B * F) + (C * D + C * E + C * F)) (B * E + C * F)]
    rw [← Int.add_assoc (A * D + A * E + A * F) (B * D + B * E + B * F) (C * D + C * E + C * F)]
    rw [← Int.add_assoc (A * D) (B * E) (C * F)]
  rw [hL, hR] at hsum
  exact Int.le_of_add_le_add_right hsum

/-- `amgm-3-sq`: `a*b + b*c + c*a ≤ a^2 + b^2 + c^2`. -/
theorem rule_amgm_3_sq (a b c : Int) :
    a * b + b * c + c * a ≤ a * a + b * b + c * c := by
  have h1 := rule_young_2ab a b
  have h2 := rule_young_2ab b c
  have h3 := rule_young_2ab c a
  have hsum := int_add_le_add (int_add_le_add h1 h2) h3
  have hL : 2 * a * b + 2 * b * c + 2 * c * a = 2 * (a * b + b * c + c * a) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  have hR : (a * a + b * b) + (b * b + c * c) + (c * c + a * a) =
      2 * (a * a + b * b + c * c) := by
    rw [int_two_mul (a * a + b * b + c * c)]
    have h2' (x y z w : Int) : (x + y) + (z + w) = (x + z) + (y + w) := by
      rw [Int.add_assoc x y (z + w), ← Int.add_assoc y z w, Int.add_comm y z,
          Int.add_assoc z y w, ← Int.add_assoc x z (y + w)]
    rw [Int.add_assoc (a * a + b * b) (b * b + c * c) (c * c + a * a)]
    rw [Int.add_comm (c * c) (a * a)]
    rw [h2' (b * b) (c * c) (a * a) (c * c)]
    rw [Int.add_comm (b * b) (a * a)]
    rw [← Int.add_assoc (a * a + b * b) (a * a + b * b) (c * c + c * c)]
    rw [Int.add_assoc (a * a + b * b) (a * a + b * b) (c * c + c * c)]
    rw [Int.add_comm (a * a + b * b) (c * c + c * c)]
    rw [← Int.add_assoc (a * a + b * b) (c * c + c * c) (a * a + b * b)]
    rw [← Int.add_assoc (a * a + b * b) (c * c) (c * c)]
    rw [Int.add_assoc ((a * a + b * b) + c * c) (c * c) (a * a + b * b)]
    rw [Int.add_comm (c * c) (a * a + b * b)]
  rw [hL, hR] at hsum
  have h2pos : (0 : Int) < 2 := Int.ofNat_lt.mpr (Nat.zero_lt_succ 1)
  exact int_le_of_mul_le_mul_left h2pos hsum

/-- Exact algebraic completion-of-squares identity for 2×2 Schur complement. -/
theorem schur_2x2_identity (a b c x y : Int) :
    a * (a * (x * x) + 2 * b * x * y + c * (y * y)) =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  have t1 : (a * x + b * y) * (a * x + b * y) =
      ((a * x) * (a * x) + 2 * (a * x) * (b * y)) + (b * y) * (b * y) :=
    int_sq_add_expand (a * x) (b * y)
  have t2 : (a * x) * (a * x) = a * (a * (x * x)) := by
    rw [int_mul4 a x a x, Int.mul_assoc a a (x * x)]
  have t3 : 2 * (a * x) * (b * y) = a * (2 * b * x * y) := by
    rw [Int.mul_assoc 2 (a * x) (b * y), int_mul4 a x b y,
        Int.mul_assoc a b (x * y), ← Int.mul_assoc 2 a (b * (x * y)), Int.mul_comm 2 a,
        Int.mul_assoc a 2 (b * (x * y)), ← Int.mul_assoc 2 b (x * y), ← Int.mul_assoc (2 * b) x y]
  have t4 : (b * y) * (b * y) = (b * b) * (y * y) := int_mul4 b y b y
  have t5 : (a * c - b * b) * (y * y) = a * (c * (y * y)) - (b * b) * (y * y) := by
    rw [Int.sub_mul, Int.mul_assoc a c (y * y)]
  rw [t1, t2, t3, t4, t5, Int.mul_add, Int.mul_add]
  exact (int_add_cancel_sub (a * (a * (x * x)) + a * (2 * b * x * y))
    ((b * b) * (y * y)) (a * (c * (y * y)))).symm

/-- `schur-2x2-lower` (cleared denominator): `(a*c - b^2)*y^2 ≤ a * (a*x^2 + 2*b*x*y + c*y^2)`. -/
theorem rule_schur_2x2_lower_cleared (a b c x y : Int) :
    (a * c - b * b) * (y * y) ≤ a * (a * (x * x) + 2 * b * x * y + c * (y * y)) := by
  rw [schur_2x2_identity]
  have hsq : (0 : Int) ≤ (a * x + b * y) * (a * x + b * y) := int_sq_nonneg (a * x + b * y)
  have h := Int.add_le_add_right hsq ((a * c - b * b) * (y * y))
  rw [Int.zero_add] at h
  exact h

/-- `schur-2x2-psd`: `a > 0 → 0 ≤ a*c - b^2 → 0 ≤ a*x^2 + 2*b*x*y + c*y^2`. -/
theorem rule_schur_2x2_psd {a b c : Int} (ha : (0 : Int) < a)
    (hdet : (0 : Int) ≤ a * c - b * b) (x y : Int) :
    (0 : Int) ≤ a * (x * x) + 2 * b * x * y + c * (y * y) := by
  have h1 : (0 : Int) ≤ (a * c - b * b) * (y * y) := int_mul_nonneg hdet (int_sq_nonneg y)
  have h2 := Int.le_trans h1 (rule_schur_2x2_lower_cleared a b c x y)
  exact int_nonneg_of_mul_nonneg_left ha h2

/-- `le-add-nonneg-right`: `0 ≤ y → x ≤ x + y`. -/
theorem rule_le_add_nonneg_right {x y : Int} (hy : (0 : Int) ≤ y) : x ≤ x + y := by
  have h := Int.add_le_add_left hy x
  rw [Int.add_zero] at h
  exact h

/-- `sub-nonneg-le-self`: `0 ≤ y → x - y ≤ x`. -/
theorem rule_sub_nonneg_le_self {x y : Int} (hy : (0 : Int) ≤ y) : x - y ≤ x := by
  have h : -y ≤ (0 : Int) := Int.neg_le_neg hy
  have h2 := Int.add_le_add_left h x
  rw [Int.add_zero, ← Int.sub_eq_add_neg] at h2
  exact h2

/-! ### 2. Contextual Lifting Rules (`preorder.rs:1027-1192`) -/

/-- `add-mono-left`: `a ≤ b → a + c ≤ b + c`. -/
theorem rule_add_mono_left {a b : Int} (c : Int) (h : a ≤ b) : a + c ≤ b + c :=
  Int.add_le_add_right h c

/-- `add-mono-right`: `a ≤ b → c + a ≤ c + b`. -/
theorem rule_add_mono_right {a b : Int} (c : Int) (h : a ≤ b) : c + a ≤ c + b :=
  Int.add_le_add_left h c

/-- `sub-mono-left`: `a ≤ b → a - c ≤ b - c`. -/
theorem rule_sub_mono_left {a b : Int} (c : Int) (h : a ≤ b) : a - c ≤ b - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact Int.add_le_add_right h (-c)

/-- `sub-antimono-right`: `a ≤ b → c - b ≤ c - a`. -/
theorem rule_sub_antimono_right {a b : Int} (c : Int) (h : a ≤ b) : c - b ≤ c - a := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact Int.add_le_add_left (Int.neg_le_neg h) c

/-- `neg-antimono`: `a ≤ b → -b ≤ -a`. -/
theorem rule_neg_antimono {a b : Int} (h : a ≤ b) : -b ≤ -a :=
  Int.neg_le_neg h

/-- `mul-nonneg-left`: `0 ≤ c → a ≤ b → c * a ≤ c * b`. -/
theorem rule_mul_nonneg_left {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  int_mul_le_mul_of_nonneg_left hc h

/-- `mul-nonneg-right`: `0 ≤ c → a ≤ b → a * c ≤ b * c`. -/
theorem rule_mul_nonneg_right {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) : a * c ≤ b * c :=
  int_mul_le_mul_of_nonneg_right hc h

/-- `div-pos-left` (cleared denominator): `0 < d → a * d ≤ b * d → a ≤ b`. -/
theorem rule_div_pos_left_cleared {a b d : Int} (hd : (0 : Int) < d) (h : a * d ≤ b * d) :
    a ≤ b :=
  int_le_of_mul_le_mul_right hd h

/-- Exact equivalence for cleared-denominator positive division monotonicity. -/
theorem rule_div_pos_cleared_iff {a b d : Int} (hd : (0 : Int) < d) :
    a ≤ b ↔ a * d ≤ b * d :=
  ⟨int_mul_le_mul_of_nonneg_right (Int.le_of_lt hd), int_le_of_mul_le_mul_right hd⟩

/-! ### 3. Proof-Witness-Tagged Preorder Step & BFS Path Soundness (`preorder.rs:401-447`) -/

/-- Exact rule tag mirroring `preorder.rs` base rules and contextual lifting prefixes. -/
inductive PreorderRule where
  | refl
  | signNonNeg
  | sqNonNeg
  | absNonNeg
  | leAbsSelf
  | negLeAbs
  | absTriangle
  | absSubTriangle
  | young2ab
  | youngNeg2ab
  | leAddNonNegRight
  | subNonNegLeSelf
  | addMonoLeft (sub : PreorderRule)
  | addMonoRight (sub : PreorderRule)
  | subMonoLeft (sub : PreorderRule)
  | subAntimonoRight (sub : PreorderRule)
  | negAntimono (sub : PreorderRule)
  | mulNonNegLeft (sub : PreorderRule)
  | mulNonNegRight (sub : PreorderRule)
  deriving DecidableEq, Repr


private def isZeroExpr : SExpr → Bool
  | .num (Int.ofNat 0) => true
  | .num (Int.ofNat (Nat.succ _)) => false
  | .num (Int.negSucc _) => false
  | .sym _ => false
  | .sq _ => false
  | .abs _ => false
  | .add _ _ => false
  | .mul _ _ => false
  | .pow _ _ => false
  | .neg _ => false
  | .sub _ _ => false

private theorem isZeroExpr_sound {e : SExpr} (h : isZeroExpr e = true) : e = .num 0 := by
  cases e with
  | num c =>
    cases c with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ _ => exact Bool.noConfusion h
    | negSucc _ => exact Bool.noConfusion h
  | sym _ => exact Bool.noConfusion h
  | sq _ => exact Bool.noConfusion h
  | abs _ => exact Bool.noConfusion h
  | add _ _ => exact Bool.noConfusion h
  | mul _ _ => exact Bool.noConfusion h
  | pow _ _ => exact Bool.noConfusion h
  | neg _ => exact Bool.noConfusion h
  | sub _ _ => exact Bool.noConfusion h

private def asSq : SExpr → Option SExpr
  | .sq a => some a
  | .num _ => none
  | .sym _ => none
  | .abs _ => none
  | .add _ _ => none
  | .mul _ _ => none
  | .pow _ _ => none
  | .neg _ => none
  | .sub _ _ => none

private theorem asSq_sound {e a : SExpr} (h : asSq e = some a) : e = .sq a := by
  cases e with
  | sq x => exact congrArg SExpr.sq (Option.some.inj h)
  | num _ => cases h
  | sym _ => cases h
  | abs _ => cases h
  | add _ _ => cases h
  | mul _ _ => cases h
  | pow _ _ => cases h
  | neg _ => cases h
  | sub _ _ => cases h

private def asAbs : SExpr → Option SExpr
  | .abs a => some a
  | .num _ => none
  | .sym _ => none
  | .sq _ => none
  | .add _ _ => none
  | .mul _ _ => none
  | .pow _ _ => none
  | .neg _ => none
  | .sub _ _ => none

private theorem asAbs_sound {e a : SExpr} (h : asAbs e = some a) : e = .abs a := by
  cases e with
  | abs x => exact congrArg SExpr.abs (Option.some.inj h)
  | num _ => cases h
  | sym _ => cases h
  | sq _ => cases h
  | add _ _ => cases h
  | mul _ _ => cases h
  | pow _ _ => cases h
  | neg _ => cases h
  | sub _ _ => cases h

private def asNeg : SExpr → Option SExpr
  | .neg a => some a
  | .num _ => none
  | .sym _ => none
  | .sq _ => none
  | .abs _ => none
  | .add _ _ => none
  | .mul _ _ => none
  | .pow _ _ => none
  | .sub _ _ => none

private theorem asNeg_sound {e a : SExpr} (h : asNeg e = some a) : e = .neg a := by
  cases e with
  | neg x => exact congrArg SExpr.neg (Option.some.inj h)
  | num _ => cases h
  | sym _ => cases h
  | sq _ => cases h
  | abs _ => cases h
  | add _ _ => cases h
  | mul _ _ => cases h
  | pow _ _ => cases h
  | sub _ _ => cases h

private def asAdd : SExpr → Option (SExpr × SExpr)
  | .add a b => some (a, b)
  | .num _ => none
  | .sym _ => none
  | .sq _ => none
  | .abs _ => none
  | .mul _ _ => none
  | .pow _ _ => none
  | .neg _ => none
  | .sub _ _ => none

private theorem asAdd_sound {e a b : SExpr} (h : asAdd e = some (a, b)) : e = .add a b := by
  cases e with
  | add x y =>
    cases Option.some.inj h; rfl
  | num _ => cases h
  | sym _ => cases h
  | sq _ => cases h
  | abs _ => cases h
  | mul _ _ => cases h
  | pow _ _ => cases h
  | neg _ => cases h
  | sub _ _ => cases h

private def asSub : SExpr → Option (SExpr × SExpr)
  | .sub a b => some (a, b)
  | .num _ => none
  | .sym _ => none
  | .sq _ => none
  | .abs _ => none
  | .add _ _ => none
  | .mul _ _ => none
  | .pow _ _ => none
  | .neg _ => none

private theorem asSub_sound {e a b : SExpr} (h : asSub e = some (a, b)) : e = .sub a b := by
  cases e with
  | sub x y =>
    cases Option.some.inj h; rfl
  | num _ => cases h
  | sym _ => cases h
  | sq _ => cases h
  | abs _ => cases h
  | add _ _ => cases h
  | mul _ _ => cases h
  | pow _ _ => cases h
  | neg _ => cases h

private def asMul : SExpr → Option (SExpr × SExpr)
  | .mul a b => some (a, b)
  | .num _ => none
  | .sym _ => none
  | .sq _ => none
  | .abs _ => none
  | .add _ _ => none
  | .pow _ _ => none
  | .neg _ => none
  | .sub _ _ => none

private theorem asMul_sound {e a b : SExpr} (h : asMul e = some (a, b)) : e = .mul a b := by
  cases e with
  | mul x y =>
    cases Option.some.inj h; rfl
  | num _ => cases h
  | sym _ => cases h
  | sq _ => cases h
  | abs _ => cases h
  | add _ _ => cases h
  | pow _ _ => cases h
  | neg _ => cases h
  | sub _ _ => cases h

private def isTwoExpr : SExpr → Bool
  | .num (Int.ofNat 2) => true
  | .num (Int.ofNat 0) => false
  | .num (Int.ofNat 1) => false
  | .num (Int.ofNat (Nat.succ (Nat.succ (Nat.succ _)))) => false
  | .num (Int.negSucc _) => false
  | .sym _ => false
  | .sq _ => false
  | .abs _ => false
  | .add _ _ => false
  | .mul _ _ => false
  | .pow _ _ => false
  | .neg _ => false
  | .sub _ _ => false

private theorem isTwoExpr_sound {e : SExpr} (h : isTwoExpr e = true) : e = .num 2 := by
  cases e with
  | num c =>
    cases c with
    | ofNat k =>
      cases k with
      | zero => exact Bool.noConfusion h
      | succ k1 =>
        cases k1 with
        | zero => exact Bool.noConfusion h
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ _ => exact Bool.noConfusion h
    | negSucc _ => exact Bool.noConfusion h
  | sym _ => exact Bool.noConfusion h
  | sq _ => exact Bool.noConfusion h
  | abs _ => exact Bool.noConfusion h
  | add _ _ => exact Bool.noConfusion h
  | mul _ _ => exact Bool.noConfusion h
  | pow _ _ => exact Bool.noConfusion h
  | neg _ => exact Bool.noConfusion h
  | sub _ _ => exact Bool.noConfusion h

private def asTwoMulPair (e : SExpr) : Option (SExpr × SExpr) :=
  match asMul e with
  | none => none
  | some (k, ab) =>
    if isTwoExpr k then asMul ab else none

private theorem asTwoMulPair_sound {e a b : SExpr} (h : asTwoMulPair e = some (a, b)) :
    e = .mul (.num 2) (.mul a b) := by
  unfold asTwoMulPair at h
  cases hm : asMul e with
  | none => rw [hm] at h; cases h
  | some p =>
    cases p with
    | mk k ab =>
      rw [hm] at h
      dsimp only at h
      cases h2 : isTwoExpr k with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        have he := asMul_sound hm
        have hk := isTwoExpr_sound h2
        have hab := asMul_sound h
        rw [he, hk, hab]

private def asSumSq (e : SExpr) : Option (SExpr × SExpr) :=
  match asAdd e with
  | none => none
  | some (s1, s2) =>
    match asSq s1, asSq s2 with
    | some a, some b => some (a, b)
    | some _, none => none
    | none, _ => none

private theorem asSumSq_sound {e a b : SExpr} (h : asSumSq e = some (a, b)) :
    e = .add (.sq a) (.sq b) := by
  unfold asSumSq at h
  cases ha : asAdd e with
  | none => rw [ha] at h; cases h
  | some p =>
    cases p with
    | mk s1 s2 =>
      rw [ha] at h
      dsimp only at h
      cases h1 : asSq s1 with
      | none => rw [h1] at h; cases h
      | some x =>
        rw [h1] at h
        cases h2 : asSq s2 with
        | none => rw [h2] at h; cases h
        | some y =>
          rw [h2] at h
          dsimp only at h
          cases Option.some.inj h
          rw [asAdd_sound ha, asSq_sound h1, asSq_sound h2]

private def asSumAbs (e : SExpr) : Option (SExpr × SExpr) :=
  match asAdd e with
  | none => none
  | some (s1, s2) =>
    match asAbs s1, asAbs s2 with
    | some a, some b => some (a, b)
    | some _, none => none
    | none, _ => none

private theorem asSumAbs_sound {e a b : SExpr} (h : asSumAbs e = some (a, b)) :
    e = .add (.abs a) (.abs b) := by
  unfold asSumAbs at h
  cases ha : asAdd e with
  | none => rw [ha] at h; cases h
  | some p =>
    cases p with
    | mk s1 s2 =>
      rw [ha] at h
      dsimp only at h
      cases h1 : asAbs s1 with
      | none => rw [h1] at h; cases h
      | some x =>
        rw [h1] at h
        cases h2 : asAbs s2 with
        | none => rw [h2] at h; cases h
        | some y =>
          rw [h2] at h
          dsimp only at h
          cases Option.some.inj h
          rw [asAdd_sound ha, asAbs_sound h1, asAbs_sound h2]

/-- Executable wildcard-free 1-step preorder checker guided by the Rust rule trace (`0` Choice). -/
def checkRuleStep (ctx : SignCtx) (r : PreorderRule) (lhs rhs : SExpr) : Bool :=
  match r with
  | .refl => sexprEqb lhs rhs
  | .signNonNeg => isZeroExpr lhs && (evalSign ctx rhs).isNonNeg
  | .sqNonNeg =>
    isZeroExpr lhs &&
    match asSq rhs with
    | some _ => true
    | none => false
  | .absNonNeg =>
    isZeroExpr lhs &&
    match asAbs rhs with
    | some _ => true
    | none => false
  | .leAbsSelf =>
    match asAbs rhs with
    | some b => sexprEqb lhs b
    | none => false
  | .negLeAbs =>
    match asNeg lhs, asAbs rhs with
    | some a, some b => sexprEqb a b
    | some _, none => false
    | none, _ => false
  | .absTriangle =>
    match asAbs lhs, asSumAbs rhs with
    | some inner, some (c, d) =>
      match asAdd inner with
      | some (a, b) => sexprEqb a c && sexprEqb b d
      | none => false
    | some _, none => false
    | none, _ => false
  | .absSubTriangle =>
    match asAbs lhs, asSumAbs rhs with
    | some inner, some (c, d) =>
      match asSub inner with
      | some (a, b) => sexprEqb a c && sexprEqb b d
      | none => false
    | some _, none => false
    | none, _ => false
  | .young2ab =>
    match asTwoMulPair lhs, asSumSq rhs with
    | some (a, b), some (c, d) => sexprEqb a c && sexprEqb b d
    | some _, none => false
    | none, _ => false
  | .youngNeg2ab =>
    match asNeg lhs, asSumSq rhs with
    | some inner, some (c, d) =>
      match asTwoMulPair inner with
      | some (a, b) => sexprEqb a c && sexprEqb b d
      | none => false
    | some _, none => false
    | none, _ => false
  | .leAddNonNegRight =>
    match asAdd rhs with
    | some (b, c) => sexprEqb lhs b && (evalSign ctx c).isNonNeg
    | none => false
  | .subNonNegLeSelf =>
    match asSub lhs with
    | some (a, b) => sexprEqb a rhs && (evalSign ctx b).isNonNeg
    | none => false
  | .addMonoLeft sub =>
    match asAdd lhs, asAdd rhs with
    | some (a, b), some (c, d) => sexprEqb b d && checkRuleStep ctx sub a c
    | some _, none => false
    | none, _ => false
  | .addMonoRight sub =>
    match asAdd lhs, asAdd rhs with
    | some (a, b), some (c, d) => sexprEqb a c && checkRuleStep ctx sub b d
    | some _, none => false
    | none, _ => false
  | .subMonoLeft sub =>
    match asSub lhs, asSub rhs with
    | some (a, b), some (c, d) => sexprEqb b d && checkRuleStep ctx sub a c
    | some _, none => false
    | none, _ => false
  | .subAntimonoRight sub =>
    match asSub lhs, asSub rhs with
    | some (a, b), some (c, d) => sexprEqb a c && checkRuleStep ctx sub d b
    | some _, none => false
    | none, _ => false
  | .negAntimono sub =>
    match asNeg lhs, asNeg rhs with
    | some a, some b => checkRuleStep ctx sub b a
    | some _, none => false
    | none, _ => false
  | .mulNonNegLeft sub =>
    match asMul lhs, asMul rhs with
    | some (a, b), some (c, d) =>
      sexprEqb a c && (evalSign ctx a).isNonNeg && checkRuleStep ctx sub b d
    | some _, none => false
    | none, _ => false
  | .mulNonNegRight sub =>
    match asMul lhs, asMul rhs with
    | some (a, b), some (c, d) =>
      sexprEqb b d && (evalSign ctx b).isNonNeg && checkRuleStep ctx sub a c
    | some _, none => false
    | none, _ => false

/-- Executable BFS path certificate verifier for `start = e_0 ≤ e_1 ≤ ... ≤ e_k = goal`. -/
def checkBfsPath (ctx : SignCtx) : SExpr → List (PreorderRule × SExpr) → SExpr → Bool
  | cur, [], goal => sexprEqb cur goal
  | cur, (r, nxt) :: rest, goal => checkRuleStep ctx r cur nxt && checkBfsPath ctx nxt rest goal

theorem checkRuleStep_sound (ctx : SignCtx) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ (r : PreorderRule) (lhs rhs : SExpr),
      checkRuleStep ctx r lhs rhs = true → evalExpr env lhs ≤ evalExpr env rhs
  | .refl, lhs, rhs, h => by
    have heq : lhs = rhs := sexprEqb_eq h
    rw [heq]
    exact Int.le_refl _
  | .signNonNeg, lhs, rhs, h => by
    unfold checkRuleStep at h
    rw [isZeroExpr_sound (bool_and_left h)]
    exact evalSign_isNonNeg_imp_nonNeg hctx (bool_and_right h)
  | .sqNonNeg, lhs, rhs, h => by
    unfold checkRuleStep at h
    rw [isZeroExpr_sound (bool_and_left h)]
    have hr := bool_and_right h
    cases hs : asSq rhs with
    | none => rw [hs] at hr; exact Bool.noConfusion hr
    | some a =>
      rw [asSq_sound hs]
      exact rule_sq_nonneg (evalExpr env a)
  | .absNonNeg, lhs, rhs, h => by
    unfold checkRuleStep at h
    rw [isZeroExpr_sound (bool_and_left h)]
    have hr := bool_and_right h
    cases ha : asAbs rhs with
    | none => rw [ha] at hr; exact Bool.noConfusion hr
    | some a =>
      rw [asAbs_sound ha]
      exact rule_abs_nonneg (evalExpr env a)
  | .leAbsSelf, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases ha : asAbs rhs with
    | none => rw [ha] at h; exact Bool.noConfusion h
    | some b =>
      rw [ha] at h
      rw [asAbs_sound ha, sexprEqb_eq h]
      exact rule_le_abs_self (evalExpr env b)
  | .negLeAbs, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hn : asNeg lhs with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some a =>
      rw [hn] at h
      cases ha : asAbs rhs with
      | none => rw [ha] at h; exact Bool.noConfusion h
      | some b =>
        rw [ha] at h
        rw [asNeg_sound hn, asAbs_sound ha, sexprEqb_eq h]
        exact rule_neg_le_abs (evalExpr env b)
  | .absTriangle, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asAbs lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some inner =>
      rw [hl] at h
      cases hr : asSumAbs rhs with
      | none => rw [hr] at h; exact Bool.noConfusion h
      | some cd =>
        cases cd with
        | mk c d =>
          rw [hr] at h
          dsimp only at h
          cases hi : asAdd inner with
          | none => rw [hi] at h; exact Bool.noConfusion h
          | some ab =>
            cases ab with
            | mk a b =>
              rw [hi] at h
              rw [asAbs_sound hl, asAdd_sound hi, asSumAbs_sound hr,
                  sexprEqb_eq (bool_and_left h), sexprEqb_eq (bool_and_right h)]
              exact rule_abs_triangle (evalExpr env c) (evalExpr env d)
  | .absSubTriangle, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asAbs lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some inner =>
      rw [hl] at h
      cases hr : asSumAbs rhs with
      | none => rw [hr] at h; exact Bool.noConfusion h
      | some cd =>
        cases cd with
        | mk c d =>
          rw [hr] at h
          dsimp only at h
          cases hi : asSub inner with
          | none => rw [hi] at h; exact Bool.noConfusion h
          | some ab =>
            cases ab with
            | mk a b =>
              rw [hi] at h
              rw [asAbs_sound hl, asSub_sound hi, asSumAbs_sound hr,
                  sexprEqb_eq (bool_and_left h), sexprEqb_eq (bool_and_right h)]
              exact rule_abs_sub_triangle (evalExpr env c) (evalExpr env d)
  | .young2ab, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asTwoMulPair lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some ab =>
      cases ab with
      | mk a b =>
        rw [hl] at h
        cases hr : asSumSq rhs with
        | none => rw [hr] at h; exact Bool.noConfusion h
        | some cd =>
          cases cd with
          | mk c d =>
            rw [hr] at h
            rw [asTwoMulPair_sound hl, asSumSq_sound hr,
                sexprEqb_eq (bool_and_left h), sexprEqb_eq (bool_and_right h)]
            change 2 * (evalExpr env c * evalExpr env d) ≤
              evalExpr env c * evalExpr env c + evalExpr env d * evalExpr env d
            rw [← Int.mul_assoc]
            exact rule_young_2ab (evalExpr env c) (evalExpr env d)
  | .youngNeg2ab, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hn : asNeg lhs with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some inner =>
      rw [hn] at h
      cases hr : asSumSq rhs with
      | none => rw [hr] at h; exact Bool.noConfusion h
      | some cd =>
        cases cd with
        | mk c d =>
          rw [hr] at h
          dsimp only at h
          cases hi : asTwoMulPair inner with
          | none => rw [hi] at h; exact Bool.noConfusion h
          | some ab =>
            cases ab with
            | mk a b =>
              rw [hi] at h
              rw [asNeg_sound hn, asTwoMulPair_sound hi, asSumSq_sound hr,
                  sexprEqb_eq (bool_and_left h), sexprEqb_eq (bool_and_right h)]
              change -(2 * (evalExpr env c * evalExpr env d)) ≤
                evalExpr env c * evalExpr env c + evalExpr env d * evalExpr env d
              rw [← Int.mul_assoc]
              exact rule_young_neg_2ab (evalExpr env c) (evalExpr env d)
  | .leAddNonNegRight, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hr : asAdd rhs with
    | none => rw [hr] at h; exact Bool.noConfusion h
    | some bc =>
      cases bc with
      | mk b c =>
        rw [hr] at h
        rw [asAdd_sound hr, sexprEqb_eq (bool_and_left h)]
        exact rule_le_add_nonneg_right (evalSign_isNonNeg_imp_nonNeg hctx (bool_and_right h))
  | .subNonNegLeSelf, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asSub lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some ab =>
      cases ab with
      | mk a b =>
        rw [hl] at h
        rw [asSub_sound hl, sexprEqb_eq (bool_and_left h)]
        exact rule_sub_nonneg_le_self (evalSign_isNonNeg_imp_nonNeg hctx (bool_and_right h))
  | .addMonoLeft sub, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asAdd lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some ab =>
      cases ab with
      | mk a b =>
        rw [hl] at h
        cases hr : asAdd rhs with
        | none => rw [hr] at h; exact Bool.noConfusion h
        | some cd =>
          cases cd with
          | mk c d =>
            rw [hr] at h
            rw [asAdd_sound hl, asAdd_sound hr, sexprEqb_eq (bool_and_left h)]
            exact rule_add_mono_left (evalExpr env d)
              (checkRuleStep_sound ctx env hctx sub a c (bool_and_right h))
  | .addMonoRight sub, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asAdd lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some ab =>
      cases ab with
      | mk a b =>
        rw [hl] at h
        cases hr : asAdd rhs with
        | none => rw [hr] at h; exact Bool.noConfusion h
        | some cd =>
          cases cd with
          | mk c d =>
            rw [hr] at h
            rw [asAdd_sound hl, asAdd_sound hr, sexprEqb_eq (bool_and_left h)]
            exact rule_add_mono_right (evalExpr env c)
              (checkRuleStep_sound ctx env hctx sub b d (bool_and_right h))
  | .subMonoLeft sub, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asSub lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some ab =>
      cases ab with
      | mk a b =>
        rw [hl] at h
        cases hr : asSub rhs with
        | none => rw [hr] at h; exact Bool.noConfusion h
        | some cd =>
          cases cd with
          | mk c d =>
            rw [hr] at h
            rw [asSub_sound hl, asSub_sound hr, sexprEqb_eq (bool_and_left h)]
            exact rule_sub_mono_left (evalExpr env d)
              (checkRuleStep_sound ctx env hctx sub a c (bool_and_right h))
  | .subAntimonoRight sub, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asSub lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some ab =>
      cases ab with
      | mk a b =>
        rw [hl] at h
        cases hr : asSub rhs with
        | none => rw [hr] at h; exact Bool.noConfusion h
        | some cd =>
          cases cd with
          | mk c d =>
            rw [hr] at h
            rw [asSub_sound hl, asSub_sound hr, sexprEqb_eq (bool_and_left h)]
            exact rule_sub_antimono_right (evalExpr env c)
              (checkRuleStep_sound ctx env hctx sub d b (bool_and_right h))
  | .negAntimono sub, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asNeg lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some a =>
      rw [hl] at h
      cases hr : asNeg rhs with
      | none => rw [hr] at h; exact Bool.noConfusion h
      | some b =>
        rw [hr] at h
        rw [asNeg_sound hl, asNeg_sound hr]
        exact rule_neg_antimono (checkRuleStep_sound ctx env hctx sub b a h)
  | .mulNonNegLeft sub, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asMul lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some ab =>
      cases ab with
      | mk a b =>
        rw [hl] at h
        cases hr : asMul rhs with
        | none => rw [hr] at h; exact Bool.noConfusion h
        | some cd =>
          cases cd with
          | mk c d =>
            rw [hr] at h
            have hleft := bool_and_left h
            have ha := sexprEqb_eq (bool_and_left hleft)
            have hnn := evalSign_isNonNeg_imp_nonNeg hctx (bool_and_right hleft)
            rw [asMul_sound hl, asMul_sound hr, ha]
            rw [ha] at hnn
            exact rule_mul_nonneg_left hnn
              (checkRuleStep_sound ctx env hctx sub b d (bool_and_right h))
  | .mulNonNegRight sub, lhs, rhs, h => by
    unfold checkRuleStep at h
    cases hl : asMul lhs with
    | none => rw [hl] at h; exact Bool.noConfusion h
    | some ab =>
      cases ab with
      | mk a b =>
        rw [hl] at h
        cases hr : asMul rhs with
        | none => rw [hr] at h; exact Bool.noConfusion h
        | some cd =>
          cases cd with
          | mk c d =>
            rw [hr] at h
            have hleft := bool_and_left h
            have hb := sexprEqb_eq (bool_and_left hleft)
            have hnn := evalSign_isNonNeg_imp_nonNeg hctx (bool_and_right hleft)
            rw [asMul_sound hl, asMul_sound hr, hb]
            rw [hb] at hnn
            exact rule_mul_nonneg_right hnn
              (checkRuleStep_sound ctx env hctx sub a c (bool_and_right h))

/-- Inductive soundness of arbitrary-length BFS preorder paths extracted from `preorder.rs`. -/
theorem bfs_path_sound (ctx : SignCtx) (env : Nat → Int) (hctx : CtxSound ctx env) :
    ∀ (steps : List (PreorderRule × SExpr)) (start goal : SExpr),
      checkBfsPath ctx start steps goal = true → evalExpr env start ≤ evalExpr env goal
  | [], start, goal, h => by
    have heq : start = goal := sexprEqb_eq h
    rw [heq]
    exact Int.le_refl _
  | (r, nxt) :: rest, start, goal, h => by
    have h1 := checkRuleStep_sound ctx env hctx r start nxt (bool_and_left h)
    have h2 := bfs_path_sound ctx env hctx rest nxt goal (bool_and_right h)
    exact Int.le_trans h1 h2

/-- Reflexivity of empty BFS paths. -/
theorem bfs_path_refl (ctx : SignCtx) (e : SExpr) :
    checkBfsPath ctx e [] e = true :=
  sexprEqb_refl e

/-- Transitive composition of two verified BFS preorder paths. -/
theorem bfs_path_append (ctx : SignCtx) :
    ∀ (p1 p2 : List (PreorderRule × SExpr)) (a b c : SExpr),
      checkBfsPath ctx a p1 b = true →
      checkBfsPath ctx b p2 c = true →
      checkBfsPath ctx a (p1 ++ p2) c = true
  | [], p2, a, b, c, h1, h2 => by
    have hab : a = b := sexprEqb_eq h1
    rw [hab]
    exact h2
  | (r, nxt) :: rest, p2, a, b, c, h1, h2 => by
    change checkRuleStep ctx r a nxt && checkBfsPath ctx nxt (rest ++ p2) c = true
    have hr := bool_and_left h1
    have hrest := bfs_path_append ctx rest p2 nxt b c (bool_and_right h1) h2
    rw [hr, hrest]
    rfl

end NeuralDecompileCert
