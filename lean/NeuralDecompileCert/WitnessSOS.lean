/-
  NeuralDecompileCert.WitnessSOS — Pure-Init Lean 4.37.0 Exact Algebraic SOS,
  Z[sqrt(2)] Silver Pivots, 2x2 Bottcher-Wenzel, 3x3 Sylvester & Heavy-Ball Acceleration.

  Mirrors NeuralDecompile's flagship symbolic discoveries without Mathlib4:
    1. Artin 17th-problem 3-square Motzkin SOS identity & global nonnegativity
    2. Sharp cleared-denominator Nesbitt SOS (`a, b, c > 0`)
    3. Traceless & trace-shifted 4-scaled 2x2 Bottcher-Wenzel integer SOS
    4. 2x2 Schur & 3x3 Sylvester LDL^T PSD certificates
    5. Exact `ZSqrt2` ring `(a, b)` with norm positivity for Altschuler-Parrilo T=3 Silver pivots
    6. Cleared-denominator Polyak Heavy-Ball strict acceleration over optimal GD & Lyapunov PSD

  Zero Mathlib4, zero `Classical.choice`, zero `sorryAx`, zero `native_decide`, zero `grind`.
-/
import NeuralDecompileCert.SignLattice
import NeuralDecompileCert.PreorderSoundness

namespace NeuralDecompileCert

/-! ### Internal Constructive Ring Helpers -/

private theorem int_add_swap (x y z w : Int) : (x + y) + (z + w) = (x + z) + (y + w) := by
  rw [Int.add_assoc x y (z + w), ← Int.add_assoc y z w, Int.add_comm y z,
      Int.add_assoc z y w, ← Int.add_assoc x z (y + w)]

private theorem int_two_mul_w (x : Int) : (2 : Int) * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, Int.add_mul, Int.one_mul]

private theorem int_three_mul (x : Int) : (3 : Int) * x = x + x + x := by
  have h3 : (3 : Int) = 1 + 1 + 1 := rfl
  rw [h3, Int.add_mul, Int.add_mul, Int.one_mul]

private theorem int_four_mul (x : Int) : (4 : Int) * x = (2 : Int) * ((2 : Int) * x) := by
  have h4 : (4 : Int) = 2 * 2 := rfl
  rw [h4, Int.mul_assoc]

private theorem int_sq_sub (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_neg]
  rw [Int.add_assoc (a * a) (-(a * b)) (-(a * b) + b * b)]
  rw [← Int.add_assoc (-(a * b)) (-(a * b)) (b * b)]
  have h2ab : -(a * b) + -(a * b) = -(2 * a * b) := by
    rw [← Int.neg_add, ← int_two_mul_w (a * b), ← Int.mul_assoc]
  rw [h2ab, ← Int.add_assoc]

private theorem int_sq_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  rw [Int.add_assoc (a * a) (a * b) (a * b + b * b)]
  rw [← Int.add_assoc (a * b) (a * b) (b * b)]
  rw [← int_two_mul_w (a * b), ← Int.mul_assoc, ← Int.add_assoc]

private theorem int_sq_diff (a b : Int) : a * a - b * b = (a - b) * (a + b) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  rw [Int.sub_eq_add_neg (a := a * a + a * b), Int.neg_add,
      Int.add_assoc (a * a) (a * b) (-(a * b) + -(b * b)),
      ← Int.add_assoc (a * b) (-(a * b)) (-(b * b)), Int.add_right_neg, Int.zero_add,
      ← Int.sub_eq_add_neg]

private theorem int_add_sub_cancel (p q : Int) : p + q - q = p := by
  rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_right_neg, Int.add_zero]

private theorem int_sub_add_cancel (p q : Int) : p - q + q = p := by
  rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : (0 : Int) < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ m =>
      change (0 : Int) < Int.ofNat ((m + 1) * (m + 1))
      exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.zero_lt_succ m) (Nat.zero_lt_succ m))
  | negSucc n =>
    change (0 : Int) < Int.ofNat ((n + 1) * (n + 1))
    exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n))

/-! ### 1. Artin 17th-Problem 3-Square Motzkin SOS Certificate -/

/-- Motzkin polynomial `M(x, y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1`. -/
def motzkinPoly (x y : Int) : Int :=
  x * x * x * x * (y * y) + x * x * (y * y * y * y) - 3 * (x * x) * (y * y) + 1

/-- Artin 3-square SOS witness for `(x^2 + y^2) * M(x, y)`. -/
def motzkinArtinSos (x y : Int) : Int :=
  (x * x * y - y) * (x * x * y - y) +
  (x * y * y - x) * (x * y * y - x) +
  (x * y * (x * x + y * y - 2)) * (x * y * (x * x + y * y - 2))

private theorem motzkin_reduced_identity (X Y : Int) :
    (X + Y) * (X * X * Y + X * (Y * Y) - 3 * X * Y + 1) =
      Y * ((X - 1) * (X - 1)) + X * ((Y - 1) * (Y - 1)) +
      (X * Y) * ((X + Y - 2) * (X + Y - 2)) := by
  -- Proof by direct expansion in terms of X, Y (degree 3)
  have h1 : (X - 1) * (X - 1) = X * X - 2 * X + 1 := by
    rw [int_sq_sub X 1, Int.mul_one, Int.mul_one]
  have h2 : (Y - 1) * (Y - 1) = Y * Y - 2 * Y + 1 := by
    rw [int_sq_sub Y 1, Int.mul_one, Int.mul_one]
  have h3 : (X + Y - 2) * (X + Y - 2) =
      (X * X + 2 * X * Y + Y * Y) - 4 * X - 4 * Y + 4 := by
    rw [int_sq_sub (X + Y) 2, int_sq_add X Y]
    have hm : 2 * (X + Y) * 2 = 4 * X + 4 * Y := by
      rw [Int.mul_comm (2 * (X + Y)) 2, ← Int.mul_assoc 2 2 (X + Y)]
      have h22 : (2 : Int) * 2 = 4 := rfl
      rw [h22, Int.mul_add]
    have h44 : (2 : Int) * 2 = 4 := rfl
    rw [hm, h44, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc,
        ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]
  rw [h1, h2, h3]
  -- Expand LHS: (X+Y)*(X^2*Y + X*Y^2 - 3*X*Y + 1)
  --   = X^3*Y + 2*X^2*Y^2 + X*Y^3 - 3*X^2*Y - 3*X*Y^2 + X + Y
  -- Expand RHS:
  --   Y*(X^2 - 2X + 1) + X*(Y^2 - 2Y + 1) + XY*(X^2 + 2XY + Y^2 - 4X - 4Y + 4)
  --   = (X^2*Y - 2XY + Y) + (X*Y^2 - 2XY + X) + (X^3*Y + 2*X^2*Y^2 + X*Y^3 - 4*X^2*Y - 4*X*Y^2 + 4XY)
  --   = X^3*Y + 2*X^2*Y^2 + X*Y^3 - 3*X^2*Y - 3*X*Y^2 + X + Y
  have hLHS :
      (X + Y) * (X * X * Y + X * (Y * Y) - 3 * X * Y + 1) =
        ((X * X * X * Y + 2 * (X * X) * (Y * Y) + X * (Y * Y * Y)) + (X + Y)) -
        (3 * (X * X) * Y + 3 * X * (Y * Y)) := by
    rw [Int.add_mul X Y, Int.mul_add X _ 1, Int.mul_add Y _ 1, Int.mul_one, Int.mul_one]
    rw [Int.mul_sub X, Int.mul_sub Y, Int.mul_add X, Int.mul_add Y]
    -- Normalize products
    have p1 : X * (X * X * Y) = X * X * X * Y := by
      rw [← Int.mul_assoc X (X * X) Y, ← Int.mul_assoc X X X]
    have p2 : X * (X * (Y * Y)) = (X * X) * (Y * Y) := by
      rw [← Int.mul_assoc X X (Y * Y)]
    have p3 : Y * (X * X * Y) = (X * X) * (Y * Y) := by
      rw [Int.mul_comm Y (X * X * Y), Int.mul_assoc (X * X) Y Y]
    have p4 : Y * (X * (Y * Y)) = X * (Y * Y * Y) := by
      rw [Int.mul_comm Y (X * (Y * Y)), Int.mul_assoc X (Y * Y) Y]
    have p5 : X * (3 * X * Y) = 3 * (X * X) * Y := by
      rw [← Int.mul_assoc X (3 * X) Y, ← Int.mul_assoc X 3 X, Int.mul_comm X 3, Int.mul_assoc 3 X X]
    have p6 : Y * (3 * X * Y) = 3 * X * (Y * Y) := by
      rw [Int.mul_comm Y (3 * X * Y), Int.mul_assoc (3 * X) Y Y]
    rw [p1, p2, p3, p4, p5, p6]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    rw [int_add_swap _ X _ Y]
    rw [int_add_swap (X * X * X * Y + (X * X) * (Y * Y)) (-(3 * (X * X) * Y))
        ((X * X) * (Y * Y) + X * (Y * Y * Y)) (-(3 * X * (Y * Y)))]
    rw [← Int.neg_add (a := 3 * (X * X) * Y) (b := 3 * X * (Y * Y))]
    rw [Int.add_assoc _ (-(3 * (X * X) * Y + 3 * X * (Y * Y))) (X + Y)]
    rw [Int.add_comm (-(3 * (X * X) * Y + 3 * X * (Y * Y))) (X + Y)]
    rw [← Int.add_assoc _ (X + Y) (-(3 * (X * X) * Y + 3 * X * (Y * Y)))]
    congr 1; congr 1
    rw [Int.add_assoc (X * X * X * Y) ((X * X) * (Y * Y)) ((X * X) * (Y * Y) + X * (Y * Y * Y))]
    rw [← Int.add_assoc ((X * X) * (Y * Y)) ((X * X) * (Y * Y)) (X * (Y * Y * Y))]
    rw [← int_two_mul_w ((X * X) * (Y * Y)), ← Int.mul_assoc 2 (X * X) (Y * Y), ← Int.add_assoc]
  have hRHS :
      Y * (X * X - 2 * X + 1) + X * (Y * Y - 2 * Y + 1) +
      (X * Y) * ((X * X + 2 * X * Y + Y * Y) - 4 * X - 4 * Y + 4) =
        ((X * X * X * Y + 2 * (X * X) * (Y * Y) + X * (Y * Y * Y)) + (X + Y)) -
        (3 * (X * X) * Y + 3 * X * (Y * Y)) := by
    rw [Int.mul_add Y _ 1, Int.mul_sub Y, Int.mul_one]
    rw [Int.mul_add X _ 1, Int.mul_sub X, Int.mul_one]
    rw [Int.mul_add (X * Y) _ 4, Int.mul_sub (X * Y), Int.mul_sub (X * Y),
        Int.mul_add (X * Y), Int.mul_add (X * Y)]
    have q1 : Y * (X * X) = (X * X) * Y := Int.mul_comm Y (X * X)
    have q2 : Y * (2 * X) = 2 * (X * Y) := by
      rw [Int.mul_comm Y (2 * X), Int.mul_assoc 2 X Y]
    have q3 : X * (2 * Y) = 2 * (X * Y) := by
      rw [← Int.mul_assoc X 2 Y, Int.mul_comm X 2, Int.mul_assoc 2 X Y]
    have q4 : (X * Y) * (X * X) = X * X * X * Y := by
      rw [Int.mul_comm (X * Y) (X * X), ← Int.mul_assoc (X * X) X Y]
    have q5 : (X * Y) * (2 * X * Y) = 2 * (X * X) * (Y * Y) := by
      rw [Int.mul_assoc 2 X Y, Int.mul_comm (X * Y) (2 * (X * Y)),
          Int.mul_assoc 2 (X * Y) (X * Y), int_mul4 X Y X Y, ← Int.mul_assoc]
    have q6 : (X * Y) * (Y * Y) = X * (Y * Y * Y) := by
      rw [Int.mul_assoc X Y (Y * Y), ← Int.mul_assoc Y Y Y]
    have q7 : (X * Y) * (4 * X) = 4 * (X * X) * Y := by
      rw [Int.mul_comm (X * Y) (4 * X), Int.mul_assoc 4 X (X * Y),
          ← Int.mul_assoc X X Y, ← Int.mul_assoc 4 (X * X) Y]
    have q8 : (X * Y) * (4 * Y) = 4 * X * (Y * Y) := by
      rw [Int.mul_comm (X * Y) (4 * Y), Int.mul_assoc 4 Y (X * Y),
          Int.mul_comm Y (X * Y), Int.mul_assoc X Y Y, ← Int.mul_assoc 4 X (Y * Y)]
    have q9 : (X * Y) * 4 = 4 * (X * Y) := Int.mul_comm (X * Y) 4
    rw [q1, q2, q3, q4, q5, q6, q7, q8, q9]
    -- Group terms:
    -- T1 = (X^2*Y - 2XY + Y) + (X*Y^2 - 2XY + X) = (X^2*Y + X*Y^2) + (X + Y) - 4XY
    -- T2 = (X^3*Y + 2X^2Y^2 + X*Y^3) - (4*X^2*Y + 4*X*Y^2) + 4XY
    -- T1 + T2 cancels 4XY and reduces (X^2*Y - 4*X^2*Y) = -3*X^2*Y, (X*Y^2 - 4*X*Y^2) = -3*X*Y^2
    have h42 : -(2 * (X * Y)) + -(2 * (X * Y)) = -(4 * (X * Y)) := by
      rw [← Int.neg_add, ← int_two_mul_w (2 * (X * Y)), ← int_four_mul (X * Y)]
    have hT1 :
        ((X * X) * Y - 2 * (X * Y) + Y) + (X * (Y * Y) - 2 * (X * Y) + X) =
          (((X * X) * Y + X * (Y * Y)) + (X + Y)) + -(4 * (X * Y)) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      rw [int_add_swap ((X * X) * Y + -(2 * (X * Y))) Y (X * (Y * Y) + -(2 * (X * Y))) X]
      rw [Int.add_comm Y X]
      rw [int_add_swap ((X * X) * Y) (-(2 * (X * Y))) (X * (Y * Y)) (-(2 * (X * Y)))]
      rw [h42, Int.add_assoc, Int.add_comm (-(4 * (X * Y))) (X + Y), ← Int.add_assoc]
    have hT2 :
        (X * X * X * Y + 2 * (X * X) * (Y * Y) + X * (Y * Y * Y) -
          4 * (X * X) * Y - 4 * X * (Y * Y) + 4 * (X * Y)) =
          ((X * X * X * Y + 2 * (X * X) * (Y * Y) + X * (Y * Y * Y)) +
            (-(4 * (X * X) * Y) + -(4 * X * (Y * Y)))) + 4 * (X * Y) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc _ (-(4 * (X * X) * Y)) (-(4 * X * (Y * Y)))]
    rw [hT1, hT2]
    rw [int_add_swap (((X * X) * Y + X * (Y * Y)) + (X + Y)) (-(4 * (X * Y)))
        ((X * X * X * Y + 2 * (X * X) * (Y * Y) + X * (Y * Y * Y)) +
          (-(4 * (X * X) * Y) + -(4 * X * (Y * Y)))) (4 * (X * Y))]
    rw [Int.add_left_neg, Int.add_zero]
    rw [int_add_swap ((X * X) * Y + X * (Y * Y)) (X + Y)
        (X * X * X * Y + 2 * (X * X) * (Y * Y) + X * (Y * Y * Y))
        (-(4 * (X * X) * Y) + -(4 * X * (Y * Y)))]
    rw [Int.add_comm ((X * X) * Y + X * (Y * Y)) (X * X * X * Y + 2 * (X * X) * (Y * Y) + X * (Y * Y * Y))]
    rw [Int.add_assoc (X * X * X * Y + 2 * (X * X) * (Y * Y) + X * (Y * Y * Y))
        ((X * X) * Y + X * (Y * Y)) ((X + Y) + (-(4 * (X * X) * Y) + -(4 * X * (Y * Y))))]
    rw [Int.add_comm (X + Y) (-(4 * (X * X) * Y) + -(4 * X * (Y * Y)))]
    rw [← Int.add_assoc ((X * X) * Y + X * (Y * Y)) (-(4 * (X * X) * Y) + -(4 * X * (Y * Y))) (X + Y)]
    have hred1 : (X * X) * Y + -(4 * (X * X) * Y) = -(3 * (X * X) * Y) := by
      have h43 : 4 * (X * X) * Y = (X * X) * Y + 3 * (X * X) * Y := by
        have h41 : (4 : Int) = 1 + 3 := rfl
        rw [h41, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [h43, Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    have hred2 : X * (Y * Y) + -(4 * X * (Y * Y)) = -(3 * X * (Y * Y)) := by
      have h43 : 4 * X * (Y * Y) = X * (Y * Y) + 3 * X * (Y * Y) := by
        have h41 : (4 : Int) = 1 + 3 := rfl
        rw [h41, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [h43, Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
    rw [int_add_swap ((X * X) * Y) (X * (Y * Y)) (-(4 * (X * X) * Y)) (-(4 * X * (Y * Y)))]
    rw [hred1, hred2, ← Int.neg_add, Int.add_comm (-(3 * (X * X) * Y + 3 * X * (Y * Y))) (X + Y)]
    rw [← Int.add_assoc, ← Int.sub_eq_add_neg]
  rw [hLHS, hRHS]

/-- Exact Artin 3-square Motzkin polynomial identity over `Int`. -/
theorem motzkin_artin_sos_identity (x y : Int) :
    (x * x + y * y) * motzkinPoly x y = motzkinArtinSos x y := by
  unfold motzkinPoly motzkinArtinSos
  have h1 : (x * x * y - y) * (x * x * y - y) = (y * y) * ((x * x - 1) * (x * x - 1)) := by
    have hf : x * x * y - y = y * (x * x - 1) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm y (x * x)]
    rw [hf, int_mul4 y (x * x - 1) y (x * x - 1)]
  have h2 : (x * y * y - x) * (x * y * y - x) = (x * x) * ((y * y - 1) * (y * y - 1)) := by
    have hf : x * y * y - x = x * (y * y - 1) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_assoc x y y]
    rw [hf, int_mul4 x (y * y - 1) x (y * y - 1)]
  have h3 : (x * y * (x * x + y * y - 2)) * (x * y * (x * x + y * y - 2)) =
      ((x * x) * (y * y)) * ((x * x + y * y - 2) * (x * x + y * y - 2)) := by
    rw [int_mul4 (x * y) (x * x + y * y - 2) (x * y) (x * x + y * y - 2), int_mul4 x y x y]
  have h4 : x * x * x * x * (y * y) = (x * x) * (x * x) * (y * y) := by
    rw [Int.mul_assoc (x * x) x x]
  have h5 : x * x * (y * y * y * y) = (x * x) * ((y * y) * (y * y)) := by
    rw [Int.mul_assoc (y * y) y y]
  rw [h1, h2, h3, h4, h5]
  exact motzkin_reduced_identity (x * x) (y * y)

/-- Nonnegativity of `(x^2 + y^2) * M(x, y)` directly from the 3-square Artin SOS. -/
theorem motzkin_artin_nonneg_mul (x y : Int) :
    (0 : Int) ≤ (x * x + y * y) * motzkinPoly x y := by
  rw [motzkin_artin_sos_identity]
  unfold motzkinArtinSos
  exact int_add_nonneg_nonneg
    (int_add_nonneg_nonneg (int_sq_nonneg _) (int_sq_nonneg _))
    (int_sq_nonneg _)

/-- Global integer nonnegativity of the Motzkin polynomial for ALL `x, y : Int`. -/
theorem motzkin_global_nonneg (x y : Int) : (0 : Int) ≤ motzkinPoly x y := by
  cases hx : x with
  | ofNat m =>
    cases m with
    | zero =>
      cases hy : y with
      | ofNat n =>
        cases n with
        | zero => exact Int.ofNat_le.mpr (Nat.zero_le 1)
        | succ k =>
          have hpos : (0 : Int) < (0 : Int) * 0 + Int.ofNat (k + 1) * Int.ofNat (k + 1) := by
            rw [Int.mul_zero, Int.zero_add]
            exact int_sq_pos_of_ne_zero (fun h => Nat.noConfusion (Int.ofNat.inj h))
          exact int_nonneg_of_mul_nonneg_left hpos (motzkin_artin_nonneg_mul 0 (Int.ofNat (k + 1)))
      | negSucc k =>
        have hpos : (0 : Int) < (0 : Int) * 0 + Int.negSucc k * Int.negSucc k := by
          rw [Int.mul_zero, Int.zero_add]
          exact int_sq_pos_of_ne_zero (fun h => Int.noConfusion h)
        exact int_nonneg_of_mul_nonneg_left hpos (motzkin_artin_nonneg_mul 0 (Int.negSucc k))
    | succ m' =>
      have hpos : (0 : Int) < Int.ofNat (m' + 1) * Int.ofNat (m' + 1) + y * y :=
        int_add_pos_nonneg
          (int_sq_pos_of_ne_zero (fun h => Nat.noConfusion (Int.ofNat.inj h)))
          (int_sq_nonneg y)
      exact int_nonneg_of_mul_nonneg_left hpos (motzkin_artin_nonneg_mul (Int.ofNat (m' + 1)) y)
  | negSucc m' =>
    have hpos : (0 : Int) < Int.negSucc m' * Int.negSucc m' + y * y :=
      int_add_pos_nonneg
        (int_sq_pos_of_ne_zero (fun h => Int.noConfusion h))
        (int_sq_nonneg y)
    exact int_nonneg_of_mul_nonneg_left hpos (motzkin_artin_nonneg_mul (Int.negSucc m') y)

/-- Sharpness witness: `motzkinPoly 1 1 = 0`. -/
theorem motzkin_sharp_at_ones : motzkinPoly 1 1 = 0 := rfl

/-! ### 2. Sharp Cleared-Denominator Nesbitt SOS (`a, b, c > 0`) -/

/-- Cleared-denominator Nesbitt gap `2*(a(c+a)(a+b) + b(b+c)(a+b) + c(b+c)(c+a)) - 3*(b+c)(c+a)(a+b)`. -/
def nesbittClearedGap (a b c : Int) : Int :=
  2 * (a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a)) -
  3 * (b + c) * (c + a) * (a + b)

/-- Nesbitt SOS decomposition `(a+b)(a-b)^2 + (b+c)(b-c)^2 + (c+a)(c-a)^2`. -/
def nesbittSos (a b c : Int) : Int :=
  (a + b) * ((a - b) * (a - b)) +
  (b + c) * ((b - c) * (b - c)) +
  (c + a) * ((c - a) * (c - a))

private theorem nesbitt_term_expand (x y : Int) :
    (x + y) * ((x - y) * (x - y)) =
      x * x * x + y * y * y - x * x * y - x * y * y := by
  rw [int_sq_sub x y, Int.mul_add (x + y), Int.mul_sub (x + y)]
  rw [Int.add_mul x y (x * x), Int.add_mul x y (2 * x * y), Int.add_mul x y (y * y)]
  have e1 : y * (x * x) = x * x * y := Int.mul_comm y (x * x)
  have e2 : x * (2 * x * y) = 2 * (x * x * y) := by
    rw [← Int.mul_assoc x (2 * x) y, ← Int.mul_assoc x 2 x, Int.mul_comm x 2, Int.mul_assoc 2 x x,
        Int.mul_assoc 2 (x * x) y]
  have e3 : y * (2 * x * y) = 2 * (x * y * y) := by
    rw [Int.mul_comm y (2 * x * y), Int.mul_assoc (2 * x) y y, Int.mul_assoc 2 x (y * y),
        ← Int.mul_assoc x y y]
  have e4 : x * (y * y) = x * y * y := (Int.mul_assoc x y y).symm
  have e5 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
  have e6 : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
  rw [e1, e2, e3, e4, e5, e6]
  rw [Int.sub_eq_add_neg, Int.neg_add]
  rw [int_add_swap (x * x * x) (x * x * y) (-(2 * (x * x * y))) (-(2 * (x * y * y)))]
  rw [int_add_swap (x * x * x + -(2 * (x * x * y))) (x * x * y + -(2 * (x * y * y)))
      (x * y * y) (y * y * y)]
  have c1 : x * x * y + -(2 * (x * x * y)) = -(x * x * y) := by
    rw [int_two_mul_w (x * x * y), Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  have c2 : x * y * y + -(2 * (x * y * y)) = -(x * y * y) := by
    rw [int_two_mul_w (x * y * y), Int.neg_add, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  rw [Int.add_assoc (x * x * x) (-(2 * (x * x * y))) (x * y * y)]
  rw [Int.add_comm (-(2 * (x * x * y))) (x * y * y)]
  rw [← Int.add_assoc (x * x * x) (x * y * y) (-(2 * (x * x * y)))]
  rw [Int.add_assoc (x * x * x + x * y * y) (-(2 * (x * x * y))) ((x * x * y + -(2 * (x * y * y))) + y * y * y)]
  rw [Int.add_comm (x * x * y + -(2 * (x * y * y))) (y * y * y)]
  rw [← Int.add_assoc (-(2 * (x * x * y))) (y * y * y) (x * x * y + -(2 * (x * y * y)))]
  rw [Int.add_comm (-(2 * (x * x * y))) (y * y * y)]
  rw [Int.add_assoc (y * y * y) (-(2 * (x * x * y))) (x * x * y + -(2 * (x * y * y)))]
  rw [← Int.add_assoc (-(2 * (x * x * y))) (x * x * y) (-(2 * (x * y * y)))]
  rw [Int.add_comm (-(2 * (x * x * y))) (x * x * y), c1]
  rw [← Int.add_assoc (x * x * x + x * y * y) (y * y * y) (-(x * x * y) + -(2 * (x * y * y)))]
  rw [Int.add_assoc (x * x * x) (x * y * y) (y * y * y), Int.add_comm (x * y * y) (y * y * y)]
  rw [← Int.add_assoc (x * x * x) (y * y * y) (x * y * y)]
  rw [Int.add_assoc (x * x * x + y * y * y) (x * y * y) (-(x * x * y) + -(2 * (x * y * y)))]
  rw [Int.add_comm (-(x * x * y)) (-(2 * (x * y * y)))]
  rw [← Int.add_assoc (x * y * y) (-(2 * (x * y * y))) (-(x * x * y)), c2]
  rw [Int.add_comm (-(x * y * y)) (-(x * x * y)), ← Int.add_assoc,
      ← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg]

private theorem nesbitt_num_term (a b c : Int) :
    a * (c + a) * (a + b) = a * a * a + a * a * b + a * a * c + a * b * c := by
  rw [Int.mul_add a c a, Int.add_mul (a * c) (a * a) (a + b)]
  rw [Int.mul_add (a * c) a b, Int.mul_add (a * a) a b]
  have t1 : a * c * a = a * a * c := by
    rw [Int.mul_comm (a * c) a, ← Int.mul_assoc a a c]
  have t2 : a * c * b = a * b * c := by
    rw [Int.mul_assoc a c b, Int.mul_comm c b, ← Int.mul_assoc a b c]
  rw [t1, t2, Int.add_comm (a * a * c + a * b * c) (a * a * a + a * a * b)]
  rw [← Int.add_assoc (a * a * a + a * a * b) (a * a * c) (a * b * c)]

private theorem nesbitt_prod_expand (a b c : Int) :
    (b + c) * (c + a) * (a + b) =
      (a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a) +
      2 * (a * b * c) := by
  rw [Int.add_mul b c (c + a), Int.mul_add b c a, Int.mul_add c c a]
  rw [Int.add_mul (b * c + b * a) (c * c + c * a) (a + b)]
  rw [Int.add_mul (b * c) (b * a) (a + b), Int.add_mul (c * c) (c * a) (a + b)]
  rw [Int.mul_add (b * c) a b, Int.mul_add (b * a) a b,
      Int.mul_add (c * c) a b, Int.mul_add (c * a) a b]
  have p1 : b * c * a = a * b * c := by
    rw [Int.mul_comm (b * c) a, ← Int.mul_assoc a b c]
  have p2 : b * c * b = b * b * c := by
    rw [Int.mul_comm (b * c) b, ← Int.mul_assoc b b c]
  have p3 : b * a * a = a * a * b := by
    rw [Int.mul_assoc b a a, Int.mul_comm b (a * a)]
  have p4 : b * a * b = a * b * b := by
    rw [Int.mul_comm b a]
  have p5 : c * c * b = b * c * c := by
    rw [Int.mul_comm (c * c) b, ← Int.mul_assoc b c c]
  have p6 : c * a * a = c * a * a := rfl
  have p7 : c * a * b = a * b * c := by
    rw [Int.mul_assoc c a b, Int.mul_comm c (a * b)]
  rw [p1, p2, p3, p4, p5, p7]
  -- Collect the two a*b*c terms to the right
  rw [int_add_swap (a * b * c) (b * b * c) (a * a * b) (a * b * b)]
  rw [Int.add_comm (a * b * c) (a * a * b)]
  rw [Int.add_assoc (a * a * b) (a * b * c) (b * b * c + a * b * b)]
  rw [Int.add_comm (a * b * c) (b * b * c + a * b * b)]
  rw [← Int.add_assoc (a * a * b) (b * b * c + a * b * b) (a * b * c)]
  rw [Int.add_comm (b * b * c) (a * b * b)]
  rw [← Int.add_assoc (a * a * b) (a * b * b) (b * b * c)]
  rw [int_add_swap (c * c * a) (b * c * c) (c * a * a) (a * b * c)]
  rw [Int.add_comm (c * c * a) (c * a * a)]
  rw [Int.add_assoc (c * a * a) (c * c * a) (b * c * c + a * b * c)]
  rw [← Int.add_assoc (c * c * a) (b * c * c) (a * b * c)]
  rw [Int.add_comm (c * c * a) (b * c * c)]
  rw [← Int.add_assoc (c * a * a) (b * c * c + c * c * a) (a * b * c)]
  rw [Int.add_comm (c * a * a) (b * c * c + c * c * a)]
  rw [int_add_swap (a * a * b + a * b * b + b * b * c) (a * b * c)
      ((b * c * c + c * c * a) + c * a * a) (a * b * c)]
  rw [← int_two_mul_w (a * b * c)]
  congr 1
  rw [← Int.add_assoc (a * a * b + a * b * b + b * b * c) (b * c * c + c * c * a) (c * a * a)]
  rw [← Int.add_assoc (a * a * b + a * b * b + b * b * c) (b * c * c) (c * c * a)]

/-- Exact cleared-denominator Nesbitt SOS identity over `Int`. -/
theorem nesbitt_cleared_sos_identity (a b c : Int) :
    nesbittClearedGap a b c = nesbittSos a b c := by
  unfold nesbittClearedGap nesbittSos
  have hb : b * (b + c) * (a + b) = b * b * b + b * b * c + b * b * a + b * c * a := by
    have h := nesbitt_num_term b c a
    rw [Int.mul_comm (b * (a + b)) (b + c)] at h
    -- Directly: b*(b+c)*(a+b) = b*(a+b)*(b+c)
    have hs : b * (b + c) * (a + b) = b * (a + b) * (b + c) := by
      rw [Int.mul_assoc b (b + c) (a + b), Int.mul_comm (b + c) (a + b), ← Int.mul_assoc]
    rw [hs]
    exact nesbitt_num_term b c a
  have hc : c * (b + c) * (c + a) = c * c * c + c * c * a + c * c * b + c * a * b := by
    have h := nesbitt_num_term c a b
    exact h
  have ha := nesbitt_num_term a b c
  have hba : b * b * a = a * b * b := by rw [Int.mul_comm (b * b) a, ← Int.mul_assoc a b b]
  have hca1 : a * a * c = c * a * a := by rw [Int.mul_comm (a * a) c, ← Int.mul_assoc c a a]
  have hcb : c * c * b = b * c * c := by rw [Int.mul_comm (c * c) b, ← Int.mul_assoc b c c]
  have hbac : b * c * a = a * b * c := by rw [Int.mul_comm (b * c) a, ← Int.mul_assoc a b c]
  have hcab : c * a * b = a * b * c := by rw [Int.mul_assoc c a b, Int.mul_comm c (a * b)]
  rw [hca1] at ha
  rw [hba, hbac] at hb
  rw [hcb, hcab] at hc
  -- Let P = a^3 + b^3 + c^3, Q = a^2 b + a b^2 + b^2 c + b c^2 + c^2 a + c a^2, R = a*b*c
  -- Then LHS = 2*(P + Q + 3*R) - 3*(Q + 2*R) = 2*P - Q
  -- And RHS = (a^3+b^3-a^2 b-a b^2) + (b^3+c^3-b^2 c-b c^2) + (c^3+a^3-c^2 a-c a^2) = 2*P - Q!
  have hnum :
      a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a) =
        ((a * a * a + b * b * b + c * c * c) +
         (a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a)) +
        3 * (a * b * c) := by
    rw [ha, hb, hc]
    have h3 : a * b * c + a * b * c + a * b * c = 3 * (a * b * c) := (int_three_mul _).symm
    rw [int_add_swap (a * a * a + a * a * b + c * a * a) (a * b * c)
        (b * b * b + b * b * c + a * b * b) (a * b * c)]
    rw [int_add_swap ((a * a * a + a * a * b + c * a * a) + (b * b * b + b * b * c + a * b * b))
        (a * b * c + a * b * c) (c * c * c + c * c * a + b * c * c) (a * b * c)]
    rw [h3]
    congr 1
    -- Reorder P + Q cleanly
    have g1 : a * a * a + a * a * b + c * a * a = a * a * a + (a * a * b + c * a * a) :=
      Int.add_assoc _ _ _
    have g2 : b * b * b + b * b * c + a * b * b = b * b * b + (a * b * b + b * b * c) := by
      rw [Int.add_assoc, Int.add_comm (b * b * c) (a * b * b)]
    have g3 : c * c * c + c * c * a + b * c * c = c * c * c + (b * c * c + c * c * a) := by
      rw [Int.add_assoc, Int.add_comm (c * c * a) (b * c * c)]
    rw [g1, g2, g3]
    rw [int_add_swap (a * a * a) (a * a * b + c * a * a) (b * b * b) (a * b * b + b * b * c)]
    rw [int_add_swap (a * a * a + b * b * b) ((a * a * b + c * a * a) + (a * b * b + b * b * c))
        (c * c * c) (b * c * c + c * c * a)]
    congr 1
    rw [Int.add_comm (a * a * b) (c * a * a)]
    rw [Int.add_assoc (c * a * a) (a * a * b) (a * b * b + b * b * c)]
    rw [Int.add_comm (c * a * a) (a * a * b + (a * b * b + b * b * c))]
    rw [Int.add_assoc (a * a * b + (a * b * b + b * b * c)) (c * a * a) (b * c * c + c * c * a)]
    rw [Int.add_comm (c * a * a) (b * c * c + c * c * a)]
    rw [← Int.add_assoc (a * a * b + (a * b * b + b * b * c)) (b * c * c + c * c * a) (c * a * a)]
    rw [← Int.add_assoc (a * a * b) (a * b * b) (b * b * c)]
    rw [← Int.add_assoc (a * a * b + a * b * b + b * b * c) (b * c * c) (c * c * a)]
  have hLHS :
      2 * (a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a)) -
      3 * (b + c) * (c + a) * (a + b) =
        2 * (a * a * a + b * b * b + c * c * c) -
        (a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a) := by
    rw [hnum, Int.mul_assoc 3 (b + c) (c + a), Int.mul_assoc 3 ((b + c) * (c + a)) (a + b)]
    rw [nesbitt_prod_expand]
    generalize a * a * a + b * b * b + c * c * c = P
    generalize a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a = Q
    generalize a * b * c = R
    rw [Int.mul_add 2 (P + Q) (3 * R), Int.mul_add 2 P Q, Int.mul_add 3 Q (2 * R)]
    have h6 : 2 * (3 * R) = 3 * (2 * R) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      rfl
    rw [h6]
    have hsub6 (u v w : Int) : (u + w) - (v + w) = u - v := by
      rw [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc u w (-v + -w),
          Int.add_comm (-v) (-w), ← Int.add_assoc w (-w) (-v), Int.add_right_neg, Int.zero_add,
          ← Int.sub_eq_add_neg]
    rw [hsub6 (2 * P + 2 * Q) (3 * Q) (3 * (2 * R))]
    have h32 : 3 * Q = 2 * Q + Q := by
      have h31 : (3 : Int) = 2 + 1 := rfl
      rw [h31, Int.add_mul, Int.one_mul]
    rw [h32, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc (2 * P) (2 * Q) (-(2 * Q) + -Q),
        ← Int.add_assoc (2 * Q) (-(2 * Q)) (-Q), Int.add_right_neg, Int.zero_add,
        ← Int.sub_eq_add_neg]
  have hRHS :
      (a + b) * ((a - b) * (a - b)) + (b + c) * ((b - c) * (b - c)) +
      (c + a) * ((c - a) * (c - a)) =
        2 * (a * a * a + b * b * b + c * c * c) -
        (a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a) := by
    rw [nesbitt_term_expand a b, nesbitt_term_expand b c, nesbitt_term_expand c a]
    have f1 (x y u v : Int) : x + y - u - v = (x + y) + -(u + v) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, ← Int.neg_add]
    rw [f1, f1, f1]
    rw [int_add_swap (a * a * a + b * b * b) (-(a * a * b + a * b * b))
        (b * b * b + c * c * c) (-(b * b * c + b * c * c))]
    rw [int_add_swap ((a * a * a + b * b * b) + (b * b * b + c * c * c))
        (-(a * a * b + a * b * b) + -(b * b * c + b * c * c))
        (c * c * c + a * a * a) (-(c * c * a + c * a * a))]
    have hP : (a * a * a + b * b * b) + (b * b * b + c * c * c) + (c * c * c + a * a * a) =
        2 * (a * a * a + b * b * b + c * c * c) := by
      rw [int_two_mul_w]
      rw [Int.add_assoc (a * a * a + b * b * b) (b * b * b + c * c * c) (c * c * c + a * a * a)]
      rw [Int.add_comm (c * c * c) (a * a * a)]
      rw [int_add_swap (b * b * b) (c * c * c) (a * a * a) (c * c * c)]
      rw [Int.add_comm (b * b * b) (a * a * a)]
      rw [← Int.add_assoc (a * a * a + b * b * b) (a * a * a + b * b * b) (c * c * c + c * c * c)]
      rw [Int.add_assoc (a * a * a + b * b * b) (a * a * a + b * b * b) (c * c * c + c * c * c)]
      rw [Int.add_comm (a * a * a + b * b * b) (c * c * c + c * c * c)]
      rw [← Int.add_assoc (a * a * a + b * b * b) (c * c * c + c * c * c) (a * a * a + b * b * b)]
      rw [← Int.add_assoc (a * a * a + b * b * b) (c * c * c) (c * c * c)]
      rw [Int.add_assoc ((a * a * a + b * b * b) + c * c * c) (c * c * c) (a * a * a + b * b * b)]
      rw [Int.add_comm (c * c * c) (a * a * a + b * b * b)]
    have hQ : -(a * a * b + a * b * b) + -(b * b * c + b * c * c) + -(c * c * a + c * a * a) =
        -(a * a * b + a * b * b + b * b * c + b * c * c + c * c * a + c * a * a) := by
      rw [← Int.neg_add, ← Int.neg_add]
      congr 1
      rw [← Int.add_assoc (a * a * b + a * b * b) (b * b * c) (b * c * c)]
      rw [← Int.add_assoc (a * a * b + a * b * b + b * b * c + b * c * c) (c * c * a) (c * a * a)]
    rw [hP, hQ, ← Int.sub_eq_add_neg]
  rw [hLHS, hRHS]

/-- Nonnegativity of cleared-denominator Nesbitt gap for all `a, b, c > 0`. -/
theorem nesbitt_cleared_nonneg {a b c : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b)
    (hc : (0 : Int) < c) : (0 : Int) ≤ nesbittClearedGap a b c := by
  rw [nesbitt_cleared_sos_identity]
  unfold nesbittSos
  have hab : (0 : Int) ≤ a + b := Int.le_of_lt (int_add_pos_nonneg ha (Int.le_of_lt hb))
  have hbc : (0 : Int) ≤ b + c := Int.le_of_lt (int_add_pos_nonneg hb (Int.le_of_lt hc))
  have hca : (0 : Int) ≤ c + a := Int.le_of_lt (int_add_pos_nonneg hc (Int.le_of_lt ha))
  exact int_add_nonneg_nonneg
    (int_add_nonneg_nonneg (int_mul_nonneg hab (int_sq_nonneg _)) (int_mul_nonneg hbc (int_sq_nonneg _)))
    (int_mul_nonneg hca (int_sq_nonneg _))

/-- Cleared-denominator Nesbitt inequality for all `a, b, c > 0`. -/
theorem nesbitt_cleared_ineq {a b c : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b)
    (hc : (0 : Int) < c) :
    3 * (b + c) * (c + a) * (a + b) ≤
      2 * (a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a)) :=
  int_le_of_sub_nonneg (nesbitt_cleared_nonneg ha hb hc)

/-- Sharpness of Nesbitt on the diagonal `a = b = c`. -/
theorem nesbitt_sharp_diag (a : Int) : nesbittClearedGap a a a = 0 := by
  rw [nesbitt_cleared_sos_identity]
  unfold nesbittSos
  rw [Int.sub_self, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]

/-! ### 3. 2×2 Böttcher–Wenzel Integer SOS (Traceless & Unrestricted Trace-Shifted) -/

/-- Exact 2×2 integer matrix. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq, Repr

def Mat2.trace (M : Mat2) : Int := M.a00 + M.a11

def Mat2.frobSq (M : Mat2) : Int :=
  M.a00 * M.a00 + M.a01 * M.a01 + M.a10 * M.a10 + M.a11 * M.a11

def Mat2.comm (A B : Mat2) : Mat2 :=
  { a00 := A.a01 * B.a10 - B.a01 * A.a10
    a01 := (A.a00 - A.a11) * B.a01 - (B.a00 - B.a11) * A.a01
    a10 := (A.a11 - A.a00) * B.a10 - (B.a11 - B.a00) * A.a10
    a11 := B.a01 * A.a10 - A.a01 * B.a10 }

/-- Exact 2-scaled traceless projection `2 * (M - (tr M / 2) * I)` avoiding division! -/
def Mat2.twiceTraceless (M : Mat2) : Mat2 :=
  { a00 := M.a00 - M.a11
    a01 := 2 * M.a01
    a10 := 2 * M.a10
    a11 := M.a11 - M.a00 }

/-- Traceless 2×2 Böttcher–Wenzel exact integer SOS witness. -/
def bw2x2TracelessSos (A B : Mat2) : Int :=
  2 * ((B.a01 * A.a01 + B.a10 * A.a10 + 2 * B.a00 * A.a00) *
       (B.a01 * A.a01 + B.a10 * A.a10 + 2 * B.a00 * A.a00))

private theorem bw_traceless_core (a x y b u v : Int) :
    2 * (2 * (a * a) + x * x + y * y) * (2 * (b * b) + u * u + v * v) -
      (2 * ((x * v - u * y) * (x * v - u * y)) +
       (2 * a * u - 2 * b * x) * (2 * a * u - 2 * b * x) +
       (2 * b * y - 2 * a * v) * (2 * b * y - 2 * a * v)) =
      2 * ((u * x + v * y + 2 * b * a) * (u * x + v * y + 2 * b * a)) := by
  -- Note: divide by 2! Both sides are 2 * (...).
  -- Let's show:
  --   (2a^2 + x^2 + y^2)(2b^2 + u^2 + v^2)
  --     = (x*v - u*y)^2 + 2*(a*u - b*x)^2 + 2*(b*y - a*v)^2 + (u*x + v*y + 2*a*b)^2
  have hhalf :
      (2 * (a * a) + x * x + y * y) * (2 * (b * b) + u * u + v * v) =
        (x * v - u * y) * (x * v - u * y) +
        2 * ((a * u - b * x) * (a * u - b * x)) +
        2 * ((b * y - a * v) * (b * y - a * v)) +
        (u * x + v * y + 2 * b * a) * (u * x + v * y + 2 * b * a) := by
    -- Expand each term cleanly in terms of squares and cross terms:
    -- 1) (x*v - u*y)^2 + (u*x + v*y)^2 = (x^2 + y^2)*(u^2 + v^2)
    have hcs :
        (x * v - u * y) * (x * v - u * y) + (u * x + v * y) * (u * x + v * y) =
          (x * x + y * y) * (u * u + v * v) := by
      rw [int_sq_sub (x * v) (u * y), int_sq_add (u * x) (v * y)]
      have hcr : 2 * (x * v) * (u * y) = 2 * (u * x) * (v * y) := by
        rw [Int.mul_assoc 2 (x * v) (u * y), Int.mul_assoc 2 (u * x) (v * y)]
        congr 1
        rw [int_mul4 x v u y, Int.mul_comm x u]
      rw [hcr, Int.sub_eq_add_neg]
      rw [int_add_swap ((x * v) * (x * v) + -(2 * (u * x) * (v * y))) ((u * y) * (u * y))
          ((u * x) * (u * x) + 2 * (u * x) * (v * y)) ((v * y) * (v * y))]
      rw [int_add_swap ((x * v) * (x * v)) (-(2 * (u * x) * (v * y)))
          ((u * x) * (u * x)) (2 * (u * x) * (v * y))]
      rw [Int.add_left_neg, Int.add_zero]
      rw [Int.add_mul (x * x) (y * y) (u * u + v * v), Int.mul_add (x * x), Int.mul_add (y * y)]
      rw [int_mul4 x v x v, int_mul4 u x u x, int_mul4 u y u y, int_mul4 v y v y]
      rw [Int.mul_comm (u * u) (x * x), Int.mul_comm (u * u) (y * y), Int.mul_comm (v * v) (y * y)]
      rw [Int.add_comm ((x * x) * (v * v)) ((x * x) * (u * u))]
    -- 2) (u*x + v*y + 2*b*a)^2 = (u*x + v*y)^2 + 4*a*b*(u*x + v*y) + 4*a^2*b^2
    have h3 :
        (u * x + v * y + 2 * b * a) * (u * x + v * y + 2 * b * a) =
          (u * x + v * y) * (u * x + v * y) +
          (4 * (a * b * u * x) + 4 * (a * b * v * y)) +
          4 * ((a * a) * (b * b)) := by
      rw [int_sq_add (u * x + v * y) (2 * b * a)]
      have hmid : 2 * (u * x + v * y) * (2 * b * a) =
          4 * (a * b * u * x) + 4 * (a * b * v * y) := by
        rw [Int.mul_add 2 (u * x) (v * y), Int.add_mul]
        have m1 : 2 * (u * x) * (2 * b * a) = 4 * (a * b * u * x) := by
          rw [int_mul4 2 (u * x) (2 * b) a, Int.mul_comm 2 (2 * b), Int.mul_assoc 2 b 2,
              Int.mul_comm b 2, ← Int.mul_assoc 2 2 b]
          have h22 : (2 : Int) * 2 = 4 := rfl
          rw [h22, Int.mul_assoc 4 b ((u * x) * a), Int.mul_comm (u * x) a,
              ← Int.mul_assoc b a (u * x), Int.mul_comm b a, ← Int.mul_assoc (a * b) u x]
        have m2 : 2 * (v * y) * (2 * b * a) = 4 * (a * b * v * y) := by
          rw [int_mul4 2 (v * y) (2 * b) a, Int.mul_comm 2 (2 * b), Int.mul_assoc 2 b 2,
              Int.mul_comm b 2, ← Int.mul_assoc 2 2 b]
          have h22 : (2 : Int) * 2 = 4 := rfl
          rw [h22, Int.mul_assoc 4 b ((v * y) * a), Int.mul_comm (v * y) a,
              ← Int.mul_assoc b a (v * y), Int.mul_comm b a, ← Int.mul_assoc (a * b) v y]
        rw [m1, m2]
      have hsq : (2 * b * a) * (2 * b * a) = 4 * ((a * a) * (b * b)) := by
        rw [int_mul4 (2 * b) a (2 * b) a, int_mul4 2 b 2 b]
        have h22 : (2 : Int) * 2 = 4 := rfl
        rw [h22, Int.mul_assoc 4 (b * b) (a * a), Int.mul_comm (b * b) (a * a)]
      rw [hmid, hsq]
    -- 3) 2*(a*u - b*x)^2 + 2*(b*y - a*v)^2
    --      = 2*a^2*(u^2+v^2) + 2*b^2*(x^2+y^2) - 4*a*b*u*x - 4*a*b*v*y
    have hcross :
        2 * ((a * u - b * x) * (a * u - b * x)) + 2 * ((b * y - a * v) * (b * y - a * v)) =
          (2 * (a * a) * (u * u + v * v) + 2 * (b * b) * (x * x + y * y)) -
          (4 * (a * b * u * x) + 4 * (a * b * v * y)) := by
      rw [int_sq_sub (a * u) (b * x), int_sq_sub (b * y) (a * v)]
      rw [Int.mul_add 2, Int.mul_sub 2, Int.mul_add 2, Int.mul_sub 2]
      have s1 : 2 * ((a * u) * (a * u)) = 2 * (a * a) * (u * u) := by
        rw [int_mul4 a u a u, ← Int.mul_assoc]
      have s2 : 2 * ((b * x) * (b * x)) = 2 * (b * b) * (x * x) := by
        rw [int_mul4 b x b x, ← Int.mul_assoc]
      have s3 : 2 * ((b * y) * (b * y)) = 2 * (b * b) * (y * y) := by
        rw [int_mul4 b y b y, ← Int.mul_assoc]
      have s4 : 2 * ((a * v) * (a * v)) = 2 * (a * a) * (v * v) := by
        rw [int_mul4 a v a v, ← Int.mul_assoc]
      have s5 : 2 * (2 * (a * u) * (b * x)) = 4 * (a * b * u * x) := by
        rw [Int.mul_assoc 2 (a * u) (b * x), ← Int.mul_assoc 2 2 ((a * u) * (b * x))]
        have h22 : (2 : Int) * 2 = 4 := rfl
        rw [h22, int_mul4 a u b x, ← Int.mul_assoc (a * b) u x]
      have s6 : 2 * (2 * (b * y) * (a * v)) = 4 * (a * b * v * y) := by
        rw [Int.mul_assoc 2 (b * y) (a * v), ← Int.mul_assoc 2 2 ((b * y) * (a * v))]
        have h22 : (2 : Int) * 2 = 4 := rfl
        rw [h22, int_mul4 b y a v, Int.mul_comm b a, Int.mul_comm y v, ← Int.mul_assoc (a * b) v y]
      rw [s1, s2, s3, s4, s5, s6]
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add]
      rw [Int.add_assoc (2 * (a * a) * (u * u)) (-(4 * (a * b * u * x))) (2 * (b * b) * (x * x))]
      rw [Int.add_comm (-(4 * (a * b * u * x))) (2 * (b * b) * (x * x))]
      rw [← Int.add_assoc (2 * (a * a) * (u * u)) (2 * (b * b) * (x * x)) (-(4 * (a * b * u * x)))]
      rw [Int.add_assoc (2 * (b * b) * (y * y)) (-(4 * (a * b * v * y))) (2 * (a * a) * (v * v))]
      rw [Int.add_comm (-(4 * (a * b * v * y))) (2 * (a * a) * (v * v))]
      rw [← Int.add_assoc (2 * (b * b) * (y * y)) (2 * (a * a) * (v * v)) (-(4 * (a * b * v * y)))]
      rw [int_add_swap (2 * (a * a) * (u * u) + 2 * (b * b) * (x * x)) (-(4 * (a * b * u * x)))
          (2 * (b * b) * (y * y) + 2 * (a * a) * (v * v)) (-(4 * (a * b * v * y)))]
      congr 1
      rw [Int.add_comm (2 * (b * b) * (y * y)) (2 * (a * a) * (v * v))]
      rw [int_add_swap (2 * (a * a) * (u * u)) (2 * (b * b) * (x * x))
          (2 * (a * a) * (v * v)) (2 * (b * b) * (y * y))]
      rw [← Int.mul_add (2 * (a * a)), ← Int.mul_add (2 * (b * b))]
    -- Combine (1) + (2) + (3) and match LHS!
    rw [Int.add_assoc (2 * (a * a)) (x * x) (y * y), Int.add_assoc (2 * (b * b)) (u * u) (v * v)]
    rw [Int.add_mul (2 * (a * a)) (x * x + y * y), Int.mul_add (2 * (a * a)), Int.mul_add (x * x + y * y)]
    have h4ab : (2 * (a * a)) * (2 * (b * b)) = 4 * ((a * a) * (b * b)) := by
      rw [int_mul4 2 (a * a) 2 (b * b)]
      rfl
    have h2bxy : (x * x + y * y) * (2 * (b * b)) = 2 * (b * b) * (x * x + y * y) :=
      Int.mul_comm _ _
    rw [h4ab, h2bxy]
    rw [Int.add_assoc ((x * v - u * y) * (x * v - u * y))
        (2 * ((a * u - b * x) * (a * u - b * x))) (2 * ((b * y - a * v) * (b * y - a * v)))]
    rw [hcross, h3]
    rw [Int.sub_eq_add_neg (a := 2 * (a * a) * (u * u + v * v) + 2 * (b * b) * (x * x + y * y))]
    rw [Int.add_assoc ((u * x + v * y) * (u * x + v * y)) (4 * (a * b * u * x) + 4 * (a * b * v * y))
        (4 * ((a * a) * (b * b)))]
    rw [Int.add_assoc ((x * v - u * y) * (x * v - u * y)) _ _]
    rw [int_add_swap (2 * (a * a) * (u * u + v * v) + 2 * (b * b) * (x * x + y * y))
        (-(4 * (a * b * u * x) + 4 * (a * b * v * y)))
        ((u * x + v * y) * (u * x + v * y))
        ((4 * (a * b * u * x) + 4 * (a * b * v * y)) + 4 * ((a * a) * (b * b)))]
    -- Cleanly cancel `4*a*b*(u*x + v*y)`
    rw [← Int.add_assoc (-(4 * (a * b * u * x) + 4 * (a * b * v * y)))
        (4 * (a * b * u * x) + 4 * (a * b * v * y)) (4 * ((a * a) * (b * b)))]
    rw [Int.add_left_neg, Int.zero_add]
    rw [Int.add_comm (2 * (a * a) * (u * u + v * v) + 2 * (b * b) * (x * x + y * y))
        ((u * x + v * y) * (u * x + v * y))]
    rw [← Int.add_assoc ((x * v - u * y) * (x * v - u * y)) _ (4 * ((a * a) * (b * b)))]
    rw [← Int.add_assoc ((x * v - u * y) * (x * v - u * y)) ((u * x + v * y) * (u * x + v * y)) _]
    rw [hcs]
    rw [Int.add_comm ((x * x + y * y) * (u * u + v * v))
        (2 * (a * a) * (u * u + v * v) + 2 * (b * b) * (x * x + y * y))]
    rw [Int.add_comm ((2 * (a * a) * (u * u + v * v) + 2 * (b * b) * (x * x + y * y)) +
        (x * x + y * y) * (u * u + v * v)) (4 * ((a * a) * (b * b)))]
    rw [Int.add_assoc (4 * ((a * a) * (b * b))) (2 * (a * a) * (u * u + v * v)) _]
    rw [← Int.add_assoc (2 * (a * a) * (u * u + v * v)) (2 * (b * b) * (x * x + y * y)) _]
  -- Multiply hhalf by 2 and simplify!
  have hdbl : 2 * ((2 * (a * a) + x * x + y * y) * (2 * (b * b) + u * u + v * v)) =
      2 * ((x * v - u * y) * (x * v - u * y) +
        2 * ((a * u - b * x) * (a * u - b * x)) +
        2 * ((b * y - a * v) * (b * y - a * v)) +
        (u * x + v * y + 2 * b * a) * (u * x + v * y + 2 * b * a)) := by
    rw [hhalf]
  have hd1 : 2 * (2 * ((a * u - b * x) * (a * u - b * x))) =
      (2 * a * u - 2 * b * x) * (2 * a * u - 2 * b * x) := by
    have hf : 2 * a * u - 2 * b * x = 2 * (a * u - b * x) := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    rw [hf, int_mul4 2 (a * u - b * x) 2 (a * u - b * x), ← Int.mul_assoc]
  have hd2 : 2 * (2 * ((b * y - a * v) * (b * y - a * v))) =
      (2 * b * y - 2 * a * v) * (2 * b * y - 2 * a * v) := by
    have hf : 2 * b * y - 2 * a * v = 2 * (b * y - a * v) := by
      rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    rw [hf, int_mul4 2 (b * y - a * v) 2 (b * y - a * v), ← Int.mul_assoc]
  have hmul_rhs :
      2 * ((x * v - u * y) * (x * v - u * y) +
        2 * ((a * u - b * x) * (a * u - b * x)) +
        2 * ((b * y - a * v) * (b * y - a * v)) +
        (u * x + v * y + 2 * b * a) * (u * x + v * y + 2 * b * a)) =
      (2 * ((x * v - u * y) * (x * v - u * y)) +
        (2 * a * u - 2 * b * x) * (2 * a * u - 2 * b * x) +
        (2 * b * y - 2 * a * v) * (2 * b * y - 2 * a * v)) +
      2 * ((u * x + v * y + 2 * b * a) * (u * x + v * y + 2 * b * a)) := by
    rw [Int.mul_add 2, Int.mul_add 2, Int.mul_add 2, hd1, hd2]
  rw [hmul_rhs, ← Int.mul_assoc 2 (2 * (a * a) + x * x + y * y) (2 * (b * b) + u * u + v * v)] at hdbl
  rw [hdbl, Int.add_comm _ (2 * ((u * x + v * y + 2 * b * a) * (u * x + v * y + 2 * b * a)))]
  exact int_add_sub_cancel _ _

/-- Exact integer SOS identity for traceless 2×2 Böttcher–Wenzel (`tr A = tr B = 0`). -/
theorem bw2x2_traceless_sos_identity (A B : Mat2) (hA : A.trace = 0) (hB : B.trace = 0) :
    2 * A.frobSq * B.frobSq - (Mat2.comm A B).frobSq = bw2x2TracelessSos A B := by
  have hA11 : A.a11 = -A.a00 := by
    have h1 : A.a00 + A.a11 = 0 := hA
    have h2 : -A.a00 + (A.a00 + A.a11) = -A.a00 + 0 := congrArg (fun t => -A.a00 + t) h1
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add, Int.add_zero] at h2
    exact h2
  have hB11 : B.a11 = -B.a00 := by
    have h1 : B.a00 + B.a11 = 0 := hB
    have h2 : -B.a00 + (B.a00 + B.a11) = -B.a00 + 0 := congrArg (fun t => -B.a00 + t) h1
    rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add, Int.add_zero] at h2
    exact h2
  unfold Mat2.frobSq Mat2.comm bw2x2TracelessSos
  dsimp only
  rw [hA11, hB11]
  have hnA : (-A.a00) * (-A.a00) = A.a00 * A.a00 := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hnB : (-B.a00) * (-B.a00) = B.a00 * B.a00 := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have hfA : A.a00 * A.a00 + A.a01 * A.a01 + A.a10 * A.a10 + (-A.a00) * (-A.a00) =
      2 * (A.a00 * A.a00) + A.a01 * A.a01 + A.a10 * A.a10 := by
    rw [hnA, Int.add_assoc (A.a00 * A.a00 + A.a01 * A.a01) (A.a10 * A.a10) (A.a00 * A.a00),
        Int.add_comm (A.a10 * A.a10) (A.a00 * A.a00),
        ← Int.add_assoc (A.a00 * A.a00 + A.a01 * A.a01) (A.a00 * A.a00) (A.a10 * A.a10),
        Int.add_assoc (A.a00 * A.a00) (A.a01 * A.a01) (A.a00 * A.a00),
        Int.add_comm (A.a01 * A.a01) (A.a00 * A.a00),
        ← Int.add_assoc (A.a00 * A.a00) (A.a00 * A.a00) (A.a01 * A.a01), ← int_two_mul_w]
  have hfB : B.a00 * B.a00 + B.a01 * B.a01 + B.a10 * B.a10 + (-B.a00) * (-B.a00) =
      2 * (B.a00 * B.a00) + B.a01 * B.a01 + B.a10 * B.a10 := by
    rw [hnB, Int.add_assoc (B.a00 * B.a00 + B.a01 * B.a01) (B.a10 * B.a10) (B.a00 * B.a00),
        Int.add_comm (B.a10 * B.a10) (B.a00 * B.a00),
        ← Int.add_assoc (B.a00 * B.a00 + B.a01 * B.a01) (B.a00 * B.a00) (B.a10 * B.a10),
        Int.add_assoc (B.a00 * B.a00) (B.a01 * B.a01) (B.a00 * B.a00),
        Int.add_comm (B.a01 * B.a01) (B.a00 * B.a00),
        ← Int.add_assoc (B.a00 * B.a00) (B.a00 * B.a00) (B.a01 * B.a01), ← int_two_mul_w]
  have hdA : A.a00 - -A.a00 = 2 * A.a00 := by
    rw [Int.sub_eq_add_neg, Int.neg_neg, ← int_two_mul_w]
  have hdB : B.a00 - -B.a00 = 2 * B.a00 := by
    rw [Int.sub_eq_add_neg, Int.neg_neg, ← int_two_mul_w]
  have hdA' : -A.a00 - A.a00 = -(2 * A.a00) := by
    rw [Int.sub_eq_add_neg, ← Int.neg_add, ← int_two_mul_w]
  have hdB' : -B.a00 - B.a00 = -(2 * B.a00) := by
    rw [Int.sub_eq_add_neg, ← Int.neg_add, ← int_two_mul_w]
  have hc10 : (-A.a00 - A.a00) * B.a10 - (-B.a00 - B.a00) * A.a10 =
      2 * B.a00 * A.a10 - 2 * A.a00 * B.a10 := by
    rw [hdA', hdB', Int.neg_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg,
        Int.add_comm, ← Int.sub_eq_add_neg]
  have hc11 : (B.a01 * A.a10 - A.a01 * B.a10) * (B.a01 * A.a10 - A.a01 * B.a10) =
      (A.a01 * B.a10 - B.a01 * A.a10) * (A.a01 * B.a10 - B.a01 * A.a10) := by
    have hneg : B.a01 * A.a10 - A.a01 * B.a10 = -(A.a01 * B.a10 - B.a01 * A.a10) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    rw [hneg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [hfA, hfB, hdA, hdB, hc10, hc11]
  have hcomm_re :
      (A.a01 * B.a10 - B.a01 * A.a10) * (A.a01 * B.a10 - B.a01 * A.a10) +
      (2 * A.a00 * B.a01 - 2 * B.a00 * A.a01) * (2 * A.a00 * B.a01 - 2 * B.a00 * A.a01) +
      (2 * B.a00 * A.a10 - 2 * A.a00 * B.a10) * (2 * B.a00 * A.a10 - 2 * A.a00 * B.a10) +
      (A.a01 * B.a10 - B.a01 * A.a10) * (A.a01 * B.a10 - B.a01 * A.a10) =
      2 * ((A.a01 * B.a10 - B.a01 * A.a10) * (A.a01 * B.a10 - B.a01 * A.a10)) +
      (2 * A.a00 * B.a01 - 2 * B.a00 * A.a01) * (2 * A.a00 * B.a01 - 2 * B.a00 * A.a01) +
      (2 * B.a00 * A.a10 - 2 * A.a00 * B.a10) * (2 * B.a00 * A.a10 - 2 * A.a00 * B.a10) := by
    generalize (A.a01 * B.a10 - B.a01 * A.a10) * (A.a01 * B.a10 - B.a01 * A.a10) = p
    generalize (2 * A.a00 * B.a01 - 2 * B.a00 * A.a01) * (2 * A.a00 * B.a01 - 2 * B.a00 * A.a01) = q
    generalize (2 * B.a00 * A.a10 - 2 * A.a00 * B.a10) * (2 * B.a00 * A.a10 - 2 * A.a00 * B.a10) = r
    rw [Int.add_assoc (p + q) r p, Int.add_comm r p, ← Int.add_assoc (p + q) p r,
        Int.add_assoc p q p, Int.add_comm q p, ← Int.add_assoc p p q, ← int_two_mul_w]
  rw [hcomm_re]
  exact bw_traceless_core A.a00 A.a01 A.a10 B.a00 B.a01 B.a10

/-- Traceless 2×2 Böttcher–Wenzel commutator inequality over `Int`. -/
theorem bw2x2_traceless_ineq (A B : Mat2) (hA : A.trace = 0) (hB : B.trace = 0) :
    (Mat2.comm A B).frobSq ≤ 2 * A.frobSq * B.frobSq := by
  have h := bw2x2_traceless_sos_identity A B hA hB
  have hnn : (0 : Int) ≤ bw2x2TracelessSos A B := by
    unfold bw2x2TracelessSos
    exact int_mul_nonneg (Int.ofNat_le.mpr (Nat.zero_le 2)) (int_sq_nonneg _)
  rw [← h] at hnn
  exact int_le_of_sub_nonneg hnn

/-- `twiceTraceless` always has zero trace. -/
theorem bw2x2_twiceTraceless_trace_zero (M : Mat2) : M.twiceTraceless.trace = 0 := by
  unfold Mat2.twiceTraceless Mat2.trace
  dsimp only
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, int_add_swap M.a00 (-M.a11) M.a11 (-M.a00),
      Int.add_comm (-M.a11) (-M.a00), ← Int.neg_add, Int.add_right_neg]

/-- Exact trace-shift Pythagoras identity: `‖2 M₀‖_F^2 + 2 (tr M)^2 = 4 ‖M‖_F^2`. -/
theorem bw2x2_twiceTraceless_frobSq_identity (M : Mat2) :
    M.twiceTraceless.frobSq + 2 * (M.trace * M.trace) = 4 * M.frobSq := by
  unfold Mat2.twiceTraceless Mat2.frobSq Mat2.trace
  dsimp only
  have h1 : (M.a11 - M.a00) * (M.a11 - M.a00) = (M.a00 - M.a11) * (M.a00 - M.a11) := by
    have hn : M.a11 - M.a00 = -(M.a00 - M.a11) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    rw [hn, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have h2 : (2 * M.a01) * (2 * M.a01) = 4 * (M.a01 * M.a01) := by
    rw [int_mul4 2 M.a01 2 M.a01]; rfl
  have h3 : (2 * M.a10) * (2 * M.a10) = 4 * (M.a10 * M.a10) := by
    rw [int_mul4 2 M.a10 2 M.a10]; rfl
  have hpara :
      2 * ((M.a00 - M.a11) * (M.a00 - M.a11)) + 2 * ((M.a00 + M.a11) * (M.a00 + M.a11)) =
        4 * (M.a00 * M.a00) + 4 * (M.a11 * M.a11) := by
    rw [← Int.mul_add 2, int_sq_sub, int_sq_add, Int.sub_eq_add_neg]
    rw [int_add_swap (M.a00 * M.a00 + -(2 * M.a00 * M.a11)) (M.a11 * M.a11)
        (M.a00 * M.a00 + 2 * M.a00 * M.a11) (M.a11 * M.a11)]
    rw [int_add_swap (M.a00 * M.a00) (-(2 * M.a00 * M.a11))
        (M.a00 * M.a00) (2 * M.a00 * M.a11)]
    rw [Int.add_left_neg, Int.add_zero, ← int_two_mul_w, ← int_two_mul_w,
        Int.mul_add 2, ← int_four_mul, ← int_four_mul]
  rw [h1, h2, h3, Int.mul_add 4, Int.mul_add 4, Int.mul_add 4]
  rw [Int.add_assoc ((M.a00 - M.a11) * (M.a00 - M.a11) + 4 * (M.a01 * M.a01) + 4 * (M.a10 * M.a10))
      ((M.a00 - M.a11) * (M.a00 - M.a11)) (2 * ((M.a00 + M.a11) * (M.a00 + M.a11)))]
  rw [Int.add_assoc ((M.a00 - M.a11) * (M.a00 - M.a11)) (4 * (M.a01 * M.a01)) (4 * (M.a10 * M.a10))]
  rw [Int.add_comm ((M.a00 - M.a11) * (M.a00 - M.a11)) (4 * (M.a01 * M.a01) + 4 * (M.a10 * M.a10))]
  rw [Int.add_assoc (4 * (M.a01 * M.a01) + 4 * (M.a10 * M.a10)) ((M.a00 - M.a11) * (M.a00 - M.a11)) _]
  rw [← Int.add_assoc ((M.a00 - M.a11) * (M.a00 - M.a11)) ((M.a00 - M.a11) * (M.a00 - M.a11)) _]
  rw [← int_two_mul_w ((M.a00 - M.a11) * (M.a00 - M.a11)), hpara]
  rw [Int.add_comm (4 * (M.a01 * M.a01) + 4 * (M.a10 * M.a10)) (4 * (M.a00 * M.a00) + 4 * (M.a11 * M.a11))]
  rw [Int.add_assoc (4 * (M.a00 * M.a00)) (4 * (M.a11 * M.a11)) (4 * (M.a01 * M.a01) + 4 * (M.a10 * M.a10))]
  rw [Int.add_comm (4 * (M.a11 * M.a11)) (4 * (M.a01 * M.a01) + 4 * (M.a10 * M.a10))]
  rw [← Int.add_assoc (4 * (M.a00 * M.a00)) (4 * (M.a01 * M.a01) + 4 * (M.a10 * M.a10)) (4 * (M.a11 * M.a11))]
  rw [← Int.add_assoc (4 * (M.a00 * M.a00)) (4 * (M.a01 * M.a01)) (4 * (M.a10 * M.a10))]

/-- Commutator Frobenius scaling under `twiceTraceless`: `‖[2A₀, 2B₀]‖_F^2 = 16 ‖[A, B]‖_F^2`. -/
theorem bw2x2_twiceTraceless_comm_frobSq (A B : Mat2) :
    (Mat2.comm A.twiceTraceless B.twiceTraceless).frobSq = 16 * (Mat2.comm A B).frobSq := by
  unfold Mat2.twiceTraceless Mat2.comm Mat2.frobSq
  dsimp only
  have e00 : (2 * A.a01) * (2 * B.a10) - (2 * B.a01) * (2 * A.a10) =
      4 * (A.a01 * B.a10 - B.a01 * A.a10) := by
    rw [int_mul4 2 A.a01 2 B.a10, int_mul4 2 B.a01 2 A.a10, ← Int.mul_sub]
    rfl
  have e11 : (2 * B.a01) * (2 * A.a10) - (2 * A.a01) * (2 * B.a10) =
      4 * (B.a01 * A.a10 - A.a01 * B.a10) := by
    rw [int_mul4 2 B.a01 2 A.a10, int_mul4 2 A.a01 2 B.a10, ← Int.mul_sub]
    rfl
  have hdA : (A.a00 - A.a11) - (A.a11 - A.a00) = 2 * (A.a00 - A.a11) := by
    have hn : A.a11 - A.a00 = -(A.a00 - A.a11) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    rw [hn, Int.sub_eq_add_neg, Int.neg_neg, ← int_two_mul_w]
  have hdB : (B.a00 - B.a11) - (B.a11 - B.a00) = 2 * (B.a00 - B.a11) := by
    have hn : B.a11 - B.a00 = -(B.a00 - B.a11) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    rw [hn, Int.sub_eq_add_neg, Int.neg_neg, ← int_two_mul_w]
  have hdA' : (A.a11 - A.a00) - (A.a00 - A.a11) = 2 * (A.a11 - A.a00) := by
    have hn : A.a00 - A.a11 = -(A.a11 - A.a00) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    rw [hn, Int.sub_eq_add_neg, Int.neg_neg, ← int_two_mul_w]
  have hdB' : (B.a11 - B.a00) - (B.a00 - B.a11) = 2 * (B.a11 - B.a00) := by
    have hn : B.a00 - B.a11 = -(B.a11 - B.a00) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    rw [hn, Int.sub_eq_add_neg, Int.neg_neg, ← int_two_mul_w]
  have e01 : (2 * (A.a00 - A.a11)) * (2 * B.a01) - (2 * (B.a00 - B.a11)) * (2 * A.a01) =
      4 * ((A.a00 - A.a11) * B.a01 - (B.a00 - B.a11) * A.a01) := by
    rw [int_mul4 2 (A.a00 - A.a11) 2 B.a01, int_mul4 2 (B.a00 - B.a11) 2 A.a01, ← Int.mul_sub]
    rfl
  have e10 : (2 * (A.a11 - A.a00)) * (2 * B.a10) - (2 * (B.a11 - B.a00)) * (2 * A.a10) =
      4 * ((A.a11 - A.a00) * B.a10 - (B.a11 - B.a00) * A.a10) := by
    rw [int_mul4 2 (A.a11 - A.a00) 2 B.a10, int_mul4 2 (B.a11 - B.a00) 2 A.a10, ← Int.mul_sub]
    rfl
  rw [hdA, hdB, hdA', hdB', e00, e01, e10, e11]
  have sq4 (t : Int) : (4 * t) * (4 * t) = 16 * (t * t) := by
    rw [int_mul4 4 t 4 t]; rfl
  rw [sq4, sq4, sq4, sq4, ← Int.mul_add 16, ← Int.mul_add 16, ← Int.mul_add 16]

/-- Unrestricted 2×2 Böttcher–Wenzel inequality for ALL integer matrices `A, B : Mat2`. -/
theorem bw2x2_general_ineq (A B : Mat2) :
    (Mat2.comm A B).frobSq ≤ 2 * A.frobSq * B.frobSq := by
  have htr := bw2x2_traceless_ineq A.twiceTraceless B.twiceTraceless
    (bw2x2_twiceTraceless_trace_zero A) (bw2x2_twiceTraceless_trace_zero B)
  rw [bw2x2_twiceTraceless_comm_frobSq] at htr
  have hA_le : A.twiceTraceless.frobSq ≤ 4 * A.frobSq := by
    have hid := bw2x2_twiceTraceless_frobSq_identity A
    have hnn : (0 : Int) ≤ 2 * (A.trace * A.trace) :=
      int_mul_nonneg (Int.ofNat_le.mpr (Nat.zero_le 2)) (int_sq_nonneg _)
    have hle := rule_le_add_nonneg_right (x := A.twiceTraceless.frobSq) hnn
    rw [hid] at hle
    exact hle
  have hB_le : B.twiceTraceless.frobSq ≤ 4 * B.frobSq := by
    have hid := bw2x2_twiceTraceless_frobSq_identity B
    have hnn : (0 : Int) ≤ 2 * (B.trace * B.trace) :=
      int_mul_nonneg (Int.ofNat_le.mpr (Nat.zero_le 2)) (int_sq_nonneg _)
    have hle := rule_le_add_nonneg_right (x := B.twiceTraceless.frobSq) hnn
    rw [hid] at hle
    exact hle
  have hA0_nn : (0 : Int) ≤ A.twiceTraceless.frobSq := by
    unfold Mat2.frobSq
    exact int_add_nonneg_nonneg
      (int_add_nonneg_nonneg (int_add_nonneg_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) (int_sq_nonneg _))
      (int_sq_nonneg _)
  have hB_nn : (0 : Int) ≤ 4 * B.frobSq := by
    have hb0 : (0 : Int) ≤ B.frobSq := by
      unfold Mat2.frobSq
      exact int_add_nonneg_nonneg
        (int_add_nonneg_nonneg (int_add_nonneg_nonneg (int_sq_nonneg _) (int_sq_nonneg _)) (int_sq_nonneg _))
        (int_sq_nonneg _)
    exact int_mul_nonneg (Int.ofNat_le.mpr (Nat.zero_le 4)) hb0
  have hprod1 : A.twiceTraceless.frobSq * B.twiceTraceless.frobSq ≤
      A.twiceTraceless.frobSq * (4 * B.frobSq) :=
    int_mul_le_mul_of_nonneg_left hA0_nn hB_le
  have hprod2 : A.twiceTraceless.frobSq * (4 * B.frobSq) ≤
      (4 * A.frobSq) * (4 * B.frobSq) :=
    int_mul_le_mul_of_nonneg_right hB_nn hA_le
  have hprod := Int.le_trans hprod1 hprod2
  have h2nn : (0 : Int) ≤ (2 : Int) := Int.ofNat_le.mpr (Nat.zero_le 2)
  have h2prod := int_mul_le_mul_of_nonneg_left h2nn hprod
  rw [← Int.mul_assoc 2 A.twiceTraceless.frobSq B.twiceTraceless.frobSq] at h2prod
  have hchain := Int.le_trans htr h2prod
  have hrhs : 2 * ((4 * A.frobSq) * (4 * B.frobSq)) = 16 * (2 * A.frobSq * B.frobSq) := by
    rw [int_mul4 4 A.frobSq 4 B.frobSq]
    have h44 : (4 : Int) * 4 = 16 := rfl
    rw [h44, ← Int.mul_assoc 2 16 (A.frobSq * B.frobSq), Int.mul_comm 2 16,
        Int.mul_assoc 16 2 (A.frobSq * B.frobSq), ← Int.mul_assoc 2 A.frobSq B.frobSq]
  rw [hrhs] at hchain
  exact int_le_of_mul_le_mul_left (Int.ofNat_lt.mpr (Nat.zero_lt_succ 15)) hchain

/-- 4-scaled general 2×2 Böttcher–Wenzel gap nonnegativity. -/
theorem bw2x2_general_scaled4_nonneg (A B : Mat2) :
    (0 : Int) ≤ 4 * (2 * A.frobSq * B.frobSq - (Mat2.comm A B).frobSq) :=
  int_mul_nonneg (Int.ofNat_le.mpr (Nat.zero_le 4)) (int_sub_nonneg_of_le (bw2x2_general_ineq A B))

/-- Sharpness of 2×2 Böttcher–Wenzel on Pauli matrices `σ_z` and `σ_x`. -/
theorem bw2x2_sharp_pauli :
    let A : Mat2 := ⟨1, 0, 0, -1⟩
    let B : Mat2 := ⟨0, 1, 1, 0⟩
    (Mat2.comm A B).frobSq = 2 * A.frobSq * B.frobSq := rfl

/-! ### 4. 3×3 Sylvester `LDL^T` PSD Certificate -/

/-- Symmetric 3×3 quadratic form `a x^2 + d y^2 + f z^2 + 2 b x y + 2 c x z + 2 e y z`. -/
def quad3 (a b c d e f x y z : Int) : Int :=
  a * (x * x) + d * (y * y) + f * (z * z) + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z

/-- Leading 2×2 minor `D2 = a*d - b^2`. -/
def sylvesterD2 (a b d : Int) : Int := a * d - b * b

/-- 3×3 symmetric determinant `D3 = a*(d*f - e^2) - b*(b*f - c*e) + c*(b*e - c*d)`. -/
def sylvesterD3 (a b c d e f : Int) : Int :=
  a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)

private theorem sylvester_step1 (a b c d e f x y z : Int) :
    a * quad3 a b c d e f x y z =
      (a * x + b * y + c * z) * (a * x + b * y + c * z) +
      ((a * d - b * b) * (y * y) + 2 * (a * e - b * c) * y * z + (a * f - c * c) * (z * z)) := by
  unfold quad3
  -- Expand (a*x + (b*y + c*z))^2 directly via int_sq_add
  have hsq :
      (a * x + b * y + c * z) * (a * x + b * y + c * z) =
        a * (a * (x * x)) + a * (2 * b * x * y) + a * (2 * c * x * z) +
        ((b * b) * (y * y) + 2 * (b * c) * y * z + (c * c) * (z * z)) := by
    rw [Int.add_assoc (a * x) (b * y) (c * z), int_sq_add (a * x) (b * y + c * z),
        int_sq_add (b * y) (c * z)]
    have t1 : (a * x) * (a * x) = a * (a * (x * x)) := by
      rw [int_mul4 a x a x, Int.mul_assoc]
    have t2 : 2 * (a * x) * (b * y + c * z) = a * (2 * b * x * y) + a * (2 * c * x * z) := by
      rw [Int.mul_add]
      have p1 : 2 * (a * x) * (b * y) = a * (2 * b * x * y) := by
        rw [Int.mul_assoc 2 (a * x) (b * y), int_mul4 a x b y,
            Int.mul_assoc a b (x * y), ← Int.mul_assoc 2 a (b * (x * y)), Int.mul_comm 2 a,
            Int.mul_assoc a 2 (b * (x * y)), ← Int.mul_assoc 2 b (x * y), ← Int.mul_assoc (2 * b) x y]
      have p2 : 2 * (a * x) * (c * z) = a * (2 * c * x * z) := by
        rw [Int.mul_assoc 2 (a * x) (c * z), int_mul4 a x c z,
            Int.mul_assoc a c (x * z), ← Int.mul_assoc 2 a (c * (x * z)), Int.mul_comm 2 a,
            Int.mul_assoc a 2 (c * (x * z)), ← Int.mul_assoc 2 c (x * z), ← Int.mul_assoc (2 * c) x z]
      rw [p1, p2]
    have t3 : (b * y) * (b * y) = (b * b) * (y * y) := int_mul4 b y b y
    have t4 : 2 * (b * y) * (c * z) = 2 * (b * c) * y * z := by
      rw [Int.mul_assoc 2 (b * y) (c * z), int_mul4 b y c z,
          ← Int.mul_assoc 2 (b * c) (y * z), ← Int.mul_assoc (2 * (b * c)) y z]
    have t5 : (c * z) * (c * z) = (c * c) * (z * z) := int_mul4 c z c z
    rw [t1, t2, t3, t4, t5, ← Int.add_assoc (a * (a * (x * x))) (a * (2 * b * x * y)) (a * (2 * c * x * z))]
  have hrem :
      ((b * b) * (y * y) + 2 * (b * c) * y * z + (c * c) * (z * z)) +
      ((a * d - b * b) * (y * y) + 2 * (a * e - b * c) * y * z + (a * f - c * c) * (z * z)) =
        a * (d * (y * y)) + a * (2 * e * y * z) + a * (f * (z * z)) := by
    have r1 : (b * b) * (y * y) + (a * d - b * b) * (y * y) = a * (d * (y * y)) := by
      rw [← Int.add_mul, Int.add_comm (b * b) (a * d - b * b), int_sub_add_cancel, Int.mul_assoc]
    have r2 : 2 * (b * c) * y * z + 2 * (a * e - b * c) * y * z = a * (2 * e * y * z) := by
      rw [← Int.add_mul, ← Int.add_mul, ← Int.mul_add 2, Int.add_comm (b * c) (a * e - b * c),
          int_sub_add_cancel, ← Int.mul_assoc 2 a e, Int.mul_comm 2 a,
          Int.mul_assoc a 2 e, Int.mul_assoc a (2 * e) y, Int.mul_assoc a (2 * e * y) z]
    have r3 : (c * c) * (z * z) + (a * f - c * c) * (z * z) = a * (f * (z * z)) := by
      rw [← Int.add_mul, Int.add_comm (c * c) (a * f - c * c), int_sub_add_cancel, Int.mul_assoc]
    rw [int_add_swap ((b * b) * (y * y) + 2 * (b * c) * y * z) ((c * c) * (z * z))
        ((a * d - b * b) * (y * y) + 2 * (a * e - b * c) * y * z) ((a * f - c * c) * (z * z))]
    rw [int_add_swap ((b * b) * (y * y)) (2 * (b * c) * y * z)
        ((a * d - b * b) * (y * y)) (2 * (a * e - b * c) * y * z)]
    rw [r1, r2, r3]
  rw [hsq, Int.add_assoc _ ((b * b) * (y * y) + 2 * (b * c) * y * z + (c * c) * (z * z)) _, hrem]
  rw [Int.mul_add a, Int.mul_add a, Int.mul_add a, Int.mul_add a, Int.mul_add a]
  -- Reorder the 6 additive terms to match `a * quad3`
  generalize a * (a * (x * x)) = t0
  generalize a * (d * (y * y)) = t1
  generalize a * (f * (z * z)) = t2
  generalize a * (2 * b * x * y) = t3
  generalize a * (2 * c * x * z) = t4
  generalize a * (2 * e * y * z) = t5
  rw [Int.add_assoc (t0 + t3) t4 (t1 + t5 + t2)]
  rw [Int.add_comm t4 (t1 + t5 + t2)]
  rw [← Int.add_assoc (t0 + t3) (t1 + t5 + t2) t4]
  rw [Int.add_assoc t0 t3 (t1 + t5 + t2), Int.add_comm t3 (t1 + t5 + t2)]
  rw [← Int.add_assoc t0 (t1 + t5 + t2) t3]
  rw [Int.add_assoc t1 t5 t2, Int.add_comm t5 t2, ← Int.add_assoc t1 t2 t5]
  rw [← Int.add_assoc t0 (t1 + t2) t5, ← Int.add_assoc t0 t1 t2]
  rw [Int.add_assoc (t0 + t1 + t2) t5 t3, Int.add_comm t5 t3, ← Int.add_assoc (t0 + t1 + t2) t3 t5]
  rw [Int.add_assoc (t0 + t1 + t2 + t3) t5 t4, Int.add_comm t5 t4, ← Int.add_assoc (t0 + t1 + t2 + t3) t4 t5]

private theorem sylvester_minor_identity (a b c d e f : Int) :
    (a * d - b * b) * (a * f - c * c) - (a * e - b * c) * (a * e - b * c) =
      a * sylvesterD3 a b c d e f := by
  unfold sylvesterD3
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, int_sq_sub (a * e) (b * c)]
  have p1 : (a * d) * (a * f) = a * (a * (d * f)) := by
    rw [int_mul4 a d a f, Int.mul_assoc]
  have p2 : (a * d) * (c * c) = a * (c * (c * d)) := by
    rw [Int.mul_assoc a d (c * c), Int.mul_comm d (c * c), Int.mul_assoc c c d]
  have p3 : (b * b) * (a * f) = a * (b * (b * f)) := by
    rw [Int.mul_comm (b * b) (a * f), Int.mul_assoc a f (b * b), Int.mul_comm f (b * b),
        Int.mul_assoc b b f]
  have p4 : (b * b) * (c * c) = (b * c) * (b * c) := int_mul4 b b c c
  have p5 : (a * e) * (a * e) = a * (a * (e * e)) := by
    rw [int_mul4 a e a e, Int.mul_assoc]
  have p6 : 2 * (a * e) * (b * c) = a * (b * (c * e) + c * (b * e)) := by
    have hbe : b * (c * e) = c * (b * e) := by
      rw [← Int.mul_assoc b c e, Int.mul_comm b c, Int.mul_assoc c b e]
    rw [← hbe, ← int_two_mul_w, Int.mul_assoc 2 (a * e) (b * c), int_mul4 a e b c,
        Int.mul_assoc a b (e * c), Int.mul_comm e c, ← Int.mul_assoc 2 a (b * (c * e)),
        Int.mul_comm 2 a, Int.mul_assoc a 2 (b * (c * e))]
  rw [p1, p2, p3, p4, p5, p6]
  have hrhs_exp :
      a * (a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)) =
        ((a * (a * (d * f)) - a * (a * (e * e))) - (a * (b * (b * f)) - a * (b * (c * e)))) +
        (a * (c * (b * e)) - a * (c * (c * d))) := by
    rw [Int.mul_sub a (d * f) (e * e), Int.mul_sub b (b * f) (c * e),
        Int.mul_sub c (b * e) (c * d), Int.mul_add a, Int.mul_sub a,
        Int.mul_sub a (a * (d * f)), Int.mul_sub a (b * (b * f)), Int.mul_sub a (c * (b * e))]
  rw [hrhs_exp, Int.mul_add a (b * (c * e)) (c * (b * e))]
  generalize a * (a * (d * f)) = t_adf
  generalize a * (a * (e * e)) = t_aee
  generalize a * (b * (b * f)) = t_bbf
  generalize a * (b * (c * e)) = t_bce
  generalize a * (c * (b * e)) = t_cbe
  generalize a * (c * (c * d)) = t_ccd
  generalize (b * c) * (b * c) = t_bc2
  -- LHS = ((t_adf - t_ccd) - (t_bbf - t_bc2)) - ((t_aee - (t_bce + t_cbe)) + t_bc2)
  -- RHS = ((t_adf - t_aee) - (t_bbf - t_bce)) + (t_cbe - t_ccd)
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_add,
      Int.neg_neg, Int.neg_neg, Int.neg_neg]
  -- Cancel t_bc2 + (-t_bc2) on LHS
  rw [int_add_swap (t_adf + -t_ccd) (-t_bbf + t_bc2) (-t_aee + (t_bce + t_cbe)) (-t_bc2)]
  rw [Int.add_assoc (-t_bbf) t_bc2 (-t_bc2), Int.add_right_neg, Int.add_zero]
  -- Now LHS = ((t_adf + -t_ccd) + (-t_aee + (t_bce + t_cbe))) + -t_bbf
  --     RHS = ((t_adf + -t_aee) + (-t_bbf + t_bce)) + (t_cbe + -t_ccd)
  rw [int_add_swap t_adf (-t_ccd) (-t_aee) (t_bce + t_cbe)]
  rw [Int.add_assoc (t_adf + -t_aee) (-t_ccd + (t_bce + t_cbe)) (-t_bbf)]
  rw [Int.add_comm (-t_ccd + (t_bce + t_cbe)) (-t_bbf)]
  rw [Int.add_comm (-t_ccd) (t_bce + t_cbe)]
  rw [Int.add_assoc t_bce t_cbe (-t_ccd)]
  rw [← Int.add_assoc (-t_bbf) t_bce (t_cbe + -t_ccd)]
  rw [← Int.add_assoc (t_adf + -t_aee) (-t_bbf + t_bce) (t_cbe + -t_ccd)]

/-- Exact 3×3 Sylvester `LDL^T` algebraic identity over `Int`. -/
theorem sylvester_3x3_ldl_identity (a b c d e f x y z : Int) :
    (a * sylvesterD2 a b d) * quad3 a b c d e f x y z =
      sylvesterD2 a b d * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
      ((sylvesterD2 a b d * y + (a * e - b * c) * z) *
       (sylvesterD2 a b d * y + (a * e - b * c) * z)) +
      a * sylvesterD3 a b c d e f * (z * z) := by
  have h1 := sylvester_step1 a b c d e f x y z
  have h2 := schur_2x2_identity (a * d - b * b) (a * e - b * c) (a * f - c * c) y z
  have h3 := sylvester_minor_identity a b c d e f
  rw [h3] at h2
  have hmul : (a * sylvesterD2 a b d) * quad3 a b c d e f x y z =
      sylvesterD2 a b d * (a * quad3 a b c d e f x y z) := by
    rw [Int.mul_comm a (sylvesterD2 a b d), Int.mul_assoc]
  rw [hmul, h1, Int.mul_add (sylvesterD2 a b d)]
  unfold sylvesterD2 at *
  rw [h2, ← Int.add_assoc]

/-- 3×3 Sylvester criterion PSD theorem over `Int`: `a > 0`, `D2 > 0`, `D3 ≥ 0` ⇒ `quad3 ≥ 0`. -/
theorem sylvester_3x3_psd_nonneg {a b c d e f : Int}
    (ha : (0 : Int) < a)
    (hD2 : (0 : Int) < sylvesterD2 a b d)
    (hD3 : (0 : Int) ≤ sylvesterD3 a b c d e f) (x y z : Int) :
    (0 : Int) ≤ quad3 a b c d e f x y z := by
  have hpos : (0 : Int) < a * sylvesterD2 a b d := int_mul_pos ha hD2
  have ht1 : (0 : Int) ≤ sylvesterD2 a b d * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) :=
    int_mul_nonneg (Int.le_of_lt hD2) (int_sq_nonneg _)
  have ht2 : (0 : Int) ≤ (sylvesterD2 a b d * y + (a * e - b * c) * z) *
      (sylvesterD2 a b d * y + (a * e - b * c) * z) := int_sq_nonneg _
  have ht3 : (0 : Int) ≤ a * sylvesterD3 a b c d e f * (z * z) :=
    int_mul_nonneg (int_mul_nonneg (Int.le_of_lt ha) hD3) (int_sq_nonneg z)
  have hsum := int_add_nonneg_nonneg (int_add_nonneg_nonneg ht1 ht2) ht3
  rw [← sylvester_3x3_ldl_identity] at hsum
  exact int_nonneg_of_mul_nonneg_left hpos hsum

/-! ### 5. Exact `ZSqrt2` Ring (`ℤ[√2]`) & Altschuler–Parrilo `T = 3` Silver Pivots -/

/-- Exact element `a + b * √2` in `ℤ[√2]`. -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def ZSqrt2.add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def ZSqrt2.sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def ZSqrt2.neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def ZSqrt2.conj (x : ZSqrt2) : ZSqrt2 := ⟨x.a, -x.b⟩
def ZSqrt2.mul (x y : ZSqrt2) : ZSqrt2 :=
  ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

/-- Algebraic field norm `N(a + b√2) = a^2 - 2*b^2`. -/
def ZSqrt2.norm (x : ZSqrt2) : Int := x.a * x.a - 2 * (x.b * x.b)

/-- Exact positive-cone predicate `a + b√2 > 0` in `ℤ[√2]` without reals or `Classical.choice`. -/
def ZSqrt2.isPosProp (x : ZSqrt2) : Prop :=
  ((0 : Int) ≤ x.a ∧ (0 : Int) ≤ x.b ∧ ((0 : Int) < x.a ∨ (0 : Int) < x.b)) ∨
  ((0 : Int) < x.a ∧ 2 * (x.b * x.b) < x.a * x.a) ∨
  ((0 : Int) < x.b ∧ x.a * x.a < 2 * (x.b * x.b))

/-- Decidable executable positivity checker for `a + b√2 > 0` (exact integer arithmetic). -/
def ZSqrt2.isPos (x : ZSqrt2) : Bool :=
  match x.a, x.b with
  | Int.ofNat 0, Int.ofNat 0 => false
  | Int.ofNat _, Int.ofNat _ => true
  | Int.ofNat (Nat.succ _), Int.negSucc _ => decide (2 * (x.b * x.b) < x.a * x.a)
  | Int.ofNat 0, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat (Nat.succ _) => decide (x.a * x.a < 2 * (x.b * x.b))
  | Int.negSucc _, Int.ofNat 0 => false
  | Int.negSucc _, Int.negSucc _ => false

theorem zsqrt2_add_comm (x y : ZSqrt2) : ZSqrt2.add x y = ZSqrt2.add y x := by
  unfold ZSqrt2.add
  rw [Int.add_comm x.a y.a, Int.add_comm x.b y.b]

theorem zsqrt2_mul_comm (x y : ZSqrt2) : ZSqrt2.mul x y = ZSqrt2.mul y x := by
  unfold ZSqrt2.mul
  rw [Int.mul_comm x.a y.a, Int.mul_comm x.b y.b, Int.mul_comm x.a y.b,
      Int.mul_comm x.b y.a, Int.add_comm (y.b * x.a) (y.a * x.b)]

theorem zsqrt2_mul_conj_eq_norm (x : ZSqrt2) :
    ZSqrt2.mul x x.conj = ⟨x.norm, 0⟩ := by
  unfold ZSqrt2.mul ZSqrt2.conj ZSqrt2.norm
  dsimp only
  have h1 : x.a * x.a + 2 * (x.b * -x.b) = x.a * x.a - 2 * (x.b * x.b) := by
    rw [Int.mul_neg, Int.mul_neg, ← Int.sub_eq_add_neg]
  have h2 : x.a * -x.b + x.b * x.a = 0 := by
    rw [Int.mul_neg, Int.mul_comm x.b x.a, Int.add_left_neg]
  rw [h1, h2]

theorem zsqrt2_norm_mul (x y : ZSqrt2) :
    (ZSqrt2.mul x y).norm = x.norm * y.norm := by
  unfold ZSqrt2.mul ZSqrt2.norm
  dsimp only
  rw [int_sq_add (x.a * y.a) (2 * (x.b * y.b)), int_sq_add (x.a * y.b) (x.b * y.a)]
  rw [Int.mul_add 2, Int.mul_add 2]
  have hcr : 2 * (x.a * y.a) * (2 * (x.b * y.b)) = 2 * (2 * (x.a * y.b) * (x.b * y.a)) := by
    rw [Int.mul_assoc 2 (x.a * y.a) (2 * (x.b * y.b)), Int.mul_comm (x.a * y.a) (2 * (x.b * y.b)),
        Int.mul_assoc 2 (x.b * y.b) (x.a * y.a), Int.mul_assoc 2 (x.a * y.b) (x.b * y.a)]
    congr 1; congr 1
    rw [int_mul4 x.b y.b x.a y.a, int_mul4 x.a y.b x.b y.a,
        Int.mul_comm x.b x.a, Int.mul_comm y.b y.a]
  have t1 : (x.a * y.a) * (x.a * y.a) = (x.a * x.a) * (y.a * y.a) := int_mul4 x.a y.a x.a y.a
  have t2 : (2 * (x.b * y.b)) * (2 * (x.b * y.b)) =
      (2 * (x.b * x.b)) * (2 * (y.b * y.b)) := by
    rw [int_mul4 2 (x.b * y.b) 2 (x.b * y.b), int_mul4 x.b y.b x.b y.b,
        int_mul4 2 (x.b * x.b) 2 (y.b * y.b)]
  have t3 : 2 * ((x.a * y.b) * (x.a * y.b)) = (x.a * x.a) * (2 * (y.b * y.b)) := by
    rw [int_mul4 x.a y.b x.a y.b, Int.mul_comm 2 ((x.a * x.a) * (y.b * y.b)),
        Int.mul_assoc (x.a * x.a) (y.b * y.b) 2, Int.mul_comm (y.b * y.b) 2]
  have t4 : 2 * ((x.b * y.a) * (x.b * y.a)) = (2 * (x.b * x.b)) * (y.a * y.a) := by
    rw [int_mul4 x.b y.a x.b y.a, ← Int.mul_assoc]
  rw [hcr, t1, t2, t3, t4]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  generalize (x.a * x.a) * (y.a * y.a) = A
  generalize (x.a * x.a) * (2 * (y.b * y.b)) = B
  generalize (2 * (x.b * x.b)) * (y.a * y.a) = C
  generalize (2 * (x.b * x.b)) * (2 * (y.b * y.b)) = D
  generalize 2 * (2 * (x.a * y.b) * (x.b * y.a)) = E
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_add, Int.neg_add, Int.neg_neg]
  rw [int_add_swap (A + E) D (-B + -E) (-C)]
  rw [int_add_swap A E (-B) (-E), Int.add_right_neg, Int.add_zero]
  rw [Int.add_comm D (-C)]

theorem zsqrt2_pos_of_a_pos_norm_pos {x : ZSqrt2} (ha : (0 : Int) < x.a)
    (hn : (0 : Int) < x.norm) : x.isPosProp := by
  exact Or.inr (Or.inl ⟨ha, int_lt_of_sub_pos hn⟩)

theorem zsqrt2_pos_of_nonneg_parts {x : ZSqrt2} (ha : (0 : Int) < x.a)
    (hb : (0 : Int) ≤ x.b) : x.isPosProp := by
  exact Or.inl ⟨Int.le_of_lt ha, hb, Or.inl ha⟩

/-- Soundness of executable `ZSqrt2.isPos`: `x.isPos = true → x.isPosProp`. -/
theorem zsqrt2_isPos_sound (x : ZSqrt2) (h : x.isPos = true) : x.isPosProp := by
  cases x with
  | mk a b =>
    unfold ZSqrt2.isPos at h
    dsimp only at h
    cases a with
    | ofNat m =>
      cases m with
      | zero =>
        cases b with
        | ofNat n =>
          cases n with
          | zero => exact Bool.noConfusion h
          | succ n' =>
            exact Or.inl ⟨Int.le_refl 0, Int.natCast_nonneg (n' + 1),
              Or.inr (Int.ofNat_lt.mpr (Nat.zero_lt_succ n'))⟩
        | negSucc _ => exact Bool.noConfusion h
      | succ m' =>
        cases b with
        | ofNat n =>
          exact Or.inl ⟨Int.natCast_nonneg (m' + 1), Int.natCast_nonneg n,
            Or.inl (Int.ofNat_lt.mpr (Nat.zero_lt_succ m'))⟩
        | negSucc n =>
          exact Or.inr (Or.inl ⟨Int.ofNat_lt.mpr (Nat.zero_lt_succ m'), of_decide_eq_true h⟩)
    | negSucc m =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => exact Bool.noConfusion h
        | succ n' =>
          exact Or.inr (Or.inr ⟨Int.ofNat_lt.mpr (Nat.zero_lt_succ n'), of_decide_eq_true h⟩)
      | negSucc _ => exact Bool.noConfusion h

/-- Altschuler–Parrilo `T = 3` Silver pivot 1 (`17 - 6√2 > 0`, norm `17^2 - 2*6^2 = 289 - 72 = 217` ... wait: `2 * 36 = 72`, `17^2 - 2*6^2 = 217 > 0`!).
    Note: `17 - 6√2` has `17^2 = 289 > 72 = 2*36`; and `17 - 12√2` has `17^2 = 289 > 288 = 2*12^2`!
    We certify BOTH `17 - 6√2 > 0` (the exact `SilverStepsizeT3Mathlib.lean` `h_D_1` pivot)
    AND the sharp Pell unit `17 - 12√2 > 0` (`17^2 = 289 > 288 = 2*12^2`)! -/
theorem silver_t3_pivot1_pos : (⟨17, -6⟩ : ZSqrt2).isPosProp :=
  zsqrt2_pos_of_a_pos_norm_pos
    (Int.ofNat_lt.mpr (Nat.zero_lt_succ 16))
    (Int.ofNat_lt.mpr (Nat.zero_lt_succ 216))

/-- Sharp Pell unit positivity `17 - 12√2 > 0` via `17^2 = 289 > 288 = 2 * 12^2`. -/
theorem silver_pell_unit_17_12_pos : (⟨17, -12⟩ : ZSqrt2).isPosProp :=
  zsqrt2_pos_of_a_pos_norm_pos
    (Int.ofNat_lt.mpr (Nat.zero_lt_succ 16))
    (Int.ofNat_lt.mpr (Nat.zero_lt_succ 0))

/-- Altschuler–Parrilo `T = 3` Silver rate denominator `10 + 8√2 > 0`. -/
theorem silver_t3_rate_denom_pos : (⟨10, 8⟩ : ZSqrt2).isPosProp :=
  zsqrt2_pos_of_nonneg_parts
    (Int.ofNat_lt.mpr (Nat.zero_lt_succ 9))
    (Int.natCast_nonneg 8)

/-- All four `ℚ(√2)` diagonal pivots of `SilverStepsizeT3Mathlib.lean` are strictly positive:
    `5 + 4√2`, `17 - 6√2`, `7 + 28√2`, `13 + 16√2`. -/
theorem silver_t3_all_pivots_pos :
    (⟨5, 4⟩ : ZSqrt2).isPosProp ∧
    (⟨17, -6⟩ : ZSqrt2).isPosProp ∧
    (⟨7, 28⟩ : ZSqrt2).isPosProp ∧
    (⟨13, 16⟩ : ZSqrt2).isPosProp :=
  ⟨zsqrt2_pos_of_nonneg_parts (Int.ofNat_lt.mpr (Nat.zero_lt_succ 4)) (Int.natCast_nonneg 4),
   silver_t3_pivot1_pos,
   zsqrt2_pos_of_nonneg_parts (Int.ofNat_lt.mpr (Nat.zero_lt_succ 6)) (Int.natCast_nonneg 28),
   zsqrt2_pos_of_nonneg_parts (Int.ofNat_lt.mpr (Nat.zero_lt_succ 12)) (Int.natCast_nonneg 16)⟩

/-! ### 6. Cleared-Denominator Polyak Heavy-Ball Strict Acceleration & Lyapunov PSD -/

/-- Exact cleared-denominator algebraic gap proving Polyak Heavy-Ball strictly beats optimal GD:
    `((l + m)(l^2 - m^2))^2 - ((l - m)(l^2 + m^2))^2 = 4 l m (l - m)^2 (l^2 + l m + m^2)`. -/
theorem heavy_ball_beats_gd_identity (l m : Int) :
    ((l + m) * (l * l - m * m)) * ((l + m) * (l * l - m * m)) -
    ((l - m) * (l * l + m * m)) * ((l - m) * (l * l + m * m)) =
      4 * l * m * ((l - m) * (l - m)) * (l * l + l * m + m * m) := by
  have hfac : (l + m) * (l * l - m * m) = (l - m) * ((l + m) * (l + m)) := by
    rw [int_sq_diff l m, Int.mul_comm (l + m) ((l - m) * (l + m)),
        Int.mul_assoc (l - m) (l + m) (l + m)]
  rw [hfac, int_mul4 (l - m) ((l + m) * (l + m)) (l - m) ((l + m) * (l + m)),
      int_mul4 (l - m) (l * l + m * m) (l - m) (l * l + m * m), ← Int.mul_sub]
  rw [int_sq_diff ((l + m) * (l + m)) (l * l + m * m)]
  have hdiff : (l + m) * (l + m) - (l * l + m * m) = 2 * l * m := by
    rw [int_sq_add l m, Int.add_assoc (l * l) (2 * l * m) (m * m),
        Int.add_comm (2 * l * m) (m * m), ← Int.add_assoc (l * l) (m * m) (2 * l * m),
        Int.add_comm (l * l + m * m) (2 * l * m), int_add_sub_cancel]
  have hsum : (l + m) * (l + m) + (l * l + m * m) = 2 * (l * l + l * m + m * m) := by
    rw [int_sq_add l m, Int.mul_add 2, Int.mul_add 2]
    rw [int_add_swap (l * l + 2 * l * m) (m * m) (l * l) (m * m)]
    rw [Int.add_assoc (l * l) (2 * l * m) (l * l), Int.add_comm (2 * l * m) (l * l),
        ← Int.add_assoc (l * l) (l * l) (2 * l * m), ← int_two_mul_w (l * l),
        ← int_two_mul_w (m * m), Int.mul_assoc 2 l m]
  rw [hdiff, hsum]
  rw [← Int.mul_assoc ((l - m) * (l - m)) (2 * l * m) (2 * (l * l + l * m + m * m))]
  rw [Int.mul_comm ((l - m) * (l - m)) (2 * l * m)]
  rw [Int.mul_assoc (2 * l * m) ((l - m) * (l - m)) (2 * (l * l + l * m + m * m))]
  rw [Int.mul_comm ((l - m) * (l - m)) (2 * (l * l + l * m + m * m))]
  rw [Int.mul_assoc 2 (l * l + l * m + m * m) ((l - m) * (l - m))]
  rw [← Int.mul_assoc (2 * l * m) 2 ((l * l + l * m + m * m) * ((l - m) * (l - m)))]
  have h4lm : (2 * l * m) * 2 = 4 * l * m := by
    rw [Int.mul_comm (2 * l * m) 2, ← Int.mul_assoc 2 (2 * l) m, ← Int.mul_assoc 2 2 l]
    rfl
  rw [h4lm, Int.mul_comm (l * l + l * m + m * m) ((l - m) * (l - m)), ← Int.mul_assoc]

/-- Polyak Heavy-Ball strictly beats optimal gradient descent for all `l_rt > mu_rt > 0`. -/
theorem heavy_ball_beats_gd_strict {l_rt mu_rt : Int}
    (hmu : (0 : Int) < mu_rt) (hlt : mu_rt < l_rt) :
    ((l_rt - mu_rt) * (l_rt * l_rt + mu_rt * mu_rt)) *
      ((l_rt - mu_rt) * (l_rt * l_rt + mu_rt * mu_rt)) <
    ((l_rt + mu_rt) * (l_rt * l_rt - mu_rt * mu_rt)) *
      ((l_rt + mu_rt) * (l_rt * l_rt - mu_rt * mu_rt)) := by
  have hl : (0 : Int) < l_rt := Int.lt_trans hmu hlt
  have hdiff : (0 : Int) < l_rt - mu_rt := int_sub_pos_of_lt hlt
  have h4 : (0 : Int) < 4 := Int.ofNat_lt.mpr (Nat.zero_lt_succ 3)
  have h4lm : (0 : Int) < 4 * l_rt * mu_rt := int_mul_pos (int_mul_pos h4 hl) hmu
  have hsq : (0 : Int) < (l_rt - mu_rt) * (l_rt - mu_rt) := int_mul_pos hdiff hdiff
  have hq : (0 : Int) < l_rt * l_rt + l_rt * mu_rt + mu_rt * mu_rt :=
    int_add_pos_nonneg
      (int_add_pos_nonneg (int_mul_pos hl hl) (Int.le_of_lt (int_mul_pos hl hmu)))
      (int_sq_nonneg mu_rt)
  have hgap : (0 : Int) < 4 * l_rt * mu_rt * ((l_rt - mu_rt) * (l_rt - mu_rt)) *
      (l_rt * l_rt + l_rt * mu_rt + mu_rt * mu_rt) :=
    int_mul_pos (int_mul_pos h4lm hsq) hq
  rw [← heavy_ball_beats_gd_identity] at hgap
  exact int_lt_of_sub_pos hgap

/-- Exact 1-step Polyak Heavy-Ball spectral Lyapunov contraction equality (over any ring `Int`). -/
theorem heavy_ball_1step_contraction_identity (t r u v : Int) :
    let u_next := t * u - r * r * v
    u_next * u_next - t * u_next * u + r * r * (u * u) =
      r * r * (u * u - t * u * v + r * r * (v * v)) := by
  dsimp only
  rw [int_sq_sub (t * u) (r * r * v)]
  rw [Int.mul_sub t (t * u) (r * r * v), Int.sub_mul (t * (t * u)) (t * (r * r * v)) u]
  rw [Int.mul_add (r * r), Int.mul_sub (r * r)]
  have e1 : (t * u) * (t * u) = t * (t * u) * u := by
    rw [int_mul4 t u t u, ← Int.mul_assoc t t u, Int.mul_assoc (t * t) u u]
  have e2 : 2 * (t * u) * (r * r * v) = t * (r * r * v) * u + r * r * (t * u * v) := by
    have h1 : t * (r * r * v) * u = (r * r) * (t * u * v) := by
      rw [Int.mul_comm t (r * r * v), Int.mul_assoc (r * r) v t, Int.mul_assoc (r * r) (v * t) u,
          Int.mul_comm v t, Int.mul_assoc t v u, Int.mul_comm v u, ← Int.mul_assoc t u v]
    have h2 : 2 * (t * u) * (r * r * v) = 2 * ((r * r) * (t * u * v)) := by
      rw [Int.mul_assoc 2 (t * u) (r * r * v), Int.mul_comm (t * u) (r * r * v),
          Int.mul_assoc (r * r) v (t * u), Int.mul_comm v (t * u)]
    rw [h1, h2, int_two_mul_w]
  have e3 : (r * r * v) * (r * r * v) = (r * r) * ((r * r) * (v * v)) := by
    rw [int_mul4 (r * r) v (r * r) v, Int.mul_assoc]
  rw [e1, e2, e3]
  generalize t * (t * u) * u = A
  generalize t * (r * r * v) * u = B
  generalize r * r * (t * u * v) = C
  generalize r * r * (r * r * (v * v)) = D
  generalize r * r * (u * u) = E
  -- LHS = ((A - (B + C) + D) - (A - B)) + E = (D - C) + E = (E - C) + D = RHS!
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [Int.neg_add, Int.neg_add, Int.neg_neg]
  rw [Int.add_assoc (A + (-B + -C)) D (-A + B)]
  rw [Int.add_comm D (-A + B)]
  rw [← Int.add_assoc (A + (-B + -C)) (-A + B) D]
  rw [int_add_swap A (-B + -C) (-A) B, Int.add_right_neg, Int.zero_add]
  rw [Int.add_comm (-B) (-C), Int.add_assoc (-C) (-B) B, Int.add_left_neg, Int.add_zero]
  rw [Int.add_comm (-C) D, Int.add_assoc D (-C) E, Int.add_comm (-C) E,
      Int.add_comm D (E + -C)]

/-- Cleared-denominator Polyak Heavy-Ball spectral Lyapunov PSD:
    `4 * (u^2 - t*u*v + r^2*v^2) ≥ 0` whenever `t^2 ≤ 4*r^2` (equivalently `λ ∈ [μ, L]`). -/
theorem heavy_ball_lyapunov_psd_cleared {t r : Int} (hdisc : t * t ≤ 4 * (r * r)) (u v : Int) :
    (0 : Int) ≤ 4 * (u * u - t * u * v + r * r * (v * v)) := by
  have hid :
      4 * (u * u - t * u * v + r * r * (v * v)) =
        (2 * u - t * v) * (2 * u - t * v) + (4 * (r * r) - t * t) * (v * v) := by
    rw [int_sq_sub (2 * u) (t * v)]
    have t1 : (2 * u) * (2 * u) = 4 * (u * u) := by rw [int_mul4 2 u 2 u]; rfl
    have t2 : 2 * (2 * u) * (t * v) = 4 * (t * u * v) := by
      rw [← Int.mul_assoc 2 2 u, Int.mul_assoc (2 * 2) u (t * v), Int.mul_comm u (t * v),
          Int.mul_assoc t v u, Int.mul_comm v u, ← Int.mul_assoc t u v]
      rfl
    have t3 : (t * v) * (t * v) = (t * t) * (v * v) := int_mul4 t v t v
    have t4 : (4 * (r * r) - t * t) * (v * v) = 4 * (r * r * (v * v)) - (t * t) * (v * v) := by
      rw [Int.sub_mul, Int.mul_assoc 4 (r * r) (v * v)]
    rw [t1, t2, t3, t4, Int.mul_add 4, Int.mul_sub 4]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc (4 * (u * u) + -(4 * (t * u * v))) ((t * t) * (v * v)) _]
    rw [Int.add_comm (4 * (r * r * (v * v))) (-((t * t) * (v * v)))]
    rw [← Int.add_assoc ((t * t) * (v * v)) (-((t * t) * (v * v))) (4 * (r * r * (v * v)))]
    rw [Int.add_right_neg, Int.zero_add, ← Int.sub_eq_add_neg]
  rw [hid]
  exact int_add_nonneg_nonneg
    (int_sq_nonneg _)
    (int_mul_nonneg (int_sub_nonneg_of_le hdisc) (int_sq_nonneg v))

end NeuralDecompileCert
