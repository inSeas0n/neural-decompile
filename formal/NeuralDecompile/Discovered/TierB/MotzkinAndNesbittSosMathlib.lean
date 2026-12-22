module

public import NeuralDecompile.CertBase

namespace NeuralDecompile.Discovered.TierB

/-!
# Artin 17th-Problem Motzkin Rational SOS, Nesbitt Inequality & Preorder E-Graph `calc` Proofs

Combines:
  1. `motzkin_artin_rational_sos_mathlib`: Clarabel SDP + `facial_reduce_and_ldl` exact
     3-square rational SOS proof of Motzkin's non-SOS nonnegative polynomial
     `x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1 ≥ 0`.
  2. `nesbitt_inequality_mathlib`: sharp symmetric rational inequality
     `3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)` for `a, b, c > 0`.
  3. `preorder_weighted_young_calc` & `preorder_cauchy_schwarz_3d_calc`: verified Lean 4
     `calc` proofs compiled directly from the Rust preorder e-graph engine.
Kernel-checked with standard Lean axioms only.
-/

/-- Motzkin polynomial nonnegativity (Artin's 17th problem canonical witness: globally
nonnegative yet not a polynomial SOS), certified via Clarabel's exact 3-square rational SOS. -/
public theorem motzkin_artin_rational_sos_mathlib (x y : ℝ) :
    0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
  by_cases h0 : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx; subst hy; norm_num
  · have hm_pos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have h_id :
        (x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1) =
          (-x^3*y - x*y^3 + 2*x*y) ^ 2 + (x*y^2 - x) ^ 2 + (x^2*y - y) ^ 2 := by ring
    have h_rhs : 0 ≤ (-x^3*y - x*y^3 + 2*x*y) ^ 2 + (x*y^2 - x) ^ 2 + (x^2*y - y) ^ 2 := by positivity
    exact NeuralDecompile.nonneg_of_mul_nonneg_left hm_pos (h_id ▸ h_rhs)

/-- Nesbitt's sharp symmetric rational inequality `3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)`
for all `0 < a, 0 < b, 0 < c`. -/
public theorem nesbitt_inequality_mathlib {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (3 / 2 : ℝ) ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have hbc : 0 < b + c := add_pos hb hc
  have hca : 0 < c + a := add_pos hc ha
  have hab : 0 < a + b := add_pos ha hb
  have hden_pos : 0 < 2 * (b + c) * (c + a) * (a + b) := by positivity
  have hbc_ne : b + c ≠ 0 := ne_of_gt hbc
  have hca_ne : c + a ≠ 0 := ne_of_gt hca
  have hab_ne : a + b ≠ 0 := ne_of_gt hab
  have h_id :
      2 * (b + c) * (c + a) * (a + b) *
          (a / (b + c) + b / (c + a) + c / (a + b) - (3 / 2 : ℝ)) =
        (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 := by
    field_simp [hbc_ne, hca_ne, hab_ne]
    ring
  have h_rhs :
      0 ≤ (a + b) * (a - b) ^ 2 + (b + c) * (b - c) ^ 2 + (c + a) * (c - a) ^ 2 := by
    positivity
  have h_gap := NeuralDecompile.nonneg_of_mul_nonneg_left hden_pos (h_id ▸ h_rhs)
  linarith

/-- Preorder e-graph compiled weighted Young inequality `calc` proof. -/
public theorem preorder_weighted_young_calc (a b eps : ℝ) (h_pos_eps : (0 : ℝ) < eps) :
    (2 * (a * b)) ≤ ((eps * ((a) ^ 2)) + ((1 / eps) * ((b) ^ 2))) := by
  calc
    (2 * (a * b)) ≤ ((eps * ((a) ^ 2)) + ((1 / eps) * ((b) ^ 2))) := by have h_sq := sq_nonneg ((eps) * (a) - (b)); field_simp; nlinarith

/-- Preorder e-graph compiled 3D Cauchy–Schwarz inequality `calc` proof. -/
public theorem preorder_cauchy_schwarz_3d_calc (a1 a2 a3 b1 b2 b3 : ℝ) :
    (((((a1 * b1) + (a2 * b2)) + (a3 * b3))) ^ 2) ≤ (((((a1) ^ 2) + ((a2) ^ 2)) + ((a3) ^ 2)) * ((((b1) ^ 2) + ((b2) ^ 2)) + ((b3) ^ 2))) := by
  calc
    (((((a1 * b1) + (a2 * b2)) + (a3 * b3))) ^ 2) ≤ (((((a1) ^ 2) + ((a2) ^ 2)) + ((a3) ^ 2)) * ((((b1) ^ 2) + ((b2) ^ 2)) + ((b3) ^ 2))) := by nlinarith [sq_nonneg ((a1) * (b2) - (a2) * (b1)), sq_nonneg ((a1) * (b3) - (a3) * (b1)), sq_nonneg ((a2) * (b3) - (a3) * (b2))]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.motzkin_artin_rational_sos_mathlib
#print axioms NeuralDecompile.Discovered.TierB.nesbitt_inequality_mathlib
#print axioms NeuralDecompile.Discovered.TierB.preorder_weighted_young_calc
#print axioms NeuralDecompile.Discovered.TierB.preorder_cauchy_schwarz_3d_calc
