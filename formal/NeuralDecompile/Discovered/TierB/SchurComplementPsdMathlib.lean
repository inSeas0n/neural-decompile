module

public import NeuralDecompile.CertBase

open Matrix

namespace NeuralDecompile.Discovered.TierB

/-!
Auto-emitted Tier-B Mathlib4 `v4.36.0` theorem `schur_complement_det_mathlib`.
Proves the universal Schur-complement determinant law via Mathlib4
`Matrix.det_fromBlocks₁₁` and binds the extracted rational formula directly
to 3×3 `(Fin 2 ⊕ Fin 1)` block matrices.
-/

public theorem schur_complement_det_mathlib_universal
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det / A.det = (D - C * A⁻¹ * B).det := by
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  have hdet := Matrix.det_fromBlocks₁₁ A B C D
  rw [Matrix.invOf_eq_nonsing_inv] at hdet
  rw [hdet, mul_div_cancel_left₀ _ hA]

public theorem schur_complement_det_mathlib
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
    (hA : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det / A.det = ((((A 0 0) * (A 1 1) * (D 0 0)) + ((A 0 1) * (B 1 0) * (C 0 0)) + ((A 1 0) * (B 0 0) * (C 0 1)) + ((-1 : ℝ) * (A 0 0) * (B 1 0) * (C 0 1)) + ((-1 : ℝ) * (A 0 1) * (A 1 0) * (D 0 0)) + ((-1 : ℝ) * (A 1 1) * (B 0 0) * (C 0 0))) / (((A 0 0) * (A 1 1)) + ((-1 : ℝ) * (A 0 1) * (A 1 0)))) := by
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  have hdet := Matrix.det_fromBlocks₁₁ A B C D
  rw [Matrix.invOf_eq_nonsing_inv] at hdet
  rw [hdet, mul_div_cancel_left₀ _ hA]
  have hA_det : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hA_ne_exp : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by rwa [← hA_det]
  have h_den_eq : ((((A 0 0) * (A 1 1)) + ((-1 : ℝ) * (A 0 1) * (A 1 0)))) = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by ring
  simp only [Matrix.det_fin_one, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hA_det, h_den_eq,
    Ring.inverse_eq_inv']
  field_simp [hA_ne_exp]
  ring


/-- 2×2 Schur-complement PSD quadratic certificate: `a > 0` and `b^2 ≤ a * c` imply
`0 ≤ a * x^2 + 2 * b * x * y + c * y^2` for all `x, y : ℝ`. -/
public theorem schur_2x2_psd_quad_mathlib
    {a b c x y : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * c) :
    0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have h_det_nn : 0 ≤ a * c - b ^ 2 := sub_nonneg.mpr hdet
  have h_id :
      a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
        (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  have h_rhs : 0 ≤ (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by positivity
  exact NeuralDecompile.nonneg_of_mul_nonneg_left ha (h_id ▸ h_rhs)

/-- 3×3 Sylvester criterion / exact rational `LDL^T` PSD certificate: if the leading
principal minors satisfy `0 < a`, `0 < a * d - b^2`, and `0 ≤ det M`, then the
symmetric 3×3 quadratic form is nonnegative for all `x, y, z : ℝ`. -/
public theorem sylvester_3x3_psd_quad_mathlib
    {a b c d e f x y z : ℝ}
    (ha : 0 < a)
    (hD2 : 0 < a * d - b ^ 2)
    (hD3 : 0 ≤ a * (d * f - e ^ 2) - b * (b * f - c * e) + c * (b * e - c * d)) :
    0 ≤ a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z := by
  set D2 : ℝ := a * d - b ^ 2
  set D3 : ℝ := a * (d * f - e ^ 2) - b * (b * f - c * e) + c * (b * e - c * d)
  have hm_pos : 0 < a * D2 := mul_pos ha hD2
  have h_id :
      (a * D2) *
          (a * x ^ 2 + d * y ^ 2 + f * z ^ 2 + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z) =
        D2 * (a * x + b * y + c * z) ^ 2 +
          (D2 * y + (a * e - b * c) * z) ^ 2 +
          a * D3 * z ^ 2 := by
    dsimp only [D2, D3]
    ring
  have h_rhs :
      0 ≤ D2 * (a * x + b * y + c * z) ^ 2 +
          (D2 * y + (a * e - b * c) * z) ^ 2 +
          a * D3 * z ^ 2 := by positivity
  exact NeuralDecompile.nonneg_of_mul_nonneg_left hm_pos (h_id ▸ h_rhs)

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.schur_complement_det_mathlib
#print axioms NeuralDecompile.Discovered.TierB.schur_complement_det_mathlib_universal
#print axioms NeuralDecompile.Discovered.TierB.schur_2x2_psd_quad_mathlib
#print axioms NeuralDecompile.Discovered.TierB.sylvester_3x3_psd_quad_mathlib
