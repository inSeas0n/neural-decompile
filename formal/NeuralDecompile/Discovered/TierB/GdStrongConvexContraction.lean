module

public import NeuralDecompile.CertBase

open scoped RealInnerProductSpace

namespace NeuralDecompile.Discovered.TierB

/-!
# Optimal-Stepsize Gradient Descent Contraction on `F_{μ, L}`

Proves Nesterov Theorem 2.1.12 two-sided cocoercivity and the sharp optimal-stepsize
(`η = 2 / (μ + L)`) contraction bound
`‖(x - (2 / (μ + L)) • g x) - x_star‖ ^ 2 ≤ ((L - μ) / (L + μ)) ^ 2 * ‖x - x_star‖ ^ 2`
over ANY real `InnerProductSpace ℝ E` and `IsStrongConvexSmooth μ L f g`.
Kernel-checked with standard Lean axioms only.
-/

/-- Nesterov Theorem 2.1.12 exact two-sided cocoercivity on `F_{μ, L}` over ANY real
`InnerProductSpace ℝ E`, proved by symmetrizing `cocoercive_interp_FmuL`. -/
public theorem cocoercive_grad_lower_FmuL
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsStrongConvexSmooth μ L f g) (x y : E) :
    (μ * L / (μ + L)) * ‖x - y‖ ^ 2 + (1 / (μ + L)) * ‖g x - g y‖ ^ 2 ≤
      ⟪g x - g y, x - y⟫ := by
  have hμ : 0 < μ := hf.μ_pos
  have hL : 0 < L := lt_trans hμ hf.μ_lt_L
  have hLm : 0 < L - μ := sub_pos.mpr hf.μ_lt_L
  have hLm_ne : L - μ ≠ 0 := ne_of_gt hLm
  have hLp : 0 < μ + L := add_pos hμ hL
  have hLp_ne : μ + L ≠ 0 := ne_of_gt hLp
  have h1 := cocoercive_interp_FmuL hf x y
  have h2 := cocoercive_interp_FmuL hf y x
  have h_nyx : ‖y - x‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [norm_sub_rev]
  have h_ngyx : ‖g y - g x‖ ^ 2 = ‖g x - g y‖ ^ 2 := by rw [norm_sub_rev]
  have h_iyx : ⟪g y - g x, y - x⟫ = ⟪g x - g y, x - y⟫ := by
    rw [← neg_sub (g x) (g y), ← neg_sub x y, inner_neg_neg]
  have h_lin : ⟪g x, y - x⟫ + ⟪g y, x - y⟫ = -⟪g x - g y, x - y⟫ := by
    rw [← neg_sub x y, inner_neg_right, inner_sub_left]; ring
  rw [h_nyx, h_ngyx, h_iyx] at h2
  have h_sum :
      0 ≤ ((μ + L) / (L - μ)) * ⟪g x - g y, x - y⟫
        - (1 / (L - μ)) * ‖g x - g y‖ ^ 2
        - (μ * L / (L - μ)) * ‖x - y‖ ^ 2 := by
    have h_lin' : ⟪g x, y - x⟫ = -⟪g x - g y, x - y⟫ - ⟪g y, x - y⟫ := by linarith [h_lin]
    have h_eq :
        (f x - f y - ⟪g y, x - y⟫
          - (1 / (2 * (L - μ))) * ‖g x - g y‖ ^ 2
          - (μ * L / (2 * (L - μ))) * ‖x - y‖ ^ 2
          + (μ / (L - μ)) * ⟪g x - g y, x - y⟫) +
        (f y - f x - ⟪g x, y - x⟫
          - (1 / (2 * (L - μ))) * ‖g x - g y‖ ^ 2
          - (μ * L / (2 * (L - μ))) * ‖x - y‖ ^ 2
          + (μ / (L - μ)) * ⟪g x - g y, x - y⟫) =
        ((μ + L) / (L - μ)) * ⟪g x - g y, x - y⟫
          - (1 / (L - μ)) * ‖g x - g y‖ ^ 2
          - (μ * L / (L - μ)) * ‖x - y‖ ^ 2 := by
      rw [h_lin']
      field_simp [hLm_ne]
      ring
    linarith [h1, h2, h_eq]
  have h_mul := mul_nonneg (le_of_lt hLm) h_sum
  have h_cleared :
      0 ≤ (μ + L) * ⟪g x - g y, x - y⟫ - ‖g x - g y‖ ^ 2 - μ * L * ‖x - y‖ ^ 2 := by
    have h_id :
        (L - μ) * (((μ + L) / (L - μ)) * ⟪g x - g y, x - y⟫
          - (1 / (L - μ)) * ‖g x - g y‖ ^ 2
          - (μ * L / (L - μ)) * ‖x - y‖ ^ 2) =
        (μ + L) * ⟪g x - g y, x - y⟫ - ‖g x - g y‖ ^ 2 - μ * L * ‖x - y‖ ^ 2 := by
      field_simp [hLm_ne]
    linarith [h_mul, h_id]
  have h_div := div_nonneg h_cleared (le_of_lt hLp)
  have h_goal :
      ((μ + L) * ⟪g x - g y, x - y⟫ - ‖g x - g y‖ ^ 2 - μ * L * ‖x - y‖ ^ 2) / (μ + L) =
        ⟪g x - g y, x - y⟫ - (μ * L / (μ + L)) * ‖x - y‖ ^ 2 -
          (1 / (μ + L)) * ‖g x - g y‖ ^ 2 := by
    field_simp [hLp_ne]
    ring
  linarith [h_div, h_goal]

/-- Exact sharp optimal-stepsize (`η = 2 / (μ + L)`) gradient descent contraction over
ANY real `InnerProductSpace ℝ E` and `IsStrongConvexSmooth μ L f g`. -/
public theorem gd_strong_convex_contraction_mathlib
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsStrongConvexSmooth μ L f g)
    (x x_star : E) (hg_star : g x_star = 0) :
    ‖(x - (2 / (μ + L)) • g x) - x_star‖ ^ 2 ≤
      ((L - μ) / (L + μ)) ^ 2 * ‖x - x_star‖ ^ 2 := by
  have hμ : 0 < μ := hf.μ_pos
  have hL : 0 < L := lt_trans hμ hf.μ_lt_L
  have hLp : 0 < μ + L := add_pos hμ hL
  have hLp_ne : μ + L ≠ 0 := ne_of_gt hLp
  have hLμ_ne : L + μ ≠ 0 := by linarith
  have h_coco := cocoercive_grad_lower_FmuL hf x x_star
  rw [hg_star, sub_zero] at h_coco
  set η : ℝ := 2 / (μ + L)
  have hη_pos : 0 < η := div_pos (by norm_num) hLp
  have h_rearr : (x - η • g x) - x_star = (x - x_star) - η • g x := by abel
  rw [h_rearr, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm (g x) (x - x_star)]
  have h_scaled :
      (2 * η) * ((μ * L / (μ + L)) * ‖x - x_star‖ ^ 2 + (1 / (μ + L)) * ‖g x‖ ^ 2) ≤
        (2 * η) * ⟪g x, x - x_star⟫ :=
    mul_le_mul_of_nonneg_left h_coco (by positivity)
  have h_id :
      ((L - μ) / (L + μ)) ^ 2 * ‖x - x_star‖ ^ 2 -
        (‖x - x_star‖ ^ 2 - 2 * (η * ⟪g x, x - x_star⟫) + η ^ 2 * ‖g x‖ ^ 2) =
      (2 * η) * ⟪g x, x - x_star⟫ -
        (2 * η) * ((μ * L / (μ + L)) * ‖x - x_star‖ ^ 2 + (1 / (μ + L)) * ‖g x‖ ^ 2) := by
    dsimp only [η]
    field_simp [hLp_ne, hLμ_ne]
    ring
  linarith [h_scaled, h_id]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.cocoercive_grad_lower_FmuL
#print axioms NeuralDecompile.Discovered.TierB.gd_strong_convex_contraction_mathlib
