module

public import NeuralDecompile.CertBase

open scoped RealInnerProductSpace

namespace NeuralDecompile.Discovered.TierB

/-!
# Non-Convex Polyak–Łojasiewicz (PL) Linear Descent

Proves linear convergence of gradient descent for smooth **non-convex** functions
satisfying the Polyak–Łojasiewicz (PL) gradient-dominance inequality
`μ * (f x - f x_star) ≤ (1 / 2) * ‖g x‖ ^ 2` over ANY real `InnerProductSpace ℝ E`:
  1. `polyak_pl_general_stepsize_mathlib`: contraction `1 - μ η (2 - L η)` for `η ∈ (0, 2 / L)`.
  2. `polyak_pl_gd_descent_mathlib`: optimal `1 - μ / L` descent at `η = 1 / L`.
  3. `polyak_pl_optimal_stepsize_mathlib`: proves `η = 1 / L` globally minimizes the
     contraction factor `1 - μ η (2 - L η)` over all `η : ℝ`.
Kernel-checked with standard Lean axioms only.
-/

/-- `L`-smooth function satisfying the `μ`-Polyak–Łojasiewicz (PL) inequality around `x_star`
on a real `InnerProductSpace ℝ E` (no convexity assumed!). -/
public structure IsSmoothPL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ L : ℝ) (f : E → ℝ) (g : E → E) (x_star : E) : Prop where
  μ_pos : 0 < μ
  L_pos : 0 < L
  μ_le_L : μ ≤ L
  upper : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2
  pl : ∀ x : E, μ * (f x - f x_star) ≤ (1 / 2) * ‖g x‖ ^ 2

/-- Non-convex Polyak–Łojasiewicz linear descent for ANY stepsize `η ∈ (0, 2 / L)` over
ANY real `InnerProductSpace ℝ E`. -/
public theorem polyak_pl_general_stepsize_mathlib
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L η : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    (hf : IsSmoothPL μ L f g x_star) (hη_pos : 0 < η) (hη_hi : η < 2 / L) (x : E) :
    f (x - η • g x) - f x_star ≤ (1 - μ * η * (2 - L * η)) * (f x - f x_star) := by
  have hL : 0 < L := hf.L_pos
  have h_up := hf.upper x (x - η • g x)
  have h_diff : (x - η • g x) - x = (-η) • g x := by rw [neg_smul]; abel
  rw [h_diff, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h_up
  have h_pl := hf.pl x
  have h_step_pos : 0 < 2 - L * η := by
    have h_mul : L * η < 2 := by
      have h1 := mul_lt_mul_of_pos_left hη_hi hL
      have hL_ne : L ≠ 0 := ne_of_gt hL
      rwa [mul_div_cancel₀ _ hL_ne] at h1
    linarith
  have h_coeff_nn : 0 ≤ η * (2 - L * η) := by positivity
  have h_pl_scaled :
      η * (2 - L * η) * (μ * (f x - f x_star)) ≤
        η * (2 - L * η) * ((1 / 2) * ‖g x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h_pl h_coeff_nn
  linarith [h_up, h_pl_scaled]

/-- Optimal-stepsize (`η = 1 / L`) non-convex Polyak–Łojasiewicz linear descent
`f (x - (1 / L) • g x) - f x_star ≤ (1 - μ / L) * (f x - f x_star)` over ANY
real `InnerProductSpace ℝ E`. -/
public theorem polyak_pl_gd_descent_mathlib
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    (hf : IsSmoothPL μ L f g x_star) (x : E) :
    f (x - (1 / L) • g x) - f x_star ≤ (1 - μ / L) * (f x - f x_star) := by
  have hL : 0 < L := hf.L_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have h_gen := polyak_pl_general_stepsize_mathlib hf
    (div_pos one_pos hL)
    (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hL)
    x
  have h_rate : 1 - μ * (1 / L) * (2 - L * (1 / L)) = 1 - μ / L := by
    field_simp [hL_ne]
    ring
  rwa [h_rate] at h_gen

/-- `η = 1 / L` globally minimizes the PL contraction factor `1 - μ η (2 - L η)`. -/
public theorem polyak_pl_optimal_stepsize_mathlib
    {μ L η : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    1 - μ / L ≤ 1 - μ * η * (2 - L * η) := by
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have h_id : (1 - μ * η * (2 - L * η)) - (1 - μ / L) = (μ / L) * (L * η - 1) ^ 2 := by
    field_simp [hL_ne]
    ring
  have h_nn : 0 ≤ (μ / L) * (L * η - 1) ^ 2 := by positivity
  linarith [h_id, h_nn]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.polyak_pl_general_stepsize_mathlib
#print axioms NeuralDecompile.Discovered.TierB.polyak_pl_gd_descent_mathlib
#print axioms NeuralDecompile.Discovered.TierB.polyak_pl_optimal_stepsize_mathlib
