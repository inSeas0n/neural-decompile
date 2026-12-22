module

public import NeuralDecompile.CertBase

namespace NeuralDecompile.Discovered.TierB

/-!
# Polyak Heavy-Ball Quadratic Lyapunov Contraction & Strict Acceleration

Certifies three core theorems for Polyak's optimal Heavy-Ball momentum method
(`α = 4 / (√L + √μ)^2`, `β = r^2 = ((√L - √μ) / (√L + √μ))^2`) across every
eigenmode `λ ∈ [μ, L]`:
  1. `heavy_ball_lyapunov_psd_mathlib`: positive semidefiniteness of the spectral
     Lyapunov form `V(u, v) = u^2 - t(λ) u v + r^2 v^2 ≥ 0` on `λ ∈ [μ, L]`.
  2. `heavy_ball_quadratic_lyapunov_mathlib`: exact 1-step Lyapunov contraction
     `V(t(λ) u - r^2 v, u) ≤ r^2 * V(u, v)` (with exact equality!).
  3. `heavy_ball_beats_gd_rate_mathlib`: strict acceleration `r^2 < ((L - μ) / (L + μ))^2`
     over optimal gradient descent for every `0 < μ < L`.
Kernel-checked with standard Lean axioms only.
-/

/-- Positive semidefiniteness of the Polyak Heavy-Ball spectral Lyapunov quadratic form
`V(u, v) = u^2 - (1 + r^2 - α λ) u v + r^2 v^2 ≥ 0` for all `λ ∈ [μ, L]`. -/
public theorem heavy_ball_lyapunov_psd_mathlib
    {μ L lam u v : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hlam_lo : μ ≤ lam) (hlam_hi : lam ≤ L) :
    let sqL : ℝ := Real.sqrt L
    let sqM : ℝ := Real.sqrt μ
    let α : ℝ := 4 / (sqL + sqM) ^ 2
    let r : ℝ := (sqL - sqM) / (sqL + sqM)
    let t : ℝ := 1 + r ^ 2 - α * lam
    0 ≤ u ^ 2 - t * u * v + r ^ 2 * v ^ 2 := by
  intro sqL sqM α r t
  have hL : 0 < L := lt_trans hμ hμL
  have hsqL : 0 < sqL := Real.sqrt_pos.mpr hL
  have hsqM : 0 < sqM := Real.sqrt_pos.mpr hμ
  have hL_sq : sqL ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hμ_sq : sqM ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  have hsum_ne : sqL + sqM ≠ 0 := ne_of_gt (add_pos hsqL hsqM)
  have h_id :
      4 * (u ^ 2 - t * u * v + r ^ 2 * v ^ 2) =
        (2 * u - t * v) ^ 2 + α ^ 2 * (L - lam) * (lam - μ) * v ^ 2 := by
    dsimp only [t, α, r]
    rw [← hL_sq, ← hμ_sq]
    field_simp [hsum_ne]
    ring
  have hL_lam : 0 ≤ L - lam := sub_nonneg.mpr hlam_hi
  have hlam_μ : 0 ≤ lam - μ := sub_nonneg.mpr hlam_lo
  have h_nn : 0 ≤ (2 * u - t * v) ^ 2 + α ^ 2 * (L - lam) * (lam - μ) * v ^ 2 := by positivity
  linarith [h_id, h_nn]

/-- Exact 1-step Lyapunov contraction of Polyak Heavy-Ball at rate
`r^2 = ((√L - √μ) / (√L + √μ))^2` on every spectral eigenmode `λ ∈ [μ, L]`. -/
public theorem heavy_ball_quadratic_lyapunov_mathlib
    {μ L lam u v : ℝ}
    (_hμ : 0 < μ) (_hμL : μ < L) (_hlam_lo : μ ≤ lam) (_hlam_hi : lam ≤ L) :
    let sqL : ℝ := Real.sqrt L
    let sqM : ℝ := Real.sqrt μ
    let α : ℝ := 4 / (sqL + sqM) ^ 2
    let r : ℝ := (sqL - sqM) / (sqL + sqM)
    let t : ℝ := 1 + r ^ 2 - α * lam
    let u_next : ℝ := t * u - r ^ 2 * v
    u_next ^ 2 - t * u_next * u + r ^ 2 * u ^ 2 ≤
      r ^ 2 * (u ^ 2 - t * u * v + r ^ 2 * v ^ 2) := by
  intro sqL sqM α r t u_next
  have h_eq :
      u_next ^ 2 - t * u_next * u + r ^ 2 * u ^ 2 =
        r ^ 2 * (u ^ 2 - t * u * v + r ^ 2 * v ^ 2) := by
    dsimp only [u_next]
    ring
  exact le_of_eq h_eq

/-- Polyak Heavy-Ball strictly beats optimal gradient descent contraction rate for every
`0 < μ < L`: `((√L - √μ) / (√L + √μ))^2 < ((L - μ) / (L + μ))^2`. -/
public theorem heavy_ball_beats_gd_rate_mathlib
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    ((Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)) ^ 2 <
      ((L - μ) / (L + μ)) ^ 2 := by
  have hL : 0 < L := lt_trans hμ hμL
  set sqL : ℝ := Real.sqrt L
  set sqM : ℝ := Real.sqrt μ
  have hsqL : 0 < sqL := Real.sqrt_pos.mpr hL
  have hsqM : 0 < sqM := Real.sqrt_pos.mpr hμ
  have hsq_lt : sqM < sqL := Real.sqrt_lt_sqrt (le_of_lt hμ) hμL
  have h_diff_pos : 0 < sqL - sqM := sub_pos.mpr hsq_lt
  have hL_sq : sqL ^ 2 = L := Real.sq_sqrt (le_of_lt hL)
  have hμ_sq : sqM ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  have hsum_ne : sqL + sqM ≠ 0 := ne_of_gt (add_pos hsqL hsqM)
  have hLμ_ne : L + μ ≠ 0 := ne_of_gt (add_pos hL hμ)
  have h_id :
      ((L - μ) / (L + μ)) ^ 2 - ((sqL - sqM) / (sqL + sqM)) ^ 2 =
        4 * sqL * sqM * (sqL - sqM) ^ 2 * (sqL ^ 2 + sqL * sqM + sqM ^ 2) /
          ((sqL + sqM) ^ 2 * (sqL ^ 2 + sqM ^ 2) ^ 2) := by
    rw [← hL_sq, ← hμ_sq] at hLμ_ne ⊢
    field_simp [hsum_ne, hLμ_ne]
    ring
  have h_gap_pos :
      0 < 4 * sqL * sqM * (sqL - sqM) ^ 2 * (sqL ^ 2 + sqL * sqM + sqM ^ 2) /
            ((sqL + sqM) ^ 2 * (sqL ^ 2 + sqM ^ 2) ^ 2) := by
    positivity
  linarith [h_id, h_gap_pos]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.heavy_ball_lyapunov_psd_mathlib
#print axioms NeuralDecompile.Discovered.TierB.heavy_ball_quadratic_lyapunov_mathlib
#print axioms NeuralDecompile.Discovered.TierB.heavy_ball_beats_gd_rate_mathlib
