module

public import NeuralDecompile.CertBase

open scoped RealInnerProductSpace

namespace NeuralDecompile.Discovered.TierB

/-!
Auto-emitted Tier-B Mathlib4 `v4.36.0` theorem `silver_stepsize_t3_mathlib`.
Proves the exact Q(√2) Altschuler–Parrilo T=3 Silver Stepsize bound
over ANY real `InnerProductSpace ℝ E` and `IsSmoothConvex L f g`.
Zero floats, zero opaque slacks; kernel-checked with standard Lean axioms only.
-/

public theorem silver_stepsize_t3_mathlib
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsSmoothConvex L f g)
    (x_star x0 : E) (hg_star : g x_star = 0) :
    let r : ℝ := Real.sqrt 2
    let x1 : E := x0 - ((r) / L) • g x0
    let x2 : E := x1 - (((2 : ℝ)) / L) • g x1
    let x3 : E := x2 - ((r) / L) • g x2
    f x3 - f x_star ≤ (L / (((10 : ℝ) + ((8 : ℝ) * r)))) * ‖x0 - x_star‖ ^ 2 := by
  intro r x1 x2 x3
  have hL : 0 < L := hf.L_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hC_pos : (0 : ℝ) < ((10 : ℝ) + ((8 : ℝ) * r)) := by positivity
  set v0 : E := x0 - x_star
  set v1 : E := (1 / L) • g x0
  set v2 : E := (1 / L) • g x1
  set v3 : E := (1 / L) • g x2
  set v4 : E := (1 / L) • g x3
  have hg0 : g x0 = L • v1 := by simp only [v1, smul_smul]; rw [mul_one_div_cancel hL_ne, one_smul]
  have hg1 : g x1 = L • v2 := by simp only [v2, smul_smul]; rw [mul_one_div_cancel hL_ne, one_smul]
  have hg2 : g x2 = L • v3 := by simp only [v3, smul_smul]; rw [mul_one_div_cancel hL_ne, one_smul]
  have hg3 : g x3 = L • v4 := by simp only [v4, smul_smul]; rw [mul_one_div_cancel hL_ne, one_smul]
  have hx0 : x0 = x_star + v0 := by dsimp only [v0]; abel
  have hsc0 : ((r) / L) • g x0 = (r) • v1 := by
    rw [hg0, smul_smul, div_mul_cancel₀ _ hL_ne]
  have hsc1 : (((2 : ℝ)) / L) • g x1 = ((2 : ℝ)) • v2 := by
    rw [hg1, smul_smul, div_mul_cancel₀ _ hL_ne]
  have hsc2 : ((r) / L) • g x2 = (r) • v3 := by
    rw [hg2, smul_smul, div_mul_cancel₀ _ hL_ne]
  have hx1 : x1 = x_star + v0 - (r) • v1 := by
    dsimp only [x1]; rw [hsc0, hx0]
  have hx2 : x2 = x_star + v0 - (r) • v1 - ((2 : ℝ)) • v2 := by
    dsimp only [x2]; rw [hsc1, hx1]
  have hx3 : x3 = x_star + v0 - (r) • v1 - ((2 : ℝ)) • v2 - (r) • v3 := by
    dsimp only [x3]; rw [hsc2, hx2]
  set n0 : ℝ := ‖v0‖ ^ 2
  set n1 : ℝ := ‖v1‖ ^ 2
  set n2 : ℝ := ‖v2‖ ^ 2
  set n3 : ℝ := ‖v3‖ ^ 2
  set n4 : ℝ := ‖v4‖ ^ 2
  set p01 : ℝ := ⟪v0, v1⟫
  set p02 : ℝ := ⟪v0, v2⟫
  set p03 : ℝ := ⟪v0, v3⟫
  set p04 : ℝ := ⟪v0, v4⟫
  set p12 : ℝ := ⟪v1, v2⟫
  set p13 : ℝ := ⟪v1, v3⟫
  set p14 : ℝ := ⟪v1, v4⟫
  set p23 : ℝ := ⟪v2, v3⟫
  set p24 : ℝ := ⟪v2, v4⟫
  set p34 : ℝ := ⟪v3, v4⟫
  set df0 : ℝ := f x0 - f x_star
  set df1 : ℝ := f x1 - f x_star
  set df2 : ℝ := f x2 - f x_star
  set df3 : ℝ := f x3 - f x_star
  have h_raw_0 := cocoercive_interp_F0L hf x0 x1
  have h_dx_0 : x0 - x1 = ((0 : ℝ)) • v0 + (r) • v1 + ((0 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4 := by
    rw [hx0, hx1]; module
  have h_dg_0 : g x0 - g x1 = L • (((0 : ℝ)) • v0 + ((1 : ℝ)) • v1 + ((-1 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4) := by
    rw [hg0, hg1]; module
  have h_S_0 : 0 ≤ (df0 - df1 - L * ((r * p12)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n1) + ((-2 : ℝ) * p12) + ((1 : ℝ) * n2))) := by
    have h_i : ⟪g x1, x0 - x1⟫ = L * ((r * p12)) := by
      rw [h_dx_0, hg1]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v0 v2, real_inner_comm v1 v2]
      dsimp only [n2, p02, p12, p23, p24]
      ring
    have h_n : (1 / (2 * L)) * ‖g x0 - g x1‖ ^ 2 = ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n1) + ((-2 : ℝ) * p12) + ((1 : ℝ) * n2)) := by
      rw [h_dg_0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_norm_lincomb5]
      field_simp [hL_ne]
      ring
    have h_eq_f : f x0 - f x1 = df0 - df1 := by dsimp only [df0, df1]; ring
    linarith only [h_raw_0, h_i, h_n, h_eq_f]
  have h_raw_1 := cocoercive_interp_F0L hf x1 x2
  have h_dx_1 : x1 - x2 = ((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((2 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4 := by
    rw [hx1, hx2]; module
  have h_dg_1 : g x1 - g x2 = L • (((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((1 : ℝ)) • v2 + ((-1 : ℝ)) • v3 + ((0 : ℝ)) • v4) := by
    rw [hg1, hg2]; module
  have h_S_1 : 0 ≤ (df1 - df2 - L * (((2 : ℝ) * p23)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2) + ((-2 : ℝ) * p23) + ((1 : ℝ) * n3))) := by
    have h_i : ⟪g x2, x1 - x2⟫ = L * (((2 : ℝ) * p23)) := by
      rw [h_dx_1, hg2]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v0 v3, real_inner_comm v1 v3, real_inner_comm v2 v3]
      dsimp only [n3, p03, p13, p23, p34]
      ring
    have h_n : (1 / (2 * L)) * ‖g x1 - g x2‖ ^ 2 = ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2) + ((-2 : ℝ) * p23) + ((1 : ℝ) * n3)) := by
      rw [h_dg_1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_norm_lincomb5]
      field_simp [hL_ne]
      ring
    have h_eq_f : f x1 - f x2 = df1 - df2 := by dsimp only [df1, df2]; ring
    linarith only [h_raw_1, h_i, h_n, h_eq_f]
  have h_raw_2 := cocoercive_interp_F0L hf x1 x3
  have h_dx_2 : x1 - x3 = ((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((2 : ℝ)) • v2 + (r) • v3 + ((0 : ℝ)) • v4 := by
    rw [hx1, hx3]; module
  have h_dg_2 : g x1 - g x3 = L • (((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((1 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((-1 : ℝ)) • v4) := by
    rw [hg1, hg3]; module
  have h_S_2 : 0 ≤ (df1 - df3 - L * (((2 : ℝ) * p24) + (r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2) + ((-2 : ℝ) * p24) + ((1 : ℝ) * n4))) := by
    have h_i : ⟪g x3, x1 - x3⟫ = L * (((2 : ℝ) * p24) + (r * p34)) := by
      rw [h_dx_2, hg3]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v0 v4, real_inner_comm v1 v4, real_inner_comm v2 v4, real_inner_comm v3 v4]
      dsimp only [n4, p04, p14, p24, p34]
      ring
    have h_n : (1 / (2 * L)) * ‖g x1 - g x3‖ ^ 2 = ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2) + ((-2 : ℝ) * p24) + ((1 : ℝ) * n4)) := by
      rw [h_dg_2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_norm_lincomb5]
      field_simp [hL_ne]
      ring
    have h_eq_f : f x1 - f x3 = df1 - df3 := by dsimp only [df1, df3]; ring
    linarith only [h_raw_2, h_i, h_n, h_eq_f]
  have h_raw_3 := cocoercive_interp_F0L hf x2 x3
  have h_dx_3 : x2 - x3 = ((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((0 : ℝ)) • v2 + (r) • v3 + ((0 : ℝ)) • v4 := by
    rw [hx2, hx3]; module
  have h_dg_3 : g x2 - g x3 = L • (((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((0 : ℝ)) • v2 + ((1 : ℝ)) • v3 + ((-1 : ℝ)) • v4) := by
    rw [hg2, hg3]; module
  have h_S_3 : 0 ≤ (df2 - df3 - L * ((r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n3) + ((-2 : ℝ) * p34) + ((1 : ℝ) * n4))) := by
    have h_i : ⟪g x3, x2 - x3⟫ = L * ((r * p34)) := by
      rw [h_dx_3, hg3]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v0 v4, real_inner_comm v1 v4, real_inner_comm v2 v4, real_inner_comm v3 v4]
      dsimp only [n4, p04, p14, p24, p34]
      ring
    have h_n : (1 / (2 * L)) * ‖g x2 - g x3‖ ^ 2 = ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n3) + ((-2 : ℝ) * p34) + ((1 : ℝ) * n4)) := by
      rw [h_dg_3, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_norm_lincomb5]
      field_simp [hL_ne]
      ring
    have h_eq_f : f x2 - f x3 = df2 - df3 := by dsimp only [df2, df3]; ring
    linarith only [h_raw_3, h_i, h_n, h_eq_f]
  have h_raw_4 := cocoercive_interp_F0L hf x_star x0
  have h_dx_4 : x_star - x0 = ((-1 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((0 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4 := by
    rw [hx0]; module
  have h_dg_4 : g x_star - g x0 = L • (((0 : ℝ)) • v0 + ((-1 : ℝ)) • v1 + ((0 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4) := by
    rw [hg_star, hg0]; module
  have h_S_4 : 0 ≤ ((0 : ℝ) - df0 - L * (((-1 : ℝ) * p01)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n1))) := by
    have h_i : ⟪g x0, x_star - x0⟫ = L * (((-1 : ℝ) * p01)) := by
      rw [h_dx_4, hg0]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v0 v1]
      dsimp only [n1, p01, p12, p13, p14]
      ring
    have h_n : (1 / (2 * L)) * ‖g x_star - g x0‖ ^ 2 = ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n1)) := by
      rw [h_dg_4, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_norm_lincomb5]
      field_simp [hL_ne]
      ring
    have h_eq_f : f x_star - f x0 = (0 : ℝ) - df0 := by dsimp only [df0]; ring
    linarith only [h_raw_4, h_i, h_n, h_eq_f]
  have h_raw_5 := cocoercive_interp_F0L hf x_star x1
  have h_dx_5 : x_star - x1 = ((-1 : ℝ)) • v0 + (r) • v1 + ((0 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4 := by
    rw [hx1]; module
  have h_dg_5 : g x_star - g x1 = L • (((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((-1 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4) := by
    rw [hg_star, hg1]; module
  have h_S_5 : 0 ≤ ((0 : ℝ) - df1 - L * (((-1 : ℝ) * p02) + (r * p12)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2))) := by
    have h_i : ⟪g x1, x_star - x1⟫ = L * (((-1 : ℝ) * p02) + (r * p12)) := by
      rw [h_dx_5, hg1]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v0 v2, real_inner_comm v1 v2]
      dsimp only [n2, p02, p12, p23, p24]
      ring
    have h_n : (1 / (2 * L)) * ‖g x_star - g x1‖ ^ 2 = ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2)) := by
      rw [h_dg_5, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_norm_lincomb5]
      field_simp [hL_ne]
      ring
    have h_eq_f : f x_star - f x1 = (0 : ℝ) - df1 := by dsimp only [df1]; ring
    linarith only [h_raw_5, h_i, h_n, h_eq_f]
  have h_raw_6 := cocoercive_interp_F0L hf x_star x2
  have h_dx_6 : x_star - x2 = ((-1 : ℝ)) • v0 + (r) • v1 + ((2 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4 := by
    rw [hx2]; module
  have h_dg_6 : g x_star - g x2 = L • (((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((0 : ℝ)) • v2 + ((-1 : ℝ)) • v3 + ((0 : ℝ)) • v4) := by
    rw [hg_star, hg2]; module
  have h_S_6 : 0 ≤ ((0 : ℝ) - df2 - L * (((-1 : ℝ) * p03) + (r * p13) + ((2 : ℝ) * p23)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n3))) := by
    have h_i : ⟪g x2, x_star - x2⟫ = L * (((-1 : ℝ) * p03) + (r * p13) + ((2 : ℝ) * p23)) := by
      rw [h_dx_6, hg2]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v0 v3, real_inner_comm v1 v3, real_inner_comm v2 v3]
      dsimp only [n3, p03, p13, p23, p34]
      ring
    have h_n : (1 / (2 * L)) * ‖g x_star - g x2‖ ^ 2 = ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n3)) := by
      rw [h_dg_6, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_norm_lincomb5]
      field_simp [hL_ne]
      ring
    have h_eq_f : f x_star - f x2 = (0 : ℝ) - df2 := by dsimp only [df2]; ring
    linarith only [h_raw_6, h_i, h_n, h_eq_f]
  have h_raw_7 := cocoercive_interp_F0L hf x_star x3
  have h_dx_7 : x_star - x3 = ((-1 : ℝ)) • v0 + (r) • v1 + ((2 : ℝ)) • v2 + (r) • v3 + ((0 : ℝ)) • v4 := by
    rw [hx3]; module
  have h_dg_7 : g x_star - g x3 = L • (((0 : ℝ)) • v0 + ((0 : ℝ)) • v1 + ((0 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((-1 : ℝ)) • v4) := by
    rw [hg_star, hg3]; module
  have h_S_7 : 0 ≤ ((0 : ℝ) - df3 - L * (((-1 : ℝ) * p04) + (r * p14) + ((2 : ℝ) * p24) + (r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n4))) := by
    have h_i : ⟪g x3, x_star - x3⟫ = L * (((-1 : ℝ) * p04) + (r * p14) + ((2 : ℝ) * p24) + (r * p34)) := by
      rw [h_dx_7, hg3]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v0 v4, real_inner_comm v1 v4, real_inner_comm v2 v4, real_inner_comm v3 v4]
      dsimp only [n4, p04, p14, p24, p34]
      ring
    have h_n : (1 / (2 * L)) * ‖g x_star - g x3‖ ^ 2 = ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n4)) := by
      rw [h_dg_7, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sq_norm_lincomb5]
      field_simp [hL_ne]
      ring
    have h_eq_f : f x_star - f x3 = (0 : ℝ) - df3 := by dsimp only [df3]; ring
    linarith only [h_raw_7, h_i, h_n, h_eq_f]
  have h_mu_0 : (0 : ℝ) ≤ (((2 : ℝ) + ((3 : ℝ) * r)) / (2 : ℝ)) := by positivity
  have h_term_0 : 0 ≤ ((((2 : ℝ) + ((3 : ℝ) * r)) / (2 : ℝ))) * (df0 - df1 - L * ((r * p12)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n1) + ((-2 : ℝ) * p12) + ((1 : ℝ) * n2))) := mul_nonneg h_mu_0 h_S_0
  have h_mu_1 : (0 : ℝ) ≤ ((3 : ℝ) + r) := by positivity
  have h_term_1 : 0 ≤ (((3 : ℝ) + r)) * (df1 - df2 - L * (((2 : ℝ) * p23)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2) + ((-2 : ℝ) * p23) + ((1 : ℝ) * n3))) := mul_nonneg h_mu_1 h_S_1
  have h_mu_2 : (0 : ℝ) ≤ ((3 : ℝ) + r) := by positivity
  have h_term_2 : 0 ≤ (((3 : ℝ) + r)) * (df1 - df3 - L * (((2 : ℝ) * p24) + (r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2) + ((-2 : ℝ) * p24) + ((1 : ℝ) * n4))) := mul_nonneg h_mu_2 h_S_2
  have h_mu_3 : (0 : ℝ) ≤ ((5 : ℝ) + ((4 : ℝ) * r)) := by positivity
  have h_term_3 : 0 ≤ (((5 : ℝ) + ((4 : ℝ) * r))) * (df2 - df3 - L * ((r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n3) + ((-2 : ℝ) * p34) + ((1 : ℝ) * n4))) := mul_nonneg h_mu_3 h_S_3
  have h_mu_4 : (0 : ℝ) ≤ (((2 : ℝ) + ((3 : ℝ) * r)) / (2 : ℝ)) := by positivity
  have h_term_4 : 0 ≤ ((((2 : ℝ) + ((3 : ℝ) * r)) / (2 : ℝ))) * ((0 : ℝ) - df0 - L * (((-1 : ℝ) * p01)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n1))) := mul_nonneg h_mu_4 h_S_4
  have h_mu_5 : (0 : ℝ) ≤ (((10 : ℝ) + r) / (2 : ℝ)) := by positivity
  have h_term_5 : 0 ≤ ((((10 : ℝ) + r) / (2 : ℝ))) * ((0 : ℝ) - df1 - L * (((-1 : ℝ) * p02) + (r * p12)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2))) := mul_nonneg h_mu_5 h_S_5
  have h_mu_6 : (0 : ℝ) ≤ ((2 : ℝ) + ((3 : ℝ) * r)) := by positivity
  have h_term_6 : 0 ≤ (((2 : ℝ) + ((3 : ℝ) * r))) * ((0 : ℝ) - df2 - L * (((-1 : ℝ) * p03) + (r * p13) + ((2 : ℝ) * p23)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n3))) := mul_nonneg h_mu_6 h_S_6
  have h_mu_7 : (0 : ℝ) ≤ ((2 : ℝ) + ((3 : ℝ) * r)) := by positivity
  have h_term_7 : 0 ≤ (((2 : ℝ) + ((3 : ℝ) * r))) * ((0 : ℝ) - df3 - L * (((-1 : ℝ) * p04) + (r * p14) + ((2 : ℝ) * p24) + (r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n4))) := mul_nonneg h_mu_7 h_S_7
  have h_D_0 : (0 : ℝ) ≤ ((5 : ℝ) + ((4 : ℝ) * r)) := by positivity
  have h_sq_0 : 0 ≤ (((((4 : ℝ) + (r ^ 2) + ((-4 : ℝ) * r)) / (4 : ℝ)) * n0) + (((2 : ℝ) + (r ^ 2) + ((-3 : ℝ) * r)) * p01) + ((((-6 : ℝ) + ((-1 : ℝ) * (r ^ 2)) + ((5 : ℝ) * r)) / (2 : ℝ)) * p02) + (((-2 : ℝ) + r) * p03) + ((((2 : ℝ) + ((-5 : ℝ) * r) + ((2 : ℝ) * (r ^ 2))) / (2 : ℝ)) * p04) + (((1 : ℝ) + (r ^ 2) + ((-2 : ℝ) * r)) * n1) + (((-3 : ℝ) + ((-1 : ℝ) * (r ^ 2)) + ((4 : ℝ) * r)) * p12) + (((-2 : ℝ) + ((2 : ℝ) * r)) * p13) + (((1 : ℝ) + ((-3 : ℝ) * r) + ((2 : ℝ) * (r ^ 2))) * p14) + ((((9 : ℝ) + (r ^ 2) + ((-6 : ℝ) * r)) / (4 : ℝ)) * n2) + (((3 : ℝ) + ((-1 : ℝ) * r)) * p23) + ((((-3 : ℝ) + ((-2 : ℝ) * (r ^ 2)) + ((7 : ℝ) * r)) / (2 : ℝ)) * p24) + ((1 : ℝ) * n3) + (((-1 : ℝ) + ((2 : ℝ) * r)) * p34) + ((((1 : ℝ) + ((-4 : ℝ) * r) + ((4 : ℝ) * (r ^ 2))) / (4 : ℝ)) * n4)) := by
    have h_e : ‖((((-2 : ℝ) + r) / (2 : ℝ))) • v0 + (((-1 : ℝ) + r)) • v1 + ((((3 : ℝ) + ((-1 : ℝ) * r)) / (2 : ℝ))) • v2 + ((1 : ℝ)) • v3 + ((((-1 : ℝ) + ((2 : ℝ) * r)) / (2 : ℝ))) • v4‖ ^ 2 = (((((4 : ℝ) + (r ^ 2) + ((-4 : ℝ) * r)) / (4 : ℝ)) * n0) + (((2 : ℝ) + (r ^ 2) + ((-3 : ℝ) * r)) * p01) + ((((-6 : ℝ) + ((-1 : ℝ) * (r ^ 2)) + ((5 : ℝ) * r)) / (2 : ℝ)) * p02) + (((-2 : ℝ) + r) * p03) + ((((2 : ℝ) + ((-5 : ℝ) * r) + ((2 : ℝ) * (r ^ 2))) / (2 : ℝ)) * p04) + (((1 : ℝ) + (r ^ 2) + ((-2 : ℝ) * r)) * n1) + (((-3 : ℝ) + ((-1 : ℝ) * (r ^ 2)) + ((4 : ℝ) * r)) * p12) + (((-2 : ℝ) + ((2 : ℝ) * r)) * p13) + (((1 : ℝ) + ((-3 : ℝ) * r) + ((2 : ℝ) * (r ^ 2))) * p14) + ((((9 : ℝ) + (r ^ 2) + ((-6 : ℝ) * r)) / (4 : ℝ)) * n2) + (((3 : ℝ) + ((-1 : ℝ) * r)) * p23) + ((((-3 : ℝ) + ((-2 : ℝ) * (r ^ 2)) + ((7 : ℝ) * r)) / (2 : ℝ)) * p24) + ((1 : ℝ) * n3) + (((-1 : ℝ) + ((2 : ℝ) * r)) * p34) + ((((1 : ℝ) + ((-4 : ℝ) * r) + ((4 : ℝ) * (r ^ 2))) / (4 : ℝ)) * n4)) := by
      rw [sq_norm_lincomb5]; ring
    rw [← h_e]; positivity
  have h_sos_0 : 0 ≤ L * (((5 : ℝ) + ((4 : ℝ) * r))) * (((((4 : ℝ) + (r ^ 2) + ((-4 : ℝ) * r)) / (4 : ℝ)) * n0) + (((2 : ℝ) + (r ^ 2) + ((-3 : ℝ) * r)) * p01) + ((((-6 : ℝ) + ((-1 : ℝ) * (r ^ 2)) + ((5 : ℝ) * r)) / (2 : ℝ)) * p02) + (((-2 : ℝ) + r) * p03) + ((((2 : ℝ) + ((-5 : ℝ) * r) + ((2 : ℝ) * (r ^ 2))) / (2 : ℝ)) * p04) + (((1 : ℝ) + (r ^ 2) + ((-2 : ℝ) * r)) * n1) + (((-3 : ℝ) + ((-1 : ℝ) * (r ^ 2)) + ((4 : ℝ) * r)) * p12) + (((-2 : ℝ) + ((2 : ℝ) * r)) * p13) + (((1 : ℝ) + ((-3 : ℝ) * r) + ((2 : ℝ) * (r ^ 2))) * p14) + ((((9 : ℝ) + (r ^ 2) + ((-6 : ℝ) * r)) / (4 : ℝ)) * n2) + (((3 : ℝ) + ((-1 : ℝ) * r)) * p23) + ((((-3 : ℝ) + ((-2 : ℝ) * (r ^ 2)) + ((7 : ℝ) * r)) / (2 : ℝ)) * p24) + ((1 : ℝ) * n3) + (((-1 : ℝ) + ((2 : ℝ) * r)) * p34) + ((((1 : ℝ) + ((-4 : ℝ) * r) + ((4 : ℝ) * (r ^ 2))) / (4 : ℝ)) * n4)) := by positivity
  have h_D_1 : (0 : ℝ) ≤ (((17 : ℝ) + ((-6 : ℝ) * r)) / (4 : ℝ)) := by nlinarith only [hr2, hr_pos]
  have h_sq_1 : 0 ≤ (((((196 : ℝ) + ((-168 : ℝ) * r) + ((36 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n0) + ((((112 : ℝ) + ((-468 : ℝ) * r) + ((180 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p01) + ((((-28 : ℝ) + ((12 : ℝ) * r)) / (31 : ℝ)) * p02) + ((((140 : ℝ) + ((-368 : ℝ) * r) + ((132 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p04) + ((((16 : ℝ) + ((-120 : ℝ) * r) + ((225 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n1) + ((((-8 : ℝ) + ((30 : ℝ) * r)) / (31 : ℝ)) * p12) + ((((40 : ℝ) + ((-238 : ℝ) * r) + ((330 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p14) + ((1 : ℝ) * n2) + ((((-10 : ℝ) + ((22 : ℝ) * r)) / (31 : ℝ)) * p24) + ((((25 : ℝ) + ((-110 : ℝ) * r) + ((121 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n4)) := by
    have h_e : ‖((((-14 : ℝ) + ((6 : ℝ) * r)) / (31 : ℝ))) • v0 + ((((-4 : ℝ) + ((15 : ℝ) * r)) / (31 : ℝ))) • v1 + ((1 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((((-5 : ℝ) + ((11 : ℝ) * r)) / (31 : ℝ))) • v4‖ ^ 2 = (((((196 : ℝ) + ((-168 : ℝ) * r) + ((36 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n0) + ((((112 : ℝ) + ((-468 : ℝ) * r) + ((180 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p01) + ((((-28 : ℝ) + ((12 : ℝ) * r)) / (31 : ℝ)) * p02) + ((((140 : ℝ) + ((-368 : ℝ) * r) + ((132 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p04) + ((((16 : ℝ) + ((-120 : ℝ) * r) + ((225 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n1) + ((((-8 : ℝ) + ((30 : ℝ) * r)) / (31 : ℝ)) * p12) + ((((40 : ℝ) + ((-238 : ℝ) * r) + ((330 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p14) + ((1 : ℝ) * n2) + ((((-10 : ℝ) + ((22 : ℝ) * r)) / (31 : ℝ)) * p24) + ((((25 : ℝ) + ((-110 : ℝ) * r) + ((121 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n4)) := by
      rw [sq_norm_lincomb5]; ring
    rw [← h_e]; positivity
  have h_sos_1 : 0 ≤ L * ((((17 : ℝ) + ((-6 : ℝ) * r)) / (4 : ℝ))) * (((((196 : ℝ) + ((-168 : ℝ) * r) + ((36 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n0) + ((((112 : ℝ) + ((-468 : ℝ) * r) + ((180 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p01) + ((((-28 : ℝ) + ((12 : ℝ) * r)) / (31 : ℝ)) * p02) + ((((140 : ℝ) + ((-368 : ℝ) * r) + ((132 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p04) + ((((16 : ℝ) + ((-120 : ℝ) * r) + ((225 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n1) + ((((-8 : ℝ) + ((30 : ℝ) * r)) / (31 : ℝ)) * p12) + ((((40 : ℝ) + ((-238 : ℝ) * r) + ((330 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p14) + ((1 : ℝ) * n2) + ((((-10 : ℝ) + ((22 : ℝ) * r)) / (31 : ℝ)) * p24) + ((((25 : ℝ) + ((-110 : ℝ) * r) + ((121 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n4)) := by positivity
  have h_D_2 : (0 : ℝ) ≤ (((7 : ℝ) + ((28 : ℝ) * r)) / (31 : ℝ)) := by positivity
  have h_sq_2 : 0 ≤ (((((16 : ℝ) + (r ^ 2) + ((-8 : ℝ) * r)) / (784 : ℝ)) * n0) + ((((64 : ℝ) + ((-60 : ℝ) * r) + ((11 : ℝ) * (r ^ 2))) / (392 : ℝ)) * p01) + ((((-4 : ℝ) + r) / (14 : ℝ)) * p04) + ((((256 : ℝ) + ((-352 : ℝ) * r) + ((121 : ℝ) * (r ^ 2))) / (784 : ℝ)) * n1) + ((((-16 : ℝ) + ((11 : ℝ) * r)) / (14 : ℝ)) * p14) + ((1 : ℝ) * n4)) := by
    have h_e : ‖((((-4 : ℝ) + r) / (28 : ℝ))) • v0 + ((((-16 : ℝ) + ((11 : ℝ) * r)) / (28 : ℝ))) • v1 + ((0 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((1 : ℝ)) • v4‖ ^ 2 = (((((16 : ℝ) + (r ^ 2) + ((-8 : ℝ) * r)) / (784 : ℝ)) * n0) + ((((64 : ℝ) + ((-60 : ℝ) * r) + ((11 : ℝ) * (r ^ 2))) / (392 : ℝ)) * p01) + ((((-4 : ℝ) + r) / (14 : ℝ)) * p04) + ((((256 : ℝ) + ((-352 : ℝ) * r) + ((121 : ℝ) * (r ^ 2))) / (784 : ℝ)) * n1) + ((((-16 : ℝ) + ((11 : ℝ) * r)) / (14 : ℝ)) * p14) + ((1 : ℝ) * n4)) := by
      rw [sq_norm_lincomb5]; ring
    rw [← h_e]; positivity
  have h_sos_2 : 0 ≤ L * ((((7 : ℝ) + ((28 : ℝ) * r)) / (31 : ℝ))) * (((((16 : ℝ) + (r ^ 2) + ((-8 : ℝ) * r)) / (784 : ℝ)) * n0) + ((((64 : ℝ) + ((-60 : ℝ) * r) + ((11 : ℝ) * (r ^ 2))) / (392 : ℝ)) * p01) + ((((-4 : ℝ) + r) / (14 : ℝ)) * p04) + ((((256 : ℝ) + ((-352 : ℝ) * r) + ((121 : ℝ) * (r ^ 2))) / (784 : ℝ)) * n1) + ((((-16 : ℝ) + ((11 : ℝ) * r)) / (14 : ℝ)) * p14) + ((1 : ℝ) * n4)) := by positivity
  have h_D_3 : (0 : ℝ) ≤ (((13 : ℝ) + ((16 : ℝ) * r)) / (56 : ℝ)) := by positivity
  have h_sq_3 : 0 ≤ (((((25 : ℝ) + ((-40 : ℝ) * r) + ((16 : ℝ) * (r ^ 2))) / (49 : ℝ)) * n0) + ((((10 : ℝ) + ((-8 : ℝ) * r)) / (7 : ℝ)) * p01) + ((1 : ℝ) * n1)) := by
    have h_e : ‖((((5 : ℝ) + ((-4 : ℝ) * r)) / (7 : ℝ))) • v0 + ((1 : ℝ)) • v1 + ((0 : ℝ)) • v2 + ((0 : ℝ)) • v3 + ((0 : ℝ)) • v4‖ ^ 2 = (((((25 : ℝ) + ((-40 : ℝ) * r) + ((16 : ℝ) * (r ^ 2))) / (49 : ℝ)) * n0) + ((((10 : ℝ) + ((-8 : ℝ) * r)) / (7 : ℝ)) * p01) + ((1 : ℝ) * n1)) := by
      rw [sq_norm_lincomb5]; ring
    rw [← h_e]; positivity
  have h_sos_3 : 0 ≤ L * ((((13 : ℝ) + ((16 : ℝ) * r)) / (56 : ℝ))) * (((((25 : ℝ) + ((-40 : ℝ) * r) + ((16 : ℝ) * (r ^ 2))) / (49 : ℝ)) * n0) + ((((10 : ℝ) + ((-8 : ℝ) * r)) / (7 : ℝ)) * p01) + ((1 : ℝ) * n1)) := by positivity
  have h_alg :
      (L * n0 - (((10 : ℝ) + ((8 : ℝ) * r))) * df3) - ((((((2 : ℝ) + ((3 : ℝ) * r)) / (2 : ℝ))) * (df0 - df1 - L * ((r * p12)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n1) + ((-2 : ℝ) * p12) + ((1 : ℝ) * n2)))) + ((((3 : ℝ) + r)) * (df1 - df2 - L * (((2 : ℝ) * p23)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2) + ((-2 : ℝ) * p23) + ((1 : ℝ) * n3)))) + ((((3 : ℝ) + r)) * (df1 - df3 - L * (((2 : ℝ) * p24) + (r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2) + ((-2 : ℝ) * p24) + ((1 : ℝ) * n4)))) + ((((5 : ℝ) + ((4 : ℝ) * r))) * (df2 - df3 - L * ((r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n3) + ((-2 : ℝ) * p34) + ((1 : ℝ) * n4)))) + (((((2 : ℝ) + ((3 : ℝ) * r)) / (2 : ℝ))) * ((0 : ℝ) - df0 - L * (((-1 : ℝ) * p01)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n1)))) + (((((10 : ℝ) + r) / (2 : ℝ))) * ((0 : ℝ) - df1 - L * (((-1 : ℝ) * p02) + (r * p12)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n2)))) + ((((2 : ℝ) + ((3 : ℝ) * r))) * ((0 : ℝ) - df2 - L * (((-1 : ℝ) * p03) + (r * p13) + ((2 : ℝ) * p23)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n3)))) + ((((2 : ℝ) + ((3 : ℝ) * r))) * ((0 : ℝ) - df3 - L * (((-1 : ℝ) * p04) + (r * p14) + ((2 : ℝ) * p24) + (r * p34)) - ((1 : ℝ) / (2 : ℝ)) * L * (((1 : ℝ) * n4)))) + (L * (((5 : ℝ) + ((4 : ℝ) * r))) * (((((4 : ℝ) + (r ^ 2) + ((-4 : ℝ) * r)) / (4 : ℝ)) * n0) + (((2 : ℝ) + (r ^ 2) + ((-3 : ℝ) * r)) * p01) + ((((-6 : ℝ) + ((-1 : ℝ) * (r ^ 2)) + ((5 : ℝ) * r)) / (2 : ℝ)) * p02) + (((-2 : ℝ) + r) * p03) + ((((2 : ℝ) + ((-5 : ℝ) * r) + ((2 : ℝ) * (r ^ 2))) / (2 : ℝ)) * p04) + (((1 : ℝ) + (r ^ 2) + ((-2 : ℝ) * r)) * n1) + (((-3 : ℝ) + ((-1 : ℝ) * (r ^ 2)) + ((4 : ℝ) * r)) * p12) + (((-2 : ℝ) + ((2 : ℝ) * r)) * p13) + (((1 : ℝ) + ((-3 : ℝ) * r) + ((2 : ℝ) * (r ^ 2))) * p14) + ((((9 : ℝ) + (r ^ 2) + ((-6 : ℝ) * r)) / (4 : ℝ)) * n2) + (((3 : ℝ) + ((-1 : ℝ) * r)) * p23) + ((((-3 : ℝ) + ((-2 : ℝ) * (r ^ 2)) + ((7 : ℝ) * r)) / (2 : ℝ)) * p24) + ((1 : ℝ) * n3) + (((-1 : ℝ) + ((2 : ℝ) * r)) * p34) + ((((1 : ℝ) + ((-4 : ℝ) * r) + ((4 : ℝ) * (r ^ 2))) / (4 : ℝ)) * n4))) + (L * ((((17 : ℝ) + ((-6 : ℝ) * r)) / (4 : ℝ))) * (((((196 : ℝ) + ((-168 : ℝ) * r) + ((36 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n0) + ((((112 : ℝ) + ((-468 : ℝ) * r) + ((180 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p01) + ((((-28 : ℝ) + ((12 : ℝ) * r)) / (31 : ℝ)) * p02) + ((((140 : ℝ) + ((-368 : ℝ) * r) + ((132 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p04) + ((((16 : ℝ) + ((-120 : ℝ) * r) + ((225 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n1) + ((((-8 : ℝ) + ((30 : ℝ) * r)) / (31 : ℝ)) * p12) + ((((40 : ℝ) + ((-238 : ℝ) * r) + ((330 : ℝ) * (r ^ 2))) / (961 : ℝ)) * p14) + ((1 : ℝ) * n2) + ((((-10 : ℝ) + ((22 : ℝ) * r)) / (31 : ℝ)) * p24) + ((((25 : ℝ) + ((-110 : ℝ) * r) + ((121 : ℝ) * (r ^ 2))) / (961 : ℝ)) * n4))) + (L * ((((7 : ℝ) + ((28 : ℝ) * r)) / (31 : ℝ))) * (((((16 : ℝ) + (r ^ 2) + ((-8 : ℝ) * r)) / (784 : ℝ)) * n0) + ((((64 : ℝ) + ((-60 : ℝ) * r) + ((11 : ℝ) * (r ^ 2))) / (392 : ℝ)) * p01) + ((((-4 : ℝ) + r) / (14 : ℝ)) * p04) + ((((256 : ℝ) + ((-352 : ℝ) * r) + ((121 : ℝ) * (r ^ 2))) / (784 : ℝ)) * n1) + ((((-16 : ℝ) + ((11 : ℝ) * r)) / (14 : ℝ)) * p14) + ((1 : ℝ) * n4))) + (L * ((((13 : ℝ) + ((16 : ℝ) * r)) / (56 : ℝ))) * (((((25 : ℝ) + ((-40 : ℝ) * r) + ((16 : ℝ) * (r ^ 2))) / (49 : ℝ)) * n0) + ((((10 : ℝ) + ((-8 : ℝ) * r)) / (7 : ℝ)) * p01) + ((1 : ℝ) * n1)))) =
      (r ^ 2 - 2) * (((((-41851488 : ℝ) * L * p24) + ((-39809952 : ℝ) * L * p12) + ((-36492456 : ℝ) * L * p02) + ((-26369840 : ℝ) * L * p13) + ((-21095872 : ℝ) * L * p03) + ((-9001692 : ℝ) * L * n4) + ((11541117 : ℝ) * L * n1) + ((12970888 : ℝ) * L * p14) + ((13158165 : ℝ) * L * n0) + ((19921440 : ℝ) * L * p04) + ((21095872 : ℝ) * L * p23) + ((25051348 : ℝ) * L * n2) + ((31284694 : ℝ) * L * p01) + ((-39475184 : ℝ) * L * p14 * r) + ((-20099800 : ℝ) * L * n4 * r) + ((-20009248 : ℝ) * L * p04 * r) + ((-19978868 : ℝ) * L * n1 * r) + ((-19747784 : ℝ) * L * p01 * r) + ((-5475724 : ℝ) * L * n0 * r) + ((-5273968 : ℝ) * L * n2 * r) + ((10547936 : ℝ) * L * p02 * r) + ((21095872 : ℝ) * L * p12 * r) + ((21095872 : ℝ) * L * p24 * r)) / (5273968 : ℝ))) := by ring
  have hr_zero : r ^ 2 - 2 = 0 := by linarith only [hr2]
  rw [hr_zero, zero_mul] at h_alg
  have h_gap : 0 ≤ L * n0 - (((10 : ℝ) + ((8 : ℝ) * r))) * df3 := by
    linarith only [h_alg, h_term_0, h_term_1, h_term_2, h_term_3, h_term_4, h_term_5, h_term_6, h_term_7, h_sos_0, h_sos_1, h_sos_2, h_sos_3]
  have h_mul : (((10 : ℝ) + ((8 : ℝ) * r))) * df3 ≤ L * n0 := by linarith only [h_gap]
  rw [div_mul_eq_mul_div, le_div_iff₀ hC_pos]
  simpa [mul_comm] using h_mul

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.silver_stepsize_t3_mathlib
