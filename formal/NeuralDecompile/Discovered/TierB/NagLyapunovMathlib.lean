module

public import NeuralDecompile.CertBase

open scoped RealInnerProductSpace

namespace NeuralDecompile.Discovered.TierB

/-!
Auto-emitted Tier-B Mathlib4 `v4.36.0` theorem `nag_lyapunov_mathlib`.
Proves Nesterov Accelerated Gradient Lyapunov contraction over ANY real
`InnerProductSpace ℝ E` and `IsStrongConvexSmooth μ L f g` (zero opaque
slacks, linked directly to Mathlib4 `StrongConvexOn`).
-/

public theorem nag_lyapunov_mathlib
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsStrongConvexSmooth μ L f g)
    (x_star x_k x_km1 : E) :
    let s : ℝ := Real.sqrt (μ / L)
    let β : ℝ := (1 - s) / (1 + s)
    let y_k : E := x_k + β • (x_k - x_km1)
    let x_kp1 : E := y_k - (1 / L) • g y_k
    let V : E → E → ℝ := fun a b =>
      (f a - f x_star) + L * (
        (((1 : ℝ) / (2 : ℝ))) * ‖a - x_star‖ ^ 2 +
        2 * ((((-1 : ℝ) + s) / (2 : ℝ))) * ⟪a - x_star, b - x_star⟫ +
        ((((1 : ℝ) + (s ^ 2) + ((-2 : ℝ) * s)) / (2 : ℝ))) * ‖b - x_star‖ ^ 2)
    V x_kp1 x_k ≤ (((1 : ℝ) + ((-1 : ℝ) * s))) * V x_k x_km1 := by
  intro s β y_k x_kp1 V
  have hμ : 0 < μ := hf.μ_pos
  have hL : 0 < L := lt_trans hμ hf.μ_lt_L
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hs_sq : s ^ 2 = μ / L := Real.sq_sqrt (le_of_lt (div_pos hμ hL))
  have h_div_lt : μ / L < 1 := (div_lt_one hL).mpr hf.μ_lt_L
  have hs_lt_one : s < 1 := by nlinarith [hs_sq, hs_pos, h_div_lt]
  have h_one_sub_pos : 0 < 1 - s := sub_pos.mpr hs_lt_one
  have h_one_add_pos : 0 < 1 + s := by linarith
  have h1s_ne : 1 + s ≠ 0 := ne_of_gt h_one_add_pos
  have hμ_eq : μ = s ^ 2 * L := by field_simp [hL_ne] at hs_sq; linarith
  -- Basis vectors in real InnerProductSpace E
  set u : E := x_k - x_star
  set v : E := x_km1 - x_star
  set w : E := (1 / L) • g y_k
  have hgy : g y_k = L • w := by
    simp only [w, smul_smul]; rw [mul_one_div_cancel hL_ne, one_smul]
  set nu : ℝ := ‖u‖ ^ 2
  set nv : ℝ := ‖v‖ ^ 2
  set nw : ℝ := ‖w‖ ^ 2
  set puv : ℝ := ⟪u, v⟫
  set puw : ℝ := ⟪u, w⟫
  set pvw : ℝ := ⟪v, w⟫
  -- Vector coordinate identities
  have h_xmy : x_k - y_k = (-β) • u + β • v + (0 : ℝ) • w := by
    simp only [y_k, u, v, zero_smul, add_zero, neg_smul, smul_sub]; abel
  have h_smy : x_star - y_k = (-(1 + β)) • u + β • v + (0 : ℝ) • w := by
    simp only [y_k, u, v, zero_smul, add_zero, add_smul, one_smul, neg_smul, smul_sub]; abel
  have h_xkp1_sub : x_kp1 - x_star = (1 + β) • u + (-β) • v + (-1 : ℝ) • w := by
    simp only [x_kp1, y_k, u, v, w, add_smul, one_smul, neg_smul, smul_sub]; abel
  have h_xkp1_my : x_kp1 - y_k = (-1 : ℝ) • w := by
    simp only [x_kp1, w, neg_smul, one_smul]; abel
  -- Derive S1, S2, S3 directly from `IsStrongConvexSmooth` (zero opaque slacks!)
  have hS1_raw := hf.lower y_k x_k
  have hS2_raw := hf.lower y_k x_star
  have hS3_raw := hf.upper y_k x_kp1
  -- Expand norms and inner products into the 6 scalar Gram coordinates
  have h_n_xmy : ‖x_k - y_k‖ ^ 2 =
      (-β) ^ 2 * nu + β ^ 2 * nv + 2 * (-β) * β * puv := by
    rw [h_xmy, sq_norm_lincomb3]; ring
  have h_i_xmy : ⟪g y_k, x_k - y_k⟫ = L * ((-β) * puw + β * pvw) := by
    rw [hgy, h_xmy]
    simp only [zero_smul, add_zero, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm u w, real_inner_comm v w]
    dsimp only [puw, pvw]
    ring
  have h_n_smy : ‖x_star - y_k‖ ^ 2 =
      (-(1 + β)) ^ 2 * nu + β ^ 2 * nv + 2 * (-(1 + β)) * β * puv := by
    rw [h_smy, sq_norm_lincomb3]; ring
  have h_i_smy : ⟪g y_k, x_star - y_k⟫ = L * ((-(1 + β)) * puw + β * pvw) := by
    rw [hgy, h_smy]
    simp only [zero_smul, add_zero, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm u w, real_inner_comm v w]
    dsimp only [puw, pvw]
    ring
  have h_n_step : ‖x_kp1 - y_k‖ ^ 2 = nw := by
    rw [h_xkp1_my, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h_i_step : ⟪g y_k, x_kp1 - y_k⟫ = -L * nw := by
    rw [hgy, h_xkp1_my, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have h_n_xkp1 : ‖x_kp1 - x_star‖ ^ 2 =
      (1 + β) ^ 2 * nu + (-β) ^ 2 * nv + nw +
      2 * (1 + β) * (-β) * puv + 2 * (1 + β) * (-1) * puw + 2 * (-β) * (-1) * pvw := by
    rw [h_xkp1_sub, sq_norm_lincomb3]; ring
  have h_i_xkp1_u : ⟪x_kp1 - x_star, u⟫ =
      (1 + β) * nu + (-β) * puv + (-1) * puw := by
    rw [h_xkp1_sub]
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm u v, real_inner_comm u w]
    dsimp only [nu, puv, puw]
  set S1 : ℝ := f x_k - f y_k - ⟪g y_k, x_k - y_k⟫ - (μ / 2) * ‖x_k - y_k‖ ^ 2
  set S2 : ℝ := f x_star - f y_k - ⟪g y_k, x_star - y_k⟫ - (μ / 2) * ‖x_star - y_k‖ ^ 2
  set S3 : ℝ := f y_k + ⟪g y_k, x_kp1 - y_k⟫ + (L / 2) * ‖x_kp1 - y_k‖ ^ 2 - f x_kp1
  have hS1 : 0 ≤ S1 := by dsimp only [S1]; linarith [hS1_raw]
  have hS2 : 0 ≤ S2 := by dsimp only [S2]; linarith [hS2_raw]
  have hS3 : 0 ≤ S3 := by dsimp only [S3]; linarith [hS3_raw]
  have hlam1 : (0 : ℝ) ≤ ((1 : ℝ) + ((-1 : ℝ) * s)) := by linarith [hs_lt_one]
  have hlam2 : (0 : ℝ) ≤ s := le_of_lt hs_pos
  have hlam3 : (0 : ℝ) ≤ (1 : ℝ) := by positivity
  have h_sos_exp_0 : ‖((1 : ℝ)) • u + ((-1 : ℝ)) • v + ((0 : ℝ)) • w‖ ^ 2 =
      ((1 : ℝ)) ^ 2 * nu + ((-1 : ℝ)) ^ 2 * nv + ((0 : ℝ)) ^ 2 * nw +
      2 * ((1 : ℝ)) * ((-1 : ℝ)) * puv + 2 * ((1 : ℝ)) * ((0 : ℝ)) * puw +
      2 * ((-1 : ℝ)) * ((0 : ℝ)) * pvw := sq_norm_lincomb3 _ _ _ u v w
  have h_dw_0 : (0 : ℝ) ≤ ((s + ((-1 : ℝ) * (s ^ 4)) + ((-3 : ℝ) * (s ^ 2)) + ((3 : ℝ) * (s ^ 3))) / ((2 : ℝ) + ((2 : ℝ) * s))) := by
    have h_num : (0 : ℝ) ≤ (s + ((-1 : ℝ) * (s ^ 4)) + ((-3 : ℝ) * (s ^ 2)) + ((3 : ℝ) * (s ^ 3))) := by
      have h_w_id : (s + ((-1 : ℝ) * (s ^ 4)) + ((-3 : ℝ) * (s ^ 2)) + ((3 : ℝ) * (s ^ 3))) = ((((-1 : ℝ) + s)) ^ 2 * (((1 : ℝ) * (s ^ 1) * ((1 - s) ^ 1)))) := by ring
      rw [h_w_id]
      positivity
    have h_den : (0 : ℝ) ≤ ((2 : ℝ) + ((2 : ℝ) * s)) := by
      have h_w_id : ((2 : ℝ) + ((2 : ℝ) * s)) = (((2 : ℝ) * ((1 - s) ^ 1)) + ((4 : ℝ) * (s ^ 1))) := by ring
      rw [h_w_id]
      positivity
    exact div_nonneg h_num h_den
  have h_sn_0 : (0 : ℝ) ≤ L * (((s + ((-1 : ℝ) * (s ^ 4)) + ((-3 : ℝ) * (s ^ 2)) + ((3 : ℝ) * (s ^ 3))) / ((2 : ℝ) + ((2 : ℝ) * s)))) * ‖((1 : ℝ)) • u + ((-1 : ℝ)) • v + ((0 : ℝ)) • w‖ ^ 2 := by positivity
  have h_id :
      (((1 : ℝ) + ((-1 : ℝ) * s))) * V x_k x_km1 - V x_kp1 x_k =
      (((1 : ℝ) + ((-1 : ℝ) * s))) * S1 + (s) * S2 + ((1 : ℝ)) * S3 + ((L * (((s + ((-1 : ℝ) * (s ^ 4)) + ((-3 : ℝ) * (s ^ 2)) + ((3 : ℝ) * (s ^ 3))) / ((2 : ℝ) + ((2 : ℝ) * s)))) * (((1 : ℝ)) ^ 2 * nu + ((-1 : ℝ)) ^ 2 * nv + ((0 : ℝ)) ^ 2 * nw + 2 * ((1 : ℝ)) * ((-1 : ℝ)) * puv + 2 * ((1 : ℝ)) * ((0 : ℝ)) * puw + 2 * ((-1 : ℝ)) * ((0 : ℝ)) * pvw))) := by
    dsimp only [V, S1, S2, S3]
    rw [h_n_xkp1, h_i_xkp1_u, h_n_xmy, h_i_xmy, h_n_smy, h_i_smy,
      h_n_step, h_i_step, hμ_eq]
    dsimp only [β]
    field_simp [hL_ne, h1s_ne]
    ring
  have h_sos_nonneg : (0 : ℝ) ≤ (L * (((s + ((-1 : ℝ) * (s ^ 4)) + ((-3 : ℝ) * (s ^ 2)) + ((3 : ℝ) * (s ^ 3))) / ((2 : ℝ) + ((2 : ℝ) * s)))) * (((1 : ℝ)) ^ 2 * nu + ((-1 : ℝ)) ^ 2 * nv + ((0 : ℝ)) ^ 2 * nw + 2 * ((1 : ℝ)) * ((-1 : ℝ)) * puv + 2 * ((1 : ℝ)) * ((0 : ℝ)) * puw + 2 * ((-1 : ℝ)) * ((0 : ℝ)) * pvw)) := by
    simp only [← h_sos_exp_0]
    linarith [h_sn_0]
  have h_comb : 0 ≤ (((1 : ℝ) + ((-1 : ℝ) * s))) * S1 + (s) * S2 + ((1 : ℝ)) * S3 + ((L * (((s + ((-1 : ℝ) * (s ^ 4)) + ((-3 : ℝ) * (s ^ 2)) + ((3 : ℝ) * (s ^ 3))) / ((2 : ℝ) + ((2 : ℝ) * s)))) * (((1 : ℝ)) ^ 2 * nu + ((-1 : ℝ)) ^ 2 * nv + ((0 : ℝ)) ^ 2 * nw + 2 * ((1 : ℝ)) * ((-1 : ℝ)) * puv + 2 * ((1 : ℝ)) * ((0 : ℝ)) * puw + 2 * ((-1 : ℝ)) * ((0 : ℝ)) * pvw))) := by
    linarith [mul_nonneg hlam1 hS1, mul_nonneg hlam2 hS2, mul_nonneg hlam3 hS3, h_sos_nonneg]
  linarith [h_id, h_comb]

/-- Direct Mathlib4 `StrongConvexOn` binding witness for `IsStrongConvexSmooth`. -/
public theorem nag_lyapunov_mathlib_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsStrongConvexSmooth μ L f g) : StrongConvexOn Set.univ μ f :=
  hf.strongConvexOn

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.nag_lyapunov_mathlib
