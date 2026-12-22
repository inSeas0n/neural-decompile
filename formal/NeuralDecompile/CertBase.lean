module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# NeuralDecompile.CertBase

Narrow precompiled Tier-B Mathlib4 `v4.36.0` foundation for deterministic SOS /
Positivstellensatz, real `InnerProductSpace` cocoercivity interpolation
(`F_{0, L}` and `F_{μ, L}`), `StrongConvexOn` binding, `Matrix` Frobenius /
Schur-complement laws, and `SimpleGraph` walk-trace identities.

Never `import Mathlib` wholesale. Zero `sorry`, zero custom axioms.
-/

open Matrix
open scoped RealInnerProductSpace

namespace NeuralDecompile

/-- Clearing a strictly positive denominator reduces `0 ≤ p` to `0 ≤ m * p`. -/
public lemma nonneg_of_mul_nonneg_left {m p : ℝ} (hm : 0 < m) (hmp : 0 ≤ m * p) : 0 ≤ p :=
  nonneg_of_mul_nonneg_right hmp hm

/-- Nonnegativity of a weighted square `c * v^2` with `0 ≤ c`. -/
public lemma weighted_sq_nonneg {c v : ℝ} (hc : 0 ≤ c) : 0 ≤ c * v ^ 2 := by
  positivity

/-- Squared Frobenius norm `‖M‖_F^2 = tr(Mᵀ * M)` over real square matrices. -/
@[expose] public def frobSq {n : Type*} [Fintype n] (M : Matrix n n ℝ) : ℝ :=
  (Mᵀ * M).trace

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
@[expose] public def commutator {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  A * B - B * A

/-- `L`-smooth convex function `f : E → ℝ` with gradient map `g : E → E` on a real
inner product space `E` (first-order convexity + quadratic descent upper bound). -/
public structure IsSmoothConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  L_pos : 0 < L
  lower : ∀ x y : E, f x + ⟪g x, y - x⟫ ≤ f y
  upper : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2

/-- `L`-smooth `μ`-strongly convex function `f : E → ℝ` with gradient map `g : E → E`
on a real inner product space `E`. -/
public structure IsStrongConvexSmooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  μ_pos : 0 < μ
  μ_lt_L : μ < L
  lower : ∀ x y : E, f x + ⟪g x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y
  upper : ∀ x y : E, f y ≤ f x + ⟪g x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2

/-- Every `IsStrongConvexSmooth μ L f g` satisfies Mathlib4's canonical
`StrongConvexOn Set.univ μ f`. -/
public theorem IsStrongConvexSmooth.strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsStrongConvexSmooth μ L f g) : StrongConvexOn Set.univ μ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set z : E := a • x + b • y
  have hxz : x - z = b • (x - y) := by
    have h1 : x = (a + b) • x := by rw [hab, one_smul]
    calc
      x - z = (a + b) • x - (a • x + b • y) := by rw [← h1]
      _ = b • (x - y) := by rw [add_smul, smul_sub]; abel
  have hyz : y - z = (-a) • (x - y) := by
    have h1 : y = (a + b) • y := by rw [hab, one_smul]
    calc
      y - z = (a + b) • y - (a • x + b • y) := by rw [← h1]
      _ = (-a) • (x - y) := by rw [add_smul, neg_smul, smul_sub]; abel
  have h1 := hf.lower z x
  have h2 := hf.lower z y
  have h_lin : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
    rw [hxz, hyz, real_inner_smul_right, real_inner_smul_right]
    ring
  have h_n1 : ‖x - z‖ ^ 2 = b ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hxz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h_n2 : ‖y - z‖ ^ 2 = a ^ 2 * ‖x - y‖ ^ 2 := by
    rw [hyz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h_comb :
      a * (f z + ⟪g z, x - z⟫ + (μ / 2) * ‖x - z‖ ^ 2) +
      b * (f z + ⟪g z, y - z⟫ + (μ / 2) * ‖y - z‖ ^ 2) ≤ a * f x + b * f y := by
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  rw [h_n1, h_n2] at h_comb
  have h_alg :
      a * (f z + ⟪g z, x - z⟫ + (μ / 2) * (b ^ 2 * ‖x - y‖ ^ 2)) +
      b * (f z + ⟪g z, y - z⟫ + (μ / 2) * (a ^ 2 * ‖x - y‖ ^ 2)) =
      (a + b) * f z + (a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫) +
      (μ / 2) * (a * b * (a + b)) * ‖x - y‖ ^ 2 := by ring
  rw [h_alg, hab, h_lin] at h_comb
  have h_eq : f z ≤ a * f x + b * f y - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by linarith
  simpa [smul_eq_mul, z] using h_eq

/-- Exact Baillon–Haddad / Nesterov cocoercivity interpolation inequality on `F_{0, L}`
over ANY real `InnerProductSpace ℝ E`:
`f x - f y - ⟪g y, x - y⟫ - (1 / (2 * L)) * ‖g x - g y‖ ^ 2 ≥ 0`. -/
public theorem cocoercive_interp_F0L {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsSmoothConvex L f g) (x y : E) :
    0 ≤ f x - f y - ⟪g y, x - y⟫ - (1 / (2 * L)) * ‖g x - g y‖ ^ 2 := by
  have hL : 0 < L := hf.L_pos
  have hL_ne : L ≠ 0 := ne_of_gt hL
  set d : E := g x - g y
  set z : E := x - (1 / L) • d
  have hzx : z - x = (-(1 / L)) • d := by
    simp only [z, neg_smul]; abel
  have hzy : z - y = (x - y) - (1 / L) • d := by
    simp only [z]; abel
  have h_lo := hf.lower y z
  have h_hi := hf.upper x z
  have h_chain :
      f y + ⟪g y, z - y⟫ ≤ f x + ⟪g x, z - x⟫ + (L / 2) * ‖z - x‖ ^ 2 :=
    le_trans h_lo h_hi
  rw [hzx, hzy, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h_chain
  have h_inner_diff : ⟪g x, d⟫ - ⟪g y, d⟫ = ‖d‖ ^ 2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq d
  have h_rhs :
      f x - f y - ⟪g y, x - y⟫ - (1 / (2 * L)) * ‖d‖ ^ 2 =
      (f x + -(1 / L) * ⟪g x, d⟫ + L / 2 * ((1 / L) ^ 2 * ‖d‖ ^ 2)) -
      (f y + (⟪g y, x - y⟫ - 1 / L * ⟪g y, d⟫)) := by
    have h_mul : (1 / L) * (⟪g x, d⟫ - ⟪g y, d⟫) = (1 / L) * ‖d‖ ^ 2 := by
      rw [h_inner_diff]
    field_simp [hL_ne] at h_mul ⊢
    linarith
  linarith

/-- Exact Taylor–Hendrickx–Glineur interpolation inequality on `F_{μ, L}` over ANY real
`InnerProductSpace ℝ E` (proved cleanly by subtracting `(μ/2)‖·‖^2` and invoking
`cocoercive_interp_F0L`, zero calculus required). -/
public theorem cocoercive_interp_FmuL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : IsStrongConvexSmooth μ L f g) (x y : E) :
    0 ≤ f x - f y - ⟪g y, x - y⟫
      - (1 / (2 * (L - μ))) * ‖g x - g y‖ ^ 2
      - (μ * L / (2 * (L - μ))) * ‖x - y‖ ^ 2
      + (μ / (L - μ)) * ⟪g x - g y, x - y⟫ := by
  have hLm : 0 < L - μ := sub_pos.mpr hf.μ_lt_L
  have hLm_ne : L - μ ≠ 0 := ne_of_gt hLm
  let φ : E → ℝ := fun z => f z - (μ / 2) * ‖z‖ ^ 2
  let gφ : E → E := fun z => g z - μ • z
  have h_quad_id : ∀ u v : E,
      (μ / 2) * ‖v‖ ^ 2 - (μ / 2) * ‖u‖ ^ 2 - ⟪μ • u, v - u⟫ = (μ / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have h1 : ‖v‖ ^ 2 = ‖u + (v - u)‖ ^ 2 := by congr 1; abel_nf
    rw [h1, norm_add_sq_real, real_inner_smul_left]
    ring
  have hφ : IsSmoothConvex (L - μ) φ gφ := by
    refine ⟨hLm, ?_, ?_⟩
    · intro u v
      have hlo := hf.lower u v
      have hq := h_quad_id u v
      simp only [φ, gφ, inner_sub_left]
      linarith
    · intro u v
      have hhi := hf.upper u v
      have hq := h_quad_id u v
      simp only [φ, gφ, inner_sub_left]
      linarith
  have h_interp := cocoercive_interp_F0L hφ x y
  simp only [φ, gφ] at h_interp
  have h_dφ : (g x - μ • x) - (g y - μ • y) = (g x - g y) - μ • (x - y) := by
    rw [smul_sub]; abel
  have h_nφ : ‖(g x - μ • x) - (g y - μ • y)‖ ^ 2 =
      ‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫ + μ ^ 2 * ‖x - y‖ ^ 2 := by
    rw [h_dφ, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h_xy_quad :
      (μ / 2) * ‖x‖ ^ 2 - (μ / 2) * ‖y‖ ^ 2 - ⟪μ • y, x - y⟫ = (μ / 2) * ‖x - y‖ ^ 2 :=
    h_quad_id y x
  rw [h_nφ, inner_sub_left] at h_interp
  have h_mul_quad :
      (L - μ) * (μ * ‖x‖ ^ 2 - μ * ‖y‖ ^ 2 - 2 * ⟪μ • y, x - y⟫) =
      (L - μ) * (μ * ‖x - y‖ ^ 2) := by
    congr 1
    linarith [h_xy_quad]
  have h_eq :
      f x - f y - ⟪g y, x - y⟫
        - (1 / (2 * (L - μ))) * ‖g x - g y‖ ^ 2
        - (μ * L / (2 * (L - μ))) * ‖x - y‖ ^ 2
        + (μ / (L - μ)) * ⟪g x - g y, x - y⟫ =
      (f x - μ / 2 * ‖x‖ ^ 2) - (f y - μ / 2 * ‖y‖ ^ 2) - (⟪g y, x - y⟫ - ⟪μ • y, x - y⟫) -
        1 / (2 * (L - μ)) *
          (‖g x - g y‖ ^ 2 - 2 * μ * ⟪g x - g y, x - y⟫ + μ ^ 2 * ‖x - y‖ ^ 2) := by
    field_simp [hLm_ne]
    linarith [h_mul_quad]
  linarith

/-- Squared norm expansion for a 3-vector real linear combination. -/
public lemma sq_norm_lincomb3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : ℝ) (u v w : E) :
    ‖a • u + b • v + c • w‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 +
      2 * a * b * ⟪u, v⟫ + 2 * a * c * ⟪u, w⟫ + 2 * b * c * ⟪v, w⟫ := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
  ring

/-- Squared norm expansion for a 5-vector real linear combination (for `T = 3` PEP proofs). -/
public lemma sq_norm_lincomb5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c0 c1 c2 c3 c4 : ℝ) (v0 v1 v2 v3 v4 : E) :
    ‖c0 • v0 + c1 • v1 + c2 • v2 + c3 • v3 + c4 • v4‖ ^ 2 =
      c0 ^ 2 * ‖v0‖ ^ 2 + c1 ^ 2 * ‖v1‖ ^ 2 + c2 ^ 2 * ‖v2‖ ^ 2 +
      c3 ^ 2 * ‖v3‖ ^ 2 + c4 ^ 2 * ‖v4‖ ^ 2 +
      2 * c0 * c1 * ⟪v0, v1⟫ + 2 * c0 * c2 * ⟪v0, v2⟫ +
      2 * c0 * c3 * ⟪v0, v3⟫ + 2 * c0 * c4 * ⟪v0, v4⟫ +
      2 * c1 * c2 * ⟪v1, v2⟫ + 2 * c1 * c3 * ⟪v1, v3⟫ +
      2 * c1 * c4 * ⟪v1, v4⟫ + 2 * c2 * c3 * ⟪v2, v3⟫ +
      2 * c2 * c4 * ⟪v2, v4⟫ + 2 * c3 * c4 * ⟪v3, v4⟫ := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
             norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end NeuralDecompile
