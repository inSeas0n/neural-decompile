module

public import NeuralDecompile.CertBase

open Matrix

namespace NeuralDecompile.Discovered.TierB

/-!
Auto-emitted Tier-B Mathlib4 `v4.36.0` theorem `bottcher_wenzel_2x2_mathlib`.
Proves the 2×2 Böttcher–Wenzel commutator inequality directly over
Mathlib4 `Matrix (Fin 2) (Fin 2) ℝ`, `Matrix.trace`, `frobSq`, and `commutator`.
-/

public theorem bottcher_wenzel_2x2_mathlib_traceless
    (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.trace = 0) (hB : B.trace = 0) :
    frobSq (commutator A B) ≤ ((2 : ℝ)) * frobSq A * frobSq B := by
  have hA11 : A 1 1 = -A 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hA; linarith
  have hB11 : B 1 1 = -B 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hB; linarith
  have h_gap : 0 ≤ (1 : ℝ) * (((2 : ℝ)) * frobSq A * frobSq B - frobSq (commutator A B)) := by
    have hcert : (1 : ℝ) * (((2 : ℝ)) * frobSq A * frobSq B - frobSq (commutator A B)) =
        ((2 : ℝ) * ((((B 0 1) * (A 0 1)) + ((B 1 0) * (A 1 0)) + (2 * (B 0 0) * (A 0 0)))) ^ 2) := by
      simp only [frobSq, commutator, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.sub_apply, Fin.sum_univ_two, hA11, hB11]
      ring
    rw [hcert]
    positivity
  have hM : (0 : ℝ) < (1 : ℝ) := by norm_num
  have h_nonneg := NeuralDecompile.nonneg_of_mul_nonneg_left hM h_gap
  linarith

/-- Unrestricted 2×2 Böttcher–Wenzel inequality for ALL real 2×2 matrices,
obtained by shifting out scalar traces `A₀ = A - (tr A / 2) • 1`. -/
public theorem bottcher_wenzel_2x2_mathlib
    (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobSq (commutator A B) ≤ ((2 : ℝ)) * frobSq A * frobSq B := by
  set A₀ : Matrix (Fin 2) (Fin 2) ℝ := A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set B₀ : Matrix (Fin 2) (Fin 2) ℝ := B - (B.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA₀ : A₀.trace = 0 := by
    simp only [A₀, Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, ite_true]; ring
  have hB₀ : B₀.trace = 0 := by
    simp only [B₀, Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, ite_true]; ring
  have h_comm : commutator A₀ B₀ = commutator A B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    simp only [A₀, B₀, commutator, Matrix.trace, Matrix.diag, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true, ite_false,
      Fin.reduceEq] <;> ring
  have h_fA : frobSq A₀ ≤ frobSq A := by
    have hdiff : frobSq A - frobSq A₀ = (A.trace) ^ 2 / 2 := by
      simp only [A₀, frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        ite_true, ite_false, Fin.reduceEq]; ring
    have hsq : 0 ≤ (A.trace) ^ 2 / 2 := by positivity
    linarith
  have h_fB : frobSq B₀ ≤ frobSq B := by
    have hdiff : frobSq B - frobSq B₀ = (B.trace) ^ 2 / 2 := by
      simp only [B₀, frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
        ite_true, ite_false, Fin.reduceEq]; ring
    have hsq : 0 ≤ (B.trace) ^ 2 / 2 := by positivity
    linarith
  have h_fA₀_nn : 0 ≤ frobSq A₀ := by
    have h_eq : frobSq A₀ = A₀ 0 0 ^ 2 + A₀ 1 0 ^ 2 + A₀ 0 1 ^ 2 + A₀ 1 1 ^ 2 := by
      simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [h_eq]; positivity
  have h_fB_nn : 0 ≤ frobSq B := by
    have h_eq : frobSq B = B 0 0 ^ 2 + B 1 0 ^ 2 + B 0 1 ^ 2 + B 1 1 ^ 2 := by
      simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two]; ring
    rw [h_eq]; positivity
  have h_tr := bottcher_wenzel_2x2_mathlib_traceless A₀ B₀ hA₀ hB₀
  rw [h_comm] at h_tr
  have h_c_nn : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left h_fB h_fA₀_nn,
    mul_le_mul_of_nonneg_right h_fA h_fB_nn]

end NeuralDecompile.Discovered.TierB

#print axioms NeuralDecompile.Discovered.TierB.bottcher_wenzel_2x2_mathlib
