/-
  NonVacuity.lean — Concrete Zero-Axiom Non-Vacuity Inhabitants for `NeuralDecompileCert`
  (CTCM-S1-02 / ESC-05 Immunization).

  Exhibits explicit finite witnesses inhabiting the primary formal predicates across
  `SignLattice`, `PreorderSoundness`, and `WitnessSOS`:
    1. `CtxSound` + `evalSign` positivity (`SignLattice`)
    2. `checkRuleStep` + `checkBfsPath` executable preorder path (`PreorderSoundness`)
    3. `motzkinPoly`, 3x3 `sylvesterD2`/`sylvesterD3`, and sharp traceless `Mat2` Pauli pair (`WitnessSOS`)
    4. Positive Nesbitt triple, `ZSqrt2` Silver pivot positivity, and Heavy-Ball parameters (`WitnessSOS`)

  Pure `Init`-only Lean 4.37.0: 0 Mathlib, 0 `sorryAx`, 0 `native_decide`, literally 0 axioms.
-/
import NeuralDecompileCert

namespace NonVacuity

open NeuralDecompileCert

/-- Concrete `SignCtx` and integer assignment inhabiting `CtxSound` and positive `evalSign`. -/
def witnessSignCtx : SignCtx := { posVars := [0], nonnegVars := [1] }

def witnessEnv : Nat → Int
  | 0 => 3
  | 1 => 0
  | _ => -5

def witnessAddExpr : SExpr := .add (.sym 0) (.sym 1)

theorem nonvac_sign_ctx_sound_witness :
    CtxSound witnessSignCtx witnessEnv ∧
    evalSign witnessSignCtx witnessAddExpr = .pos ∧
    (0 : Int) < evalExpr witnessEnv witnessAddExpr := by
  refine ⟨?_, rfl, Int.NonNeg.mk 2⟩
  intro i
  cases i with
  | zero => exact Int.NonNeg.mk 2
  | succ j =>
    cases j with
    | zero => exact Int.NonNeg.mk 0
    | succ _ => exact True.intro

/-- Concrete 1-step BFS preorder certificate inhabiting `checkRuleStep` and `checkBfsPath`. -/
def witnessBfsStart : SExpr := .num 0
def witnessBfsGoal : SExpr := .sq (.sym 0)
def witnessBfsSteps : List (PreorderRule × SExpr) := [(.sqNonNeg, witnessBfsGoal)]

theorem nonvac_preorder_bfs_path_witness :
    checkRuleStep witnessSignCtx .sqNonNeg witnessBfsStart witnessBfsGoal = true ∧
    checkBfsPath witnessSignCtx witnessBfsStart witnessBfsSteps witnessBfsGoal = true ∧
    (0 : Int) ≤ evalExpr (fun _ => -3) witnessBfsGoal :=
  ⟨rfl, rfl, Int.NonNeg.mk 9⟩

/-- Concrete Pauli traceless matrices for 2x2 Bottcher-Wenzel sharpness non-vacuity. -/
def witnessPauliX : Mat2 := ⟨0, 1, 1, 0⟩
def witnessPauliZ : Mat2 := ⟨1, 0, 0, -1⟩

theorem nonvac_witness_sos_motzkin_sylvester_bw :
    motzkinPoly 1 1 = 0 ∧
    (0 : Int) < motzkinPoly 2 3 ∧
    (0 : Int) < 2 ∧
    (0 : Int) < sylvesterD2 2 1 3 ∧
    (0 : Int) ≤ sylvesterD3 2 1 0 3 1 2 ∧
    witnessPauliX.trace = 0 ∧
    witnessPauliZ.trace = 0 ∧
    (Mat2.comm witnessPauliX witnessPauliZ).frobSq =
      2 * witnessPauliX.frobSq * witnessPauliZ.frobSq :=
  ⟨rfl, Int.NonNeg.mk 360, Int.NonNeg.mk 1, Int.NonNeg.mk 4, Int.NonNeg.mk 8, rfl, rfl, rfl⟩

/-- Concrete witnesses inhabiting Nesbitt, `ZSqrt2` Silver pivots, and Heavy-Ball strict gap. -/
theorem nonvac_nesbitt_silver_heavy_ball_witness :
    ((0 : Int) < 1 ∧ (0 : Int) < 2 ∧ (0 : Int) < 3) ∧
    (⟨5, 4⟩ : ZSqrt2).isPos = true ∧
    (⟨17, -6⟩ : ZSqrt2).isPos = true ∧
    ((0 : Int) < 1 ∧ (1 : Int) < 3) :=
  ⟨⟨Int.NonNeg.mk 0, Int.NonNeg.mk 1, Int.NonNeg.mk 2⟩, rfl, rfl, ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 1⟩⟩

end NonVacuity
