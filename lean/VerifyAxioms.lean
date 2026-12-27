import NeuralDecompileCert
import NonVacuity
import EmitGoldenVectors

/-!
# Exhaustive Axiom Audit — All 125 Public Pure-`Init` Theorems & 9 Executable/Emitter Defs

Pins `#print axioms` across every public theorem in `SignLattice`,
`PreorderSoundness`, `WitnessSOS`, and `NonVacuity`, plus the remaining
7 public `Sign`/`ZSqrt2` defs and `EmitGoldenVectors.buildJson`/`main`:
strictly `⊆ {propext}` (0 `Classical.choice`, 0 `Quot.sound`, 0 `sorryAx`,
0 `native_decide`, 0 `Lean.ofReduceBool`).
-/

/-- info: 'NeuralDecompileCert.int_sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_sq_nonneg

/-- info: 'NeuralDecompileCert.int_mul_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_mul_nonneg

/-- info: 'NeuralDecompileCert.int_mul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_mul_pos

/-- info: 'NeuralDecompileCert.int_add_le_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_add_le_add

/-- info: 'NeuralDecompileCert.int_add_pos_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_add_pos_nonneg

/-- info: 'NeuralDecompileCert.int_add_nonneg_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_add_nonneg_pos

/-- info: 'NeuralDecompileCert.int_add_nonneg_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_add_nonneg_nonneg

/-- info: 'NeuralDecompileCert.int_sub_nonneg_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_sub_nonneg_of_le

/-- info: 'NeuralDecompileCert.int_le_of_sub_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_le_of_sub_nonneg

/-- info: 'NeuralDecompileCert.int_sub_pos_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_sub_pos_of_lt

/-- info: 'NeuralDecompileCert.int_lt_of_sub_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_lt_of_sub_pos

/-- info: 'NeuralDecompileCert.int_mul_le_mul_of_nonneg_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_mul_le_mul_of_nonneg_left

/-- info: 'NeuralDecompileCert.int_mul_le_mul_of_nonneg_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_mul_le_mul_of_nonneg_right

/-- info: 'NeuralDecompileCert.int_le_of_mul_le_mul_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_le_of_mul_le_mul_right

/-- info: 'NeuralDecompileCert.int_le_of_mul_le_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_le_of_mul_le_mul_left

/-- info: 'NeuralDecompileCert.int_nonneg_of_mul_nonneg_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_nonneg_of_mul_nonneg_left

/-- info: 'NeuralDecompileCert.int_mul4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.int_mul4

/-- info: 'NeuralDecompileCert.natEqb_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.natEqb_refl

/-- info: 'NeuralDecompileCert.natEqb_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.natEqb_eq

/-- info: 'NeuralDecompileCert.intEqb_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.intEqb_refl

/-- info: 'NeuralDecompileCert.intEqb_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.intEqb_eq

/-- info: 'NeuralDecompileCert.sign_le_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_le_refl

/-- info: 'NeuralDecompileCert.sign_le_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_le_trans

/-- info: 'NeuralDecompileCert.sign_le_antisymm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_le_antisymm

/-- info: 'NeuralDecompileCert.sign_le_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_le_sound

/-- info: 'NeuralDecompileCert.sign_join_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_comm

/-- info: 'NeuralDecompileCert.sign_join_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_assoc

/-- info: 'NeuralDecompileCert.sign_join_idem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_idem

/-- info: 'NeuralDecompileCert.sign_join_unknown_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_unknown_right

/-- info: 'NeuralDecompileCert.sign_join_pos_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_pos_left

/-- info: 'NeuralDecompileCert.sign_join_absorption_meet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_absorption_meet

/-- info: 'NeuralDecompileCert.sign_meet_absorption_join' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_meet_absorption_join

/-- info: 'NeuralDecompileCert.sign_join_sound_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_sound_left

/-- info: 'NeuralDecompileCert.sign_join_sound_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_sound_right

/-- info: 'NeuralDecompileCert.sign_join_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_join_mono

/-- info: 'NeuralDecompileCert.sign_add_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_add_comm

/-- info: 'NeuralDecompileCert.sign_add_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_add_mono

/-- info: 'NeuralDecompileCert.sign_add_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_add_sound

/-- info: 'NeuralDecompileCert.sign_mul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_mul_comm

/-- info: 'NeuralDecompileCert.sign_mul_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_mul_mono

/-- info: 'NeuralDecompileCert.sign_mul_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_mul_sound

/-- info: 'NeuralDecompileCert.sign_sq_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_sq_sound

/-- info: 'NeuralDecompileCert.intAbs_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.intAbs_nonneg

/-- info: 'NeuralDecompileCert.sign_abs_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_abs_sound

/-- info: 'NeuralDecompileCert.sign_ofInt_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_ofInt_sound

/-- info: 'NeuralDecompileCert.intPow_even_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.intPow_even_nonneg

/-- info: 'NeuralDecompileCert.sign_pow_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_pow_sound

/-- info: 'NeuralDecompileCert.sign_isPos_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_isPos_sound

/-- info: 'NeuralDecompileCert.sign_isNonNeg_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sign_isNonNeg_sound

/-- info: 'NeuralDecompileCert.sexprEqb_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sexprEqb_refl

/-- info: 'NeuralDecompileCert.sexprEqb_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sexprEqb_eq

/-- info: 'NeuralDecompileCert.signCtx_pos_overrides_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.signCtx_pos_overrides_nonneg

/-- info: 'NeuralDecompileCert.evalSign_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.evalSign_sound

/-- info: 'NeuralDecompileCert.evalSign_pos_imp_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.evalSign_pos_imp_pos

/-- info: 'NeuralDecompileCert.evalSign_nonNeg_imp_nonNeg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.evalSign_nonNeg_imp_nonNeg

/-- info: 'NeuralDecompileCert.evalSign_isNonNeg_imp_nonNeg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.evalSign_isNonNeg_imp_nonNeg

/-- info: 'NeuralDecompileCert.evalSign_ctx_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.evalSign_ctx_mono

/-- info: 'NeuralDecompileCert.rule_sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_sq_nonneg

/-- info: 'NeuralDecompileCert.rule_abs_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_abs_nonneg

/-- info: 'NeuralDecompileCert.rule_le_abs_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_le_abs_self

/-- info: 'NeuralDecompileCert.rule_neg_le_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_neg_le_abs

/-- info: 'NeuralDecompileCert.rule_abs_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_abs_neg

/-- info: 'NeuralDecompileCert.rule_abs_triangle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_abs_triangle

/-- info: 'NeuralDecompileCert.rule_abs_sub_triangle' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_abs_sub_triangle

/-- info: 'NeuralDecompileCert.rule_young_2ab' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_young_2ab

/-- info: 'NeuralDecompileCert.rule_young_neg_2ab' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_young_neg_2ab

/-- info: 'NeuralDecompileCert.rule_weighted_young_cleared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_weighted_young_cleared

/-- info: 'NeuralDecompileCert.rule_cauchy_schwarz_2d' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_cauchy_schwarz_2d

/-- info: 'NeuralDecompileCert.rule_cauchy_schwarz_3d' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_cauchy_schwarz_3d

/-- info: 'NeuralDecompileCert.rule_amgm_3_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_amgm_3_sq

/-- info: 'NeuralDecompileCert.schur_2x2_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.schur_2x2_identity

/-- info: 'NeuralDecompileCert.rule_schur_2x2_lower_cleared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_schur_2x2_lower_cleared

/-- info: 'NeuralDecompileCert.rule_schur_2x2_psd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_schur_2x2_psd

/-- info: 'NeuralDecompileCert.rule_le_add_nonneg_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_le_add_nonneg_right

/-- info: 'NeuralDecompileCert.rule_sub_nonneg_le_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_sub_nonneg_le_self

/-- info: 'NeuralDecompileCert.rule_add_mono_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_add_mono_left

/-- info: 'NeuralDecompileCert.rule_add_mono_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_add_mono_right

/-- info: 'NeuralDecompileCert.rule_sub_mono_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_sub_mono_left

/-- info: 'NeuralDecompileCert.rule_sub_antimono_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_sub_antimono_right

/-- info: 'NeuralDecompileCert.rule_neg_antimono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_neg_antimono

/-- info: 'NeuralDecompileCert.rule_mul_nonneg_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_mul_nonneg_left

/-- info: 'NeuralDecompileCert.rule_mul_nonneg_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_mul_nonneg_right

/-- info: 'NeuralDecompileCert.rule_div_pos_left_cleared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_div_pos_left_cleared

/-- info: 'NeuralDecompileCert.rule_div_pos_cleared_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.rule_div_pos_cleared_iff

/-- info: 'NeuralDecompileCert.checkRuleStep_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.checkRuleStep_sound

/-- info: 'NeuralDecompileCert.bfs_path_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bfs_path_sound

/-- info: 'NeuralDecompileCert.bfs_path_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bfs_path_refl

/-- info: 'NeuralDecompileCert.bfs_path_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bfs_path_append

/-- info: 'NeuralDecompileCert.motzkin_artin_sos_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.motzkin_artin_sos_identity

/-- info: 'NeuralDecompileCert.motzkin_artin_nonneg_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.motzkin_artin_nonneg_mul

/-- info: 'NeuralDecompileCert.motzkin_global_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.motzkin_global_nonneg

/-- info: 'NeuralDecompileCert.motzkin_sharp_at_ones' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.motzkin_sharp_at_ones

/-- info: 'NeuralDecompileCert.nesbitt_cleared_sos_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.nesbitt_cleared_sos_identity

/-- info: 'NeuralDecompileCert.nesbitt_cleared_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.nesbitt_cleared_nonneg

/-- info: 'NeuralDecompileCert.nesbitt_cleared_ineq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.nesbitt_cleared_ineq

/-- info: 'NeuralDecompileCert.nesbitt_sharp_diag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.nesbitt_sharp_diag

/-- info: 'NeuralDecompileCert.bw2x2_traceless_sos_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_traceless_sos_identity

/-- info: 'NeuralDecompileCert.bw2x2_traceless_ineq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_traceless_ineq

/-- info: 'NeuralDecompileCert.bw2x2_twiceTraceless_trace_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_twiceTraceless_trace_zero

/-- info: 'NeuralDecompileCert.bw2x2_twiceTraceless_frobSq_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_twiceTraceless_frobSq_identity

/-- info: 'NeuralDecompileCert.bw2x2_twiceTraceless_comm_frobSq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_twiceTraceless_comm_frobSq

/-- info: 'NeuralDecompileCert.bw2x2_general_ineq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_general_ineq

/-- info: 'NeuralDecompileCert.bw2x2_general_scaled4_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_general_scaled4_nonneg

/-- info: 'NeuralDecompileCert.bw2x2_sharp_pauli' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.bw2x2_sharp_pauli

/-- info: 'NeuralDecompileCert.sylvester_3x3_ldl_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sylvester_3x3_ldl_identity

/-- info: 'NeuralDecompileCert.sylvester_3x3_psd_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.sylvester_3x3_psd_nonneg

/-- info: 'NeuralDecompileCert.zsqrt2_add_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.zsqrt2_add_comm

/-- info: 'NeuralDecompileCert.zsqrt2_mul_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.zsqrt2_mul_comm

/-- info: 'NeuralDecompileCert.zsqrt2_mul_conj_eq_norm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.zsqrt2_mul_conj_eq_norm

/-- info: 'NeuralDecompileCert.zsqrt2_norm_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.zsqrt2_norm_mul

/-- info: 'NeuralDecompileCert.zsqrt2_pos_of_a_pos_norm_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.zsqrt2_pos_of_a_pos_norm_pos

/-- info: 'NeuralDecompileCert.zsqrt2_pos_of_nonneg_parts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.zsqrt2_pos_of_nonneg_parts

/-- info: 'NeuralDecompileCert.zsqrt2_isPos_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.zsqrt2_isPos_sound

/-- info: 'NeuralDecompileCert.silver_t3_pivot1_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.silver_t3_pivot1_pos

/-- info: 'NeuralDecompileCert.silver_pell_unit_17_12_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.silver_pell_unit_17_12_pos

/-- info: 'NeuralDecompileCert.silver_t3_rate_denom_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.silver_t3_rate_denom_pos

/-- info: 'NeuralDecompileCert.silver_t3_all_pivots_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.silver_t3_all_pivots_pos

/-- info: 'NeuralDecompileCert.heavy_ball_beats_gd_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.heavy_ball_beats_gd_identity

/-- info: 'NeuralDecompileCert.heavy_ball_beats_gd_strict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.heavy_ball_beats_gd_strict

/-- info: 'NeuralDecompileCert.heavy_ball_1step_contraction_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.heavy_ball_1step_contraction_identity

/-- info: 'NeuralDecompileCert.heavy_ball_lyapunov_psd_cleared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.heavy_ball_lyapunov_psd_cleared

/-- info: 'NonVacuity.nonvac_sign_ctx_sound_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_sign_ctx_sound_witness

/-- info: 'NonVacuity.nonvac_preorder_bfs_path_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_preorder_bfs_path_witness

/-- info: 'NonVacuity.nonvac_witness_sos_motzkin_sylvester_bw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_witness_sos_motzkin_sylvester_bw

/-- info: 'NonVacuity.nonvac_nesbitt_silver_heavy_ball_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_nesbitt_silver_heavy_ball_witness

/-! ### Executable Definitions & Golden-Vector Emitter Closure (`⊆ {propext}`) -/

/-- info: 'NeuralDecompileCert.Sign.toStr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Sign.toStr

/-- info: 'NeuralDecompileCert.Sign.holds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Sign.holds

/-- info: 'NeuralDecompileCert.Sign.isPos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Sign.isPos

/-- info: 'NeuralDecompileCert.Sign.isNonNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Sign.isNonNeg

/-- info: 'NeuralDecompileCert.ZSqrt2.sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.ZSqrt2.sub

/-- info: 'NeuralDecompileCert.ZSqrt2.neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.ZSqrt2.neg

/-- info: 'NeuralDecompileCert.ZSqrt2.isPosProp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.ZSqrt2.isPosProp

/-- info: 'EmitGoldenVectors.buildJson' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms EmitGoldenVectors.buildJson

/-- info: 'main' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms main
