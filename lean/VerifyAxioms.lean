import NeuralDecompileCert
import NonVacuity
import EmitGoldenVectors

/-!
# Exhaustive Axiom Audit — All 522 Public Pure-`Init` Theorems & 9 Executable/Emitter Defs

Pins `#print axioms` across every public theorem in `SignLattice`,
`PreorderSoundness`, `WitnessSOS`, `TropicalMicroscope`, `TropicalMicroscopeV21`, `PepScheduleCore`,
`PepSchedules` (all 22 Nonconvex T=2..5 GD/Momentum, Convex Optimal, and Convex Anytime
T=3..5 certificates), and `NonVacuity`, plus the 7 public `Sign`/`ZSqrt2` defs and
`EmitGoldenVectors.buildJson`/`main`: strictly `⊆ {propext}` (0 `Classical.choice`,
0 `Quot.sound`, 0 `sorryAx`, 0 `native_decide`, 0 `Lean.ofReduceBool`).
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

/-- info: 'NeuralDecompileCert.TropicalMicroscope.minInt_le_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.minInt_le_left

/-- info: 'NeuralDecompileCert.TropicalMicroscope.minInt_le_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.minInt_le_right

/-- info: 'NeuralDecompileCert.TropicalMicroscope.le_minInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.le_minInt

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_sq_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_sq_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_le_of_sub_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_le_of_sub_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_sub_nonneg_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_sub_nonneg_of_le

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_pos_of_nonneg_of_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_pos_of_nonneg_of_ne

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_two_mul_eq_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_two_mul_eq_add

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_two_mul_le_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_two_mul_le_sq

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_neg_two_mul_le_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_neg_two_mul_le_sq

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_four_mul_le_sq_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_four_mul_le_sq_add

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_le_of_mul_le_mul_left_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_le_of_mul_le_mul_left_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_le_of_mul_le_mul_right_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_le_of_mul_le_mul_right_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_mul_le_mul_of_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_mul_le_mul_of_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_mul4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_mul4

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_zero

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_const

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_congr

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_add

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_sub

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_mul_left

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_mul_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_mul_right

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_le

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_swap

/-- info: 'NeuralDecompileCert.TropicalMicroscope.nat_beq_true_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.nat_beq_true_eq

/-- info: 'NeuralDecompileCert.TropicalMicroscope.nat_beq_false_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.nat_beq_false_ne

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumFin_delta' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumFin_delta

/-- info: 'NeuralDecompileCert.TropicalMicroscope.int_cs_term_expand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.int_cs_term_expand

/-- info: 'NeuralDecompileCert.TropicalMicroscope.cauchy_schwarz_sumFin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.cauchy_schwarz_sumFin

/-- info: 'NeuralDecompileCert.TropicalMicroscope.cauchy_schwarz_double' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.cauchy_schwarz_double

/-- info: 'NeuralDecompileCert.TropicalMicroscope.prodFin_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.prodFin_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscope.prodFinSkip_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.prodFinSkip_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscope.prodFinSkip_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.prodFinSkip_mul

/-- info: 'NeuralDecompileCert.TropicalMicroscope.argmaxFin_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.argmaxFin_lt

/-- info: 'NeuralDecompileCert.TropicalMicroscope.argmaxFin_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.argmaxFin_ge

/-- info: 'NeuralDecompileCert.TropicalMicroscope.adjInt_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.adjInt_symm

/-- info: 'NeuralDecompileCert.TropicalMicroscope.adjInt_irrefl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.adjInt_irrefl

/-- info: 'NeuralDecompileCert.TropicalMicroscope.adjInt_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.adjInt_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.adjInt_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.adjInt_le_one

/-- info: 'NeuralDecompileCert.TropicalMicroscope.adjInt_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.adjInt_sq

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumSq_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumSq_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.quadFormL2_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.quadFormL2_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.deg_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.deg_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.decompiledTarget44b_eq_min' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.decompiledTarget44b_eq_min

/-- info: 'NeuralDecompileCert.TropicalMicroscope.decompiledTarget44c_eq_min' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.decompiledTarget44c_eq_min

/-- info: 'NeuralDecompileCert.TropicalMicroscope.entryA2_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.entryA2_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscope.entryA2_symm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.entryA2_symm

/-- info: 'NeuralDecompileCert.TropicalMicroscope.matMulA2_eq_entryA2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.matMulA2_eq_entryA2

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sumSq_matMulA_eq_quadA2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sumSq_matMulA_eq_quadA2

/-- info: 'NeuralDecompileCert.TropicalMicroscope.cleared_amgm_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.cleared_amgm_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_a2_weighted_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_a2_weighted_bound

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sVec_le_hong_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sVec_le_hong_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sVec_le_pMax_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sVec_le_pMax_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.qMax_dom_sMax_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.qMax_dom_sMax_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.decompiled_44a_sound_and_dominates_hong_perron' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.decompiled_44a_sound_and_dominates_hong_perron

/-- info: 'NeuralDecompileCert.TropicalMicroscope.weighted_mantel_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.weighted_mantel_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_nosal_trifree_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_nosal_trifree_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_pMax_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_pMax_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.decompiled_44b_sound_and_dominates_hong_perron' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.decompiled_44b_sound_and_dominates_hong_perron

/-- info: 'NeuralDecompileCert.TropicalMicroscope.cleared_merris_edge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.cleared_merris_edge

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_merris_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_merris_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.quadFormL2_eq_two_xLx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.quadFormL2_eq_two_xLx

/-- info: 'NeuralDecompileCert.TropicalMicroscope.two_sumSq_matMulL_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.two_sumSq_matMulL_eq

/-- info: 'NeuralDecompileCert.TropicalMicroscope.matMulL_diff_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.matMulL_diff_identity

/-- info: 'NeuralDecompileCert.TropicalMicroscope.sum_nonedge_amgm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.sum_nonedge_amgm

/-- info: 'NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_das_trilap_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.rayleigh_laplacian_le_das_trilap_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.triLap_le_n_and_twoDelta_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.triLap_le_n_and_twoDelta_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.decompiled_44c_sound_and_dominates_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.decompiled_44c_sound_and_dominates_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscope.witness_44a_strict_improvement' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.witness_44a_strict_improvement

/-- info: 'NeuralDecompileCert.TropicalMicroscope.witness_44c_strict_improvement' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.witness_44c_strict_improvement

/-- info: 'NeuralDecompileCert.TropicalMicroscope.witness_44b_strict_improvement' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.witness_44b_strict_improvement

/-- info: 'NeuralDecompileCert.TropicalMicroscope.witness_44b_trifree_guard_necessary' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscope.witness_44b_trifree_guard_necessary

/-- info: 'NeuralDecompileCert.PepCore.sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.sq_nonneg

/-- info: 'NeuralDecompileCert.PepCore.mul_nonneg_of_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.mul_nonneg_of_nonneg

/-- info: 'NeuralDecompileCert.PepCore.dot_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.dot_comm

/-- info: 'NeuralDecompileCert.PepCore.dot_zero_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.dot_zero_right

/-- info: 'NeuralDecompileCert.PepCore.dot_zero_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.dot_zero_left

/-- info: 'NeuralDecompileCert.PepCore.dot_scale_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.dot_scale_left

/-- info: 'NeuralDecompileCert.PepCore.dot_scale_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.dot_scale_right

/-- info: 'NeuralDecompileCert.PepCore.dot_add_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.dot_add_left

/-- info: 'NeuralDecompileCert.PepCore.dot_add_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.dot_add_right

/-- info: 'NeuralDecompileCert.PepCore.matVec_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matVec_zero

/-- info: 'NeuralDecompileCert.PepCore.quadForm_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_zero

/-- info: 'NeuralDecompileCert.PepCore.matVec_scale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matVec_scale

/-- info: 'NeuralDecompileCert.PepCore.quadForm_scale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_scale

/-- info: 'NeuralDecompileCert.PepCore.matVec_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matVec_add

/-- info: 'NeuralDecompileCert.PepCore.list_map_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.list_map_len

/-- info: 'NeuralDecompileCert.PepCore.matVec_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matVec_len

/-- info: 'NeuralDecompileCert.PepCore.quadForm_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_add

/-- info: 'NeuralDecompileCert.PepCore.matVec_outer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matVec_outer

/-- info: 'NeuralDecompileCert.PepCore.quadForm_outer_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_outer_self

/-- info: 'NeuralDecompileCert.PepCore.vecZero_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.vecZero_len

/-- info: 'NeuralDecompileCert.PepCore.matZero_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matZero_len

/-- info: 'NeuralDecompileCert.PepCore.matZero_row_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matZero_row_len

/-- info: 'NeuralDecompileCert.PepCore.vecScale_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.vecScale_len

/-- info: 'NeuralDecompileCert.PepCore.matScale_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matScale_len

/-- info: 'NeuralDecompileCert.PepCore.matScale_row_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matScale_row_len

/-- info: 'NeuralDecompileCert.PepCore.vecAdd_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.vecAdd_len

/-- info: 'NeuralDecompileCert.PepCore.matAdd_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matAdd_len

/-- info: 'NeuralDecompileCert.PepCore.matAdd_row_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.matAdd_row_len

/-- info: 'NeuralDecompileCert.PepCore.outerMat_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.outerMat_len

/-- info: 'NeuralDecompileCert.PepCore.outerMat_row_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.outerMat_row_len

/-- info: 'NeuralDecompileCert.PepCore.buildSosMat_shape' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.buildSosMat_shape

/-- info: 'NeuralDecompileCert.PepCore.quadForm_buildSosMat_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_buildSosMat_nonneg

/-- info: 'NeuralDecompileCert.PepCore.quadForm_nonneg_of_sos_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_nonneg_of_sos_cert

/-- info: 'NeuralDecompileCert.PepCore.weightedSumPairs_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.weightedSumPairs_nonneg

/-- info: 'NeuralDecompileCert.PepCore.weightedSumDescent_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.weightedSumDescent_nonneg

/-- info: 'NeuralDecompileCert.PepCore.dot_allZero_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.dot_allZero_left

/-- info: 'NeuralDecompileCert.PepCore.min_sq_le_weightedSqSum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.min_sq_le_weightedSqSum

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.weights_sum_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.weights_sum_pos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.min_grad_norm_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.min_grad_norm_bound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Gd.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Gd.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.weights_sum_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.weights_sum_pos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.min_grad_norm_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.min_grad_norm_bound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Gd.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Gd.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.weights_sum_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.weights_sum_pos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.min_grad_norm_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.min_grad_norm_bound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Gd.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Gd.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.weights_sum_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.weights_sum_pos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.min_grad_norm_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.min_grad_norm_bound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT2Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT2Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.weights_sum_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.weights_sum_pos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.min_grad_norm_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.min_grad_norm_bound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT3Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT3Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.weights_sum_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.weights_sum_pos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.min_grad_norm_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.min_grad_norm_bound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT4Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT4Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT4.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT4.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexOptT5.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexOptT5.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K1.beats_silver_t3_at_K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K1.beats_silver_t3_at_K

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K2.beats_silver_t3_at_K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K2.beats_silver_t3_at_K

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT3K3.beats_silver_t3_at_K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT3K3.beats_silver_t3_at_K

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K1.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K1.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K2.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K2.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K3.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K3.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT4K4.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT4K4.beats_constant_h15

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

/-- info: 'NonVacuity.nonvac_tropical_microscope_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_tropical_microscope_witness

/-- info: 'NonVacuity.nonvac_pep_nonconvex_mom_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_pep_nonconvex_mom_witness

/-- info: 'NonVacuity.nonvac_pep_convex_anytime_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_pep_convex_anytime_witness

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.absInt_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.absInt_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.absInt_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.absInt_sq

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.neg_mul_le_absInt_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.neg_mul_le_absInt_mul

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.sq_sub_le_sq_abs_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.sq_sub_le_sq_abs_add

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.sumSq_absInt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.sumSq_absInt

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.ceilDivNonneg_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.ceilDivNonneg_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.le_ceilDivNonneg_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.le_ceilDivNonneg_mul

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.ceilDivNonneg_le_of_le_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.ceilDivNonneg_le_of_le_mul

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.le_ceilDivNonneg_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.le_ceilDivNonneg_of_lt

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.maxFin_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.maxFin_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.le_maxFin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.le_maxFin

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.maxFin_le_of_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.maxFin_le_of_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.maxFin_le_of_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.maxFin_le_of_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.sVec_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.sVec_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.matMulA_ge_deg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.matMulA_ge_deg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.int_one_le_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.int_one_le_of_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterA2Vec_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterA2Vec_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_spec

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_iterA2_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_iterA2_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_antitone_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_antitone_step

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_antitone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_antitone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.qMaxBound_le_sMaxBound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.qMaxBound_le_sMaxBound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.rMax_le_qMax_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.rMax_le_qMax_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.decompiled_44d_sound_and_dominates_44a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.decompiled_44d_sound_and_dominates_44a

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.decompiledTarget44e_eq_min' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.decompiledTarget44e_eq_min

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.quadFormQ2_eq_two_xQx' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.quadFormQ2_eq_two_xQx

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.quadFormL_le_quadFormQ_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.quadFormL_le_quadFormQ_abs

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.cleared_signlessQ_edge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.cleared_signlessQ_edge

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_signlessQ_weighted_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_signlessQ_weighted_bound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterQVec_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterQVec_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_spec

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_signlessQ_iterQ_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_signlessQ_iterQ_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_laplacian_le_iterQ_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.rayleigh_laplacian_le_iterQ_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_antitone_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_antitone_step

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_antitone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_antitone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.q2Bound_le_merris_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.q2Bound_le_merris_universal

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.decompiled_44e_sound_and_dominates_44c' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.decompiled_44e_sound_and_dominates_44c

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.matMulA_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.matMulA_congr

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.matMulA2_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.matMulA2_congr

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.matMulQ_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.matMulQ_congr

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_eq_of_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterA2Bound_eq_of_cert

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_eq_of_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.iterQBound_eq_of_cert

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.witness_44d_strict_improvement' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.witness_44d_strict_improvement

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q2_beats_44c' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q2_beats_44c

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q3_strict_lt_q2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV21.witness_44e_q3_strict_lt_q2

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.weights_sum_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.weights_sum_pos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.min_grad_norm_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.min_grad_norm_bound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Gd.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Gd.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.weights_sum_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.weights_sum_pos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.min_grad_norm_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.min_grad_norm_bound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT5Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT5Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.beats_silver_t3_at_K1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.beats_silver_t3_at_K1

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K1.near_optimal_h15_K1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K1.near_optimal_h15_K1

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K2.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K2.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K3.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K3.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K4.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K4.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.scale_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.scale_pos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexAnytimeT5K5.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexAnytimeT5K5.beats_constant_h15

/-- info: 'NonVacuity.nonvac_tropical_v21_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_tropical_v21_witness

/-- info: 'NonVacuity.nonvac_pep_t5_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_pep_t5_witness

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
