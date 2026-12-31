import NeuralDecompileCert
import NonVacuity
import EmitGoldenVectors

/-!
# Exhaustive Axiom Audit — All 1,024 Public Pure-`Init` Theorems & 9 Executable/Emitter Defs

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

/-- info: 'NeuralDecompileCert.PepCore.quadForm_nonneg_of_split_sos_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.PepCore.quadForm_nonneg_of_split_sos_cert

/-- info: 'NeuralDecompileCert.Pep.opt_gd_t6_ub_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.opt_gd_t6_ub_sound

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Gd.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Gd.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.weights_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.weights_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.weights_sum_eq_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.weights_sum_eq_scale

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.nus_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.nus_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.beats_constant_h1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.beats_constant_h1

/-- info: 'NeuralDecompileCert.Pep.NonconvexT6Mom.beats_optimal_gd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.NonconvexT6Mom.beats_optimal_gd

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.beats_silver_t3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K1.beats_silver_t3

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.beats_silver_t3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.beats_silver_t3

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.beats_v21_gd_anytime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K2.beats_v21_gd_anytime

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_silver_t3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_silver_t3

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_v21_gd_anytime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT3K3.beats_v21_gd_anytime

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.beats_silver_t3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K1.beats_silver_t3

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.beats_v21_gd_anytime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K2.beats_v21_gd_anytime

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.beats_v21_gd_anytime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K3.beats_v21_gd_anytime

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.beats_v21_gd_anytime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K4.beats_v21_gd_anytime

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.beats_v21_gd_anytime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT5K5.beats_v21_gd_anytime

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.beats_silver_t7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K1.beats_silver_t7

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.beats_silver_t7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.beats_silver_t7

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K2.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.beats_silver_t7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.beats_silver_t7

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K3.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.beats_silver_t7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.beats_silver_t7

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K4.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.beats_silver_t7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.beats_silver_t7

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K5.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.beats_silver_t7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.beats_silver_t7

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K6.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.beats_silver_t7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.beats_silver_t7

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT7K7.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.beats_opt_gd_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.beats_opt_gd_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.beats_nesterov_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K1.beats_nesterov_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.beats_opt_gd_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.beats_opt_gd_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.beats_nesterov_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.beats_nesterov_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.beats_const_gd145_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K2.beats_const_gd145_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.beats_opt_gd_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.beats_opt_gd_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.beats_nesterov_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.beats_nesterov_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.beats_const_gd145_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT3K3.beats_const_gd145_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.beats_opt_gd_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.beats_opt_gd_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.beats_nesterov_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K1.beats_nesterov_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.beats_opt_gd_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.beats_opt_gd_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.beats_nesterov_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.beats_nesterov_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.beats_const_gd145_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K2.beats_const_gd145_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.beats_opt_gd_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.beats_opt_gd_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.beats_nesterov_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.beats_nesterov_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.beats_const_gd145_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K3.beats_const_gd145_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.beats_opt_gd_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.beats_opt_gd_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.beats_nesterov_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.beats_nesterov_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.beats_const_gd145_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K4.beats_const_gd145_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_opt_gd_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_opt_gd_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_nesterov_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_nesterov_sc

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_const_gd145_sc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK10MomT5K5.beats_const_gd145_sc

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K1.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K2.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K3.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K4.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K5.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K6.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K7.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K8.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.sos_a_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.sos_a_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.sos_a_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.sos_a_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.sos_b_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.sos_b_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.sos_b_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.sos_b_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.dual_mat_eq_split_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.dual_mat_eq_split_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K9.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.sos_a_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.sos_a_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.sos_a_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.sos_a_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.sos_b_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.sos_b_len_ok

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.sos_b_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.sos_b_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.dual_mat_eq_split_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.dual_mat_eq_split_sos

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.beats_silver_t15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.beats_silver_t15

/-- info: 'NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.beats_constant_h15' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.ConvexMomAnytimeT10K10.beats_constant_h15

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.beats_opt_gd_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.beats_opt_gd_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.beats_nesterov_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.beats_nesterov_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.beats_const_gd15_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K1.beats_const_gd15_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.beats_opt_gd_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.beats_opt_gd_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.beats_nesterov_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.beats_nesterov_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.beats_const_gd15_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K2.beats_const_gd15_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.beats_opt_gd_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.beats_opt_gd_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.beats_nesterov_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.beats_nesterov_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.beats_const_gd15_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K3.beats_const_gd15_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.beats_opt_gd_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.beats_opt_gd_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.beats_nesterov_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.beats_nesterov_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.beats_const_gd15_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K4.beats_const_gd15_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.lams_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.lams_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.f_elim_exact_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.f_elim_exact_zero

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.sos_terms_len_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.sos_terms_len_ok

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.sos_pivots_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.sos_pivots_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.dual_mat_eq_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.dual_mat_eq_sos

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.dual_quadForm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.dual_quadForm_nonneg

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.f_elim_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.f_elim_universal

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_opt_gd_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_opt_gd_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_nesterov_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_nesterov_sc100

/-- info: 'NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_const_gd15_sc100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.Pep.StrongConvexK100MomT5K5.beats_const_gd15_sc100

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sq_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.absInt_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.absInt_nonneg

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.absInt_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.absInt_sq

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.neg_mul_le_absInt_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.neg_mul_le_absInt_mul

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sq_sub_le_sq_abs_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sq_sub_le_sq_abs_add

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_le

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_congr

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_mul_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_mul_left

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_mul_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_mul_right

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_add

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_zero

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumNat_swap

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_le

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_congr

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_mul_left

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_add

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_zero

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_swap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_swap

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_ofNat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.sumInt_ofNat

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.prodNat_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.prodNat_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept1_eq_prod_of_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept1_eq_prod_of_ge

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept1_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept1_mul

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_eq_except1_of_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_eq_except1_of_ge

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_mul_left

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_symm

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_mul_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_mul_right

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_mul_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.prodExcept2_mul_both

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_upper_step_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_upper_step_monotone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_lower_step_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_lower_step_monotone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_iter_upper_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_iter_upper_monotone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_iter_lower_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_iter_lower_monotone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.matVec_mul_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.matVec_mul_assoc

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.matVec_a_a2_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.matVec_a_a2_comm

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_a2_step1_upper_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_a2_step1_upper_monotone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_a2_step1_lower_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_a2_step1_lower_monotone

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_rayleigh_lower_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_rayleigh_lower_sound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_sandwich_consistent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_sandwich_consistent

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.cw_quad_upper_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.cw_quad_upper_sound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.laplacian_edgeSum_le_signless_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.laplacian_edgeSum_le_signless_abs

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_k2_upper_73_9' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_k2_upper_73_9

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_k3_upper_8_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_k3_upper_8_1

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_k2_lower_53_7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_k2_lower_53_7

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_k3_lower_23_3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_k3_lower_23_3

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_strict_sandwich_beats_v21_rmax' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessA2_strict_sandwich_beats_v21_rmax

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_k1_upper_29_4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_k1_upper_29_4

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_k2_upper_204_29' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_k2_upper_204_29

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_k1_lower_19_3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_k1_lower_19_3

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_k2_lower_125_19' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_k2_lower_125_19

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_strict_sandwich_beats_v21_q3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22F.witnessQ_strict_sandwich_beats_v21_q3

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.sumInt_mul_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.sumInt_mul_right

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.sumInt_single_ite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.sumInt_single_ite

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.normSqInt_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.normSqInt_abs

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.clique_edgeSum_eq_lagrange' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.clique_edgeSum_eq_lagrange

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.clique_edgeSum_le_diag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.clique_edgeSum_le_diag

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.cliquePacking_edgeSum_le_diag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.cliquePacking_edgeSum_le_diag

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.deflatedMat_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.deflatedMat_symm

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.two_quadForm_deflatedMat_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.two_quadForm_deflatedMat_eq

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_le_cliqueDeflated_quad' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_le_cliqueDeflated_quad

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_cw_cliqueDeflated_upper' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_cw_cliqueDeflated_upper

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_rayleigh_sandwich_consistent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.laplacian_rayleigh_sandwich_consistent

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.canonical_triangle_edge_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.canonical_triangle_edge_valid

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.k4_packing_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.k4_packing_split

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.k4_cw_exact_4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.k4_cw_exact_4

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.k4_beats_v21_q3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.k4_beats_v21_q3

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.b6_rem_sym' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.b6_rem_sym

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.b6_rem_diag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.b6_rem_diag

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.b6_packing_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.b6_packing_split

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.b6_cw_upper_5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.b6_cw_upper_5

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.b6_rayleigh_41_9' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.b6_rayleigh_41_9

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.b6_strict_sandwich_beats_v21' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.b6_strict_sandwich_beats_v21

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.d5_rem_sym' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.d5_rem_sym

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.d5_rem_diag' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.d5_rem_diag

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.d5_packing_split_dScale2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.d5_packing_split_dScale2

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.d5_v1_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.d5_v1_pos

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.d5_cw_step1_49_10' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.d5_cw_step1_49_10

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.d5_fractional_strict_beat_v21_min' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.d5_fractional_strict_beat_v21_min

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22G.d5_universal_laplacian_le_49_10' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22G.d5_universal_laplacian_le_49_10

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.sumNat_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.sumNat_const

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.sumNat_single_beq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.sumNat_single_beq

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.sumNat_pos_exists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.sumNat_pos_exists

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.prodExcept2_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.prodExcept2_comm

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.degNormSqInt_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.degNormSqInt_abs

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.amgm_scaled_pair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.amgm_scaled_pair

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.norm_cw_quad_upper_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.norm_cw_quad_upper_sound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.norm_laplacian_cw_cliqueDeflated_upper' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.norm_laplacian_cw_cliqueDeflated_upper

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.indVol_add_compVol' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.indVol_add_compVol

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.indVol_le_vol' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.indVol_le_vol

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.norm_laplacian_bound_ge_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.norm_laplacian_bound_ge_one

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.indep_rayleigh_lap_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.indep_rayleigh_lap_eq

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.indep_rayleigh_deg_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.indep_rayleigh_deg_eq

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_indep_vol_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_indep_vol_bound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.coloring_vol_sum_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.coloring_vol_sum_eq

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_chromatic_lower_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.hoffman_chromatic_lower_bound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.spectral_non_bipartite_of_lt_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.spectral_non_bipartite_of_lt_two

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.cliqueDeflated_chromatic_lower_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.cliqueDeflated_chromatic_lower_bound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.allNatLT_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.allNatLT_sound

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4_norm_cw_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4_norm_cw_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4_split_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4_split_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4_norm_laplacian_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4_norm_laplacian_exact

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4_chromatic_ge_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4_chromatic_ge_4

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k5_norm_cw_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k5_norm_cw_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k5_split_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k5_split_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k5_norm_laplacian_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k5_norm_laplacian_exact

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k5_chromatic_ge_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k5_chromatic_ge_5

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_norm_cw_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_norm_cw_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_split_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_split_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_sym_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_sym_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_rem_sym_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_rem_sym_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_diag_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_diag_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_norm_laplacian_7_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_norm_laplacian_7_5

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_chromatic_ge_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_chromatic_ge_4

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_non_bipartite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.twoK5Bridge_non_bipartite

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_norm_cw_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_norm_cw_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_split_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_split_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_sym_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_sym_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_rem_sym_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_rem_sym_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_diag_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_diag_check

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_norm_laplacian_5_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_norm_laplacian_5_3

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_non_bipartite' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_non_bipartite

/-- info: 'NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_indep_vol_ratio' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NeuralDecompileCert.TropicalMicroscopeV22H.k4Leaf_indep_vol_ratio

/-- info: 'NonVacuity.nonvac_tropical_v22_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_tropical_v22_witness

/-- info: 'NonVacuity.nonvac_pep_v22_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms NonVacuity.nonvac_pep_v22_witness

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
