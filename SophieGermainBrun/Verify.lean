module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under the Apache 2.0 license.
Authors: Tyler B. Hughes
-/

public import SophieGermainBrun

/-!
# Axiom Verification Audit for `SophieGermainBrun`

Prints the Lean 4 kernel axioms used by the 209 explicitly listed public theorems and lemmas of
the umbrella module `SophieGermainBrun` (including the nine compared Palomar statements of
`SophieGermainBrun.Compared`, namespace `SophieGermainBrunChallenge`, which `Solution.lean`
re-exports — covering all 209 explicitly listed theorems and lemmas, not the library's public
definitions, structures, or instances; `SophieGermainBrun.Sanity`'s 49 witnesses are checked
separately during pure-kernel verification, and the three standalone summary statements of
`PaperDraft1` are audited in `VerifyDraft1.lean`). A clean audit must show ONLY Lean's 3 standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
or any custom axiom.
-/

-- Sophie Germain & safe prime structure, modular laws, Löh Cunningham-chain bound,
-- exact counts/sums to 1000, Pratt engine, and 10^14 record checkpoint (Primes.lean — 60)
#print axioms SophieGermainBrun.isSafePrime_iff
#print axioms SophieGermainBrun.sg_ge_two
#print axioms SophieGermainBrun.sg_pos
#print axioms SophieGermainBrun.sg_odd_of_gt_two
#print axioms SophieGermainBrun.sg_mod_three
#print axioms SophieGermainBrun.sg_mod_six
#print axioms SophieGermainBrun.safe_mod_twelve
#print axioms SophieGermainBrun.isSafePrime_mod_twelve
#print axioms SophieGermainBrun.sg_general_mod
#print axioms SophieGermainBrun.sg_mod_five_eq_two
#print axioms SophieGermainBrun.sg_mod_ten_ne_seven
#print axioms SophieGermainBrun.sg_mod_ten
#print axioms SophieGermainBrun.cunningham_succ_eq
#print axioms SophieGermainBrun.cunningham_gt_self
#print axioms SophieGermainBrun.cunningham_dvd_at_pred
#print axioms SophieGermainBrun.cunningham_not_prime_at_pred
#print axioms SophieGermainBrun.cunningham_chain_bounded
#print axioms SophieGermainBrun.cunningham_chain_two_not_prime_five
#print axioms SophieGermainBrun.cunningham_chain_finite
#print axioms SophieGermainBrun.mem_sgFinset
#print axioms SophieGermainBrun.sgFinset_mono
#print axioms SophieGermainBrun.sgCount_mono
#print axioms SophieGermainBrun.sgFinset_succ
#print axioms SophieGermainBrun.sgCount_succ
#print axioms SophieGermainBrun.sgSumR_succ
#print axioms SophieGermainBrun.sgSumR_eq_cast_sgSumQ
#print axioms SophieGermainBrun.isSG_2
#print axioms SophieGermainBrun.isSG_11
#print axioms SophieGermainBrun.not_sg_7
#print axioms SophieGermainBrun.not_sg_13
#print axioms SophieGermainBrun.two_mem_sgFinset
#print axioms SophieGermainBrun.sgCount_pos_of_ge_two
#print axioms SophieGermainBrun.noOddDivAux_eq_true_iff
#print axioms SophieGermainBrun.isPrimeFast_iff
#print axioms SophieGermainBrun.isSGFast_iff
#print axioms SophieGermainBrun.sgCountPow2Le_eq
#print axioms SophieGermainBrun.sgCountPow2Le_eq_sgCount
#print axioms SophieGermainBrun.mem_sgListFast
#print axioms SophieGermainBrun.sgFinset_eq_toFinset_sgListFast
#print axioms SophieGermainBrun.sgFinset_10
#print axioms SophieGermainBrun.sgCount_10
#print axioms SophieGermainBrun.sgFinset_100
#print axioms SophieGermainBrun.sgCount_100
#print axioms SophieGermainBrun.sgSumQ_100_enclosure
#print axioms SophieGermainBrun.sgCount_1000
#print axioms SophieGermainBrun.modPowAux_eq
#print axioms SophieGermainBrun.modPowFuel_eq
#print axioms SophieGermainBrun.lt_two_pow_log2_succ
#print axioms SophieGermainBrun.modPow_eq
#print axioms SophieGermainBrun.zmod_pow_eq_one_iff
#print axioms SophieGermainBrun.mem_of_prime_dvd_list_prod
#print axioms SophieGermainBrun.prime_of_pratt
#print axioms SophieGermainBrun.prime_21529
#print axioms SophieGermainBrun.prime_387721
#print axioms SophieGermainBrun.prime_99999999999821
#print axioms SophieGermainBrun.prime_199999999999643
#print axioms SophieGermainBrun.isSophieGermain_99999999999821
#print axioms SophieGermainBrun.checkNotSGWitness_sound
#print axioms SophieGermainBrun.checkGapList_sound
#print axioms SophieGermainBrun.largest_sg_le_10_pow_14

-- Exact 2^96 fixed-point floor/ceil enclosure & SC - SF = count - 1 law (FixedPoint.lean — 20)
#print axioms SophieGermainBrun.W_pos
#print axioms SophieGermainBrun.floorTerm_mul_le
#print axioms SophieGermainBrun.le_ceilTerm_mul
#print axioms SophieGermainBrun.floorTerm_le_inv_mul
#print axioms SophieGermainBrun.inv_mul_le_ceilTerm
#print axioms SophieGermainBrun.fixedPoint_enclosure
#print axioms SophieGermainBrun.sg_fixedPoint_enclosure
#print axioms SophieGermainBrun.ceilTerm_sub_floorTerm
#print axioms SophieGermainBrun.sg_dvd_W_iff
#print axioms SophieGermainBrun.sumCeil_eq_sumFloor_add_sg
#print axioms SophieGermainBrun.sumCeil_sub_sumFloor_sg
#print axioms SophieGermainBrun.enclosure_width_bound
#print axioms SophieGermainBrun.enclosure_width_nat_bound
#print axioms SophieGermainBrun.sumFloor_sgFinset_10
#print axioms SophieGermainBrun.sumCeil_sgFinset_10
#print axioms SophieGermainBrun.sumFloor_sgFinset_100
#print axioms SophieGermainBrun.sumCeil_sgFinset_100
#print axioms SophieGermainBrun.record14_diff_eq
#print axioms SophieGermainBrun.record14_decimal_enclosure
#print axioms SophieGermainBrun.record14_width_lt

-- Abel summation, FTC integrals, Shift-1 & Klyve/Platt-Trudgian tail bounds,
-- and parameterized 10^14 enclosures (TailBounds.lean — 36)
#print axioms SophieGermainBrun.sgTerm_nonneg
#print axioms SophieGermainBrun.sgSumR_eq_sum_range
#print axioms SophieGermainBrun.sgSumR_mono
#print axioms SophieGermainBrun.sgSumR_le_S21
#print axioms SophieGermainBrun.sg_summable_of_bounded
#print axioms SophieGermainBrun.S21_le_of_partial_bound
#print axioms SophieGermainBrun.sgSumR_sub_eq_sum
#print axioms SophieGermainBrun.abel_reciprocal_sum_identity
#print axioms SophieGermainBrun.abel_shifted_reciprocal_sum_identity
#print axioms SophieGermainBrun.sum_Ico_inv_sub_inv
#print axioms SophieGermainBrun.inv_sub_inv_succ_nonneg
#print axioms SophieGermainBrun.shift1_tail_le_of_pointwise_bound
#print axioms SophieGermainBrun.shift1_monotone_grid_step
#print axioms SophieGermainBrun.shift1_min_bound_sound
#print axioms SophieGermainBrun.shift1_min_le_direct
#print axioms SophieGermainBrun.integral_inv_sq
#print axioms SophieGermainBrun.integral_inv_mul_log_sq
#print axioms SophieGermainBrun.integral_klyve_segment
#print axioms SophieGermainBrun.klyve_segment_le_tail
#print axioms SophieGermainBrun.integral_two_sqrt_div_sq
#print axioms SophieGermainBrun.two_lt_log_eight
#print axioms SophieGermainBrun.div_log_mul_add_mono
#print axioms SophieGermainBrun.klyve_discrete_sum_le_integral
#print axioms SophieGermainBrun.abel_sum_le_integral_klyve
#print axioms SophieGermainBrun.direct_log_tail_bound
#print axioms SophieGermainBrun.sg_summable_of_sieve_bound
#print axioms SophieGermainBrun.sgBrun_le_of_direct_bound
#print axioms SophieGermainBrun.sgBrun_le_of_klyve_single_segment
#print axioms SophieGermainBrun.fin_sum_sub_telescope
#print axioms SophieGermainBrun.sgBrun_le_of_klyve_segments
#print axioms SophieGermainBrun.sgBrun_le_of_platt_trudgian_single_segment
#print axioms SophieGermainBrun.sophie_germain_enclosure_landed
#print axioms SophieGermainBrun.sophie_germain_enclosure_pt_nonshifted
#print axioms SophieGermainBrun.sophie_germain_enclosure_shift1
#print axioms SophieGermainBrun.sophie_germain_enclosure_pt
#print axioms SophieGermainBrun.gap_comparison_vs_wagstaff

-- Analytic tail lemmas: log series bounds, tangent majorant, Abel pieces, closed-form tail (TailAnalytic.lean — 37)
#print axioms SophieGermainBrun.sgCount_sub_le
#print axioms SophieGermainBrun.sgCount_zero
#print axioms SophieGermainBrun.logSer_cast
#print axioms SophieGermainBrun.abs_log_one_add_sub_logSer
#print axioms SophieGermainBrun.logLo_le_log
#print axioms SophieGermainBrun.log_le_logUp
#print axioms SophieGermainBrun.L2lo_le_log_two
#print axioms SophieGermainBrun.L3lo_le_log_three
#print axioms SophieGermainBrun.smoothLog_le_log
#print axioms SophieGermainBrun.eight_le_of_log
#print axioms SophieGermainBrun.FloQ_le_ptF
#print axioms SophieGermainBrun.Ahat_cast
#print axioms SophieGermainBrun.Khat_cast
#print axioms SophieGermainBrun.AhatR_eq
#print axioms SophieGermainBrun.uw_mono
#print axioms SophieGermainBrun.AhatR_anti
#print axioms SophieGermainBrun.hasDerivAt_phiB
#print axioms SophieGermainBrun.one_lt_of_log_ge
#print axioms SophieGermainBrun.phiB_le_tangent
#print axioms SophieGermainBrun.phiB_le_affine
#print axioms SophieGermainBrun.phiB_anti_B
#print axioms SophieGermainBrun.two_sqrt_le
#print axioms SophieGermainBrun.sum_inv_succ_le_log
#print axioms SophieGermainBrun.piece_abel_le
#print axioms SophieGermainBrun.integral_klyve_const
#print axioms SophieGermainBrun.klyve_log_nonneg
#print axioms SophieGermainBrun.rvTailCF_nonneg
#print axioms SophieGermainBrun.rvValid_point
#print axioms SophieGermainBrun.rvTail_sum_le
#print axioms SophieGermainBrun.sqrt_abel_le
#print axioms SophieGermainBrun.summable_and_le_of_eventual
#print axioms SophieGermainBrun.S21_sub_le_of_tail
#print axioms SophieGermainBrun.le_log_ceilExp
#print axioms SophieGermainBrun.ceilExp_mono
#print axioms SophieGermainBrun.ten_pow_ten_le_exp_24
#print axioms SophieGermainBrun.log_ceilExp_le
#print axioms SophieGermainBrun.expLo_le_exp

-- Soundness of the rational tail certificate checker (TailCertSound.lean — 22)
#print axioms SophieGermainBrun.le_cil
#print axioms SophieGermainBrun.one_le_of_smoothOK
#print axioms SophieGermainBrun.le_log_of_smooth
#print axioms SophieGermainBrun.tangentOK_spec
#print axioms SophieGermainBrun.pieceOK_spec
#print axioms SophieGermainBrun.Ap_cast
#print axioms SophieGermainBrun.Kp_cast
#print axioms SophieGermainBrun.cRV_nonneg
#print axioms SophieGermainBrun.tangent_count_le
#print axioms SophieGermainBrun.piece_count_le
#print axioms SophieGermainBrun.piece_sound
#print axioms SophieGermainBrun.checkPieces_sound
#print axioms SophieGermainBrun.klyve_ratio_le
#print axioms SophieGermainBrun.rvTailCF_le_Q
#print axioms SophieGermainBrun.rvTailOK_lo
#print axioms SophieGermainBrun.rvTailOK_head
#print axioms SophieGermainBrun.rvTailValid_of_ok
#print axioms SophieGermainBrun.firstOK_sound
#print axioms SophieGermainBrun.four_div_sqrt_le
#print axioms SophieGermainBrun.rvRegion_sound
#print axioms SophieGermainBrun.hRegion_sound
#print axioms SophieGermainBrun.S21_sub_le_of_cert

-- Kernel evaluation of the three tail certificates, `decide +kernel` (TailDecide.lean — 13)
#print axioms SophieGermainBrun.TailCert.regLanded_ok
#print axioms SophieGermainBrun.TailCert.regLanded_T
#print axioms SophieGermainBrun.TailCert.landed_value
#print axioms SophieGermainBrun.TailCert.shift_pieces_ok
#print axioms SophieGermainBrun.TailCert.shift_first
#print axioms SophieGermainBrun.TailCert.regShift_ok
#print axioms SophieGermainBrun.TailCert.regShift_T
#print axioms SophieGermainBrun.TailCert.shift_value
#print axioms SophieGermainBrun.TailCert.stack_pieces_ok
#print axioms SophieGermainBrun.TailCert.stack_first
#print axioms SophieGermainBrun.TailCert.regStack_ok
#print axioms SophieGermainBrun.TailCert.regStack_T
#print axioms SophieGermainBrun.TailCert.stack_value

-- End-to-end summability, tails and enclosures from the atomic hypotheses (TailBoundsEndToEnd.lean — 12)
#print axioms SophieGermainBrun.sgCount_X0_of_sums
#print axioms SophieGermainBrun.partial_sum_of_sums
#print axioms SophieGermainBrun.certOK_spec
#print axioms SophieGermainBrun.pieces_bound
#print axioms SophieGermainBrun.tail_of_value
#print axioms SophieGermainBrun.sgTerm_summable
#print axioms SophieGermainBrun.tail_landed
#print axioms SophieGermainBrun.tail_shift1
#print axioms SophieGermainBrun.tail_stacked
#print axioms SophieGermainBrun.sophie_germain_enclosure_landed_e2e
#print axioms SophieGermainBrun.sophie_germain_enclosure_shift1_e2e
#print axioms SophieGermainBrun.sophie_germain_enclosure_stacked_e2e

-- The nine compared Palomar statements (Compared.lean — 9)
#print axioms SophieGermainBrunChallenge.fixed_point_enclosure
#print axioms SophieGermainBrunChallenge.partial_sum_10_14
#print axioms SophieGermainBrunChallenge.summable_sgTerm
#print axioms SophieGermainBrunChallenge.tail_landed
#print axioms SophieGermainBrunChallenge.tail_shift1
#print axioms SophieGermainBrunChallenge.tail_stacked
#print axioms SophieGermainBrunChallenge.enclosure_landed
#print axioms SophieGermainBrunChallenge.enclosure_shift1
#print axioms SophieGermainBrunChallenge.enclosure_stacked
