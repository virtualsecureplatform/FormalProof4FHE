/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

import FormalProof4FHE.LWE.Estimator.IntervalSoundness
import FormalProof4FHE.LWE.Estimator.SpecialFunctionsSoundness
import FormalProof4FHE.LWE.Estimator.ParametersTheory
import FormalProof4FHE.LWE.Estimator.ReductionTheory
import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
import FormalProof4FHE.LWE.Estimator.PrimalHybridTheory
import FormalProof4FHE.LWE.Estimator.DualTheory
import FormalProof4FHE.LWE.Estimator.DualProvableTheory
import FormalProof4FHE.LWE.Estimator.CodedBKWTheory
import FormalProof4FHE.LWE.Estimator.AroraGBTheory
import FormalProof4FHE.LWE.Estimator.GuessTheory
import FormalProof4FHE.LWE.Estimator.ProbTheory
import FormalProof4FHE.LWE.Estimator.SimulatorTheory
import FormalProof4FHE.LWE.Estimator.TwoStepTheory
import FormalProof4FHE.LWE.Estimator.LWRTheory
import FormalProof4FHE.LWE.Estimator.NTRUTheory
import FormalProof4FHE.LWE.Estimator.SISTheory
import FormalProof4FHE.LWE.Estimator.LPNTheory
import FormalProof4FHE.LWE.Estimator.LPNReductionsTheory

-- 1. Core interval arithmetic & special functions
#print axioms FormalProof4FHE.LWE.Estimator.Interval.floorDyadic_le
#print axioms FormalProof4FHE.LWE.Estimator.Interval.le_ceilDyadic
#print axioms FormalProof4FHE.LWE.Estimator.Interval.sqrtRat_contains
#print axioms FormalProof4FHE.LWE.Estimator.Interval.pi_contains
#print axioms FormalProof4FHE.LWE.Estimator.Interval.ln2_contains
#print axioms FormalProof4FHE.LWE.Estimator.Interval.eConst_contains
#print axioms FormalProof4FHE.LWE.Estimator.Interval.expSmallRat_contains
#print axioms FormalProof4FHE.LWE.Estimator.Interval.expRat_contains
#print axioms FormalProof4FHE.LWE.Estimator.Interval.logUnitRat_contains
#print axioms FormalProof4FHE.LWE.Estimator.Interval.logRat_contains
#print axioms FormalProof4FHE.LWE.Estimator.powNatNonneg_contains
#print axioms FormalProof4FHE.LWE.Estimator.rpow_contains
#print axioms FormalProof4FHE.LWE.Estimator.tanhNonneg_contains
#print axioms FormalProof4FHE.LWE.Estimator.cothPos_contains
#print axioms FormalProof4FHE.LWE.Estimator.erf_contains
#print axioms FormalProof4FHE.LWE.Estimator.logGammaHalfPlusOne_contains
#print axioms FormalProof4FHE.LWE.Estimator.ballLogVol_contains
#print axioms FormalProof4FHE.LWE.Estimator.logGH_contains
#print axioms FormalProof4FHE.LWE.Estimator.betaTailNormFactor_contains
#print axioms FormalProof4FHE.LWE.Estimator.betaUpperTailFast_contains

-- 2. Parameters & all 10 reduction cost models
#print axioms FormalProof4FHE.LWE.Estimator.normal_form_identity
#print axioms FormalProof4FHE.LWE.Estimator.secret_error_swap_identity
#print axioms FormalProof4FHE.LWE.Estimator.amplify_linear_combination
#print axioms FormalProof4FHE.LWE.Estimator.sparse_pm1_variance_scale
#print axioms FormalProof4FHE.LWE.Estimator.varianceInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.stddevInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.xiInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.logDeltaInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.deltaInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.gsa_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.gsa_self_duality
#print axioms FormalProof4FHE.LWE.Estimator.log2Add_contains
#print axioms FormalProof4FHE.LWE.Estimator.log2LLL_contains
#print axioms FormalProof4FHE.LWE.Estimator.d4fInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.log2ProgressiveC_contains
#print axioms FormalProof4FHE.LWE.Estimator.log2CheNgu12_contains
#print axioms FormalProof4FHE.LWE.Estimator.log2CostReal_mono_d_sieve
#print axioms FormalProof4FHE.LWE.Estimator.log2Cost_coreSVP_contains
#print axioms FormalProof4FHE.LWE.Estimator.log2Cost_contains

-- 3. Primal uSVP (unconditional 9-model soundness)
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.usvp_iff_quad_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.quad_neg_of_disc_neg
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.quad_nonneg_imp_ge_small_root
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.noDSucceeds_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifiedDLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.usvpLhs_contains
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.usvpQuadCoeffs_contains
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.precompute_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBound_coreSVP_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBound_sieve_sound

-- 4. Primal Hybrid / BDD (unconditional 9-model soundness)
#print axioms FormalProof4FHE.LWE.Estimator.baiGalbraith_embedding_membership
#print axioms FormalProof4FHE.LWE.Estimator.baiGalbraith_embedding_det
#print axioms FormalProof4FHE.LWE.Estimator.baiGalbraith_homog_det
#print axioms FormalProof4FHE.LWE.Estimator.primal_hybrid_split_correct
#print axioms FormalProof4FHE.LWE.Estimator.babai_round_exact
#print axioms FormalProof4FHE.LWE.Estimator.gsa_tail_logNorm_sum
#print axioms FormalProof4FHE.LWE.Estimator.bdd_iff_quad_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.bddQuadCoeffs_contains
#print axioms FormalProof4FHE.LWE.Estimator.bddNoDSucceeds_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDLowerBound_sieve_sound

-- 5. Dual & Dual Hybrid / MATZOV (AM-GM + unconditional 9-model soundness)
#print axioms FormalProof4FHE.LWE.Estimator.dual_inner_product_elim
#print axioms FormalProof4FHE.LWE.Estimator.matzov_dual_split_identity
#print axioms FormalProof4FHE.LWE.Estimator.dual_amgm_lower_bound
#print axioms FormalProof4FHE.LWE.Estimator.dualLogSigmaMin_contains
#print axioms FormalProof4FHE.LWE.Estimator.dual_samples_exp_lower_bound
#print axioms FormalProof4FHE.LWE.Estimator.dualMinLog2Samples_le
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBound_sieve_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBound_sieve_sound

-- 6. Coded-BKW, Arora-GB, Guess, and Prob
#print axioms FormalProof4FHE.LWE.Estimator.plain_bkw_step_correct
#print axioms FormalProof4FHE.LWE.Estimator.coded_bkw_step_correct
#print axioms FormalProof4FHE.LWE.Estimator.coded_bkw_total_variance
#print axioms FormalProof4FHE.LWE.Estimator.bkw_table_cost_lower_bound
#print axioms FormalProof4FHE.LWE.Estimator.CodedBKW.certifyLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.arora_ge_polynomial_vanishes
#print axioms FormalProof4FHE.LWE.Estimator.arora_secret_polynomial_vanishes
#print axioms FormalProof4FHE.LWE.Estimator.mulOneMinusPow_exact
#print axioms FormalProof4FHE.LWE.Estimator.degreeOfRegularity_eq_some
#print axioms FormalProof4FHE.LWE.Estimator.degreeOfRegularity_eq_none
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.certifyBoundedLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.exhaustive_search_correct
#print axioms FormalProof4FHE.LWE.Estimator.mitm_split_collision
#print axioms FormalProof4FHE.LWE.Estimator.exactSupportLog2_contains
#print axioms FormalProof4FHE.LWE.Estimator.Guess.certifySupportLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.Guess.certifyDistinguishLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.choose_eq_natChoose
#print axioms FormalProof4FHE.LWE.Estimator.dropProb_sum_eq_one
#print axioms FormalProof4FHE.LWE.Estimator.amplify_computational_sound
#print axioms FormalProof4FHE.LWE.Estimator.dual_gaussian_fourier_bias
#print axioms FormalProof4FHE.LWE.Estimator.bkwAccumulatedVar_eq
#print axioms FormalProof4FHE.LWE.Estimator.invOneMinusPow_exact

-- 7. BKZ Simulators (GSA, ZGSA, CN11)
#print axioms FormalProof4FHE.LWE.Estimator.gsaProfileReal_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.gsaProfile_contains
#print axioms FormalProof4FHE.LWE.Estimator.zgsaSlope_contains
#print axioms FormalProof4FHE.LWE.Estimator.zgsa_pair_sum_eq
#print axioms FormalProof4FHE.LWE.Estimator.zgsa_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.cn11_zero_mean_offsets_sum
#print axioms FormalProof4FHE.LWE.Estimator.cn11_tour_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.cn11_multi_tour_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.cn11_block_gh_contains
#print axioms FormalProof4FHE.LWE.Estimator.dualReflectReal_involutive
#print axioms FormalProof4FHE.LWE.Estimator.dualReflectReal_sum

-- 8. RLWE/MLWE Negacyclic Rotations & Enhanced Hybrid Decoding (Hou–Jiang ePrint 2026/366)
#print axioms FormalProof4FHE.LWE.Estimator.negacyclicShift_mul_right
#print axioms FormalProof4FHE.LWE.Estimator.negacyclic_rotation_mlwe_identity
#print axioms FormalProof4FHE.LWE.Estimator.negacyclicShift_norm_sq_eq
#print axioms FormalProof4FHE.LWE.Estimator.negacyclicShift_hamming_weight_eq
#print axioms FormalProof4FHE.LWE.Estimator.one_sub_pow_le_mul
#print axioms FormalProof4FHE.LWE.Estimator.enhanced_hybrid_linear_speedup_bound
#print axioms FormalProof4FHE.LWE.Estimator.ring_rotation_prob_amplification
#print axioms FormalProof4FHE.LWE.Estimator.ringAmplifyProb_contains
#print axioms FormalProof4FHE.LWE.Estimator.hypergeom_ratio_decreasing
#print axioms FormalProof4FHE.LWE.Estimator.drop_and_solve_residual_identity

-- 9. Ducas–Pulles Dual-Sieve Score Correction & Provable Dual Attacks (2023/302, 2023/1850, 2023/1508, 2025/859)
#print axioms FormalProof4FHE.LWE.Estimator.besselXi_alternating_bounds
#print axioms FormalProof4FHE.LWE.Estimator.besselXiInterval_contains_of_le_one
#print axioms FormalProof4FHE.LWE.Estimator.besselXiInterval_contains_small
#print axioms FormalProof4FHE.LWE.Estimator.dp23_positive_score_regime
#print axioms FormalProof4FHE.LWE.Estimator.pouly_shen_separation_margin
#print axioms FormalProof4FHE.LWE.Estimator.pouly_shen_hoeffding_union_bound
#print axioms FormalProof4FHE.LWE.Estimator.qu_xu_modswitch_congruence_equiv
#print axioms FormalProof4FHE.LWE.Estimator.qu_xu_crt_unique_recovery
#print axioms FormalProof4FHE.LWE.Estimator.thetaZInterval_lo_le
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualLowerBound_sound

-- 10. LWR-to-LWE Security Reductions (crypto-notes/000062-lwr-from-lwe)
#print axioms FormalProof4FHE.LWE.Estimator.lwr_tiling_round
#print axioms FormalProof4FHE.LWE.Estimator.lwr_tiling_bijective
#print axioms FormalProof4FHE.LWE.Estimator.lwr_row_repair_identity
#print axioms FormalProof4FHE.LWE.Estimator.lwr_row_repair_rounds_to_w
#print axioms FormalProof4FHE.LWE.Estimator.lwr_noise_then_rounding_rounds_to_w
#print axioms FormalProof4FHE.LWE.Estimator.roundingErrorDist_variance
#print axioms FormalProof4FHE.LWE.Estimator.stripFactor_two_pow
#print axioms FormalProof4FHE.LWE.Estimator.eulerPhi_two_pow
#print axioms FormalProof4FHE.LWE.Estimator.nonUnitFraction_two_pow
#print axioms FormalProof4FHE.LWE.Estimator.isPrimePower_two_pow
#print axioms FormalProof4FHE.LWE.Estimator.lwr_security_transfer_linear
#print axioms FormalProof4FHE.LWE.Estimator.lwr_security_transfer_sqrt
#print axioms FormalProof4FHE.LWE.Estimator.lwr_converse_search_bits
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBits_sound_linear
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBits_sound_sqrt
#print axioms FormalProof4FHE.LWE.Estimator.mlwr_ring_row_repair_identity
#print axioms FormalProof4FHE.LWE.Estimator.mlwr_ring_row_repair_rounds_to_w
#print axioms FormalProof4FHE.LWE.Estimator.eulerPhi_eq_natTotient
#print axioms FormalProof4FHE.LWE.Estimator.peakInverseMass_centeredBinomial_eq
#print axioms FormalProof4FHE.LWE.Estimator.binomial_tail_geometric_bound

-- 11. Provable Tightenings (Exact log2Add LWR, Ogilvie 2026/279, Min-Entropy, May21 Rep-0)
#print axioms FormalProof4FHE.LWE.Estimator.rpow_two_neg_add_eq
#print axioms FormalProof4FHE.LWE.Estimator.lwr_security_transfer_linear_tight
#print axioms FormalProof4FHE.LWE.Estimator.lwr_security_transfer_sqrt_tight
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_uniform_sound
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_centeredBinomial_sound
#print axioms FormalProof4FHE.LWE.Estimator.unbalanced_mitm_balance
#print axioms FormalProof4FHE.LWE.Estimator.isometric_dual_lwe_identity
#print axioms FormalProof4FHE.LWE.Estimator.rot_dual_hit_prob_exp_lower
#print axioms FormalProof4FHE.LWE.Estimator.may21_rep0_decomposition_valid
#print axioms FormalProof4FHE.LWE.Estimator.may21_rep0_multinomial_identity
#print axioms FormalProof4FHE.LWE.Estimator.may21_rep0_count_pos

-- 12. Four-Paper Tightenings (Xia et al. 2024/067, Li–Wang–Wang 2026/2166, May21 Rep-1, Hhan et al. 2022/1473)
#print axioms FormalProof4FHE.LWE.Estimator.two_step_beats_bkz_only_gap
#print axioms FormalProof4FHE.LWE.Estimator.two_step_lower_bound_sound
#print axioms FormalProof4FHE.LWE.Estimator.two_step_prob_partition_sum
#print axioms FormalProof4FHE.LWE.Estimator.two_step_rhf_monotone
#print axioms FormalProof4FHE.LWE.Estimator.matzov_fft_phase_decomp
#print axioms FormalProof4FHE.LWE.Estimator.matzov_fft_second_moment_bound
#print axioms FormalProof4FHE.LWE.Estimator.matzov_fft_coset_ratio_mono
#print axioms FormalProof4FHE.LWE.Estimator.matzov_fft_threshold_separation
#print axioms FormalProof4FHE.LWE.Estimator.may21_rep1_projection_consistency
#print axioms FormalProof4FHE.LWE.Estimator.may21_rep1_depth4_sum
#print axioms FormalProof4FHE.LWE.Estimator.upper_tri_proj_commutes
#print axioms FormalProof4FHE.LWE.Estimator.primal_meet_lwe_rep_count_pos
#print axioms FormalProof4FHE.LWE.Estimator.primal_meet_lwe_level_recursion

-- 13. Option C Tightenings (2025/1904 Module-BKZ, 2026/1060 FHE Dual, 2026/1326 LaMS, 2026/1400 MS-LSC, Kernel Certs)
#print axioms FormalProof4FHE.LWE.Estimator.mbkz_discriminant_gap_pow2_zero
#print axioms FormalProof4FHE.LWE.Estimator.mbkz_discriminant_gap_odd_prime_neg
#print axioms FormalProof4FHE.LWE.Estimator.mbkz_unital_ideal_index_nonpos
#print axioms FormalProof4FHE.LWE.Estimator.mbkz_skewness_amgm_nonpos
#print axioms FormalProof4FHE.LWE.Estimator.two_step_lb_cert_sound
#print axioms FormalProof4FHE.LWE.Estimator.blllw_dual_lwe_reduction
#print axioms FormalProof4FHE.LWE.Estimator.blllw_simple_decoder_sample_bound
#print axioms FormalProof4FHE.LWE.Estimator.ms_lsc_phase_decomposition
#print axioms FormalProof4FHE.LWE.Estimator.ms_lsc_zero_mean_uncorrelated
#print axioms FormalProof4FHE.LWE.Estimator.lams_padic_layer_identity
#print axioms FormalProof4FHE.LWE.Estimator.lams_padic_reconstruction_unique
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTLowerBound_sound

-- 14. PnJBKZ Simulator & Jump-Amortized Cost Theorems (Xia et al. ePrint 2022/1343)
#print axioms FormalProof4FHE.LWE.Estimator.pnjBkzBlockEnd_bounds
#print axioms FormalProof4FHE.LWE.Estimator.pnjBkzBlockDim_bounds
#print axioms FormalProof4FHE.LWE.Estimator.pnjBkzBlock_jump_one_eq_cn11
#print axioms FormalProof4FHE.LWE.Estimator.pnjBkz_progressive_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.pnjBkz_pump_count_jump_one
#print axioms FormalProof4FHE.LWE.Estimator.pnjBkz_pump_count_cover
#print axioms FormalProof4FHE.LWE.Estimator.pnjBkz_pump_count_antitone
#print axioms FormalProof4FHE.LWE.Estimator.pnjBkz_tour_cost_le_bkz
#print axioms FormalProof4FHE.LWE.Estimator.d4f_slope_bound_pos_and_monotone
#print axioms FormalProof4FHE.LWE.Estimator.d4fSlopeBoundInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.www23_thm1_lwe_d4f_optimistic
#print axioms FormalProof4FHE.LWE.Estimator.www23_thm1_conservative_le_optimistic

-- 15. PSSearch (2022/1343 Thm. 1 & Rule 1), Quantum Grover Dual, and Dual Prefix-Mean Identity
#print axioms FormalProof4FHE.LWE.Estimator.pssearch_finite_budget_length_bound
#print axioms FormalProof4FHE.LWE.Estimator.pssearch_pareto_dominance_sound
#print axioms FormalProof4FHE.LWE.Estimator.quantum_grover_dual_speedup_le
#print axioms FormalProof4FHE.LWE.Estimator.quantum_ms_lsc_total_le_classical
#print axioms FormalProof4FHE.LWE.Estimator.gsa_dual_prefix_mean_identity

-- 16. Globally Unbounded Fast Kernel Certificates (∀ β ≥ 40, ∀ svpDim ≥ 2) & DDGR20 Hints
#print axioms FormalProof4FHE.LWE.Estimator.logDeltaBlockInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.log2CostReal_ge_linearSlope
#print axioms FormalProof4FHE.LWE.Estimator.log2CostReal_ge_of_ge_betaCutoff
#print axioms FormalProof4FHE.LWE.Estimator.log2CostReal_mono_d_of_linearSlope
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.noDSucceedsBlock_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBoundUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_perfect_hint_dim_reduction
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_modular_hint_det_increase
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_approx_hint_variance_shrink
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBoundUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBoundUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddGhOffsetTable_contains
#print axioms FormalProof4FHE.LWE.Estimator.bddGhRangeHull_contains
#print axioms FormalProof4FHE.LWE.Estimator.bddNoDSucceedsBlock_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddCheckRect_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDLowerBoundUnbounded_sound

-- 17. RLWE/MLWE Tightening (2022/1661 Wu-Xu, 2026/279+366 Isometric Rot, 2026/1805 Galois, 2016/127 Subfield, Two-Step EGV)
#print axioms FormalProof4FHE.LWE.Estimator.wuxu22_rot_dual_norm_invariant
#print axioms FormalProof4FHE.LWE.Estimator.wuxu22_rot_dual_vector_count_gain
#print axioms FormalProof4FHE.LWE.Estimator.isometric_rot_amortized_cost_le
#print axioms FormalProof4FHE.LWE.Estimator.galois_module_rank_reduction_lt
#print axioms FormalProof4FHE.LWE.Estimator.galois_module_ramified_loss_bound
#print axioms FormalProof4FHE.LWE.Estimator.abd16_subfield_dim_strict_lt
#print axioms FormalProof4FHE.LWE.Estimator.abd16_subfield_recovery_threshold
#print axioms FormalProof4FHE.LWE.Estimator.two_step_egv_rot_prob_ge
#print axioms FormalProof4FHE.LWE.Estimator.two_step_egv_amortized_bkz_le

-- 18. RAM-Bounded Optimizers, Block-Sparse Secrets, Universal DDGR20 Hints, GJMS17 Sieving, Quantum/LWR Tight
#print axioms FormalProof4FHE.LWE.Estimator.ramBoundedModel_mem_fits
#print axioms FormalProof4FHE.LWE.Estimator.block_binary_card_le_sparse_binary
#print axioms FormalProof4FHE.LWE.Estimator.block_binary_card_lt_sparse_binary
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_hints_primal_dual_volume_duality
#print axioms FormalProof4FHE.LWE.Estimator.gjms17_sieve_ratio_at_one
#print axioms FormalProof4FHE.LWE.Estimator.gjms17_sieve_ratio_ge_four_thirds
#print axioms FormalProof4FHE.LWE.Estimator.qtwo_step_egv_grover_le_classical
#print axioms FormalProof4FHE.LWE.Estimator.lwr_tight_security_monotone
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTLowerBoundUnbounded_sound

-- 19. 2024–2026 Paper-Backed Tightenings (LMSS23/2026-2848 Block Hints, CRYPTO'26 Q3Sieve + ChaLoy21_d4f,
--     2025/1002 Cool+Cruel, 2025/586 Restricted-SVP, 2026/3208 Smooth-Degree Quantum RLWE)
#print axioms FormalProof4FHE.LWE.Estimator.block_binary_sum_elimination
#print axioms FormalProof4FHE.LWE.Estimator.q3sieve_beats_hk3sieve_and_prev_q3
#print axioms FormalProof4FHE.LWE.Estimator.chaloy21_d4f_beats_chaloy21_asymptotic
#print axioms FormalProof4FHE.LWE.Estimator.cool_cruel_zshape_residual_identity
#print axioms FormalProof4FHE.LWE.Estimator.restricted_svp_optimal_rescaling_eq
#print axioms FormalProof4FHE.LWE.Estimator.restricted_svp_linf_prob_bounds
#print axioms FormalProof4FHE.LWE.Estimator.kim26_smooth_qrlwe_threshold_log2
#print axioms FormalProof4FHE.LWE.Estimator.kim26_smooth_qrlwe_success_prob_gt

-- 20. Batch-CVP Randomized Slicer (2023/1892, 2025/1910), Quantum Enumeration in Limited Depth (2018/546, 2023/1423),
--     Covariance-Based Dual (2026/1048), Kikuchi Sparse-Matrix LWE (2026/1550), Multi-Target & LWR Rounding
#print axioms FormalProof4FHE.LWE.Estimator.slicer_hybrid_entropy_gain_eq
#print axioms FormalProof4FHE.LWE.Estimator.multi_target_amortized_cost_le
#print axioms FormalProof4FHE.LWE.Estimator.qenum_depth_tradeoff_ge_sqrt
#print axioms FormalProof4FHE.LWE.Estimator.qenum_beats_classical_ablr21_unlimited
#print axioms FormalProof4FHE.LWE.Estimator.cov_dual_variance_ge_indep
#print axioms FormalProof4FHE.LWE.Estimator.cov_dual_snr_ceiling
#print axioms FormalProof4FHE.LWE.Estimator.kikuchi_sparse_lwe_sample_time_tradeoff
#print axioms FormalProof4FHE.LWE.Estimator.lwr_uniform_rounding_variance_lt

-- 21. Probabilistic χ² uSVP (2020/1308), HKL18 4-Tuple + AGPS20 Quantum Gates (2019/1161),
--     NTRU Fatigue DSD-PT (2021/999), CFR26 Algebraic LWE (arXiv:2608.29977), Quantum BKW, & Tight Block Bounds
#print axioms FormalProof4FHE.LWE.Estimator.d4fBlockUpper_ge_d4fReal
#print axioms FormalProof4FHE.LWE.Estimator.log2CostBlockLower_sound
#print axioms FormalProof4FHE.LWE.Estimator.log2CostBlockLowerWith_sound
#print axioms FormalProof4FHE.LWE.Estimator.hk4sieve_mem_lt_hk3sieve_and_agps20_order
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.prob_usvp_expected_cost_ge_base
#print axioms FormalProof4FHE.LWE.Estimator.ntru_fatigue_point_pos_and_mono
#print axioms FormalProof4FHE.LWE.Estimator.cfr26_algebraic_complexity_le_power
#print axioms FormalProof4FHE.LWE.Estimator.cfr26_success_prob_bounds
#print axioms FormalProof4FHE.LWE.Estimator.qbkw_grover_test_speedup_le

-- 22. Provable SVP GDD26 (2026/2690), Streamed BGJ15 (2024/739), Projected Batched Babai (2025/1990),
--     Kirchner-Fouque Lazy-MS BKW (2015/552), Group-Rep Ideal-BDD (2026/2042), & KCov-RLWE Gram Collapse (2026/2638)
#print axioms FormalProof4FHE.LWE.Estimator.gdd26_breaks_half_exponent_barrier
#print axioms FormalProof4FHE.LWE.Estimator.bgj15_stream_zero_ram_penalty
#print axioms FormalProof4FHE.LWE.Estimator.pv25_projected_babai_residual_identity
#print axioms FormalProof4FHE.LWE.Estimator.pv25_projected_babai_cost_le_full
#print axioms FormalProof4FHE.LWE.Estimator.kf15_lazy_ms_table_reduction
#print axioms FormalProof4FHE.LWE.Estimator.kf15_quantization_bias_bound
#print axioms FormalProof4FHE.LWE.Estimator.qx26_ideal_rep_bdd_rank_and_radius
#print axioms FormalProof4FHE.LWE.Estimator.bka26_kcov_rlwe_gram_determinant_collapse

-- 23. Split-Sieve (2026/3399), Projected Dual-Enum (2020/515), G6K (2019/089), Li-Nguyen (2020/1237),
--     Wagner-SIS∞ (2025/575), Module Poly-Space Enum (2025/480), & Finite-Sample Unbounded Dual Bounds
#print axioms FormalProof4FHE.LWE.Estimator.ramakrishna26_split_sieve_radius_and_nonexhaustion
#print axioms FormalProof4FHE.LWE.Estimator.ramakrishna26_range_bucket_survival_bounds
#print axioms FormalProof4FHE.LWE.Estimator.ejk20_projected_dual_lwe_identity
#print axioms FormalProof4FHE.LWE.Estimator.ejk20_sieving_pool_reduces_bkz_calls
#print axioms FormalProof4FHE.LWE.Estimator.g6k_beats_matzov_single_pump
#print axioms FormalProof4FHE.LWE.Estimator.li_nguyen20_head_exponent_lt_hps11
#print axioms FormalProof4FHE.LWE.Estimator.del25_wagner_sis_norm_balance
#print axioms FormalProof4FHE.LWE.Estimator.kls25_module_enum_beats_general_cvp
#print axioms FormalProof4FHE.LWE.Estimator.convex_amgm_bounded_min

-- 24. Too Many Hints LLL Break (2023/777), Provable Slide-RLB (2025/244), Self-Dual BKZ (2015/1123),
--     Arbitrary-Secret Pruned Hybrid Dual (2021/152), Direct LWR sinc Fourier Bias, & Tightened Dual Sample Bound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.mn23_modq_elimination_identity
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.mn23_modq_hints_boost_sample_ratio
#print axioms FormalProof4FHE.LWE.Estimator.li25_slide_rlb_beats_alsd21
#print axioms FormalProof4FHE.LWE.Estimator.mw16_sdbkz_rhf_lt_minkowski
#print axioms FormalProof4FHE.LWE.Estimator.bllwz21_pruned_guess_repetition_boost
#print axioms FormalProof4FHE.LWE.Estimator.lwr_uniform_sinc_fourier_bias_le_gaussian
#print axioms FormalProof4FHE.LWE.Estimator.dual_samples_exp_lower_bound_factor

-- 25. BCSS23 Reusable Quantum Walks (arXiv:2205.14023), KM21 LSH-MITM (2021/1255),
--     BLLW22 Hybrid Dual + Meet-LWE (2022/1330), & KL21 LSF 2-Sieve Space-Time Duality (2021/785)
#print axioms FormalProof4FHE.LWE.Estimator.bcss23_beats_chaloy21
#print axioms FormalProof4FHE.LWE.Estimator.kl21_lsf_2sieve_duality_and_bounds
#print axioms FormalProof4FHE.LWE.Estimator.km21_lsh_rep1_count_ge_rep0
#print axioms FormalProof4FHE.LWE.Estimator.km21_lsh_nonwrap_prob_bounds
#print axioms FormalProof4FHE.LWE.Estimator.bllw22_dual_meet_lwe_reduction_identity
#print axioms FormalProof4FHE.LWE.Estimator.bllw22_baby_step_giant_step_error_cover

-- 26. Refined Fixed-Norm Beta & MLWE Primal (2025/2195), Exact Multinomial Key Enumeration (2023/139),
--     Massey Guessing-Entropy Bound, Quantum Augmented Dual (2022/656), Projected Provable Dual (2026/2117),
--     & Sieve-Pool-Amortized Unbounded Dual Certificates
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.dpt25_beta_fixed_norm_monotone
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.dpt25_multi_vector_mlwe_survival_ge
#print axioms FormalProof4FHE.LWE.Estimator.bm23_quantum_enum_le_sqrt_classical
#print axioms FormalProof4FHE.LWE.Estimator.bm23_descending_enum_le_uniform
#print axioms FormalProof4FHE.LWE.Estimator.massey_guessing_entropy_lower_bound
#print axioms FormalProof4FHE.LWE.Estimator.as22_qaug_dual_beats_classical_dist
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBoundAmortizedUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBoundAmortizedUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.qtwx26_improved_banaszczyk_ratio
#print axioms FormalProof4FHE.LWE.Estimator.qtwx26_projected_dual_inner_product

-- Wave 9: CMST25 Coding-Theoretic Dual (`2022/1750`), Bounded-QRAM Quantum Sieving (`2410.15565`),
-- and Dynamic Module-BKZ Simulator (`2025/2195` §4 Alg. 7)
#print axioms FormalProof4FHE.LWE.Estimator.cmst25_coding_dual_lwe_identity
#print axioms FormalProof4FHE.LWE.Estimator.cmst25_lsc_beats_modulus_switching_distortion
#print axioms FormalProof4FHE.LWE.Estimator.chkls24_bounded_qram_search_interpolation
#print axioms FormalProof4FHE.LWE.Estimator.chkls24_t5_endpoints_and_qram_free_circuit
#print axioms FormalProof4FHE.LWE.Estimator.dpt25_mbkz_tail_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.dpt25_mbkz_reduces_to_cn11_at_d1

-- Wave 10: BSW18 Head Concavity (`2018/856`), Jaq24 3D/2D Mesh & Duc22 BDGL Overheads (`2024/080`, `2022/922`),
-- Wang24 Provable PnJBKZ Dynamical System (`2024/713`), & Certified 2-Sieve Radius `ρ ≥ √(4/3)`
#print axioms FormalProof4FHE.LWE.Estimator.jaq24_3d_free_memory_and_2d_beats_naive
#print axioms FormalProof4FHE.LWE.Estimator.duc22_overhead_brackets_matzov_and_g6k
#print axioms FormalProof4FHE.LWE.Estimator.bsw18_local_block_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.bsw18_head_concavity_min_drop_lt_gh
#print axioms FormalProof4FHE.LWE.Estimator.wang24_pnjbkz_spectral_gap_and_hf_monotone
#print axioms FormalProof4FHE.LWE.Estimator.wang24_pnjbkz_pump_budget_tradeoff
#print axioms FormalProof4FHE.LWE.Estimator.sqrt_four_thirds_ge_11547

-- Wave 11: CL23 Classical & Quantum 3/4-Tuple Sieves (`2023/200`), Inequality & Decryption-Failure
-- Hints (`DGHK22` + `HMSPR23` `2023/098` + `2019/043`), Tight-d Cost-Aware Unbounded `PrimalBDD`
-- Certificates, & GvVW17 Amplitude-Amplified Quantum/Binary-Error Hybrid (`2017/221`)
#print axioms FormalProof4FHE.LWE.Estimator.cl23_classical_tuple_sieve_pareto_dominance
#print axioms FormalProof4FHE.LWE.Estimator.cl23_quantum_4sieve_ram_tradeoff
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ineq_hint_half_normal_variance_contraction
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.hmspr23_fault_correctness_prob_bounds
#print axioms FormalProof4FHE.LWE.Estimator.bddTightDMinBlock_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddCheckRectCost_sound
#print axioms FormalProof4FHE.LWE.Estimator.gvvw17_qsearch_optimal_loops_bound
#print axioms FormalProof4FHE.LWE.Estimator.gvvw17_qsearch_beats_uniform_grover

-- Wave 12: SubSieve GPU DualHash Lift & Progressive-BKZ Geometric Sum (`2021/141`),
-- Bernstein 1-of-T Multi-Ciphertext & Laarhoven–Walter Multi-Target CVPP Dual (`2022/1580`, `2021/557`),
-- Steiner EUROCRYPT 2024 Generic-Coordinates Algebraic LWE (`2402.07852`),
-- & Quantum Globally Unbounded 7-Attack Certificates (`CodedBKW` + Grover Split-Secret Dual Hybrid)
#print axioms FormalProof4FHE.LWE.Estimator.subsieve_d4f_beats_standard_d4f
#print axioms FormalProof4FHE.LWE.Estimator.progressive_bkz_geometric_sum_bounds
#print axioms FormalProof4FHE.LWE.Estimator.bernstein22_one_of_t_amplification
#print axioms FormalProof4FHE.LWE.Estimator.chernoff_chi2_lower_tail_contraction
#print axioms FormalProof4FHE.LWE.Estimator.lw21_multitarget_dual_cost_advantage
#print axioms FormalProof4FHE.LWE.Estimator.steiner24_squarefree_le_total_monomials
#print axioms FormalProof4FHE.LWE.Estimator.steiner24_macaulay_solving_degree_exchange
#print axioms FormalProof4FHE.LWE.Estimator.CodedBKW.certifyQuantumLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.quantum_grover_split_entropy_halving

-- Wave 13: Memory-Efficient Small-Secret MITM (`EM23` `2023/243`) & Dissection-BKW (`EHKMS18` `2018/569`),
-- Geometric Löwner-John & Combined-Ellipsoid Hints (`DGHK23` `2022/1345` + `CJC25`),
-- Cyclotomic Twisted-PHS Ideal-SVP (`PHS19` `2019/215` + `BR20` `2020/1081` + `BLNR22` `2021/1384`),
-- & Decisional Bit-Security / Le Cam–Hellinger Tightening (`MW18` `2018/077` + `MSW24` `2024/1506`)
#print axioms FormalProof4FHE.LWE.Estimator.em23_nested_beats_vv_and_rep
#print axioms FormalProof4FHE.LWE.Estimator.ehkms18_dissection_bkw_tradeoff
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.dghk23_lowner_john_halfspace_contraction
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.dghk23_combined_ellipsoid_fusion_threshold
#print axioms FormalProof4FHE.LWE.Estimator.br20_twisted_phs_product_formula_norm_balance
#print axioms FormalProof4FHE.LWE.Estimator.phs19_tradeoff_monotone_in_omega
#print axioms FormalProof4FHE.LWE.Estimator.mw18_aborting_adv_ge_nonaborting
#print axioms FormalProof4FHE.LWE.Estimator.msw24_bergstrom_le_cam_upper_bound
#print axioms FormalProof4FHE.LWE.Estimator.msw24_le_cam_hellinger_sd_bounds

-- Wave 14: Depth-Limited Quantum Sieving (`MAXDEPTH` + Zalka Parallel Grover, `2019/1161` + `2024/712`),
-- Profile-Aware GNR10 Extreme-Pruning Enumeration (`GNR10` + `CN11 2011/570`),
-- & Globally Unbounded (`∀ β ≥ 40`) Lean 4 Kernel Certificates for Two-Step BDD & LWE-with-Hints
#print axioms FormalProof4FHE.LWE.Estimator.zalka_parallel_grover_depth_work_bound
#print axioms FormalProof4FHE.LWE.Estimator.gnr10_extreme_pruning_volume_and_rerand_bounds
#print axioms FormalProof4FHE.LWE.Estimator.two_step_lb_cert_unbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsLowerBoundUnbounded_sound

-- Wave 15: Weak Poly-LWE Root-of-Unity & CIV16 Skewness (`2016/239`, `2016/351`)
-- & MLWE Rank-vs-Degree Concrete Security / AD17+BJRW20 Reduction Tightness (`2017/612`, `2020/1020`)
#print axioms FormalProof4FHE.LWE.Estimator.civ16_vandermonde_skewness_ratio
#print axioms FormalProof4FHE.LWE.Estimator.peikert16_eval_homomorphism_and_power_of_two_immunity
#print axioms FormalProof4FHE.LWE.Estimator.ad17_mlwe_to_rlwe_modulus_rank_identity
#print axioms FormalProof4FHE.LWE.Estimator.bjrw20_classical_mlwe_rank_threshold

-- Wave 16: General-Dual-Lattice Provable FFT (`2026/2186`), Rényi-Divergence Reduction Tightener
-- (`2015/483`, `2017/480`, `2019/050`), & Ideal Class Group / CDPR16 Analyzer (`2026/3149`, `2015/313`)
#print axioms FormalProof4FHE.LWE.Estimator.lww26_general_dual_fft_separation_and_dim
#print axioms FormalProof4FHE.LWE.Estimator.blrsss15_renyi_probability_preservation
#print axioms FormalProof4FHE.LWE.Estimator.prest17_tailcut_and_query_composition
#print axioms FormalProof4FHE.LWE.Estimator.knospe26_sinnott_index_and_cdpr16_subexp

-- Wave 17: Globally Unbounded General-Dual Provable FFT (`2026/2186`) &
-- Rényi-Tightened LWR Security Translation (`BLRSSS15 2015/483` + `Prest 2017/480`) Certificates
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTLowerBoundUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBitsRenyi_sound

-- Wave 18: Proof Hardening & Complete Gap Closure
-- (Unconditional `hMcmc`-free Prefix MCMC, Unbounded `MS-LSC` + Ring-Rotational Dual Hybrid,
-- Closed Parameter-Free LWR & Tailcut Distribution Composition, Full `NoiseDist` Entropy Soundness,
-- `∀ β ≥ 2` & Unbounded-`d` Primal uSVP, and GSA-Free `Li–Nguyen` Provable Primal Certificate)
#print axioms FormalProof4FHE.LWE.Estimator.thetaZLowerReal_ge_self
#print axioms FormalProof4FHE.LWE.Estimator.mcmcPrefixClosedLog2_le_real
#print axioms FormalProof4FHE.LWE.Estimator.checkDualMcmcBetaRange_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certGuard_spec
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBits_closed_linear
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBits_closed_sqrt
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBitsRenyi_closed_sound
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBitsRenyi_tailcut_closed
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_tUniform_sound
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_sparseTernary_sound
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_discreteGaussian_sound
#print axioms FormalProof4FHE.LWE.Estimator.shannonEntropyBits_uniform_contains
#print axioms FormalProof4FHE.LWE.Estimator.logDeltaLiNguyenBlockInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.logDeltaLiNguyenInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBoundTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBoundUnboundedD_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.usvp_liNguyen_iff_quad_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileUnbounded_sound

-- Wave 19: Complete Semantic & Certificate Closure
-- (Full 9/9 `NoiseDist` `minEntropyBits` & `shannonEntropyBits` Soundness + Discrete `H ≥ H_∞`,
-- `∀ β ≥ 2` & Unbounded-`d` Primal BDD + All 5 Dual Checkers, Globally Unbounded Primal Hybrid `∀ ζ < n`,
-- Unbounded Steiner Field-Equation & Hybrid Guess+GB `∀ kGuess < n`, Full Real-Valued Algorithm 4
-- Two-Step Stopping Soundness, and Concrete `LWR.reduceLWR` Mode Specifications over `ℝ`)
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_discreteGaussianAlpha_sound
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_sparseBinomial_sound
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_blockBinary_sound
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_blockTernary_sound
#print axioms FormalProof4FHE.LWE.Estimator.shannonEntropyBits_tUniform_contains
#print axioms FormalProof4FHE.LWE.Estimator.shannonEntropyBits_blockBinary_contains
#print axioms FormalProof4FHE.LWE.Estimator.shannonEntropyBits_blockTernary_contains
#print axioms FormalProof4FHE.LWE.Estimator.shannonEntropyBits_sparseTernary_contains
#print axioms FormalProof4FHE.LWE.Estimator.discrete_shannon_ge_min_entropy
#print axioms FormalProof4FHE.LWE.Estimator.certifiedShannonLowerBits_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.shannonEntropyBits_centeredBinomial_contains
#print axioms FormalProof4FHE.LWE.Estimator.logDeltaSmallHull_contains
#print axioms FormalProof4FHE.LWE.Estimator.log2CostReal_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBoundTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBoundTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBoundAmortizedTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBoundAmortizedTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddSucceedsReal_mono_nRem
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDAtNRemTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDLowerBoundTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyPrimalHybridUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.squareFreeMonomials_mono_d
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.certifySteinerHybridGBLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.minSieveDimCertLower_le_real
#print axioms FormalProof4FHE.LWE.Estimator.logRhfTourInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepLowerBound_alg4_sound
#print axioms FormalProof4FHE.LWE.Estimator.nonUnitFraction_eq_real
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_oneUnknown_stat_bound
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_oneUnknown_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_stat_bound

-- Wave 20: Final Semantic, Algebraic, & Performance Closure
-- (Arbitrary Bounded-Secret Field Equations in Arora-GB, Total 9-Constructor `minEntropyReal` &
-- `shannonEntropyLowerReal` + `LWEParams.normalize` Bridge, `1 ≤ b` & Sample-Cap `CodedBKW`,
-- `∀ β ≥ 2` & Unbounded-`m` Provable Dual FFT + GenFFT + Hints + ProvableProfile, Unified `∀ bp ≥ 2`
-- & Sample-Range `TwoStep`, All Concrete `LWR.reduceLWR` Mode Specs + Negacyclic/NTT Ring Non-Unit
-- Density Theorems, and `O(1)` List-Slice `PrimalBDD` Kernel Acceleration)
#print axioms FormalProof4FHE.LWE.Estimator.shannonEntropyBits_sparseBinomial_contains
#print axioms FormalProof4FHE.LWE.Estimator.shannonEntropyBits_gaussian_contains
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyReal_le_shannonEntropyLowerReal
#print axioms FormalProof4FHE.LWE.Estimator.minEntropyBits_le_minEntropyReal
#print axioms FormalProof4FHE.LWE.Estimator.certifiedShannonLowerBits_le_shannonEntropyLowerReal
#print axioms FormalProof4FHE.LWE.Estimator.normalize_structural_spec
#print axioms FormalProof4FHE.LWE.Estimator.normalize_eq_self_of_not_narrower
#print axioms FormalProof4FHE.LWE.Estimator.boundedVarDegMonomialsList_mono_d
#print axioms FormalProof4FHE.LWE.Estimator.CodedBKW.certifyLowerBound_sound_cap
#print axioms FormalProof4FHE.LWE.Estimator.CodedBKW.certifyQuantumLowerBound_sound_cap
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.applyToParams_spec
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsLowerBoundTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsLowerBoundUnboundedD_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileUnboundedD_sound
#print axioms FormalProof4FHE.LWE.Estimator.checkDualMcmcBetaRangeFrom2_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTLowerBoundTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTLowerBoundTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.minSieveDimReal_mono_logDelta
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepAllBpUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepSampleRange_sound
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_shortSecret_stat_bound
#print axioms FormalProof4FHE.LWE.Estimator.binomialTailLog2_hi_sound
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_fewMoreUnknowns_stat_bound
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_sameDimension_stat_bound
#print axioms FormalProof4FHE.LWE.Estimator.negacyclicParitySum_mul
#print axioms FormalProof4FHE.LWE.Estimator.ringNonUnitFraction_two_pow_parity_density
#print axioms FormalProof4FHE.LWE.Estimator.ringNonUnitFraction_ntt_prime_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddGhListHull_contains

-- Wave 21: Complete Joint/Correlated Subset Entropy & PMF Semantics, Exact Power-of-Two Negacyclic
-- Non-Unit Converse, Pure-`Rat` Inequality Hints & Semantic `DDGR20` Soundness, Composed `ℝ`
-- Entropy Attack Certificates, Sample-Unbounded (`∀ m ≥ 1, ∀ bp ≥ 2`) `TwoStep`, Quantitative
-- `LWEParams.normalize` / `GL_n(𝔽_q)` Bridges, and Precomputed `PrimalBDD` Kernel Acceleration
#print axioms FormalProof4FHE.LWE.Estimator.gaussian_integer_partition_ge_sqrt_two_pi_sigma
#print axioms FormalProof4FHE.LWE.Estimator.han_inequality_submodular
#print axioms FormalProof4FHE.LWE.Estimator.exchangeable_submodular_avg_antitone
#print axioms FormalProof4FHE.LWE.Estimator.marginalShannonEntropy_submodular
#print axioms FormalProof4FHE.LWE.Estimator.exchangeable_uniform_subset_shannon_ge
#print axioms FormalProof4FHE.LWE.Estimator.sparseTernary_hypergeom_subset_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.jointMinEntropyReal_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.jointMinEntropyReal_le_jointShannonLowerReal
#print axioms FormalProof4FHE.LWE.Estimator.jointMinEntropyBits_le_jointMinEntropyReal
#print axioms FormalProof4FHE.LWE.Estimator.jointShannonLowerBits_le_jointShannonLowerReal
#print axioms FormalProof4FHE.LWE.Estimator.normal_form_positive_secret_perm
#print axioms FormalProof4FHE.LWE.Estimator.NoiseDist.neg_invariance
#print axioms FormalProof4FHE.LWE.Estimator.gl_prime_invertibility_density_ge
#print axioms FormalProof4FHE.LWE.Estimator.ringNonUnitFraction_two_pow_exact_nonunit_density
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_fewMoreUnknowns_auto_stat_bound
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_sameDimension_gaussian_stat_bound
#print axioms FormalProof4FHE.LWE.Estimator.lwr_achieved_bits_le_target
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ineqHintLogDetBonusCert_contains
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.hintsTotalBonusCert_contains
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsSemanticTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsSemanticUnboundedD_sound
#print axioms FormalProof4FHE.LWE.Estimator.dualHybridLog2CostReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.dualHybridLog2CostAmortizedReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.bkwLowerCostReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.bkwQuantumLowerCostReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.provableDualGenFFTCostLowerReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.minSieveDimBlockCertLower_le_real
#print axioms FormalProof4FHE.LWE.Estimator.logRhfTourBlockInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepBpTail_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepMBlock_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepMBlockBisect_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepLargeMTail_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepSegments_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddGhOffsetList_eq_toList
#print axioms FormalProof4FHE.LWE.Estimator.ghSliceAt_fromList
#print axioms FormalProof4FHE.LWE.Estimator.bddLhsFromLogSlice_contains
#print axioms FormalProof4FHE.LWE.Estimator.bddCheckSmallBetaS_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddCheckRectCostFast_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddBuildSBlocksFast_cover
#print axioms FormalProof4FHE.LWE.Estimator.bddBuildBMeta_cover
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDAtNRemPrecomp_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddFastLogArray_contains
#print axioms FormalProof4FHE.LWE.Estimator.bddGhOffsetArrayFromLogs_contains
#print axioms FormalProof4FHE.LWE.Estimator.bddGhOffsetListFromLogs_eq_toList
#print axioms FormalProof4FHE.LWE.Estimator.ghSliceAt_fromFastLogArray
#print axioms FormalProof4FHE.LWE.Estimator.logSStreamAt_fromFastLogArray
#print axioms FormalProof4FHE.LWE.Estimator.bddEffectiveCutoff_sound
#print axioms FormalProof4FHE.LWE.Estimator.Interval.mul_of_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.Interval.Contains.divNat
#print axioms FormalProof4FHE.LWE.Estimator.bddFastLogList_eq_toList

-- Wave 22: Provable Dual Finite-Sample Boundary & Universal `∀ pMod ≥ 2` Closure, Unbounded
-- `isPrimePower ↔ IsPrimePow` & Complete Finite-PMF Game-Hybrid Theorem 3.4 + CRT RNS Density +
-- Composed LWR Transfer, Continuous `∀ rho ≥ 1` Radius-Coupled Dual & Optimal Non-Uniform Quantum
-- Massey Lower Bound, Matrix-Algebraic `DDGR20` Hint Determinants & All-31-Model Primal uSVP,
-- Exact `Polynomial ℤ` Hilbert Series & Assumption-Free Macaulay Algebraic Certificates,
-- All-`β₁` Multi-Tour `TwoStep`, Variable-Width / Quantized `CodedBKW`, MITM + `May21` `Rep-0`,
-- Combinatorial/PMF Subset-Entropy Proofs, and Distributional Normal-Form + CRT `GL_n(ℤ/qℤ)`
#print axioms FormalProof4FHE.LWE.Estimator.sparseTernary_jointMinEntropyReal_le_subset_minEntropy
#print axioms FormalProof4FHE.LWE.Estimator.sparseBinomial_greedy_merge_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.blockBinary_jointMinEntropyReal_le_subset_minEntropy
#print axioms FormalProof4FHE.LWE.Estimator.sparseTernary_jointShannonLowerReal_le_marginalShannonEntropy
#print axioms FormalProof4FHE.LWE.Estimator.normalForm_lwe_distribution_eq
#print axioms FormalProof4FHE.LWE.Estimator.matrix_isUnit_zmod_coprime_iff
#print axioms FormalProof4FHE.LWE.Estimator.unboundedSlopeLower_pos
#print axioms FormalProof4FHE.LWE.Estimator.log2CostReal_ge_unboundedSlope
#print axioms FormalProof4FHE.LWE.Estimator.log2CostReal_ge_of_ge_unboundedBetaCutoff
#print axioms FormalProof4FHE.LWE.Estimator.unboundedCostBlockLower_sound
#print axioms FormalProof4FHE.LWE.Estimator.provableDualFFTUniversalCostLowerReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTUniversalUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTComplete_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBound_linearSlope_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBound_linearSlope_sound
#print axioms FormalProof4FHE.LWE.Estimator.quantum_massey_guessing_entropy_lower_bound
#print axioms FormalProof4FHE.LWE.Estimator.dualMSLSCRotLog2CostReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualAllRhoTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridAllRhoTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotAllRhoTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.isPrimePower_iff_isPrimePow
#print axioms FormalProof4FHE.LWE.Estimator.shortSecretNonUnitUpper_uniform_sound
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_shortSecret_general_stat_bound
#print axioms FormalProof4FHE.LWE.Estimator.lwrNegacyclicUnit_coprime_iff
#print axioms FormalProof4FHE.LWE.Estimator.ringNonUnitFraction_coprime_ntt_sound
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_shortSecret_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_fewMoreUnknowns_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_sameDimension_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_sameDimension_gaussian_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.lwr_pmf_game_hybrid_reduction
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.certifySteinerHybridGBFullLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.certifyAssumptionFreeAlgebraicLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.invOneMinusPow_coeff_eq
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.mulOneMinusPowExp_coeff_eq
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.hilbertSeries_algebraic_spec
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBound_linearSlope_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_modular_hint_sublattice_det
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_short_vec_orthogonal_block_gram_det
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyPrecompLowerBoundAllModelsUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBoundAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBoundAllModelsUnboundedD_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDLowerBound_linearSlope_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyPrimalHybridUnbounded_jointEntropy_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepAllBeta1_sound
#print axioms FormalProof4FHE.LWE.Estimator.CodedBKW.certifyVariableWidthBKWLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.CodedBKW.certifyQuantizedBKWLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.Guess.certifyMITMAndRep0LowerBound_sound

-- Wave 23: Conditional Good-Subspace Prest Rényi Tailcut (`P0` Non-Vacuity Closure), Multi-Prime
-- (`L ≥ 2`) RNS Composite NTT Non-Unit Density & Structured Module-LWR Finite-PMF Game-Hybrid
-- Reduction, All-31-Model Unbounded Primal BDD / Primal Hybrid (`∀ ζ ≤ n`) / Probabilistic Babai /
-- Hints / ProvableProfile / Classic Dual / Dual Hybrid / MS-LSC / Provable Dual (`UniversalAllM` &
-- `GenFFTSubsetComplete`), Folded Mod-`p` & `k`-Subset Min-Entropy, `.blockBinary` Free-Hint
-- Reduction & Prime-Power `GL_n(ℤ/p^eℤ)`, Step-Dependent Progressive `KF15` & Quantum Variable-Width
-- `CodedBKW`, Tail-Cut Gaussian `AroraGB`, and Quantum `MITM/Rep-0` + Universal Min-Entropy `Guess`
#print axioms FormalProof4FHE.LWE.Estimator.blockBinary_free_hint_lwe_equiv
#print axioms FormalProof4FHE.LWE.Estimator.centeredBinomial_choose_le_mid
#print axioms FormalProof4FHE.LWE.Estimator.foldedModMinEntropyBits_le_foldedModMinEntropyReal
#print axioms FormalProof4FHE.LWE.Estimator.uniform_folded_mod_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.centeredBinomial_folded_mod_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.subsetMinEntropyLowerBits_le_subsetMinEntropyLowerReal
#print axioms FormalProof4FHE.LWE.Estimator.sparseTernary_subsetMinEntropyLowerReal_le_subset_minEntropy
#print axioms FormalProof4FHE.LWE.Estimator.iid_product_subset_minEntropy_le
#print axioms FormalProof4FHE.LWE.Estimator.blockTernary_jointMinEntropyReal_le_subset_minEntropy
#print axioms FormalProof4FHE.LWE.Estimator.sparseBinomial_jointMinEntropyReal_le_subset_minEntropy
#print axioms FormalProof4FHE.LWE.Estimator.matrix_isUnit_zmod_prime_pow_iff
#print axioms FormalProof4FHE.LWE.Estimator.gl_prime_pow_invertibility_density_eq
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_approx_hint_posterior_cov_det
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsSemanticAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsSemanticAllModelsUnboundedD_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileAllModelsUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileAllModelsUnboundedD_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddEffectiveCutoffAllModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddCheckRectCostAllModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.bddBuildSBlocksAllModels_cover
#print axioms FormalProof4FHE.LWE.Estimator.bddBuildBMetaAllModels_cover
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDAtNRemPrecompAllModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDAtNRemAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDLowerBoundAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDLowerBoundAllModelsUnboundedD_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyPrimalHybridCompleteUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.babai_last_coord_erf_le_linear
#print axioms FormalProof4FHE.LWE.Estimator.gsaLastLogBStarBlockUpper_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProbBabaiHybridUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.twoStepSieveCostReal_subSieve_le_extraLift
#print axioms FormalProof4FHE.LWE.Estimator.twoStepSieveCostInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.twoStepSieveCostReal_mono_of_ge24
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepAllBeta1MBlock_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepAllBeta1Bisect_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBound_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBound_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.dualCostBlockLower_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBoundUnbounded_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBoundUnbounded_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBoundAmortizedUnbounded_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBoundAmortizedUnbounded_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotUnbounded_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBoundAmortizedAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBoundAmortizedAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.dualLog2CostAmortizedReal_anti_poolExp
#print axioms FormalProof4FHE.LWE.Estimator.dualHybridLog2CostAmortizedReal_anti_poolExp
#print axioms FormalProof4FHE.LWE.Estimator.dualMSLSCRotLog2CostReal_anti_poolExp
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualAllRhoAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridAllRhoAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.ball_volume_radius_scaling_log2
#print axioms FormalProof4FHE.LWE.Estimator.two_sieve_max_pool_exp_le_2076
#print axioms FormalProof4FHE.LWE.Estimator.uniform_sequential_guessing_entropy_ge
#print axioms FormalProof4FHE.LWE.Estimator.lsc_subcodebook_amortized_work_ge
#print axioms FormalProof4FHE.LWE.Estimator.dualLog2CostAmortizedReal_antitone_c
#print axioms FormalProof4FHE.LWE.Estimator.checkDualMcmcBlock_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.checkDualMcmcBisect_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.checkDualMcmcBetaRange_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.checkDualMcmcBetaRangeFrom2_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTUniversalAllM_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTSubsetComplete_sound
#print axioms FormalProof4FHE.LWE.Estimator.kf15ProgLowerCostReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.kf15ProgVarReal_eq_noise_add_quant
#print axioms FormalProof4FHE.LWE.Estimator.kf15ScaledQuantOverQ2_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.kf15ProgVarReal_ge_noise
#print axioms FormalProof4FHE.LWE.Estimator.CodedBKW.certifyKF15ProgBKWLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.zmod_prime_pow_eq_self
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.blockBinaryMonomials_le_squareFreeMonomials
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.certifyTailCutGaussianAlgebraicLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.certifyFiniteSampleTailCutGBLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.Guess.certifyAnySecretGuessLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.Guess.certifyQuantumMITMAndRep0LowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBitsRenyi_conditional_tailcut_closed
#print axioms FormalProof4FHE.LWE.Estimator.translateSecurityBitsRenyi_goodSubspace_closed
#print axioms FormalProof4FHE.LWE.Estimator.mlwr_good_fiber_card
#print axioms FormalProof4FHE.LWE.Estimator.rowRepair_goodSubspace_renyi_ratio_le_one
#print axioms FormalProof4FHE.LWE.Estimator.oddPrimeFactors_spec
#print axioms FormalProof4FHE.LWE.Estimator.ringNonUnitFraction_multi_prime_ntt_sound
#print axioms FormalProof4FHE.LWE.Estimator.mlwr_coeff_tiling_bijective
#print axioms FormalProof4FHE.LWE.Estimator.mlwr_module_pmf_game_hybrid_reduction
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_oneUnknown_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_fewMoreUnknowns_auto_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.shortSecretNonUnitUpper_centeredBinomial_sound

-- Wave 24: Bounded Enumeration All-31-Model Primal Certificates, Multi-Coordinate Babai Product
-- (`∏ erf(‖b*‖ / (2√2 σ_e))`), Modulus-Coupled `DualMSLSCRot` (`pMod = 2` rounding noise vs
-- `∀ pMod ≥ 3` full folded entropy), Exact Combinatorial `Finset.card` Monomial Counts &
-- `.blockBinary` Algebraic Quotient, Composed Concrete Finite-PMF Rényi LWR & Structured Module-LWR
-- Transfer, Quantum Variable-Width `CodedBKW` (`t = 0`), `2^t`-Fold BKW Variance/Fourier Bridge,
-- Exact `May21` `Rep-0` Ternary Fiber Counting, Full 9-Distribution `subsetMinEntropyLowerBits`,
-- and Arbitrary-Composite `∀ q ≥ 2` `GL_n(ℤ/qℤ)` Exact Invertibility Density
#print axioms FormalProof4FHE.LWE.Estimator.boundedCostLower_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBound_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyBDDLowerBound_allModels_sound
#print axioms FormalProof4FHE.LWE.Estimator.babai_tail_prod_erf_le_exp_neg_sum
#print axioms FormalProof4FHE.LWE.Estimator.gsaBabaiTailLogSumBlockLower_sound
#print axioms FormalProof4FHE.LWE.Estimator.centeredBinomial_folded_mod_ge3_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.foldedModGe3MinEntropyBits_le_foldedModGe3MinEntropyReal
#print axioms FormalProof4FHE.LWE.Estimator.blockBinary_subsetMinEntropyLowerReal_le_subset_minEntropy
#print axioms FormalProof4FHE.LWE.Estimator.blockTernary_subsetMinEntropyLowerReal_le_subset_minEntropy
#print axioms FormalProof4FHE.LWE.Estimator.sparseBinomial_subsetMinEntropyLowerReal_le_subset_minEntropy
#print axioms FormalProof4FHE.LWE.Estimator.gl_zmod_composite_invertibility_density_eq
#print axioms FormalProof4FHE.LWE.Estimator.dualMSLSCRotPenLog2CostReal_anti_poolExp
#print axioms FormalProof4FHE.LWE.Estimator.log2_three_ge_1584
#print axioms FormalProof4FHE.LWE.Estimator.dualLog2SamplesReal_add_varRound_lower
#print axioms FormalProof4FHE.LWE.Estimator.dualMSLSCRotCoupledLog2CostReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotPenAllModelsUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotPenAllRhoAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.blockBinaryMonomials_eq_sum
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.blockBinaryMonomials_pos
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.blockBinaryMonomials_mono_d
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.blockBinaryMonomials_eq_card_blockSimplex
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.natMonomialCount_eq_card_multiIndex
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.certifyBlockBinaryTailCutGBLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.CodedBKW.certifyQuantumVariableWidthBKWLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.bkw_sample_addition_var_and_fourier_bias
#print axioms FormalProof4FHE.LWE.Estimator.may21_rep0_representation_card_eq
#print axioms FormalProof4FHE.LWE.Estimator.mlwr_rowRepair_concrete_pmf_renyi_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_oneUnknown_renyi_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_renyi_pmf_transfer_closed

-- Wave 25: Full Soundness, Formal-Spec & Assumption-Free Finite-PMF LWR Closure
-- (Discrete Gaussian / tUniform / sparseTernary Mod-p & Variance PMF Proofs, `gsaLogVol`/`gsaLogNorm`
-- & `progCGuard_eq_true`, AroraGB Tail-Cut PMF Bridge, Unconditional `DualProvable` MCMC & `thetaZ`
-- Soundness, `EM23` Algebraic Reduction, Genuine GSA-Free `IsBKZMordellProfile` Universal Primal &
-- Matrix-Determinant `DDGR20` Hint Bridges, `hprog`-Free `TwoStep`/`Dual` Soundness, and Complete
-- Assumption-Free Finite-PMF Game-Hybrid LWR Transfers Across All 6 `000062-lwr-from-lwe` Modes)
#print axioms FormalProof4FHE.LWE.Estimator.discreteGaussian_abs_le_prob_le
#print axioms FormalProof4FHE.LWE.Estimator.discreteGaussian_folded_mod_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.discreteGaussian_foldedModMinEntropyReal_le
#print axioms FormalProof4FHE.LWE.Estimator.discreteGaussian_foldedModGe3MinEntropyReal_le
#print axioms FormalProof4FHE.LWE.Estimator.discreteGaussian_variance_le_sigma_sq
#print axioms FormalProof4FHE.LWE.Estimator.tUniform_folded_mod_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.tUniform_foldedModMinEntropyReal_le
#print axioms FormalProof4FHE.LWE.Estimator.sparseTernary_mod2_eq_sparseBinary
#print axioms FormalProof4FHE.LWE.Estimator.sparseTernary_mod2_support_card
#print axioms FormalProof4FHE.LWE.Estimator.sparseTernary_mod2_peak_mass
#print axioms FormalProof4FHE.LWE.Estimator.gsaLogVol_contains
#print axioms FormalProof4FHE.LWE.Estimator.gsaLogNorm_contains
#print axioms FormalProof4FHE.LWE.Estimator.RedCostModel.progCGuard_eq_true
#print axioms FormalProof4FHE.LWE.Estimator.AroraGB.discreteGaussian_abs_le_prob_le
#print axioms FormalProof4FHE.LWE.Estimator.tailCutAlgebraicCostLowerReal_le_pmf
#print axioms FormalProof4FHE.LWE.Estimator.blockBinaryTailCutAlgebraicCostLowerReal_le_pmf
#print axioms FormalProof4FHE.LWE.Estimator.thetaZLowerReal_le_tsum
#print axioms FormalProof4FHE.LWE.Estimator.thetaZLowerReal_mono
#print axioms FormalProof4FHE.LWE.Estimator.mcmcOverheadLog2_lo_le_real
#print axioms FormalProof4FHE.LWE.Estimator.em23_nested_collision_algebraic_reduction
#print axioms FormalProof4FHE.LWE.Estimator.primalHybridPureGuessLog2CostReal_antitone_rotScale
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.bkz_mordell_profile_head_envelope
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.bkz_mordell_profile_tail_max_ge
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.bkz_mordell_profile_tail_head_ge
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.bkz_mordell_profile_tail_head_le_of_semistable
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.gsaLiNguyenProfile_isBKZMordellProfile
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileAllModelsUnbounded_gsaFree_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileAllModelsUnboundedD_gsaFree_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_modular_hints_iter_logDet
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_approx_hints_iso_logDet
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_short_vec_orth_logVol
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.ddgr20_hints_total_logDet_bonus_sound
#print axioms FormalProof4FHE.LWE.Estimator.two_step_lb_cert_unbounded_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepAllBpUnbounded_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepSampleRange_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepTrulyUnbounded_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepAllBeta1_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBound_allModels_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBound_allModels_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualLowerBound_linearSlope_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyDualHybridLowerBound_linearSlope_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.LWRNegacyclicRing.isUnit_iff
#print axioms FormalProof4FHE.LWE.Estimator.LWRNegacyclicRing.nonunit_density_two_pow
#print axioms FormalProof4FHE.LWE.Estimator.LWRNegacyclicRing.tiling_bijective
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_negacyclic_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_two_pow_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_two_pow_renyi_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.lwr_noise_then_rounding_pmf_game_hybrid_reduction
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_oneUnknown_noise_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.lwr_converse_search_pmf_reduction
#print axioms FormalProof4FHE.LWE.Estimator.lwr_converse_search_pmf_bits
#print axioms FormalProof4FHE.LWE.Estimator.nonUnit_le_half_of_isPrimePow
#print axioms FormalProof4FHE.LWE.Estimator.shortSecretNonUnitUpper_none_sound
#print axioms FormalProof4FHE.LWE.Estimator.shortSecretNonUnitUpper_tUniform_sound
#print axioms FormalProof4FHE.LWE.Estimator.shortSecretNonUnitUpper_sparseTernary_sound
#print axioms FormalProof4FHE.LWE.Estimator.shortSecretNonUnitUpper_blockBinary_sound
#print axioms FormalProof4FHE.LWE.Estimator.shortSecretNonUnitUpper_blockTernary_sound
#print axioms FormalProof4FHE.LWE.Estimator.peakInverseMass_uniform_sound
#print axioms FormalProof4FHE.LWE.Estimator.peakInverseMass_tUniform_sound
#print axioms FormalProof4FHE.LWE.Estimator.peakInverseMass_narrow_pigeonhole_sound
#print axioms FormalProof4FHE.LWE.Estimator.lwr_short_secret_pmf_game_hybrid_reduction
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_shortSecret_general_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_shortSecret_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.lwr_few_more_unknowns_pmf_game_hybrid_reduction
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_fewMoreUnknowns_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_fewMoreUnknowns_auto_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.lwr_same_dimension_pmf_game_hybrid_reduction
#print axioms FormalProof4FHE.LWE.Estimator.lwr_same_dimension_unif_eq_balanced
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_sameDimension_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.lwrDiscreteGaussianModPMF_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.lwrDiscreteGaussianModPMF_sum_eq_one
#print axioms FormalProof4FHE.LWE.Estimator.lwrTruncatedGaussianPMF_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.lwrTruncatedGaussianPMF_sum_eq_one
#print axioms FormalProof4FHE.LWE.Estimator.lwrTruncatedGaussianPMF_medianZero
#print axioms FormalProof4FHE.LWE.Estimator.lwrTruncatedGaussianPMF_mass_zero_ge
#print axioms FormalProof4FHE.LWE.Estimator.lwr_discrete_gaussian_iid_tv_bound
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_sameDimension_gaussian_pmf_transfer_closed

-- Wave 26: Unconditional Blichfeldt Hermite Bound, Folded Mod-`p` Peak Bounds (`uniform`,
-- `sparseBinomial`, Integer-Centered `discreteGaussian`), Two-Sided & Zero-Existential Finite-PMF
-- LWR + Non-Power-of-2 Negacyclic & Theorem 5.1 Noise Rényi Transfers, Fast-Path GSA-Free &
-- `hprog`-Free `PrimalUSVP`, Unified `rotScaleReal` `PrimalHybrid`, Disjunction-Free Uniform
-- All-`β₁` `TwoStep`, Exact Infinite-Theta `DualProvable`, and Exact `Finset.card` `May21` `Rep-0`
#print axioms FormalProof4FHE.LWE.Estimator.blichfeldt_hermite_le_exp_two_mul_logDeltaLiNguyen
#print axioms FormalProof4FHE.LWE.Estimator.uniform_folded_mod_ge3_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.sparseBinomial_folded_mod_zero_no_fold
#print axioms FormalProof4FHE.LWE.Estimator.sparseBinomial_folded_mod_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.sparseBinomial_folded_mod_ge3_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.discreteGaussian_int_center_folded_mod_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_shortSecret_general_stat_bound_div
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_negacyclic_renyi_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_oneUnknown_noise_renyi_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.lwrFewMoreRed_bounds
#print axioms FormalProof4FHE.LWE.Estimator.lwrSameDimPartARed_bounds
#print axioms FormalProof4FHE.LWE.Estimator.lwrSameDimPartBRed_bounds
#print axioms FormalProof4FHE.LWE.Estimator.lwrSameDimRed_bounds
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileUnbounded_gsaFree_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileUnboundedD_gsaFree_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBoundTrulyUnbounded_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyLowerBoundUnboundedD_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileUnbounded_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileUnboundedD_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileUnbounded_gsaFree_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyProvableProfileUnboundedD_gsaFree_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsSemanticTrulyUnbounded_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.PrimalUSVP.certifyHintsSemanticUnboundedD_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.rotScaleOf_cast
#print axioms FormalProof4FHE.LWE.Estimator.rotScaleReal_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.rotScaleReal_ge_half
#print axioms FormalProof4FHE.LWE.Estimator.rotScaleReal_le_one
#print axioms FormalProof4FHE.LWE.Estimator.rotScaleReal_of_ge_one
#print axioms FormalProof4FHE.LWE.Estimator.rotScaleReal_of_le_half
#print axioms FormalProof4FHE.LWE.Estimator.certifyTwoStepAllBeta1_uniform_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.mcmcOverheadReal_le_exactTheta
#print axioms FormalProof4FHE.LWE.Estimator.mcmcOverheadExactThetaReal_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.provableDualCostLowerReal_mono_mcmc
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualLowerBound_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.provableDualFFTUniversalCostLowerReal_le_exactTheta
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTUniversalUnbounded_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTUniversalAllM_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.provableDualGenFFTCostLowerReal_le_exactTheta
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTComplete_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.provableDualGenFFTSubsetCostLowerReal_le_exactTheta
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTSubsetComplete_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.may21Rep0HalfSpace_card_eq
#print axioms FormalProof4FHE.LWE.Estimator.may21Rep0Fiber_subset_halfSpace_prod
#print axioms FormalProof4FHE.LWE.Estimator.may21Rep0Log2L1Real_eq_log2_card
#print axioms FormalProof4FHE.LWE.Estimator.may21Rep0Log2RReal_eq_log2_card
#print axioms FormalProof4FHE.LWE.Estimator.Guess.certifyMITMAndRep0LowerBound_card_sound
#print axioms FormalProof4FHE.LWE.Estimator.Guess.certifyQuantumMITMAndRep0LowerBound_card_sound

-- Wave 27: Zero-`hRingNonUnit` Single-NTT-Prime & Multi-Prime RNS Module-LWR PMF/Rényi Transfers,
-- Short-Secret Rényi Concrete PMF Transfers, Arbitrary-Real-Center Discrete Gaussian & Correlated
-- Hypergeometric `sparseBinomial` Subset Folded Mod-`p` Peak Bounds, Complete `noProg` &
-- Exact Infinite-Theta `DualProvable` Coverage, and Certificate/CLI Soundness Hardening
#print axioms FormalProof4FHE.LWE.Estimator.hypergeom_pow_expectation_le_binom
#print axioms FormalProof4FHE.LWE.Estimator.sparseBinomial_subset_folded_mod_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.sparseBinomial_subset_folded_mod_ge3_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.discreteGaussian_real_center_folded_mod_peak_le
#print axioms FormalProof4FHE.LWE.Estimator.LWRNegacyclicRing.nonunit_density_ntt_prime
#print axioms FormalProof4FHE.LWE.Estimator.LWRNegacyclicRing.nonunit_density_multi_prime_ntt
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_ntt_prime_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_ntt_prime_renyi_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_rns_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_moduleOneUnknown_rns_renyi_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_shortSecret_renyi_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.reduceLWR_shortSecret_general_renyi_pmf_transfer_closed
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualLowerBound_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualLowerBound_exactTheta_noProg_sound
#print axioms FormalProof4FHE.LWE.Estimator.provableDualFFTCostLowerReal_le_exactTheta
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTLowerBound_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTLowerBoundUnbounded_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualFFTLowerBoundTrulyUnbounded_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.provableDualFFTUniversalExactThetaCostLowerReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.provableDualGenFFTExactThetaCostLowerReal_mono_entropy
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTLowerBound_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTLowerBoundUnbounded_exactTheta_sound
#print axioms FormalProof4FHE.LWE.Estimator.certifyProvableDualGenFFTLowerBoundTrulyUnbounded_exactTheta_sound

-- Wave 28: Full `lattice-estimator` Superset Parity — LGSA & CN11_NQ Simulators,
-- Homogeneous NTRU (uSVP / DSD / BDD / Hybrid + GH-Free/GSA-Free & Unbounded Certificates),
-- and SIS (Euclidean / ℓ_∞ / Large-Norm Exact Finite-Cube Chernoff + Unbounded Certificates)
#print axioms FormalProof4FHE.LWE.Estimator.lgsa_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.lgsa_antitone
#print axioms FormalProof4FHE.LWE.Estimator.cn11_nq_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.cn11_nq_dual_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.precomputeGuard_unpack
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.eulerGammaInterval_contains_default
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_homogeneous_logVol_diff
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_usvp_iff_quad_nonneg_gen
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_usvp_iff_quad_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_dslLogVolCirculant_eq
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_dslLogVolMatrix_mono_sigmasq
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_normal_form_swap_preserves_product
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_bdd_iff_quad_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_dsd_iff_margin_nonpos
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.precompute_sound
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyUSVPUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyUSVPProvableProfileUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyUSVPProvableProfileUnbounded_gsaFree_sound
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyBDDUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyDSDUnbounded_sound_for_gamma
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyDSDUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sis_euclidean_min_norm_ge
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sis_euclidean_succeeds_iff
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sis_euclidean_succeeds_imp_amgm
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sis_euclidean_ge_at_m
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sis_euclidean_ge_at_dMin
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sis_linf_norm_le_l2
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sis_inf_bernoulli_rep_lower
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sis_lift_chernoff_bound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sisLogDeltaBlock_contains
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sisEuclideanDLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sisEuclideanBlockInfeasible_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyEuclideanUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyEuclideanUnboundedM_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyEuclideanProvableUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyInfinityUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.liftProbReal_pos_of_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.SIS.log2LiftChernoffUpper_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.bestChernoffUpperHi_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyLargeNormUnbounded_sound

-- Wave 29: NTRU & SIS Tightening & Full Unbounded Certificate Parity
-- (Matrix + Circulant DSD Half-Integer Digamma, Homogeneous NTRU Primal Hybrid & MITM/Support
-- Unbounded Certificates, LGSA & GH-Free/GSA-Free Provable `ℓ_∞`-SIS, Wagner-`SIS_∞`, and
-- Ramakrishna Split-Sieve Unbounded Certificates)
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.digammaHalfIntInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.dslLogVolMatrixReal_eq_even_odd
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.dslLogVolMatrixInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.dslLogVolForTypeInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntruBddSucceedsReal_mono_nRem
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyHybridUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyMITMAndSupportUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.lgsa_qary_volume_conservation
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyInfinityLGSAUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyInfinityProvableUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyWagnerSISUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.d4fReal_le_half_beta
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifySplitSieveUnbounded_sound

-- Wave 30: LPN & Syndrome Decoding Concrete Security + Globally Unbounded Certifiers (`LPNTheory`: 16 theorems)
-- and Verified Concrete Finite-PMF LPN ↔ LWE / Hybrid LWE+LPN / CheapSampler Reductions (`LPNReductionsTheory`: 28 theorems)
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_binary_entropy_bounds
#print axioms FormalProof4FHE.LWE.Estimator.LPN.binaryEntropyInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.LPN.stirling_log_fact_bounds
#print axioms FormalProof4FHE.LWE.Estimator.LPN.logFactInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_log2Binom_stirling_bounds
#print axioms FormalProof4FHE.LWE.Estimator.LPN.log2BinomInterval_contains
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_regular_weight_le_exact_weight
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_ring_halving_bias_identity
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_prange_bernoulli_prob_eq
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_prange_ratio_anti
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_bkw_bias_decay_pow2
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifyInfoTheoreticLowerBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifyPrangeUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifyISDUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifyLPNBKWUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifySD2Unbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.parity_check_cancels_secret
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.primal_dual_parity_check_equiv
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.primal_dual_joint_equiv
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.secret_leak_one_unknown_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.prob_not_surj_ZA_le
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.error_leak_field_pmf_subset
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.error_leak_field_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.hybrid_lwe_lpn_from_lwe_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.hybrid_lwe_lpn_from_lpn_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.f2_lpn_to_z2k_lpn_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.renyi2_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.renyi2_prod
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.renyi2_cauchy_schwarz
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.two_call_rank_one_update_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.other_law_renyi2_decision_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.one_le_cheapL1Norm
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.cheapRightRank_lt
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.cheap_sampler_signed_decomp_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.localRingOverheadLog2_contains
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.errorFreeSampleOverheadLog2_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.errorFreeSampleGeneralOverheadLog2_contains
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyPrimalToDualSecurity_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyHybridLWELPNSecurity_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyLeakySecurity_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyLeakySecurityFull_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyExactToRegularLPNSecurity_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyOtherLawSecurity_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyCheapSamplerSecurity_sound

-- Wave 31: Deep Mathematical Audit Hardening — True Euler–Mascheroni Constant & Rotation-Aware NTRU,
-- True [Dilithium21] LGSA + Shrinking-Modulus Wagner 2025/575 + Multi-Level/Quantum Split-Sieve +
-- ZGSA Large-Norm SIS, Ring-LPN Prime-Factor Projection + Rep-Safe ISD + Covering-Code BKW +
-- SD 2.0 Max, Closed Lemma 6.2 OtherLaw/CheapSampler + Formal Poisson-Summation Gaussian Tail-Cut +
-- True Disjunctive Hedged Hybrid LWE+LPN + Exact Field/Matrix Surjectivity & Primal↔Dual Transfers
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.eulerGammaInterval_contains_true
#print axioms FormalProof4FHE.LWE.Estimator.SIS.sisLargeNormMinNQReal_le_zgsaNQReal
#print axioms FormalProof4FHE.LWE.Estimator.SIS.certifyLargeNormUnbounded_zgsa_sound
#print axioms FormalProof4FHE.LWE.Estimator.SIS.wagnerShrinkingDenomReal_pos
#print axioms FormalProof4FHE.LWE.Estimator.SIS.wagnerSIS_ge_at_cap
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifyISDRepSafeUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifyLPNCoveringBKWUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.error_free_one_sample_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.error_free_samples_exact_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.error_free_samples_general_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.error_free_samples_local_ring_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.other_law_renyi2_closed_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.other_law_renyi2_closed_general_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.other_law_renyi2_cert_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.cheap_sampler_closed_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyCheapSamplerSecurity_closed_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.discreteGaussianTailUpper_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.truncated_distribution_signed_decomp
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyTruncatedGaussianTailCut_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyTruncatedGaussianTailCut_gaussian_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyHybridFromLWE_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyHybridFromLPN_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.certifyHybridLWELPNHedged_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.hybrid_lwe_lpn_hedged_pmf_security
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.error_leak_field_cert_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.errorFreeSampleOverheadLog2_fallback_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.secret_leak_k_unknowns_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.prob_not_surj_matrix_le
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.primal_dual_random_field_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.primal_dual_random_field_cert_pmf

-- Wave 32: P2 Complete Soundness & Standalone Closed-PMF Certificate Closure —
-- Homogeneous NTRU Multi-Coordinate Babai Nearest-Plane (`η = 1`) Hybrid & MITM Hybrid,
-- Exact Binomial KL-Chernoff Lower-Tail & Random-Weight LPN Certifier,
-- Prime-Power Local-Ring `ZMod (p^e)` Hensel/Nakayama Primal↔Dual Reduction (`000063` Thm 4.4),
-- and Concrete Finite-PMF Exact-to-Regular LPN Reductions (`LWYY24` Thm 2 & `FJR22` Thm 1)
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.gsaLogNormReal_rev_eq_ntruLast
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntruBabaiSuccessProbReal_pos
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntruBabaiSuccessProbReal_le_one
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntruBabaiLog2FailProbReal_nonneg
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntruBabaiSuccessProbReal_eq_rev_prod
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntru_babai_tail_prod_erf_le_exp_neg_sum
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntruGsaBabaiTailLogSumReal_div_ln2_le_log2FailProb
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntruGsaBabaiTailLogSumBlockLower_sound
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.ntruGsaLastLogBStarBlockUpper_sound
#print axioms FormalProof4FHE.LWE.Estimator.NTRU.certifyBabaiHybridUnbounded_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_binomial_lower_tail_zero
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_binomial_lower_tail_chernoff
#print axioms FormalProof4FHE.LWE.Estimator.LPN.lpn_binomial_lower_tail_kl
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifyBinomLowerTailBound_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPN.findCertifiedWeightFloorForParams_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPN.certifyRandomWeightLPN_sound
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.zmod_pow_mulVec_surjective_iff
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.zmod_pow_mulVec_injective_iff
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.zmod_pow_mulVec_injective_iff_transpose_surjective
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.prob_not_surj_matrix_zmod_pow_le
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.primal_dual_random_local_ring_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.primal_dual_random_local_ring_cert_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.binaryExactWeightPMF_zmod2
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.regular_subset_exact_weight_card
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.lwyy24_block_atMostOne_prob_ge
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.exact_to_regular_lpn_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.exact_to_regular_lpn_zmod2_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.exact_to_regular_lpn_cert_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.exact_to_regular_lpn_zmod2_cert_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.fjr22_exact_to_regular_lpn_search_pmf
#print axioms FormalProof4FHE.LWE.Estimator.LPNReductionsTheory.fjr22_exact_to_regular_lpn_decisional_pmf
