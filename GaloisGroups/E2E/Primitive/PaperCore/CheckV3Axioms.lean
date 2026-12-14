import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.DicksonMultiTrace
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.OrbitalClosureAndPeeling
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.CosetTransportAndBounds
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.LiftAlignmentAndCycleDisc
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.AffineSocleSoundness
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.ExponentOptimization

/-!
# Axiom audit for the V3 PaperCore pillar (`DeepProofs`)

`GaloisGroups.E2E.Primitive.PaperCore.CheckV3Axioms`

Prints the axiom dependencies of every headline theorem of the six V3 modules
(`DicksonMultiTrace`, `OrbitalClosureAndPeeling`, `CosetTransportAndBounds`,
`LiftAlignmentAndCycleDisc`, `AffineSocleSoundness`, `ExponentOptimization`) with
`#print axioms`. Every audited theorem must depend only on `propext`,
`Classical.choice`, and `Quot.sound`.
-/

namespace GaloisGroups.E2E.Primitive.PaperCore

/-! ## DicksonMultiTrace -/

#print axioms DeepProofs.isCompl_posEigenspace_negEigenspace
#print axioms DeepProofs.finrank_eq_add_eigenspaces
#print axioms DeepProofs.trace_involution
#print axioms DeepProofs.two_mul_finrank_negEigenspace
#print axioms DeepProofs.det_involution
#print axioms DeepProofs.det_involution_eq_neg_one_of_odd
#print axioms DeepProofs.det_involution_eq_one_of_even
#print axioms DeepProofs.transvection_moved_singular_div_four
#print axioms DeepProofs.four_dvd_two_pow_mul_pred
#print axioms DeepProofs.dickson_wtheta_diff_identity
#print axioms DeepProofs.dickson_wtheta_negMult_odd
#print axioms DeepProofs.DicksonMatrixCovariance.det_smul
#print axioms DeepProofs.DicksonMatrixCovariance.det_smul_transvection
#print axioms DeepProofs.perm_sign_eq_one_of_four_dvd_moved
#print axioms DeepProofs.detChar_eq_dicksonSign
#print axioms DeepProofs.DicksonMatrixCovariance.det_smul_dickson
#print axioms DeepProofs.dickson_Omega_index_eq_two
#print axioms DeepProofs.exists_traceCoord_ne_zero
#print axioms DeepProofs.eval_dicksonPoly
#print axioms DeepProofs.dicksonPoly_ne_zero
#print axioms DeepProofs.natDegree_dicksonPoly_le
#print axioms DeepProofs.card_vanishing_dicksonEval_le
#print axioms DeepProofs.exists_dickson_scan_r
#print axioms DeepProofs.exists_dickson_scan_r_le_mul
#print axioms DeepProofs.dicksonEval_smul
#print axioms DeepProofs.dicksonSeparator_stabilizer_eq_Omega
#print axioms DeepProofs.dickson_multiTrace_separator

/-! ## OrbitalClosureAndPeeling -/

#print axioms DeepProofs.orbitalEdge_eq_of_mem_stab_orbit
#print axioms DeepProofs.orbitalUnionGraph_adj_smul
#print axioms DeepProofs.isBlock_connectedComponent_of_invariant
#print axioms DeepProofs.isBlock_orbitalUnion_component
#print axioms DeepProofs.orbitalUnion_component_subset_of_isBlock
#print axioms DeepProofs.isBlock_orbit_of_stabilizer_le
#print axioms DeepProofs.orbitalClosure_connectedComponent_eq_orbit
#print axioms DeepProofs.orbitalClosure_translates_partition
#print axioms DeepProofs.choose_le_pow
#print axioms DeepProofs.sum_choose_le_pow_add_one
#print axioms DeepProofs.card_powerset_filter_le_eq_sum_choose
#print axioms DeepProofs.card_subsets_le_card_le_pow_add_one
#print axioms DeepProofs.polarPairs_candidate_count_le
#print axioms DeepProofs.polarPairs_candidate_count_le_pow_twelve
#print axioms DeepProofs.peelRun_mem_size_le
#print axioms DeepProofs.peelRun_steps_le_size
#print axioms DeepProofs.peelRun_steps_le_rank
#print axioms DeepProofs.peelRun_steps_le_log2
#print axioms DeepProofs.peelRun_reaches_valid_chain
#print axioms DeepProofs.biregular_double_count
#print axioms DeepProofs.card_lt_of_biregular_incidence
#print axioms DeepProofs.two_mul_card_le_of_biregular_incidence
#print axioms DeepProofs.polarStars_rank_gap_pos

/-! ## CosetTransportAndBounds -/

#print axioms DeepProofs.tr_eval_rename
#print axioms DeepProofs.tr_eval_rename_fwd
#print axioms DeepProofs.tr_eval_transported
#print axioms DeepProofs.tr_relation_exact
#print axioms DeepProofs.tr_relation_stabilizer_iff
#print axioms DeepProofs.tr_invariance_poly
#print axioms DeepProofs.tr_invariance_pow
#print axioms DeepProofs.tr_cert_mod_p0
#print axioms DeepProofs.tr_cert_root_lift
#print axioms DeepProofs.galois_eq_minpoly_rootSet
#print axioms DeepProofs.coset_transport_general
#print axioms DeepProofs.coset_transport_minpoly_exact
#print axioms DeepProofs.coset_transport_mod_p0
#print axioms DeepProofs.fe_engine_abelian_exponent_lt_57
#print axioms DeepProofs.fe_engine_nonabelian_exponents
#print axioms DeepProofs.fe_engine_factorization_dominance
#print axioms DeepProofs.tr_align_pa_small_sieve_lt_72
#print axioms DeepProofs.tr_case3_sieve_dominance
#print axioms DeepProofs.tr_case3_log12_exponents
#print axioms DeepProofs.polarPairs_exponent_39_lt_48
#print axioms DeepProofs.six_mul_le_four_pow
#print axioms DeepProofs.fe_constructinv_circuit_bound
#print axioms DeepProofs.fe_linking_degree_exponent

/-! ## LiftAlignmentAndCycleDisc -/

#print axioms DeepProofs.conjShift_mul
#print axioms DeepProofs.conjShift_inv
#print axioms DeepProofs.kummer_relabel_conjShift
#print axioms DeepProofs.lagrangeResolvent_shift
#print axioms DeepProofs.kummer_monomial_shift
#print axioms DeepProofs.kummer_linear_shift_alignment
#print axioms DeepProofs.kummer_quotient_absorb
#print axioms DeepProofs.permSignZMod2_mul
#print axioms DeepProofs.permSignZMod2_eq_zero_iff
#print axioms DeepProofs.permSignZMod2_swap
#print axioms DeepProofs.neg_one_pow_permSignZMod2
#print axioms DeepProofs.giant_vandermonde_sign_ratio
#print axioms DeepProofs.giant_block_parity_alignment
#print axioms DeepProofs.giant_parity_invariant_under_alt
#print axioms DeepProofs.vandermondeDiff_comp
#print axioms DeepProofs.vandermondeDiffOn_orderIso
#print axioms DeepProofs.splitResultant_eq_prod_eval
#print axioms DeepProofs.splitResultant_map_eq
#print axioms DeepProofs.vandermondeDiffOn_cycleIdx
#print axioms DeepProofs.vandermondeDiff_cycle_resultant_factorization
#print axioms DeepProofs.sign_permCastSucc
#print axioms DeepProofs.sign_cycleShift
#print axioms DeepProofs.map_vandermondeDiff_cycle
#print axioms DeepProofs.map_map_vandermondeDiff_cycle
#print axioms DeepProofs.frobenius_pow_vandermondeDiff_cycle
#print axioms DeepProofs.case3_vandermonde_frobenius_sq

/-! ## AffineSocleSoundness -/

#print axioms DeepProofs.GLPerm_eq_AGL_inf_stabilizer
#print axioms DeepProofs.TranslationSubgroup_le_AGL
#print axioms DeepProofs.affine_sandwich_of_pointStabilizer_sandwich
#print axioms DeepProofs.mem_AGL_of_shifted_additive
#print axioms DeepProofs.mem_AGL_of_preservesE4
#print axioms DeepProofs.affine_containment_of_E4
#print axioms DeepProofs.affine_containment_of_E4_V2
#print axioms DeepProofs.exists_ne_zero_ne_of_three_le_card
#print axioms DeepProofs.mem_AGL_of_preservesParallelograms
#print axioms DeepProofs.affine_containment_of_parallelograms
#print axioms DeepProofs.exists_linearFunctional_eq_one
#print axioms DeepProofs.tmul_ne_zero_of_ne_zero
#print axioms DeepProofs.tmul_left_injective
#print axioms DeepProofs.tmul_right_injective
#print axioms DeepProofs.exists_unit_smul_eq_of_tmul_eq
#print axioms DeepProofs.GammaLPerm_le_GLPerm
#print axioms DeepProofs.exists_not_smul_of_two_le_finrank
#print axioms DeepProofs.tensorDecomp_of_preservesSlices
#print axioms DeepProofs.leftFactor_preserves_SA_of_preserves_orbitalRankOne
#print axioms DeepProofs.leftTensorPerm_injective
#print axioms DeepProofs.leftTensorSubgroup_le_GammaLPerm
#print axioms DeepProofs.tensorDecomp_conj_leftTensor
#print axioms DeepProofs.semilinearConj_mem_stabilizerSA
#print axioms DeepProofs.semilinearConj_mem_commutator_stabilizerSA
#print axioms DeepProofs.tensor_normalizer_containment
#print axioms DeepProofs.commutator_mul_central_eq
#print axioms DeepProofs.goursat_perfect_tensor_lifting
#print axioms DeepProofs.goursat_perfect_tensor_lifting_of_no_nontrivial_hom
#print axioms DeepProofs.no_surjection_of_card_lt
#print axioms DeepProofs.goursat_perfect_tensor_lifting_of_card_lt
#print axioms DeepProofs.card_le_two_mul_card_orientationPlus
#print axioms DeepProofs.lt_card_orientationPlus_of_two_mul_lt
#print axioms DeepProofs.orientationPlus_isPretransitive_of_isPretransitive
#print axioms DeepProofs.orientationPlus_isPretransitive_of_partProduct_irreducible
#print axioms DeepProofs.flag_antiflag_semilinear_socle_cert
#print axioms DeepProofs.CertifyingBranchSpec.sound
#print axioms DeepProofs.cosetRootSet_eq_galois_of_sandwich
#print axioms DeepProofs.affineTensor_certifies_sandwich
#print axioms DeepProofs.affineTensor_certifies_sandwich_of_E4
#print axioms DeepProofs.affineTensor_certifies_sandwich_of_parallelograms
#print axioms DeepProofs.affineTensorBranch_sound
#print axioms DeepProofs.flagAntiflagBranch_sound
#print axioms DeepProofs.flagAntiflagBranch_sound_of_partProduct_irreducible
#print axioms DeepProofs.certifying_firstAccept_dispatch

/-! ## ExponentOptimization -/

#print axioms DeepProofs.hybrid_factoring_low_height_dominance
#print axioms DeepProofs.hybrid_factoring_high_height_dominance
#print axioms DeepProofs.fujiwara_vieta_hybrid_switch
#print axioms DeepProofs.eq_absorb_sqrt_discrete
#print axioms DeepProofs.eq_absorb_linear_discrete
#print axioms DeepProofs.orbit_sum_pow_le_sum_pow
#print axioms DeepProofs.orbit_sum_rpow_le_sum_rpow
#print axioms DeepProofs.hom_fp_legendre_contradiction
#print axioms DeepProofs.floor_div_superadd
#print axioms DeepProofs.hom_fp_uniform_three_pow
#print axioms DeepProofs.gct_potential_c165_base_and_asymptotic
#print axioms DeepProofs.gct_potential_c4_half_drop
#print axioms DeepProofs.census_c5_sporadic_sole_exceptions
#print axioms DeepProofs.census_c5_exceptional_margins
#print axioms DeepProofs.census_wr_arith_strict_gap
#print axioms DeepProofs.census_trapA_psl6_2_exceeds_60
#print axioms DeepProofs.pa_small_bcomp_exact_bounds
#print axioms DeepProofs.affine_census_tau_3251_core
#print axioms DeepProofs.landau_horner_6b_margin_b51
#print axioms DeepProofs.landau_f3_nsv11_eps_dominance
#print axioms DeepProofs.table4_uniform_dominance_le_31
#print axioms DeepProofs.thm12_cfsg_and_cfsgfree_margins
#print axioms DeepProofs.cor_subdirect_cost_margins
#print axioms DeepProofs.exists_strip_X_pow
#print axioms DeepProofs.methodB_disc_const_bitlen_bound
#print axioms DeepProofs.methodB_crt_primes_gt_deg
#print axioms DeepProofs.rel_disc_dvd_shifted_norm_disc
#print axioms DeepProofs.way1_direct_trager_shift_unique
#print axioms DeepProofs.derivative_eq_mul_of_dvd
#print axioms DeepProofs.tower_denom_unit_mod_p0
#print axioms DeepProofs.halving_sum_le_two_mul
#print axioms DeepProofs.exists_not_mem_proper_subspace_of_span
#print axioms DeepProofs.pgl_max_order_prime_power_step
#print axioms DeepProofs.order_bounds_classical_c6_c5
#print axioms DeepProofs.pa_small_elem_order_l_ge_3
#print axioms DeepProofs.exponent_optimization_transfer_dominance

end GaloisGroups.E2E.Primitive.PaperCore
