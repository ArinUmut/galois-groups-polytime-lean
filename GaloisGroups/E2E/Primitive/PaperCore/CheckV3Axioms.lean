import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.DicksonMultiTrace
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.OrbitalClosureAndPeeling
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.CosetTransportAndBounds
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.LiftAlignmentAndCycleDisc

/-!
# Axiom audit for the V3 PaperCore pillar (`DeepProofs`)

`GaloisGroups.E2E.Primitive.PaperCore.CheckV3Axioms`

Prints the axiom dependencies of every headline theorem of the four V3 modules
(`DicksonMultiTrace`, `OrbitalClosureAndPeeling`, `CosetTransportAndBounds`,
`LiftAlignmentAndCycleDisc`) with `#print axioms`. Every audited theorem must
depend only on `propext`, `Classical.choice`, and `Quot.sound`.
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

end GaloisGroups.E2E.Primitive.PaperCore
