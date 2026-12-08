import GaloisGroups

/-! Axiom audit: every theorem below must depend only on `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean CheckAxioms.lean`; CI fails on any other axiom. -/

-- Theorems A and A4: control flow and the quasi-polynomial bound
#print axioms GaloisGroups.algA_correct
#print axioms GaloisGroups.algA4_correct
#print axioms GaloisGroups.quasipoly_bound
#print axioms GaloisGroups.boundA_quasipoly

-- Theorem A, Cameron branch: product structure from the rook graph
#print axioms GaloisGroups.clique_sub_row_or_col
#print axioms GaloisGroups.maximal_clique_iff
#print axioms GaloisGroups.row_inter_col
#print axioms GaloisGroups.rook3_self_complementary
#print axioms GaloisGroups.rook3_ambiguous
#print axioms GaloisGroups.power_clique_line
#print axioms GaloisGroups.power_maxClique_lift

-- Theorem A3: plane-preserving permutations are affine; correctness of the algorithm
#print axioms GaloisGroups.plane_completion_closed
#print axioms GaloisGroups.affine_of_plane_map
#print axioms GaloisGroups.affine_fixes_fourth
#print axioms GaloisGroups.group_le_AGL
#print axioms GaloisGroups.a3_checks_imply_affine
#print axioms GaloisGroups.AGL_completion
#print axioms GaloisGroups.AGL_checks_pass
#print axioms GaloisGroups.a3_output_eq

-- Quadratic towers: Lemma S, Lemma H90, Proposition W
#print axioms GaloisGroups.lemmaS
#print axioms GaloisGroups.h90_identity
#print axioms GaloisGroups.h90_square_class
#print axioms GaloisGroups.layer_weight

-- Theorem B: the lattice of relation modules
#print axioms GaloisGroups.invariant_lattice
#print axioms GaloisGroups.symmetric_lattice
#print axioms GaloisGroups.alternating_lattice

-- Theorem C2: the prime-degree certificate
#print axioms GaloisGroups.IsAffine.fixCount_le_one
#print axioms GaloisGroups.fixCount_conj
#print axioms GaloisGroups.certificate_not_solvable
#print axioms GaloisGroups.certificate_alternating
#print axioms GaloisGroups.phi_nonneg_and_pos_iff
#print axioms GaloisGroups.galoisPrimeDegree
#print axioms GaloisGroups.exists_conj_isAffine
#print axioms GaloisGroups.certificate_not_solvable'
#print axioms GaloisGroups.certificate_alternating'

-- Theorem A: Johnson cliques (Lemma 3.2) and the linking test (Lemma 3.5)
#print axioms GaloisGroups.common_neighbour_cases
#print axioms GaloisGroups.star_part_adj
#print axioms GaloisGroups.top_part_adj
#print axioms GaloisGroups.star_top_not_adj
#print axioms GaloisGroups.star_inter
#print axioms GaloisGroups.biUnion_erase
#print axioms GaloisGroups.centralizer_alternating_trivial
#print axioms GaloisGroups.linked_components_conj
#print axioms GaloisGroups.linked_fixes

-- Theorem A4: quadratic forms of family (Q); outer part (Lemma 3.6, Proposition 4.10)
#print axioms GaloisGroups.QuadForm2.add_polar_shift
#print axioms GaloisGroups.QuadForm2.card_zeros_shift
#print axioms GaloisGroups.QuadForm2.completion_iff
#print axioms GaloisGroups.QuadForm2.basepoint_free
#print axioms GaloisGroups.eq_comap_map_of_ker_le
#print axioms GaloisGroups.eq_inf_ker_sup_zpowers

-- Lemma 2.5 (choice of c), Lemma 2.8 (subdirect products), Lemma 2.9 (Johnson graphs are prime),
-- Lemma 3.1 (Johnson orbital), Lemma 3.5 (normal-subgroup steps)
#print axioms GaloisGroups.exists_nat_not_root
#print axioms GaloisGroups.exists_injective_eval
#print axioms GaloisGroups.prod_eq_top_or_graph
#print axioms GaloisGroups.subdirect_eq_top
#print axioms GaloisGroups.subdirect_eq_top_of_not_linked
#print axioms GaloisGroups.subdirect_structure
#print axioms GaloisGroups.johnson_not_boxProd
#print axioms GaloisGroups.johnson_prime
#print axioms GaloisGroups.johnson_nbhd_dist_two
#print axioms GaloisGroups.star_meet_of_card_inter
#print axioms GaloisGroups.top_transitive_of_isPreprimitive
#print axioms GaloisGroups.exists_even_pair
#print axioms GaloisGroups.exists_even_finset
#print axioms GaloisGroups.alternating_le_of_normal
#print axioms GaloisGroups.commutator_alternating
#print axioms GaloisGroups.alternating_le_map_commutator

-- Lemmas 4.6, 4.7 (projective and affine geometry; q = 2 coordinatization)
#print axioms GaloisGroups.onLine_unique
#print axioms GaloisGroups.exists_third_point
#print axioms GaloisGroups.veblen_young
#print axioms GaloisGroups.card_line
#print axioms GaloisGroups.card_affine_line
#print axioms GaloisGroups.onLine_affine_line
#print axioms GaloisGroups.infPt_eq_iff
#print axioms GaloisGroups.isProjectiveTriple_iff
#print axioms GaloisGroups.isProjectiveTriple_iff_projective

-- Lemma 5.1 (product action), Proposition W (same orbits), Theorem B (tests), Theorem C2 (3)
#print axioms GaloisGroups.productAction_isPreprimitive
#print axioms GaloisGroups.lemma51
#print axioms GaloisGroups.block_eq_box
#print axioms GaloisGroups.blockCoords_closed
#print axioms GaloisGroups.exists_ann_agree
#print axioms GaloisGroups.same_orbits
#print axioms GaloisGroups.Vhigh_weight
#print axioms GaloisGroups.W_same_orbits
#print axioms GaloisGroups.theoremB_tests_determine
#print axioms GaloisGroups.sum_phi
#print axioms GaloisGroups.orbits_three_le
#print axioms GaloisGroups.sum_phi_ge

-- Theorem C2: the converse of Galois' theorem; certificates without Burnside's theorem or CFSG
#print axioms GaloisGroups.exists_conj_isAffine_of_normal_comm
#print axioms GaloisGroups.isSolvable_of_conj_isAffine
#print axioms GaloisGroups.isSolvable_iff_exists_conj_isAffine
#print axioms GaloisGroups.sum_fixCount_eq_card
#print axioms GaloisGroups.exists_mem_two_le_fixCount_of_not_isSolvable
#print axioms GaloisGroups.sum_phi_fixCount
#print axioms GaloisGroups.one_le_moment_of_not_isSolvable
#print axioms GaloisGroups.eq_top_of_pow_isSwap
#print axioms GaloisGroups.alternatingGroup_le_of_pow_isThreeCycle

-- Section 6: Kummer theory of multi-quadratic extensions (order formula, Corollary 6.1)
#print axioms GaloisGroups.exists_sq_mem_adjoin_iff
#print axioms GaloisGroups.finrank_adjoin_of_sq_mem_of_notMem
#print axioms GaloisGroups.exists_sq_mem_adjoin_image_iff
#print axioms GaloisGroups.exists_sq_mem_adjoin_range_iff
#print axioms GaloisGroups.finrank_mul_card_relations
#print axioms GaloisGroups.finrank_mul_card_relationModule
#print axioms GaloisGroups.finrank_adjoin_range
#print axioms GaloisGroups.permAct_mem_relationModule
#print axioms GaloisGroups.relationModule_ne_bot_iff
#print axioms GaloisGroups.finrank_adjoin_range_eq_two_pow_iff

-- Theorem 6.4: classes invisible to cyclic subgroups
#print axioms GaloisGroups.shaCycVanishes_of_cyclic
#print axioms GaloisGroups.shaCycVanishes_of_elementary
#print axioms GaloisGroups.cupCocycle_isCycTrivial
#print axioms GaloisGroups.not_shaCycVanishes_prod
#print axioms GaloisGroups.H2π_eq_zero_iff_isCoboundary2

-- Lemma U (uniserial permutation module of W_r) and Theorem 6.2 (a)
#print axioms GaloisGroups.linearIndependent_bmono
#print axioms GaloisGroups.finrank_Vspan
#print axioms GaloisGroups.finrank_Vspan_of_le
#print axioms GaloisGroups.Vspan_levelFlip_mem
#print axioms GaloisGroups.Vspan_wreathW_mem
#print axioms GaloisGroups.flip_invariant_iff_wreathW_invariant
#print axioms GaloisGroups.exists_eq_Vspan_of_flip_invariant
#print axioms GaloisGroups.eq_Vspan_finrank_of_flip_invariant
#print axioms GaloisGroups.eq_bot_or_eq_Vspan
#print axioms GaloisGroups.eq_Vspan_finrank_of_wreathW_invariant
#print axioms GaloisGroups.eq_Vspan_finrank_of_ne_bot
#print axioms GaloisGroups.wreathW_invariant_le_total
#print axioms GaloisGroups.relationModule_wreathW_invariant
#print axioms GaloisGroups.relationModule_eq_Vspan_finrank

-- Proposition W: the groups G1 = V_{n/2}^perp x| W and G2 = V_{n/2+1}^perp x| W, the critical layer
#print axioms GaloisGroups.wrSub_transitive
#print axioms GaloisGroups.wrSub_relIndex
#print axioms GaloisGroups.treeW_Vlow
#print axioms GaloisGroups.treeW_Vhigh
#print axioms GaloisGroups.treeW_transitive
#print axioms GaloisGroups.propW_index
#print axioms GaloisGroups.propW_transitive
#print axioms GaloisGroups.propW_same_orbits
#print axioms GaloisGroups.mem_layer_iff
#print axioms GaloisGroups.layer_card_support
#print axioms GaloisGroups.card_layer
#print axioms GaloisGroups.layer_eq_orbit

-- Theorem 6.2 (c): separation by symbols
#print axioms GaloisGroups.symbolMap_injective_iff
#print axioms GaloisGroups.mem_span_iff_symbol_mem_span
#print axioms GaloisGroups.mem_span_iff_exists_solution

-- Section 6.5: H^2(C, F_2) = 0 for groups of odd order
#print axioms GaloisGroups.isCoboundaryOn_of_odd
#print axioms GaloisGroups.isCoboundaryOn_zmultiples_of_odd
#print axioms GaloisGroups.isCoboundary2_of_odd
#print axioms GaloisGroups.H2_trivial_eq_zero_of_odd

-- Lemma 3.1 (b): transitivity of S_m and A_m on pairs of k-sets
#print axioms GaloisGroups.exists_perm_comp_eq
#print axioms GaloisGroups.exists_perm_smul_pair
#print axioms GaloisGroups.exists_alternating_smul_pair
#print axioms GaloisGroups.johnson_pair_alternating
#print axioms GaloisGroups.exists_alternating_smul_finset

-- Proposition 1.3: the inequality of the proof
#print axioms GaloisGroups.sum_prod_range_add_two_le
#print axioms GaloisGroups.sum_prod_mul_le
#print axioms GaloisGroups.log_div_sqrt_le_one

-- E2E, labelled Galois groups: Labels (§2.1)
#print axioms GaloisGroups.galPerm_apply
#print axioms GaloisGroups.galPerm_eq_iff
#print axioms GaloisGroups.galPerm_injective
#print axioms GaloisGroups.mem_galPermGroup_iff
#print axioms GaloisGroups.galPermGroup_isPretransitive
#print axioms GaloisGroups.card_labels
#print axioms GaloisGroups.exists_labelling
#print axioms GaloisGroups.galPerm_rootsEquivRoots
#print axioms GaloisGroups.galPermGroup_rootsEquivRoots
#print axioms GaloisGroups.splittingFieldLabel_galPerm
#print axioms GaloisGroups.algebraMap_splittingFieldLabel
#print axioms GaloisGroups.irreducible_map_rat
#print axioms GaloisGroups.galPermGroup_isPretransitive_int
#print axioms GaloisGroups.exists_labelling_int

-- E2E, labelled Galois groups: Resolvent core (Lemma 2.5)
#print axioms GaloisGroups.exists_map_eq_of_forall_map_eq
#print axioms GaloisGroups.map_eq_prod_rootSet
#print axioms GaloisGroups.mem_orbit_galois_iff
#print axioms GaloisGroups.minpoly_eq_minpoly_iff
#print axioms GaloisGroups.minpoly_map_eq_prod_orbit
#print axioms GaloisGroups.natDegree_minpoly_eq_card_orbit
#print axioms GaloisGroups.exists_resolvent
#print axioms GaloisGroups.resolvent_monic
#print axioms GaloisGroups.natDegree_resolvent
#print axioms GaloisGroups.resolvent_separable
#print axioms GaloisGroups.minpoly_dvd_resolvent
#print axioms GaloisGroups.resolvent_eq_prod_minpoly
#print axioms GaloisGroups.dvd_resolvent_iff
#print axioms GaloisGroups.orbitFactorEquiv_mk
#print axioms GaloisGroups.aeval_minpoly_eq_zero_iff
#print axioms GaloisGroups.aeval_orbitFactorEquiv_eq_zero_iff

-- E2E, labelled Galois groups: Separating integer (Lemma 2.5, §3.3)
#print axioms GaloisGroups.mem_iff_mem_of_powerSum_eq
#print axioms GaloisGroups.exists_powerSum_ne
#print axioms GaloisGroups.eval_phiPoly
#print axioms GaloisGroups.phiPoly_sub_ne_zero
#print axioms GaloisGroups.exists_separating_nat
#print axioms GaloisGroups.map_phi
#print axioms GaloisGroups.phi_smul

-- E2E, labelled Galois groups: Lemma 2.5 on labelled t-sets
#print axioms GaloisGroups.labelRoot_smul
#print axioms GaloisGroups.labelPhi_smul
#print axioms GaloisGroups.algebraMap_labelPhi
#print axioms GaloisGroups.exists_labelPhi_injective
#print axioms GaloisGroups.lemma_2_5
#print axioms GaloisGroups.map_resolvent_in

-- E2E, labelled Galois groups: Lemma 2.3
#print axioms GaloisGroups.fixingSubgroup_adjoin
#print axioms GaloisGroups.stabRho_surjective
#print axioms GaloisGroups.mem_pointwiseStab_iff
#print axioms GaloisGroups.map_map_adjoinFamily
#print axioms GaloisGroups.lemma_2_3
#print axioms GaloisGroups.natDegree_minpoly_adjoinFamily
#print axioms GaloisGroups.minpoly_adjoin_self
#print axioms GaloisGroups.pointwiseStab_smul_eq

-- E2E, labelled Galois groups: Coordinate polynomial (§3.3)
#print axioms GaloisGroups.image_smul_fiber
#print axioms GaloisGroups.theta_smul
#print axioms GaloisGroups.exists_theta
#print axioms GaloisGroups.Theta_smul
#print axioms GaloisGroups.Theta_injective
#print axioms GaloisGroups.eta_smul
#print axioms GaloisGroups.exists_eta
#print axioms GaloisGroups.fixingSubgroup_adjoin_eta
#print axioms GaloisGroups.adjoin_eta_eq_fixedField
#print axioms GaloisGroups.exists_coordPoly
#print axioms GaloisGroups.exists_h
#print axioms GaloisGroups.natDegree_h
#print axioms GaloisGroups.h_eq_prod
#print axioms GaloisGroups.minpoly_eta_map

-- E2E, labelled Galois groups: interface of the end-to-end development
#print axioms GaloisGroups.galPermGroup_eq_map
#print axioms GaloisGroups.isGalois_splittingField
#print axioms GaloisGroups.isGalois_adjoin_rootSet
#print axioms GaloisGroups.finiteDimensional_adjoin_rootSet

-- E2E, labelled Galois groups: Lemma 2.5 for ordered tuples
#print axioms GaloisGroups.card_tupleSet
#print axioms GaloisGroups.tupleSet_injective
#print axioms GaloisGroups.image_tupleSet
#print axioms GaloisGroups.TupleSep.of_map
#print axioms GaloisGroups.tupleSep_of_norm_lt
#print axioms GaloisGroups.exists_tupleSep_cauchyBound
#print axioms GaloisGroups.tuplePhi_smul
#print axioms GaloisGroups.tupleSep_labelRoot
#print axioms GaloisGroups.exists_tuplePhi_injective
#print axioms GaloisGroups.lemma_2_5_tuples

-- E2E, precision (§2.1) and the interpolation of §3.3
#print axioms GaloisGroups.exists_conj_sub_eq
#print axioms GaloisGroups.conj_sub_mem_image
#print axioms GaloisGroups.natDegree_minpoly_sub_le
#print axioms GaloisGroups.natDegree_minpoly_sub_lt
#print axioms GaloisGroups.norm_multiset_prod_le_pow
#print axioms GaloisGroups.one_le_norm_sub_mul
#print axioms GaloisGroups.separation
#print axioms GaloisGroups.separation_of_card_le
#print axioms GaloisGroups.conjClosed_iff_galStable
#print axioms GaloisGroups.norm_prod_le_pow_card
#print axioms GaloisGroups.choose_mul_pow_le_one_add_pow
#print axioms GaloisGroups.norm_coeff_prod_X_sub_C_le
#print axioms GaloisGroups.prod_rootFinset_minpoly
#print axioms GaloisGroups.exists_int_poly_eq_prod
#print axioms GaloisGroups.exists_int_poly_coeff_le
#print axioms GaloisGroups.int_poly_unique
#print axioms GaloisGroups.round_eq_of_abs_sub_lt
#print axioms GaloisGroups.roundC_eq_of_norm_sub_lt
#print axioms GaloisGroups.coeff_roundPoly
#print axioms GaloisGroups.roundPoly_eq
#print axioms GaloisGroups.eq_of_norm_sub_lt_half
#print axioms GaloisGroups.existsUnique_near
#print axioms GaloisGroups.eq_iff_norm_approx_lt
#print axioms GaloisGroups.eq_iff_norm_approx_lt_of_conjClosed
#print axioms GaloisGroups.existsUnique_near_of_conjClosed
#print axioms GaloisGroups.two_zpow_neg_le_sep_div_four
#print axioms GaloisGroups.norm_prod_sub_prod_le
#print axioms GaloisGroups.choose_mul_pow_sub_le
#print axioms GaloisGroups.norm_coeff_prod_X_sub_C_sub_le
#print axioms GaloisGroups.pow_succ_sub_pow_succ_le
#print axioms GaloisGroups.roundPoly_prod_eq
#print axioms GaloisGroups.exists_int_poly_roundPoly_eq
#print axioms GaloisGroups.one_add_pow_sub_le
#print axioms GaloisGroups.norm_prod_pow_sub_prod_pow_le
#print axioms GaloisGroups.norm_eval_sub_eval_le
#print axioms GaloisGroups.pan_eval_eq_iff
#print axioms GaloisGroups.isIntegral_gen
#print axioms GaloisGroups.isIntegral_of_mem_adjoin
#print axioms GaloisGroups.exists_aeval_eq_powerBasis_discr_smul
#print axioms GaloisGroups.discr_eq_sign_mul_prod_eval_derivative
#print axioms GaloisGroups.algebraMap_discr_powerBasis
#print axioms GaloisGroups.discr_powerBasis_eq_discr_minpoly
#print axioms GaloisGroups.exists_unique_discr_mul
#print axioms GaloisGroups.aeval_conj_eq
#print axioms GaloisGroups.natDegree_minpoly_eq_card
#print axioms GaloisGroups.map_eq_interpolate
#print axioms GaloisGroups.interpolation_of_conjugates
#print axioms GaloisGroups.roundPoly_eq_of_interpolate

-- E2E, Cameron branch: Lemma 3.2
#print axioms GaloisGroups.recog_sound
#print axioms GaloisGroups.recog_succ_eq
#print axioms GaloisGroups.recog_eq_of_le
#print axioms GaloisGroups.recog_iso
#print axioms GaloisGroups.FGraph.edgeOK_iff
#print axioms GaloisGroups.recog_johnson
#print axioms GaloisGroups.johnsonRecognize_iso
#print axioms GaloisGroups.johnsonRecognize_aut
#print axioms GaloisGroups.johnsonRecognize_sound
#print axioms GaloisGroups.johnsonRecognize_sound'
#print axioms GaloisGroups.johnsonRecognize_of_iso

-- E2E, Cameron branch: Lemma 2.9 (c), first statement
#print axioms GaloisGroups.johnson_aut_induced
#print axioms GaloisGroups.card_family_of_iso

-- E2E, Cameron branch: Lemma 2.9 (b), (c)
#print axioms GaloisGroups.johnson_connected
#print axioms GaloisGroups.johnson_isPrimeGraph
#print axioms GaloisGroups.aut_johnsonPow
#print axioms GaloisGroups.wreathAut_apply

-- E2E, Cameron branch: Proposition 3.3
#print axioms GaloisGroups.structureAlg_sound
#print axioms GaloisGroups.structureAlg_complete
#print axioms GaloisGroups.ProductStructure.aut_eq_wreath
#print axioms GaloisGroups.ProductStructure.wreathAutOf_apply
#print axioms GaloisGroups.ProductStructure.aut_W

-- E2E, Cameron branch: S_m wr S_r
#print axioms GaloisGroups.Wr.conj_inl
#print axioms GaloisGroups.Wr.blockAct_mul
#print axioms GaloisGroups.Wr.blockAct_injective
#print axioms GaloisGroups.Wr.mem_altBase

-- E2E, Cameron branch: Lemma 3.5
#print axioms GaloisGroups.conds_of_altBase_le
#print axioms GaloisGroups.not_linked
#print axioms GaloisGroups.altBase_le_of_conds
#print axioms GaloisGroups.certify_iff

-- E2E, Cameron branch: Lemma 3.6
#print axioms GaloisGroups.Wr.ker_signHom
#print axioms GaloisGroups.SWr.symAct_mul
#print axioms GaloisGroups.SWr.symAct_injective
#print axioms GaloisGroups.Wr.symAct_signHom
#print axioms GaloisGroups.Wr.symAct_trivial_iff
#print axioms GaloisGroups.Wr.eq_comap_map_signHom
#print axioms GaloisGroups.Wr.card_altBase
#print axioms GaloisGroups.Wr.card_eq_of_altBase_le
#print axioms GaloisGroups.Wr.eq_closure_sup_ker
#print axioms GaloisGroups.Wr.altBase_eq_closure
#print axioms GaloisGroups.sqrtD_comp_perm
#print axioms GaloisGroups.ringHom_sqrtD
#print axioms GaloisGroups.exists_lambda

-- E2E, Cameron branch: Algorithm 3.7, Theorem 3.8, Theorem 1.1
#print axioms GaloisGroups.Wr.prodAct_mul
#print axioms GaloisGroups.Wr.prodAct_injective
#print axioms GaloisGroups.ProductStructure.toPerm_mem_aut
#print axioms GaloisGroups.ProductStructure.toPerm_injective
#print axioms GaloisGroups.ProductStructure.aut_mem_range_toPerm
#print axioms GaloisGroups.ProductStructure.map_pull
#print axioms GaloisGroups.ProductStructure.cameronBranch_correct
#print axioms GaloisGroups.altBase_map_eq
#print axioms GaloisGroups.cameronBranch_passes
#print axioms GaloisGroups.johnsonPow_edge_nonedge
#print axioms GaloisGroups.johnsonPow_not_twoTransitive
#print axioms GaloisGroups.five_pow_le
#print axioms GaloisGroups.pow_factorial_lt
#print axioms GaloisGroups.cameron_small_m_bound

-- E2E, Cameron branch: Theorem 2.7 (Maróti) consequences, opening of §3, step 6 of Theorem A
#print axioms GaloisGroups.card_wr
#print axioms GaloisGroups.card_le_of_isCameron
#print axioms GaloisGroups.prod_sub_pow_lt
#print axioms GaloisGroups.large_order_giant_or_cameron

-- E2E, Cameron branch: Lemma 3.1 (a) for pull G
#print axioms GaloisGroups.productForm_unique
#print axioms GaloisGroups.ProductStructure.topTransitive_pull
#print axioms GaloisGroups.ProductStructure.certify_iff_of_primitive
#print axioms GaloisGroups.ProductStructure.cameronBranch_correct_of_primitive

-- E2E, Cameron branch: Lemma 3.1 (b)
#print axioms GaloisGroups.gammaJ_invariant
#print axioms GaloisGroups.gammaJ_orbital

-- E2E, interface: Prog
#print axioms GaloisGroups.E2E.Prog.run_bind
#print axioms GaloisGroups.E2E.Prog.cost_bind
#print axioms GaloisGroups.E2E.Prog.queries_bind
#print axioms GaloisGroups.E2E.Prog.allQ_bind
#print axioms GaloisGroups.E2E.Prog.run_map
#print axioms GaloisGroups.E2E.Prog.cost_map
#print axioms GaloisGroups.E2E.Prog.cost_le_of_query_le
#print axioms GaloisGroups.E2E.Prog.cost_le_of_forall_query_le
#print axioms GaloisGroups.E2E.Prog.cost_mono
#print axioms GaloisGroups.E2E.Prog.run_mapM
#print axioms GaloisGroups.E2E.Prog.cost_mapM
#print axioms GaloisGroups.E2E.Prog.cost_mapM_le
#print axioms GaloisGroups.E2E.Prog.cost_foldlM_le
#print axioms GaloisGroups.E2E.Prog.cost_forIn_le
#print axioms GaloisGroups.E2E.Prog.run_lift
#print axioms GaloisGroups.E2E.Prog.cost_lift
#print axioms GaloisGroups.E2E.Prog.instLawfulMonad

-- E2E, interface: Labels
#print axioms GaloisGroups.E2E.galLab_eq_map
#print axioms GaloisGroups.E2E.mem_galLab_iff
#print axioms GaloisGroups.E2E.card_galLab
#print axioms GaloisGroups.E2E.galLab_relabel
#print axioms GaloisGroups.E2E.isPrimitiveGal_iff
#print axioms GaloisGroups.E2E.isKTransitiveGal_iff
#print axioms GaloisGroups.E2E.exists_labelling
#print axioms GaloisGroups.E2E.galLab_isPretransitive
#print axioms GaloisGroups.E2E.aeval_rootElt
#print axioms GaloisGroups.E2E.residue_isRoot

-- E2E, interface: ClassicalDefs (subgroup closure proofs are inside the definitions)
#print axioms GaloisGroups.E2E.mem_wreathProd
#print axioms GaloisGroups.E2E.mem_baseGroup
#print axioms GaloisGroups.E2E.baseGroup_le_productGroup
#print axioms GaloisGroups.E2E.productGroup_mono
#print axioms GaloisGroups.E2E.SLV_le_GLV
#print axioms GaloisGroups.E2E.GLV_le_GammaL
#print axioms GaloisGroups.E2E.GammaL_map_zero
#print axioms GaloisGroups.E2E.Sp_le_GLV
#print axioms GaloisGroups.E2E.PSL
#print axioms GaloisGroups.E2E.PGammaL
#print axioms GaloisGroups.E2E.AGammaL
#print axioms GaloisGroups.E2E.PGammaLhyp
#print axioms GaloisGroups.E2E.Sp2dOmega

-- E2E, interface: Data
#print axioms GaloisGroups.E2E.NFData.gen_mem_nearRoots
#print axioms GaloisGroups.E2E.eltVal_mem
#print axioms GaloisGroups.E2E.NFPoly.map_toK

-- E2E, interface: Literature, Cheb, Oracles, Contracts, Statements (definitions)
#print axioms GaloisGroups.E2E.Literature
#print axioms GaloisGroups.E2E.AnalyticLiterature
#print axioms GaloisGroups.E2E.Level0Spec
#print axioms GaloisGroups.E2E.LabelledBy.unique
#print axioms GaloisGroups.E2E.stdSymp
#print axioms GaloisGroups.E2E.Prop13Spec
#print axioms GaloisGroups.E2E.TheoremA
#print axioms GaloisGroups.E2E.Theorem11
#print axioms GaloisGroups.E2E.TheoremA4
#print axioms GaloisGroups.E2E.TheoremB
#print axioms GaloisGroups.E2E.TheoremC2

-- E2E, interface: Sanity
#print axioms GaloisGroups.E2E.coordPerm_mem_wreathProd
#print axioms GaloisGroups.E2E.wreathProd_one_eq_top
#print axioms GaloisGroups.E2E.isCameron_cameronTop
#print axioms GaloisGroups.E2E.card_kset_five_two
#print axioms GaloisGroups.E2E.sixTransitive_top
#print axioms GaloisGroups.E2E.NFData.rat_valid
#print axioms GaloisGroups.E2E.NFData.rat_field
#print axioms GaloisGroups.E2E.card_GLV_F2_three
#print axioms GaloisGroups.E2E.SLV_eq_GLV_F2
#print axioms GaloisGroups.E2E.card_projImage_F2
#print axioms GaloisGroups.E2E.card_PSL_F2_three
#print axioms GaloisGroups.E2E.AGL_eq_repo
#print axioms GaloisGroups.E2E.omegaPlusOne
#print axioms GaloisGroups.E2E.omegaMinusOne

-- E2E, quadratic towers: Corollary 6.1: Kummer duality, level parities, the three statements, the independence test
#print axioms GaloisGroups.kummerEquiv
#print axioms GaloisGroups.kummer_quadratic_duality
#print axioms GaloisGroups.kummerHom_surjective
#print axioms GaloisGroups.kummerHom_ker
#print axioms GaloisGroups.exists_isSquare_mul_prod_of_card_le
#print axioms GaloisGroups.mem_wreathW_iff_isTreeAut
#print axioms GaloisGroups.card_wreathW
#print axioms GaloisGroups.eq_parityChar
#print axioms GaloisGroups.parityChar_injective
#print axioms GaloisGroups.card_hom_wreathW
#print axioms GaloisGroups.abelianization_W
#print axioms GaloisGroups.cor61_norm
#print axioms GaloisGroups.cor61_level
#print axioms GaloisGroups.sqIndep_succ
#print axioms GaloisGroups.cor61_maximal
#print axioms GaloisGroups.cor61
#print axioms GaloisGroups.isSquare_prod_pow_iff
#print axioms GaloisGroups.exists_nonsquare_base
#print axioms GaloisGroups.isSquare_prod_D_iff
#print axioms GaloisGroups.cor61_test

-- E2E, quadratic towers: Theorem 6.4
#print axioms GaloisGroups.H2π_eq_zero_iff_isCoboundaryT
#print axioms GaloisGroups.shaCycZero_multiplicative_iff
#print axioms GaloisGroups.shaCycZero_of_elementary
#print axioms GaloisGroups.detects_pair_comp
#print axioms GaloisGroups.detects_elementary_wreathW
#print axioms GaloisGroups.shaCycZero_of_detects
#print axioms GaloisGroups.sha_W
#print axioms GaloisGroups.shaCycZero_of_cyclic'
#print axioms GaloisGroups.not_shaCycZero_prod
#print axioms GaloisGroups.isCoboundaryOnT_zpowers_of_sum
#print axioms GaloisGroups.pow_four_eq_one_of_conj
#print axioms GaloisGroups.sha_Q8

-- E2E, quadratic towers: Theorem B (a)
#print axioms GaloisGroups.invariant_lattice'
#print axioms GaloisGroups.alternating3_lattice
#print axioms GaloisGroups.relationModule_lattice
#print axioms GaloisGroups.finrank_adjoin_sqrt
#print axioms GaloisGroups.theoremB_a

-- E2E, quadratic towers: Theorem C2 (3)
#print axioms GaloisGroups.Li_ge
#print axioms GaloisGroups.li_dominates
#print axioms GaloisGroups.primeSum_approx
#print axioms GaloisGroups.certC2_exists

-- E2E, quadratic towers: Theorem 6.2 (b), (c)
#print axioms GaloisGroups.thm62b_reduction
#print axioms GaloisGroups.gammaS_mem_fixedField
#print axioms GaloisGroups.thm62b_kummer
#print axioms GaloisGroups.thm62b
#print axioms GaloisGroups.thm62c_iterate
#print axioms GaloisGroups.thm62c_two_pow_lt
#print axioms GaloisGroups.thm62c_tS_bound
#print axioms GaloisGroups.index_truncKer_le
#print axioms GaloisGroups.index_stabW_le
#print axioms GaloisGroups.finrank_fieldS_le
#print axioms GaloisGroups.truncKer_normal
#print axioms GaloisGroups.closure_deepFlips
#print axioms GaloisGroups.eq_deepChar
#print axioms GaloisGroups.deepChar_coeff_eq
#print axioms GaloisGroups.deepPar_conj
#print axioms GaloisGroups.exists_stab_topMap
#print axioms GaloisGroups.card_hom_trivial_on_le
#print axioms GaloisGroups.card_hom_stabW_le
#print axioms GaloisGroups.thm62b_tS

-- E2E, quadratic towers: Setting of Section 6
#print axioms GaloisGroups.isTreeAut_of_prefix
#print axioms GaloisGroups.perm_mem_wreathW_of_levels
#print axioms GaloisGroups.tower_gal_le_W
#print axioms GaloisGroups.tower_order

-- E2E, classical groups: Orders
#print axioms GaloisGroups.E2E.card_GLV
#print axioms GaloisGroups.E2E.card_SLV_mul
#print axioms GaloisGroups.E2E.card_ringAut
#print axioms GaloisGroups.E2E.card_ringAut_galoisField
#print axioms GaloisGroups.E2E.mem_ker_gammaSigma
#print axioms GaloisGroups.E2E.gammaSigma_surjective
#print axioms GaloisGroups.E2E.card_GammaL
#print axioms GaloisGroups.E2E.projImage_eq_map
#print axioms GaloisGroups.E2E.scalarHom_mem_SLV_iff
#print axioms GaloisGroups.E2E.card_PGammaL_mul_le
#print axioms GaloisGroups.E2E.card_PGL_mul_le
#print axioms GaloisGroups.E2E.card_PGammaL_mul_le_prod
#print axioms GaloisGroups.E2E.card_PGammaL_two_le
#print axioms GaloisGroups.E2E.card_affineImage
#print axioms GaloisGroups.E2E.card_AGL
#print axioms GaloisGroups.E2E.card_ASL
#print axioms GaloisGroups.E2E.card_AGammaL
#print axioms GaloisGroups.E2E.card_GammaSp_le
#print axioms GaloisGroups.E2E.SLV_inf_ker_projHom
#print axioms GaloisGroups.E2E.card_PSL_mul_rootsOfUnity
#print axioms GaloisGroups.E2E.card_rootsOfUnity_finiteField
#print axioms GaloisGroups.E2E.card_PSL_mul
#print axioms GaloisGroups.E2E.classicalOrders_proof

-- E2E, classical groups: Transitivity
#print axioms GaloisGroups.E2E.exists_GL_map_family
#print axioms GaloisGroups.E2E.exists_SL_map_family
#print axioms GaloisGroups.E2E.exists_SL_map_family_of_ne_top
#print axioms GaloisGroups.E2E.SL_transitive_independent_pairs
#print axioms GaloisGroups.E2E.PSL_transitive_noncollinear_triples
#print axioms GaloisGroups.E2E.Sp_orbits_pairs

-- E2E, classical groups: Transvections
#print axioms GaloisGroups.E2E.elemTransv_apply
#print axioms GaloisGroups.E2E.mem_elemTransvections_iff
#print axioms GaloisGroups.E2E.slPerm_diag2n
#print axioms GaloisGroups.E2E.SLV_eq_closure_elemTransvections
#print axioms GaloisGroups.E2E.SLV_eq_closure_transvections
#print axioms GaloisGroups.E2E.conj_mem_transvections
#print axioms GaloisGroups.E2E.SLV_normal_GammaL
#print axioms GaloisGroups.E2E.Sp_eq_closure_symplecticTransvections

-- E2E, classical groups: OuterQuotient
#print axioms GaloisGroups.E2E.ringAut_mul_comm
#print axioms GaloisGroups.E2E.derivedSeries_GammaL_two_le
#print axioms GaloisGroups.E2E.index_SL_GammaL
#print axioms GaloisGroups.E2E.PSL_normal_PGammaL
#print axioms GaloisGroups.E2E.derivedSeries_PGammaL_two_le
#print axioms GaloisGroups.E2E.index_PSL_PGammaL_le
#print axioms GaloisGroups.E2E.gcd_mul_le
#print axioms GaloisGroups.E2E.ASL_normal_AGammaL
#print axioms GaloisGroups.E2E.derivedSeries_AGammaL_two_le
#print axioms GaloisGroups.E2E.index_ASL_AGammaL
#print axioms GaloisGroups.E2E.outerQuotient_proof

-- E2E, classical groups: ElementOrders
#print axioms GaloisGroups.E2E.orderOf_linearEquiv_le
#print axioms GaloisGroups.E2E.orderOf_GammaL_le
#print axioms GaloisGroups.E2E.orderOf_PGammaL_le
#print axioms GaloisGroups.E2E.orderOf_AGammaL_le
#print axioms GaloisGroups.E2E.elementOrderBound_proof

-- E2E, classical groups: QuadForms
#print axioms GaloisGroups.E2E.formOf_surjective
#print axioms GaloisGroups.E2E.zeroCount_formOf
#print axioms GaloisGroups.E2E.card_Q0_zero
#print axioms GaloisGroups.E2E.card_Q0_one
#print axioms GaloisGroups.E2E.card_omegaPlus
#print axioms GaloisGroups.E2E.card_omegaMinus
#print axioms GaloisGroups.E2E.omegaAct_injective
#print axioms GaloisGroups.E2E.card_Sp2dOmega
#print axioms GaloisGroups.E2E.quadFormFacts

-- E2E, classical groups: Contracts
#print axioms GaloisGroups.E2E.classicalOrders
#print axioms GaloisGroups.E2E.elementOrderBound
#print axioms GaloisGroups.E2E.classicalTransitivity'
#print axioms GaloisGroups.E2E.outerQuotientSpec'

-- E2E, classical groups: Counting
#print axioms GaloisGroups.E2E.card_fiber_B
#print axioms GaloisGroups.E2E.pow_add_le_pow

-- E2E, classical groups: Hyperplanes
#print axioms GaloisGroups.E2E.phiEquiv
#print axioms GaloisGroups.E2E.exists_dual_GammaL
#print axioms GaloisGroups.E2E.hyperplane_action_iso
#print axioms GaloisGroups.E2E.classicalTransitivity
#print axioms GaloisGroups.E2E.outerQuotientSpec

-- E2E, three-transitive branch: Proposition 4.1 (D.1)
#print axioms GaloisGroups.E2E.affine_coords
#print axioms GaloisGroups.E2E.map_eq_AGL_of
#print axioms GaloisGroups.E2E.not_two_trans_odd
#print axioms GaloisGroups.E2E.GL_le_of_hering
#print axioms GaloisGroups.E2E.affine_case
#print axioms GaloisGroups.E2E.almostSimple_case
#print axioms GaloisGroups.E2E.prop41

-- E2E, three-transitive branch: D.7
#print axioms GaloisGroups.E2E.AGL_le_alternating
#print axioms GaloisGroups.E2E.not_isGiant_of_le_AGL
#print axioms GaloisGroups.E2E.exp_eq_one_of_pow_add_one
#print axioms GaloisGroups.E2E.exists_odd_of_sharp
#print axioms GaloisGroups.E2E.affineThreeTransitiveIsFull_of_five_le

-- E2E, three-transitive branch: Algorithm 4.3 (D.4-D.6, D.8)
#print axioms GaloisGroups.E2E.closure_stdGens
#print axioms GaloisGroups.E2E.genGroup_giantGens
#print axioms GaloisGroups.E2E.threeTrans_iff_stab
#print axioms GaloisGroups.E2E.genGroup_aglGens
#print axioms GaloisGroups.E2E.checks_of_AGL
#print axioms GaloisGroups.E2E.isCompletion_complTable
#print axioms GaloisGroups.E2E.algA3_correct
#print axioms GaloisGroups.E2E.algA3_cost
#print axioms GaloisGroups.E2E.a3BranchSpec_proof
#print axioms GaloisGroups.E2E.mem_stdGens
#print axioms GaloisGroups.E2E.mem_swapGens
#print axioms GaloisGroups.E2E.mem_dswapGens
#print axioms GaloisGroups.E2E.greedyBasis_spec
#print axioms GaloisGroups.E2E.encode_bijective
#print axioms GaloisGroups.E2E.encEquiv?_spec

-- E2E, three-transitive branch: Contracts2 and Statements2
#print axioms GaloisGroups.E2E.algA3_isA3BranchAlg
#print axioms GaloisGroups.E2E.threeTrans_map_iff
#print axioms GaloisGroups.E2E.thmA3Prog_isTheoremA3Alg

-- E2E, cost model: SLP.lean
#print axioms GaloisGroups.E2E.SLPGate.eval_map
#print axioms GaloisGroups.E2E.SLP.values_map
#print axioms GaloisGroups.E2E.SLP.eval_map
#print axioms GaloisGroups.E2E.SLP.eval_relabel
#print axioms GaloisGroups.E2E.SLP.aeval_toMvPolynomial
#print axioms GaloisGroups.E2E.SLP.eval_toMvPolynomial
#print axioms GaloisGroups.E2E.SLP.toMvPolynomial_relabel
#print axioms GaloisGroups.E2E.abs_roundGrid_sub
#print axioms GaloisGroups.E2E.norm_toC_roundC_sub
#print axioms GaloisGroups.E2E.norm_mul_sub_mul_le
#print axioms GaloisGroups.E2E.SLP.gate_err
#print axioms GaloisGroups.E2E.SLP.scan_err
#print axioms GaloisGroups.E2E.SLP.norm_evalApprox_sub_eval_le
#print axioms GaloisGroups.E2E.SLP.abs_le_two_pow_bitLen
#print axioms GaloisGroups.E2E.SLP.scan_mag
#print axioms GaloisGroups.E2E.SLP.norm_values_le
#print axioms GaloisGroups.E2E.SLP.norm_evalApprox_sub_eval_le_of_size
#print axioms GaloisGroups.E2E.SLP.scan_mag_deg
#print axioms GaloisGroups.E2E.SLP.norm_values_le_deg
#print axioms GaloisGroups.E2E.SLP.norm_evalApprox_sub_eval_le_of_deg
#print axioms GaloisGroups.E2E.SLP.den_roundGrid_dvd
#print axioms GaloisGroups.E2E.SLP.den_dvd_of_mem_approxValues

-- E2E, cost model: Contracts2.lean
#print axioms GaloisGroups.E2E.slpVal_eq_exprVal
#print axioms GaloisGroups.E2E.slpVal_relabel
#print axioms GaloisGroups.E2E.slpVal_relabel_eq_exprVal_rename
#print axioms GaloisGroups.E2E.genGroup_eq_and_card_of_elements
#print axioms GaloisGroups.E2E.run_landauCap_of_le
#print axioms GaloisGroups.E2E.cost_landauCap_le
#print axioms GaloisGroups.E2E.stabOrbitsSpec_of
#print axioms GaloisGroups.E2E.resolventOrbitsSpec_of
#print axioms GaloisGroups.E2E.resolventTupleOrbitsSpec_of
#print axioms GaloisGroups.E2E.giantTestSpec_of
#print axioms GaloisGroups.E2E.giantTestRelSpec_of
#print axioms GaloisGroups.E2E.symPolySpec_of
#print axioms GaloisGroups.E2E.matchLabelSpec_of
#print axioms GaloisGroups.E2E.landauLabSpec_of
#print axioms GaloisGroups.E2E.landauLabRelSpec_of
#print axioms GaloisGroups.E2E.primitivityTestSpec_of
#print axioms GaloisGroups.E2E.cameronBranchSpec_of
#print axioms GaloisGroups.E2E.a3BranchSpec_of
#print axioms GaloisGroups.E2E.recognitionSpec'_of
#print axioms GaloisGroups.E2E.outerSpec_of
#print axioms GaloisGroups.E2E.thmBSpec_of

-- E2E, cost model: Statements2.lean
#print axioms GaloisGroups.E2E.isTheoremAAlg_of
#print axioms GaloisGroups.E2E.theoremA_of
#print axioms GaloisGroups.E2E.primitiveAlgorithmSized_of
#print axioms GaloisGroups.E2E.theorem11_of
#print axioms GaloisGroups.E2E.theoremA3_of
#print axioms GaloisGroups.E2E.theoremA4_of
#print axioms GaloisGroups.E2E.prop12_of
#print axioms GaloisGroups.E2E.prop13_of
#print axioms GaloisGroups.E2E.theoremB_of
#print axioms GaloisGroups.E2E.PaperAlgorithms.statements

-- E2E, cost model: computable definitions of the package

-- E2E, cost model: the approximate evaluation runs: `X_0^2 - 2` at `1.4142` with precision `2^{-20}`

-- E2E, number theory
#print axioms GaloisGroups.E2E.NumberTheory.minimalPeriod_pow_card
#print axioms GaloisGroups.E2E.NumberTheory.reduceRootEquiv
#print axioms GaloisGroups.E2E.NumberTheory.frob_minimalPeriod
#print axioms GaloisGroups.E2E.NumberTheory.frob_fixed_iff
#print axioms GaloisGroups.E2E.NumberTheory.card_frob_fixed
#print axioms GaloisGroups.E2E.NumberTheory.frob_minimalPeriod_of_irreducible
#print axioms GaloisGroups.E2E.NumberTheory.isCycle_of_minimalPeriod_eq_card
#print axioms GaloisGroups.E2E.NumberTheory.isSwap_of_natCard_fixed
#print axioms GaloisGroups.E2E.NumberTheory.separable_map_of_discr
#print axioms GaloisGroups.E2E.NumberTheory.nodup_map_mk_of_discr
#print axioms GaloisGroups.E2E.NumberTheory.aeval_mk_eq_zero_iff_of_dvd
#print axioms GaloisGroups.E2E.NumberTheory.card_aroots_ringOfIntegers
#print axioms GaloisGroups.E2E.NumberTheory.natCard_rootSet_residue_int
#print axioms GaloisGroups.E2E.NumberTheory.exists_prime_over_int
#print axioms GaloisGroups.E2E.NumberTheory.exists_gal_natCard_fixed
#print axioms GaloisGroups.E2E.NumberTheory.certificate_labelled
#print axioms GaloisGroups.E2E.NumberTheory.galois_not_solvable_of_certificate
#print axioms GaloisGroups.E2E.NumberTheory.inertia_eq_bot
#print axioms GaloisGroups.E2E.NumberTheory.ramificationIdx_eq_one_of_not_dvd_discr
#print axioms GaloisGroups.E2E.NumberTheory.not_dvd_discr_of_not_dvd_discr_poly
#print axioms GaloisGroups.E2E.NumberTheory.primeFactors_discr_subset
#print axioms GaloisGroups.E2E.NumberTheory.serre_bound_poly
#print axioms GaloisGroups.E2E.NumberTheory.serre_bound_log_discr
#print axioms GaloisGroups.E2E.NumberTheory.exists_chebPrime
#print axioms GaloisGroups.E2E.NumberTheory.frobenius_exists_below
#print axioms GaloisGroups.E2E.NumberTheory.sub_mem_pow_of_aeval_mem
#print axioms GaloisGroups.E2E.NumberTheory.newton_step
#print axioms GaloisGroups.E2E.NumberTheory.henselLift_spec
#print axioms GaloisGroups.E2E.NumberTheory.henselLift_eq_root
#print axioms GaloisGroups.E2E.NumberTheory.exists_frob_mem_residueGroup
#print axioms GaloisGroups.E2E.NumberTheory.reading_eq_conj
#print axioms GaloisGroups.E2E.NumberTheory.reading_mem
#print axioms GaloisGroups.E2E.NumberTheory.zpowers_conj_eq_of_isCyclic
#print axioms GaloisGroups.E2E.NumberTheory.readings_field_part
#print axioms GaloisGroups.E2E.NumberTheory.readings_linear_part
#print axioms GaloisGroups.E2E.NumberTheory.inf_eq_comap_inf
#print axioms GaloisGroups.E2E.NumberTheory.outer_eq
#print axioms GaloisGroups.E2E.NumberTheory.discr_map_ne_zero_of_separable
#print axioms GaloisGroups.E2E.NumberTheory.relRootSetEquiv
#print axioms GaloisGroups.E2E.NumberTheory.card_aroots_relRingOfIntegers
#print axioms GaloisGroups.E2E.NumberTheory.exists_prime_over_rel
#print axioms GaloisGroups.E2E.NumberTheory.galActionHom_surjective_of_frob
#print axioms GaloisGroups.E2E.NumberTheory.partition_parts_eq_of_count
#print axioms GaloisGroups.E2E.NumberTheory.count_factor_degrees_mul
#print axioms GaloisGroups.E2E.NumberTheory.partition_eq_normalizedFactors
#print axioms GaloisGroups.E2E.NumberTheory.frobLab_partition
#print axioms GaloisGroups.E2E.NumberTheory.rootRingToO_smul
#print axioms GaloisGroups.E2E.NumberTheory.exists_frobLab
#print axioms GaloisGroups.E2E.NumberTheory.frobCycleType
#print axioms GaloisGroups.E2E.NumberTheory.natAbs_discr_le
#print axioms GaloisGroups.E2E.NumberTheory.log_natAbs_discr_le
#print axioms GaloisGroups.E2E.NumberTheory.under_eq_span_absNorm
#print axioms GaloisGroups.E2E.NumberTheory.eq_of_absNorm_eq
#print axioms GaloisGroups.E2E.NumberTheory.exists_rational_frob_prime
#print axioms GaloisGroups.E2E.NumberTheory.isFrobLab_of_frob
#print axioms GaloisGroups.E2E.NumberTheory.restrict_frob
#print axioms GaloisGroups.E2E.NumberTheory.frob_unique_of_unramified
#print axioms GaloisGroups.E2E.NumberTheory.exists_frob_mod_normal
#print axioms GaloisGroups.E2E.NumberTheory.exists_frobLab_mod_normal
#print axioms GaloisGroups.E2E.NumberTheory.choose_x
#print axioms GaloisGroups.E2E.NumberTheory.log_discr_le_six_sq
#print axioms GaloisGroups.E2E.NumberTheory.chebScanQuot
#print axioms GaloisGroups.E2E.NumberTheory.card_degOne_monicFactorsMod
#print axioms GaloisGroups.E2E.NumberTheory.card_degOne_primesOver
#print axioms GaloisGroups.E2E.NumberTheory.conj_baseElt_update
#print axioms GaloisGroups.E2E.NumberTheory.alternating_base_le
#print axioms GaloisGroups.E2E.NumberTheory.prop12_primitive
#print axioms GaloisGroups.E2E.NumberTheory.ramificationIdx_inertiaField_eq_one
#print axioms GaloisGroups.E2E.NumberTheory.algebraMap_not_mem_sq
#print axioms GaloisGroups.E2E.NumberTheory.root_mem_of_isEisensteinAt
#print axioms GaloisGroups.E2E.NumberTheory.exists_inertia_moves_root
#print axioms GaloisGroups.E2E.NumberTheory.chebPrimes_self
#print axioms GaloisGroups.E2E.NumberTheory.fswComponents_of_fsw
#print axioms GaloisGroups.E2E.NumberTheory.finrank_mul_log_absDisc_le
#print axioms GaloisGroups.E2E.NumberTheory.discComponents_of_serre
#print axioms GaloisGroups.E2E.NumberTheory.certC2_of_literature
#print axioms GaloisGroups.E2E.NumberTheory.resultant_derivative_eq_prod
#print axioms GaloisGroups.E2E.NumberTheory.algebraMap_norm_aeval_gen
#print axioms GaloisGroups.E2E.NumberTheory.discr_powerBasis_eq_discr
#print axioms GaloisGroups.E2E.NumberTheory.discr_mem_conductor
#print axioms GaloisGroups.E2E.NumberTheory.exponent_dvd_discr
#print axioms GaloisGroups.E2E.NumberTheory.not_dvd_exponent_of_not_dvd_discr
#print axioms GaloisGroups.E2E.NumberTheory.frob_pow_congr
#print axioms GaloisGroups.E2E.NumberTheory.inertiaDeg_le_orderOf
#print axioms GaloisGroups.E2E.NumberTheory.frob_smul_eq
#print axioms GaloisGroups.E2E.NumberTheory.stabilizer_eq_zpowers
#print axioms GaloisGroups.E2E.NumberTheory.card_stabilizer_fixedField
#print axioms GaloisGroups.E2E.NumberTheory.inertiaDeg_under_fixedField_eq_one_iff
#print axioms GaloisGroups.E2E.NumberTheory.under_smul_of_mem
#print axioms GaloisGroups.E2E.NumberTheory.frob_conj
#print axioms GaloisGroups.E2E.NumberTheory.inertiaDeg_under_conj_eq_one_iff
#print axioms GaloisGroups.E2E.NumberTheory.smul_mk_eq_iff
#print axioms GaloisGroups.E2E.NumberTheory.card_degOne_eq_card_fixed
#print axioms GaloisGroups.E2E.NumberTheory.finrank_fixedField_eq_index
#print axioms GaloisGroups.E2E.NumberTheory.exists_smul_under_eq
#print axioms GaloisGroups.E2E.NumberTheory.card_primesAbove_le
#print axioms GaloisGroups.E2E.NumberTheory.mem_primesAbove
#print axioms GaloisGroups.E2E.NumberTheory.absNorm_eq_pow_of_mem
#print axioms GaloisGroups.E2E.NumberTheory.exists_prime_mem
#print axioms GaloisGroups.E2E.NumberTheory.abs_sum_fixed_sub_primeCount_le
#print axioms GaloisGroups.E2E.NumberTheory.natCard_fixed_orbit_eq
#print axioms GaloisGroups.E2E.NumberTheory.natCard_fixed_eq_sum_orbits
#print axioms GaloisGroups.E2E.NumberTheory.fswComponents_of_partA
#print axioms GaloisGroups.E2E.NumberTheory.certC2_of_constant
#print axioms GaloisGroups.E2E.NumberTheory.natCard_fixed_of_frob
#print axioms GaloisGroups.E2E.NumberTheory.rootCountMod_eq_natCard
#print axioms GaloisGroups.E2E.NumberTheory.two_le_natAbs_discr
#print axioms GaloisGroups.E2E.NumberTheory.descFactorial_fixCount_eq
#print axioms GaloisGroups.E2E.NumberTheory.exists_kPointFieldsIn
#print axioms GaloisGroups.E2E.NumberTheory.c2_of_cert
#print axioms GaloisGroups.E2E.NumberTheory.c2SpecDelta
#print axioms GaloisGroups.E2E.NumberTheory.c2Spec_of_uniform
#print axioms GaloisGroups.E2E.NumberTheory.discr_dvd_of_powerBasis
#print axioms GaloisGroups.E2E.NumberTheory.discr_dvd_discr_minpoly
#print axioms GaloisGroups.E2E.NumberTheory.natAbs_discr_le_natAbs_discr_minpoly
#print axioms GaloisGroups.E2E.NumberTheory.exists_frobData
#print axioms GaloisGroups.E2E.NumberTheory.primeSet_finite
#print axioms GaloisGroups.E2E.NumberTheory.chebPrimes_self_subset
#print axioms GaloisGroups.E2E.NumberTheory.ncard_dyadic
#print axioms GaloisGroups.E2E.NumberTheory.choose_x_e3
#print axioms GaloisGroups.E2E.NumberTheory.absDisc_fixedField_adjoin
#print axioms GaloisGroups.E2E.NumberTheory.ncard_dyadic_sdiff_good_le
#print axioms GaloisGroups.E2E.NumberTheory.goodSet_norm
#print axioms GaloisGroups.E2E.NumberTheory.exists_three_primes
#print axioms GaloisGroups.E2E.NumberTheory.exists_root_mod_of_degOne
#print axioms GaloisGroups.E2E.NumberTheory.exists_gen_fixedField
#print axioms GaloisGroups.E2E.NumberTheory.e3_arith
#print axioms GaloisGroups.E2E.NumberTheory.e3_primes
#print axioms GaloisGroups.E2E.NumberTheory.exists_monic_irreducible
#print axioms GaloisGroups.E2E.NumberTheory.exists_monic_crt
#print axioms GaloisGroups.E2E.NumberTheory.exists_quintic
#print axioms GaloisGroups.E2E.NumberTheory.separable_u_mul_lin
#print axioms GaloisGroups.E2E.NumberTheory.isRoot_u_mul_lin
#print axioms GaloisGroups.E2E.NumberTheory.exists_quintic_symm
#print axioms GaloisGroups.E2E.NumberTheory.emult_algebraMap
#print axioms GaloisGroups.E2E.NumberTheory.algebraMap_mem_pow
#print axioms GaloisGroups.E2E.NumberTheory.eisenstein_exp
#print axioms GaloisGroups.E2E.NumberTheory.coeff_one_ne_zero_of_separable
#print axioms GaloisGroups.E2E.NumberTheory.separable_exp
#print axioms GaloisGroups.E2E.NumberTheory.no_common_root
#print axioms GaloisGroups.E2E.NumberTheory.isPreprimitive_of_prod
#print axioms GaloisGroups.E2E.NumberTheory.Blocks.tau_mul
#print axioms GaloisGroups.E2E.NumberTheory.Blocks.s_mul
#print axioms GaloisGroups.E2E.NumberTheory.Blocks.isPreprimitive
#print axioms GaloisGroups.E2E.NumberTheory.Blocks.exists_Phi_injective
#print axioms GaloisGroups.E2E.NumberTheory.Blocks.Phi_smul
#print axioms GaloisGroups.E2E.NumberTheory.mem_rootSet_iff
#print axioms GaloisGroups.E2E.NumberTheory.isPrimitiveGal_of_blocks
#print axioms GaloisGroups.E2E.NumberTheory.no_common_root_hom
#print axioms GaloisGroups.E2E.NumberTheory.root_mem_of_eis
#print axioms GaloisGroups.E2E.NumberTheory.eq_of_isRoot_of_map_eq
#print axioms GaloisGroups.E2E.NumberTheory.exists_f
#print axioms GaloisGroups.E2E.NumberTheory.exists_conj_embedding
#print axioms GaloisGroups.E2E.NumberTheory.conjPoly_splits
#print axioms GaloisGroups.E2E.NumberTheory.natCard_isRoot_conj
#print axioms GaloisGroups.E2E.NumberTheory.exists_lift_root
#print axioms GaloisGroups.E2E.NumberTheory.no_common_root_conj
#print axioms GaloisGroups.E2E.NumberTheory.comap_ψ_ne
#print axioms GaloisGroups.E2E.NumberTheory.inertia_fixes_conj_root
#print axioms GaloisGroups.E2E.NumberTheory.Ctx.blocks
#print axioms GaloisGroups.E2E.NumberTheory.Ctx.htop
#print axioms GaloisGroups.E2E.NumberTheory.Ctx.hcoord
#print axioms GaloisGroups.E2E.NumberTheory.Ctx.hinert
#print axioms GaloisGroups.E2E.NumberTheory.minpoly_roots_in_L
#print axioms GaloisGroups.E2E.NumberTheory.roots_h_distinct_mod
#print axioms GaloisGroups.E2E.NumberTheory.exists_galois_embedding
#print axioms GaloisGroups.E2E.NumberTheory.exists_galois_ctx
#print axioms GaloisGroups.E2E.NumberTheory.natCard_embeddings
#print axioms GaloisGroups.E2E.NumberTheory.prop12_math
#print axioms GaloisGroups.E2E.NumberTheory.exists_degOne_prime
#print axioms GaloisGroups.E2E.NumberTheory.exists_int_sub_mem
#print axioms GaloisGroups.E2E.NumberTheory.prop12_of_theta
#print axioms GaloisGroups.E2E.NumberTheory.prop12_of_primes
#print axioms GaloisGroups.E2E.NumberTheory.prop12_math_full

-- E2E, Cameron branch, Galois side
#print axioms GaloisGroups.ProductStructure.toPerm_mem_Wp
#print axioms GaloisGroups.ProductStructure.image_toPerm_Wf
#print axioms GaloisGroups.ProductStructure.Wf_injective
#print axioms GaloisGroups.ProductStructure.card_Wf_eq
#print axioms GaloisGroups.ProductStructure.range_liftHom
#print axioms GaloisGroups.ProductStructure.liftHom_injective
#print axioms GaloisGroups.mem_galPermGroup_iff_rel
#print axioms GaloisGroups.galPermGroup_eq_of_map
#print axioms GaloisGroups.CoordSetting.Ltop_eq_fixedField
#print axioms GaloisGroups.CoordSetting.condC_iff
#print axioms GaloisGroups.CoordSetting.mem_galPermGroup_hc
#print axioms GaloisGroups.CoordSetting.condA_iff
#print axioms GaloisGroups.CoordSetting.fixingSubgroup_Ecc
#print axioms GaloisGroups.CoordSetting.irreducible_hcE_iff
#print axioms GaloisGroups.CoordSetting.condB_iff
#print axioms GaloisGroups.CoordSetting.sigma_sqrtDc
#print axioms GaloisGroups.CoordSetting.exists_lambda_inj
#print axioms GaloisGroups.CoordSetting.u_smul
#print axioms GaloisGroups.CoordSetting.exists_U
#print axioms GaloisGroups.CoordSetting.mem_galPermGroup_U
#print axioms GaloisGroups.CoordSetting.galPermGroup_U
#print axioms GaloisGroups.CoordSetting.mem_G_iff_galU
#print axioms GaloisGroups.CoordSetting.G_eq_closure
#print axioms GaloisGroups.toPerm_rhoOf
#print axioms GaloisGroups.rhoOf_injective
#print axioms GaloisGroups.range_rhoOf
#print axioms GaloisGroups.thetaOf_smul
#print axioms GaloisGroups.exists_c0
#print axioms GaloisGroups.etaOf_smul
#print axioms GaloisGroups.exists_c1
#print axioms GaloisGroups.coordSetting_G
#print axioms GaloisGroups.algebraMap_thetaOf
#print axioms GaloisGroups.mem_galPermGroup_resolvent
#print axioms GaloisGroups.mem_galPermGroup_resolvent_of_tower
#print axioms GaloisGroups.imrichMiller_of_E2E
#print axioms GaloisGroups.sabidussi_of_E2E
#print axioms GaloisGroups.autAlternating_of_E2E
#print axioms GaloisGroups.isCameron_of_E2E
#print axioms GaloisGroups.Wr.condA_iff_projC
#print axioms GaloisGroups.Wr.projC_tupleTrans_iff
#print axioms GaloisGroups.Wr.condB_iff_points
#print axioms GaloisGroups.Wr.condC_iff_card
#print axioms GaloisGroups.alternating_le_iff_tupleTrans
#print axioms GaloisGroups.alternating_le_iff_six
#print axioms GaloisGroups.CoordSetting.mem_galPermGroup_h
#print axioms GaloisGroups.CoordSetting.card_galPermGroup_h
#print axioms GaloisGroups.CoordSetting.card_galPermGroup_eta
#print axioms GaloisGroups.CoordSetting.condC_iff_galois
#print axioms GaloisGroups.exprVal_thetaExpr
#print axioms GaloisGroups.thetaList_stable
#print axioms GaloisGroups.aeval_etaExpr
#print axioms GaloisGroups.aeval_uExpr
#print axioms GaloisGroups.etaList_stable
#print axioms GaloisGroups.uList_stable
#print axioms GaloisGroups.labelledBy_of_approx
#print axioms GaloisGroups.thetaFun_stable
#print axioms GaloisGroups.etaFun_stable
#print axioms GaloisGroups.uFun_stable
#print axioms GaloisGroups.mem_galLab_H
#print axioms GaloisGroups.orbit_tuple_iff
#print axioms GaloisGroups.condA_iff_orbits
#print axioms GaloisGroups.condB_iff_orbits
#print axioms GaloisGroups.condC_iff_cards
#print axioms GaloisGroups.card_galLab_eta_le
#print axioms GaloisGroups.mem_galLab_U
#print axioms GaloisGroups.card_galLab_U_le
#print axioms GaloisGroups.closure_signHom_liftU
#print axioms GaloisGroups.galLab_eq_closure_output
#print axioms GaloisGroups.E2E.run_firstSomeM
#print axioms GaloisGroups.E2E.cost_firstSomeM_le
#print axioms GaloisGroups.signHom_liftSign
#print axioms GaloisGroups.exists_lambda_le
#print axioms GaloisGroups.irreducible_of_transitive
#print axioms GaloisGroups.irreducible_H
#print axioms GaloisGroups.irreducible_Heta
#print axioms GaloisGroups.galLab_eq_genGroup_outGens
#print axioms GaloisGroups.structProg_sound
#print axioms GaloisGroups.structProg_complete
#print axioms GaloisGroups.orbitGraph_invariant
#print axioms GaloisGroups.boxPi_const_connected
#print axioms GaloisGroups.gammaJ_connected
#print axioms GaloisGroups.cameronProg_sound
#print axioms GaloisGroups.orbitGraph_eq_gammaJ
#print axioms GaloisGroups.cameronProg_complete
#print axioms GaloisGroups.psiPts_psiInv
#print axioms GaloisGroups.isoOfCheckC_apply
#print axioms GaloisGroups.mem_famList
#print axioms GaloisGroups.famList_nodup
#print axioms GaloisGroups.coord_coordInv
#print axioms GaloisGroups.recOK_iff
#print axioms GaloisGroups.structOfC_eq_some
#print axioms GaloisGroups.structOfC_sound
#print axioms GaloisGroups.structCond_iff
#print axioms GaloisGroups.structOfC_isSome_iff
#print axioms GaloisGroups.structOfC_complete
#print axioms GaloisGroups.structOfC_params_eq_structureAlg
#print axioms GaloisGroups.E2E.SExpr.size_toSLP
#print axioms GaloisGroups.E2E.SExpr.eval_toSLP
#print axioms GaloisGroups.E2E.SExpr.toMvPolynomial_toSLP
#print axioms GaloisGroups.E2E.SExpr.deg_toSLP_le
#print axioms GaloisGroups.toMvPolynomial_thetaSLP
#print axioms GaloisGroups.toMvPolynomial_etaSLP
#print axioms GaloisGroups.toMvPolynomial_uSLP
#print axioms GaloisGroups.apply_injInv
#print axioms GaloisGroups.signHom_liftSign
#print axioms GaloisGroups.mem_tripleList
#print axioms GaloisGroups.mem_threeCyclesL
#print axioms GaloisGroups.mem_threeCycleList
#print axioms GaloisGroups.testA_iff
#print axioms GaloisGroups.testB_iff
#print axioms GaloisGroups.resSpec_of_poly
#print axioms GaloisGroups.lanSep_elements
#print axioms GaloisGroups.mem_pairList
#print axioms GaloisGroups.length_pairList_le
#print axioms GaloisGroups.mem_structList_iff
#print axioms GaloisGroups.length_structList_le
#print axioms GaloisGroups.cameronProg_complete_struct
#print axioms GaloisGroups.E2E.SExpr.slpMeasure_toSLP_le
#print axioms GaloisGroups.E2E.SExpr.meas_sumE_le
#print axioms GaloisGroups.E2E.SExpr.meas_prodE_le
#print axioms GaloisGroups.E2E.SExpr.meas_powE_le
#print axioms GaloisGroups.bitLen_natCast_pow_le
#print axioms GaloisGroups.loop_le
#print axioms GaloisGroups.meas_thetaT_le
#print axioms GaloisGroups.meas_etaT_le
#print axioms GaloisGroups.meas_sqrtDT_le
#print axioms GaloisGroups.meas_uT_le
#print axioms GaloisGroups.sum_slpMeasure_thetaSLP_le
#print axioms GaloisGroups.sum_slpMeasure_etaSLP_le
#print axioms GaloisGroups.sum_slpMeasure_uSLP_le
#print axioms GaloisGroups.IsPolyB.add
#print axioms GaloisGroups.IsPolyB.mul
#print axioms GaloisGroups.IsPolyB.pow
#print axioms GaloisGroups.polySize_ge
#print axioms GaloisGroups.inSize_ge
#print axioms GaloisGroups.card_eq_choose_pow
#print axioms GaloisGroups.m_le_card
#print axioms GaloisGroups.two_pow_le_card
#print axioms GaloisGroups.r_le_card
#print axioms GaloisGroups.two_pow_mul_factorial_le
#print axioms GaloisGroups.cost_optBind_le
#print axioms GaloisGroups.cost_structProg_le_of
#print axioms GaloisGroups.cost_structProg_le
#print axioms GaloisGroups.isPolyB_PhiS
#print axioms GaloisGroups.cost_firstSomeM_le_of_pairwise
#print axioms GaloisGroups.cost_structList_le
#print axioms GaloisGroups.cost_cameronProg
#print axioms GaloisGroups.sortByR_pairwise
#print axioms GaloisGroups.mem_sortByR
#print axioms GaloisGroups.cameronProg_correct
#print axioms GaloisGroups.cameronProg_cost
#print axioms GaloisGroups.isCameronBranchAlg_cameronProg

-- E2E, algebraic-numerical core
#print axioms GaloisGroups.E2E.Core.mem_galPermGroup_iff_adjoin
#print axioms GaloisGroups.E2E.Core.galPermGroup_eq_of_smul
#print axioms GaloisGroups.E2E.Core.monicReduce_monic
#print axioms GaloisGroups.E2E.Core.natDegree_monicReduce
#print axioms GaloisGroups.E2E.Core.aeval_monicReduce
#print axioms GaloisGroups.E2E.Core.rootField_monicReduce
#print axioms GaloisGroups.E2E.Core.galPermGroup_monicLabel
#print axioms GaloisGroups.E2E.Core.irreducible_monicReduce
#print axioms GaloisGroups.E2E.Core.polySize_monicReduce_le
#print axioms GaloisGroups.E2E.Core.isPreprimitive_iff_no_intermediate
#print axioms GaloisGroups.E2E.Core.isPrimitiveGal_iff_no_intermediate
#print axioms GaloisGroups.E2E.Core.isPrimitiveGal_iff_chain_length
#print axioms GaloisGroups.E2E.Core.primitivityTestSpec
#print axioms GaloisGroups.E2E.Core.minpoly_eq_iff_exists_smul
#print axioms GaloisGroups.E2E.Core.orbitsFactors
#print axioms GaloisGroups.E2E.Core.finrank_adjoin_roots_le
#print axioms GaloisGroups.E2E.Core.finrank_adjoinFamily_le
#print axioms GaloisGroups.E2E.Core.isMultiplyPretransitive_iff_fix
#print axioms GaloisGroups.E2E.Core.transitive_iff_irreducible
#print axioms GaloisGroups.E2E.Core.transitivity_test
#print axioms GaloisGroups.E2E.Core.alternatingGroup_sixTransitive
#print axioms GaloisGroups.E2E.Core.isGiant_iff_sixTransitive
#print axioms GaloisGroups.E2E.Core.eq_top_iff_isGiant_not_le
#print axioms GaloisGroups.E2E.Core.galAut_vdm
#print axioms GaloisGroups.E2E.Core.galPermGroup_le_alternating_iff
#print axioms GaloisGroups.E2E.Core.vdm_sq_mem_bot
#print axioms GaloisGroups.E2E.Core.galPermGroup_le_alternating_iff_sq
#print axioms GaloisGroups.E2E.Core.exists_int_poly_of_stable
#print axioms GaloisGroups.E2E.Core.cost_le_of_allQ_size
#print axioms GaloisGroups.E2E.Core.ratSize_le_of_dyadic
#print axioms GaloisGroups.E2E.Core.gap_sq_ge
#print axioms GaloisGroups.E2E.Core.norm_root_le
#print axioms GaloisGroups.E2E.Core.dist_margin
#print axioms GaloisGroups.E2E.Core.labApprox_spec
#print axioms GaloisGroups.E2E.Core.labApprox_cost
#print axioms GaloisGroups.E2E.Core.rootSep
#print axioms GaloisGroups.E2E.Core.matchLabel_spec
#print axioms GaloisGroups.E2E.Core.matchLabel_cost
#print axioms GaloisGroups.E2E.Core.matchLabelSpecA
#print axioms GaloisGroups.E2E.Core.ratSize_le_of_small
#print axioms GaloisGroups.E2E.Core.toC_run_evalMvP
#print axioms GaloisGroups.E2E.Core.allQ_evalMvP
#print axioms GaloisGroups.E2E.Core.cpoly_prodLin
#print axioms GaloisGroups.E2E.Core.intPoly_round_eq
#print axioms GaloisGroups.E2E.Core.norm_aeval_le
#print axioms GaloisGroups.E2E.Core.norm_aeval_sub_le
#print axioms GaloisGroups.E2E.Core.rounding_condition
#print axioms GaloisGroups.E2E.Core.symPoly_spec
#print axioms GaloisGroups.E2E.Core.symPoly_cost
#print axioms GaloisGroups.E2E.Core.symPolySpecA
#print axioms GaloisGroups.E2E.Core.stable_sep
#print axioms GaloisGroups.E2E.Core.labApprox_small
#print axioms GaloisGroups.E2E.Core.vals_spec
#print axioms GaloisGroups.E2E.Core.vals_small
#print axioms GaloisGroups.E2E.Core.vals_cost
#print axioms GaloisGroups.E2E.Core.symPoly_outSize
#print axioms GaloisGroups.E2E.Core.minpoly_eq_iff_orbit
#print axioms GaloisGroups.E2E.Core.irreducible_iff_transitive
#print axioms GaloisGroups.E2E.Core.orbit_of_factor
#print axioms GaloisGroups.E2E.Core.factor_of_orbit
#print axioms GaloisGroups.E2E.Core.exprVal_tupleExpr
#print axioms GaloisGroups.E2E.Core.tupleExpr_equivariant
#print axioms GaloisGroups.E2E.Core.mvSize_tupleExpr_le
#print axioms GaloisGroups.E2E.Core.exists_tuple_injective
#print axioms GaloisGroups.E2E.Core.run_pairCheckP
#print axioms GaloisGroups.E2E.Core.lengthOne_iff_irreducible
#print axioms GaloisGroups.E2E.Core.transP_spec
#print axioms GaloisGroups.E2E.Core.card_tuples_le
#print axioms GaloisGroups.E2E.Core.injCheck_cost
#print axioms GaloisGroups.E2E.Core.resolventTest_cost
#print axioms GaloisGroups.E2E.Core.transP_cost
#print axioms GaloisGroups.E2E.Core.vdmC_eq_sfEmb
#print axioms GaloisGroups.E2E.Core.galLab_le_alternating_iff
#print axioms GaloisGroups.E2E.Core.vdmC_sq_int
#print axioms GaloisGroups.E2E.Core.irreducible_X_sq_sub_iff
#print axioms GaloisGroups.E2E.Core.galLab_le_alternating_iff_irreducible
#print axioms GaloisGroups.E2E.Core.vdm_sq_err
#print axioms GaloisGroups.E2E.Core.parity_spec
#print axioms GaloisGroups.E2E.Core.vdmP_inv
#print axioms GaloisGroups.E2E.Core.parity_cost
#print axioms GaloisGroups.E2E.Core.giant_spec
#print axioms GaloisGroups.E2E.Core.giant_cost
#print axioms GaloisGroups.E2E.Core.giantTestSpecA
#print axioms GaloisGroups.E2E.Core.tuple_sep
#print axioms GaloisGroups.E2E.Core.run_closeP
#print axioms GaloisGroups.E2E.Core.mem_run_blockP
#print axioms GaloisGroups.E2E.Core.tupVal_err
#print axioms GaloisGroups.E2E.Core.mem_block_iff
#print axioms GaloisGroups.E2E.Core.orbitsWith_spec
#print axioms GaloisGroups.E2E.Core.tupleOrb_spec
#print axioms GaloisGroups.E2E.Core.tupVal_size
#print axioms GaloisGroups.E2E.Core.closeP_cost
#print axioms GaloisGroups.E2E.Core.labApprox_spec'
#print axioms GaloisGroups.E2E.Core.matchLabel_spec'
#print axioms GaloisGroups.E2E.Core.coeff_intPoly
#print axioms GaloisGroups.E2E.Core.intPoly_sq
#print axioms GaloisGroups.E2E.Core.nodup_tupleList
#print axioms GaloisGroups.E2E.Core.mem_tupleList
#print axioms GaloisGroups.E2E.Core.length_tupleList
#print axioms GaloisGroups.E2E.Core.prod_map_tupleList
#print axioms GaloisGroups.E2E.Core.prod_above
#print axioms GaloisGroups.E2E.Core.galPermGroup_eq_of_bot
#print axioms GaloisGroups.E2E.Core.bot_to_rat
#print axioms GaloisGroups.E2E.Core.rat_to_bot
#print axioms GaloisGroups.E2E.Core.galPermGroup_eq_of_aut
#print axioms GaloisGroups.E2E.Core.mem_galPermGroup_trans
#print axioms GaloisGroups.E2E.Core.exists_aut_of_embeddings
#print axioms GaloisGroups.E2E.Core.norm_aeval_listToPoly_le
#print axioms GaloisGroups.E2E.Core.hornerR_err
#print axioms GaloisGroups.E2E.Core.ratNF_eq
#print axioms GaloisGroups.E2E.Core.toC_fNF
#print axioms GaloisGroups.E2E.Core.landau_labels
#print axioms GaloisGroups.E2E.Core.landau_approx
#print axioms GaloisGroups.E2E.Core.assemble_eq
#print axioms GaloisGroups.E2E.Core.card_gal_toK_fNF
#print axioms GaloisGroups.E2E.Core.landauLab_spec
#print axioms GaloisGroups.E2E.Core.landauLab_length
#print axioms GaloisGroups.E2E.Core.approxSize_hornerR_le
#print axioms GaloisGroups.E2E.Core.landauLab_cost
#print axioms GaloisGroups.E2E.Core.landauLabP_isLandauLabSepAlg
#print axioms GaloisGroups.E2E.Core.landauLabP_isLandauLabAlg
#print axioms GaloisGroups.E2E.Core.depth_le_size
#print axioms GaloisGroups.E2E.Core.slp_val_le
#print axioms GaloisGroups.E2E.Core.slp_err
#print axioms GaloisGroups.E2E.Core.norm_evalApprox_le
#print axioms GaloisGroups.E2E.Core.cSmall_evalApprox
#print axioms GaloisGroups.E2E.Core.symPolySLP_spec
#print axioms GaloisGroups.E2E.Core.symPolySLP_cost
#print axioms GaloisGroups.E2E.Core.symPolySLPP_isSymPolySLPAlgL
#print axioms GaloisGroups.E2E.Core.res_sep
#print axioms GaloisGroups.E2E.Core.resVals_err
#print axioms GaloisGroups.E2E.Core.labRes_check
#print axioms GaloisGroups.E2E.Core.labRes_spec
#print axioms GaloisGroups.E2E.Core.labRes_cost
#print axioms GaloisGroups.E2E.Core.labResP_isLabelledResolventAlg
#print axioms GaloisGroups.E2E.Core.eval_linSLP
#print axioms GaloisGroups.E2E.Core.relabel_linSLP
#print axioms GaloisGroups.E2E.Core.deg_linSLP_le
#print axioms GaloisGroups.E2E.Core.slpVal_tupleSLP
#print axioms GaloisGroups.E2E.Core.slpVal_relabel_tupleSLP
#print axioms GaloisGroups.E2E.Core.slpΔ_tupleSLP_le
#print axioms GaloisGroups.E2E.Core.tupleVal_err
#print axioms GaloisGroups.E2E.Core.tuple_stable_slp
#print axioms GaloisGroups.E2E.Core.prod_tupleList_slp
#print axioms GaloisGroups.E2E.Core.valsS_tuple_cost
#print axioms GaloisGroups.E2E.Core.resolvent_size
#print axioms GaloisGroups.E2E.Core.orbitsWith_cost
#print axioms GaloisGroups.E2E.Core.tupleOrb_cost
#print axioms GaloisGroups.E2E.Core.tupleOrbP_isResolventTupleOrbitsAlg
#print axioms GaloisGroups.E2E.Core.orbitsWith_size
#print axioms GaloisGroups.E2E.Core.tupleOrb_size
#print axioms GaloisGroups.E2E.Core.setOrb_spec
#print axioms GaloisGroups.E2E.Core.setOrb_cost
#print axioms GaloisGroups.E2E.Core.setOrbP_isResolventOrbitsAlg
#print axioms GaloisGroups.E2E.Core.stabOrb_spec
#print axioms GaloisGroups.E2E.Core.stabOrb_cost
#print axioms GaloisGroups.E2E.Core.stabOrbP_isStabOrbitsAlg
#print axioms GaloisGroups.E2E.Core.giantP_isGiantTestAlg
#print axioms GaloisGroups.E2E.Core.matchLabelP_isMatchLabelAlg
#print axioms GaloisGroups.E2E.Core.symPolyP_isSymPolyAlg
#print axioms GaloisGroups.E2E.Core.primTest_isPrimitivityTestAlg
#print axioms GaloisGroups.E2E.Core.cnorm_mul_le
#print axioms GaloisGroups.E2E.Core.cnorm_prod_sub_prod_le
#print axioms GaloisGroups.E2E.Core.cnorm_basisDivisor_sub_le
#print axioms GaloisGroups.E2E.Core.norm_coeff_interpolate_sub_le
#print axioms GaloisGroups.E2E.Core.roundPoly_interpolate_approx
#print axioms GaloisGroups.E2E.Core.coeff_monicReduceC
#print axioms GaloisGroups.E2E.Core.monicReduceC_eq
#print axioms GaloisGroups.E2E.TowersField.QTower.labEquiv
#print axioms GaloisGroups.E2E.TowersField.QTower.lab_injective
#print axioms GaloisGroups.E2E.TowersField.QTower.finrank_Lc_succ
#print axioms GaloisGroups.E2E.TowersField.QTower.card_galLc
#print axioms GaloisGroups.E2E.TowersField.QTower.isPGroup_galLc
#print axioms GaloisGroups.E2E.TowersField.QTower.isSquare_normD
#print axioms GaloisGroups.E2E.TowersField.QTower.cor61_tower
#print axioms GaloisGroups.E2E.TowersField.QTower.thm62a_tower
#print axioms GaloisGroups.E2E.TowersField.QTower.kummer_thetaZ
#print axioms GaloisGroups.E2E.TowersField.QTower.thetaZ_mem_fixedField
#print axioms GaloisGroups.E2E.TowersField.QTower.layerTest_ok
#print axioms GaloisGroups.E2E.TowersField.QTower.thm62c_run
#print axioms GaloisGroups.E2E.TowersField.QTower.thm62c_cost
#print axioms GaloisGroups.E2E.TowersField.QTower.thm62c_cost_qrh
#print axioms GaloisGroups.E2E.TowersField.QTower.cor63a
#print axioms GaloisGroups.E2E.TowersField.QTower.cor63b
#print axioms GaloisGroups.E2E.TowersField.QTower.cor63c
#print axioms GaloisGroups.E2E.TowersField.squareTestNF_correct
#print axioms GaloisGroups.E2E.TowersField.run_scanLayers
#print axioms GaloisGroups.E2E.TowersField.cost_scanLayers
#print axioms GaloisGroups.E2E.TowersField.fieldS_degree_le
#print axioms GaloisGroups.E2E.TowersField.card_le_of_primitive
#print axioms GaloisGroups.E2E.TowersField.prop13_card_bound
#print axioms GaloisGroups.E2E.TowersField.prop13Prog_correct
#print axioms GaloisGroups.E2E.TowersField.prop13Prog_cost
#print axioms GaloisGroups.E2E.TowersField.check13_correct
#print axioms GaloisGroups.E2E.TowersField.check13_cost
#print axioms GaloisGroups.E2E.TowersField.prop13_isProp13Alg
#print axioms GaloisGroups.E2E.TowersField.prop13Spec_of
#print axioms GaloisGroups.E2E.TowersField.thmB_order
#print axioms GaloisGroups.E2E.TowersField.theoremBPartA
#print axioms GaloisGroups.E2E.TowersField.decodeB_spec
#print axioms GaloisGroups.E2E.TowersField.thmBProg_isThmBAlg
#print axioms GaloisGroups.E2E.TowersField.theoremBFor_thmBProg
#print axioms GaloisGroups.E2E.TowersField.treeW_le_wreathW
#print axioms GaloisGroups.E2E.TowersField.treeW_isPGroup
#print axioms GaloisGroups.E2E.TowersField.propWG1_isPGroup
#print axioms GaloisGroups.E2E.TowersField.propWG2_isPGroup
#print axioms GaloisGroups.E2E.TowersField.propW_realized
#print axioms GaloisGroups.E2E.TowersField.propWG_top
#print axioms GaloisGroups.E2E.TowersField.separating_index
#print axioms GaloisGroups.E2E.TowersField.separating_fixedField
#print axioms GaloisGroups.E2E.TowersField.towerSpecs
#print axioms GaloisGroups.E2E.TowersField.thmBSpec_wp8b
#print axioms GaloisGroups.E2E.TowersField.theoremB_wp8b
#print axioms GaloisGroups.E2E.TowersField.prop13Spec_wp8b

-- E2E, geometry recognition: Proposition 4.5 (D.10)
#print axioms GaloisGroups.E2E.Geometry.affine_coords'
#print axioms GaloisGroups.E2E.Geometry.prop45_affine
#print axioms GaloisGroups.E2E.Geometry.prop45_almostSimple
#print axioms GaloisGroups.E2E.Geometry.prop45

-- E2E, geometry recognition: Lemma 4.6 (D.11, D.12)
#print axioms GaloisGroups.E2E.Geometry.sNum_indep
#print axioms GaloisGroups.E2E.Geometry.cstar_iff_of
#print axioms GaloisGroups.E2E.Geometry.cstar_iff_P
#print axioms GaloisGroups.E2E.Geometry.cstar_iff_L
#print axioms GaloisGroups.E2E.Geometry.cstar_iff_Y
#print axioms GaloisGroups.E2E.Geometry.cstar_empty_Y2

-- E2E, geometry recognition: Lemma 4.7 (D.13): von Staudt, coordinates, frames, completeness
#print axioms GaloisGroups.E2E.Geometry.span_proj
#print axioms GaloisGroups.E2E.Geometry.vsAdd_std
#print axioms GaloisGroups.E2E.Geometry.vsMul_std
#print axioms GaloisGroups.E2E.Geometry.coordWith_std
#print axioms GaloisGroups.E2E.Geometry.frame_transitive
#print axioms GaloisGroups.E2E.Geometry.coord_complete
#print axioms GaloisGroups.E2E.Geometry.dim_eq

-- E2E, geometry recognition: Field transport; Proposition 4.8, case (P) (D.15)
#print axioms GaloisGroups.E2E.Geometry.tr_pmap_PSL
#print axioms GaloisGroups.E2E.Geometry.tr_pmap_PGammaL
#print axioms GaloisGroups.E2E.Geometry.tr_projPerm_PSL
#print axioms GaloisGroups.E2E.Geometry.isLineIso_P
#print axioms GaloisGroups.E2E.Geometry.coordMap_eq
#print axioms GaloisGroups.E2E.Geometry.recognizeP
#print axioms GaloisGroups.E2E.Geometry.recognizeP_le
#print axioms GaloisGroups.E2E.Geometry.exists_tableIso
#print axioms GaloisGroups.E2E.Geometry.recogP_correct

-- E2E, geometry recognition: Lemma 4.7, affine case; Proposition 4.8, case (L) (D.16); the combined recognition
#print axioms GaloisGroups.E2E.Geometry.spanL_aff
#print axioms GaloisGroups.E2E.Geometry.parTo_iff
#print axioms GaloisGroups.E2E.Geometry.isLineIso_psiHat
#print axioms GaloisGroups.E2E.Geometry.affMap_eq
#print axioms GaloisGroups.E2E.Geometry.tr_vmap_ASL
#print axioms GaloisGroups.E2E.Geometry.tr_ASL_of_AGL
#print axioms GaloisGroups.E2E.Geometry.exists_affFrame
#print axioms GaloisGroups.E2E.Geometry.recogL_correct
#print axioms GaloisGroups.E2E.Geometry.vy_proj
#print axioms GaloisGroups.E2E.Geometry.not_vy_aff
#print axioms GaloisGroups.E2E.Geometry.recog_P
#print axioms GaloisGroups.E2E.Geometry.recog_L
#print axioms GaloisGroups.E2E.Geometry.recog_le_P
#print axioms GaloisGroups.E2E.Geometry.recog_le_L

-- E2E, geometry recognition: The quotient A/S in the families (P) and (L) (form of RecognitionSpec')
#print axioms GaloisGroups.E2E.Geometry.goodPair_tr
#print axioms GaloisGroups.E2E.Geometry.normal_of_le
#print axioms GaloisGroups.E2E.Geometry.goodPair_PSL
#print axioms GaloisGroups.E2E.Geometry.recog_good_P
#print axioms GaloisGroups.E2E.Geometry.recog_good_L

-- E2E, geometry recognition: Proposition 4.8, family (Y), q ≥ 3 (D.16); the recognition for (P), (L), (Y)
#print axioms GaloisGroups.E2E.Geometry.bilin_prop
#print axioms GaloisGroups.E2E.Geometry.tr_lin_Sp
#print axioms GaloisGroups.E2E.Geometry.tr_affine_conj
#print axioms GaloisGroups.E2E.Geometry.tr_vmap_ASp
#print axioms GaloisGroups.E2E.Geometry.orth_eq_of_inv
#print axioms GaloisGroups.E2E.Geometry.prop_of_inv
#print axioms GaloisGroups.E2E.Geometry.orthInv_of_le
#print axioms GaloisGroups.E2E.Geometry.no_form_L
#print axioms GaloisGroups.E2E.Geometry.recogAff_L
#print axioms GaloisGroups.E2E.Geometry.recogAff_Y
#print axioms GaloisGroups.E2E.Geometry.recogPLY_P
#print axioms GaloisGroups.E2E.Geometry.recogPLY_L
#print axioms GaloisGroups.E2E.Geometry.recogPLY_Y
#print axioms GaloisGroups.E2E.Geometry.recogPLY_le_Y

-- E2E, geometry recognition: WP-5 stand-ins derived from WP-0's Contracts
#print axioms GaloisGroups.E2E.Geometry.pGammaL2OrderBound_of_contract
#print axioms GaloisGroups.E2E.Geometry.exists_galoisField
#print axioms GaloisGroups.E2E.Geometry.slTransIndepPairs_of_contract
#print axioms GaloisGroups.E2E.Geometry.pslTransNoncollinear_of_contract

-- E2E, geometry recognition: WP-5 results replacing the stand-ins
#print axioms GaloisGroups.E2E.Geometry.gammaLOrderBound
#print axioms GaloisGroups.E2E.Geometry.pGammaL2OrderBound
#print axioms GaloisGroups.E2E.Geometry.hyperplanePointIso
#print axioms GaloisGroups.E2E.Geometry.slTransIndepPairs
#print axioms GaloisGroups.E2E.Geometry.pslTransNoncollinear
#print axioms GaloisGroups.E2E.Geometry.spTransPairs_of_witt

-- E2E, geometry recognition: Quotient in (Y)
#print axioms GaloisGroups.E2E.Geometry.goodPair_affine
#print axioms GaloisGroups.E2E.Geometry.goodPair_ASp
#print axioms GaloisGroups.E2E.Geometry.recogPLY_good_Y

-- E2E, geometry recognition: Family (Q) and (Y) with q = 2
#print axioms GaloisGroups.E2E.Geometry.exists_two
#print axioms GaloisGroups.E2E.Geometry.zeroSum_affine
#print axioms GaloisGroups.E2E.Geometry.mem_Sp2dOmega_of_blocks
#print axioms GaloisGroups.E2E.Geometry.witt_pair
#print axioms GaloisGroups.E2E.Geometry.cstar_empty_Q
#print axioms GaloisGroups.E2E.Geometry.compSets_iff
#print axioms GaloisGroups.E2E.Geometry.mem_AGL_of_planes
#print axioms GaloisGroups.E2E.Geometry.recogY2_correct
#print axioms GaloisGroups.E2E.Geometry.recogQ_correct

-- E2E, geometry recognition: The computable layer: affine branch (L), (Y) with q >= 3, (Y) with q = 2, dispatcher, program
#print axioms GaloisGroups.E2E.Geometry.compP_correct
#print axioms GaloisGroups.E2E.Geometry.compL_correct
#print axioms GaloisGroups.E2E.Geometry.even_finrank
#print axioms GaloisGroups.E2E.Geometry.sseq_partial
#print axioms GaloisGroups.E2E.Geometry.sseq_li
#print axioms GaloisGroups.E2E.Geometry.zr_spec
#print axioms GaloisGroups.E2E.Geometry.exists_coordPack
#print axioms GaloisGroups.E2E.Geometry.gramB_spec
#print axioms GaloisGroups.E2E.Geometry.checkG_complete
#print axioms GaloisGroups.E2E.Geometry.compY_sound
#print axioms GaloisGroups.E2E.Geometry.compY_complete
#print axioms GaloisGroups.E2E.Geometry.compY_correct
#print axioms GaloisGroups.E2E.Geometry.compL_reject
#print axioms GaloisGroups.E2E.Geometry.compAff_L
#print axioms GaloisGroups.E2E.Geometry.genGroup_gensSY
#print axioms GaloisGroups.E2E.Geometry.genGroup_gensAY
#print axioms GaloisGroups.E2E.Geometry.GammaSp_eq_closure
#print axioms GaloisGroups.E2E.Geometry.complB_iff
#print axioms GaloisGroups.E2E.Geometry.exists_coordPack2
#print axioms GaloisGroups.E2E.Geometry.genGroup_gens2
#print axioms GaloisGroups.E2E.Geometry.comp2_sound
#print axioms GaloisGroups.E2E.Geometry.comp2_complete
#print axioms GaloisGroups.E2E.Geometry.vyB_iff
#print axioms GaloisGroups.E2E.Geometry.lineSizeB_eq
#print axioms GaloisGroups.E2E.Geometry.recogLocal_L
#print axioms GaloisGroups.E2E.Geometry.recogLocal_P
#print axioms GaloisGroups.E2E.Geometry.recogLocal_Y3
#print axioms GaloisGroups.E2E.Geometry.recogLocal_Y2
#print axioms GaloisGroups.E2E.Geometry.recogLocal_Q
#print axioms GaloisGroups.E2E.Geometry.classify
#print axioms GaloisGroups.E2E.Geometry.recogProg_correct
#print axioms GaloisGroups.E2E.Geometry.exists_three
#print axioms GaloisGroups.E2E.Geometry.omegaZ_transv
#print axioms GaloisGroups.E2E.Geometry.isComplG_iff_sum
#print axioms GaloisGroups.E2E.Geometry.sympPerms_le_closure
#print axioms GaloisGroups.E2E.Geometry.qPartner_eq
#print axioms GaloisGroups.E2E.Geometry.qGens_generate

-- E2E, number-theory programs: Propositions 1.2 and 4.9 as computable programs with correctness and cost
#print axioms GaloisGroups.E2E.NumberTheoryProg.toPoly_pmul
#print axioms GaloisGroups.E2E.NumberTheoryProg.toPoly_ppow
#print axioms GaloisGroups.E2E.NumberTheoryProg.peval_eq
#print axioms GaloisGroups.E2E.NumberTheoryProg.remBE_spec
#print axioms GaloisGroups.E2E.NumberTheoryProg.euclidBE_spec
#print axioms GaloisGroups.E2E.NumberTheoryProg.coprimeBE_iff
#print axioms GaloisGroups.E2E.NumberTheoryProg.crt_spec
#print axioms GaloisGroups.E2E.NumberTheoryProg.red12Core_correct
#print axioms GaloisGroups.E2E.NumberTheoryProg.red12Tail_correct
#print axioms GaloisGroups.E2E.NumberTheoryProg.red12_correct
#print axioms GaloisGroups.E2E.NumberTheoryProg.primesBelow_of_e3
#print axioms GaloisGroups.E2E.NumberTheoryProg.red12_cost
#print axioms GaloisGroups.E2E.NumberTheoryProg.isProp12Alg_red12
#print axioms GaloisGroups.E2E.NumberTheoryProg.resRoots_ok
#print axioms GaloisGroups.E2E.NumberTheoryProg.resRoots_ne_none
#print axioms GaloisGroups.E2E.NumberTheoryProg.frobPerm_eq_galLab
#print axioms GaloisGroups.E2E.NumberTheoryProg.reading_conj
#print axioms GaloisGroups.E2E.NumberTheoryProg.twist_mem
#print axioms GaloisGroups.E2E.NumberTheoryProg.outer_gen
#print axioms GaloisGroups.E2E.NumberTheoryProg.cheb49
#print axioms GaloisGroups.E2E.NumberTheoryProg.readingP_isSome
#print axioms GaloisGroups.E2E.NumberTheoryProg.reading_frob
#print axioms GaloisGroups.E2E.NumberTheoryProg.outerProg_correct
#print axioms GaloisGroups.E2E.NumberTheoryProg.outerProg_cost
#print axioms GaloisGroups.E2E.NumberTheoryProg.isOuterAlg_outerProg
#print axioms GaloisGroups.E2E.NumberTheoryProg.outerProg_run_some
#print axioms GaloisGroups.E2E.NumberTheoryProg.outerProg_p₀_le
#print axioms GaloisGroups.E2E.NumberTheoryProg.outerProg_labelsOK
#print axioms GaloisGroups.E2E.NumberTheoryProg.outerProg_cost_p₀
#print axioms GaloisGroups.E2E.NumberTheoryProg.isOuterAlgA4_outerProg

-- E2E, the final theorems: the paper's theorems and algorithms assembled from all packages
section FinalTheorems
open GaloisGroups GaloisGroups.E2E
#print axioms sizeHyp
#print axioms heringEven_of_literature
#print axioms heringTheorem_two_of_even
#print axioms marotiTheorem_cameron
#print axioms shaCycVanishesM_iff
#print axioms detects_iff
#print axioms kunneth_towers
#print axioms ademMilgram_towers
#print axioms li_eq
#print axioms five_pow_le_card
#print axioms cureThornerQRH_of_zeroFree
#print axioms exists_labelledBy_pan
#print axioms prep_correct
#print axioms prep_cost
#print axioms prepP_isPrepA3Alg
#print axioms algA3Main_cost
#print axioms algA3Main_correct
#print axioms theoremA3
#print axioms capLandau_isLandauLabSepAlg
#print axioms length_structProg_le
#print axioms length_cameronProg_le
#print axioms length_cameronProg_le_of_cameron
#print axioms large_order_giant_or_cameron'
#print axioms coreA_correct
#print axioms algAWith_correct
#print axioms coreA_cost
#print axioms algAWith_cost
#print axioms algAWith_theorem11Costs
#print axioms algAWith_theoremAFor
#print axioms algAWith_theorem11For
#print axioms isOuterAlg_of_A4
#print axioms algA4With_correct_run
#print axioms algA4With_cost
#print axioms algA4With_isTheoremA4Alg
#print axioms theoremBFor_main
#print axioms theoremB_main
#print axioms prop13_main
#print axioms prop13_statement
#print axioms shaCycSpec_proof
#print axioms theorem64
#print axioms c2_part1
#print axioms c2_part2
#print axioms c2SpecQRH
#print axioms theoremC2
#print axioms c2SpecQRH_one_thirty_second
#print axioms isRecognitionAlg_recogMain
#print axioms recognitionSpec'_main
#print axioms run_groupOrderP
#print axioms cost_groupOrderP
#print axioms isOrderAlg_groupOrderP
#print axioms chainTest_cost
#print axioms chainTest_claim
#print axioms giantRel_run_iff
#print axioms giantRel_isAlg
#print axioms paperAlgorithms_correct
#print axioms paper_statements
#print axioms paper_theorems
#print axioms paperAlgorithmsMain_correct
#print axioms paper_theoremsMain
#print axioms paperAlgorithmsMain_correct_generic
#print axioms paper_theoremsMain_generic
#print axioms paperAlgorithmsFinal_correct
#print axioms paper_theoremsFinal
#print axioms paper_theoremsOuter
#print axioms paperAlgorithmsOuter_correct

-- The OuterSubs package: the final theorem, the certified contract and the five clauses
#print axioms GaloisGroups.E2E.OuterSubs.isOuterAlgA4_main
#print axioms GaloisGroups.E2E.OuterSubs.outerSubsSpecGood_main
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_P_good
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_L_good
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_Y_good
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_Y2_good
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_Q_good
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_P_good_fast
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_L_good_fast
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_Y_good_fast
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_Y2_good_fast
#print axioms GaloisGroups.E2E.OuterSubs.coordClause_Q_good_fast
end FinalTheorems

-- Primitive polynomial-time Layer 0–1 & Omega2fSLP (`GaloisGroups/E2E/Primitive`)
section PrimitiveLayer01
open GaloisGroups.E2E

-- LiteratureExt & Spec
#print axioms PrimitiveLiterature
#print axioms whitneyLineGraph_proved
#print axioms OmegaV_le_GLV
#print axioms not_isPreprimitive_of_preservesC3FieldExt
#print axioms primitiveAlgorithmSized_of_clauses
#print axioms primitiveAlgorithmSized_of_primitivePolyAlg
#print axioms prop12Clauses_of_primitivePolyAlg
#print axioms primitivePolyOn_mono
#print axioms primitivePolyQRHFreeOn_mono
#print axioms theoremAFor_of_primitiveTheoremAClauses
#print axioms theoremA_of_primitiveMainTheoremA

-- RelNF & SymPolyNF
#print axioms Primitive.isIrredNFP_spec
#print axioms Primitive.isIrredNFP_cost
#print axioms Primitive.nfSquareTestP_correct
#print axioms Primitive.nfSquareTestP_cost
#print axioms Primitive.giantRelTestP_isGiantTestRelAlg
#print axioms Primitive.giantRelTestP_cost
#print axioms Primitive.landauLabRel_spec
#print axioms Primitive.landauLabRel_cost
#print axioms Primitive.landauLabRelP_isLandauLabRelAlg
#print axioms Primitive.symPolyNF_spec
#print axioms Primitive.symPolyNF_cost

-- PolyTools
#print axioms Primitive.simsReduceP_spec
#print axioms Primitive.memGenP_spec
#print axioms Primitive.isSubgroupGenP_spec
#print axioms Primitive.eqGenP_spec
#print axioms Primitive.isNormalGenP_spec
#print axioms Primitive.normalClosureP_spec
#print axioms Primitive.commutatorSubgroupP_spec
#print axioms Primitive.derivedSubgroupP_spec
#print axioms Primitive.solvableResidualP_spec
#print axioms Primitive.isSolvableGenP_spec
#print axioms Primitive.induceOnBlocksP_spec
#print axioms Primitive.multilinearSepP_sound
#print axioms Primitive.multilinearSepP_complete
#print axioms Primitive.multilinearSepFamilyP_sound
#print axioms Primitive.multilinearSepFamilyP_complete
#print axioms Primitive.symPolySLPFastOfApproxP_spec
#print axioms Primitive.symPolySLPFastOfApproxP_cost
#print axioms Primitive.labResFastP_spec
#print axioms Primitive.labResFastP_cost
#print axioms Primitive.injCheckFastP_spec
#print axioms Primitive.injCheckFastP_cost
#print axioms Primitive.orbitsWithValsFastP_spec
#print axioms Primitive.tupleOrbFastP_spec
#print axioms Primitive.tupleOrbitalGraphsP_invariant
#print axioms Primitive.tupleOrbitalGraphsP_cost
#print axioms Primitive.lemmaBResolventsP_sound
#print axioms Primitive.lemmaBResolventsP_complete
#print axioms Primitive.lemmaBResolventsP_cost

-- FrontEnd
#print axioms Primitive.card_le_pow_seven_of_nonstandardAS
#print axioms Primitive.card_lt_pow_three_of_isHSType
#print axioms Primitive.frontEndP_sound
#print axioms Primitive.frontEndP_cost
#print axioms Primitive.frontEndP_complete_of_covered
#print axioms Primitive.frontEndP_isHSBranchAlg
#print axioms Primitive.frontEndP_isASBranchQRHFreeAlg
#print axioms Primitive.frontEndP_isHABranchQRHFreeAlg
#print axioms Primitive.frontEndPrimP_isPrimitivePolyQRHFreeOn

-- ClassicalCert & ClassicalCertPart4
#print axioms Primitive.PSL_isSimpleGroup
#print axioms Primitive.PSp_isSimpleGroup
#print axioms Primitive.fha_prime_of_aschbacher
#print axioms Primitive.psp_cert_of_aschbacher
#print axioms Primitive.psl_cert_of_aschbacher
#print axioms Primitive.psu_cert_of_aschbacher
#print axioms Primitive.pomega_cert_of_aschbacher
#print axioms Primitive.aschbacherClassical_proved

-- Omega2fSLP
#print axioms Primitive.Omega2fSLP.berkowitzLinearDetSLP_eval
#print axioms Primitive.Omega2fSLP.berkowitzLinearDetSLP_struct
#print axioms Primitive.Omega2fSLP.berkowitzDetSLPP_queries
#print axioms Primitive.Omega2fSLP.berkowitzDetSLPP_cost
#print axioms Primitive.Omega2fSLP.berkowitzDetSLPP_run
#print axioms Primitive.Omega2fSLP.bose_mesner_norm_sq
#print axioms Primitive.Omega2fSLP.wtheta_trace_and_odd_mult
#print axioms Primitive.Omega2fSLP.o6m_nonvanishing_bounded_t
#print axioms Primitive.Omega2fSLP.landazuri_seitz_clifford_gap
#print axioms Primitive.Omega2fSLP.o6mDicksonRank2Mod2P_eval
#print axioms Primitive.Omega2fSLP.edmonds_orth_packing_ineq
#print axioms Primitive.Omega2fSLP.two_disjoint_bases_ms_full_rank
#print axioms Primitive.Omega2fSLP.mproj_inductive_schur_factorization
#print axioms Primitive.Omega2fSLP.o_plus_nonvanishing_all_m0
#print axioms Primitive.Omega2fSLP.o_minus_reduces_to_o6m
#print axioms Primitive.Omega2fSLP.mProjMatrix_det_invariance
#print axioms Primitive.Omega2fSLP.mProjMatrix_det_antiinvariance
#print axioms Primitive.Omega2fSLP.mProjSLP_eval
#print axioms Primitive.Omega2fSLP.mProjSLP_bounds
#print axioms Primitive.Omega2fSLP.mProjSLPP_cost
#print axioms Primitive.Omega2fSLP.vandermondeRoundStepP_eval
#print axioms Primitive.Omega2fSLP.vandermondeCoordRoundP_queries
#print axioms Primitive.Omega2fSLP.ryserPermSLP_eval
#print axioms Primitive.Omega2fSLP.ryserPermSLPP_cost
#print axioms Primitive.Omega2fSLP.altFrameDetSLP_eval
#print axioms Primitive.Omega2fSLP.altFrameDetSLPP_cost
#print axioms Primitive.Omega2fSLP.flagKCommonNbrP_cost
#print axioms Primitive.Omega2fSLP.flagK_flag_common_nbr_and_third_bound
#print axioms Primitive.Omega2fSLP.p1_curve_hitting_bound
#print axioms Primitive.Omega2fSLP.p1CurveBoxSearchP_queries
#print axioms Primitive.Omega2fSLP.pgl_sgn_diag_neg_one
#print axioms Primitive.Omega2fSLP.u_det2_stabilizer_and_involution_counts
#print axioms Primitive.Omega2fSLP.u_det2_quartic_factorization
#print axioms Primitive.Omega2fSLP.uDet2ResolventP_queries

-- PhaseA_SD
#print axioms Primitive.sdRelRecoverP_sound
#print axioms Primitive.sdRelRecoverP_complete
#print axioms Primitive.sdRelRecoverP_cost
#print axioms Primitive.sdAutP_spec
#print axioms Primitive.sdAutP_cost
#print axioms Primitive.phaseASDProg_sound
#print axioms Primitive.phaseASDProg_complete
#print axioms Primitive.phaseASDProg_cost
#print axioms Primitive.phaseASDProg_isSDBranchAlg

-- Bench
#print axioms Primitive.Bench.primEvalC_eq_eval
#print axioms Primitive.Bench.runProgBench_go_eq
#print axioms Primitive.Bench.runProgBench_eq

-- Main.Combinators
#print axioms Primitive.Main.orElseBranch_sound
#print axioms Primitive.Main.orElseBranch_complete
#print axioms Primitive.Main.orElseBranch_cost
#print axioms Primitive.Main.firstBranchP_sound
#print axioms Primitive.Main.firstBranchP_complete
#print axioms Primitive.Main.firstBranchP_cost
#print axioms Primitive.Main.isBranchQRHFreeOn_of_isSDBranchAlg
#print axioms Primitive.Main.qrhFreePrimitive_map_permCongr
#print axioms Primitive.Main.mkPrimitiveMainProg_isPrimitiveMainTheoremA
#print axioms Primitive.Main.mkPrimitiveMainProg_theoremA
#print axioms Primitive.Main.mkPrimitiveMainProg_isTheorem11Alg
#print axioms Primitive.Main.prop12_of_unobstructed
end PrimitiveLayer01

-- Primitive polynomial-time Layer 2 foundations (`GaloisGroups/E2E/Primitive`)
section PrimitiveLayer2
open GaloisGroups.E2E.Primitive

-- CartProdCore
#print axioms CartProdCore.vecHom_injective
#print axioms CartProdCore.piBox_connected
#print axioms CartProdCore.aut_piBox_of_prime
#print axioms CartProdCore.CartProdCand.gal_subset_wr_of_prime
#print axioms CartProdCore.findCartCandsP_sound
#print axioms CartProdCore.paFactorizeP_sound
#print axioms CartProdCore.findCartCandsP_complete_of_prime_factor
#print axioms CartProdCore.findCartCandsP_complete_of_twoTrans
#print axioms CartProdCore.findCartCandsP_cost
#print axioms CartProdCore.paFactorizeP_cost

-- CyclotomicSLP
#print axioms CyclotomicSLP.cyclotomicIntPoly_spec
#print axioms CyclotomicSLP.bitLen_coeff_cyclotomicIntPoly_le
#print axioms CyclotomicSLP.cycSLPMul_spec
#print axioms CyclotomicSLP.cycSLPProd_spec
#print axioms CyclotomicSLP.lineCycFactor_eval
#print axioms CyclotomicSLP.fThetaCycSLPP_eval
#print axioms CyclotomicSLP.fThetaCycSLPP_scaling_hom
#print axioms CyclotomicSLP.fThetaCycSLPP_exists_nonzero_u
#print axioms CyclotomicSLP.fThetaCycSLPP_measure_le
#print axioms CyclotomicSLP.fThetaCycSLPP_cost

-- OuterShared
#print axioms OuterShared.linearIndependent_powers_of_irreducible
#print axioms OuterShared.ringSLPMul_eval
#print axioms OuterShared.ringEmitBerkowitzCharPoly_eval
#print axioms OuterShared.ringEmitBerkowitzDet_eval
#print axioms OuterShared.ringSLPBerkowitzDet_eval
#print axioms OuterShared.ringSLPBerkowitzDet_invariant
#print axioms OuterShared.ringSLPBerkowitzDet_antiinvariant
#print axioms OuterShared.ringSLPBerkowitzDet_measure_le
#print axioms OuterShared.ringSLPBerkowitzDetP_cost

-- PhaseC_HA.SharedK0
#print axioms PhaseC_HA.mkK0P_valid
#print axioms PhaseC_HA.mkK0P_size_cost
#print axioms PhaseC_HA.evalApprox_list_roots_label
#print axioms PhaseC_HA.evalApprox_symPolyNF_roots_label
#print axioms PhaseC_HA.approxSLPRootsP_cost
#print axioms PhaseC_HA.F_theta_vandermonde_3param
#print axioms PhaseC_HA.universal_tensor_partner_unique
#print axioms PhaseC_HA.f3alt_root_scalar_const
#print axioms PhaseC_HA.card_gal_le_of_f3AltParams
#print axioms PhaseC_HA.alt_b1_bounds_of_order
#print axioms PhaseC_HA.alt_bGe2_bounds_of_order

-- PhaseD_AS.CoreHelpers
#print axioms symplectic_triple_similitude_cube
#print axioms orth_even_spinor_fix_parity
#print axioms orth_minus_ell2_flip_odd
#print axioms g5_char2_s3_edge_invariants
#print axioms g5_two_step_connectivity
#print axioms g4_nondeg_partner_isometry
#print axioms g3_rpol_infinite_family_nonconj
#print axioms g3_degree_bound_log
#print axioms subsetFamilyResolventP_sound
#print axioms subsetFamilyResolventP_galois_hom
#print axioms subsetFamilyResolventP_complete
#print axioms subsetFamilyResolventP_cost
#print axioms factorOrbitsP_spec
#print axioms factorOrbitsOfP_cost
#print axioms verifyGrassB_sound
#print axioms algorithmGP_cost

-- PhaseD_AS.F1
#print axioms verifyF1Orbit_sound
#print axioms exists_tripleSLP_injective
#print axioms tryF1GraphP_sound
#print axioms tryF1OrbitP_sound
#print axioms f1BranchP_sound
#print axioms f1BranchP_cost
#print axioms f1BranchP_complete
#print axioms f1BranchP_isASBranchQRHFreeAlg

-- ComplexA4Bridge.DispatchAlpha0
#print axioms ComplexA4Bridge.FamPQuot.isNormalFamPB_iff_zmod
#print axioms ComplexA4Bridge.recogMainTripleP_correct
#print axioms ComplexA4Bridge.recogMainTripleP_cost_bound
#print axioms ComplexA4Bridge.dispatchBranch_famQ
#print axioms ComplexA4Bridge.dispatchBranch_famY2
#print axioms ComplexA4Bridge.dispatchBranch_famP
#print axioms ComplexA4Bridge.mkAlpha0NF_valid
#print axioms ComplexA4Bridge.mkAlpha0NF_gen
#print axioms ComplexA4Bridge.mkAlpha0NF_size_le
#print axioms ComplexA4Bridge.mkAlpha0NF_cost

-- ComplexA4Bridge.P1Arena
#print axioms ComplexA4Bridge.cyclotomicZ_eq_cyclotomic
#print axioms ComplexA4Bridge.cyclotomicZ_polySize_le
#print axioms ComplexA4Bridge.SLPArena.eval_toSLPAt
#print axioms ComplexA4Bridge.SLPArena.embedSLP_val
#print axioms ComplexA4Bridge.arenaBerkowitz_val
#print axioms ComplexA4Bridge.berkowitzCoeffs_eq_charpoly

-- ComplexA4Bridge.P1Vandermonde
#print axioms ComplexA4Bridge.companion_transpose_vandermonde
#print axioms ComplexA4Bridge.eval_p1ResSLP
#print axioms ComplexA4Bridge.slpMeasure_p1ResSLP_le
#print axioms ComplexA4Bridge.eval_vdmCurveAt
#print axioms ComplexA4Bridge.vdm_curve_hits_box
#print axioms ComplexA4Bridge.vdmBoxScanP_sound
#print axioms ComplexA4Bridge.vdmBoxScanP_complete
#print axioms ComplexA4Bridge.vdmBoxScanP_cost
#print axioms ComplexA4Bridge.p1VandermondeSepP_sound
#print axioms ComplexA4Bridge.p1VandermondeSepP_complete
#print axioms ComplexA4Bridge.p1VandermondeSepP_cost
#print axioms ComplexA4Bridge.p1OuterP_spec
#print axioms ComplexA4Bridge.p1OuterP_cost

-- ComplexA4Bridge.FamQRHFree
#print axioms ComplexA4Bridge.cosetsP_sound
#print axioms ComplexA4Bridge.cosetsP_complete
#print axioms ComplexA4Bridge.cosetsP_cost
#print axioms ComplexA4Bridge.solveViaAlpha0P_spec
#print axioms ComplexA4Bridge.solveViaAlpha0P_cost
#print axioms ComplexA4Bridge.eval_cyclicPolyProdSLP_root
#print axioms ComplexA4Bridge.cyclicPolyProdSLP_size_deg_le

-- ComplexA4Bridge.FamYSep
#print axioms ComplexA4Bridge.famYSepP_spec
#print axioms ComplexA4Bridge.famYSepP_cost

-- WreathLift.AlgebraicLemmas
#print axioms prod_sub_prod_norm_le
#print axioms derivedSeries_eq_bot_of_surj_normal
#print axioms exists_ker_le_of_nonabelian_simple
#print axioms diagonal_normalizer_eq_diag
#print axioms eq_of_map_eq_and_ker_inf_le
#print axioms twisted_kummer_cocycle_ratio
#print axioms constructInv_transitivity_index
#print axioms telescoping_subgroup_index
#print axioms normalSubgroupInv_subcase4b_index_drop
#print axioms simple_quotient_count_bound
#print axioms normalSubgroupInv_circuit_const
#print axioms subcase2a_contragredient_mul
#print axioms slpProd_eval_sub_norm_le
#print axioms eulerTrace_lipschitz_prec
#print axioms nf_approx_to_block_sep
#print axioms card_hom_zmod_le_two_pow
#print axioms hasWreathTowerRank_self
#print axioms wreath_normalizer_eq_comap_signHom
#print axioms case2_exact_extension_recovery

-- WreathLift.GroupHelpers
#print axioms bfsTransversalP_spec
#print axioms cost_bfsTransversalP
#print axioms pointStabChainP_spec
#print axioms cost_pointStabChainP
#print axioms checkOrbitalBlockP_sound
#print axioms checkOrbitalBlockP_complete
#print axioms cost_checkOrbitalBlockP
#print axioms findBlockSystemP_sound
#print axioms findBlockSystemP_complete
#print axioms cost_findBlockSystemP

-- WreathLift.NormalChain
#print axioms peelAbelianPrime_pow_sub
#print axioms findMinimalNormalChainP_spec
#print axioms cost_findMinimalNormalChainP

-- WreathLift.LinearAndPolyHelpers
#print axioms modPRankSolveP_spec
#print axioms cost_modPRankSolveP
#print axioms modPKernelBasisP_spec
#print axioms cost_modPKernelBasisP
#print axioms run_qevalCP
#print axioms cost_qevalCP
#print axioms nfPolyEvalAtP_spec
#print axioms cost_nfPolyEvalAtP
#print axioms cost_interpQPolyP
#print axioms cost_roundNFPolyP

-- CyclotomicSLP.AffineK0
#print axioms CyclotomicSLP.mkK0AtP_valid
#print axioms CyclotomicSLP.mkK0AtP_size_cost
#print axioms CyclotomicSLP.mkK0AtP_cost
#print axioms CyclotomicSLP.slp_inv_genGroup_of_gens
#print axioms CyclotomicSLP.combineAddScale_eval
#print axioms CyclotomicSLP.combineSLPTuple_eval
#print axioms CyclotomicSLP.combineSLPTuple_invariant
#print axioms CyclotomicSLP.combineSLPTuple_exists_sep
#print axioms CyclotomicSLP.approxSLPsAtP_spec
#print axioms CyclotomicSLP.approxSLPsAtP_size_cost
#print axioms CyclotomicSLP.sepTestSLPsP_sound
#print axioms CyclotomicSLP.sepTestSLPsP_complete
#print axioms CyclotomicSLP.sepTestSLPsP_cost
#print axioms CyclotomicSLP.combineSepSLPsP_sound
#print axioms CyclotomicSLP.combineSepSLPsP_cost
#print axioms CyclotomicSLP.solveAffineOuterK0P_sound
#print axioms CyclotomicSLP.solveAffineOuterK0P_complete
#print axioms CyclotomicSLP.solveAffineOuterK0P_cost
#print axioms CyclotomicSLP.solveAffineOuterSingleK0P_sound
#print axioms CyclotomicSLP.solveAffineOuterSingleK0P_complete
#print axioms CyclotomicSLP.solveAffineOuterSingleK0P_cost

-- ComplexA4Bridge.FamLSep (PhiGL, Geom, InvSLP, BoxScan, SolveL, Bridge)
#print axioms ComplexA4Bridge.phiGL_mul
#print axioms ComplexA4Bridge.phiGL_sl
#print axioms ComplexA4Bridge.phiGL_dgLin
#print axioms ComplexA4Bridge.phiGL_eq_det
#print axioms ComplexA4Bridge.chiZeta_apply_pow
#print axioms ComplexA4Bridge.chiZeta_ne_one_of_ne_one
#print axioms ComplexA4Bridge.powFeN_spec
#print axioms ComplexA4Bridge.famLSet_inj_on_params
#print axioms ComplexA4Bridge.famLSet_agammaL_map
#print axioms ComplexA4Bridge.lineEquivB_iff
#print axioms ComplexA4Bridge.linePt_spec
#print axioms ComplexA4Bridge.linePt_inj
#print axioms ComplexA4Bridge.lineReps_card_mul_qm1
#print axioms ComplexA4Bridge.slpMeasure_famLThetaAt_le
#print axioms ComplexA4Bridge.eval_famLThetaAt
#print axioms ComplexA4Bridge.sl_and_gl_eval_famLCycPoly
#print axioms ComplexA4Bridge.famLFZ_sl_inv
#print axioms ComplexA4Bridge.famL_box5_exists
#print axioms ComplexA4Bridge.mem_box5Quints
#print axioms ComplexA4Bridge.pairCheckAlpha0P_spec
#print axioms ComplexA4Bridge.pairCheckAlpha0P_cost
#print axioms ComplexA4Bridge.scan5Aux_sound
#print axioms ComplexA4Bridge.scan5Aux_complete
#print axioms ComplexA4Bridge.famLBoxScanP_cost
#print axioms ComplexA4Bridge.famLSepP_spec
#print axioms ComplexA4Bridge.famLSepP_cost
#print axioms ComplexA4Bridge.recogMainTripleP_classify
#print axioms ComplexA4Bridge.complexA4BridgeAffQRHFreeP_sound
#print axioms ComplexA4Bridge.complexA4BridgeAffQRHFreeP_complete
#print axioms ComplexA4Bridge.complexA4BridgeAffQRHFreeP_cost
#print axioms ComplexA4Bridge.complexA4BridgeAffQRHFreeP_isHABranchQRHFreeAlg

-- OuterShared.TschirnhausBase
#print axioms OuterShared.linearIndependent_powers_of_monicList
#print axioms OuterShared.toC_cdivQ
#print axioms OuterShared.lagrangeCoeffsQ_eval
#print axioms OuterShared.lagrangeCoeffsQ_norm_le
#print axioms OuterShared.poly_eval_le_max_on_grid
#print axioms OuterShared.substSLP_eval
#print axioms OuterShared.composeSLPs_eval
#print axioms OuterShared.composeSLPs_measure_le
#print axioms OuterShared.sumVarsSLP_eval
#print axioms OuterShared.buildVandermondeEvalSLP_eval
#print axioms OuterShared.composeTschirnhausSLPs_eval
#print axioms OuterShared.composeTschirnhausSLPs_measure_le

-- OuterShared.Tschirnhaus
#print axioms OuterShared.mProjRingEntries_dims
#print axioms OuterShared.ringLinearMatrix_mProjRingEntries
#print axioms OuterShared.ringEntryConstBits_mProjRingEntries_le
#print axioms OuterShared.mProjBaseSLPs_homogeneous
#print axioms OuterShared.mProjTschirnhausP_eval
#print axioms OuterShared.mProjTschirnhausP_invariant
#print axioms OuterShared.mProjTschirnhausP_antiinvariant
#print axioms OuterShared.vandermondeSeqRoundP_nonvanishing
#print axioms OuterShared.mProjTschirnhausP_nonvanishing
#print axioms OuterShared.mProjTschirnhausP_nonvanishing_dyadic
#print axioms OuterShared.mProjTschirnhausP_measure_le
#print axioms OuterShared.mProjTschirnhausP_cost

-- OuterShared.ChebCert
#print axioms OuterShared.cyclicNormal_abQuot_cheb_sound
#print axioms OuterShared.cyclicNormal_abQuot_cheb_complete
#print axioms OuterShared.cyclicNormal_lift_cheb_sound
#print axioms OuterShared.cyclicNormal_lift_cheb_complete
#print axioms OuterShared.resRootsBound_ok
#print axioms OuterShared.resRootsBound_ne_none
#print axioms OuterShared.certReadingP_some
#print axioms OuterShared.certReadingP_isSome
#print axioms OuterShared.certReadingP_frob
#print axioms OuterShared.cert2LoopP_spec
#print axioms OuterShared.exists_chebHitsAt_of_qrh
#print axioms OuterShared.exists_chebCert_cutoff
#print axioms OuterShared.cyclicNormalChebCertP_sound
#print axioms OuterShared.cyclicNormalChebCertP_complete
#print axioms OuterShared.cyclicNormalChebCertP_cost
#print axioms OuterShared.cyclicNormalChebCertP_cost_polyB

-- PhaseD_AS.G5
#print axioms buildSympSpaceData?_q_le
#print axioms canonFinList_toFinset
#print axioms canonFinList_eq_iff
#print axioms nodup_eraseDups_g5
#print axioms card_finF
#print axioms stdSympEven_isAlt
#print axioms stdSympEven_nondeg
#print axioms mem_gammaSp_of_preserves_perp
#print axioms psp_le_of_primitive_pgammaSp
#print axioms mem_sup_span_iff_perp
#print axioms onLine_iff_forall_perp
#print axioms card_projectivization_mul
#print axioms verifySympSpaceB_geom
#print axioms isPreprimitive_of_connected_pairOrbs
#print axioms domClasses_invariant
#print axioms powFin_spec
#print axioms findFieldAuts_spec
#print axioms sympTransvG5_mem_Sp
#print axioms frobPermG5_mem_gammaSp
#print axioms char2_gammaSp_eq_frob_mul_sp_of
#print axioms sympTransvOnM_spec
#print axioms sympTransvOnM_gen_PSp
#print axioms frobOnM_spec
#print axioms findSympPairs?_spec
#print axioms buildSympSpaceData?_complete
#print axioms hypQ0_polar
#print axioms trAS_eq_zero_iff
#print axioms card_trAS_eq_zero
#print axioms binary_quad_counts
#print axioms quad_sum_counts
#print axioms quadShift_mem_OmegaEpsF_iff
#print axioms card_OmegaEpsF_mul_two
#print axioms card_Sp_le
#print axioms card_gammaSpOmegaF_le
#print axioms five_le_of_n_pow_eight_lt
#print axioms sympTransv_on_OmegaEpsF
#print axioms spOmegaF_transitive
#print axioms witt_on_OmegaEpsF
#print axioms spOmegaF_trans_isoEdge
#print axioms spOmegaF_trans_para4
#print axioms exists_orth_complement_pair
#print axioms two_step_connectivity_G5
#print axioms inc_injective_G5
#print axioms exists_mem_OmegaEpsF
#print axioms exists_form_vanishing_pair
#print axioms exists_dom_witness_sep
#print axioms psp_pairOrb_connected
#print axioms g5_orbit_setup
#print axioms tryG5SpaceP_cost
#print axioms tryG5PairP_cost
#print axioms f2Q_G5BranchP_cost
#print axioms tupleOrbFastP_block_closed
#print axioms inc_perm_equivariant
#print axioms liftPermViaInc?_spec
#print axioms genGroup_gensM_eq
#print axioms tryG5SpaceP_sound
#print axioms f2Q_G5BranchP_sound
#print axioms f2Q_G5BranchP_complete
#print axioms f2Q_G5BranchP_isASBranchQRHFreeAlg

-- CartProdCore.CoordTowerBase & CoordTower
#print axioms CartProdCore.resFactorWithOrbitsP_spec
#print axioms CartProdCore.resFactorWithOrbitsP_cost
#print axioms CartProdCore.firstSomeLabResP_sound
#print axioms CartProdCore.firstSomeLabResP_complete
#print axioms CartProdCore.firstSomeLabResP_cost
#print axioms CartProdCore.findFiberResP_sound
#print axioms CartProdCore.findFiberResP_complete
#print axioms CartProdCore.findFiberResP_cost
#print axioms CartProdCore.findTopResP_sound
#print axioms CartProdCore.findTopResP_complete
#print axioms CartProdCore.findTopResP_cost
#print axioms CartProdCore.galPermGroup_slice_eq_coordCompGroup
#print axioms CartProdCore.buildCoordTowerBaseP_sound
#print axioms CartProdCore.buildCoordTowerBaseP_complete
#print axioms CartProdCore.buildCoordTowerBaseP_cost
#print axioms CartProdCore.resFactorOrbitsP_spec
#print axioms CartProdCore.filterFinOrbs_spec
#print axioms CartProdCore.firstSomeOrbitsFilterP_sound
#print axioms CartProdCore.firstSomeOrbitsFilterP_cost
#print axioms CartProdCore.paCoordTupleOrbP_sound
#print axioms CartProdCore.paCoordTupleOrbP_complete
#print axioms CartProdCore.paCoordTupleOrbP_cost
#print axioms CartProdCore.paAnchoredPointOrbP_sound
#print axioms CartProdCore.paAnchoredPointOrbP_complete
#print axioms CartProdCore.paAnchoredPointOrbP_cost
#print axioms CartProdCore.paIntraBlockOrbP_sound
#print axioms CartProdCore.paIntraBlockOrbP_complete
#print axioms CartProdCore.paIntraBlockOrbP_cost

-- PhaseC_HA.F3ClB1Recog
#print axioms PhaseC_HA.FFOps.pow_eq
#print axioms PhaseC_HA.exists_ringEquiv_galoisField
#print axioms PhaseC_HA.checkFieldOps_of_equiv
#print axioms PhaseC_HA.extractNullVec_spec
#print axioms PhaseC_HA.matRank_full_iff
#print axioms PhaseC_HA.rref_complete_dim_one
#print axioms PhaseC_HA.quadForm_unique_of_vanish_singular
#print axioms PhaseC_HA.solveOrthForm?_sound
#print axioms PhaseC_HA.solveOrthForm?_complete
#print axioms PhaseC_HA.hermForm_unique_of_vanish_isotropic
#print axioms PhaseC_HA.checkFrobAut_sound
#print axioms PhaseC_HA.checkFrobAut_pow_q0
#print axioms PhaseC_HA.solveUnitaryForm?_sound
#print axioms PhaseC_HA.solveUnitaryForm?_complete
#print axioms PhaseC_HA.factorPrimePow?_sound
#print axioms PhaseC_HA.factorPrimePow?_complete
#print axioms PhaseC_HA.F3ClB1Model.valid_implies_isF3ClB1Gal
#print axioms PhaseC_HA.valid_implies_isF3ClB1Gal
#print axioms PhaseC_HA.char2_sp_gov_index_not_dvd_pow2
#print axioms PhaseC_HA.card_GammaOV_any_le
#print axioms PhaseC_HA.card_GammaUV_any_le
#print axioms PhaseC_HA.card_GammaSp_any_le
#print axioms PhaseC_HA.card_GOV_ge_pow
#print axioms PhaseC_HA.card_SUV_ge_pow
#print axioms PhaseC_HA.card_Sp_ge_pow
#print axioms PhaseC_HA.omegaV_le_g0_of_vtrans_and_orbits
#print axioms PhaseC_HA.suV_le_g0_of_vtrans_and_orbits
#print axioms PhaseC_HA.buildUncoord?_sound
#print axioms PhaseC_HA.buildUncoord?_complete
#print axioms PhaseC_HA.extractAffGeom3?_sound
#print axioms PhaseC_HA.extractAffGeom3?_complete
#print axioms PhaseC_HA.extractAffGeom2?_sound
#print axioms PhaseC_HA.extractAffGeom2?_complete
#print axioms PhaseC_HA.candidateOrbits_sound
#print axioms PhaseC_HA.candidateOrbits_complete
#print axioms PhaseC_HA.vTrans_le_of_form_and_orbits
#print axioms PhaseC_HA.f3ClB1RecogP_sound
#print axioms PhaseC_HA.f3ClB1RecogP_complete
#print axioms PhaseC_HA.f3ClB1RecogP_cost

-- PhaseA_TW_HC_CD.ProductAlgebraBase & ProductAlgebra
#print axioms PhaseA_TW_HC_CD.productGroup_iff_le_vecHom_range
#print axioms PhaseA_TW_HC_CD.baseGroup_le_iff_wrBase
#print axioms PhaseA_TW_HC_CD.baseGroup_le_map_vecHom_iff_wrBase
#print axioms PhaseA_TW_HC_CD.productForm_unique
#print axioms PhaseA_TW_HC_CD.coordCompGroup_eq_prodCompGroup
#print axioms PhaseA_TW_HC_CD.prodCompGroup_isPreprimitive_of_global
#print axioms PhaseA_TW_HC_CD.coord_prim_of_global_prim
#print axioms PhaseA_TW_HC_CD.productGroup_of_not_isPrimeGraph
#print axioms PhaseA_TW_HC_CD.cartPrime_of_holomorph_comp
#print axioms PhaseA_TW_HC_CD.cartPrime_of_tw_hc
#print axioms PhaseA_TW_HC_CD.isMinimalNormal_sdSocle
#print axioms PhaseA_TW_HC_CD.cartPrime_of_sd_comp
#print axioms PhaseA_TW_HC_CD.cartPrime_of_cd
#print axioms PhaseA_TW_HC_CD.card_holomorphPerm_lt_cube
#print axioms PhaseA_TW_HC_CD.card_holomorph_pow_le
#print axioms PhaseA_TW_HC_CD.cd_unlinked_socle_of_le_prod_sdTop
#print axioms PhaseA_TW_HC_CD.cd_unlinked_socle_of_prim_cd2

-- PhaseB_PA_Cameron_F1.F1Algebra
#print axioms PhaseB_PA_Cameron_F1.isPAType_of_isPAF1Comp
#print axioms PhaseB_PA_Cameron_F1.partAct_transitive
#print axioms PhaseB_PA_Cameron_F1.card_equipartition_mul
#print axioms PhaseB_PA_Cameron_F1.f1_a_eq_two_card_le_pow_eight
#print axioms PhaseB_PA_Cameron_F1.f1_bounds_of_d_ge_eight
#print axioms PhaseB_PA_Cameron_F1.f1_d_ge_eight_and_four_pow_lt
#print axioms PhaseB_PA_Cameron_F1.isPreprimitive_of_transitive_equipartition
#print axioms PhaseB_PA_Cameron_F1.f1_giant_cert_of_irred
#print axioms PhaseB_PA_Cameron_F1.equipartitionB2EquivKSet_equivar
#print axioms PhaseB_PA_Cameron_F1.isPreprimitive_of_transitive_kset
#print axioms PhaseB_PA_Cameron_F1.f1_b2_reducible_is_cameron

-- PhaseC_HA.F3Alt
#print axioms PhaseC_HA.heavyAdj_model_iff
#print axioms PhaseC_HA.para_unique_model
#print axioms PhaseC_HA.aut_alternating_of_linear
#print axioms PhaseC_HA.aut_model_linear
#print axioms PhaseC_HA.aut_model_b1_rigidity
#print axioms PhaseC_HA.aut_model_bGe2_of_aligned
#print axioms PhaseC_HA.checkSLPsDistinctP_sound
#print axioms PhaseC_HA.checkSLPsDistinctP_complete
#print axioms PhaseC_HA.checkSLPsDistinctP_cost
#print axioms PhaseC_HA.reconSliceCore_complete
#print axioms PhaseC_HA.certify_Ac_and_V
#print axioms PhaseC_HA.buildAcTupleBlocks_spec
#print axioms PhaseC_HA.certAcVP_sound
#print axioms PhaseC_HA.certAcVP_complete
#print axioms PhaseC_HA.certAcVP_cost
#print axioms PhaseC_HA.reconPGe5B1_sound
#print axioms PhaseC_HA.reconPGe5B1_complete
#print axioms PhaseC_HA.outerQuotientHom_spec
#print axioms PhaseC_HA.buildPOutGeneralP_sound
#print axioms PhaseC_HA.buildPOutGeneralP_complete
#print axioms PhaseC_HA.buildPOutGeneralP_cost
#print axioms PhaseC_HA.f3AltParams_to_model
#print axioms PhaseC_HA.f3AltB1P_isHABranchQRHFreeAlg
#print axioms PhaseC_HA.expandMultiTree_spec
#print axioms PhaseC_HA.alignTensorModel_sound
#print axioms PhaseC_HA.aut_model_bGe2_of_diag_iso
#print axioms PhaseC_HA.reconRawTensor_complete
#print axioms PhaseC_HA.alignTensorModel_complete
#print axioms PhaseC_HA.f3AltBGe2P_isHABranchQRHFreeAlg

-- PhaseB_PA_Cameron_F1.CameronStructBridge
#print axioms PhaseB_PA_Cameron_F1.permCongr_camSwapEquiv_wrToFinPerm
#print axioms PhaseB_PA_Cameron_F1.five_le_m_of_isPAType_isCameron
#print axioms PhaseB_PA_Cameron_F1.two_pow_r_le_deg_of_struct
#print axioms PhaseB_PA_Cameron_F1.condC_iff_ker_nontrivial
#print axioms PhaseB_PA_Cameron_F1.condC_pull_iff_galLab_ker_nontrivial

-- PhaseA_TW_HC_CD.ProductSetup
#print axioms PhaseA_TW_HC_CD.buildSliceTowerP_sound
#print axioms PhaseA_TW_HC_CD.buildSliceTowerP_complete
#print axioms PhaseA_TW_HC_CD.buildSliceTowerP_cost
#print axioms PhaseA_TW_HC_CD.coarsenCartCandsP_sound
#print axioms PhaseA_TW_HC_CD.coarsenCartCandsP_complete
#print axioms PhaseA_TW_HC_CD.coarsenCartCandsP_cost
#print axioms PhaseA_TW_HC_CD.sliceLandauCompP_sound
#print axioms PhaseA_TW_HC_CD.sliceLandauCompP_complete
#print axioms PhaseA_TW_HC_CD.sliceLandauCompP_cost

-- WreathLift.TowerSetup
#print axioms GaloisGroups.E2E.Primitive.buildTowerNodeP_spec
#print axioms GaloisGroups.E2E.Primitive.buildTowerStepP_spec
#print axioms GaloisGroups.E2E.Primitive.buildTowerP_spec
#print axioms GaloisGroups.E2E.Primitive.buildTowerP_cost

-- WreathLift.GiantCoreSpec
#print axioms GaloisGroups.E2E.Primitive.giantCoreRecP_spec
#print axioms GaloisGroups.E2E.Primitive.giantCoreRecP_cost
#print axioms GaloisGroups.E2E.Primitive.giantCoreSLPBndP_spec
#print axioms GaloisGroups.E2E.Primitive.giantCoreSLPP_spec
#print axioms GaloisGroups.E2E.Primitive.giantCoreSLPBndP_cost
#print axioms GaloisGroups.E2E.Primitive.giantCoreSLPP_cost

-- Main.Common and Main.QRHFree Layer 3 dispatch
#print axioms GaloisGroups.E2E.Primitive.Main.frontEndP_isPolyOrderCutoffAlg
#print axioms GaloisGroups.E2E.Primitive.Main.qrhFreeEntries_spec
#print axioms GaloisGroups.E2E.Primitive.Main.primitiveQRHFreeBranchP_isBranchQRHFreeOn
#print axioms GaloisGroups.E2E.Primitive.Main.primitiveQRHFreeProg_isPrimitivePolyQRHFreeOn_domain
#print axioms GaloisGroups.E2E.Primitive.Main.primitiveMainQRHFreeProg_primitiveTheoremAClauses_of_domain
#print axioms GaloisGroups.E2E.Primitive.Main.primitiveMainQRHFreeProg_isPrimitiveMainTheoremA_of_domain
#print axioms GaloisGroups.E2E.Primitive.Main.primitiveMainQRHFreeProg_primitiveTheoremAClauses_of_cover
#print axioms GaloisGroups.E2E.Primitive.Cost.primitiveQRHFreeProg_cost

-- OuterShared.TschirnhausKSN
#print axioms GaloisGroups.E2E.Primitive.OuterShared.mProjKSNMatrix_equivariant
#print axioms GaloisGroups.E2E.Primitive.OuterShared.mProjKSNTschirnhausP_eval
#print axioms GaloisGroups.E2E.Primitive.OuterShared.mProjKSNTschirnhausP_invariant
#print axioms GaloisGroups.E2E.Primitive.OuterShared.mProjKSNTschirnhausP_antiinvariant
#print axioms GaloisGroups.E2E.Primitive.OuterShared.mProjKSNTschirnhausP_nonvanishing_dyadic
#print axioms GaloisGroups.E2E.Primitive.OuterShared.mProjKSNTschirnhausP_measure_le
#print axioms GaloisGroups.E2E.Primitive.OuterShared.mProjKSNTschirnhausP_cost

-- OuterShared.Orth2fKSN
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.findIrredC0_spec
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.findMuGenerator_spec
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.buildTransvAct_spec
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNBuildP_sound
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNBuildP_complete
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNDicksonSLPP_eval
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.involution_det_eq_neg_one_of_trace
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.gaussSum_hyperbolic
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.gaussSum_normF4
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.selectIndepRows_linearIndependent
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.selectIndepRows_span
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.selectIndepRows_card_le
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNPrecBound_ge

-- PhaseA_TW_HC_CD.CDAlign
#print axioms GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdRecoverSlicesP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdRecoverSlicesP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdRecoverSlicesP_cost

-- PhaseD_AS.F2LKSpace
#print axioms GaloisGroups.E2E.Primitive.f2LOuterPtsP_sound
#print axioms GaloisGroups.E2E.Primitive.f2LOuterPtsP_complete
#print axioms GaloisGroups.E2E.Primitive.f2LOuterQRHFreeP_sound
#print axioms GaloisGroups.E2E.Primitive.f2LBranchQRHFreeP_isASBranchQRHFreeAlg

-- PhaseC_HA.F3ClB1OuterBase
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.ffNeg_eq
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.ffInv_eq
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.ffFpBasis_spec

-- PhaseC_HA.F3ClB1OuterBasis
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.mkUnitaryCtx
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.mkOrthCtx
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.unitaryOrthoBasis?_spec
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.orthOddOrthoBasis?_spec
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.orthEvenBasis?_spec
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.orthoCoords_recon_id


-- PhaseD_AS.G4Recog.NKGenOrthAux
#print axioms GaloisGroups.E2E.Primitive.exists_hyp_pair_orth
#print axioms GaloisGroups.E2E.Primitive.span_sing_eq_top_of_hyp_orth
#print axioms GaloisGroups.E2E.Primitive.exists_lift_pomega_subspace
#print axioms GaloisGroups.E2E.Primitive.nk_orth_inc_iff
#print axioms GaloisGroups.E2E.Primitive.nk_orth_block_sep

-- PhaseD_AS.G4Recog.NKGenSUAux
#print axioms GaloisGroups.E2E.Primitive.nk_su_inc_iff
#print axioms GaloisGroups.E2E.Primitive.nk_su_block_sep

-- PhaseC_HA.F3ClBGe2Recog.CompPolarSU
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2RecoverPolarForm_complete_su
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_singleFactor_pres_diag_is_trans
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2RecoverTransPerms_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_stabOrth_orbit_ge
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_stabSL_orbit_ge
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_stabSp_orbit_ge
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_stabSU_orbit_ge
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_tupleOrbBoundedP_nodup
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_tupleOrbBoundedP_closed
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2SmallOrbitUnion_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2SmallLine_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2BuildBasisFromPerms_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_okΓInv_okIrredG0_checkAGL_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_herm_exists_orth_in_compl
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_quad_exists_orth_in_compl
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2RecoverSliceFQ_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f3ClBGe2RecogP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2AlignFQSpaceA_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2AlignSlicesFQ_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_unpack_geom_pkg
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_projHom_eq_one_of_fixes_SA
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.c2_tryGam_complete

-- PhaseD_AS.G4Recog.ActionCompleteTS
#print axioms GaloisGroups.E2E.Primitive.g4RecogCandsP_complete_ts
#print axioms GaloisGroups.E2E.Primitive.nk_partner_and_gens_orth
#print axioms GaloisGroups.E2E.Primitive.nk_partner_and_gens_sp
#print axioms GaloisGroups.E2E.Primitive.nk_partner_and_gens_su

-- PhaseD_AS.G3Flag.ChebCoord
#print axioms GaloisGroups.E2E.Primitive.findTuple2FactorsP_spec
#print axioms GaloisGroups.E2E.Primitive.findTuple2FactorsP_cost
#print axioms GaloisGroups.E2E.Primitive.g3CoordP_sound
#print axioms GaloisGroups.E2E.Primitive.g3CoordP_good
#print axioms GaloisGroups.E2E.Primitive.g3CoordP_cost

-- PhaseD_AS.G3Flag
#print axioms GaloisGroups.E2E.Primitive.g3_exists_e1Graph
#print axioms GaloisGroups.E2E.Primitive.tryG3GraphP_complete
#print axioms GaloisGroups.E2E.Primitive.g3RecogP_complete
#print axioms GaloisGroups.E2E.Primitive.g3OuterQRHFreeP_sound
#print axioms GaloisGroups.E2E.Primitive.g3OuterQRHFreeP_complete
#print axioms GaloisGroups.E2E.Primitive.g3OuterQRHFreeP_cost
#print axioms GaloisGroups.E2E.Primitive.g3BranchQRHFreeP_sound
#print axioms GaloisGroups.E2E.Primitive.g3BranchQRHFreeP_complete
#print axioms GaloisGroups.E2E.Primitive.g3BranchQRHFreeP_cost
#print axioms GaloisGroups.E2E.Primitive.g3BranchQRHFreeP_isASBranchQRHFreeAlg
#print axioms GaloisGroups.E2E.Primitive.g3OuterChebP_cost
#print axioms GaloisGroups.E2E.Primitive.g3BranchP_cost
#print axioms GaloisGroups.E2E.Primitive.g3BranchP_isASBranchAlg

-- PhaseD_AS.G4Recog
#print axioms GaloisGroups.E2E.Primitive.g4RecogCandsP_complete_nondeg
#print axioms GaloisGroups.E2E.Primitive.g4RecogCandsP_complete_sing
#print axioms GaloisGroups.E2E.Primitive.g4RecogCandsP_complete
#print axioms GaloisGroups.E2E.Primitive.g4RecogP_complete
#print axioms GaloisGroups.E2E.Primitive.g4RecogP_complete_qrhFree
#print axioms GaloisGroups.E2E.Primitive.g4RecogP_complete_complexPoly

-- PhaseB_PA_Classical
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fMProjDataP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fMProjDataP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fDicksonSLPP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paThmB1CutP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paThmB1CutP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paThmB1CutP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSpCaseQ2InvP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmegaOddDimSignInvP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paTopGalP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paTopGalP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paQuotientLiftP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.f3_hering_c3_bridge
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineSocleEqBase
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.m2CurveAt_sep_exists
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUM2VandermondeInvP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUP1CurveInvP_hitting
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUBoundedProg_isPABranchAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUWreathP0AdicProg_isPABranchQRHAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.pa_Sp_transvection_generation
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paClassicalPSpPOmegaProg_isPABranchAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineRecogP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineRecogP_complete_bridge
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineRecogP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffOuterInvBundleP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL1LinkP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL2NormalizerLiftP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.stepL2_ker_piOut_eq_M0_mul_center
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineHAProg_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineHAProg_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineHAProg_isHABranchQRHFreeAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAClP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAClP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAClP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAAltP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAAltP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAAltP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartAP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_invGates_le_ambient
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_invGates_le_degree
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_candCount_le
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0HBReduceP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0HBReduceP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0HBReduceP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PrimeKummerStepP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0PartBP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL0KummerChainP_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_hbOrder_le_ambient
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_kummerRank_le_coords
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_kummerLevels_le_ambient
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.l0_partBLevels_le_inSize
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.ksnNonvanishing_basis_independent
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.fromBlocks_one_ker_eq_zero_iff
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.fromBlocks_one_det_ne_zero_iff
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.pullback_diagonal_nonvanishing
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.oPlus_witness_of_base_and_step
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.oMinus_witness_of_base_and_step
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.o6m_base_nonvanishing
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNBuildP_cost
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNPrecBound_polyB
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNDicksonSLPP_invariant
#print axioms GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.orth2fKSNDicksonSLPP_cost
#print axioms GaloisGroups.E2E.Primitive.small_nfPolyMulAux
#print axioms GaloisGroups.E2E.Primitive.nfPolyMul_size_aux
#print axioms GaloisGroups.E2E.Primitive.nfPolyMul_size_le
#print axioms GaloisGroups.E2E.Primitive.testPairLinkP_cost
#print axioms GaloisGroups.E2E.Primitive.giantLinkPartition
#print axioms GaloisGroups.E2E.Primitive.giantLinkSocle_of_socleLinkInput
#print axioms GaloisGroups.E2E.Primitive.giantLinkSocle_of_blockData
#print axioms GaloisGroups.E2E.Primitive.final_bound

-- Cameron branch, PA-F1 branch, G4 elliptic-plane cycles, Case 2 separation helpers, F3.cl b = 1 Dickson input
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronBranchProgWith_isPABranchAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronBranchProg_isPABranchAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronPolyProgWith_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronPolyProgWith_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronPolyProgWith_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronPolyProgWith_isPABranchAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1BranchProgWith_isPABranchAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1BranchProg_isPABranchAlg
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1BranchProg_sound
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1BranchProg_complete
#print axioms GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1BranchProg_cost
#print axioms GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4EllProdSLP_eval
#print axioms GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4EllProdSLP_perm_sign
#print axioms GaloisGroups.E2E.Primitive.findBetaSepParamsP_spec
#print axioms GaloisGroups.E2E.Primitive.cost_findBetaSepParamsP
#print axioms GaloisGroups.E2E.Primitive.findThetaSepP_spec
#print axioms GaloisGroups.E2E.Primitive.cost_findThetaSepP
#print axioms GaloisGroups.E2E.Primitive.findTransversalSepP_spec
#print axioms GaloisGroups.E2E.Primitive.cost_findTransversalSepP
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.orthGeomBuild_wf
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.orthGeomOfModel?_isSome
#print axioms GaloisGroups.E2E.Primitive.PhaseC_HA.f2qCheckB_of_valid

end PrimitiveLayer2
