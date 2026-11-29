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
