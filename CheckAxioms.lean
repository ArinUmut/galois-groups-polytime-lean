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
