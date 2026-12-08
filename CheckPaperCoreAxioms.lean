import GaloisGroups.E2E.Primitive.PaperCore

/-!
# Axiom audit of the `PaperCore` headline theorems

Every theorem below is a headline deliverable of one of the three `PaperCore`
pillars (`LeviMellin`, `Census`, `PadicTransfer`).  Each must depend only on
`propext`, `Classical.choice` and `Quot.sound`; any other axiom (in particular
`sorryAx`) is a defect.  Checked by reading the `#print axioms` output of this
file.
-/

/-! ## Pillar 1: `LeviMellin` -/

-- `lm01` `LeviIndex`: Levi complement index/scalar bounds, Hermitian norm and
-- determinant surjectivity, line-product parametrization, scalar count.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.card_zmultiples_zmod
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.index_zmultiples_zmod
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.isoCount_closed
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.sq_sub_one_dvd_isoCount
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.isoPoints_mul
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.hermitian_norm_surjective
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.exists_unit_scalar

-- `lm02` `DieudonneComm`: commutator perfection of `GL`/`SL` and `GU`/`SU`,
-- the `(d, q_0) = (3, 2)` exception, and character factorization through `det`.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.commutator_GLV_eq_SLV
#print axioms GaloisGroups.E2E.Primitive.PaperCore.commutator_GUV_eq_SUV
#print axioms GaloisGroups.E2E.Primitive.PaperCore.commutator_GUV_eq_SUV_fin
#print axioms GaloisGroups.E2E.Primitive.PaperCore.commutator_GUV_eq_SUV_of_classicalPolarGeneration
#print axioms GaloisGroups.E2E.Primitive.PaperCore.character_eq_of_det_pow
#print axioms GaloisGroups.E2E.Primitive.PaperCore.not_isPerfect_perm_fin3
#print axioms GaloisGroups.E2E.Primitive.PaperCore.gcd_linear_exceptions

-- `lm03` `MellinSemiInv`: the Levi transformation law, `P_1^{(m)}`-invariance,
-- the scalar shift and the unitary Frobenius twist `C_r(θ) ∈ μ_m`.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.mellinPoly_ne_zero
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.mellinChar_mem_rootsOfUnity
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.mellinChar_mul
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.eq_theta_comp_det
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.levi_seminvariant
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.frobTwist_mem_rootsOfUnity
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.frobTwist_refl
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.map_rename_p1m
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.eval_p1m

-- `lm04` `IncidenceDistinct`: incidence distinctness for linear subspaces,
-- flags/antiflags and unitary totally isotropic / non-degenerate spaces.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.Incidence.pairwiseDistinct_iff
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.Incidence.holds_iff
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.linInc_injective
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.flagIncP_injective
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.flagIncH_injective
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.flagIncP_ne_flagIncH
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.finrank_orthoCompl_eq
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.uniIsoInc_one_eq
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.uniIsoInc_one_injective

-- `lm05` `ThreePieceStab`: the three-piece `V`-stabilizer and squarefree
-- resolvent separation.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.jPoly_ne_of_ne
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.p1m_root_separation
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.exists_separating_assignment
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.threePiece_stabilizer
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.resolvent_ne_zero
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.separable_resolvent_iff
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.roots_nodup_resolvent_iff
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.separable_resolvent_of_coset_reps

-- `lm06` `RouteIIWitness`: depth-3 semi-invariants, `{0,1}`-witness
-- non-vanishing, the `(3, 2)` edge case and the deterministic PIT bypass.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.HPSL_seminvariant
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.HPSU_seminvariant
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.eval_mellinPoly_witness_ne_zero
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.eval_orbitSum_witness_ne_zero
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.eval_orbitSum_witness_pow_eq_one
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.exists_param_all_ne_zero
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.exists_param_of_poly_family
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.two_mul_g_mul_f_lt_three_log
#print axioms GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.quad_eq_zero_of_twoTransitive_of_char

/-! ## Pillar 2: `Census` -/

-- `cn01` `SporadicCensus`: `thm:census` for the sporadic and Tits groups.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.census_reduction
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.Sporadic.group_census_reduction
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.Sporadic.autOrder_lt_minDegree_pow_eight
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.Sporadic.minDegree_pow_seven_lt_pow_eight
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.Sporadic.Tits_census
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.Sporadic.Monster_census
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.Sporadic.all_complete

-- `cn02` `ExceptionalCensus`: `tab:rd-exceptional` and `thm:census` for the
-- exceptional Lie families.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ExceptionalFamily.aut_lt_mmin_pow_eight
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ExceptionalFamily.aut_lt_q_pow_orderExp
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ExceptionalFamily.G2_four_mmin_lt_generic
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ExceptionalFamily.census_exceptional
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ExceptionalFamily.all_orderExp_le_budget

-- `cn03` `ClassicalCutoffs`: `tab:rd-classical`, triality, `lem:rd-small-types`
-- and `prop:rd-affine`.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ClassicalCutoffs.small_types_order_bound
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ClassicalCutoffs.table_classical_cutoff
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ClassicalCutoffs.triality_cutoff
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ClassicalCutoffs.seven_small_classical_pairs
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ClassicalCutoffs.product_action_order_le
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ClassicalCutoffs.component_order_gt_eight

-- `cn04` `ChebyshevExponents`: the Chebyshev/prime-product bound and the
-- stage-by-stage exponent inequalities.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents.log_two_lt
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents.theta_gap_of_RS
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents.exists_prime_not_dvd
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents.dominatingExp_gt_eight
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents.dominating_lll_lt
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents.pipeline_cost
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents.route2_cost

-- `cn05` `MasterCensus`: the unified `thm:census` and the uniform exponent
-- summary.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.master_census
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.master_census_sharp
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.census_reduction_eight
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.uniformExponent_eq
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.all_branch_exponents_le_uniform
#print axioms GaloisGroups.E2E.Primitive.PaperCore.Census.unified_pipeline_cost

/-! ## Pillar 3: `PadicTransfer` -/

-- `pt01` `PrimeSelect`: existence of an unramified prime `p_0` avoiding the
-- discriminant / resultant with an explicit polynomial bound.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.primeBound_le_poly
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.leastPrimeNotDvd_odd
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.leastPrimeNotDvd_le_poly
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.exists_least_prime_not_dvd_int_le
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.primeSelect_discriminant
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.primeSelectWork_poly

-- `pt02` `LabelTransfer`: literal label preservation under
-- `ℓ_ℂ ↔ ℓ_{p_0}` transport and semi-invariant / stabilizer transfer.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.galLab_le_perm
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.galLab_indep
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.galLab_transport
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.rho_transport
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.mem_stabilizer_galLab
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.order_bound_PA

-- `pt03` `TransferBridge`: the combined algebraic transfer theorem for
-- Levi--Mellin separation on the literal `ℓ_{p_0}` labels.
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.exists_padicLabelPrime
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.separatesCosets_thetaAf_labelled
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.separatesCosets_thetaAfUni_labelled
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.separable_resolvent_of_transported_separation
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.galLab_padic_eq_conj
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.padic_threePiece_separation
#print axioms GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.padic_threePiece_resolvent
