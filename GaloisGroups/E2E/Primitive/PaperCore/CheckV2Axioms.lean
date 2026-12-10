import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.SoundDispatch
import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.GraphOrientation
import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.SocleCert
import GaloisGroups.E2E.Primitive.PaperCore.SingleExp.EquivariantLayer
import GaloisGroups.E2E.Primitive.PaperCore.SingleExp.GiantCoreTree
import GaloisGroups.E2E.Primitive.PaperCore.SingleExp.SingleExpBounds
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.UnitaryNormSemiInv
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.VectorSeparators
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.OrthogonalSigns
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.AffineChar2AndTensor
import GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec.PolarAndKneserRec
import GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec.PitAndGreedySep

/-!
# Axiom audit for the V2 PaperCore pillars

`GaloisGroups.E2E.Primitive.PaperCore.CheckV2Axioms`

Prints the axiom dependencies of the headline theorems of the twelve V2 modules
(`Dispatch`, `SingleExp`, `AffineKernels`, `CombinatorialRec`) with `#print axioms`.
Every audited theorem must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace GaloisGroups.E2E.Primitive.PaperCore

/-! ## Dispatch -/

#print axioms Dispatch.firstAccept_dispatch
#print axioms Dispatch.conjugate_root
#print axioms Dispatch.mem_galois_of_root
#print axioms Dispatch.stabilizer_eq_of_separated

#print axioms Dispatch.OrientationPlus.index_le_two
#print axioms Dispatch.orientationSumTwist_eq_of_mem
#print axioms Dispatch.orientationSumTwist_eq_neg_of_not_mem
#print axioms Dispatch.orientationSumTwist_sq
#print axioms Dispatch.exists_power_sum_ne
#print axioms Dispatch.map_orbitProduct
#print axioms Dispatch.map_partProduct
#print axioms Dispatch.coeff_partProduct_mem_fixedField

#print axioms Dispatch.goursat_lifting
#print axioms Dispatch.goursat_graph
#print axioms Dispatch.six_mul_lt_of_sq_add_sq_add_two_lt_seven_mul
#print axioms Dispatch.pow_nine_gt_four_pow
#print axioms Dispatch.centralBinom_div_two_pow_nine_gt
#print axioms Dispatch.doubleFactorial_odd_pow_nine_gt_four_pow
#print axioms Dispatch.affinePlane_subset_of_mem

/-! ## SingleExp -/

#print axioms SingleExp.rename_Theta
#print axioms SingleExp.rename_Theta'
#print axioms SingleExp.mem_wreathSet_iff
#print axioms SingleExp.SignTorsor.mk_eq_mk_iff
#print axioms SingleExp.SignTorsor.exists_unique_smul_of_snd_eq

#print axioms SingleExp.normalizer_diag_eq
#print axioms SingleExp.eq_of_map_eq_of_inf_ker_eq
#print axioms SingleExp.index_le_pow_of_relIndex_le
#print axioms SingleExp.blockTree_potential_le_pow_size

#print axioms SingleExp.log2_cube_bound
#print axioms SingleExp.dominant_exponent
#print axioms SingleExp.margin_below_58
#print axioms SingleExp.natSize_prod_le_add_one

/-! ## AffineKernels -/

#print axioms AffineKernels.HermitianSpace.normOne_of_norm_smul_eq_one
#print axioms AffineKernels.HermitianSpace.normOne_smul_free
#print axioms AffineKernels.HermitianSpace.UnitaryGroup_image_S_norm
#print axioms AffineKernels.HermitianSpace.prodInv_mulVec_diagonal

#print axioms AffineKernels.sl_range_eq_ker_det
#print axioms AffineKernels.pairLevelSet_image
#print axioms AffineKernels.mem_stabilizer_altProduct_iff
#print axioms AffineKernels.two_smul_not_mem_pairLevelSet_stabilizer
#print axioms AffineKernels.stabilizer_similitude_S_norm

#print axioms AffineKernels.sign_involution
#print axioms AffineKernels.QuadraticFormData.Omega_le_orthogonal
#print axioms AffineKernels.QuadraticFormData.mem_Omega_iff
#print axioms AffineKernels.negLin_mem_Omega
#print axioms AffineKernels.sign_swap12

#print axioms AffineKernels.E4_image_of_additive
#print axioms AffineKernels.E4_eq_insert_neg_sum
#print axioms AffineKernels.E4_of_affine_invariant
#print axioms AffineKernels.card_orbit_eq_index
#print axioms AffineKernels.natDegree_orbitPolynomial
#print axioms AffineKernels.finrank_tensorProduct_eq
#print axioms AffineKernels.finrank_tensorMatrix

/-! ## CombinatorialRec -/

#print axioms CombinatorialRec.card_commonNeighbors
#print axioms CombinatorialRec.choose_kneser_strictMonoOn
#print axioms CombinatorialRec.kneser_common_neighbor_eq_iff
#print axioms CombinatorialRec.star_mem_iff
#print axioms CombinatorialRec.mem_star_of_mem_interior

#print axioms CombinatorialRec.exists_dotProduct_ne_zero
#print axioms CombinatorialRec.prod_sqrt_one_add_inv_sq_lt_two
#print axioms CombinatorialRec.sum_abs_lagrange_le
#print axioms CombinatorialRec.stabilizerChain_index_monotone
#print axioms CombinatorialRec.splitDiscr_ne_zero_iff
#print axioms CombinatorialRec.one_le_natAbs_of_ne_zero

end GaloisGroups.E2E.Primitive.PaperCore
