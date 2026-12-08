import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLP
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPCands

/-!
# Subcase 1c candidates, invariant `z_{K₁}`, and `μ₁` (`Case1cCand`)

Interface for Subcase 1c of the Case 1 step (`Full_B_Algorithm.md` §2.1, FB §2.1). For `P₁ = Stab_P(1)`
it provides three items, each taken from an existing proved module:

1. (1a) `case1cCandsP`: candidate index-`m` subgroups `K₁ ≤ P₁` with alternating socle, at most `r`
   conjugacy representatives (`findAltIndexMSubgroupsP`, `SubgroupInvSLPCands.lean`).
2. (1b) `case1cZP`: the invariant `z_{K₁}` with `Stab_{P₁}(z_{K₁}) = K₁` (`constructInvSLPP`,
   Theorem 2.2, `SubgroupInvSLPReduce.lean`).
3. (1c) `case1cMu1P`: `μ₁(Y) = ∏_{Q ∈ E₀} (Y - Q(α)) ∈ K[Y]` for the number field `K` of `F₁`
   (`symPolyNFP`, `SymPolyNF.lean`). `interpQPolyP` (`LinearAndPolyHelpers.lean:58`) has a cost lemma
   but no correctness lemma in the repository; `symPolyNFP` performs the same Lagrange-and-round
   recovery of the coefficients and carries `symPolyNF_spec`.

The specifications below are stated in the form consumed by `Case1cSolve` and `Case1cSpec`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Programs -/

section Programs

/-- Item (1a): candidate index-`m` subgroups of `P₁ = ⟨P1gens⟩`, at most `r` conjugacy representatives. -/
def case1cCandsP (r m : ℕ) (P1gens : List (Perm (Fin r))) : GProg (List (AltIndexMCand r m)) :=
  findAltIndexMSubgroupsP r m P1gens

/-- Item (1b): the invariant `z_{K₁}` of Theorem 2.2 for `P₁ = ⟨P1gens⟩` and `K₁ = ⟨K1gens⟩`. -/
def case1cZP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (P1gens K1gens : List (Perm (Fin f.natDegree)))
    (pts : List (Fin f.natDegree)) : GProg (SLP f.natDegree) :=
  constructInvSLPP f a M P1gens K1gens pts

/-- Item (1c): `μ₁(Y) = ∏_{Q ∈ E₀} (Y - Q(α)) ∈ K[Y]` from a conjugate family `conjPairs`. -/
def case1cMu1P (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData)
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) : GProg NFPoly :=
  symPolyNFP f a K conjPairs

/-- info: GaloisGroups.E2E.Primitive.case1cCandsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.case1cCandsP

/-- info: GaloisGroups.E2E.Primitive.case1cZP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.case1cZP

/-- info: GaloisGroups.E2E.Primitive.case1cMu1P is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.case1cMu1P

end Programs

/-! ## 2. Specifications -/

section Specs

/-- Item (1a), soundness and count: every candidate is valid for `P1gens`, and there are at most `r`. -/
theorem case1cCandsP_sound (O : GOracle) {r m : ℕ} (P1gens : List (Perm (Fin r))) :
    (∀ c ∈ (case1cCandsP r m P1gens).run O, c.Valid P1gens) ∧
      ((case1cCandsP r m P1gens).run O).length ≤ r :=
  findAltIndexMSubgroupsP_sound O P1gens

/-- Item (1a), completeness: every index-`m` subgroup `K₁ ≤ P₁` whose quotient modulo `ker φ` contains
`A_m` is `P₁`-conjugate to a candidate. -/
theorem case1cCandsP_complete (O : GOracle) (hlit : PrimitiveLiterature)
    {r m : ℕ} (hm : 5 ≤ m) {P1gens : List (Perm (Fin r))}
    {K₁ : Subgroup (Perm (Fin r))} (hK₁_le : K₁ ≤ genGroup P1gens)
    (hK₁_idx : K₁.relIndex (genGroup P1gens) = m)
    (φ : genGroup P1gens →* Perm (Fin m))
    (hAlt_le : alternatingGroup (Fin m) ≤ φ.range)
    (hKer_le : φ.ker.map (genGroup P1gens).subtype ≤ K₁) :
    ∃ c ∈ (case1cCandsP r m P1gens).run O, ∃ h ∈ genGroup P1gens,
      (genGroup c.subGens).map (MulAut.conj h).toMonoidHom = K₁ :=
  findAltIndexMSubgroupsP_complete O hlit hm hK₁_le hK₁_idx φ hAlt_le hKer_le

/-- Item (1b), specification: under the hypotheses of `constructInvSLPP_spec`, `z_{K₁}` satisfies
`ConstructInvSpecOut`. -/
theorem case1cZP_spec {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M m : ℕ}
    (hg : GoodInput f a ℓ) (hm : 5 ≤ m) (pts : List (Fin f.natDegree)) (hnd : pts.Nodup)
    (P1gens K1gens : List (Perm (Fin f.natDegree)))
    (hHGal : genGroup P1gens ≤ GalLab f ℓ)
    (hK₁H : genGroup K1gens ≤ genGroup P1gens)
    (hK₁_idx : (genGroup K1gens).relIndex (genGroup P1gens) = m)
    (hK₁_gal : (genGroup K1gens).relIndex (GalLab f ℓ) ≤ M)
    (hH_pts : ∀ h ∈ genGroup P1gens, ∀ x ∈ pts, h x ∈ pts)
    (hKer : genGroup P1gens ⊓ fixKer (.star pts) ≤ genGroup K1gens)
    (φ : genGroup P1gens →* Perm (Fin m))
    (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (hφ_ker : φ.ker.map (genGroup P1gens).subtype ≤ genGroup K1gens) :
    ConstructInvSpecOut 36 f ℓ (6 ^ (3 * pts.length) * M) P1gens K1gens pts
      ((case1cZP f a M P1gens K1gens pts).run O) :=
  constructInvSLPP_spec hO hA hlit.praegerSaxl hg hm pts hnd P1gens K1gens hHGal hK₁H hK₁_idx
    hK₁_gal hH_pts hKer φ hAlt hφ_ker

/-- Item (1b), stabiliser: `Stab_{P₁}(z_{K₁}) = K₁`, the last conjunct of `ConstructInvSpecOut`. -/
theorem case1cZP_stab {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M m : ℕ}
    (hg : GoodInput f a ℓ) (hm : 5 ≤ m) (pts : List (Fin f.natDegree)) (hnd : pts.Nodup)
    (P1gens K1gens : List (Perm (Fin f.natDegree)))
    (hHGal : genGroup P1gens ≤ GalLab f ℓ)
    (hK₁H : genGroup K1gens ≤ genGroup P1gens)
    (hK₁_idx : (genGroup K1gens).relIndex (genGroup P1gens) = m)
    (hK₁_gal : (genGroup K1gens).relIndex (GalLab f ℓ) ≤ M)
    (hH_pts : ∀ h ∈ genGroup P1gens, ∀ x ∈ pts, h x ∈ pts)
    (hKer : genGroup P1gens ⊓ fixKer (.star pts) ≤ genGroup K1gens)
    (φ : genGroup P1gens →* Perm (Fin m))
    (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (hφ_ker : φ.ker.map (genGroup P1gens).subtype ≤ genGroup K1gens) :
    ∀ h ∈ genGroup P1gens,
      slpVal ℓ (((case1cZP f a M P1gens K1gens pts).run O).relabel h) =
        slpVal ℓ ((case1cZP f a M P1gens K1gens pts).run O) ↔ h ∈ genGroup K1gens :=
  (case1cZP_spec hO hA hlit hg hm pts hnd P1gens K1gens hHGal hK₁H hK₁_idx hK₁_gal hH_pts hKer φ
    hAlt hφ_ker).2.2.2.2.2

/-- Item (1c), specification: for a conjugate family satisfying `SymPolyNFSpec`, `μ₁` is monic and its
coefficients over `K` give `∏_{Q ∈ E₀} (X - Q)`, where `E₀` is the head family. -/
theorem case1cMu1_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} {K : NFData} {conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))}
    (hspec : SymPolyNFSpec f a ℓ K conjPairs) :
    let H := (case1cMu1P f a K conjPairs).run O
    (H.toK K).Monic ∧
      H.toC K = (((conjPairs.head?.map Prod.snd).getD []).map fun Q => X - C (slpVal ℓ Q)).prod :=
  symPolyNF_spec hO hspec

end Specs

end GaloisGroups.E2E.Primitive
