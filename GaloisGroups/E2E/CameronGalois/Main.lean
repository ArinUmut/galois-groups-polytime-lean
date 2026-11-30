import Mathlib
import GaloisGroups.E2E.CameronGalois.BranchComplete

/-!
# Theorem 3.8 from the contracts (inventory C.18)

`CameronBranchCorrect` is the correctness part of the contract `CameronBranchSpec`
(`E2E.Interface.Contracts`): a program, independent of the oracle, such that for every oracle meeting
the level-0 specifications, under the literature hypotheses and `AutAlternating`, every output
generates `G` (for primitive `G`), and on Cameron groups of type `(m, k, r)` with `m ≥ 5` there is an
output.

`cameronBranchCorrect`: Algorithm 3.7 (`cameronProg`) satisfies it, given the WP-1 contracts
`ResolventTupleOrbitsSpec` and `LandauLabSpec` and the step specifications `LabelledResolventSpec`,
`LandauLabSepSpec` (`Steps.lean`, requested from WP-1). The cost part of `CameronBranchSpec` is
treated separately.
-/

namespace GaloisGroups

open Polynomial Equiv E2E

/-- The correctness part of `CameronBranchSpec`. -/
def CameronBranchCorrect : Prop :=
  ∃ prog : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Option (List (Perm (Fin f.natDegree)))),
    ∀ O : GOracle, Level0Spec O →
      Literature → E2E.AutAlternating → ∀ f a (ℓ : Labelling f), GoodInput f a ℓ →
        IsPrimitiveGal f →
        (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
        ∀ m k r, E2E.IsCameron (GalLab f ℓ) m k r → 5 ≤ m → ∃ gens, (prog f a).run O = some gens

/-- **Theorem 3.8 (correctness)**: Algorithm 3.7 outputs only `G`, and outputs it on Cameron groups
with `m ≥ 5`. -/
theorem cameronBranchCorrect (hRTO : ResolventTupleOrbitsSpec) (hLR : LabelledResolventSpec)
    (hLL : LandauLabSpec) (hLS : LandauLabSepSpec) : CameronBranchCorrect := by
  obtain ⟨progT, hT⟩ := hRTO
  obtain ⟨progR, hR⟩ := hLR
  obtain ⟨progL, hL⟩ := hLL
  obtain ⟨progS, hS⟩ := hLS
  refine ⟨cameronProg progT progR progL progS, fun O hO hLit hAut f a ℓ hgood hprim => ?_⟩
  have hTO : TupSpecO O progT := fun f a ℓ t hg => ((hT O hO).1 f a ℓ t hg).2
  have hTc : TupCovO O progT := fun f a ℓ t hg => ((hT O hO).1 f a ℓ t hg).1
  have hRO : ResSpecO O progR := (hR O hO).1
  have hLO : LanSpecO O progL := (hL O hO).1
  have hSO : LanSepSpecO O progS := (hS O hO).1
  have hIM := imrichMiller_of_E2E hLit.imrichMiller
  have hSab := sabidussi_of_E2E hLit.sabidussi
  have hAut' := autAlternating_of_E2E hAut
  exact ⟨fun gens h => cameronProg_sound hTO hRO hLO hSO hO.lll hLit.sixTransitive hAut' hIM
      hgood hprim h,
    fun m k r hCam h5 => cameronProg_complete hTO hTc hRO hLO hSO hO.lll hO.fhs
      hLit.sixTransitive hIM hSab hgood hprim hCam h5⟩

end GaloisGroups
