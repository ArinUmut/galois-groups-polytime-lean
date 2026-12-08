import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.CameronPolyLift
import GaloisGroups.E2E.Core.TupleOrb
import GaloisGroups.E2E.Core.LabRes
import GaloisGroups.E2E.Core.LandauCost

/-!
# Concrete `PA-Cameron` Branch (`PhaseB_PA_Cameron_F1/CameronBranch.lean`)

Instantiates `CameronPolyLift.cameronPolyProgWith` with the WP-1 subroutines
(`Core.tupleOrbP`, `Core.labResP`, `Core.landauLabP`) to obtain:

* `cameronBranchProgWith ops stage nf`: parameterized over `PAWreathLiftOps`.
* `cameronBranchProg stage nf`: concrete branch program instantiated with `paWreathLiftOps`.
* `cameronBranchProgWith_isPABranchAlg` and `cameronBranchProg_isPABranchAlg`:
  `IsPABranchAlg (fun f ℓ => IsCameronGroup (GalLab f ℓ))`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv Polynomial GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section CameronBranchDefs

/-- Parametric `PA-Cameron` branch program over `(ops, stage, nf)` using `Core.tupleOrbP`,
`Core.labResP`, and `Core.landauLabP`. -/
def cameronBranchProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg :=
  cameronPolyProgWith ops stage nf Core.tupleOrbP Core.labResP Core.landauLabP

/-- Concrete `PA-Cameron` branch program backed by `PhaseB_PA_Classical.paWreathLiftOps`
(`SingleExp.singleExpGalP` and `SingleExp.c2TopGalP`). -/
def cameronBranchProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  cameronBranchProgWith paWreathLiftOps stage nf

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronBranchProgWith
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.cameronBranchProg

end CameronBranchDefs

section CameronBranchContracts

/-- `CameronWreathSpec` for concrete `paWreathLiftOps` from `PrimitiveLiterature` and the explicit
`SingleExpImpLargeSpec` open item (`AGENTS.md §13`), without requiring `AnsSizeBound`. -/
theorem paWreathLiftOps_cameronSpec {O : GOracle} (hO : Level0Spec O)
    (hlit : PrimitiveLiterature) (stage : RootStageProg) (nf : NFSubProg)
    (himp : SingleExpImpLargeSpec O stage nf) :
    CameronWreathSpec O stage nf paWreathLiftOps := by
  have hsingle_all : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      (∀ gens, (singleExpGalP stage nf g a_g r).run O = some gens → genGroup gens = GalLab g ℓ_g) ∧
      (∃ gens, (singleExpGalP stage nf g a_g r).run O = some gens ∧ genGroup gens = GalLab g ℓ_g) := by
    intro g a_g ℓ_g r hg hdeg
    by_cases hp : IsPrimitiveGal g
    · obtain ⟨res, hres, hgal⟩ := paWreathLiftOps_prim_spec hO hlit stage nf hg hp hdeg
      exact ⟨fun gens hrun => by
        change (paWreathLiftOps.singleExpGalP stage nf g a_g r).run O = some gens at hrun
        rw [hres] at hrun; injection hrun with heq; exact heq ▸ hgal, ⟨res, hres, hgal⟩⟩
    · by_cases hcard : Nat.card (GalLab g ℓ_g) ≤ 4 ^ g.natDegree
      · obtain ⟨res, hres, hgal⟩ := paWreathLiftOps_small_spec hO stage nf hg hdeg hcard
        exact ⟨fun gens hrun => by
          change (paWreathLiftOps.singleExpGalP stage nf g a_g r).run O = some gens at hrun
          rw [hres] at hrun; injection hrun with heq; exact heq ▸ hgal, ⟨res, hres, hgal⟩⟩
      · subst hdeg; exact himp hg hp (by omega)
  exact
    { singleExp_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      singleExp_complete := fun hg hdeg => (hsingle_all hg hdeg).2
      c2Top_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      c2Top_complete := fun hg hdeg => (hsingle_all hg hdeg).2 }

/-- `CameronWreathCostSpec` for concrete `paWreathLiftOps` from `CitedNFSubAlg nf` alone. -/
theorem paWreathLiftOps_cameronCostSpec {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (stage : RootStageProg) {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    CameronWreathCostSpec O stage nf paWreathLiftOps :=
  ⟨singleExpGalP_cost_pa hO hA stage hnf, c2TopGalP_cost_pa hO hA stage hnf⟩

/-- Parametric `IsPABranchAlg` contract for `cameronBranchProgWith`. -/
theorem cameronBranchProgWith_isPABranchAlg (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → CameronWreathSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → CameronWreathCostSpec O stage nf ops) :
    IsPABranchAlg (fun f ℓ => IsCameronGroup (GalLab f ℓ))
      (cameronBranchProgWith ops stage nf) :=
  cameronPolyProgWith_isPABranchAlg ops stage nf hcor hcost
    Core.tupleOrbP Core.labResP Core.landauLabP
    Core.tupleOrbP_isResolventTupleOrbitsAlg
    Core.labResP_isLabelledResolventAlg
    Core.landauLabP_isLandauLabSepAlg

/-- Concrete `IsPABranchAlg (fun f ℓ => IsCameronGroup (GalLab f ℓ))` contract for
`cameronBranchProg stage nf`, with `CitedNFSubAlg nf` and explicit `SingleExpImpLargeSpec`. -/
theorem cameronBranchProg_isPABranchAlg (stage : RootStageProg) {nf : NFSubProg}
    (hnf : CitedNFSubAlg nf)
    (himp : ∀ O, Level0Spec O → SingleExpImpLargeSpec O stage nf) :
    IsPABranchAlg (fun f ℓ => IsCameronGroup (GalLab f ℓ))
      (cameronBranchProg stage nf) :=
  cameronBranchProgWith_isPABranchAlg paWreathLiftOps stage nf
    (fun O hO hlit => paWreathLiftOps_cameronSpec hO hlit stage nf (himp O hO))
    (fun _ hO hA => paWreathLiftOps_cameronCostSpec hO hA stage hnf)

end CameronBranchContracts

end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1
