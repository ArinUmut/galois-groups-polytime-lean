import GaloisGroups.E2E.Primitive.FrontEnd
import GaloisGroups.E2E.Primitive.PhaseA_SD
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.Bridge
import GaloisGroups.E2E.Primitive.PhaseD_AS.F1
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.OuterQRHFree
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterQRHFree
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSLPSUBounded
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineOmega2fAndMain
import GaloisGroups.E2E.Primitive.Main.Combinators

/-!
# Layer 3 Dispatch: Common Domains and Programs (`Main.Common`)

Assembles the verified Layer 1–2 branch programs into unified `PrimProg`s. The QRH-free core
consists of the front-end (`HS`, giants, `3`-transitive, small order, non-standard `AS`), the
simple diagonal branch (`SD`), the two `F3.alt` branches, the QRH-free affine `2`-transitive
branch, and the almost simple branches `F1`, `G5`, `F2.L`, and `G3`.
-/

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped LinearAlgebra.Projectivization

/-- `frontEndP` satisfies the small-order cutoff contract `IsPolyOrderCutoffAlg`. -/
theorem frontEndP_isPolyOrderCutoffAlg : PhaseC_HA.IsPolyOrderCutoffAlg frontEndP := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hprim => ⟨fun gens hrun => frontEndP_sound hO hLit hg hrun,
    fun hord => frontEndP_complete_of_card_le hO hg hord⟩, fun hA => frontEndP_cost hO hA⟩

/-- The QRH-free branch table. The first component is the branch predicate, the second the program. -/
def qrhFreeEntries :
    List ((∀ f : ℤ[X], Labelling f → Prop) × BranchProg) :=
  [ (FrontEndCovered, frontEndP),
    (fun f ℓ => IsSDType (GalLab f ℓ), phaseASDProg),
    (fun f ℓ => IsAffineType (GalLab f ℓ) ∧ PhaseC_HA.IsF3AltGalB1 f ℓ, PhaseC_HA.f3AltB1P frontEndP),
    (fun f ℓ => IsAffineType (GalLab f ℓ) ∧ PhaseC_HA.IsF3AltGalBGe2 f ℓ,
      PhaseC_HA.f3AltBGe2P frontEndP),
    (fun f ℓ => IsAffineType (GalLab f ℓ) ∧
      IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 2 ∧
      ¬ IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3 ∧
      (f.natDegree ≤ 3481 ∨ Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 4 ∨
        ¬ ∃ p e d, ∃ (_ : Fact p.Prime),
          1 ≤ e ∧ 3 ≤ d ∧
            ∃ ι : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
              PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ Geometry.tr ι (GalLab f ℓ) ∧
              Geometry.tr ι (GalLab f ℓ) ≤
                PGammaL (GaloisField p e) (Fin d → GaloisField p e)),
      ComplexA4Bridge.complexA4BridgeAffQRHFreeP),
    (fun f ℓ => IsAlmostSimple (GalLab f ℓ) ∧ IsF1PartitionAS (GalLab f ℓ), f1BranchP),
    (fun f ℓ => IsAlmostSimple (GalLab f ℓ) ∧ IsF2Q_G5 (GalLab f ℓ), f2Q_G5BranchP),
    (fun f ℓ => IsAlmostSimple (GalLab f ℓ) ∧ IsF2LKSpaceQRHFree f ℓ, f2LBranchQRHFreeP),
    (fun f ℓ => IsAlmostSimple (GalLab f ℓ) ∧ IsG3FlagQRHFree f ℓ, g3BranchQRHFreeP),
    (fun f ℓ => IsPAType (GalLab f ℓ) ∧ Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 10,
      PhaseB_PA_Classical.paPSLPSUBoundedProg),
    (fun f ℓ => IsAffineType (GalLab f ℓ) ∧ PhaseB_PA_Classical.IsPAAffineQRHFreeB f ℓ,
      PhaseB_PA_Classical.paAffineHAProg) ]

/-- The QRH-free primitive domain covered by the verified branches. -/
def QRHFreeDomain (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ entry ∈ qrhFreeEntries, entry.1 f ℓ

/-- Sequential dispatch over the QRH-free branch table. -/
def primitiveQRHFreeBranchP : BranchProg :=
  firstBranchP (qrhFreeEntries.map Prod.snd)

/-- The QRH-free primitive program: dispatch over the branch table, with the front-end as the
fallback when every branch returns `none`. -/
def primitiveQRHFreeProg : PrimProg :=
  branchWithFallbackP primitiveQRHFreeBranchP frontEndPrimP

end GaloisGroups.E2E.Primitive.Main
