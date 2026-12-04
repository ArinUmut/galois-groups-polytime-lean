import GaloisGroups.E2E.Primitive.Main.QRHFree

/-!
# Layer 3 Cost Bounds (`Cost`)

Extracts the polynomial cost bound of the assembled QRH-free program from its contract.
-/

namespace GaloisGroups.E2E.Primitive.Cost

open GaloisGroups.E2E GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Main

/-- **Polynomial cost of `primitiveQRHFreeProg`** on the QRH-free domain. -/
theorem primitiveQRHFreeProg_cost (galExp : PrimProg)
    (hGalExp : PhaseC_HA.IsSingleExpGalAlg galExp)
    (hSG : SymplecticTransvectionsGenerate) (hAut : AutAlternating) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature) {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a,
      (primitiveQRHFreeProg galExp f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  (primitiveQRHFreeProg_isPrimitivePolyQRHFreeOn_domain galExp hGalExp
    hSG hAut hLit hPrimLit O hO).2 hA

end GaloisGroups.E2E.Primitive.Cost
