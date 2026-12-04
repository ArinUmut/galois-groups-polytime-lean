import GaloisGroups.E2E.Primitive.Main.Common

/-!
# Layer 3 QRH-Free Contract (`Main.QRHFree`)

Proves that the assembled QRH-free program `primitiveQRHFreeProg galExp` is sound, complete on
`QRHFreeDomain galExp`, and polynomial-time, assuming the single-exponential top-group engine
`galExp` satisfies `IsSingleExpGalAlg`.
-/

namespace GaloisGroups.E2E.Primitive.Main

open GaloisGroups.E2E.Primitive

/-- Every entry of the QRH-free branch table satisfies the oracle-level branch contract. -/
theorem qrhFreeEntries_spec (galExp : PrimProg) (hGalExp : PhaseC_HA.IsSingleExpGalAlg galExp) :
    ∀ entry ∈ qrhFreeEntries galExp, IsBranchQRHFreeOn entry.1 entry.2 := by
  intro entry he
  simp only [qrhFreeEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro _ _ hLit hPrimLit O hO
    exact ⟨fun f a ℓ hg hp =>
        ⟨fun gens hrun => frontEndP_sound hO hLit hg hrun,
         fun hcov => frontEndP_complete_of_covered hO hLit hPrimLit hg hp hcov⟩,
      fun hA => frontEndP_cost hO hA⟩
  · exact isBranchQRHFreeOn_of_isSDBranchAlg phaseASDProg_isSDBranchAlg
  · exact isBranchQRHFreeOn_of_isHABranchQRHFreeAlg
      (PhaseC_HA.f3AltB1P_isHABranchQRHFreeAlg frontEndP_isPolyOrderCutoffAlg)
  · exact isBranchQRHFreeOn_of_isHABranchQRHFreeAlg
      (PhaseC_HA.f3AltBGe2P_isHABranchQRHFreeAlg frontEndP_isPolyOrderCutoffAlg hGalExp)
  · exact isBranchQRHFreeOn_of_isHABranchQRHFreeAlg
      ComplexA4Bridge.complexA4BridgeAffQRHFreeP_isHABranchQRHFreeAlg
  · exact isBranchQRHFreeOn_of_isASBranchQRHFreeAlg f1BranchP_isASBranchQRHFreeAlg
  · exact isBranchQRHFreeOn_of_isASBranchQRHFreeAlg f2Q_G5BranchP_isASBranchQRHFreeAlg
  · exact isBranchQRHFreeOn_of_isASBranchQRHFreeAlg f2LBranchQRHFreeP_isASBranchQRHFreeAlg

/-- The QRH-free dispatch program satisfies the oracle-level branch contract on its domain. -/
theorem primitiveQRHFreeBranchP_isBranchQRHFreeOn (galExp : PrimProg)
    (hGalExp : PhaseC_HA.IsSingleExpGalAlg galExp) :
    IsBranchQRHFreeOn (QRHFreeDomain galExp) (primitiveQRHFreeBranchP galExp) := by
  unfold QRHFreeDomain primitiveQRHFreeBranchP
  exact isBranchQRHFreeOn_firstBranchP_list (qrhFreeEntries galExp)
    (qrhFreeEntries_spec galExp hGalExp)

/-- **QRH-free polynomial-time primitive contract on `QRHFreeDomain`.** -/
theorem primitiveQRHFreeProg_isPrimitivePolyQRHFreeOn_domain (galExp : PrimProg)
    (hGalExp : PhaseC_HA.IsSingleExpGalAlg galExp) :
    IsPrimitivePolyQRHFreeOn (QRHFreeDomain galExp) (primitiveQRHFreeProg galExp) :=
  isPrimitivePolyQRHFreeOn_branchWithFallbackP_of_complete
    (primitiveQRHFreeBranchP_isBranchQRHFreeOn galExp hGalExp)
    (fun O hO hA => frontEndPrimP_cost (O := O) hO hA)

end GaloisGroups.E2E.Primitive.Main
