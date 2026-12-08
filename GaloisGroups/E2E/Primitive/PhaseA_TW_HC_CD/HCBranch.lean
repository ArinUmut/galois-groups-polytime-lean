import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.TWHC

/-!
# Holomorph Compound (`HC`) Branch (`PhaseA_TW_HC_CD/HCBranch.lean`)

Provides the polynomial-time QRH-free `HC` branch program `hcBranchProgWith`
(delegating to `TWHC.phaseATWHCProgWith ops stage nf`) together with soundness,
completeness for `IsHCType`, polynomial cost, and `IsHCBranchAlg`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

open Polynomial GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section HCBranch

/-- Polynomial-time `HC` branch program parameterized by `PAWreathLiftOps`. -/
def hcBranchProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg :=
  phaseATWHCProgWith ops stage nf

/-- Concrete `HC` branch program instantiated with `paWreathLiftOps` (`WreathLift`). -/
def hcBranchProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  hcBranchProgWith paWreathLiftOps stage nf

#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.hcBranchProgWith
#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.hcBranchProg

theorem hcBranchProgWith_sound_cor {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Equiv.Perm (Fin f.natDegree))}
    (hrun : (hcBranchProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  phaseATWHCProgWith_sound_cor hO hops hg hprim hrun

theorem hcBranchProgWith_sound {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Equiv.Perm (Fin f.natDegree))}
    (hrun : (hcBranchProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  hcBranchProgWith_sound_cor hO (paWreathLiftSpec_toCorrect hops) hg hprim hrun

theorem hcBranchProgWith_complete_cor {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hhc : IsHCType (GalLab f ℓ)) :
    ∃ gens : List (Equiv.Perm (Fin f.natDegree)),
      (hcBranchProgWith ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  phaseATWHCProgWith_complete_of_tw_hc_cor hO hLit hPrimLit hops hlen hg hprim (Or.inr hhc)

theorem hcBranchProgWith_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hhc : IsHCType (GalLab f ℓ)) :
    ∃ gens : List (Equiv.Perm (Fin f.natDegree)),
      (hcBranchProgWith ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  hcBranchProgWith_complete_cor hO hLit hPrimLit (paWreathLiftSpec_toCorrect hops) hlen hg hprim hhc

theorem hcBranchProgWith_cost_of {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCostSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (hcBranchProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  phaseATWHCProgWith_cost_of hO hA hops

theorem hcBranchProgWith_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (hcBranchProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  hcBranchProgWith_cost_of hO hA (paWreathLiftSpec_toCost hops)

theorem hcBranchProgWith_isHCBranchAlg_of (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → PAWreathLiftCorrectSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → PAWreathLiftCostSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsHCBranchAlg (hcBranchProgWith ops stage nf) :=
  phaseATWHCProgWith_isHCBranchAlg_of ops stage nf hcor hcost hlen

/-- QRH-free `IsHCBranchAlg` contract for `hcBranchProgWith ops stage nf`. -/
theorem hcBranchProgWith_isHCBranchAlg (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hops : ∀ O, Level0Spec O → PAWreathLiftSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsHCBranchAlg (hcBranchProgWith ops stage nf) :=
  phaseATWHCProgWith_isHCBranchAlg ops stage nf hops hlen

theorem hcBranchProg_sound {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Equiv.Perm (Fin f.natDegree))}
    (hrun : (hcBranchProg stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  hcBranchProgWith_sound_cor hO (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2) hg hprim hrun

theorem hcBranchProg_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hhc : IsHCType (GalLab f ℓ)) :
    ∃ gens : List (Equiv.Perm (Fin f.natDegree)),
      (hcBranchProg stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  hcBranchProgWith_complete_cor hO hLit hPrimLit
    (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2)
    (paWreathLiftOps_paTopGalP_len_le O stage nf) hg hprim hhc

theorem hcBranchProg_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ f a, (hcBranchProg stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  hcBranchProgWith_cost_of hO hA (paWreathLiftOps_costSpec hO hA hnf)

/-- Concrete QRH-free `IsHCBranchAlg` contract for `hcBranchProg stage nf` (open upstream
obligations for correctness: `SingleExpImpLargeSpec`, `Case2WreathLiftCorrectFull`). -/
theorem hcBranchProg_isHCBranchAlg (stage : RootStageProg) (nf : NFSubProg)
    (hnf : CitedNFSubAlg nf)
    (himp : ∀ O, Level0Spec O → SingleExpImpLargeSpec O stage nf)
    (hcase2 : ∀ O, Level0Spec O → Case2WreathLiftCorrectFull O stage nf) :
    IsHCBranchAlg (hcBranchProg stage nf) :=
  hcBranchProgWith_isHCBranchAlg_of paWreathLiftOps stage nf
    (fun O hO hPrimLit => paWreathLiftOps_correctSpec hO hPrimLit (himp O hO) (hcase2 O hO))
    (fun _ hO hA => paWreathLiftOps_costSpec hO hA hnf)
    (fun O _ => paWreathLiftOps_paTopGalP_len_le O stage nf)

end HCBranch

end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
