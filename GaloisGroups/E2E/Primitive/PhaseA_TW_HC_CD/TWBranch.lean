import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.TWHC

/-!
# Twisted Wreath (`TW`) Branch (`PhaseA_TW_HC_CD/TWBranch.lean`)

Provides the polynomial-time QRH-free `TW` branch program `twBranchProgWith`
(delegating to `TWHC.phaseATWHCProgWith ops stage nf`) together with soundness,
completeness for `IsTWType`, polynomial cost, and `IsTWBranchAlg`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

open Polynomial GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section TWBranch

/-- Polynomial-time `TW` branch program parameterized by `PAWreathLiftOps`. -/
def twBranchProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg :=
  phaseATWHCProgWith ops stage nf

/-- Concrete `TW` branch program instantiated with `paWreathLiftOps` (`WreathLift`). -/
def twBranchProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  twBranchProgWith paWreathLiftOps stage nf

#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.twBranchProgWith
#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.twBranchProg

theorem twBranchProgWith_sound_cor {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Equiv.Perm (Fin f.natDegree))}
    (hrun : (twBranchProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  phaseATWHCProgWith_sound_cor hO hops hg hprim hrun

theorem twBranchProgWith_sound {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Equiv.Perm (Fin f.natDegree))}
    (hrun : (twBranchProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  twBranchProgWith_sound_cor hO (paWreathLiftSpec_toCorrect hops) hg hprim hrun

theorem twBranchProgWith_complete_cor {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (htw : IsTWType (GalLab f ℓ)) :
    ∃ gens : List (Equiv.Perm (Fin f.natDegree)),
      (twBranchProgWith ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  phaseATWHCProgWith_complete_of_tw_hc_cor hO hLit hPrimLit hops hlen hg hprim (Or.inl htw)

theorem twBranchProgWith_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (htw : IsTWType (GalLab f ℓ)) :
    ∃ gens : List (Equiv.Perm (Fin f.natDegree)),
      (twBranchProgWith ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  twBranchProgWith_complete_cor hO hLit hPrimLit (paWreathLiftSpec_toCorrect hops) hlen hg hprim htw

theorem twBranchProgWith_cost_of {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCostSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (twBranchProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  phaseATWHCProgWith_cost_of hO hA hops

theorem twBranchProgWith_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (twBranchProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  twBranchProgWith_cost_of hO hA (paWreathLiftSpec_toCost hops)

theorem twBranchProgWith_isTWBranchAlg_of (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → PAWreathLiftCorrectSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → PAWreathLiftCostSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsTWBranchAlg (twBranchProgWith ops stage nf) :=
  phaseATWHCProgWith_isTWBranchAlg_of ops stage nf hcor hcost hlen

/-- QRH-free `IsTWBranchAlg` contract for `twBranchProgWith ops stage nf`. -/
theorem twBranchProgWith_isTWBranchAlg (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hops : ∀ O, Level0Spec O → PAWreathLiftSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsTWBranchAlg (twBranchProgWith ops stage nf) :=
  phaseATWHCProgWith_isTWBranchAlg ops stage nf hops hlen

theorem twBranchProg_sound {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Equiv.Perm (Fin f.natDegree))}
    (hrun : (twBranchProg stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  twBranchProgWith_sound_cor hO (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2) hg hprim hrun

theorem twBranchProg_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (htw : IsTWType (GalLab f ℓ)) :
    ∃ gens : List (Equiv.Perm (Fin f.natDegree)),
      (twBranchProg stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  twBranchProgWith_complete_cor hO hLit hPrimLit
    (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2)
    (paWreathLiftOps_paTopGalP_len_le O stage nf) hg hprim htw

theorem twBranchProg_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ f a, (twBranchProg stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  twBranchProgWith_cost_of hO hA (paWreathLiftOps_costSpec hO hA hnf)

/-- Concrete QRH-free `IsTWBranchAlg` contract for `twBranchProg stage nf` (open upstream
obligations for correctness: `SingleExpImpLargeSpec`, `Case2WreathLiftCorrectFull`). -/
theorem twBranchProg_isTWBranchAlg (stage : RootStageProg) (nf : NFSubProg)
    (hnf : CitedNFSubAlg nf)
    (himp : ∀ O, Level0Spec O → SingleExpImpLargeSpec O stage nf)
    (hcase2 : ∀ O, Level0Spec O → Case2WreathLiftCorrectFull O stage nf) :
    IsTWBranchAlg (twBranchProg stage nf) :=
  twBranchProgWith_isTWBranchAlg_of paWreathLiftOps stage nf
    (fun O hO hPrimLit => paWreathLiftOps_correctSpec hO hPrimLit (himp O hO) (hcase2 O hO))
    (fun _ hO hA => paWreathLiftOps_costSpec hO hA hnf)
    (fun O _ => paWreathLiftOps_paTopGalP_len_le O stage nf)

end TWBranch

end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
