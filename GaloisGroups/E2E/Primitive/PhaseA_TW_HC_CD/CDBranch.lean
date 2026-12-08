import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.PolySliceLift
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.TWHC
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.CDTopLift

/-!
# Compound Diagonal (`CD`) Branch (`PhaseA_TW_HC_CD/CDBranch.lean`)

Provides:
* `cdBranchProgWith` (`polySliceLiftP ops stage nf 8 2`) and the concrete
  `cdBranchProg stage nf := cdBranchProgWith paWreathLiftOps stage nf` backed by `WreathLift`.
* Soundness for all primitive `f : ℤ[X]`, polynomial-time cost (`PolyB (inSize f a)`), and
  completeness on `IsCDPolyOrder` (`|H_{c₀}| ≤ m ^ 8`, covering Regime CD-1 `|H₀| ≤ m^4` and
  all `|H₀| ≤ m^8`) via `IsCDBranchOn IsCDPolyOrder`.
* Open-item accounting (`AGENTS.md §§12–13`): Regime CD-2 (`m ^ 8 < |H₀|`) currently has
  verified aligned socle-generator recovery (`cdRegime2SocleProg` in `CDTopLift.lean`), while
  lifting the remaining `(Out(T) × S_k) ≀ S_l` quotient above `cdSocleGens` is not yet provided
  by `WreathLift` (`cdTopOutLiftP` absent), so full `IsCDBranchAlg` stays conditional on `CD-2`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

open Equiv Polynomial GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section CDBranchDefs

/-- Parametric `CD` poly-order Cartesian wreath-lift branch program (`expC = 8`, `mMin = 2`). -/
def cdBranchProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    BranchProg :=
  polySliceLiftP ops stage nf 8 2

/-- Concrete `CD` poly-order branch program instantiated with `paWreathLiftOps` (`WreathLift`). -/
def cdBranchProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  cdBranchProgWith paWreathLiftOps stage nf

#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdBranchProgWith
#assert_computable GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.cdBranchProg

end CDBranchDefs

noncomputable section Proofs

/-- QRH-free `CD` branch contract restricted to a subfamily `P` (`AGENTS.md §12.1`). -/
def IsCDBranchOn (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → PrimitiveLiterature → ∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (IsCDType (GalLab f ℓ) → P f ℓ → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

theorem cdBranchProgWith_sound_cor {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (cdBranchProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  polySliceLiftP_sound_cor hO hO.fhs hops hg hprim 8 2 hrun

theorem cdBranchProgWith_sound {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (cdBranchProgWith ops stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  cdBranchProgWith_sound_cor hO (paWreathLiftSpec_toCorrect hops) hg hprim hrun

theorem cdBranchProgWith_complete_polyOrder {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hpo : IsCDPolyOrder f ℓ) :
    ∃ gens, (cdBranchProgWith ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  obtain ⟨T, hGrp, hFin, hDec, k, l, hSimple, hNonab, hk, hl, ι, hBase, hTop, hTrans, c₁, hcard⟩ :=
    hpo
  let _ := hGrp; let _ := hFin; let _ := hDec
  obtain ⟨cand, hcand_mem, hle, _, hm_eq, τ, ψ, hcoord, -⟩ :=
    cd_findCartCandsP_of_cdWitness hO hLit hPrimLit hg hprim hSimple hNonab hk hl ι hBase hTop hTrans
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  have hle_comp : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) ≤ cand.m ^ 8 := by
    have h1 := card_coordCompGroup_eq_of_prim cand ((isPrimitiveGal_iff ℓ).1 hprim) hle (τ.symm c₁) c₀
    have h2 := @coordCompGroup_card_le_of_product_iso f.natDegree l (GalLab f ℓ) cand
      (DiagSpace T k) (Fintype.ofFinite _) ι τ ψ hcoord (τ.symm c₁)
    rw [τ.apply_symm_apply] at h2
    rw [h1]
    exact (h2.trans hcard).trans_eq (by rw [hm_eq])
  exact polySliceLiftP_complete_cor hO hO.fhs hops hlen hg hprim 8 2
    ⟨cand, hcand_mem, cand.hm, hle_comp⟩

theorem cdBranchProgWith_cost_of {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCostSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (cdBranchProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  polySliceLiftP_cost_of_cost hO hA hops 8 2

theorem cdBranchProgWith_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (cdBranchProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  cdBranchProgWith_cost_of hO hA (paWreathLiftSpec_toCost hops)

theorem cdBranchProgWith_isCDBranchOn_polyOrder (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → PAWreathLiftCorrectSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → PAWreathLiftCostSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsCDBranchOn IsCDPolyOrder (cdBranchProgWith ops stage nf) := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hprim =>
    ⟨fun gens hrun => cdBranchProgWith_sound_cor hO (hcor O hO hPrimLit) hg hprim hrun,
     fun _hCD hpo => by
       obtain ⟨gens, hrun, _⟩ :=
         cdBranchProgWith_complete_polyOrder hO hLit hPrimLit (hcor O hO hPrimLit) (hlen O hO) hg
           hprim hpo
       exact ⟨gens, hrun⟩⟩,
    fun hA => cdBranchProgWith_cost_of hO hA (hcost O hO hA)⟩

/-- Soundness of the concrete `cdBranchProg` for every primitive `f : ℤ[X]`. -/
theorem cdBranchProg_sound {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (cdBranchProg stage nf f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  cdBranchProgWith_sound_cor hO (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2) hg hprim hrun

/-- Completeness of the concrete `cdBranchProg` on `IsCDPolyOrder` (`|H_{c₀}| ≤ m ^ 8`). -/
theorem cdBranchProg_complete_polyOrder {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hpo : IsCDPolyOrder f ℓ) :
    ∃ gens, (cdBranchProg stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  cdBranchProgWith_complete_polyOrder hO hLit hPrimLit
    (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2)
    (paWreathLiftOps_paTopGalP_len_le O stage nf) hg hprim hpo

/-- Unconditional uniform `PolyB (inSize f a)` cost bound for concrete `cdBranchProg` (needing
only `hO`, `hA`, and `CitedNFSubAlg nf`). -/
theorem cdBranchProg_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ f a, (cdBranchProg stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  cdBranchProgWith_cost_of hO hA (paWreathLiftOps_costSpec hO hA hnf)

/-- Concrete `IsCDBranchOn IsCDPolyOrder` contract for `cdBranchProg stage nf`.
(Open upstream obligations for correctness: `SingleExpImpLargeSpec`, `Case2WreathLiftCorrectFull`;
open `CD-2` obligation beyond `IsCDPolyOrder`: `(Out(T) × S_k) ≀ S_l` top lift above
`cdSocleGens` when `m ^ 8 < |H₀|`.) -/
theorem cdBranchProg_isCDBranchOn_polyOrder (stage : RootStageProg) (nf : NFSubProg)
    (hnf : CitedNFSubAlg nf)
    (himp : ∀ O, Level0Spec O → SingleExpImpLargeSpec O stage nf)
    (hcase2 : ∀ O, Level0Spec O → Case2WreathLiftCorrectFull O stage nf) :
    IsCDBranchOn IsCDPolyOrder (cdBranchProg stage nf) :=
  cdBranchProgWith_isCDBranchOn_polyOrder paWreathLiftOps stage nf
    (fun O hO hPrimLit => paWreathLiftOps_correctSpec hO hPrimLit (himp O hO) (hcase2 O hO))
    (fun _ hO hA => paWreathLiftOps_costSpec hO hA hnf)
    (fun O _ => paWreathLiftOps_paTopGalP_len_le O stage nf)

end Proofs

end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
