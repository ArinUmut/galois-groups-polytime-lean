import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupLift
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSLPSUBounded

set_option autoImplicit false

/-!
# Product-Action Projective `PSL` / `PSU`: QRH Companion Phase-2 Programs
(`PhaseB_PA_Classical.PSLPSUQRHCompanion`)

The QRH-aware second phase of the projective `PSL`/`PSU` `PA` branch. The first phase (the
recognizer) produces the Cartesian decomposition `cand`, the coordinate tower `td`, the coordinate
alignment `coordAlign`, and the top/base generator lists; this module supplies the two "companion"
programs that consume that data and the local contract `IsPABranchQRHAlg` that governs them:

1. `paPSLPSUL2NormalProg`: the `L₂` normal quotient. It runs `SetupLift.paTopGalP`
   (`singleExpGalP` on the coordinate polynomial `td.topPoly`) and returns generators of
   `((GalLab f ℓ).comap cand.wrToPerm).map rightHom`, the `L₂` quotient of the wreath embedding
   (`paPSLPSUL2NormalProg_sound`, `_complete`, `_cost`).

2. `paPSLPSUWreathP0AdicProg`: the `P₀`-adic wreath lift. It runs `SetupLift.paQuotientLiftP`
   with `capExp = 12`, lifting the top quotient generators together with the socle generators
   through the `case2` wreath-lift (`singleExpGalP` + `case2WreathLiftP` from `PAWreathLiftOps`).

The local contract `IsPABranchQRHAlg` is *not* a `Spec.lean` contract: `Spec.lean` is unchanged.
It records the phase-2 obligations relative to `PAWreathLiftSpec` and `PACase2LiftHyp`, so that a
QRH dispatch can combine it with the phase-1 recognizer.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore

open scoped LinearAlgebra.Projectivization Pointwise commutatorElement

/-! ## Section 1: Phase-2 programs -/
section Programs

/-- A phase-2 `PA` program: it consumes the structural data produced by the phase-1 recognizer. -/
abbrev PAPhase2Prog : Type :=
  (f : ℤ[X]) → (a : List (ℚ × ℚ)) → (cand : CartProdCand f.natDegree) →
  (td : CoordTowerData f.natDegree cand) → (coordAlign : Fin cand.l → Perm (Fin cand.m)) →
  (topGens : List (Perm (Fin cand.l))) → (baseGens : List (Perm (Fin cand.m))) →
  (baseCap : ℕ) → GProg (Option (List (Perm (Fin f.natDegree))))

/-- **`L₂` normal quotient (`paPSLPSUL2NormalProg`)**: the top Galois group of the coordinate
tower, i.e. the `L₂` quotient of the wreath embedding. -/
def paPSLPSUL2NormalProg (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    (f : ℤ[X]) → (a : List (ℚ × ℚ)) → (cand : CartProdCand f.natDegree) →
      (td : CoordTowerData f.natDegree cand) → GProg (Option (List (Perm (Fin cand.l)))) :=
  fun f a cand td => paTopGalP ops stage nf f a cand td

/-- **`P₀`-adic wreath lift (`paPSLPSUWreathP0AdicProg`)**: the `case2` wreath lift with the
`P₀`-adic cap exponent `12` (so that `baseCap ≤ n^{12}` covers the `m^{10}` socle cutoff with two
extra powers for the alignment data). -/
def paPSLPSUWreathP0AdicProg (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg) :
    PAPhase2Prog :=
  fun f a cand td coordAlign topGens baseGens baseCap =>
    paQuotientLiftP ops stage nf f a cand td coordAlign topGens baseGens baseCap 12

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUL2NormalProg
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUWreathP0AdicProg

end Programs

noncomputable section Proofs

/-! ## Section 2: The local QRH branch contract -/
section Contract

/-- **Local QRH-aware `PA` branch contract** for a phase-2 program (zero edits to `Spec.lean`).

* `sound`: on every input whose structural data satisfies `PACase2LiftHyp`, any returned generating
  list generates `GalLab f ℓ`.
* `complete`: on primitive `PA`-type inputs, whenever the phase-1 certificate data satisfies
  `PACase2LiftHyp` and the polynomial size guards, the program returns generators.
* `cost`: under a `PolyB` bound `B_td` on the tower data sizes, the cost is `PolyB (inSize f a)`. -/
structure IsPABranchQRHAlg (P : ∀ f : ℤ[X], Labelling f → Prop)
    (prog : PAPhase2Prog) (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (capExp : ℕ) (B_td : ℕ → ℕ) : Prop where
  /-- Soundness on all data satisfying the lift preconditions. -/
  sound : ∀ (O : GOracle), Level0Spec O → AnalyticLiterature → IsRootStageAlg stage →
    CitedNFSubAlg nf → PAWreathLiftSpec O stage nf ops →
    ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
      (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand)
      (coordAlign : Fin cand.l → Perm (Fin cand.m))
      (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap →
      ∀ gens, (prog f a cand td coordAlign topGens baseGens baseCap).run O = some gens →
        genGroup gens = GalLab f ℓ
  /-- Completeness on primitive `PA`-type inputs satisfying `P` and the size guards. -/
  complete : ∀ (O : GOracle), Level0Spec O → AnalyticLiterature → IsRootStageAlg stage →
    CitedNFSubAlg nf → PAWreathLiftSpec O stage nf ops →
    ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f), GoodInput f a ℓ → IsPrimitiveGal f →
      IsPAType (GalLab f ℓ) → P f ℓ →
      ∀ (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand)
        (coordAlign : Fin cand.l → Perm (Fin cand.m))
        (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
        PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap →
        2 ^ cand.l ≤ f.natDegree → baseCap ≤ f.natDegree ^ capExp →
        topGens.length ≤ f.natDegree ^ capExp → baseGens.length ≤ f.natDegree ^ capExp →
        ∃ gens, (prog f a cand td coordAlign topGens baseGens baseCap).run O = some gens
  /-- Uniform polynomial cost under a `PolyB` bound on the tower data. -/
  cost : ∀ (O : GOracle), Level0Spec O → AnsSizeBound O → IsRootStageAlg stage →
    CitedNFSubAlg nf → PAWreathLiftSpec O stage nf ops → PolyB B_td →
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
      (td : CoordTowerData f.natDegree cand) (coordAlign : Fin cand.l → Perm (Fin cand.m))
      (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      (∑ c : Fin cand.l, (coordTopSLP cand td.c₀ td.c₁ c).size) +
      (∑ c : Fin cand.l, ∑ j : Fin cand.m,
        (coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)).size) +
      (∑ c : Fin cand.l, (td.baseNF c).size) ≤ B_td (inSize f a) →
      (prog f a cand td coordAlign topGens baseGens baseCap).cost O ≤ K * (inSize f a + 2) ^ K

end Contract

/-! ## Section 3: The `L₂` normal quotient -/
section L2Normal

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}

/-- Soundness of `paPSLPSUL2NormalProg`: the returned top generators generate the `L₂` quotient
`((GalLab f ℓ).comap cand.wrToPerm).map rightHom`. -/
theorem paPSLPSUL2NormalProg_sound (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (htd : CoordTowerSpec ℓ td)
    {topGens : List (Perm (Fin cand.l))}
    (hrun : (paPSLPSUL2NormalProg ops stage nf f a cand td).run O = some topGens) :
    2 ^ cand.l ≤ f.natDegree ∧
      genGroup topGens = ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom :=
  paTopGalP_sound hops htd hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle hrun

/-- Completeness of `paPSLPSUL2NormalProg`. -/
theorem paPSLPSUL2NormalProg_complete (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (htd : CoordTowerSpec ℓ td)
    (hguard : 2 ^ cand.l ≤ f.natDegree) :
    ∃ topGens, (paPSLPSUL2NormalProg ops stage nf f a cand td).run O = some topGens ∧
      genGroup topGens = ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom :=
  paTopGalP_complete hops hg hprim hle htd hguard

/-- Uniform polynomial cost of `paPSLPSUL2NormalProg`. -/
theorem paPSLPSUL2NormalProg_cost (hops : PAWreathLiftSpec O stage nf ops) {B_td : ℕ → ℕ}
    (hB_td : PolyB B_td) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
      (td : CoordTowerData f.natDegree cand),
      inSize td.topPoly td.topApprox ≤ B_td (inSize f a) →
      (paPSLPSUL2NormalProg ops stage nf f a cand td).cost O ≤ K * (inSize f a + 2) ^ K :=
  paTopGalP_cost hops hB_td

end L2Normal

/-! ## Section 4: The `P₀`-adic wreath lift -/
section WreathLift

variable {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}

/-- Soundness of `paPSLPSUWreathP0AdicProg`: every returned list generates `GalLab f ℓ`. -/
theorem paPSLPSUWreathP0AdicProg_sound (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ)
    (hhyp : PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap)
    {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paPSLPSUWreathP0AdicProg ops stage nf f a cand td coordAlign
      topGens baseGens baseCap).run O = some outGens) :
    2 ^ cand.l ≤ f.natDegree ∧ baseCap ≤ f.natDegree ^ 12 ∧ genGroup outGens = GalLab f ℓ :=
  paQuotientLiftP_sound hops coordAlign topGens baseGens baseCap 12 hhyp hrun

/-- Completeness of `paPSLPSUWreathP0AdicProg` under the `P₀`-adic size guards. -/
theorem paPSLPSUWreathP0AdicProg_complete (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ)
    (hhyp : PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap)
    (hguard : 2 ^ cand.l ≤ f.natDegree ∧ baseCap ≤ f.natDegree ^ 12 ∧
      topGens.length ≤ f.natDegree ^ 12 ∧ baseGens.length ≤ f.natDegree ^ 12) :
    ∃ outGens, (paPSLPSUWreathP0AdicProg ops stage nf f a cand td coordAlign
      topGens baseGens baseCap).run O = some outGens ∧ genGroup outGens = GalLab f ℓ :=
  paQuotientLiftP_complete hops coordAlign topGens baseGens baseCap 12 hhyp hguard

/-- Uniform polynomial cost of `paPSLPSUWreathP0AdicProg`. -/
theorem paPSLPSUWreathP0AdicProg_cost (hops : PAWreathLiftSpec O stage nf ops) {B_td : ℕ → ℕ}
    (hB_td : PolyB B_td) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
      (td : CoordTowerData f.natDegree cand) (coordAlign : Fin cand.l → Perm (Fin cand.m))
      (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      (∑ c : Fin cand.l, (coordTopSLP cand td.c₀ td.c₁ c).size) +
      (∑ c : Fin cand.l, ∑ j : Fin cand.m,
        (coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)).size) +
      (∑ c : Fin cand.l, (td.baseNF c).size) ≤ B_td (inSize f a) →
      (paPSLPSUWreathP0AdicProg ops stage nf f a cand td coordAlign
        topGens baseGens baseCap).cost O ≤ K * (inSize f a + 2) ^ K :=
  paQuotientLiftP_cost hops hB_td 12

/-- **The local QRH contract for the `P₀`-adic wreath lift.** The predicate `P` is
`IsPAType (GalLab f ℓ)`: the phase-2 program itself is exact (QRH-free); the analytic hypotheses
enter through `PAWreathLiftSpec`. -/
theorem paPSLPSUWreathP0AdicProg_isPABranchQRHAlg {B_td : ℕ → ℕ} :
    IsPABranchQRHAlg (fun f ℓ => IsPAType (GalLab f ℓ))
      (paPSLPSUWreathP0AdicProg ops stage nf) ops stage nf 12 B_td :=
  { sound := fun O hO _hAn _hStage _hNF hops f a ℓ cand td coordAlign topGens baseGens baseCap
      hhyp gens hrun => (paPSLPSUWreathP0AdicProg_sound hops coordAlign topGens baseGens baseCap
        hhyp hrun).2.2
    complete := fun O hO _hAn _hStage _hNF hops f a ℓ hg _hprim _hPA _hP cand td coordAlign
      topGens baseGens baseCap hhyp h1 h2 h3 h4 => by
      obtain ⟨outGens, hrun, -⟩ := paPSLPSUWreathP0AdicProg_complete hops coordAlign topGens
        baseGens baseCap hhyp ⟨h1, h2, h3, h4⟩
      exact ⟨outGens, hrun⟩
    cost := fun O hO hA _hStage _hNF hops hB => paPSLPSUWreathP0AdicProg_cost hops hB }

end WreathLift

/-! ## Section 5: The `P₀`-adic base cap -/
section BaseCap

/-- **`P₀`-adic base cap (`paPSLPSUBaseCapP`)**: the Landau component computation at the `m^{10}`
cutoff (`SetupCore.paThmB1CutP`). It supplies the `baseGens` and the cap `baseCap = m^{10}` consumed
by `paPSLPSUWreathP0AdicProg`. -/
def paPSLPSUBaseCapP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) : GProg (Option (List (Perm (Fin cand.m)))) :=
  paThmB1CutP f a cand td

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSLPSUBaseCapP

variable {O : GOracle}

/-- The component generators and the `m^{10}` cap, in both directions. -/
theorem paPSLPSUBaseCapP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td) :
    (∀ gens, (paPSLPSUBaseCapP f a cand td).run O = some gens →
      genGroup gens = coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩ ∧
        Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤
          cand.m ^ 10) ∧
    ((paPSLPSUBaseCapP f a cand td).run O = none →
      cand.m ^ 10 <
        Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩)) := by
  obtain ⟨h1, h2⟩ := paThmB1CutP_sound hO htd
  exact ⟨fun gens h => ⟨(h1 gens h).2, (h1 gens h).1⟩, fun h => h2 h⟩

/-- Completeness of the base cap below the cutoff. -/
theorem paPSLPSUBaseCapP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td)
    (hcard : Nat.card (coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤
      cand.m ^ 10) :
    ∃ gens, (paPSLPSUBaseCapP f a cand td).run O = some gens ∧
      genGroup gens = coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩ :=
  (paThmB1CutP_complete hO htd).1 hcard

/-- Uniform `PolyB` cost of the base cap. -/
theorem paPSLPSUBaseCapP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B_td : ℕ → ℕ}
    (hB_td : PolyB B_td) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
      (td : CoordTowerData f.natDegree cand),
      (td.baseNF ⟨0, by have := cand.hl; omega⟩).size +
        (td.slicePoly ⟨0, by have := cand.hl; omega⟩).size +
        approxListSize (td.sliceApprox ⟨0, by have := cand.hl; omega⟩) ≤ B_td (inSize f a) →
      (paPSLPSUBaseCapP f a cand td).cost O ≤ K * (inSize f a + 2) ^ K :=
  paThmB1CutP_cost hO hA hB_td

end BaseCap

end Proofs

