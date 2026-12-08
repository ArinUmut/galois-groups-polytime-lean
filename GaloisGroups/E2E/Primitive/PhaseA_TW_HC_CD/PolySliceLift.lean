import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductSetup
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebra
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupLift

/-!
# Shared Polynomial-Order Slice-Tower + Wreath-Lift Helper (`PolySliceLift`)

Shared lifting pipeline for primitive Galois groups admitting a Cartesian product decomposition
`G ≤ H ≀ S_l` whose component group `H₀` at coordinate `0` satisfies `|H₀| ≤ m ^ expC`:

1. Recover Cartesian candidate structures via `coarsenCartCandsP`;
2. Build the coordinate/slice resolvent tower via `buildSliceTowerP`;
3. Certify `|H₀| ≤ m ^ expC` via `sliceLandauCompP`;
4. Compute top quotient `G / (G ∩ base) ≤ S_l` via `paTopGalP`;
5. Lift to generators of `G = GalLab f ℓ` via `paQuotientLiftP` with trivial base generators `[]`
   and `baseCap = m ^ expC`.

Used uniformly by `TWHC` (`expC = 3`), `CDBranch` Regime CD-1 (`expC = 4`), and
`PolyOrder` (`expC = 8`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

open Equiv Polynomial GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.CartProdCore
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section PolySliceComputable

/-- Try to compute generators of `GalLab f ℓ` from a single Cartesian candidate `cand`
assuming component order at coordinate `0` is at most `cand.m ^ expC` and `mMin ≤ cand.m`. -/
def polySliceCandLiftP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (expC mMin : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (cand : CartProdCand f.natDegree) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  if _hm : mMin ≤ cand.m then
    match ← buildSliceTowerP f a cand with
    | none => pure none
    | some st =>
      let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
      match ← sliceLandauCompP f a cand st c₀ (cand.m ^ expC) with
      | none => pure none
      | some _ =>
        match ← paTopGalP ops stage nf f a cand st.tower with
        | none => pure none
        | some topGens =>
          paQuotientLiftP ops stage nf f a cand st.tower (fun _ => 1) topGens []
            (cand.m ^ expC) (max expC 2)
  else pure none

/-- Polynomial-order Cartesian wreath-lift program over `coarsenCartCandsP`. -/
def polySliceLiftP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (expC mMin : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  if _hdeg : 0 < f.natDegree then
    let cands ← coarsenCartCandsP f a mMin
    firstSomeM (polySliceCandLiftP ops stage nf expC mMin f a) cands
  else pure none

#assert_computable polySliceCandLiftP polySliceLiftP

end PolySliceComputable

section PolySliceProofs

/-- Length bound on top-quotient generators returned by `paTopGalP`.
Bridges `PAWreathLiftSpec` until `WreathLift` exports a direct length lemma. -/
def PATopGalLenBound (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (ops : PAWreathLiftOps) (capExp : ℕ) : Prop :=
  ∀ f a (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand) topGens,
    (paTopGalP ops stage nf f a cand td).run O = some topGens →
    topGens.length ≤ f.natDegree ^ capExp

/-- Soundness and completeness specification for `PAWreathLiftOps` (separated from cost
to match `Spec.lean` branch contracts where `PrimitiveLiterature` is unavailable in cost). -/
structure PAWreathLiftCorrectSpec (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (ops : PAWreathLiftOps) : Prop where
  singleExp_sound :
    ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      ∀ gens, (ops.singleExpGalP stage nf g a_g r).run O = some gens → genGroup gens = GalLab g ℓ_g
  singleExp_complete :
    ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      ∃ gens, (ops.singleExpGalP stage nf g a_g r).run O = some gens ∧ genGroup gens = GalLab g ℓ_g
  case2_sound :
    ∀ {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
      {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
      (coordAlign : Fin cand.l → Perm (Fin cand.m))
      (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap →
      ∀ wrGens : List (Wr cand.m cand.l),
        (ops.case2WreathLiftP stage nf f a
          (fun c => coordTopSLP cand td.c₀ td.c₁ c)
          (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j))
          td.baseNF topGens baseGens baseCap).run O = some wrGens →
        Subgroup.closure {w | w ∈ wrGens} = (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)
  case2_complete :
    ∀ {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
      {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
      (coordAlign : Fin cand.l → Perm (Fin cand.m))
      (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap →
      ∃ wrGens : List (Wr cand.m cand.l),
        (ops.case2WreathLiftP stage nf f a
          (fun c => coordTopSLP cand td.c₀ td.c₁ c)
          (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j))
          td.baseNF topGens baseGens baseCap).run O = some wrGens ∧
        Subgroup.closure {w | w ∈ wrGens} = (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)
  c2Top_sound :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∀ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens → genGroup gens = GalLab U ℓ_U
  c2Top_complete :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∃ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens ∧ genGroup gens = GalLab U ℓ_U

/-- Polynomial/bounded-exponent cost specification for `PAWreathLiftOps`. -/
structure PAWreathLiftCostSpec (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (ops : PAWreathLiftOps) : Prop where
  singleExp_cost :
    ∃ K : ℕ, ∀ (g : ℤ[X]) (a_g : List (ℚ × ℚ)) (r : ℕ), r ≤ g.natDegree →
      (ops.singleExpGalP stage nf g a_g r).cost O ≤ K * (2 ^ r + inSize g a_g + 2) ^ K
  case2_cost :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (l m : ℕ)
      (topSLP : Fin l → SLP f.natDegree) (coordSLP : Fin l → Fin m → SLP f.natDegree)
      (baseNF : Fin l → NFData) (topGens : List (Perm (Fin l)))
      (baseGens : List (Perm (Fin m))) (baseCap : ℕ),
      (ops.case2WreathLiftP stage nf f a topSLP coordSLP baseNF topGens baseGens baseCap).cost O ≤
        K * (2 ^ l + baseCap + topGens.length + baseGens.length +
          (∑ c, (topSLP c).size) + (∑ c, ∑ j, (coordSLP c j).size) +
          (∑ c, (baseNF c).size) + inSize f a + 2) ^ K
  c2Top_cost :
    ∃ K : ℕ, ∀ (U : ℤ[X]) (a_U : List (ℚ × ℚ)) (r : ℕ), r ≤ U.natDegree →
      (ops.c2TopGalP stage nf U a_U r).cost O ≤ K * (2 ^ r + inSize U a_U + 2) ^ K

/-- Restriction predicate `Q` on the Case-2 soundness and completeness fields of
`PAWreathLiftCorrectSpec` (decision D2). -/
structure PAWreathLiftCorrectSpecOn
    (Q : (f : ℤ[X]) → (l m : ℕ) → List (Perm (Fin m)) → ℕ → Prop)
    (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (ops : PAWreathLiftOps) : Prop where
  singleExp_sound :
    ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      ∀ gens, (ops.singleExpGalP stage nf g a_g r).run O = some gens → genGroup gens = GalLab g ℓ_g
  singleExp_complete :
    ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      ∃ gens, (ops.singleExpGalP stage nf g a_g r).run O = some gens ∧ genGroup gens = GalLab g ℓ_g
  case2_sound :
    ∀ {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
      {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
      (coordAlign : Fin cand.l → Perm (Fin cand.m))
      (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap →
      Q f cand.l cand.m baseGens baseCap →
      ∀ wrGens : List (Wr cand.m cand.l),
        (ops.case2WreathLiftP stage nf f a
          (fun c => coordTopSLP cand td.c₀ td.c₁ c)
          (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j))
          td.baseNF topGens baseGens baseCap).run O = some wrGens →
        Subgroup.closure {w | w ∈ wrGens} = (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)
  case2_complete :
    ∀ {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
      {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
      (coordAlign : Fin cand.l → Perm (Fin cand.m))
      (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap →
      Q f cand.l cand.m baseGens baseCap →
      ∃ wrGens : List (Wr cand.m cand.l),
        (ops.case2WreathLiftP stage nf f a
          (fun c => coordTopSLP cand td.c₀ td.c₁ c)
          (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j))
          td.baseNF topGens baseGens baseCap).run O = some wrGens ∧
        Subgroup.closure {w | w ∈ wrGens} = (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)
  c2Top_sound :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∀ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens → genGroup gens = GalLab U ℓ_U
  c2Top_complete :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∃ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens ∧ genGroup gens = GalLab U ℓ_U

/-- An unrestricted `PAWreathLiftCorrectSpec` restricts to any predicate `Q`. -/
theorem PAWreathLiftCorrectSpec.toOn {Q : (f : ℤ[X]) → (l m : ℕ) → List (Perm (Fin m)) → ℕ → Prop}
    {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (h : PAWreathLiftCorrectSpec O stage nf ops) :
    PAWreathLiftCorrectSpecOn Q O stage nf ops where
  singleExp_sound := h.singleExp_sound
  singleExp_complete := h.singleExp_complete
  case2_sound := fun coordAlign topGens baseGens baseCap hhyp _ =>
    h.case2_sound coordAlign topGens baseGens baseCap hhyp
  case2_complete := fun coordAlign topGens baseGens baseCap hhyp _ =>
    h.case2_complete coordAlign topGens baseGens baseCap hhyp
  c2Top_sound := h.c2Top_sound
  c2Top_complete := h.c2Top_complete

/-- The budget-restricted `PAWreathLiftSpecOn` yields the budget-restricted correctness spec. -/
theorem paWreathLiftSpecOn_toCorrect {Q : (f : ℤ[X]) → (l m : ℕ) → List (Perm (Fin m)) → ℕ → Prop}
    {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (h : PAWreathLiftSpecOn Q O stage nf ops) :
    PAWreathLiftCorrectSpecOn Q O stage nf ops where
  singleExp_sound := h.singleExp_sound
  singleExp_complete := h.singleExp_complete
  case2_sound := h.case2_sound
  case2_complete := h.case2_complete
  c2Top_sound := h.c2Top_sound
  c2Top_complete := h.c2Top_complete

theorem paWreathLiftSpec_toCorrect {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (h : PAWreathLiftSpec O stage nf ops) :
    PAWreathLiftCorrectSpec O stage nf ops where
  singleExp_sound := h.singleExp_sound
  singleExp_complete := h.singleExp_complete
  case2_sound := h.case2_sound
  case2_complete := h.case2_complete
  c2Top_sound := h.c2Top_sound
  c2Top_complete := h.c2Top_complete

theorem paWreathLiftSpec_toCost {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (h : PAWreathLiftSpec O stage nf ops) :
    PAWreathLiftCostSpec O stage nf ops where
  singleExp_cost := h.singleExp_cost
  case2_cost := h.case2_cost
  c2Top_cost := h.c2Top_cost

/-- Concrete `PAWreathLiftCorrectSpec` for `paWreathLiftOps`, discharging primitive and small
(`|Gal| ≤ 4 ^ r`) single-exponent inputs unconditionally and taking `SingleExpImpLargeSpec` and
`Case2WreathLiftCorrectFull` explicitly. -/
theorem paWreathLiftOps_correctSpec {O : GOracle} (hO : Level0Spec O) (hlit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf) :
    PAWreathLiftCorrectSpec O stage nf paWreathLiftOps := by
  have hsingle_all : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      (∀ gens, (singleExpGalP stage nf g a_g r).run O = some gens → genGroup gens = GalLab g ℓ_g) ∧
      (∃ gens, (singleExpGalP stage nf g a_g r).run O = some gens ∧ genGroup gens = GalLab g ℓ_g) := by
    intro g a_g ℓ_g r hg hdeg
    by_cases hp : IsPrimitiveGal g
    · obtain ⟨res, hres, hgal⟩ := singleExpGalP_prim_spec hO stage hlit nf hg hp (le_of_eq hdeg)
      exact ⟨fun gens hrun => by rw [hres] at hrun; injection hrun with heq; exact heq ▸ hgal,
        ⟨res, hres, hgal⟩⟩
    · by_cases hcard : Nat.card (GalLab g ℓ_g) ≤ 4 ^ g.natDegree
      · obtain ⟨res, hres, hgal⟩ := singleExpGalP_small_spec hO stage nf hg (le_of_eq hdeg) hcard
        exact ⟨fun gens hrun => by rw [hres] at hrun; injection hrun with heq; exact heq ▸ hgal,
          ⟨res, hres, hgal⟩⟩
      · subst hdeg
        exact himp hg hp (by omega)
  exact
    { singleExp_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      singleExp_complete := fun hg hdeg => (hsingle_all hg hdeg).2
      case2_sound := fun coordAlign topGens baseGens baseCap hhyp =>
        (hcase2 coordAlign topGens baseGens baseCap hhyp).1
      case2_complete := fun coordAlign topGens baseGens baseCap hhyp =>
        (hcase2 coordAlign topGens baseGens baseCap hhyp).2
      c2Top_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      c2Top_complete := fun hg hdeg => (hsingle_all hg hdeg).2 }

/-- Concrete `PAWreathLiftCorrectSpecOn Case2Budget` for `paWreathLiftOps` from the D2 statement. -/
theorem paWreathLiftOps_correctSpecOn {O : GOracle} (hO : Level0Spec O)
    (hlit : PrimitiveLiterature) {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrect O stage nf) :
    PAWreathLiftCorrectSpecOn
      (fun (f : ℤ[X]) (l m : ℕ) (baseGens : List (Perm (Fin m))) (baseCap : ℕ) =>
        Case2Budget (f := f) (l := l) baseGens baseCap)
      O stage nf paWreathLiftOps := by
  have hsingle_all : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      (∀ gens, (singleExpGalP stage nf g a_g r).run O = some gens → genGroup gens = GalLab g ℓ_g) ∧
      (∃ gens, (singleExpGalP stage nf g a_g r).run O = some gens ∧ genGroup gens = GalLab g ℓ_g) := by
    intro g a_g ℓ_g r hg hdeg
    by_cases hp : IsPrimitiveGal g
    · obtain ⟨res, hres, hgal⟩ := singleExpGalP_prim_spec hO stage hlit nf hg hp (le_of_eq hdeg)
      exact ⟨fun gens hrun => by rw [hres] at hrun; injection hrun with heq; exact heq ▸ hgal,
        ⟨res, hres, hgal⟩⟩
    · by_cases hcard : Nat.card (GalLab g ℓ_g) ≤ 4 ^ g.natDegree
      · obtain ⟨res, hres, hgal⟩ := singleExpGalP_small_spec hO stage nf hg (le_of_eq hdeg) hcard
        exact ⟨fun gens hrun => by rw [hres] at hrun; injection hrun with heq; exact heq ▸ hgal,
          ⟨res, hres, hgal⟩⟩
      · subst hdeg
        exact himp hg hp (by omega)
  exact
    { singleExp_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      singleExp_complete := fun hg hdeg => (hsingle_all hg hdeg).2
      case2_sound := fun coordAlign topGens baseGens baseCap hhyp hQ =>
        (hcase2 coordAlign topGens baseGens baseCap hhyp hQ).1
      case2_complete := fun coordAlign topGens baseGens baseCap hhyp hQ =>
        (hcase2 coordAlign topGens baseGens baseCap hhyp hQ).2
      c2Top_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      c2Top_complete := fun hg hdeg => (hsingle_all hg hdeg).2 }

/-- Unconditional concrete `PAWreathLiftCostSpec` for `paWreathLiftOps` needing only `hO`, `hA`,
and `hnf`. -/
theorem paWreathLiftOps_costSpec {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    PAWreathLiftCostSpec O stage nf paWreathLiftOps where
  singleExp_cost := singleExpGalP_cost_pa hO hA stage hnf
  case2_cost := case2WreathLiftP_cost hO hA stage nf
  c2Top_cost := c2TopGalP_cost_pa hO hA stage hnf

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

private lemma paAlignedWrHom_lift_genGroup' {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {cand : CartProdCand n} (hle : G ≤ cand.wrToPerm.range)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (wrGens : List (Wr cand.m cand.l))
    (hwr : Subgroup.closure {w | w ∈ wrGens} = G.comap (paAlignedWrHom cand coordAlign)) :
    genGroup (wrGens.map fun w => paAlignedWrHom cand coordAlign w) = G := by
  have hmap : genGroup (wrGens.map fun w => paAlignedWrHom cand coordAlign w) =
      (Subgroup.closure {w | w ∈ wrGens}).map (paAlignedWrHom cand coordAlign) := by
    unfold genGroup; rw [MonoidHom.map_closure]; congr 1; ext g; simp
  have hle_al : G ≤ (paAlignedWrHom cand coordAlign).range := by rw [paAlignedWrHom_range]; exact hle
  rw [hmap, hwr, Subgroup.map_comap_eq, inf_of_le_right hle_al]

theorem paTopGalP_sound_cor {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td) (hm : f.Monic) (hprim : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {topGens : List (Perm (Fin cand.l))}
    (hrun : (paTopGalP ops stage nf f a cand td).run O = some topGens) :
    2 ^ cand.l ≤ f.natDegree ∧
    genGroup topGens = ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom := by
  unfold paTopGalP at hrun; split_ifs at hrun with hguard hdeg
  · simp only [Prog.run_bind] at hrun
    cases hsub : (ops.singleExpGalP stage nf td.topPoly td.topApprox cand.l).run O with
    | none => rw [hsub] at hrun; cases hrun
    | some gens =>
      rw [hsub] at hrun
      have htg : gens.map (fun σ => Equiv.permCongr (finCongr hdeg) σ) = topGens :=
        Option.some.inj (by simpa [Prog.run_pure'] using hrun)
      subst htg
      have hgU : GoodInput td.topPoly td.topApprox (labelOfProd htd.eta_inj htd.topPoly_prod) :=
        ⟨htd.topPoly_monic, irreducible_topPoly_of_prim hm hprim hle htd, htd.topLabelled⟩
      have hmap : genGroup (gens.map fun σ => Equiv.permCongr (finCongr hdeg) σ) =
          (genGroup gens).map (Equiv.permCongrHom (finCongr hdeg)).toMonoidHom := by
        unfold genGroup; rw [MonoidHom.map_closure]; congr 1; ext g
        simp only [Set.mem_setOf_eq, Set.mem_image, List.mem_map]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      refine ⟨hguard, ?_⟩
      rw [hmap, hops.singleExp_sound hgU hdeg gens hsub,
        show hdeg = natDegree_of_prod htd.topPoly_prod from Subsingleton.elim _ _]; exact htd.topGal
  all_goals simp at hrun

theorem paTopGalP_complete_cor {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (htd : CoordTowerSpec ℓ td) (hguard : 2 ^ cand.l ≤ f.natDegree) :
    ∃ topGens, (paTopGalP ops stage nf f a cand td).run O = some topGens ∧
      genGroup topGens = ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom := by
  have hgU : GoodInput td.topPoly td.topApprox (labelOfProd htd.eta_inj htd.topPoly_prod) :=
    ⟨htd.topPoly_monic, irreducible_topPoly_of_prim hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle htd, htd.topLabelled⟩
  obtain ⟨gens, hsub, hgal⟩ := hops.singleExp_complete hgU htd.topPoly_deg
  have hmap : genGroup (gens.map fun σ => Equiv.permCongr (finCongr htd.topPoly_deg) σ) =
      (genGroup gens).map (Equiv.permCongrHom (finCongr htd.topPoly_deg)).toMonoidHom := by
    unfold genGroup; rw [MonoidHom.map_closure]; congr 1; ext g
    simp only [Set.mem_setOf_eq, Set.mem_image, List.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  exact ⟨_, by unfold paTopGalP; simp only [hguard, htd.topPoly_deg, ↓reduceDIte, ↓reduceIte, Prog.run_bind, hsub]; rfl,
    by rw [hmap, hgal, show htd.topPoly_deg = natDegree_of_prod htd.topPoly_prod from Subsingleton.elim _ _]; exact htd.topGal⟩

/-- Soundness of `paTopGalP` from a restricted correctness spec; only the single-exponent field
is used. -/
theorem paTopGalP_sound_corOn {Q : (f : ℤ[X]) → (l m : ℕ) → List (Perm (Fin m)) → ℕ → Prop}
    {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpecOn Q O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td) (hm : f.Monic) (hprim : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {topGens : List (Perm (Fin cand.l))}
    (hrun : (paTopGalP ops stage nf f a cand td).run O = some topGens) :
    2 ^ cand.l ≤ f.natDegree ∧
    genGroup topGens = ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom := by
  unfold paTopGalP at hrun; split_ifs at hrun with hguard hdeg
  · simp only [Prog.run_bind] at hrun
    cases hsub : (ops.singleExpGalP stage nf td.topPoly td.topApprox cand.l).run O with
    | none => rw [hsub] at hrun; cases hrun
    | some gens =>
      rw [hsub] at hrun
      have htg : gens.map (fun σ => Equiv.permCongr (finCongr hdeg) σ) = topGens :=
        Option.some.inj (by simpa [Prog.run_pure'] using hrun)
      subst htg
      have hgU : GoodInput td.topPoly td.topApprox (labelOfProd htd.eta_inj htd.topPoly_prod) :=
        ⟨htd.topPoly_monic, irreducible_topPoly_of_prim hm hprim hle htd, htd.topLabelled⟩
      have hmap : genGroup (gens.map fun σ => Equiv.permCongr (finCongr hdeg) σ) =
          (genGroup gens).map (Equiv.permCongrHom (finCongr hdeg)).toMonoidHom := by
        unfold genGroup; rw [MonoidHom.map_closure]; congr 1; ext g
        simp only [Set.mem_setOf_eq, Set.mem_image, List.mem_map]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
      refine ⟨hguard, ?_⟩
      rw [hmap, hops.singleExp_sound hgU hdeg gens hsub,
        show hdeg = natDegree_of_prod htd.topPoly_prod from Subsingleton.elim _ _]; exact htd.topGal
  all_goals simp at hrun

/-- Completeness of `paTopGalP` from a restricted correctness spec. -/
theorem paTopGalP_complete_corOn {Q : (f : ℤ[X]) → (l m : ℕ) → List (Perm (Fin m)) → ℕ → Prop}
    {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpecOn Q O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (htd : CoordTowerSpec ℓ td) (hguard : 2 ^ cand.l ≤ f.natDegree) :
    ∃ topGens, (paTopGalP ops stage nf f a cand td).run O = some topGens ∧
      genGroup topGens = ((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom := by
  have hgU : GoodInput td.topPoly td.topApprox (labelOfProd htd.eta_inj htd.topPoly_prod) :=
    ⟨htd.topPoly_monic, irreducible_topPoly_of_prim hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle htd, htd.topLabelled⟩
  obtain ⟨gens, hsub, hgal⟩ := hops.singleExp_complete hgU htd.topPoly_deg
  have hmap : genGroup (gens.map fun σ => Equiv.permCongr (finCongr htd.topPoly_deg) σ) =
      (genGroup gens).map (Equiv.permCongrHom (finCongr htd.topPoly_deg)).toMonoidHom := by
    unfold genGroup; rw [MonoidHom.map_closure]; congr 1; ext g
    simp only [Set.mem_setOf_eq, Set.mem_image, List.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  exact ⟨_, by unfold paTopGalP; simp only [hguard, htd.topPoly_deg, ↓reduceDIte, ↓reduceIte, Prog.run_bind, hsub]; rfl,
    by rw [hmap, hgal, show htd.topPoly_deg = natDegree_of_prod htd.topPoly_prod from Subsingleton.elim _ _]; exact htd.topGal⟩

theorem paTopGalP_cost_of {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCostSpec O stage nf ops) {B_td : ℕ → ℕ} (hB_td : PolyB B_td) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand),
      inSize td.topPoly td.topApprox ≤ B_td (inSize f a) →
      (paTopGalP ops stage nf f a cand td).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := hops.singleExp_cost; obtain ⟨Kb, hKb⟩ := hB_td
  let G : ℕ → ℕ := fun X => Ks * (X + Kb * (X + 2) ^ Kb + 2) ^ Ks + 1
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a cand td htd_sz => le_trans ?_ (hK (inSize f a))⟩
  unfold paTopGalP; split_ifs with hguard hdeg
  · rw [Prog.cost_bind]; have hc := hKs td.topPoly td.topApprox cand.l (by omega)
    have hdeg_le : f.natDegree ≤ inSize f a := by have := natDegree_le_polySize f; unfold inSize; omega
    have hbase : 2 ^ cand.l + inSize td.topPoly td.topApprox + 2 ≤ inSize f a + Kb * (inSize f a + 2) ^ Kb + 2 := by
      have := hguard.trans hdeg_le; have := htd_sz.trans (hKb (inSize f a)); omega
    have htail : ∀ opt : Option (List (Perm (Fin td.topPoly.natDegree))), Prog.cost O (match opt with
        | none => (pure none : GProg (Option (List (Perm (Fin cand.l)))))
        | some gens => pure (some (gens.map fun σ => Equiv.permCongr (finCongr hdeg) σ))) ≤ 1 :=
      fun opt => by cases opt <;> simp [Prog.cost_pure']
    exact (Nat.add_le_add (hc.trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left hbase Ks)))
      (htail _)).trans (by dsimp only [G]; omega)
  all_goals simp [Prog.cost_pure', G]

theorem paQuotientLiftP_sound_cor {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ)
    (hhyp : PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap)
    {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paQuotientLiftP ops stage nf f a cand td coordAlign topGens baseGens baseCap capExp).run O = some outGens) :
    2 ^ cand.l ≤ f.natDegree ∧ baseCap ≤ f.natDegree ^ capExp ∧ genGroup outGens = GalLab f ℓ := by
  unfold paQuotientLiftP at hrun; dsimp only at hrun; split_ifs at hrun with hguard
  · simp only [Prog.run_bind] at hrun
    cases hsub : (ops.case2WreathLiftP stage nf f a (fun c => coordTopSLP cand td.c₀ td.c₁ c)
      (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)) td.baseNF topGens baseGens baseCap).run O with
    | none => rw [hsub] at hrun; cases hrun
    | some wrGens =>
      rw [hsub] at hrun
      have hout : wrGens.map (fun w => paAlignedWrHom cand coordAlign w) = outGens :=
        Option.some.inj (by simpa [Prog.run_pure'] using hrun)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      refine ⟨hguard.1.1.1, hguard.1.1.2, ?_⟩
      rw [← hout]; exact paAlignedWrHom_lift_genGroup' hhyp.2.2.1 coordAlign wrGens
        (hops.case2_sound coordAlign topGens baseGens baseCap hhyp wrGens hsub)
  · simp at hrun

theorem paQuotientLiftP_complete_cor {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ)
    (hhyp : PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap)
    (hguard : 2 ^ cand.l ≤ f.natDegree ∧ baseCap ≤ f.natDegree ^ capExp ∧
      topGens.length ≤ f.natDegree ^ capExp ∧ baseGens.length ≤ f.natDegree ^ capExp) :
    ∃ outGens, (paQuotientLiftP ops stage nf f a cand td coordAlign
      topGens baseGens baseCap capExp).run O = some outGens ∧ genGroup outGens = GalLab f ℓ := by
  obtain ⟨wrGens, hsub, hwr⟩ := hops.case2_complete coordAlign topGens baseGens baseCap hhyp
  have hg_bool : (2 ^ cand.l ≤ f.natDegree && baseCap ≤ f.natDegree ^ capExp &&
      topGens.length ≤ f.natDegree ^ capExp && baseGens.length ≤ f.natDegree ^ capExp) = true := by
    simp [hguard.1, hguard.2.1, hguard.2.2.1, hguard.2.2.2]
  refine ⟨_, by unfold paQuotientLiftP; dsimp only; simp only [hg_bool, ↓reduceIte, Prog.run_bind, hsub]; rfl,
    paAlignedWrHom_lift_genGroup' hhyp.2.2.1 coordAlign wrGens hwr⟩

/-- `Case2Budget` at the small-component call sites (`baseGens = []`, `baseCap = m ^ expC`,
`expC ≤ 12`). -/
theorem polySlice_case2Budget {f : ℤ[X]} (cand : CartProdCand f.natDegree) {expC : ℕ}
    (hexpC : expC ≤ 12) :
    Case2Budget (f := f) (l := cand.l) (m := cand.m) [] (cand.m ^ expC) := by
  refine ⟨rfl, Nat.one_le_pow expC cand.m (by have := cand.hm; omega), ?_⟩
  calc (cand.m ^ expC) ^ cand.l = cand.m ^ (expC * cand.l) := (pow_mul _ _ _).symm
    _ ≤ cand.m ^ (12 * cand.l) :=
      Nat.pow_le_pow_right (by have := cand.hm; omega) (Nat.mul_le_mul_right _ hexpC)
    _ = (cand.m ^ cand.l) ^ 12 := by rw [mul_comm 12 cand.l, pow_mul]
    _ ≤ (cand.m ^ cand.l + 2) ^ 12 := Nat.pow_le_pow_left (Nat.le_add_right _ 2) 12
    _ = (f.natDegree + 2) ^ 12 := congrArg (fun x => (x + 2) ^ 12) cand.hpow.symm

/-- Budget-guarded soundness of `paQuotientLiftP` (D2): the `case2` fields of the restricted
correctness spec are used only under `Q f cand.l cand.m baseGens baseCap`. -/
theorem paQuotientLiftP_sound_corOn {Q : (f : ℤ[X]) → (l m : ℕ) → List (Perm (Fin m)) → ℕ → Prop}
    {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpecOn Q O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ)
    (hhyp : PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap)
    (hQ : Q f cand.l cand.m baseGens baseCap)
    {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paQuotientLiftP ops stage nf f a cand td coordAlign topGens baseGens baseCap capExp).run O = some outGens) :
    2 ^ cand.l ≤ f.natDegree ∧ baseCap ≤ f.natDegree ^ capExp ∧ genGroup outGens = GalLab f ℓ := by
  unfold paQuotientLiftP at hrun; dsimp only at hrun; split_ifs at hrun with hguard
  · simp only [Prog.run_bind] at hrun
    cases hsub : (ops.case2WreathLiftP stage nf f a (fun c => coordTopSLP cand td.c₀ td.c₁ c)
      (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)) td.baseNF topGens baseGens baseCap).run O with
    | none => rw [hsub] at hrun; cases hrun
    | some wrGens =>
      rw [hsub] at hrun
      have hout : wrGens.map (fun w => paAlignedWrHom cand coordAlign w) = outGens :=
        Option.some.inj (by simpa [Prog.run_pure'] using hrun)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      refine ⟨hguard.1.1.1, hguard.1.1.2, ?_⟩
      rw [← hout]; exact paAlignedWrHom_lift_genGroup' hhyp.2.2.1 coordAlign wrGens
        (hops.case2_sound coordAlign topGens baseGens baseCap hhyp hQ wrGens hsub)
  · simp at hrun

/-- Budget-guarded completeness of `paQuotientLiftP` (D2). -/
theorem paQuotientLiftP_complete_corOn {Q : (f : ℤ[X]) → (l m : ℕ) → List (Perm (Fin m)) → ℕ → Prop}
    {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpecOn Q O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap capExp : ℕ)
    (hhyp : PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap)
    (hQ : Q f cand.l cand.m baseGens baseCap)
    (hguard : 2 ^ cand.l ≤ f.natDegree ∧ baseCap ≤ f.natDegree ^ capExp ∧
      topGens.length ≤ f.natDegree ^ capExp ∧ baseGens.length ≤ f.natDegree ^ capExp) :
    ∃ outGens, (paQuotientLiftP ops stage nf f a cand td coordAlign
      topGens baseGens baseCap capExp).run O = some outGens ∧ genGroup outGens = GalLab f ℓ := by
  obtain ⟨wrGens, hsub, hwr⟩ := hops.case2_complete coordAlign topGens baseGens baseCap hhyp hQ
  have hg_bool : (2 ^ cand.l ≤ f.natDegree && baseCap ≤ f.natDegree ^ capExp &&
      topGens.length ≤ f.natDegree ^ capExp && baseGens.length ≤ f.natDegree ^ capExp) = true := by
    simp [hguard.1, hguard.2.1, hguard.2.2.1, hguard.2.2.2]
  refine ⟨_, by unfold paQuotientLiftP; dsimp only; simp only [hg_bool, ↓reduceIte, Prog.run_bind, hsub]; rfl,
    paAlignedWrHom_lift_genGroup' hhyp.2.2.1 coordAlign wrGens hwr⟩

theorem paQuotientLiftP_cost_of {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftCostSpec O stage nf ops) {B_td : ℕ → ℕ} (hB_td : PolyB B_td) (capExp : ℕ) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand)
      (coordAlign : Fin cand.l → Perm (Fin cand.m)) (topGens : List (Perm (Fin cand.l)))
      (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      (∑ c : Fin cand.l, (coordTopSLP cand td.c₀ td.c₁ c).size) +
      (∑ c : Fin cand.l, ∑ j : Fin cand.m, (coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)).size) +
      (∑ c : Fin cand.l, (td.baseNF c).size) ≤ B_td (inSize f a) →
      (paQuotientLiftP ops stage nf f a cand td coordAlign topGens baseGens baseCap capExp).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kw, hKw⟩ := hops.case2_cost; obtain ⟨Kb, hKb⟩ := hB_td
  let G : ℕ → ℕ := fun X => Kw * (X + 3 * X ^ capExp + Kb * (X + 2) ^ Kb + X + 2) ^ Kw + 1
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a cand td coordAlign topGens baseGens baseCap htd_sz => le_trans ?_ (hK (inSize f a))⟩
  unfold paQuotientLiftP; dsimp only; split_ifs with hguard
  · rw [Prog.cost_bind]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    have hdeg_le : f.natDegree ≤ inSize f a := by have := natDegree_le_polySize f; unfold inSize; omega
    have hlim_le := Nat.pow_le_pow_left hdeg_le capExp; have hsz := htd_sz.trans (hKb (inSize f a))
    have hc := hKw f a cand.l cand.m (fun c => coordTopSLP cand td.c₀ td.c₁ c)
      (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)) td.baseNF topGens baseGens baseCap
    have hbase : 2 ^ cand.l + baseCap + topGens.length + baseGens.length +
        (∑ c, (coordTopSLP cand td.c₀ td.c₁ c).size) + (∑ c, ∑ j, (coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)).size) +
        (∑ c, (td.baseNF c).size) + inSize f a + 2 ≤ inSize f a + 3 * (inSize f a) ^ capExp + Kb * (inSize f a + 2) ^ Kb + inSize f a + 2 := by
      have := hguard.1.1.1.trans hdeg_le; have := hguard.1.1.2.trans hlim_le; have := hguard.1.2.trans hlim_le; have := hguard.2.trans hlim_le; omega
    have htail : ∀ opt : Option (List (Wr cand.m cand.l)), Prog.cost O (match opt with
        | none => (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
        | some wrGens => pure (some (wrGens.map fun w => paAlignedWrHom cand coordAlign w))) ≤ 1 := fun opt => by cases opt <;> simp [Prog.cost_pure']
    exact (Nat.add_le_add (hc.trans (Nat.mul_le_mul_left Kw (Nat.pow_le_pow_left hbase Kw))) (htail _)).trans (by dsimp only [G]; omega)
  · simp [Prog.cost_pure', G]

theorem cand_two_pow_l_le {n : ℕ} (cand : CartProdCand n) : 2 ^ cand.l ≤ n :=
  (Nat.pow_le_pow_left cand.hm cand.l).trans cand.hpow.symm.le

theorem cand_m_le_deg {n : ℕ} (cand : CartProdCand n) : cand.m ≤ n := by
  have hl := cand.hl
  have h1 : cand.m ^ 1 ≤ cand.m ^ cand.l :=
    Nat.pow_le_pow_right (by have := cand.hm; omega) (by omega)
  simpa [cand.hpow] using h1

private theorem paAlignedWrHom_one {n : ℕ} (cand : CartProdCand n) :
    paAlignedWrHom cand (fun _ => 1) = cand.wrToPerm := by
  ext w i
  rfl

private theorem paAlignedCompGroup_one {n : ℕ} (cand : CartProdCand n)
    (G : Subgroup (Perm (Fin n))) (c : Fin cand.l) :
    paAlignedCompGroup cand G (fun _ => 1) c = CartProdCore.coordCompGroup cand G c := by
  unfold paAlignedCompGroup
  have h1 : permCongrHom ((fun _ : Fin cand.l => (1 : Perm (Fin cand.m))) c) =
      MulEquiv.refl (Perm (Fin cand.m)) := by
    ext σ x; rfl
  ext σ
  simp [h1]

private theorem paWrBase_bot {m l : ℕ} (hm : 2 ≤ m) :
    paWrBase (⊥ : Subgroup (Perm (Fin m))) (l := l) = ⊥ := by
  ext w
  simp only [paWrBase, Subgroup.mem_comap, Subgroup.mem_bot, mem_baseGroup]
  constructor
  · rintro ⟨σ, hσ, hw⟩
    have hσ1 : σ = 1 := funext fun c => hσ c
    rw [hσ1, map_one] at hw
    exact vecHom_injective hm (by simpa using hw.symm)
  · rintro rfl
    exact ⟨1, fun _ => rfl, by simp⟩

private def wrOrbitSet {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n)))
    (c₀ : Fin cand.l) : Set (Fin cand.l) :=
  {d | ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ G ∧ w.right c₀ = d}

private theorem wr_right_mem_orbit_of_prim {n : ℕ} (cand : CartProdCand n)
    {G : Subgroup (Perm (Fin n))} (hprim : MulAction.IsPreprimitive G (Fin n))
    (hle : G ≤ cand.wrToPerm.range) (c₀ c : Fin cand.l) :
    ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ G ∧ w.right c₀ = c := by
  let S : Set (Fin cand.l) := wrOrbitSet cand G c₀
  have hc0 : c₀ ∈ S := ⟨1, by rw [map_one]; exact G.one_mem, rfl⟩
  by_contra hnot
  have hm0 : 0 < cand.m := by have := cand.hm; omega
  let p0 : Fin cand.l → Fin cand.m := fun _ => ⟨0, hm0⟩
  let z0 : Fin n := cand.coordVecEquiv.symm p0
  let B : Set (Fin n) := {z | ∀ d ∈ S, cand.coordVecEquiv z d = cand.coordVecEquiv z0 d}
  have hB_block : MulAction.IsBlock G B := by
    rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ⟨z, hz1, hz2⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hz1 hz2
    obtain ⟨w₁, hw1⟩ := hle hg₁
    obtain ⟨w₂, hw2⟩ := hle hg₂
    let w : Wr cand.m cand.l := w₁⁻¹ * w₂
    have hwg : cand.wrToPerm w = g₁⁻¹ * g₂ := by
      dsimp only [w]
      rw [map_mul, map_inv, hw1, hw2]
    have hwG : cand.wrToPerm w ∈ G := by
      rw [hwg]
      exact G.mul_mem (G.inv_mem hg₁) hg₂
    have hact : ∀ (u : Fin n) (d : Fin cand.l),
        cand.coordVecEquiv ((g₁⁻¹ * g₂) u) d =
          w.left d (cand.coordVecEquiv u (w.right⁻¹ d)) := by
      intro u d
      rw [← hwg]
      change cand.coordVecEquiv
          ((Equiv.permCongr cand.coordVecEquiv.symm (vecHom cand.m cand.l w)) u) d = _
      rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rfl
    have hS_inv : ∀ d ∈ S, w.right⁻¹ d ∈ S := by
      rintro d ⟨wd, hwdG, hwd⟩
      refine ⟨w⁻¹ * wd, by rw [map_mul, map_inv]; exact G.mul_mem (G.inv_mem hwG) hwdG, ?_⟩
      change (SemidirectProduct.rightHom (w⁻¹ * wd)) c₀ = w.right⁻¹ d
      rw [map_mul, map_inv]
      change w.right⁻¹ (wd.right c₀) = _
      rw [hwd]
    have hS_fwd : ∀ d ∈ S, w.right d ∈ S := by
      rintro d ⟨wd, hwdG, hwd⟩
      refine ⟨w * wd, by rw [map_mul]; exact G.mul_mem hwG hwdG, ?_⟩
      change (SemidirectProduct.rightHom (w * wd)) c₀ = w.right d
      rw [map_mul]
      change w.right (wd.right c₀) = _
      rw [hwd]
    have hz_eq : ∀ d ∈ S,
        w.left d (cand.coordVecEquiv z0 (w.right⁻¹ d)) = cand.coordVecEquiv z0 d := by
      intro d hd
      have hLHS : cand.coordVecEquiv (g₁⁻¹ z) d = cand.coordVecEquiv z0 d := hz1 d hd
      have hRHS : cand.coordVecEquiv ((g₁⁻¹ * g₂) (g₂⁻¹ z)) d = cand.coordVecEquiv (g₁⁻¹ z) d := by
        rw [Perm.mul_apply, show g₂ (g₂⁻¹ z) = z from Equiv.apply_symm_apply g₂ z]
      rw [← hLHS, ← hRHS, hact]
      congr 1
      exact (hz2 _ (hS_inv d hd)).symm
    ext u
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
    change (∀ d ∈ S, cand.coordVecEquiv (g₁⁻¹ u) d = cand.coordVecEquiv z0 d) ↔
      (∀ d ∈ S, cand.coordVecEquiv (g₂⁻¹ u) d = cand.coordVecEquiv z0 d)
    have hstep : ∀ d ∈ S,
        (cand.coordVecEquiv (g₁⁻¹ u) d = cand.coordVecEquiv z0 d ↔
          cand.coordVecEquiv (g₂⁻¹ u) (w.right⁻¹ d) =
            cand.coordVecEquiv z0 (w.right⁻¹ d)) := by
      intro d hd
      have hu' : cand.coordVecEquiv (g₁⁻¹ u) d =
          cand.coordVecEquiv ((g₁⁻¹ * g₂) (g₂⁻¹ u)) d := by
        rw [Perm.mul_apply, show g₂ (g₂⁻¹ u) = u from Equiv.apply_symm_apply g₂ u]
      rw [hu', hact, ← hz_eq d hd]
      exact (w.left d).injective.eq_iff
    constructor
    · intro h d hd
      have h1 := (hstep (w.right d) (hS_fwd d hd)).1 (h _ (hS_fwd d hd))
      rwa [show w.right⁻¹ (w.right d) = d from Equiv.symm_apply_apply w.right d] at h1
    · intro h d hd
      exact (hstep d hd).2 (h _ (hS_inv d hd))
  rcases hprim.isTrivialBlock_of_isBlock hB_block with hsub | huniv
  · have hz0 : z0 ∈ B := fun _ _ => rfl
    let p1 : Fin cand.l → Fin cand.m := Function.update p0 c ⟨1, by have := cand.hm; omega⟩
    let z1 : Fin n := cand.coordVecEquiv.symm p1
    have hz1 : z1 ∈ B := fun d hd => by
      have hdc : d ≠ c := fun h => hnot (h ▸ hd)
      simp [z1, z0, p1, Function.update_of_ne hdc]
    have hne : z0 ≠ z1 := fun h => by
      have hp := congrFun (congrArg cand.coordVecEquiv h) c
      simp [z0, z1, p0, p1] at hp
    exact hne (hsub hz0 hz1)
  · have hB_univ : B = Set.univ := huniv
    let p1 : Fin cand.l → Fin cand.m := Function.update p0 c₀ ⟨1, by have := cand.hm; omega⟩
    let z1 : Fin n := cand.coordVecEquiv.symm p1
    have hmem : z1 ∈ B := hB_univ ▸ Set.mem_univ z1
    have h01 := hmem c₀ hc0
    simp [z0, z1, p0, p1] at h01

theorem card_coordCompGroup_eq_of_prim {n : ℕ} (cand : CartProdCand n)
    {G : Subgroup (Perm (Fin n))} (hprim : MulAction.IsPreprimitive G (Fin n))
    (hle : G ≤ cand.wrToPerm.range) (c₀ c : Fin cand.l) :
    Nat.card (CartProdCore.coordCompGroup cand G c) =
      Nat.card (CartProdCore.coordCompGroup cand G c₀) := by
  obtain ⟨w, hwG, hwc⟩ := wr_right_mem_orbit_of_prim cand hprim hle c₀ c
  have hwinv : w.right⁻¹ c = c₀ := w.right.symm_apply_eq.2 hwc.symm
  let φ : Perm (Fin cand.m) ≃* Perm (Fin cand.m) := MulAut.conj (w.left c)
  have hmap : (CartProdCore.coordCompGroup cand G c₀).map φ.toMonoidHom =
      CartProdCore.coordCompGroup cand G c := by
    ext σ
    rw [Subgroup.mem_map]
    simp only [MulEquiv.coe_toMonoidHom, CartProdCore.mem_coordCompGroup]
    constructor
    · rintro ⟨τ, ⟨v, hvG, hvc0, rfl⟩, rfl⟩
      have hvinv : v.right⁻¹ c₀ = c₀ := v.right.symm_apply_eq.2 hvc0.symm
      refine ⟨w * v * w⁻¹, ?_, ?_, ?_⟩
      · simp only [map_mul, map_inv]; exact G.mul_mem (G.mul_mem hwG hvG) (G.inv_mem hwG)
      · change (SemidirectProduct.rightHom (w * v * w⁻¹)) c = c
        rw [map_mul, map_mul, map_inv]
        change w.right (v.right (w.right⁻¹ c)) = c
        rw [hwinv, hvc0, hwc]
      · simp [φ, MulAut.conj_apply, Wr.mul_left_apply, Wr.inv_left_apply, hwinv, hvinv, hwc,
          mul_assoc]
    · rintro ⟨v, hvG, hvc, rfl⟩
      have hvinv : v.right⁻¹ c = c := v.right.symm_apply_eq.2 hvc.symm
      refine ⟨(w.left c)⁻¹ * v.left c * w.left c, ⟨w⁻¹ * v * w, ?_, ?_, ?_⟩, ?_⟩
      · simp only [map_mul, map_inv]; exact G.mul_mem (G.mul_mem (G.inv_mem hwG) hvG) hwG
      · change (SemidirectProduct.rightHom (w⁻¹ * v * w)) c₀ = c₀
        rw [map_mul, map_mul, map_inv]
        change w.right⁻¹ (v.right (w.right c₀)) = c₀
        rw [hwc, hvc, hwinv]
      · simp [Wr.mul_left_apply, Wr.inv_left_apply, hwc, hvinv, mul_assoc]
      · simp [φ, MulAut.conj_apply, mul_assoc]
  rw [← hmap, Subgroup.card_map_of_injective φ.injective]

private theorem polySlice_case2_hyp {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {td : CoordTowerData f.natDegree cand} (htd : CoordTowerSpec ℓ td)
    {topGens : List (Perm (Fin cand.l))}
    (htop : genGroup topGens = (Subgroup.map SemidirectProduct.rightHom ((GalLab f ℓ).comap cand.wrToPerm)))
    {c₀ : Fin cand.l} {baseCap : ℕ}
    (hcard : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) ≤ baseCap) :
    PACase2LiftHyp a ℓ td (fun _ => 1) topGens [] baseCap := by
  refine ⟨hg, hprim, hle, htd, ?_, ?_, fun c => ?_⟩
  · simpa [paAlignedWrHom_one] using htop
  · have hbot : genGroup ([] : List (Perm (Fin cand.m))) = ⊥ := by simp [genGroup]
    rw [hbot, paWrBase_bot cand.hm]
    exact bot_le
  · have hbot : genGroup ([] : List (Perm (Fin cand.m))) = ⊥ := by simp [genGroup]
    refine ⟨by rw [hbot]; exact bot_le, ?_, ?_⟩
    · rw [hbot, Subgroup.bot_subgroupOf]
      infer_instance
    · rw [paAlignedCompGroup_one,
        card_coordCompGroup_eq_of_prim cand ((isPrimitiveGal_iff ℓ).1 hprim) hle c₀ c]
      rw [hbot, Subgroup.card_bot, Nat.mul_one]
      exact hcard

theorem polySliceCandLiftP_sound_cor {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (expC mMin : ℕ)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (polySliceCandLiftP ops stage nf expC mMin f a cand).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold polySliceCandLiftP at hrun
  split_ifs at hrun with hm
  · rw [Prog.run_bind] at hrun
    cases hst : (buildSliceTowerP f a cand).run O with
    | none => rw [hst] at hrun; simp at hrun
    | some st =>
      rw [hst] at hrun; dsimp only at hrun
      have hsp := buildSliceTowerP_sound hO hg hle hst
      let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
      rw [Prog.run_bind] at hrun
      cases hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ expC)).run O with
      | none => rw [hcut] at hrun; simp at hrun
      | some compGens =>
        rw [hcut] at hrun; dsimp only at hrun
        have hcard := (sliceLandauCompP_sound hO hsp c₀
          (Nat.one_le_pow expC _ (by have := cand.hm; omega))).1 compGens hcut
        rw [Prog.run_bind] at hrun
        cases htop : (paTopGalP ops stage nf f a cand st.tower).run O with
        | none => rw [htop] at hrun; simp at hrun
        | some topGens =>
          rw [htop] at hrun; dsimp only at hrun
          have htop_sp := paTopGalP_sound_cor hops hsp.tower_spec hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle htop
          have hhyp := polySlice_case2_hyp hg hprim hle hsp.tower_spec htop_sp.2 hcard.1
          exact (paQuotientLiftP_sound_cor hops (fun _ => 1) topGens [] (cand.m ^ expC) (max expC 2)
            hhyp hrun).2.2
  · simp at hrun

theorem polySliceCandLiftP_sound {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (expC mMin : ℕ)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (polySliceCandLiftP ops stage nf expC mMin f a cand).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  polySliceCandLiftP_sound_cor hO (paWreathLiftSpec_toCorrect hops) hg hprim hle expC mMin hrun

theorem polySliceLiftP_sound_cor {O : GOracle} (hO : Level0Spec O) (hFHS : FHSSpec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (expC mMin : ℕ)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (polySliceLiftP ops stage nf expC mMin f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold polySliceLiftP at hrun
  split_ifs at hrun with hdeg
  · rw [Prog.run_bind] at hrun
    obtain ⟨cand, hcand_mem, hcand_run⟩ := firstSomeM_eq_some hrun
    have hsound := coarsenCartCandsP_sound hO hFHS hg mMin hcand_mem
    exact polySliceCandLiftP_sound_cor hO hops hg hprim hsound.2.2.2.2 expC mMin hcand_run
  · simp at hrun

theorem polySliceLiftP_sound {O : GOracle} (hO : Level0Spec O) (hFHS : FHSSpec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (expC mMin : ℕ)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (polySliceLiftP ops stage nf expC mMin f a).run O = some gens) :
    genGroup gens = GalLab f ℓ :=
  polySliceLiftP_sound_cor hO hFHS (paWreathLiftSpec_toCorrect hops) hg hprim expC mMin hrun

theorem polySliceCandLiftP_complete_cor {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (expC mMin : ℕ)
    (hmMin : mMin ≤ cand.m)
    (hcard : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤ cand.m ^ expC) :
    ∃ gens, (polySliceCandLiftP ops stage nf expC mMin f a cand).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  have hdeg : 0 < f.natDegree := by
    have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  obtain ⟨st, hst⟩ := buildSliceTowerP_complete_of_prim hO hg hprim cand hle
  have hsp := buildSliceTowerP_sound hO hg hle hst
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  have h1 : 1 ≤ cand.m ^ expC := Nat.one_le_pow expC _ (by have := cand.hm; omega)
  obtain ⟨compGens, hcut, -⟩ := (sliceLandauCompP_complete hO (a := a) hsp c₀ h1).1 hcard
  have h2l : 2 ^ cand.l ≤ f.natDegree := cand_two_pow_l_le cand
  obtain ⟨topGens, htop, htop_eq⟩ := paTopGalP_complete_cor hops hg hprim hle hsp.tower_spec h2l
  have htop_len : topGens.length ≤ f.natDegree ^ max expC 2 :=
    (hlen f a cand st.tower topGens htop).trans
      (Nat.pow_le_pow_right hdeg (le_max_right expC 2))
  have hcap : cand.m ^ expC ≤ f.natDegree ^ max expC 2 :=
    (Nat.pow_le_pow_left (cand_m_le_deg cand) expC).trans
      (Nat.pow_le_pow_right hdeg (le_max_left expC 2))
  have hhyp := polySlice_case2_hyp hg hprim hle hsp.tower_spec htop_eq hcard
  obtain ⟨outGens, hquot, hquot_eq⟩ := paQuotientLiftP_complete_cor hops (fun _ => 1) topGens []
    (cand.m ^ expC) (max expC 2) hhyp ⟨h2l, hcap, htop_len, Nat.zero_le _⟩
  refine ⟨outGens, ?_, hquot_eq⟩
  unfold polySliceCandLiftP
  rw [dite_eq_left (by simp [hmMin]), Prog.run_bind, hst]
  dsimp only
  rw [Prog.run_bind, hcut]
  dsimp only
  rw [Prog.run_bind, htop]
  exact hquot

theorem polySliceCandLiftP_complete {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (expC mMin : ℕ)
    (hmMin : mMin ≤ cand.m)
    (hcard : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤ cand.m ^ expC) :
    ∃ gens, (polySliceCandLiftP ops stage nf expC mMin f a cand).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  polySliceCandLiftP_complete_cor hO (paWreathLiftSpec_toCorrect hops) hlen hg hprim hle expC mMin hmMin hcard

theorem polySliceLiftP_complete_cor {O : GOracle} (hO : Level0Spec O) (hFHS : FHSSpec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops)
    (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (expC mMin : ℕ)
    (hcand : ∃ cand ∈ (coarsenCartCandsP f a mMin).run O,
      mMin ≤ cand.m ∧
      Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤ cand.m ^ expC) :
    ∃ gens, (polySliceLiftP ops stage nf expC mMin f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  have hdeg : 0 < f.natDegree := by
    have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  obtain ⟨cand, hcand_mem, hmMin, hcard⟩ := hcand
  have hle := (coarsenCartCandsP_sound hO hFHS hg mMin hcand_mem).2.2.2.2
  obtain ⟨gens, hcand_run, -⟩ :=
    polySliceCandLiftP_complete_cor hO hops hlen hg hprim hle expC mMin hmMin hcard
  obtain ⟨outGens, hout⟩ := firstSomeM_isSome hcand_mem hcand_run
  have hfull : (polySliceLiftP ops stage nf expC mMin f a).run O = some outGens := by
    unfold polySliceLiftP
    rw [dite_eq_left hdeg, Prog.run_bind]
    exact hout
  exact ⟨outGens, hfull, polySliceLiftP_sound_cor hO hFHS hops hg hprim expC mMin hfull⟩

theorem polySliceLiftP_complete {O : GOracle} (hO : Level0Spec O) (hFHS : FHSSpec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (expC mMin : ℕ)
    (hcand : ∃ cand ∈ (coarsenCartCandsP f a mMin).run O,
      mMin ≤ cand.m ∧
      Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤ cand.m ^ expC) :
    ∃ gens, (polySliceLiftP ops stage nf expC mMin f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ :=
  polySliceLiftP_complete_cor hO hFHS (paWreathLiftSpec_toCorrect hops) hlen hg hprim expC mMin hcand

/-- Budget-guarded soundness of `polySliceCandLiftP` (D2). -/
theorem polySliceCandLiftP_sound_corOn {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpecOn
      (fun (f : ℤ[X]) (l m : ℕ) (baseGens : List (Perm (Fin m))) (baseCap : ℕ) =>
        Case2Budget (f := f) (l := l) baseGens baseCap) O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (expC mMin : ℕ) (hexpC : expC ≤ 12)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (polySliceCandLiftP ops stage nf expC mMin f a cand).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold polySliceCandLiftP at hrun
  split_ifs at hrun with hm
  · rw [Prog.run_bind] at hrun
    cases hst : (buildSliceTowerP f a cand).run O with
    | none => rw [hst] at hrun; simp at hrun
    | some st =>
      rw [hst] at hrun; dsimp only at hrun
      have hsp := buildSliceTowerP_sound hO hg hle hst
      let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
      rw [Prog.run_bind] at hrun
      cases hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ expC)).run O with
      | none => rw [hcut] at hrun; simp at hrun
      | some compGens =>
        rw [hcut] at hrun; dsimp only at hrun
        have hcard := (sliceLandauCompP_sound hO hsp c₀
          (Nat.one_le_pow expC _ (by have := cand.hm; omega))).1 compGens hcut
        rw [Prog.run_bind] at hrun
        cases htop : (paTopGalP ops stage nf f a cand st.tower).run O with
        | none => rw [htop] at hrun; simp at hrun
        | some topGens =>
          rw [htop] at hrun; dsimp only at hrun
          have htop_sp := paTopGalP_sound_corOn hops hsp.tower_spec hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle htop
          have hhyp := polySlice_case2_hyp hg hprim hle hsp.tower_spec htop_sp.2 hcard.1
          exact (paQuotientLiftP_sound_corOn hops (fun _ => 1) topGens [] (cand.m ^ expC) (max expC 2)
            hhyp (polySlice_case2Budget cand hexpC) hrun).2.2
  · simp at hrun

/-- Budget-guarded soundness of `polySliceLiftP` (D2). -/
theorem polySliceLiftP_sound_corOn {O : GOracle} (hO : Level0Spec O) (hFHS : FHSSpec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpecOn
      (fun (f : ℤ[X]) (l m : ℕ) (baseGens : List (Perm (Fin m))) (baseCap : ℕ) =>
        Case2Budget (f := f) (l := l) baseGens baseCap) O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (expC mMin : ℕ) (hexpC : expC ≤ 12)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (polySliceLiftP ops stage nf expC mMin f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold polySliceLiftP at hrun
  split_ifs at hrun with hdeg
  · rw [Prog.run_bind] at hrun
    obtain ⟨cand, hcand_mem, hcand_run⟩ := firstSomeM_eq_some hrun
    have hsound := coarsenCartCandsP_sound hO hFHS hg mMin hcand_mem
    exact polySliceCandLiftP_sound_corOn hO hops hg hprim hsound.2.2.2.2 expC mMin hexpC hcand_run
  · simp at hrun

/-- Budget-guarded completeness of `polySliceCandLiftP` (D2). -/
theorem polySliceCandLiftP_complete_corOn {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpecOn
      (fun (f : ℤ[X]) (l m : ℕ) (baseGens : List (Perm (Fin m))) (baseCap : ℕ) =>
        Case2Budget (f := f) (l := l) baseGens baseCap) O stage nf ops)
    (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (expC mMin : ℕ) (hexpC : expC ≤ 12)
    (hmMin : mMin ≤ cand.m)
    (hcard : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤ cand.m ^ expC) :
    ∃ gens, (polySliceCandLiftP ops stage nf expC mMin f a cand).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  have hdeg : 0 < f.natDegree := by
    have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  obtain ⟨st, hst⟩ := buildSliceTowerP_complete_of_prim hO hg hprim cand hle
  have hsp := buildSliceTowerP_sound hO hg hle hst
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  have h1 : 1 ≤ cand.m ^ expC := Nat.one_le_pow expC _ (by have := cand.hm; omega)
  obtain ⟨compGens, hcut, -⟩ := (sliceLandauCompP_complete hO (a := a) hsp c₀ h1).1 hcard
  have h2l : 2 ^ cand.l ≤ f.natDegree := cand_two_pow_l_le cand
  obtain ⟨topGens, htop, htop_eq⟩ := paTopGalP_complete_corOn hops hg hprim hle hsp.tower_spec h2l
  have htop_len : topGens.length ≤ f.natDegree ^ max expC 2 :=
    (hlen f a cand st.tower topGens htop).trans
      (Nat.pow_le_pow_right hdeg (le_max_right expC 2))
  have hcap : cand.m ^ expC ≤ f.natDegree ^ max expC 2 :=
    (Nat.pow_le_pow_left (cand_m_le_deg cand) expC).trans
      (Nat.pow_le_pow_right hdeg (le_max_left expC 2))
  have hhyp := polySlice_case2_hyp hg hprim hle hsp.tower_spec htop_eq hcard
  obtain ⟨outGens, hquot, hquot_eq⟩ := paQuotientLiftP_complete_corOn hops (fun _ => 1) topGens []
    (cand.m ^ expC) (max expC 2) hhyp (polySlice_case2Budget cand hexpC) ⟨h2l, hcap, htop_len, Nat.zero_le _⟩
  refine ⟨outGens, ?_, hquot_eq⟩
  unfold polySliceCandLiftP
  rw [dite_eq_left (by simp [hmMin]), Prog.run_bind, hst]
  dsimp only
  rw [Prog.run_bind, hcut]
  dsimp only
  rw [Prog.run_bind, htop]
  exact hquot

/-- Budget-guarded completeness of `polySliceLiftP` (D2). -/
theorem polySliceLiftP_complete_corOn {O : GOracle} (hO : Level0Spec O) (hFHS : FHSSpec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpecOn
      (fun (f : ℤ[X]) (l m : ℕ) (baseGens : List (Perm (Fin m))) (baseCap : ℕ) =>
        Case2Budget (f := f) (l := l) baseGens baseCap) O stage nf ops)
    (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (expC mMin : ℕ) (hexpC : expC ≤ 12)
    (hcand : ∃ cand ∈ (coarsenCartCandsP f a mMin).run O,
      mMin ≤ cand.m ∧
      Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤ cand.m ^ expC) :
    ∃ gens, (polySliceLiftP ops stage nf expC mMin f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  have hdeg : 0 < f.natDegree := by
    have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  obtain ⟨cand, hcand_mem, hmMin, hcard⟩ := hcand
  have hle := (coarsenCartCandsP_sound hO hFHS hg mMin hcand_mem).2.2.2.2
  obtain ⟨gens, hcand_run, -⟩ :=
    polySliceCandLiftP_complete_corOn hO hops hlen hg hprim hle expC mMin hexpC hmMin hcard
  obtain ⟨outGens, hout⟩ := firstSomeM_isSome hcand_mem hcand_run
  have hfull : (polySliceLiftP ops stage nf expC mMin f a).run O = some outGens := by
    unfold polySliceLiftP
    rw [dite_eq_left hdeg, Prog.run_bind]
    exact hout
  exact ⟨outGens, hfull, polySliceLiftP_sound_corOn hO hFHS hops hg hprim expC mMin hexpC hfull⟩

theorem size_le_slpMeasure {n : ℕ} (Q : SLP n) : Q.size ≤ slpMeasure Q := by
  unfold slpMeasure; omega

theorem slpSum_le_of_sliceTower_cost {Kst : ℕ} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (_hdeg : 0 < f.natDegree) {cand : CartProdCand f.natDegree}
    {st : SliceTowerData f.natDegree cand}
    (hc0 : bitLen st.tower.c₀ ≤ Kst * (inSize f a + 2) ^ Kst)
    (hc1 : bitLen st.tower.c₁ ≤ Kst * (inSize f a + 2) ^ Kst)
    (hnf : ∀ c : Fin cand.l, (st.tower.baseNF c).size + (st.tower.slicePoly c).size +
        approxListSize (st.tower.sliceApprox c) ≤ Kst * (inSize f a + 2) ^ Kst)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) :
    (∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size) +
        (∑ c : Fin cand.l, ∑ j : Fin cand.m,
          (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size) +
        (∑ c : Fin cand.l, (st.tower.baseNF c).size) ≤
      let X := inSize f a
      let B := Kst * (X + 2) ^ Kst
      X * (X * (X * (B + 7) + B + 12) + 5) + X * (X * (X * (B + 7) + 5)) + X * B := by
  set X := inSize f a
  set B := Kst * (X + 2) ^ Kst
  have hdegX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hmX : cand.m ≤ X := (cand_m_le_deg cand).trans hdegX
  have hlX : cand.l ≤ X :=
    (Nat.lt_two_pow_self.le.trans (cand_two_pow_l_le cand)).trans hdegX
  have hsum1 : ∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size ≤
      X * (X * (X * (B + 7) + B + 12) + 5) := by
    calc ∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size
        ≤ ∑ _c : Fin cand.l, (X * (X * (B + 7) + B + 12) + 5) := by
          refine Finset.sum_le_sum fun c _ => (size_le_slpMeasure _).trans ?_
          exact (slpMeasure_coordTopSLP_le cand st.tower.c₀ st.tower.c₁ c).trans (by
            refine Nat.add_le_add_right (Nat.mul_le_mul hmX ?_) 5
            refine Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hdegX
              (Nat.add_le_add_right hc0 7)) hc1) 12)
      _ = cand.l * (X * (X * (B + 7) + B + 12) + 5) := by simp
      _ ≤ X * (X * (X * (B + 7) + B + 12) + 5) := Nat.mul_le_mul_right _ hlX
  have hsum2 : ∑ c : Fin cand.l, ∑ j : Fin cand.m,
        (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size ≤
      X * (X * (X * (B + 7) + 5)) := by
    calc ∑ c : Fin cand.l, ∑ j : Fin cand.m,
          (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size
        ≤ ∑ _c : Fin cand.l, (X * (X * (B + 7) + 5)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          calc ∑ j : Fin cand.m, (coordFiberSLP cand st.tower.c₀ c ((coordAlign c).symm j)).size
              ≤ ∑ _j : Fin cand.m, (X * (B + 7) + 5) := by
                refine Finset.sum_le_sum fun j _ => (size_le_slpMeasure _).trans ?_
                exact (slpMeasure_coordFiberSLP_le cand st.tower.c₀ c ((coordAlign c).symm j)).trans
                  (Nat.add_le_add_right (Nat.mul_le_mul hdegX (Nat.add_le_add_right hc0 7)) 5)
            _ = cand.m * (X * (B + 7) + 5) := by simp
            _ ≤ X * (X * (B + 7) + 5) := Nat.mul_le_mul_right _ hmX
      _ = cand.l * (X * (X * (B + 7) + 5)) := by simp
      _ ≤ X * (X * (X * (B + 7) + 5)) := Nat.mul_le_mul_right _ hlX
  have hsum3 : ∑ c : Fin cand.l, (st.tower.baseNF c).size ≤ X * B := by
    calc ∑ c : Fin cand.l, (st.tower.baseNF c).size
        ≤ ∑ _c : Fin cand.l, B := Finset.sum_le_sum fun c _ => by have := hnf c; omega
      _ = cand.l * B := by simp
      _ ≤ X * B := Nat.mul_le_mul_right _ hlX
  exact Nat.add_le_add (Nat.add_le_add hsum1 hsum2) hsum3

theorem polySliceLiftP_cost_of_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCostSpec O stage nf ops) (expC mMin : ℕ) :
    ∃ K : ℕ, ∀ f a, (polySliceLiftP ops stage nf expC mMin f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kc, hKc⟩ := coarsenCartCandsP_cost hO hA
  obtain ⟨Kst, hKst⟩ := buildSliceTowerP_cost hO hA
  let Bst : ℕ → ℕ := fun X => Kst * (X + 2) ^ Kst
  have hBst : PolyB Bst := ⟨Kst, fun _ => le_rfl⟩
  obtain ⟨Kcut, hKcut⟩ := sliceLandauCompP_cost hO hA hBst (polyB_pow polyB_id expC)
  obtain ⟨Ktop, hKtop⟩ := paTopGalP_cost_of hops hBst
  let Bq : ℕ → ℕ := fun X =>
    X * (X * (X * (Bst X + 7) + Bst X + 12) + 5) + X * (X * (X * (Bst X + 7) + 5)) + X * Bst X
  have hBq : PolyB Bq :=
    polyB_add (polyB_add (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id
      (polyB_add (polyB_add (polyB_mul polyB_id (polyB_add hBst (polyB_const 7))) hBst)
        (polyB_const 12))) (polyB_const 5)))
      (polyB_mul polyB_id (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id
        (polyB_add hBst (polyB_const 7))) (polyB_const 5)))))
      (polyB_mul polyB_id hBst)
  obtain ⟨Kq, hKq⟩ := paQuotientLiftP_cost_of hops hBq (max expC 2)
  let Ucand : ℕ → ℕ := fun X =>
    Bst X + (Kcut * (X + 2) ^ Kcut + (Ktop * (X + 2) ^ Ktop + Kq * (X + 2) ^ Kq))
  have hUcand : PolyB Ucand :=
    polyB_add hBst (polyB_add ⟨Kcut, fun _ => le_rfl⟩
      (polyB_add ⟨Ktop, fun _ => le_rfl⟩ ⟨Kq, fun _ => le_rfl⟩))
  obtain ⟨Kcand, hKcand⟩ := hUcand
  let U : ℕ → ℕ := fun X =>
    Kc * (X + 2) ^ Kc + Kc * (X + 2) ^ Kc * (Kcand * (X + 2) ^ Kcand)
  have hU : PolyB U :=
    polyB_add ⟨Kc, fun _ => le_rfl⟩ (polyB_mul ⟨Kc, fun _ => le_rfl⟩ ⟨Kcand, fun _ => le_rfl⟩)
  obtain ⟨K, hK⟩ := hU
  refine ⟨K, fun f a => ?_⟩
  refine le_trans ?_ (hK (inSize f a))
  by_cases hdeg : 0 < f.natDegree
  · unfold polySliceLiftP
    rw [dite_eq_left hdeg, Prog.cost_bind]
    have hc_cost := (hKc f a mMin).1
    have hc_len := (hKc f a mMin).2
    refine Nat.add_le_add hc_cost ?_
    refine (CartProdCore.cost_firstSomeM_le O _ _ fun cand _ => ?_).trans
      (Nat.mul_le_mul_right _ hc_len)
    refine le_trans ?_ (hKcand (inSize f a))
    unfold polySliceCandLiftP
    by_cases hm : mMin ≤ cand.m
    · rw [dite_eq_left hm, Prog.cost_bind]
      refine Nat.add_le_add (hKst f a cand).1 ?_
      cases hst : (buildSliceTowerP f a cand).run O with
      | none => simp
      | some st =>
        dsimp only
        rw [Prog.cost_bind]
        have hst_bnd := (hKst f a cand).2 st hst
        have hdegX : f.natDegree ≤ inSize f a := (natDegree_le_polySize f).trans (by simp [inSize])
        have hmX : cand.m ≤ inSize f a := (cand_m_le_deg cand).trans hdegX
        have hc0_bnd := hst_bnd.1
        have hc1_bnd := hst_bnd.2.1
        have htop_sz := hst_bnd.2.2.1
        have hnf_sz := hst_bnd.2.2.2.1
        let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
        refine Nat.add_le_add (hKcut f a cand st c₀ (cand.m ^ expC) (hnf_sz c₀)
          (Nat.pow_le_pow_left hmX expC)) ?_
        cases hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ expC)).run O with
        | none => simp
        | some _ =>
          dsimp only
          rw [Prog.cost_bind]
          refine Nat.add_le_add (hKtop f a cand st.tower htop_sz) ?_
          cases htop : (paTopGalP ops stage nf f a cand st.tower).run O with
          | none => simp
          | some topGens =>
            dsimp only
            exact hKq f a cand st.tower (fun _ => 1) topGens [] (cand.m ^ expC)
              (slpSum_le_of_sliceTower_cost hdeg hc0_bnd hc1_bnd hnf_sz (fun _ => 1))
    · rw [dite_eq_right hm, Prog.cost_pure']; exact Nat.zero_le _
  · unfold polySliceLiftP
    rw [dite_eq_right hdeg, Prog.cost_pure']
    exact Nat.zero_le _

theorem polySliceLiftP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (expC mMin : ℕ) :
    ∃ K : ℕ, ∀ f a, (polySliceLiftP ops stage nf expC mMin f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  polySliceLiftP_cost_of_cost hO hA (paWreathLiftSpec_toCost hops) expC mMin

end PolySliceProofs

end GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
