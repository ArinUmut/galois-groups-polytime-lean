import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SingleExp
import GaloisGroups.E2E.Primitive.Spec

/-!
# Tier-0 Wreath-Lift Interface & Guarded PA Lift Wrappers (`SetupLift.lean`)

Provides the Wave-2 wreath-lift computational interface and guarded wrappers for
`PhaseB_PA_Classical`:
* `PAWreathLiftOps`: pure computable record wrapping `singleExpGalP`, `case2WreathLiftP`,
  and `c2TopGalP` without importing legacy monolithic lift modules.
* `PAWreathLiftSpec`: soundness, completeness, and polynomial/bounded-exponent cost
  specifications for `PAWreathLiftOps` against `GOracle`.
* `paTopGalP` (`_sound`, `_complete`, `_cost`): guarded top-quotient Galois computation on
  `td.topPoly` enforcing `2 ^ cand.l ≤ f.natDegree`.
* `paQuotientLiftP` (`_sound`, `_complete`, `_cost`): guarded Case-2 wreath-lift wrapper
  enforcing `2 ^ cand.l ≤ f.natDegree` and polynomial `baseCap`/generator-list bounds.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore

/-! ### 1. Pure computable Wave-2 interface `PAWreathLiftOps` -/

/-- Pure computable interface wrapping `singleExpGalP`, `case2WreathLiftP`, and `c2TopGalP`. -/
structure PAWreathLiftOps where
  singleExpGalP : RootStageProg → NFSubProg → (f : ℤ[X]) → List (ℚ × ℚ) → ℕ →
    GProg (Option (List (Perm (Fin f.natDegree))))
  case2WreathLiftP : RootStageProg → NFSubProg → (f : ℤ[X]) → List (ℚ × ℚ) →
    {l m : ℕ} → (Fin l → SLP f.natDegree) → (Fin l → Fin m → SLP f.natDegree) →
    (Fin l → NFData) → List (Perm (Fin l)) → List (Perm (Fin m)) → ℕ →
    GProg (Option (List (Wr m l)))
  c2TopGalP : RootStageProg → NFSubProg → (U : ℤ[X]) → List (ℚ × ℚ) → ℕ →
    GProg (Option (List (Perm (Fin U.natDegree))))

/-! ### 2. Computable aligned wreath homomorphism and guarded wrappers -/

/-- Monoid homomorphism `Wr cand.m cand.l →* Perm (Fin n)` along `coordAlign`. -/
def paAlignedWrHom {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) : Wr cand.m cand.l →* Perm (Fin n) :=
  (Equiv.permCongrHom
    (cand.coordVecEquiv.trans (Equiv.piCongrRight coordAlign)).symm).toMonoidHom.comp
    (vecHom cand.m cand.l)

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAlignedWrHom

/-- Guarded top-quotient Galois group computation on `td.topPoly`, enforcing `2 ^ cand.l ≤
f.natDegree` for uniform `PolyB (inSize f a)`. -/
def paTopGalP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (_a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) : GProg (Option (List (Perm (Fin cand.l)))) := do
  if 2 ^ cand.l ≤ f.natDegree then
    if hdeg : td.topPoly.natDegree = cand.l then
      match ← ops.singleExpGalP stage nf td.topPoly td.topApprox cand.l with
      | none => pure none
      | some gens => pure (some (gens.map fun σ => Equiv.permCongr (finCongr hdeg) σ))
    else pure none
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paTopGalP

/-- Guarded Case-2 wreath-lift wrapper enforcing `2 ^ cand.l ≤ f.natDegree` and
`baseCap, topGens.length, baseGens.length ≤ f.natDegree ^ capExp`. -/
def paQuotientLiftP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (td : CoordTowerData f.natDegree cand) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m)))
    (baseCap capExp : ℕ) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let N := f.natDegree; let capLim := N ^ capExp
  if 2 ^ cand.l ≤ N && baseCap ≤ capLim && topGens.length ≤ capLim && baseGens.length ≤ capLim then
    let topSLP : Fin cand.l → SLP N := fun c => coordTopSLP cand td.c₀ td.c₁ c
    let coordSLP : Fin cand.l → Fin cand.m → SLP N :=
      fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)
    match ← ops.case2WreathLiftP stage nf f a topSLP coordSLP td.baseNF topGens baseGens baseCap with
    | none => pure none
    | some wrGens => pure (some (wrGens.map fun w => paAlignedWrHom cand coordAlign w))
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paQuotientLiftP

/-! ### 3. Specification contract `PAWreathLiftSpec` -/

noncomputable section Proofs

open scoped Classical

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-- Wreath base subgroup `B^l ≤ Wr m l`. -/
def paWrBase {m l : ℕ} (B : Subgroup (Perm (Fin m))) : Subgroup (Wr m l) :=
  (baseGroup B l).comap (vecHom m l)

/-- Aligned coordinate component group of `G` at coordinate `c` under `coordAlign`. -/
def paAlignedCompGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n)))
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (c : Fin cand.l) :
    Subgroup (Perm (Fin cand.m)) :=
  (coordCompGroup cand G c).map (Equiv.permCongrHom (coordAlign c)).toMonoidHom

/-- Program-checkable budget of the Case-2 engine (decision D2): trivial base generators, a
nonempty cap, and the cap-lift product bounded by the twelfth power of the input degree. -/
def Case2Budget {f : ℤ[X]} {l m : ℕ} (baseGens : List (Perm (Fin m))) (baseCap : ℕ) : Prop :=
  baseGens = [] ∧ 1 ≤ baseCap ∧ baseCap ^ l ≤ (f.natDegree + 2) ^ 12

/-- Shared Case-2 lifting preconditions for `PAWreathLiftSpec`. -/
def PACase2LiftHyp {f : ℤ[X]} (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    {cand : CartProdCand f.natDegree} (td : CoordTowerData f.natDegree cand)
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m)))
    (baseCap : ℕ) : Prop :=
  GoodInput f a ℓ ∧ IsPrimitiveGal f ∧ GalLab f ℓ ≤ cand.wrToPerm.range ∧
  CoordTowerSpec ℓ td ∧
  genGroup topGens = ((GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)).map
    SemidirectProduct.rightHom ∧
  paWrBase (genGroup baseGens) ≤ (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign) ∧
  ∀ c : Fin cand.l,
    genGroup baseGens ≤ paAlignedCompGroup cand (GalLab f ℓ) coordAlign c ∧
    ((genGroup baseGens).subgroupOf (paAlignedCompGroup cand (GalLab f ℓ) coordAlign c)).Normal ∧
    Nat.card (paAlignedCompGroup cand (GalLab f ℓ) coordAlign c) ≤
      baseCap * Nat.card (genGroup baseGens)

/-- Specification for `PAWreathLiftOps` with respect to `(O, stage, nf)`. -/
structure PAWreathLiftSpec (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (ops : PAWreathLiftOps) : Prop where
  singleExp_sound :
    ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      ∀ gens, (ops.singleExpGalP stage nf g a_g r).run O = some gens → genGroup gens = GalLab g ℓ_g
  singleExp_complete :
    ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      ∃ gens, (ops.singleExpGalP stage nf g a_g r).run O = some gens ∧ genGroup gens = GalLab g ℓ_g
  singleExp_cost :
    ∃ K : ℕ, ∀ (g : ℤ[X]) (a_g : List (ℚ × ℚ)) (r : ℕ), r ≤ g.natDegree →
      (ops.singleExpGalP stage nf g a_g r).cost O ≤ K * (2 ^ r + inSize g a_g + 2) ^ K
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
  case2_cost :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (l m : ℕ)
      (topSLP : Fin l → SLP f.natDegree) (coordSLP : Fin l → Fin m → SLP f.natDegree)
      (baseNF : Fin l → NFData) (topGens : List (Perm (Fin l)))
      (baseGens : List (Perm (Fin m))) (baseCap : ℕ),
      (ops.case2WreathLiftP stage nf f a topSLP coordSLP baseNF topGens baseGens baseCap).cost O ≤
        K * (2 ^ l + baseCap + topGens.length + baseGens.length +
          (∑ c, (topSLP c).size) + (∑ c, ∑ j, (coordSLP c j).size) +
          (∑ c, (baseNF c).size) + inSize f a + 2) ^ K
  c2Top_sound :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∀ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens → genGroup gens = GalLab U ℓ_U
  c2Top_complete :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∃ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens ∧ genGroup gens = GalLab U ℓ_U
  c2Top_cost :
    ∃ K : ℕ, ∀ (U : ℤ[X]) (a_U : List (ℚ × ℚ)) (r : ℕ), r ≤ U.natDegree →
      (ops.c2TopGalP stage nf U a_U r).cost O ≤ K * (2 ^ r + inSize U a_U + 2) ^ K

/-- Restriction predicate `Q` on the Case-2 fields of `PAWreathLiftSpec` (decision D2). For
`Q = Case2Budget` the structure is proved from the budget-restricted `Case2WreathLiftCorrect`;
for `Q = fun _ _ _ _ _ => True` it is the unrestricted `PAWreathLiftSpec`. The `case2_cost`
field is guarded only here, matching the cost contract of `paQuotientLiftP`. -/
structure PAWreathLiftSpecOn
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
  singleExp_cost :
    ∃ K : ℕ, ∀ (g : ℤ[X]) (a_g : List (ℚ × ℚ)) (r : ℕ), r ≤ g.natDegree →
      (ops.singleExpGalP stage nf g a_g r).cost O ≤ K * (2 ^ r + inSize g a_g + 2) ^ K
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
  case2_cost :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (l m : ℕ)
      (topSLP : Fin l → SLP f.natDegree) (coordSLP : Fin l → Fin m → SLP f.natDegree)
      (baseNF : Fin l → NFData) (topGens : List (Perm (Fin l)))
      (baseGens : List (Perm (Fin m))) (baseCap : ℕ),
      Q f l m baseGens baseCap →
      (ops.case2WreathLiftP stage nf f a topSLP coordSLP baseNF topGens baseGens baseCap).cost O ≤
        K * (2 ^ l + baseCap + topGens.length + baseGens.length +
          (∑ c, (topSLP c).size) + (∑ c, ∑ j, (coordSLP c j).size) +
          (∑ c, (baseNF c).size) + inSize f a + 2) ^ K
  c2Top_sound :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∀ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens → genGroup gens = GalLab U ℓ_U
  c2Top_complete :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∃ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens ∧ genGroup gens = GalLab U ℓ_U
  c2Top_cost :
    ∃ K : ℕ, ∀ (U : ℤ[X]) (a_U : List (ℚ × ℚ)) (r : ℕ), r ≤ U.natDegree →
      (ops.c2TopGalP stage nf U a_U r).cost O ≤ K * (2 ^ r + inSize U a_U + 2) ^ K

/-- An unrestricted `PAWreathLiftSpec` restricts to any predicate `Q`. -/
theorem PAWreathLiftSpec.toOn {Q : (f : ℤ[X]) → (l m : ℕ) → List (Perm (Fin m)) → ℕ → Prop}
    {O : GOracle} {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (h : PAWreathLiftSpec O stage nf ops) : PAWreathLiftSpecOn Q O stage nf ops where
  singleExp_sound := h.singleExp_sound
  singleExp_complete := h.singleExp_complete
  singleExp_cost := h.singleExp_cost
  case2_sound := fun coordAlign topGens baseGens baseCap hhyp _ =>
    h.case2_sound coordAlign topGens baseGens baseCap hhyp
  case2_complete := fun coordAlign topGens baseGens baseCap hhyp _ =>
    h.case2_complete coordAlign topGens baseGens baseCap hhyp
  case2_cost := by
    obtain ⟨K, hK⟩ := h.case2_cost
    exact ⟨K, fun f a l m topSLP coordSLP baseNF topGens baseGens baseCap _ =>
      hK f a l m topSLP coordSLP baseNF topGens baseGens baseCap⟩
  c2Top_sound := h.c2Top_sound
  c2Top_complete := h.c2Top_complete
  c2Top_cost := h.c2Top_cost

/-! ### 4. Algebraic bridge lemmas for `paAlignedWrHom` and `td.topPoly` -/

theorem paAlignedWrHom_injective {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) :
    Function.Injective (paAlignedWrHom cand coordAlign) := by
  unfold paAlignedWrHom
  exact ((Equiv.permCongrHom _).injective).comp (vecHom_injective (by have := cand.hm; omega))

private lemma paAlignedWrHom_coord {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (w : Wr cand.m cand.l) (u : Fin n) (i : Fin cand.l) :
    cand.coordVecEquiv (paAlignedWrHom cand coordAlign w u) i =
      (coordAlign i).symm ((w.left i) (coordAlign (w.right⁻¹ i) (cand.coordVecEquiv u (w.right⁻¹ i)))) := by
  change cand.coordVecEquiv ((cand.coordVecEquiv.trans (Equiv.piCongrRight coordAlign)).symm
    (vecHom cand.m cand.l w ((cand.coordVecEquiv.trans (Equiv.piCongrRight coordAlign)) u))) i = _
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]; rfl

theorem paAlignedWrHom_one_eq_wrToPerm {n : ℕ} (cand : CartProdCand n) :
    paAlignedWrHom cand 1 = cand.wrToPerm := by
  refine MonoidHom.ext fun w => Equiv.ext fun u => cand.coordVecEquiv.injective ?_
  funext i; rw [paAlignedWrHom_coord]; exact (cand.coord_wrToPerm w u i).symm

theorem paAlignedWrHom_range {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) :
    (paAlignedWrHom cand coordAlign).range = cand.wrToPerm.range := by
  rw [← paAlignedWrHom_one_eq_wrToPerm cand]
  ext g; simp only [MonoidHom.mem_range]; constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨fun c => (coordAlign c).symm * w.left c * coordAlign (w.right⁻¹ c), w.right⟩, ?_⟩
    refine Equiv.ext fun u => cand.coordVecEquiv.injective (funext fun i => ?_)
    rw [paAlignedWrHom_coord, paAlignedWrHom_coord]; simp [Perm.mul_apply]; rfl
  · rintro ⟨w, rfl⟩
    refine ⟨⟨fun c => coordAlign c * w.left c * (coordAlign (w.right⁻¹ c))⁻¹, w.right⟩, ?_⟩
    refine Equiv.ext fun u => cand.coordVecEquiv.injective (funext fun i => ?_)
    rw [paAlignedWrHom_coord, paAlignedWrHom_coord]; simp only [Pi.one_apply, Perm.mul_apply]
    have h1 : ∀ (π : Perm (Fin cand.m)) y, π⁻¹ (π y) = y := fun π y => show (π⁻¹ * π) y = (1 : Perm (Fin cand.m)) y by rw [inv_mul_cancel]
    change (coordAlign i)⁻¹ (coordAlign i (w.left i ((coordAlign (w.right⁻¹ i))⁻¹ (coordAlign (w.right⁻¹ i) _)))) = _
    rw [h1, h1]; rfl

theorem pa_top_pretransitive_of_prim {f : ℤ[X]} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree}
    (hprim : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) :
    MulAction.IsPretransitive
      (((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom) (Fin cand.l) := by
  let e := cand.coordVecEquiv
  let G' := (GalLab f ℓ).map (Equiv.permCongrHom e).toMonoidHom
  have hG'_prim : IsPreprimitive G' (Fin cand.l → Fin cand.m) := by
    let φ : GalLab f ℓ ≃* G' :=
      Subgroup.equivMapOfInjective (GalLab f ℓ) (Equiv.permCongrHom e).toMonoidHom
        (Equiv.permCongrHom e).injective
    let ff : Fin f.natDegree →ₑ[φ] (Fin cand.l → Fin cand.m) := ⟨e, fun g x => by
      change e (g.1 x) = (Equiv.permCongr e g.1) (e x); simp [Equiv.permCongr_apply]⟩
    exact (MulAction.isPreprimitive_congr φ.surjective (f := ff) e.bijective).1 hprim
  haveI : Nontrivial (Fin cand.m) :=
    Fintype.one_lt_card_iff_nontrivial.1 (by rw [Fintype.card_fin]; have := cand.hm; omega)
  have hvec : ∀ (w : Wr cand.m cand.l) z k,
      Equiv.permCongrHom e (cand.wrToPerm w) z (w.right k) = w.left (w.right k) (z k) := fun w z k => by
    change cand.coord (cand.wrToPerm w (e.symm z)) (w.right k) = _
    rw [cand.coord_wrToPerm, show w.right⁻¹ (w.right k) = k from Equiv.symm_apply_apply w.right k]
    have h2 : cand.coord (e.symm z) = z := cand.coord_coordInv z
    rw [h2]
  have hG'_wr : ∀ g ∈ G', ∃ τ : Perm (Fin cand.l), ∃ σ : Fin cand.l → Perm (Fin cand.m),
      ∀ z k, g z (τ k) = σ k (z k) := by
    rintro _ ⟨g, hg, rfl⟩; obtain ⟨w, rfl⟩ := hle hg
    exact ⟨w.right, fun k => w.left (w.right k), fun z k => hvec w z k⟩
  have htr := top_transitive_of_isPreprimitive (G := G') hG'_wr
  refine ⟨fun i j => ?_⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, τ, σ, hf, hτ⟩ := htr i j; obtain ⟨w, rfl⟩ := hle hg
  have hwr : w.right = τ := by
    by_contra hne
    have hex : ∃ k, w.right k ≠ τ k := by by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    obtain ⟨k, hk⟩ := hex; have hm2 : 2 ≤ cand.m := cand.hm
    let z₁ : Fin cand.l → Fin cand.m := fun _ => ⟨0, by omega⟩
    let z₂ : Fin cand.l → Fin cand.m := Function.update z₁ k ⟨1, by omega⟩
    have hz : z₁ (w.right⁻¹ (τ k)) = z₂ (w.right⁻¹ (τ k)) := by
      simp only [z₂]; rw [Function.update_of_ne]
      intro hinv; apply hk
      have happ : w.right (w.right⁻¹ (τ k)) = τ k := Equiv.apply_symm_apply w.right (τ k)
      rw [hinv] at happ; exact happ
    have heq1 : σ k (z₁ k) = σ k (z₂ k) := calc
      σ k (z₁ k) = Equiv.permCongrHom e (cand.wrToPerm w) z₁ (τ k) := (hf z₁ k).symm
      _ = w.left (τ k) (z₁ (w.right⁻¹ (τ k))) := by simpa using hvec w z₁ (w.right⁻¹ (τ k))
      _ = w.left (τ k) (z₂ (w.right⁻¹ (τ k))) := by rw [hz]
      _ = Equiv.permCongrHom e (cand.wrToPerm w) z₂ (τ k) := by simpa using (hvec w z₂ (w.right⁻¹ (τ k))).symm
      _ = σ k (z₂ k) := hf z₂ k
    have hz1 : z₁ k = ⟨0, by omega⟩ := rfl
    have hz2 : z₂ k = ⟨1, by omega⟩ := Function.update_self _ _ _
    rw [hz1, hz2] at heq1
    have h01 := congrArg Fin.val ((σ k).injective heq1)
    norm_num at h01
  exact ⟨⟨SemidirectProduct.rightHom w, ⟨w, hg, rfl⟩⟩, by change w.right i = j; rw [hwr]; exact hτ⟩

/-- Pretransitivity of `GalLab g` on `Fin g.natDegree` forces irreducibility of monic `g : ℤ[X]`. -/
theorem irreducible_of_monic_sep_pretransitive {g : ℤ[X]} (hmon : g.Monic)
    {ℓ_g : Labelling g} (hdeg : 0 < g.natDegree)
    (htr : MulAction.IsPretransitive (GalLab g ℓ_g) (Fin g.natDegree)) : Irreducible g := by
  have hgQ_mon : (fQ g).Monic := by simpa [fQ] using hmon.map (Int.castRingHom ℚ)
  let sl := splittingFieldLabel (fQ g) ℂ ℓ_g; let s₀ : (fQ g).SplittingField := sl ⟨0, hdeg⟩
  have hs₀_aeval : Polynomial.aeval s₀ (fQ g) = 0 := (mem_rootSet_of_ne hgQ_mon.ne_zero).1 (sl ⟨0, hdeg⟩).2
  have hint : IsIntegral ℚ s₀ := ⟨fQ g, hgQ_mon, hs₀_aeval⟩
  let q := minpoly ℚ s₀
  have hq_dvd : q ∣ fQ g := minpoly.dvd ℚ s₀ hs₀_aeval; have hq_irr : Irreducible q := minpoly.irreducible hint
  have hall_roots : ∀ i : Fin g.natDegree, aeval (sl i : (fQ g).SplittingField) q = 0 := fun i => by
    obtain ⟨σ, hσ⟩ := htr.exists_smul_eq ⟨0, hdeg⟩ i; obtain ⟨τ, hτ⟩ := σ.2
    have hi : galPerm (fQ g) ℂ ℓ_g τ ⟨0, hdeg⟩ = i := hτ.symm ▸ hσ
    have hsl : (sl i : (fQ g).SplittingField) = τ s₀ := by rw [← hi]; exact splittingFieldLabel_galPerm (fQ g) ℂ ℓ_g τ ⟨0, hdeg⟩
    rw [hsl]; change Polynomial.aeval (τ.toAlgHom s₀) q = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hq_nz : q.map (algebraMap ℚ (fQ g).SplittingField) ≠ 0 := Polynomial.map_ne_zero hq_irr.ne_zero
  have hdeg_le : g.natDegree ≤ q.natDegree := by
    let emb : Fin g.natDegree → (fQ g).SplittingField := fun i => sl i
    have hinj : Function.Injective emb := fun a b h => sl.injective (Subtype.ext h)
    have hsub : (Finset.univ.image emb : Finset (fQ g).SplittingField) ⊆
        (q.map (algebraMap ℚ (fQ g).SplittingField)).roots.toFinset := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_nz, Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hall_roots i
    calc g.natDegree = (Finset.univ : Finset (Fin g.natDegree)).card := (Finset.card_fin _).symm
      _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (q.map (algebraMap ℚ (fQ g).SplittingField)).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (q.map (algebraMap ℚ (fQ g).SplittingField)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (q.map (algebraMap ℚ (fQ g).SplittingField)).natDegree := Polynomial.card_roots' _
      _ ≤ q.natDegree := Polynomial.natDegree_map_le
  have hdeg_eq : q.natDegree = (fQ g).natDegree := le_antisymm (Polynomial.natDegree_le_of_dvd hq_dvd hgQ_mon.ne_zero)
    (by simpa [fQ, hmon.natDegree_map] using hdeg_le)
  have hq_eq : q = fQ g := Polynomial.eq_of_monic_of_associated (minpoly.monic hint) hgQ_mon
    (associated_of_dvd_of_natDegree_le hq_dvd hgQ_mon.ne_zero (le_of_eq hdeg_eq.symm))
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).2
    (by change Irreducible (fQ g); rw [← hq_eq]; exact hq_irr)

theorem irreducible_topPoly_of_prim {f : ℤ[X]} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (_hm : f.Monic) (hprim : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (htd : CoordTowerSpec ℓ td) :
    Irreducible td.topPoly := by
  have htr_top := pa_top_pretransitive_of_prim hprim hle
  rw [← htd.topGal] at htr_top
  let eCongr := finCongr (natDegree_of_prod htd.topPoly_prod)
  have htr_gal : MulAction.IsPretransitive
      (GalLab td.topPoly (labelOfProd htd.eta_inj htd.topPoly_prod)) (Fin td.topPoly.natDegree) :=
    ⟨fun i j => by
      obtain ⟨⟨τ, hτ⟩, hτij⟩ := htr_top.exists_smul_eq (eCongr i) (eCongr j)
      obtain ⟨σ, hσ, hστ⟩ := hτ
      have h1 : Equiv.permCongr eCongr σ (eCongr i) = eCongr j := by
        change ((Equiv.permCongrHom eCongr).toMonoidHom σ) (eCongr i) = eCongr j; rw [hστ]; exact hτij
      exact ⟨⟨σ, hσ⟩, eCongr.injective (by simpa [Equiv.permCongr_apply] using h1)⟩⟩
  exact irreducible_of_monic_sep_pretransitive htd.topPoly_monic
    (by rw [htd.topPoly_deg]; have := cand.hl; omega) htr_gal

/-! ### 5. Soundness, completeness, and polynomial cost of `paTopGalP` and `paQuotientLiftP` -/

theorem paTopGalP_sound {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td) (hm : f.Monic) (hprim : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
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

theorem paTopGalP_complete {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops)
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

theorem paTopGalP_cost {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops) {B_td : ℕ → ℕ} (hB_td : PolyB B_td) :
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

private lemma paAlignedWrHom_lift_genGroup {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {cand : CartProdCand n} (hle : G ≤ cand.wrToPerm.range)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (wrGens : List (Wr cand.m cand.l))
    (hwr : Subgroup.closure {w | w ∈ wrGens} = G.comap (paAlignedWrHom cand coordAlign)) :
    genGroup (wrGens.map fun w => paAlignedWrHom cand coordAlign w) = G := by
  have hmap : genGroup (wrGens.map fun w => paAlignedWrHom cand coordAlign w) =
      (Subgroup.closure {w | w ∈ wrGens}).map (paAlignedWrHom cand coordAlign) := by
    unfold genGroup; rw [MonoidHom.map_closure]; congr 1; ext g; simp
  have hle_al : G ≤ (paAlignedWrHom cand coordAlign).range := by rw [paAlignedWrHom_range]; exact hle
  rw [hmap, hwr, Subgroup.map_comap_eq, inf_of_le_right hle_al]

theorem paQuotientLiftP_sound {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops)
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
      rw [← hout]; exact paAlignedWrHom_lift_genGroup hhyp.2.2.1 coordAlign wrGens
        (hops.case2_sound coordAlign topGens baseGens baseCap hhyp wrGens hsub)
  · simp at hrun

theorem paQuotientLiftP_complete {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops)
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
    paAlignedWrHom_lift_genGroup hhyp.2.2.1 coordAlign wrGens hwr⟩

theorem paQuotientLiftP_cost {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops) {B_td : ℕ → ℕ} (hB_td : PolyB B_td) (capExp : ℕ) :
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

/-- Cost contract of the guarded wrapper `paQuotientLiftP` under the D2 budget. This is the only
place where the budget guard enters a cost statement; the wrapper program itself is unchanged. -/
theorem paQuotientLiftP_costOn {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpecOn
      (fun (f : ℤ[X]) (l m : ℕ) (baseGens : List (Perm (Fin m))) (baseCap : ℕ) =>
        Case2Budget (f := f) (l := l) baseGens baseCap) O stage nf ops)
    {B_td : ℕ → ℕ} (hB_td : PolyB B_td) (capExp : ℕ) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand)
      (coordAlign : Fin cand.l → Perm (Fin cand.m)) (topGens : List (Perm (Fin cand.l)))
      (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
      Case2Budget (f := f) (l := cand.l) baseGens baseCap →
      (∑ c : Fin cand.l, (coordTopSLP cand td.c₀ td.c₁ c).size) +
      (∑ c : Fin cand.l, ∑ j : Fin cand.m, (coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)).size) +
      (∑ c : Fin cand.l, (td.baseNF c).size) ≤ B_td (inSize f a) →
      (paQuotientLiftP ops stage nf f a cand td coordAlign topGens baseGens baseCap capExp).cost O ≤
        K * (inSize f a + 2) ^ K := by
  obtain ⟨Kw, hKw⟩ := hops.case2_cost; obtain ⟨Kb, hKb⟩ := hB_td
  let G : ℕ → ℕ := fun X => Kw * (X + 3 * X ^ capExp + Kb * (X + 2) ^ Kb + X + 2) ^ Kw + 1
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a cand td coordAlign topGens baseGens baseCap hbudget htd_sz =>
    le_trans ?_ (hK (inSize f a))⟩
  unfold paQuotientLiftP; dsimp only; split_ifs with hguard
  · rw [Prog.cost_bind]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    have hdeg_le : f.natDegree ≤ inSize f a := by have := natDegree_le_polySize f; unfold inSize; omega
    have hlim_le := Nat.pow_le_pow_left hdeg_le capExp; have hsz := htd_sz.trans (hKb (inSize f a))
    have hc := hKw f a cand.l cand.m (fun c => coordTopSLP cand td.c₀ td.c₁ c)
      (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)) td.baseNF topGens baseGens baseCap
      hbudget
    have hbase : 2 ^ cand.l + baseCap + topGens.length + baseGens.length +
        (∑ c, (coordTopSLP cand td.c₀ td.c₁ c).size) + (∑ c, ∑ j, (coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)).size) +
        (∑ c, (td.baseNF c).size) + inSize f a + 2 ≤ inSize f a + 3 * (inSize f a) ^ capExp + Kb * (inSize f a + 2) ^ Kb + inSize f a + 2 := by
      have := hguard.1.1.1.trans hdeg_le; have := hguard.1.1.2.trans hlim_le; have := hguard.1.2.trans hlim_le; have := hguard.2.trans hlim_le; omega
    have htail : ∀ opt : Option (List (Wr cand.m cand.l)), Prog.cost O (match opt with
        | none => (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
        | some wrGens => pure (some (wrGens.map fun w => paAlignedWrHom cand coordAlign w))) ≤ 1 := fun opt => by cases opt <;> simp [Prog.cost_pure']
    exact (Nat.add_le_add (hc.trans (Nat.mul_le_mul_left Kw (Nat.pow_le_pow_left hbase Kw))) (htail _)).trans (by dsimp only [G]; omega)
  · simp [Prog.cost_pure', G]

end Proofs

/-! ### 6. Concrete `PAWreathLiftOps` instance, unconditional bounds, and `PAWreathLiftSpec` -/

/-- Concrete computable `PAWreathLiftOps` instance backed by `WreathLift.SingleExp`. -/
def paWreathLiftOps : PAWreathLiftOps where
  singleExpGalP := GaloisGroups.E2E.Primitive.singleExpGalP
  case2WreathLiftP := GaloisGroups.E2E.Primitive.case2WreathLiftP
  c2TopGalP := GaloisGroups.E2E.Primitive.c2TopGalP

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paWreathLiftOps

noncomputable section ConcreteProofs

/-- Explicit open obligation (`AGENTS.md §13`) for imprimitive inputs `(g, a_g, ℓ_g)` with
`g.natDegree = r` and `4 ^ r < Nat.card (GalLab g ℓ_g)` in `singleExpGalP` (and `c2TopGalP`).
Primitive inputs (`singleExpGalP_prim_spec`) and small groups `Nat.card (GalLab g ℓ_g) ≤ 4 ^ r`
(`singleExpGalP_small_spec`) are proved unconditionally. -/
def SingleExpImpLargeSpec (O : GOracle) (stage : RootStageProg) (nf : NFSubProg) : Prop :=
  ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g},
    GoodInput g a_g ℓ_g → ¬ IsPrimitiveGal g → 4 ^ g.natDegree < Nat.card (GalLab g ℓ_g) →
    (∀ gens, (singleExpGalP stage nf g a_g g.natDegree).run O = some gens →
      genGroup gens = GalLab g ℓ_g) ∧
    (∃ gens, (singleExpGalP stage nf g a_g g.natDegree).run O = some gens ∧
      genGroup gens = GalLab g ℓ_g)

/-- Unrestricted open obligation for `case2WreathLiftP`: soundness and completeness under
`PACase2LiftHyp` for arbitrary base generators. It is the historical statement and is retained for
the callers whose `baseGens` may be nonempty (milestone M1b). -/
def Case2WreathLiftCorrectFull (O : GOracle) (stage : RootStageProg) (nf : NFSubProg) : Prop :=
  ∀ {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
    PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap →
    (∀ wrGens : List (Wr cand.m cand.l),
      (case2WreathLiftP stage nf f a
        (fun c => coordTopSLP cand td.c₀ td.c₁ c)
        (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j))
        td.baseNF topGens baseGens baseCap).run O = some wrGens →
      Subgroup.closure {w | w ∈ wrGens} = (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)) ∧
    (∃ wrGens : List (Wr cand.m cand.l),
      (case2WreathLiftP stage nf f a
        (fun c => coordTopSLP cand td.c₀ td.c₁ c)
        (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j))
        td.baseNF topGens baseGens baseCap).run O = some wrGens ∧
      Subgroup.closure {w | w ∈ wrGens} = (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign))

/-- Budget-restricted open obligation for `case2WreathLiftP` (decision D2): soundness and
completeness under `PACase2LiftHyp` hold only when `Case2Budget baseGens baseCap` holds. The
conclusions are unchanged; the prices are bounded in the twelfth power of the input degree. -/
def Case2WreathLiftCorrect (O : GOracle) (stage : RootStageProg) (nf : NFSubProg) : Prop :=
  ∀ {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (topGens : List (Perm (Fin cand.l))) (baseGens : List (Perm (Fin cand.m))) (baseCap : ℕ),
    PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap →
    Case2Budget (f := f) (l := cand.l) baseGens baseCap →
    (∀ wrGens : List (Wr cand.m cand.l),
      (case2WreathLiftP stage nf f a
        (fun c => coordTopSLP cand td.c₀ td.c₁ c)
        (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j))
        td.baseNF topGens baseGens baseCap).run O = some wrGens →
      Subgroup.closure {w | w ∈ wrGens} = (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)) ∧
    (∃ wrGens : List (Wr cand.m cand.l),
      (case2WreathLiftP stage nf f a
        (fun c => coordTopSLP cand td.c₀ td.c₁ c)
        (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j))
        td.baseNF topGens baseGens baseCap).run O = some wrGens ∧
      Subgroup.closure {w | w ∈ wrGens} = (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign))

/-- Unconditional generator-length bound `≤ g.natDegree ^ 2` for `paWreathLiftOps.singleExpGalP`. -/
theorem paWreathLiftOps_singleExp_len_le (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (g : ℤ[X]) (a_g : List (ℚ × ℚ)) (r : ℕ) {gens : List (Perm (Fin g.natDegree))}
    (hrun : (paWreathLiftOps.singleExpGalP stage nf g a_g r).run O = some gens) :
    gens.length ≤ g.natDegree ^ 2 :=
  GaloisGroups.E2E.Primitive.singleExpGalP_len_le O stage nf g a_g r hrun

/-- Unconditional generator-length bound `≤ f.natDegree ^ 2` for `paTopGalP paWreathLiftOps`,
directly matching `PATopGalLenBound O stage nf paWreathLiftOps 2`. -/
theorem paWreathLiftOps_paTopGalP_len_le (O : GOracle) (stage : RootStageProg) (nf : NFSubProg) :
    ∀ f a (cand : CartProdCand f.natDegree) (td : CoordTowerData f.natDegree cand) topGens,
      (paTopGalP paWreathLiftOps stage nf f a cand td).run O = some topGens →
      topGens.length ≤ f.natDegree ^ 2 := by
  intro f a cand td topGens hrun
  unfold paTopGalP at hrun
  split_ifs at hrun with hguard hdeg
  · simp only [Prog.run_bind] at hrun
    cases hsub : (paWreathLiftOps.singleExpGalP stage nf td.topPoly td.topApprox cand.l).run O with
    | none => rw [hsub] at hrun; cases hrun
    | some gens =>
      rw [hsub] at hrun
      have htg : gens.map (fun σ => Equiv.permCongr (finCongr hdeg) σ) = topGens :=
        Option.some.inj (by simpa [Prog.run_pure'] using hrun)
      subst htg
      rw [List.length_map]
      have hlen := paWreathLiftOps_singleExp_len_le O stage nf td.topPoly td.topApprox cand.l hsub
      have hl_le : cand.l ≤ f.natDegree := Nat.lt_two_pow_self.le.trans hguard
      calc gens.length ≤ td.topPoly.natDegree ^ 2 := hlen
        _ = cand.l ^ 2 := by rw [hdeg]
        _ ≤ f.natDegree ^ 2 := Nat.pow_le_pow_left hl_le 2
  all_goals simp at hrun

/-- Unconditional primitive soundness & completeness of `paWreathLiftOps.singleExpGalP`. -/
theorem paWreathLiftOps_prim_spec {O : GOracle} (hO : Level0Spec O) (hlit : PrimitiveLiterature)
    (stage : RootStageProg) (nf : NFSubProg) {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g}
    {r : ℕ} (hg : GoodInput g a_g ℓ_g) (hprim : IsPrimitiveGal g) (hdeg : g.natDegree = r) :
    ∃ gens, (paWreathLiftOps.singleExpGalP stage nf g a_g r).run O = some gens ∧
      genGroup gens = GalLab g ℓ_g :=
  singleExpGalP_prim_spec hO stage hlit nf hg hprim (le_of_eq hdeg)

/-- Unconditional small-group (`|Gal(g)| ≤ 4 ^ deg g`) soundness & completeness of
`paWreathLiftOps.singleExpGalP` (both primitive and imprimitive inputs). -/
theorem paWreathLiftOps_small_spec {O : GOracle} (hO : Level0Spec O)
    (stage : RootStageProg) (nf : NFSubProg) {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g}
    {r : ℕ} (hg : GoodInput g a_g ℓ_g) (hdeg : g.natDegree = r)
    (hcard : Nat.card (GalLab g ℓ_g) ≤ 4 ^ g.natDegree) :
    ∃ gens, (paWreathLiftOps.singleExpGalP stage nf g a_g r).run O = some gens ∧
      genGroup gens = GalLab g ℓ_g :=
  singleExpGalP_small_spec hO stage nf hg (le_of_eq hdeg) hcard

/-- Instantiation of the unrestricted `PAWreathLiftSpec` for `paWreathLiftOps`, discharging all
runtime bounds, primitive inputs, and small-group (`|G| ≤ 4 ^ r`) inputs unconditionally, and
recording `SingleExpImpLargeSpec` and `Case2WreathLiftCorrectFull` as explicit hypotheses. -/
theorem paWreathLiftOps_spec {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) {stage : RootStageProg} {nf : NFSubProg} (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf) :
    PAWreathLiftSpec O stage nf paWreathLiftOps := by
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
      singleExp_cost := singleExpGalP_cost_pa hO hA stage hnf
      case2_sound := fun coordAlign topGens baseGens baseCap hhyp =>
        (hcase2 coordAlign topGens baseGens baseCap hhyp).1
      case2_complete := fun coordAlign topGens baseGens baseCap hhyp =>
        (hcase2 coordAlign topGens baseGens baseCap hhyp).2
      case2_cost := case2WreathLiftP_cost hO hA stage nf
      c2Top_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      c2Top_complete := fun hg hdeg => (hsingle_all hg hdeg).2
      c2Top_cost := c2TopGalP_cost_pa hO hA stage hnf }

/-- Instantiation of the budget-restricted spec `PAWreathLiftSpecOn Case2Budget` for
`paWreathLiftOps` from the D2 statement `Case2WreathLiftCorrect`. The cost field is guarded by the
budget and is discharged from the unconditional `case2WreathLiftP_cost`. -/
theorem paWreathLiftOps_specOn {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hlit : PrimitiveLiterature) {stage : RootStageProg} {nf : NFSubProg} (hnf : CitedNFSubAlg nf)
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrect O stage nf) :
    PAWreathLiftSpecOn (fun (f : ℤ[X]) (l m : ℕ) (baseGens : List (Perm (Fin m))) (baseCap : ℕ) =>
      Case2Budget (f := f) (l := l) baseGens baseCap) O stage nf paWreathLiftOps := by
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
  refine
    { singleExp_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      singleExp_complete := fun hg hdeg => (hsingle_all hg hdeg).2
      singleExp_cost := singleExpGalP_cost_pa hO hA stage hnf
      case2_sound := fun coordAlign topGens baseGens baseCap hhyp hQ =>
        (hcase2 coordAlign topGens baseGens baseCap hhyp hQ).1
      case2_complete := fun coordAlign topGens baseGens baseCap hhyp hQ =>
        (hcase2 coordAlign topGens baseGens baseCap hhyp hQ).2
      case2_cost := ?_
      c2Top_sound := fun hg hdeg => (hsingle_all hg hdeg).1
      c2Top_complete := fun hg hdeg => (hsingle_all hg hdeg).2
      c2Top_cost := c2TopGalP_cost_pa hO hA stage hnf }
  obtain ⟨K, hK⟩ := case2WreathLiftP_cost hO hA stage nf
  exact ⟨K, fun f a l m topSLP coordSLP baseNF topGens baseGens baseCap _ =>
    hK f a l m topSLP coordSLP baseNF topGens baseGens baseCap⟩

end ConcreteProofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
