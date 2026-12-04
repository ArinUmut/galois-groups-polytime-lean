import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Core.LabRes
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.PolyTools

/-!
# Maximal subfield-chain tower setup: computable builders and core lemmas

This module provides the computable tower-layer builders for `Full_B_Algorithm.md` §1.1,
constructing fresh direct-from-`α` block coordinate SLPs (`blockProdSLP`) with zero height
compounding across layers of the Landau–Miller maximal subfield chain `ℚ = K_0 ⋖ … ⋖ K_t = ℚ(α)`:

1. `clearDenomNat`, `clearDenomInt`, `hornerIntE`, `hornerIntSLP`: denominator clearing and
   Horner SLP evaluation for rational subfield generators `γ_i ∈ ℚ[X]`.
2. `chainBlocksStepP`: exact certified root-block partitioning of `Fin f.natDegree` using
   `Core.resK`, `Core.resPrec`, `Core.labApproxP`, `Core.resVals`, and `Core.distSqP`.
3. `blockProdE`, `blockProdSLP`, `findBlockPolyP`: fresh direct-from-`α` block coordinates
   `θ^{(i)}_b = ∏_{x ∈ B_b} (c_i - α_x)` (`1 ≤ c_i ≤ r_i^2 n + 1`) and labelled defining
   polynomials `(g_i, a_i)` via `Core.labResP`.
4. `mkLayerNFsP`, `buildTowerNodeP`, `buildTowerStepP`, `buildTowerP`: valid base-field
   presentations `F_c : NFData`, block refinement bijections `Fin r × Fin m ≃ Fin (r * m)`,
   and relative minimal polynomials `h_c ∈ F_c[X]` via `SymPolyNF.symPolyNFP`.
5. Core algebraic, precision, separation, and polynomial-cost lemmas for each building block.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Tower data structures and computable builders -/

section TowerDefs

/-- Computable presentation of `ℚ` (`μ = X`, `θ = 0`, `radius = 0`). -/
def towerRatNF : NFData := ⟨intPoly [0, 1], (0, 0), 0⟩

/-- One level `i` (`0 ≤ i ≤ t`) of the maximal subfield tower `ℚ = K_0 ⋖ … ⋖ K_t = ℚ(α)`. -/
structure TowerNode (n : ℕ) where
  deg : ℕ
  blocks : List (List (Fin n))
  hLen : blocks.length = deg
  sepC : ℤ
  rootSLPs : Fin deg → SLP n
  poly : ℤ[X]
  approx : List (ℚ × ℚ)
  nfBase : Fin deg → NFData

/-- One primitive step `i → i + 1` of the tower (`r = r_i`, `m = r_{i+1} / r_i ≥ 2`). -/
structure TowerStep (n : ℕ) where
  baseDeg : ℕ
  fiberDeg : ℕ
  topDeg : ℕ
  hm : 2 ≤ fiberDeg
  hmul : baseDeg * fiberDeg = topDeg
  children : Fin baseDeg → Fin fiberDeg → Fin topDeg
  parent : Fin topDeg → Fin baseDeg × Fin fiberDeg
  baseNF : Fin baseDeg → NFData
  relPoly : Fin baseDeg → NFPoly
  relApprox : Fin baseDeg → List (ℚ × ℚ)
  baseSLPs : Fin baseDeg → SLP n
  topSLPs : Fin topDeg → SLP n
  basePoly : ℤ[X]
  baseApprox : List (ℚ × ℚ)
  topPoly : ℤ[X]
  topApprox : List (ℚ × ℚ)

/-- Full maximal subfield tower constructed from `ask (.subfieldChain f)`. -/
structure TowerData (n : ℕ) where
  nodes : List (TowerNode n)
  steps : List (TowerStep n)

/-- Product of denominators of a rational coefficient list. -/
def clearDenomNat (cs : List ℚ) : ℕ :=
  (cs.map Rat.den).prod

/-- Scale a rational coefficient list by `clearDenomNat cs` to an integer coefficient list. -/
def clearDenomInt (cs : List ℚ) : List ℤ :=
  let D := clearDenomNat cs
  cs.map fun q => q.num * ((D / q.den : ℕ) : ℤ)

/-- Horner `SExpr` evaluating `intPoly zs` at variable `j : Fin n`. -/
def hornerIntE (n : ℕ) : List ℤ → Fin n → SExpr n
  | [], _ => .const 0
  | c :: cs, j => .add (.const c) (.mul (.var j) (hornerIntE n cs j))

/-- Horner `SLP` evaluating `intPoly zs` at variable `j : Fin n`. -/
def hornerIntSLP (n : ℕ) (zs : List ℤ) (j : Fin n) : SLP n :=
  (hornerIntE n zs j).toSLP

/-- Fresh direct-from-`α` block product expression `∏_{x ∈ B} (c - X_x)`. -/
def blockProdE (n : ℕ) (c : ℤ) (B : List (Fin n)) : SExpr n :=
  SExpr.prodE (B.map fun x => SExpr.sub (.const c) (.var x))

/-- Fresh direct-from-`α` block product straight-line program `∏_{x ∈ B} (c - X_x)`. -/
def blockProdSLP (n : ℕ) (c : ℤ) (B : List (Fin n)) : SLP n :=
  (blockProdE n c B).toSLP

/-- Radius exponent isolating each root of `g` from all other roots via `Core.rootSep`. -/
def towerRootRadius (g : ℤ[X]) : ℕ :=
  (polySize g + 1) * g.natDegree ^ 2 + 1

/-- Partition `Fin f.natDegree` into equivalence classes of roots having equal value under the
rational polynomial `γ_i`, certified using `Core.resK`, `Core.resPrec`, and `Core.labApproxP`.

Uncharged local steps:
* clearing denominators and building `hornerIntSLP` (`O(n · listSize γ_i)`, charged by `stepsLinP`);
* evaluating `Core.resVals` (`O(∑ size E_j)`, charged by `stepsLinP`);
* grouping canonical representatives (`O(n^2)`, charged by `stepsLinP`);
* `Core.labApproxP`, `Core.powQP`, `Core.distSqP`, `Core.qleP` are charged by their queries. -/
def chainBlocksStepP (f : ℤ[X]) (a : List (ℚ × ℚ)) (γ_i : List ℚ) :
    GProg (List (List (Fin f.natDegree))) := do
  let n := f.natDegree
  let zs := clearDenomInt γ_i
  stepsLinP (n * (γ_i.length + listSize γ_i + 1) + 1)
  let E : Fin n → SLP n := fun j => hornerIntSLP n zs j
  let K := Core.resK f n E
  let P := Core.resPrec f n E
  let c ← Core.labApproxP f a P
  stepsLinP (((List.ofFn E).map SLP.size).sum + 1)
  let vals := Core.resVals f n E c
  let θ ← Core.powQP (1 / 4) (K + 1)
  let adjRows ← (List.finRange n).mapM fun i =>
    (List.finRange n).mapM fun j => do
      let d ← Core.distSqP (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))
      let le ← Core.qleP θ d
      pure (!le)
  stepsLinP (n * n + 1)
  let isEq : Fin n → Fin n → Bool := fun i j =>
    (adjRows.getD i.1 []).getD j.1 false
  let reps := (List.finRange n).filter fun i =>
    (List.finRange n).all fun j => !(decide (j.1 < i.1) && isEq i j)
  let blocks := reps.map fun r => (List.finRange n).filter fun x => isEq r x
  pure blocks

/-- Find the smallest separating integer `1 ≤ c ≤ r^2 n + 1` for a block partition `blocks` of
length `r` (`1 < r < n`) and return `(c, g, a_g)` via `Core.labResP`.

Uncharged local steps: building candidate list `[1, …, r^2 n + 1]` and `blockProdSLP` instances
(`O(r · n)` per candidate, charged by `stepsLinP`); `Core.labResP` is charged by its queries. -/
def findBlockPolyP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (blocks : List (List (Fin f.natDegree))) :
    GProg (Option (ℤ × ℤ[X] × List (ℚ × ℚ))) :=
  let n := f.natDegree
  let r := blocks.length
  let cands : List ℤ := (List.range (r ^ 2 * n + 1)).map fun k => ((k + 1 : ℕ) : ℤ)
  firstSomeM (fun c => do
    stepsLinP (r * (n + 1) + 1)
    let E : Fin r → SLP n := fun b => blockProdSLP n c blocks[b]
    let res ← Core.labResP f a r E
    pure (res.map fun hb => (c, hb.1, hb.2))) cands

/-- Build valid `NFData` presentations for all `r` roots of `(g, a_g)`.

Uncharged local steps: indexing `c_app.getD i (0, 0)` and `towerRootRadius g` (`O(r)`, charged by
`stepsLinP`); `Core.labApproxP` is charged by its queries. -/
def mkLayerNFsP (g : ℤ[X]) (a_g : List (ℚ × ℚ)) (r : ℕ) :
    GProg (Fin r → NFData) := do
  if r ≤ 1 then
    pure (fun _ => towerRatNF)
  else do
    let c_app ← Core.labApproxP g a_g (Core.sepPrec g)
    stepsLinP (r + 1)
    let rad := towerRootRadius g
    pure (fun i => ⟨g, c_app.getD i.1 (0, 0), rad⟩)

/-- Build a single `TowerNode` from a validated block partition `blocks` of `Fin f.natDegree`.

Uncharged local steps: those of `findBlockPolyP` and `mkLayerNFsP`. -/
def buildTowerNodeP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (blocks : List (List (Fin f.natDegree))) :
    GProg (Option (TowerNode f.natDegree)) := do
  let n := f.natDegree
  let r := blocks.length
  if r = 0 then
    pure none
  else if r = 1 then
    let nfs : Fin r → NFData := fun _ => towerRatNF
    pure (some ⟨r, blocks, rfl, 0, fun _ => ⟨[.const 0]⟩, intPoly [0, 1], [(0, 0)], nfs⟩)
  else if hEq : r = n then
    let nfs ← mkLayerNFsP f a r
    let rootSLPs : Fin r → SLP n := fun i => ⟨[.var (finCongr hEq i)]⟩
    pure (some ⟨r, blocks, rfl, 0, rootSLPs, f, a, nfs⟩)
  else do
    let ores ← findBlockPolyP f a blocks
    match ores with
    | none => pure none
    | some (c, g, a_g) => do
      let nfs ← mkLayerNFsP g a_g r
      let rootSLPs : Fin r → SLP n := fun b => blockProdSLP n c blocks[b]
      pure (some ⟨r, blocks, rfl, c, rootSLPs, g, a_g, nfs⟩)

/-- Build the refinement coordinates `(children, parent)` between two consecutive `TowerNode`s,
verifying uniform branching `m = top.deg / base.deg ≥ 2` and bijection property. -/
def buildRefinementCoords {n : ℕ} (hn : 0 < n) (base top : TowerNode n) :
    Option (Σ' (m : ℕ) (_ : 2 ≤ m) (_ : base.deg * m = top.deg),
      (Fin base.deg → Fin m → Fin top.deg) × (Fin top.deg → Fin base.deg × Fin m)) :=
  if hBase : base.deg = 0 then none
  else
    let m := top.deg / base.deg
    if hm : 2 ≤ m then
      if hmul : base.deg * m = top.deg then
        let chLists : Fin base.deg → List (Fin top.deg) := fun c =>
          (List.finRange top.deg).filter fun k =>
            let rep := (top.blocks[finCongr top.hLen.symm k]).headD ⟨0, hn⟩
            decide (rep ∈ base.blocks[finCongr base.hLen.symm c])
        if hLens : ∀ c : Fin base.deg, (chLists c).length = m then
          let children : Fin base.deg → Fin m → Fin top.deg := fun c x =>
            (chLists c)[x.1]'(by rw [hLens c]; exact x.isLt)
          let parent : Fin top.deg → Fin base.deg × Fin m := fun k =>
            match (List.finRange base.deg).find? fun c => decide (k ∈ chLists c) with
            | none => (⟨0, Nat.pos_of_ne_zero hBase⟩, ⟨0, by omega⟩)
            | some c =>
              match (List.finRange m).find? fun x => decide (children c x = k) with
              | none => (c, ⟨0, by omega⟩)
              | some x => (c, x)
          if hBij : (∀ c x, parent (children c x) = (c, x)) ∧
              (∀ k, children (parent k).1 (parent k).2 = k) then
            some ⟨m, hm, hmul, children, parent⟩
          else none
        else none
      else none
    else none

/-- Build a single `TowerStep` connecting consecutive nodes `base` and `top`, interpolating
relative minimal polynomials `h_c ∈ F_c[X]` for all `c : Fin base.deg` via `SymPolyNF.symPolyNFP`.

Uncharged local steps:
* `buildRefinementCoords` (`O(top.deg · n)`, charged by `stepsLinP`);
* building rotated `conjPairs` and `relApprox` lists (`O(base.deg^2 · m)`, charged by `stepsLinP`);
* `SymPolyNF.symPolyNFP` is charged by its queries. -/
def buildTowerStepP (f : ℤ[X]) (a : List (ℚ × ℚ)) (hn : 0 < f.natDegree)
    (base top : TowerNode f.natDegree) : GProg (Option (TowerStep f.natDegree)) := do
  stepsLinP ((base.deg + top.deg + 1) * (f.natDegree + 1) + 1)
  match buildRefinementCoords hn base top with
  | none => pure none
  | some ⟨m, hm, hmul, children, parent⟩ => do
    let r := base.deg
    stepsLinP (r * r * (m + 1) + 1)
    let relList ← (List.finRange r).mapM fun c => do
      let others := (List.finRange r).filter fun c' => decide (c' ≠ c)
      let mkPair : Fin r → SLP f.natDegree × List (SLP f.natDegree) := fun c' =>
        (base.rootSLPs c', (List.finRange m).map fun x => top.rootSLPs (children c' x))
      let conjPairs := mkPair c :: others.map mkPair
      symPolyNFP f a (base.nfBase c) conjPairs
    let relPoly : Fin r → NFPoly := fun c => relList.getD c.1 []
    let relApprox : Fin r → List (ℚ × ℚ) := fun c =>
      (List.finRange m).map fun x => top.approx.getD (children c x).1 (0, 0)
    pure (some
      { baseDeg := r
        fiberDeg := m
        topDeg := top.deg
        hm := hm
        hmul := hmul
        children := children
        parent := parent
        baseNF := base.nfBase
        relPoly := relPoly
        relApprox := relApprox
        baseSLPs := base.rootSLPs
        topSLPs := top.rootSLPs
        basePoly := base.poly
        baseApprox := base.approx
        topPoly := top.poly
        topApprox := top.approx })

/-- Build consecutive `TowerStep`s along a list of `TowerNode`s.

Uncharged local steps: those of `buildTowerStepP`. -/
def buildStepsAlongP (f : ℤ[X]) (a : List (ℚ × ℚ)) (hn : 0 < f.natDegree) :
    List (TowerNode f.natDegree) → GProg (Option (List (TowerStep f.natDegree)))
  | [] => pure (some [])
  | [_] => pure (some [])
  | n₁ :: n₂ :: rest => do
    let os ← buildTowerStepP f a hn n₁ n₂
    match os with
    | none => pure none
    | some st => do
      let orest ← buildStepsAlongP f a hn (n₂ :: rest)
      pure (orest.map fun sts => st :: sts)

/-- Build the full maximal subfield tower from `ask (.subfieldChain f)` with fresh direct-from-`α`
coordinate SLPs and relative minimal polynomials `h_c ∈ F_c[X]`.

Uncharged local steps: `List.mapM` traversal over the chain (length `≤ f.natDegree + 1` on valid
inputs, bounded via `AnsSizeBound` in general) and those of `chainBlocksStepP`, `buildTowerNodeP`,
and `buildStepsAlongP`. -/
def buildTowerP (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (TowerData f.natDegree)) := do
  if hn : 0 < f.natDegree then
    let γ ← ask (.subfieldChain f)
    if γ.isEmpty then
      pure none
    else do
      let blockLists ← γ.mapM fun γ_i => chainBlocksStepP f a γ_i
      let nodeOpts ← blockLists.mapM fun bs => buildTowerNodeP f a bs
      match nodeOpts.mapM id with
      | none => pure none
      | some nodes => do
        let stepsOpt ← buildStepsAlongP f a hn nodes
        pure (stepsOpt.map fun steps => ⟨nodes, steps⟩)
  else
    pure none

end TowerDefs

/-! ## 2. Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.towerRatNF is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.towerRatNF

/-- info: GaloisGroups.E2E.Primitive.clearDenomInt is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.clearDenomInt

/-- info: GaloisGroups.E2E.Primitive.hornerIntSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.hornerIntSLP

/-- info: GaloisGroups.E2E.Primitive.blockProdSLP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.blockProdSLP

/-- info: GaloisGroups.E2E.Primitive.chainBlocksStepP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.chainBlocksStepP

/-- info: GaloisGroups.E2E.Primitive.findBlockPolyP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findBlockPolyP

/-- info: GaloisGroups.E2E.Primitive.mkLayerNFsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.mkLayerNFsP

/-- info: GaloisGroups.E2E.Primitive.buildTowerNodeP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.buildTowerNodeP

/-- info: GaloisGroups.E2E.Primitive.buildRefinementCoords is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.buildRefinementCoords

/-- info: GaloisGroups.E2E.Primitive.buildTowerStepP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.buildTowerStepP

/-- info: GaloisGroups.E2E.Primitive.buildTowerP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.buildTowerP

end ComputabilityChecks

/-! ## 3. Core algebraic, precision, and separation lemmas -/

section CoreLemmas

theorem towerRatNF_eq : towerRatNF = NFData.rat := by
  simp only [towerRatNF, NFData.rat]
  congr 1
  ext k
  rw [coeff_intPoly]
  rcases k with _ | _ | k <;> simp [Polynomial.coeff_X]

theorem nfData_rat_valid : NFData.rat.Valid := by
  refine ⟨Polynomial.monic_X, Polynomial.irreducible_X, 0, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [NFData.rat]
      rw [mem_rootSet_of_ne (fQ_ne_zero Polynomial.monic_X.ne_zero)]
      simp [fQ]
    · simp [NFData.rat, toC_zero]
  · intro θ hθ
    have h0 := (mem_rootSet_of_ne (fQ_ne_zero Polynomial.monic_X.ne_zero)).1 hθ.1
    simpa [fQ] using h0

theorem nfData_rat_gen : NFData.rat.gen = 0 := by
  have hv := nfData_rat_valid
  exact hv.2.2.unique (NFData.rat.gen_mem_nearRoots hv)
    ⟨(mem_rootSet_of_ne (fQ_ne_zero Polynomial.monic_X.ne_zero)).2 (by simp [fQ]),
     by simp [NFData.rat, toC_zero]⟩

theorem clearDenomNat_pos (cs : List ℚ) : 0 < clearDenomNat cs := by
  unfold clearDenomNat
  apply List.prod_pos
  intro d hd
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hd
  exact q.den_pos

theorem dvd_clearDenomNat {cs : List ℚ} {q : ℚ} (hq : q ∈ cs) : q.den ∣ clearDenomNat cs :=
  List.dvd_prod (List.mem_map.2 ⟨q, hq, rfl⟩)

theorem clearDenomNat_le_two_pow (cs : List ℚ) : clearDenomNat cs ≤ 2 ^ listSize cs := by
  have h1 : ∀ l : List ℚ, (l.map Rat.den).prod ≤ 2 ^ (l.map ratSize).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
      have hq : q.den ≤ 2 ^ ratSize q := by
        exact_mod_cast den_le_two_pow_ratSize q
      exact Nat.mul_le_mul hq ih
  exact (h1 cs).trans (Nat.pow_le_pow_right (by norm_num) (by unfold listSize; omega))

theorem bitLen_clearDenomInt_le {cs : List ℚ} {z : ℤ} (hz : z ∈ clearDenomInt cs) :
    bitLen z ≤ 2 * listSize cs + 2 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
  have hqsz : ratSize q ≤ listSize cs := by
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := ratSize) hq)
    unfold listSize; omega
  have hnum : bitLen q.num ≤ listSize cs := by
    unfold ratSize at hqsz; omega
  have hdiv : clearDenomNat cs / q.den ≤ 2 ^ listSize cs :=
    (Nat.div_le_self _ _).trans (clearDenomNat_le_two_pow cs)
  have hdiv_bl : bitLen ((clearDenomNat cs / q.den : ℕ) : ℤ) ≤ listSize cs + 2 := by
    unfold bitLen
    rw [Int.natAbs_natCast]
    have hlt : clearDenomNat cs / q.den < 2 ^ (listSize cs + 1) :=
      lt_of_le_of_lt hdiv (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    have hsz : Nat.size (clearDenomNat cs / q.den) ≤ listSize cs + 1 := Nat.size_le.2 hlt
    omega
  have hmul := bitLen_mul_le q.num ((clearDenomNat cs / q.den : ℕ) : ℤ)
  omega

private theorem aeval_intPoly_scale_aux (D : ℕ) (x : ℂ) :
    ∀ (l : List ℚ), (∀ q ∈ l, q.den ∣ D) →
      aeval x (intPoly (l.map fun q => q.num * ((D / q.den : ℕ) : ℤ))) =
        (D : ℂ) * aeval x (listToPoly l)
  | [], _ => by
    have h0 : intPoly [] = 0 := by ext k; simp [coeff_intPoly]
    simp [h0, listToPoly]
  | q :: l, hdvd => by
    have hq_dvd : q.den ∣ D := hdvd q List.mem_cons_self
    have ih := aeval_intPoly_scale_aux D x l fun r hr => hdvd r (List.mem_cons_of_mem _ hr)
    have hcons : ∀ (c : ℤ) (zs : List ℤ),
        aeval x (intPoly (c :: zs)) = (c : ℂ) + x * aeval x (intPoly zs) := by
      intro c zs
      have hm := map_intPoly_cons c zs
      have hev := congrArg (fun p : ℂ[X] => p.eval x) hm
      simpa [aeval_def, eval₂_eq_eval_map] using hev
    rw [List.map_cons, hcons, ih, listToPoly, map_add, map_mul, aeval_C, aeval_X]
    have hq_eq : ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℂ) = (D : ℂ) * (q : ℂ) := by
      have hmulD : q.den * (D / q.den) = D := Nat.mul_div_cancel' hq_dvd
      have hqrat : (q.num : ℚ) * (D / q.den : ℕ) = (D : ℚ) * q := by
        have hden := Rat.mul_den_eq_num q
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        have hmulQ : (q.den : ℚ) * (D / q.den : ℕ) = (D : ℚ) := by exact_mod_cast hmulD
        calc (q.num : ℚ) * (D / q.den : ℕ)
            = (q * q.den) * (D / q.den : ℕ) := by rw [hden]
          _ = q * ((q.den : ℚ) * (D / q.den : ℕ)) := by ring
          _ = q * (D : ℚ) := by rw [hmulQ]
          _ = (D : ℚ) * q := by ring
      have hC := congrArg (algebraMap ℚ ℂ) hqrat
      rw [Int.cast_mul, Int.cast_natCast]
      simpa only [map_mul, map_intCast, map_natCast, eq_ratCast] using hC
    rw [hq_eq]
    change (D : ℂ) * (q : ℂ) + x * ((D : ℂ) * aeval x (listToPoly l)) =
      (D : ℂ) * ((q : ℂ) + x * aeval x (listToPoly l))
    ring

theorem aeval_intPoly_clearDenomInt (cs : List ℚ) (x : ℂ) :
    aeval x (intPoly (clearDenomInt cs)) = (clearDenomNat cs : ℂ) * aeval x (listToPoly cs) :=
  aeval_intPoly_scale_aux (clearDenomNat cs) x cs fun _ hq => dvd_clearDenomNat hq

theorem eval_hornerIntE {n : ℕ} (zs : List ℤ) (j : Fin n) (x : Fin n → ℂ) :
    (hornerIntE n zs j).eval x = aeval (x j) (intPoly zs) := by
  induction zs with
  | nil =>
    have h0 : intPoly [] = 0 := by ext k; simp [coeff_intPoly]
    simp [hornerIntE, SExpr.eval, h0]
  | cons c zs ih =>
    have hm := map_intPoly_cons c zs
    have hev := congrArg (fun p : ℂ[X] => p.eval (x j)) hm
    simp only [hornerIntE, SExpr.eval, ih]
    simpa [aeval_def, eval₂_eq_eval_map] using hev.symm

theorem slpVal_hornerIntSLP {f : ℤ[X]} (ℓ : Labelling f) (zs : List ℤ) (j : Fin f.natDegree) :
    slpVal ℓ (hornerIntSLP f.natDegree zs j) = aeval (ℓ j : ℂ) (intPoly zs) := by
  unfold slpVal hornerIntSLP
  rw [SExpr.eval_toSLP, eval_hornerIntE]

theorem slpVal_relabel_hornerIntSLP {f : ℤ[X]} (ℓ : Labelling f) (zs : List ℤ)
    (j : Fin f.natDegree) (π : Perm (Fin f.natDegree)) :
    slpVal ℓ ((hornerIntSLP f.natDegree zs j).relabel π) =
      slpVal ℓ (hornerIntSLP f.natDegree zs (π j)) := by
  change ((hornerIntSLP f.natDegree zs j).relabel π).eval (fun i => (ℓ i : ℂ)) =
    (hornerIntSLP f.natDegree zs (π j)).eval (fun i => (ℓ i : ℂ))
  rw [eval_relabel_eq]
  unfold hornerIntSLP
  rw [SExpr.eval_toSLP, SExpr.eval_toSLP, eval_hornerIntE, eval_hornerIntE]

theorem slpMeasure_hornerIntSLP_le {n : ℕ} (zs : List ℤ) (j : Fin n) :
    slpMeasure (hornerIntSLP n zs j) ≤ 6 * zs.length + (zs.map bitLen).sum + 4 := by
  have hnodes : ∀ l : List ℤ, (hornerIntE n l j).nodes ≤ 4 * l.length + 1 := by
    intro l
    induction l with
    | nil => simp [hornerIntE, SExpr.nodes]
    | cons _ l ih => simp only [hornerIntE, SExpr.nodes, List.length_cons]; omega
  have hcbits : ∀ l : List ℤ, (hornerIntE n l j).cbits ≤ (l.map bitLen).sum + 2 := by
    intro l
    induction l with
    | nil => simp [hornerIntE, SExpr.cbits, bitLen]
    | cons c l ih => simp only [hornerIntE, SExpr.cbits, List.map_cons, List.sum_cons]; omega
  have htdeg : ∀ l : List ℤ, (hornerIntE n l j).tdeg ≤ 2 * l.length + 1 := by
    intro l
    induction l with
    | nil => simp [hornerIntE, SExpr.tdeg]
    | cons _ l ih => simp only [hornerIntE, SExpr.tdeg, List.length_cons]; omega
  unfold slpMeasure hornerIntSLP
  rw [SExpr.size_toSLP]
  have h1 := hnodes zs
  have h2 := hcbits zs
  have h3 := (SExpr.deg_toSLP_le (hornerIntE n zs j)).trans (htdeg zs)
  omega

theorem slpMeasure_hornerIntSLP_clearDenom_le {n : ℕ} (γ_i : List ℚ) (j : Fin n) :
    slpMeasure (hornerIntSLP n (clearDenomInt γ_i) j) ≤ 4 * (listSize γ_i + 2) ^ 2 := by
  have hlen : (clearDenomInt γ_i).length ≤ listSize γ_i := by
    simp only [clearDenomInt, List.length_map]
    have haux : ∀ l : List ℚ, l.length ≤ (l.map ratSize).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q l ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h3 := three_le_ratSize q
        omega
    have := haux γ_i
    unfold listSize; omega
  have hsum : ((clearDenomInt γ_i).map bitLen).sum ≤ listSize γ_i * (2 * listSize γ_i + 2) := by
    have h1 := List.sum_le_length_nsmul ((clearDenomInt γ_i).map bitLen) (2 * listSize γ_i + 2)
      fun b hb => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
        exact bitLen_clearDenomInt_le hz
    rw [List.length_map, smul_eq_mul] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hlen)
  have hbase := slpMeasure_hornerIntSLP_le (clearDenomInt γ_i) j
  nlinarith

theorem slpVal_blockProdSLP {f : ℤ[X]} (ℓ : Labelling f) (c : ℤ) (B : List (Fin f.natDegree)) :
    slpVal ℓ (blockProdSLP f.natDegree c B) = (B.map fun x => (c : ℂ) - (ℓ x : ℂ)).prod := by
  unfold slpVal blockProdSLP blockProdE
  rw [SExpr.eval_toSLP, SExpr.eval_prodE, List.map_map]
  rfl

theorem slpVal_relabel_blockProdSLP {f : ℤ[X]} (ℓ : Labelling f) (c : ℤ)
    (B : List (Fin f.natDegree)) (π : Perm (Fin f.natDegree)) :
    slpVal ℓ ((blockProdSLP f.natDegree c B).relabel π) =
      slpVal ℓ (blockProdSLP f.natDegree c (B.map π)) := by
  change ((blockProdSLP f.natDegree c B).relabel π).eval (fun i => (ℓ i : ℂ)) =
    (blockProdSLP f.natDegree c (B.map π)).eval (fun i => (ℓ i : ℂ))
  rw [eval_relabel_eq]
  unfold blockProdSLP blockProdE
  rw [SExpr.eval_toSLP, SExpr.eval_toSLP, SExpr.eval_prodE, SExpr.eval_prodE,
    List.map_map, List.map_map, List.map_map]
  rfl

theorem slpVal_blockProdSLP_perm_eq {f : ℤ[X]} (ℓ : Labelling f) (c : ℤ)
    {B₁ B₂ : List (Fin f.natDegree)} (h1 : B₁.Nodup) (h2 : B₂.Nodup)
    (heqv : ∀ x, x ∈ B₁ ↔ x ∈ B₂) :
    slpVal ℓ (blockProdSLP f.natDegree c B₁) = slpVal ℓ (blockProdSLP f.natDegree c B₂) := by
  rw [slpVal_blockProdSLP, slpVal_blockProdSLP]
  exact ((List.perm_ext_iff_of_nodup h1 h2).2 heqv |>.map _).prod_eq

theorem slpMeasure_blockProdSLP_le {n : ℕ} (c : ℤ) (B : List (Fin n)) :
    slpMeasure (blockProdSLP n c B) ≤ B.length * (bitLen c + 7) + 4 := by
  unfold slpMeasure blockProdSLP blockProdE
  rw [SExpr.size_toSLP, SExpr.nodes_prodE, SExpr.cbits_prodE]
  have hn := SExpr.sum_map_le (B.map fun x => SExpr.sub (.const c) (.var x))
    (fun (y : SExpr n) => y.nodes + 1) 4 fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      simp [SExpr.nodes]
  have hc := SExpr.sum_map_le (B.map fun x => SExpr.sub (.const c) (.var x))
    SExpr.cbits (bitLen c) fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      simp [SExpr.cbits]
  have hd : ((SExpr.prodE (B.map fun x => SExpr.sub (.const c) (.var x))).toSLP).deg ≤
      B.length * 2 + 1 := by
    refine (SExpr.deg_toSLP_le _).trans ?_
    rw [SExpr.tdeg_prodE]
    have ht := SExpr.sum_map_le (B.map fun x => SExpr.sub (.const c) (.var x))
      SExpr.tdeg 2 fun y hy => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        simp [SExpr.tdeg]
    rw [List.length_map] at ht
    omega
  rw [List.length_map] at hn hc
  calc (List.map (fun (y : SExpr n) => y.nodes + 1) _).sum + 1 +
        ((List.map SExpr.cbits _).sum + 2) + _
      ≤ B.length * 4 + 1 + (B.length * bitLen c + 2) + (B.length * 2 + 1) := by omega
    _ ≤ B.length * (bitLen c + 7) + 4 := by nlinarith

/-- Existence of a small separating integer `1 ≤ c ≤ r^2 n + 1` for pairwise disjoint nonempty
`Nodup` blocks of `Fin f.natDegree`. -/
theorem blockProd_sep_exists {f : ℤ[X]} (ℓ : Labelling f)
    (blocks : List (List (Fin f.natDegree)))
    (hne : ∀ B ∈ blocks, B ≠ [])
    (hnd : ∀ B ∈ blocks, B.Nodup)
    (hdisj : ∀ i j : Fin blocks.length, i ≠ j → ∀ x, x ∈ blocks[i] → x ∈ blocks[j] → False) :
    ∃ c ∈ (List.range (blocks.length ^ 2 * f.natDegree + 1)).map fun k => ((k + 1 : ℕ) : ℤ),
      Function.Injective fun i : Fin blocks.length =>
        slpVal ℓ (blockProdSLP f.natDegree c blocks[i]) := by
  classical
  let Pblock : List (Fin f.natDegree) → ℂ[X] := fun B =>
    (B.map fun x => X - C (ℓ x : ℂ)).prod
  have hP_eval : ∀ (B : List (Fin f.natDegree)) (z : ℂ),
      (Pblock B).eval z = (B.map fun x => z - (ℓ x : ℂ)).prod := by
    intro B z
    induction B with
    | nil => simp [Pblock]
    | cons x B ih => simp [Pblock, ih]
  have hP_deg : ∀ B ∈ blocks, (Pblock B).natDegree ≤ f.natDegree := by
    intro B hB
    have hdeg_le : ∀ L : List (Fin f.natDegree), (Pblock L).natDegree ≤ L.length := by
      intro L
      induction L with
      | nil => simp [Pblock]
      | cons x L ih =>
        change ((X - C (ℓ x : ℂ)) * Pblock L).natDegree ≤ L.length + 1
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_sub_C, Nat.add_comm 1 _]
        exact Nat.add_le_add_right ih 1
    have hlen : B.length ≤ f.natDegree := by
      have hc : B.toFinset.card ≤ Fintype.card (Fin f.natDegree) := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup (hnd B hB), Fintype.card_fin] at hc
      exact hc
    exact (hdeg_le B).trans hlen
  let idxPairs := (List.finRange blocks.length).flatMap fun i =>
    ((List.finRange blocks.length).filter fun j => decide (i ≠ j)).map fun j => (i, j)
  let polyDiff : Fin blocks.length × Fin blocks.length → ℂ[X] := fun ij =>
    Pblock blocks[ij.1] - Pblock blocks[ij.2]
  have hne0 : ∀ ij ∈ idxPairs, polyDiff ij ≠ 0 := by
    intro ij hij h0
    simp only [idxPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hij
    rcases hij with ⟨i, j, hij, rfl⟩
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil blocks[i] (hne _ (List.getElem_mem _))
    have hev := congrArg (fun q : ℂ[X] => q.eval (ℓ x₀ : ℂ)) h0
    simp only [polyDiff, eval_sub, eval_zero, hP_eval] at hev
    have h1 : (blocks[i].map fun x => (ℓ x₀ : ℂ) - (ℓ x : ℂ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨x₀, hx₀, sub_self _⟩)
    rw [h1, zero_sub, neg_eq_zero, List.prod_eq_zero_iff, List.mem_map] at hev
    obtain ⟨x, hx, hxeq⟩ := hev
    have hx_eq : x₀ = x := ℓ.injective (Subtype.ext (sub_eq_zero.1 hxeq))
    subst hx_eq
    exact hdisj i j hij x₀ hx₀ hx
  let bad : Finset ℂ := idxPairs.toFinset.biUnion fun ij => (polyDiff ij).roots.toFinset
  have hbad_card : bad.card ≤ blocks.length ^ 2 * f.natDegree := by
    calc bad.card
        ≤ ∑ ij ∈ idxPairs.toFinset, ((polyDiff ij).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ ij ∈ idxPairs.toFinset, f.natDegree := Finset.sum_le_sum fun ij _ => by
          have hdeg : (polyDiff ij).natDegree ≤ f.natDegree :=
            (natDegree_sub_le _ _).trans (max_le (hP_deg _ (List.getElem_mem _))
              (hP_deg _ (List.getElem_mem _)))
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
      _ = idxPairs.toFinset.card * f.natDegree := by simp
      _ ≤ idxPairs.length * f.natDegree := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
      _ ≤ (blocks.length * blocks.length) * f.natDegree := by
          refine Nat.mul_le_mul_right _ ?_
          have hlen : ∀ l : List (Fin blocks.length),
              (l.flatMap fun i => ((List.finRange blocks.length).filter fun j =>
                decide (i ≠ j)).map fun j => (i, j)).length ≤ l.length * blocks.length := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
                Nat.succ_mul]
              have hle : ((List.finRange blocks.length).filter fun j =>
                  decide (x ≠ j)).length ≤ blocks.length :=
                (List.length_filter_le _ _).trans (by simp)
              omega
          have hfin := hlen (List.finRange blocks.length)
          simp only [List.length_finRange] at hfin
          exact hfin
      _ = blocks.length ^ 2 * f.natDegree := by ring
  let cands := (List.range (blocks.length ^ 2 * f.natDegree + 1)).map fun k => ((k + 1 : ℕ) : ℤ)
  let candsC : Finset ℂ := (cands.map fun c : ℤ => (c : ℂ)).toFinset
  have hcands_card : candsC.card = blocks.length ^ 2 * f.natDegree + 1 := by
    have hndC : (cands.map fun c : ℤ => (c : ℂ)).Nodup :=
      List.Nodup.map (fun a b h => Int.cast_injective h)
        (List.Nodup.map (fun a b h => by omega) List.nodup_range)
    rw [List.toFinset_card_of_nodup hndC, List.length_map, List.length_map, List.length_range]
  have hex : ∃ z ∈ candsC, z ∉ bad := by
    by_contra hnone
    push Not at hnone
    have hle := Finset.card_le_card hnone
    omega
  obtain ⟨z, hzC, hzbad⟩ := hex
  simp only [candsC, List.mem_toFinset, List.mem_map] at hzC
  obtain ⟨c, hc, rfl⟩ := hzC
  refine ⟨c, hc, fun i j heq => ?_⟩
  by_contra hij
  have hmem : (i, j) ∈ idxPairs := by
    simp only [idxPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨i, j, hij, rfl⟩
  have hroot : (c : ℂ) ∈ (polyDiff (i, j)).roots := by
    rw [mem_roots (hne0 _ hmem), IsRoot]
    simp only [polyDiff, eval_sub, hP_eval]
    dsimp only at heq
    rw [← slpVal_blockProdSLP ℓ c blocks[i], ← slpVal_blockProdSLP ℓ c blocks[j], heq, sub_self]
  exact hzbad (Finset.mem_biUnion.2
    ⟨(i, j), List.mem_toFinset.2 hmem, Multiset.mem_toFinset.2 hroot⟩)

/-- Exact correctness of `chainBlocksStepP`: on good input `(f, a, ℓ)`, the returned block list is
a `Nodup` partition of `Fin f.natDegree` into nonempty blocks whose equivalence relation is exact
equality of `aeval (ℓ j) (listToPoly γ_i)`. -/
theorem chainBlocksStepP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (γ_i : List ℚ) :
    let blocks := (chainBlocksStepP f a γ_i).run O
    (∀ B ∈ blocks, B ≠ [] ∧ B.Nodup) ∧
    (∀ x : Fin f.natDegree, ∃! b : Fin blocks.length, x ∈ blocks[b]) ∧
    (∀ b : Fin blocks.length, ∀ x ∈ blocks[b], ∀ y ∈ blocks[b],
      aeval (ℓ x : ℂ) (listToPoly γ_i) = aeval (ℓ y : ℂ) (listToPoly γ_i)) ∧
    (∀ (b₁ b₂ : Fin blocks.length) (x : Fin f.natDegree) (y : Fin f.natDegree),
      x ∈ blocks[b₁] → y ∈ blocks[b₂] →
      (b₁ = b₂ ↔ aeval (ℓ x : ℂ) (listToPoly γ_i) = aeval (ℓ y : ℂ) (listToPoly γ_i))) ∧
    (∀ hlen : blocks.length = f.natDegree, ∀ (b : Fin blocks.length) (x : Fin f.natDegree),
      x ∈ blocks[b] ↔ x = finCongr hlen b) := by
  intro blocks
  let n := f.natDegree
  set zs := clearDenomInt γ_i
  set E : Fin n → SLP n := fun j => hornerIntSLP n zs j
  set K := Core.resK f n E
  set P := Core.resPrec f n E
  set c := (Core.labApproxP f a P).run O
  set vals := Core.resVals f n E c
  set θ : ℚ := (1 / 4 : ℚ) ^ (K + 1)
  have hstab : ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun j => slpVal ℓ ((E j).relabel π)) =
        Finset.univ.val.map fun j => slpVal ℓ (E j) := by
    intro π _
    have hfun : (fun j : Fin n => slpVal ℓ ((E j).relabel π)) =
        (fun j : Fin n => slpVal ℓ (E (π j))) :=
      funext fun j => slpVal_relabel_hornerIntSLP ℓ zs j π
    rw [hfun]
    have huniv : (Finset.univ : Finset (Fin n)).val = (Finset.univ : Finset (Fin n)).val.map π := by
      have := congrArg Finset.val (Finset.map_univ_equiv π)
      simp only [Finset.map_val] at this
      exact this.symm
    conv_rhs => rw [huniv]
    rw [Multiset.map_map]; rfl
  have hDne : (clearDenomNat γ_i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (clearDenomNat_pos γ_i).ne'
  have hval_iff : ∀ x y : Fin n,
      slpVal ℓ (E x) = slpVal ℓ (E y) ↔
        aeval (ℓ x : ℂ) (listToPoly γ_i) = aeval (ℓ y : ℂ) (listToPoly γ_i) := by
    intro x y
    change slpVal ℓ (hornerIntSLP f.natDegree (clearDenomInt γ_i) x) =
      slpVal ℓ (hornerIntSLP f.natDegree (clearDenomInt γ_i) y) ↔ _
    rw [slpVal_hornerIntSLP, slpVal_hornerIntSLP, aeval_intPoly_clearDenomInt,
      aeval_intPoly_clearDenomInt]
    exact mul_right_inj' hDne
  set isEq : Fin n → Fin n → Bool := fun i j =>
    !decide (θ ≤ Core.distSq (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0)))
  have hrun : blocks =
      ((List.finRange n).filter fun i =>
        (List.finRange n).all fun j => !(decide (j.1 < i.1) && isEq i j)).map fun r =>
        (List.finRange n).filter fun x => isEq r x := by
    dsimp only [blocks, chainBlocksStepP]
    simp only [Prog.run_bind, Core.run_powQP hO, Prog.run_mapM,
      Core.run_distSqP hO, Core.run_qleP hO, Prog.run_pure']
    have hget : ∀ i j : Fin n,
        (((List.finRange n).map fun i' => (List.finRange n).map fun j' =>
          isEq i' j').getD i.1 []).getD j.1 false = isEq i j := by
      intro i j
      have hi : i.1 < ((List.finRange n).map fun i' => (List.finRange n).map fun j' => isEq i' j').length := by
        simp
      rw [List.getD_eq_getElem _ _ hi]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
      have hj : j.1 < ((List.finRange n).map fun j' => isEq i j').length := by simp
      rw [List.getD_eq_getElem _ _ hj]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
    change (((List.finRange n).filter fun i =>
        (List.finRange n).all fun j => !(decide (j.1 < i.1) &&
          (((List.finRange n).map fun i' => (List.finRange n).map fun j' =>
            isEq i' j').getD i.1 []).getD j.1 false)).map fun r =>
        (List.finRange n).filter fun x =>
          (((List.finRange n).map fun i' => (List.finRange n).map fun j' =>
            isEq i' j').getD r.1 []).getD x.1 false) = _
    congr 1
    · funext r
      refine List.filter_congr fun x _ => ?_
      rw [hget r x]
    · refine List.filter_congr fun i _ => ?_
      congr 1; funext j; rw [hget i j]
  have hisEq_iff : ∀ i j : Fin n,
      isEq i j = true ↔ slpVal ℓ (E i) = slpVal ℓ (E j) := by
    intro i j
    set u : ℝ := ((2 : ℝ) ^ K)⁻¹
    have hu : 0 < u := by positivity
    have herr : ∀ k : Fin n, ‖toC (vals.getD k.1 (0, 0)) - slpVal ℓ (E k)‖ ≤ u / 8 := fun k => by
      refine (Core.resVals_err hO hg n E k).trans (le_of_eq ?_)
      simp only [u, K]; rw [pow_add, mul_inv]; norm_num; ring
    have hθ : (θ : ℝ) = (u / 2) ^ 2 := by
      simp only [θ]
      rw [Core.quarter_pow_cast']
      congr 1; simp only [u, pow_succ, mul_inv]; ring
    simp only [isEq, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
    rw [← Rat.cast_lt (K := ℝ), Core.distSq_cast, hθ]
    constructor
    · intro hlt
      by_contra hne
      have hsep : u ≤ ‖slpVal ℓ (E i) - slpVal ℓ (E j)‖ := Core.res_sep hg.1 ℓ E hstab hne
      have ei := herr i
      have ej := herr j
      have tri : ‖slpVal ℓ (E i) - slpVal ℓ (E j)‖ ≤
          ‖slpVal ℓ (E i) - toC (vals.getD i.1 (0, 0))‖ +
          ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ +
          ‖toC (vals.getD j.1 (0, 0)) - slpVal ℓ (E j)‖ := by
        calc _ = ‖(slpVal ℓ (E i) - toC (vals.getD i.1 (0, 0))) +
              (toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))) +
              (toC (vals.getD j.1 (0, 0)) - slpVal ℓ (E j))‖ := by congr 1; ring
          _ ≤ _ := norm_add₃_le
      rw [norm_sub_rev (slpVal ℓ (E i)) (toC (vals.getD i.1 (0, 0)))] at tri
      have h3 : 3 * u / 4 ≤ ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ := by
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith
    · intro heq
      have ei := herr i
      have ej := herr j
      have tri : ‖toC (vals.getD i.1 (0, 0)) - toC (vals.getD j.1 (0, 0))‖ ≤ u / 4 := by
        have := norm_sub_le_norm_sub_add_norm_sub (toC (vals.getD i.1 (0, 0))) (slpVal ℓ (E j))
          (toC (vals.getD j.1 (0, 0)))
        rw [norm_sub_rev (slpVal ℓ (E j))] at this
        rw [heq] at ei
        linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) tri 2
      nlinarith
  set reps := (List.finRange n).filter fun i =>
    (List.finRange n).all fun j => !(decide (j.1 < i.1) && isEq i j)
  have hreps_mem : ∀ r : Fin n,
      r ∈ reps ↔ ∀ j : Fin n, j.1 < r.1 → slpVal ℓ (E r) ≠ slpVal ℓ (E j) := by
    intro r
    simp only [reps, List.mem_filter, List.mem_finRange, true_and, List.all_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, true_implies]
    constructor
    · intro h j hj heq
      rcases h j with hge | hne
      · omega
      · have ht : isEq r j = true := (hisEq_iff r j).2 heq
        rw [ht] at hne; exact (by decide : true ≠ false) hne
    · intro h j
      by_cases hlt : j.1 < r.1
      · right
        cases hb : isEq r j with
        | false => rfl
        | true => exact absurd ((hisEq_iff r j).1 hb) (h j hlt)
      · left; omega
  have hreps_nd : reps.Nodup := (List.nodup_finRange n).filter _
  have hmin_rep : ∀ x : Fin n, ∃! r : Fin n, r ∈ reps ∧ slpVal ℓ (E r) = slpVal ℓ (E x) := by
    intro x
    let S : Finset ℕ := ((List.finRange n).filter fun j => isEq x j).toFinset.image Fin.val
    have hxS : x.1 ∈ S := by
      refine Finset.mem_image.2 ⟨x, List.mem_toFinset.2 ?_, rfl⟩
      simp only [List.mem_filter, List.mem_finRange, true_and]
      exact (hisEq_iff x x).2 rfl
    set m := S.min' ⟨x.1, hxS⟩
    have hmS : m ∈ S := Finset.min'_mem S ⟨x.1, hxS⟩
    obtain ⟨r, hr, hrm⟩ := Finset.mem_image.1 hmS
    have hrx : slpVal ℓ (E x) = slpVal ℓ (E r) := by
      rw [List.mem_toFinset, List.mem_filter] at hr
      exact (hisEq_iff x r).1 hr.2
    have hr_rep : r ∈ reps := (hreps_mem r).2 fun j hj hEq => by
      have hjS : j.1 ∈ S := Finset.mem_image.2 ⟨j, List.mem_toFinset.2 (by
        simp only [List.mem_filter, List.mem_finRange, true_and]
        exact (hisEq_iff x j).2 (hrx.trans hEq)), rfl⟩
      have hle : m ≤ j.1 := Finset.min'_le S j.1 hjS
      omega
    refine ⟨r, ⟨hr_rep, hrx.symm⟩, fun r' ⟨hr'_rep, hr'x⟩ => ?_⟩
    by_contra hne
    have hEq : slpVal ℓ (E r) = slpVal ℓ (E r') := hrx.symm.trans hr'x.symm
    rcases Nat.lt_trichotomy r.1 r'.1 with hlt | heq | hgt
    · exact (hreps_mem r').1 hr'_rep r hlt hEq.symm
    · exact hne (Fin.ext heq).symm
    · exact (hreps_mem r).1 hr_rep r' hgt hEq
  have hlen_eq : blocks.length = reps.length := by rw [hrun, List.length_map]
  have hblk_get : ∀ (b : Fin blocks.length) (x : Fin n),
      x ∈ blocks[b] ↔ slpVal ℓ (E (reps[b.1]'(hlen_eq ▸ b.isLt))) = slpVal ℓ (E x) := by
    intro b x
    have hb_lt : b.1 < reps.length := hlen_eq ▸ b.isLt
    have hget : blocks[b] = (List.finRange n).filter fun y => isEq reps[b.1] y := by
      change blocks[b.1]'b.isLt = _
      simp only [hrun, List.getElem_map]
    rw [hget, List.mem_filter]
    simp only [List.mem_finRange, true_and, hisEq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rw [hrun, List.mem_map] at hB
    obtain ⟨r, -, rfl⟩ := hB
    refine ⟨?_, (List.nodup_finRange n).filter _⟩
    intro hnil
    have hr : r ∈ (List.finRange n).filter fun x => isEq r x := by
      simp only [List.mem_filter, List.mem_finRange, true_and]
      exact (hisEq_iff r r).2 rfl
    rw [hnil] at hr
    cases hr
  · intro x
    obtain ⟨r, ⟨hr_rep, hrx⟩, huniq⟩ := hmin_rep x
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr_rep
    have hi' : i < blocks.length := hlen_eq.symm ▸ hi
    refine ⟨⟨i, hi'⟩, (hblk_get ⟨i, hi'⟩ x).2 hrx, fun b hb => ?_⟩
    have hb_lt : b.1 < reps.length := hlen_eq ▸ b.isLt
    have hrb := huniq reps[b.1] ⟨List.getElem_mem hb_lt, (hblk_get b x).1 hb⟩
    have hidx : (⟨b.1, hb_lt⟩ : Fin reps.length) = ⟨i, hi⟩ :=
      (List.nodup_iff_injective_getElem.1 hreps_nd) hrb
    exact Fin.ext (congrArg (Fin.val : Fin reps.length → ℕ) hidx)
  · intro b x hx y hy
    rw [← hval_iff]
    exact ((hblk_get b x).1 hx).symm.trans ((hblk_get b y).1 hy)
  · intro b₁ b₂ x y hx hy
    rw [← hval_iff]
    constructor
    · rintro rfl
      exact ((hblk_get b₁ x).1 hx).symm.trans ((hblk_get b₁ y).1 hy)
    · intro hxy
      have h1 := (hblk_get b₁ x).1 hx
      have h2 := (hblk_get b₂ y).1 hy
      have hb₁ : b₁.1 < reps.length := hlen_eq ▸ b₁.isLt
      have hb₂ : b₂.1 < reps.length := hlen_eq ▸ b₂.isLt
      have hrep_eq : reps[b₁.1] = reps[b₂.1] :=
        (hmin_rep x).unique ⟨List.getElem_mem hb₁, h1⟩ ⟨List.getElem_mem hb₂, h2.trans hxy.symm⟩
      have hidx : (⟨b₁.1, hb₁⟩ : Fin reps.length) = ⟨b₂.1, hb₂⟩ :=
        (List.nodup_iff_injective_getElem.1 hreps_nd) hrep_eq
      exact Fin.ext (congrArg (Fin.val : Fin reps.length → ℕ) hidx)
  · intro hlen b x
    have hreps_eq : reps = List.finRange n :=
      List.Sublist.eq_of_length List.filter_sublist (by rw [← hlen_eq, hlen, List.length_finRange])
    have hb_rep : reps[b.1]'(hlen_eq ▸ b.isLt) = finCongr hlen b := by
      simp only [hreps_eq, List.getElem_finRange]
      exact Fin.ext rfl
    rw [hblk_get b x, hb_rep]
    constructor
    · intro heq
      have h1 : finCongr hlen b ∈ reps := by rw [hreps_eq]; exact List.mem_finRange _
      have h2 : x ∈ reps := by rw [hreps_eq]; exact List.mem_finRange _
      exact ((hmin_rep x).unique ⟨h2, rfl⟩ ⟨h1, heq⟩)
    · intro heq; rw [heq]

/-- Validity and generator identity of `mkLayerNFsP` for every root of a monic irreducible
labelled polynomial `(g, a_g, ℓ_g)`. -/
theorem mkLayerNFsP_spec {O : GOracle} (hO : Level0Spec O)
    {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} (hg : GoodInput g a_g ℓ_g)
    {r : ℕ} (hdeg : g.natDegree = r) (hr : 1 ≤ r) :
    let nfs := (mkLayerNFsP g a_g r).run O
    ∀ c : Fin r,
      (nfs c).Valid ∧
      (1 < r → (nfs c).μ = g ∧ (nfs c).gen = (ℓ_g (finCongr hdeg.symm c) : ℂ)) := by
  intro nfs c
  by_cases hr1 : r ≤ 1
  · have heq : nfs c = NFData.rat := by
      simp only [nfs, mkLayerNFsP, hr1, ↓reduceIte, Prog.run_pure', towerRatNF_eq]
    rw [heq]
    exact ⟨nfData_rat_valid, fun h => absurd h (by omega)⟩
  · have hrun : nfs c = ⟨g, ((Core.labApproxP g a_g (Core.sepPrec g)).run O).getD c.1 (0, 0),
        towerRootRadius g⟩ := by
      simp only [nfs, mkLayerNFsP, hr1, ↓reduceIte, Prog.run_bind, Prog.run_pure']
    rw [hrun]
    have hm : g.Monic := hg.1
    have hirr : Irreducible g := hg.2.1
    have hsep : (fQ g).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
    have hspec := Core.labApprox_spec hO hg (Core.sepPrec g)
    set c_app := (Core.labApproxP g a_g (Core.sepPrec g)).run O
    set K : NFData := ⟨g, c_app.getD c.1 (0, 0), towerRootRadius g⟩
    set ic : Fin g.natDegree := finCongr hdeg.symm c
    have hdist : ‖toC (c_app.getD c.1 (0, 0)) - (ℓ_g ic : ℂ)‖ <
        (2 : ℝ) ^ (-(Core.sepPrec g : ℤ)) := by
      have h := hspec.2 ic
      simpa [ic] using h
    have hmem : (ℓ_g ic : ℂ) ∈ K.nearRoots := by
      refine ⟨(ℓ_g ic).2, ?_⟩
      rw [norm_sub_rev]
      refine hdist.trans_le (zpow_le_zpow_right₀ (by norm_num) ?_)
      simp only [K, Core.sepPrec, towerRootRadius]
      omega
    have huniq : ∀ θ ∈ K.nearRoots, θ = (ℓ_g ic : ℂ) := by
      intro θ hθ
      by_contra hne
      set E : ℕ := (polySize g + 1) * g.natDegree ^ 2
      have hsep_roots : ((2 : ℝ) ^ E)⁻¹ ≤ ‖θ - (ℓ_g ic : ℂ)‖ :=
        Core.rootSep hm hsep hθ.1 (ℓ_g ic).2 hne
      have htri : ‖θ - (ℓ_g ic : ℂ)‖ ≤
          ‖θ - toC K.approx‖ + ‖toC K.approx - (ℓ_g ic : ℂ)‖ := by
        simpa [sub_add_sub_cancel] using norm_sub_le_norm_sub_add_norm_sub θ (toC K.approx) (ℓ_g ic)
      have h1 : ‖θ - toC K.approx‖ < (2 : ℝ) ^ (-(towerRootRadius g : ℤ)) := hθ.2
      have h2 : ‖toC K.approx - (ℓ_g ic : ℂ)‖ < (2 : ℝ) ^ (-(Core.sepPrec g : ℤ)) := hdist
      have he1 : (2 : ℝ) ^ (-(towerRootRadius g : ℤ)) = ((2 : ℝ) ^ E)⁻¹ / 2 := by
        rw [show towerRootRadius g = E + 1 by rfl, zpow_neg, zpow_natCast, pow_succ, mul_inv]
        ring
      have he2 : (2 : ℝ) ^ (-(Core.sepPrec g : ℤ)) = ((2 : ℝ) ^ E)⁻¹ / 8 := by
        rw [show Core.sepPrec g = E + 3 by rfl, zpow_neg, zpow_natCast, pow_add, mul_inv]
        norm_num; ring
      have hposE : (0 : ℝ) < ((2 : ℝ) ^ E)⁻¹ := by positivity
      linarith
    have hex : ∃! θ, θ ∈ K.nearRoots := ⟨ℓ_g ic, hmem, huniq⟩
    have hval : K.Valid := ⟨hm, hirr, hex⟩
    exact ⟨hval, fun _ => ⟨rfl, huniq K.gen (K.gen_mem_nearRoots hval)⟩⟩

/-- Size and cost of `mkLayerNFsP`: polynomial in `inSize g a_g + r`. -/
theorem mkLayerNFsP_size_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (g : ℤ[X]) (a_g : List (ℚ × ℚ)) (r : ℕ),
      (∀ c : Fin r, ((mkLayerNFsP g a_g r).run O c).size ≤ K * (inSize g a_g + r + 2) ^ K) ∧
      (mkLayerNFsP g a_g r).cost O ≤ K * (inSize g a_g + r + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := Core.labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let P_B : ℕ → ℕ := fun X => (X + 1) * X ^ 2 + 3
  let E' : ℕ → ℕ := fun X => (X + P_B X) + matchExp (X + P_B X) (X + P_B X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let G : ℕ → ℕ := fun X =>
    Kl * (X + P_B X + 2) ^ Kl + (X + 1) * (K₀ * 3 ^ K₀) + (X + W X + P_B X + 10)
  have hPB : PolyB P_B :=
    polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_pow polyB_id 2)) (polyB_const 3)
  have hXP : PolyB fun X => X + P_B X := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + P_B X) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hG : PolyB G := polyB_add
    (polyB_add (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add hXP (polyB_const 2)) Kl))
      (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_add (polyB_add (polyB_add polyB_id hW) hPB) (polyB_const 10))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun g a_g r => ?_⟩
  set M := inSize g a_g + r
  have hKX := hK M
  have hin : inSize g a_g ≤ M := by omega
  have hpg : polySize g ≤ M := by unfold inSize at hin; omega
  have hdg : g.natDegree ≤ M := (natDegree_le_polySize g).trans hpg
  have hP : Core.sepPrec g ≤ P_B M := by
    simp only [Core.sepPrec, P_B]
    have hsq : g.natDegree ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hdg 2
    have hmul : (polySize g + 1) * g.natDegree ^ 2 ≤ (M + 1) * M ^ 2 :=
      Nat.mul_le_mul (by omega) hsq
    omega
  by_cases hr1 : r ≤ 1
  · have hrat_sz : NFData.rat.size = 9 := by
      have hps : polySize (Polynomial.X : ℤ[X]) = 3 := by
        rw [polySize, Polynomial.natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
        simp [bitLen]
      have has : approxSize (0, 0) = 6 := by simp [approxSize, ratSize, bitLen]
      simp [NFData.size, NFData.rat, hps, has]
    refine ⟨fun c => ?_, ?_⟩
    · simp only [mkLayerNFsP, hr1, ↓reduceIte, Prog.run_pure', towerRatNF_eq, hrat_sz]
      refine le_trans ?_ hKX
      simp only [G]; omega
    · simp only [mkLayerNFsP, hr1, ↓reduceIte, Prog.cost_pure']
      exact Nat.zero_le _
  · set c_app := (Core.labApproxP g a_g (Core.sepPrec g)).run O
    set P' := matchPrec g a_g (Core.sepPrec g)
    have hP' : P' ≤ E' M := by
      have h1 := matchPrec_le g a_g (Core.sepPrec g)
      have h2 := matchExp_mono (n := inSize g a_g + Core.sepPrec g) (n' := M + P_B M)
        (T := inSize g a_g + Core.sepPrec g + 2) (T' := M + P_B M + 2) (by omega) (by omega)
      simp only [E']; omega
    have hcw : ∀ w ∈ c_app, approxSize w ≤ W M - 6 := by
      intro w hw
      rcases labApprox_mem hO hw with hw | rfl
      · have h1 : approxSize w ≤ approxListSize (ansRoots O g P') := approxSize_le_of_mem hw
        have h2 := hKA (.approxRoots g P')
        change approxListSize (ansRoots O g P') ≤ KA * (polySize g + P' + 2) ^ KA at h2
        have h3 : KA * (polySize g + P' + 2) ^ KA ≤ KA * (M + E' M + 2) ^ KA :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        simp only [W]; omega
      · rw [approxSize_zero]; simp only [W]; omega
    constructor
    · intro c
      simp only [mkLayerNFsP, hr1, ↓reduceIte, Prog.run_bind, Prog.run_pure', NFData.size]
      have hap : approxSize (c_app.getD c.1 (0, 0)) ≤ W M :=
        (approxSize_getD_le hcw c.1).trans (by simp only [W]; omega)
      have hrad : towerRootRadius g ≤ P_B M := by
        simp only [towerRootRadius, Core.sepPrec] at hP ⊢; omega
      refine le_trans ?_ hKX
      change polySize g + approxSize (c_app.getD c.1 (0, 0)) + towerRootRadius g ≤ G M
      simp only [G]; omega
    · simp only [mkLayerNFsP, hr1, ↓reduceIte, Prog.cost_bind, Prog.cost_pure', add_zero]
      have h1 : (Core.labApproxP g a_g (Core.sepPrec g)).cost O ≤ Kl * (M + P_B M + 2) ^ Kl :=
        (hKl g a_g (Core.sepPrec g)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have h2 : (stepsLinP (r + 1)).cost O ≤ (M + 1) * (K₀ * 3 ^ K₀) :=
        (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
      refine le_trans ?_ hKX
      simp only [G]; omega

/-- Polynomial cost of `chainBlocksStepP`. -/
theorem chainBlocksStepP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (γ_i : List ℚ),
      (chainBlocksStepP f a γ_i).cost O ≤ K * (inSize f a + listSize γ_i + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := Core.labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let MB : ℕ → ℕ := fun X => 4 * X * (X + 2) ^ 2
  let ΔB : ℕ → ℕ := fun X => X * ((MB X + 1) ^ 2 * (MB X + 1) + 1)
  let KB : ℕ → ℕ := fun X => (ΔB X * (X + 2) + 2) * (X * X + 1) ^ 2
  let PB : ℕ → ℕ := fun X => KB X + 3 + ΔB X * (X + 4)
  let E' : ℕ → ℕ := fun X => (X + PB X) + matchExp (X + PB X) (X + PB X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let m : ℕ → ℕ := fun X => (MB X + W X + 2) * MB X
  let AV : ℕ → ℕ := fun X => 2 * (m X + 2 * PB X + 4) + 6
  let S_pair : ℕ → ℕ := fun X => 16 * AV X + (4 * (KB X + 1) + 4)
  let G : ℕ → ℕ := fun X =>
    (X * (2 * X + 1) + 1) * (K₀ * 3 ^ K₀) +
    K₁ * (X + PB X + 2) ^ K₁ +
    (MB X + 1) * (K₀ * 3 ^ K₀) +
    (KB X + 1) * (K₀ * ((KB X + 2) * 6 + 4 + 2) ^ K₀) +
    X * X * 7 * (K₀ * (S_pair X + 2) ^ K₀) +
    (X * X + 1) * (K₀ * 3 ^ K₀)
  have hMB : PolyB MB :=
    polyB_mul (polyB_mul (polyB_const 4) polyB_id) (polyB_pow (polyB_add polyB_id (polyB_const 2)) 2)
  have hΔB : PolyB ΔB := polyB_mul polyB_id (polyB_add (polyB_mul (polyB_pow (polyB_add hMB
    (polyB_const 1)) 2) (polyB_add hMB (polyB_const 1))) (polyB_const 1))
  have hKB : PolyB KB := polyB_mul (polyB_add (polyB_mul hΔB (polyB_add polyB_id (polyB_const 2)))
    (polyB_const 2)) (polyB_pow (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1)) 2)
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 3))
    (polyB_mul hΔB (polyB_add polyB_id (polyB_const 4)))
  have hXP : PolyB fun X => X + PB X := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + PB X) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hm : PolyB m := polyB_mul (polyB_add (polyB_add hMB hW) (polyB_const 2)) hMB
  have hAV : PolyB AV := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add hm
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hSp : PolyB S_pair := polyB_add (polyB_mul (polyB_const 16) hAV)
    (polyB_add (polyB_mul (polyB_const 4) (polyB_add hKB (polyB_const 1))) (polyB_const 4))
  have hG : PolyB G :=
    polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_add (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 1))) (polyB_const 1))
        (polyB_const (K₀ * 3 ^ K₀)))
      (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add hXP (polyB_const 2)) K₁)))
      (polyB_mul (polyB_add hMB (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))))
      (polyB_mul (polyB_add hKB (polyB_const 1)) (polyB_mul (polyB_const K₀)
        (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_add hKB (polyB_const 2)) (polyB_const 6)) (polyB_const 4)) (polyB_const 2)) K₀))))
      (polyB_mul (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_const 7))
        (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hSp (polyB_const 2)) K₀))))
      (polyB_mul (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a γ_i => ?_⟩
  set X := inSize f a + listSize γ_i
  have hKX := hK X
  have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hnf : f.natDegree ≤ X := (natDegree_le_polySize f).trans hps
  have hγ : listSize γ_i ≤ X := by omega
  have hγlen : γ_i.length ≤ listSize γ_i := by
    have aux : ∀ l : List ℚ, l.length ≤ (l.map ratSize).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q l ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := three_le_ratSize q; omega
    have := aux γ_i; unfold listSize; omega
  set n := f.natDegree
  set zs := clearDenomInt γ_i
  set E : Fin n → SLP n := fun j => hornerIntSLP n zs j
  have hmeas_j : ∀ j : Fin n, slpMeasure (E j) ≤ 4 * (X + 2) ^ 2 := fun j =>
    (slpMeasure_hornerIntSLP_clearDenom_le γ_i j).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2))
  have hsum_meas : ((List.ofFn E).map slpMeasure).sum ≤ MB X := by
    rw [List.map_ofFn, List.sum_ofFn]
    calc ∑ j : Fin n, slpMeasure (E j)
        ≤ ∑ _j : Fin n, 4 * (X + 2) ^ 2 := Finset.sum_le_sum fun j _ => hmeas_j j
      _ = n * (4 * (X + 2) ^ 2) := by simp
      _ ≤ X * (4 * (X + 2) ^ 2) := Nat.mul_le_mul_right _ hnf
      _ = MB X := by simp only [MB]; ring
  have hlenL : (List.ofFn E).length = n := List.length_ofFn
  have hΔ : ((List.ofFn E).map slpΔ).sum ≤ ΔB X := by
    have hterm : ∀ P ∈ List.ofFn E, slpΔ P ≤ (MB X + 1) ^ 2 * (MB X + 1) + 1 := by
      intro P hP
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hP
      have hm1 : slpMeasure (E j) ≤ MB X := by
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hP)
        exact hle.trans hsum_meas
      have hsz : (E j).size ≤ MB X := by unfold slpMeasure at hm1; omega
      have hdg : (E j).deg ≤ MB X := by unfold slpMeasure at hm1; omega
      unfold slpΔ
      exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) 1
    have h1 := List.sum_le_length_nsmul ((List.ofFn E).map slpΔ) ((MB X + 1) ^ 2 * (MB X + 1) + 1)
      fun d hd => by obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hd; exact hterm P hP
    rw [List.length_map, hlenL, smul_eq_mul] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hnf)
  have hKr : Core.resK f n E ≤ KB X := by
    simp only [Core.resK, KB]
    have e1 := Nat.mul_le_mul hΔ (by omega : polySize f + 2 ≤ X + 2)
    have e2 : (n * n + 1) ^ 2 ≤ (X * X + 1) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.mul_le_mul hnf hnf; omega) 2
    exact Nat.mul_le_mul (by omega) e2
  have hPr : Core.resPrec f n E ≤ PB X := by
    simp only [Core.resPrec, PB]
    have := Nat.mul_le_mul hΔ (by omega : polySize f + 4 ≤ X + 4)
    omega
  set P := Core.resPrec f n E
  set c := (Core.labApproxP f a P).run O
  set P' := matchPrec f a P
  have hP' : P' ≤ E' X := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := X + PB X)
      (T := inSize f a + P + 2) (T' := X + PB X + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hy : ∀ i, approxSize (c.getD i (0, 0)) ≤ W X := fun i =>
    (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  set vals := Core.resVals f n E c
  have hD0 : 0 < 2 ^ P := by positivity
  have hval : ∀ w ∈ vals, approxSize w ≤ AV X - 6 := by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hw
    have hm1 : slpMeasure (E j) ≤ MB X := by
      have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure)
        ((List.mem_ofFn' E (E j)).2 ⟨j, rfl⟩))
      exact hle.trans hsum_meas
    have hsz : (E j).size ≤ MB X := by unfold slpMeasure at hm1; omega
    have hdg : (E j).deg ≤ MB X := by unfold slpMeasure at hm1; omega
    have hs := cSmall_evalApprox (E j) P (fun i => c.getD i (0, 0)) (fun i => hy i.1) hsz hdg
    have h1 := ratSize_le_of_small hD0 (le_refl (2 ^ P)) hs.1
    have h2 := ratSize_le_of_small hD0 (le_refl (2 ^ P)) hs.2
    show approxSize ((E j).evalApprox P fun i => c.getD i (0, 0)) ≤ _
    have hmX : m X = (MB X + W X + 2) * MB X := rfl
    unfold approxSize; simp only [AV]; omega
  have hv : ∀ k, approxSize (vals.getD k (0, 0)) ≤ AV X := fun k =>
    (approxSize_getD_le hval k).trans (by simp only [AV]; omega)
  have hc1 : (stepsLinP (n * (γ_i.length + listSize γ_i + 1) + 1)).cost O ≤
      (X * (2 * X + 1) + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
      have := Nat.mul_le_mul hnf (by omega : γ_i.length + listSize γ_i + 1 ≤ 2 * X + 1)
      omega))
  have hc2 : (Core.labApproxP f a P).cost O ≤ K₁ * (X + PB X + 2) ^ K₁ :=
    (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hc3 : (stepsLinP (((List.ofFn E).map SLP.size).sum + 1)).cost O ≤
      (MB X + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have hle : ((List.ofFn E).map SLP.size).sum ≤ ((List.ofFn E).map slpMeasure).sum :=
      List.sum_le_sum fun Q _ => by unfold slpMeasure; omega
    omega
  have hr14 : ratSize (1 / 4 : ℚ) = 6 := by simp [ratSize, bitLen]; decide
  have hr1 : ratSize (1 : ℚ) = 4 := by simp [ratSize, bitLen]
  have hc4 : (Core.powQP (1 / 4) (Core.resK f n E + 1)).cost O ≤
      (KB X + 1) * (K₀ * ((KB X + 2) * 6 + 4 + 2) ^ K₀) := by
    have h := cost_powQP hO hK₀ (1 / 4) (Core.resK f n E + 1)
    rw [hr14, hr1] at h
    refine h.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
    have := Nat.mul_le_mul_right 6 (by omega : Core.resK f n E + 1 + 1 ≤ KB X + 2)
    omega
  set θ : ℚ := (1 / 4 : ℚ) ^ (Core.resK f n E + 1)
  have hθ_sz : ratSize θ ≤ 4 * (KB X + 1) + 4 :=
    (ratSize_quarter_pow (Core.resK f n E + 1)).trans (by omega)
  have hc_cell : ∀ i j : Fin n,
      (do
        let d ← Core.distSqP (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))
        let le ← Core.qleP θ d
        pure (!le)).cost O ≤ 7 * (K₀ * (S_pair X + 2) ^ K₀) := by
    intro i j
    have hall : (do
        let d ← Core.distSqP (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))
        let le ← Core.qleP θ d
        pure (!le)).AllQ O fun q => q.size ≤ S_pair X := by
      simp only [allQ_bind, allQ_pure, Core.run_distSqP hO, and_true]
      have hvi := hv i.1
      have hvj := hv j.1
      refine ⟨allQ_mono O (fun q hq => by simp only [S_pair]; omega) _
        (allQ_distSqP hO (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))), ?_⟩
      change Query.size (.prim (.qle θ _)) ≤ S_pair X ∧ True
      refine ⟨?_, trivial⟩
      simp only [Query.size, PrimOp.size, S_pair]
      have hds := ratSize_distSq_le (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))
      omega
    have hq : (do
        let d ← Core.distSqP (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))
        let le ← Core.qleP θ d
        pure (!le)).queries O ≤ 7 := by
      simp only [Prog.queries_bind, queries_distSqP, queries_qleP, queries_pure']
      omega
    exact (cost_le_of_allQ_size O hK₀ _ hall).trans (Nat.mul_le_mul_right _ hq)
  have hc5 : ((List.finRange n).mapM fun (i : Fin n) => (List.finRange n).mapM fun (j : Fin n) => do
        let d ← Core.distSqP (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))
        let le ← Core.qleP θ d
        pure (!le)).cost O ≤ X * X * 7 * (K₀ * (S_pair X + 2) ^ K₀) := by
    have hrow : ∀ i ∈ List.finRange n,
        ((List.finRange n).mapM fun (j : Fin n) => do
          let d ← Core.distSqP (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))
          let le ← Core.qleP θ d
          pure (!le)).cost O ≤ X * (7 * (K₀ * (S_pair X + 2) ^ K₀)) := fun i _ =>
      (Prog.cost_mapM_le O _ (List.finRange n) fun j _ => hc_cell i j).trans
        (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hnf)
    refine (Prog.cost_mapM_le O _ (List.finRange n) hrow).trans ?_
    rw [List.length_finRange]
    calc n * (X * (7 * (K₀ * (S_pair X + 2) ^ K₀)))
        ≤ X * (X * (7 * (K₀ * (S_pair X + 2) ^ K₀))) := Nat.mul_le_mul_right _ hnf
      _ = X * X * 7 * (K₀ * (S_pair X + 2) ^ K₀) := by ring
  have hc6 : (stepsLinP (n * n + 1)).cost O ≤ (X * X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
      have := Nat.mul_le_mul hnf hnf; omega))
  simp only [chainBlocksStepP, Prog.cost_bind, Core.run_powQP hO,
    Prog.cost_pure', add_zero]
  refine le_trans ?_ hKX
  simp only [G]
  change (stepsLinP (n * (γ_i.length + listSize γ_i + 1) + 1)).cost O +
    ((Core.labApproxP f a P).cost O +
      ((stepsLinP (((List.ofFn E).map SLP.size).sum + 1)).cost O +
        ((Core.powQP (1 / 4) (Core.resK f n E + 1)).cost O +
          (((List.finRange n).mapM fun (i : Fin n) => (List.finRange n).mapM fun (j : Fin n) => do
              let d ← Core.distSqP (vals.getD i.1 (0, 0)) (vals.getD j.1 (0, 0))
              let le ← Core.qleP θ d
              pure (!le)).cost O +
            (stepsLinP (n * n + 1)).cost O)))) ≤ _
  omega

/-- Output size and polynomial cost of `findBlockPolyP` (independent of layer index). -/
theorem findBlockPolyP_size_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (blocks : List (List (Fin f.natDegree))),
      blocks.length ≤ f.natDegree →
      (∀ B ∈ blocks, B.length ≤ f.natDegree) →
      (∀ c g a_g, (findBlockPolyP f a blocks).run O = some (c, g, a_g) →
        bitLen c + polySize g + approxListSize a_g ≤ K * (inSize f a + 2) ^ K) ∧
      (findBlockPolyP f a blocks).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := Core.labRes_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let CB : ℕ → ℕ := fun X => X * X * X + 1
  let SB : ℕ → ℕ := fun X => X * (X * (CB X + 9) + 4)
  let StepC : ℕ → ℕ := fun X => (X * (X + 1) + 1) * (K₀ * 3 ^ K₀) + Kl * (3 * X + SB X + 2) ^ Kl
  let G : ℕ → ℕ := fun X => CB X * StepC X + (CB X + 2 + Kl * (3 * X + SB X + 2) ^ Kl)
  have hCB : PolyB CB := polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) (polyB_const 1)
  have hSB : PolyB SB := polyB_mul polyB_id
    (polyB_add (polyB_mul polyB_id (polyB_add hCB (polyB_const 9))) (polyB_const 4))
  have hStep : PolyB StepC := polyB_add
    (polyB_mul (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) (polyB_const 1))
      (polyB_const (K₀ * 3 ^ K₀)))
    (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_const 3) polyB_id) hSB) (polyB_const 2)) Kl))
  have hG : PolyB G := polyB_add (polyB_mul hCB hStep)
    (polyB_add (polyB_add hCB (polyB_const 2))
      (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_const 3) polyB_id) hSB) (polyB_const 2)) Kl)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a blocks hr hBlen => ?_⟩
  set X := inSize f a
  have hKX := hK X
  have hps : polySize f ≤ X := by unfold X inSize; omega
  have hnf : f.natDegree ≤ X := (natDegree_le_polySize f).trans hps
  set r := blocks.length
  set cands : List ℤ := (List.range (r ^ 2 * f.natDegree + 1)).map fun k => ((k + 1 : ℕ) : ℤ)
  have hcands_len : cands.length ≤ CB X := by
    simp only [cands, List.length_map, List.length_range, CB]
    have h1 : r ≤ X := hr.trans hnf
    have hsq : r ^ 2 * f.natDegree ≤ X * X * X := by
      rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) hnf
    omega
  have hc_bl : ∀ c ∈ cands, bitLen c ≤ CB X + 2 := by
    intro c hc
    simp only [cands, List.mem_map, List.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    have h1 : bitLen ((k + 1 : ℕ) : ℤ) ≤ k + 2 :=
      (bitLen_le_natAbs_add_one _).trans (by rw [Int.natAbs_natCast])
    have h2 : r ≤ X := hr.trans hnf
    have hsq : r ^ 2 * f.natDegree ≤ X * X * X := by
      rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h2 h2) hnf
    simp only [CB]; omega
  have hsum_slp : ∀ c ∈ cands,
      (∑ b : Fin r, slpMeasure (blockProdSLP f.natDegree c blocks[b])) ≤ SB X := by
    intro c hc
    have hbl := hc_bl c hc
    calc ∑ b : Fin r, slpMeasure (blockProdSLP f.natDegree c blocks[b])
        ≤ ∑ b : Fin r, (blocks[b].length * (bitLen c + 7) + 4) :=
          Finset.sum_le_sum fun b _ => slpMeasure_blockProdSLP_le c blocks[b]
      _ ≤ ∑ _b : Fin r, (X * (CB X + 9) + 4) := Finset.sum_le_sum fun b _ => by
          have hb : blocks[b].length ≤ X := (hBlen _ (List.getElem_mem _)).trans hnf
          have := Nat.mul_le_mul hb (by omega : bitLen c + 7 ≤ CB X + 9)
          omega
      _ = r * (X * (CB X + 9) + 4) := by simp
      _ ≤ X * (X * (CB X + 9) + 4) := Nat.mul_le_mul_right _ (hr.trans hnf)
  constructor
  · intro c g a_g hres
    unfold findBlockPolyP at hres
    obtain ⟨c', hc', hrun⟩ := firstSomeM_eq_some hres
    simp only [Prog.run_bind, Prog.run_pure'] at hrun
    rcases Option.map_eq_some_iff.1 hrun with ⟨hb, hlab, heq⟩
    have hc_eq : c' = c := congrArg Prod.fst heq
    have hg_eq : hb.1 = g := congrArg (fun p => p.2.1) heq
    have ha_eq : hb.2 = a_g := congrArg (fun p => p.2.2) heq
    subst hc_eq; subst hg_eq; subst ha_eq
    have hsz := (hKl f a r (fun b => blockProdSLP f.natDegree c' blocks[b])).1 hb.1 hb.2 hlab
    have h1 := hc_bl c' hc'
    have h2 := hsum_slp c' hc'
    have h3 : f.natDegree + inSize f a + r +
        (∑ b : Fin r, slpMeasure (blockProdSLP f.natDegree c' blocks[b])) + 2 ≤
        3 * X + SB X + 2 := by
      have : r ≤ X := hr.trans hnf
      omega
    have hsz' : polySize hb.1 + approxListSize hb.2 ≤ Kl * (3 * X + SB X + 2) ^ Kl :=
      hsz.trans (Nat.mul_le_mul_left Kl (Nat.pow_le_pow_left h3 Kl))
    refine le_trans ?_ hKX
    simp only [G]; omega
  · unfold findBlockPolyP
    dsimp only
    refine (cost_firstSomeM_le O _ cands (c := StepC X) fun c hc => ?_).trans ?_
    · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have hs1 : (stepsLinP (r * (f.natDegree + 1) + 1)).cost O ≤
          (X * (X + 1) + 1) * (K₀ * 3 ^ K₀) :=
        (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
          have := Nat.mul_le_mul (hr.trans hnf) (by omega : f.natDegree + 1 ≤ X + 1)
          omega))
      have hs2 : (Core.labResP f a r (fun b => blockProdSLP f.natDegree c blocks[b])).cost O ≤
          Kl * (3 * X + SB X + 2) ^ Kl := by
        refine ((hKl f a r _).2).trans (Nat.mul_le_mul_left Kl (Nat.pow_le_pow_left ?_ Kl))
        have h2 := hsum_slp c hc
        have : r ≤ X := hr.trans hnf
        omega
      change (stepsLinP (r * (f.natDegree + 1) + 1)).cost O +
        (Core.labResP f a r (fun b => blockProdSLP f.natDegree c blocks[b])).cost O ≤ StepC X
      simp only [StepC]; omega
    · refine (Nat.mul_le_mul_right _ hcands_len).trans ?_
      refine le_trans ?_ hKX
      simp only [G]; omega

end CoreLemmas

end GaloisGroups.E2E.Primitive
