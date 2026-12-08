import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.NormalChain
import GaloisGroups.E2E.Primitive.WreathLift.HomMuP
import GaloisGroups.E2E.Primitive.WreathLift.LinearAndPolyHelpers
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingField

/-!
# Case 2 Normal-Chain Lifting Base (`Case2LiftBase`)

Implements Section 3 of `Full_B_Algorithm.md`:

1. `LiftLayerInput`, `progAllM`, `layerPrimeP`: layer descriptor and computable prime exponent
   extraction for elementary abelian quotients `topGens / botGens`.
2. `adjoinCharLiftP`, `elemAbelianLiftP`: Subcase 2a contragredient Kummer / `homMuPP` lifting along
   an elementary abelian `p`-layer `top / bot`.
3. `nonabelianSimpleQuotientsP`, `progAnyM`, `nonabelianPeelFactorsP`, `normalSubgroupInvP`,
   `simpleFactorLiftP`: Subcase 2b normal-closure peeling and `NormalSubgroupInv` invariant check.
4. `liftSingleLayerP`, `case2LiftP`: full upward lifting along `findMinimalNormalChainP`, using
   `layerPrimeP` for general primes `p` rather than hardcoding `p = 2`, together with correctness
   specs and `cost_layerPrimeP`, `cost_adjoinCharLiftP`, `cost_elemAbelianLiftP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. `LiftLayerInput`, `layerPrimeP`, and Subcase 2a (`elemAbelianLiftP`) -/

section ElemAbelianLift

/-- Input descriptor for a single normal-chain lifting step `botGens ≤ topGens ≤ fullGens`
on `Fin n` over base field `K_base` (`Full_B_Algorithm.md` §3). -/
structure LiftLayerInput (n : ℕ) : Type where
  f : ℤ[X]
  a : List (ℚ × ℚ)
  K_base : NFData
  fullGens : List (Perm (Fin n))
  topGens : List (Perm (Fin n))
  botGens : List (Perm (Fin n))
  isElemAb : Bool
  primeP : ℕ
  conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))

/-- Computable universal quantifier over a list for Boolean `GProg` predicates.

Uncharged local steps: list traversal (`O(xs.length)`) and those of `p`. -/
def progAllM {α : Type} (p : α → GProg Bool) : List α → GProg Bool
  | [] => pure true
  | x :: xs => do
    let b ← p x
    if b then progAllM p xs else pure false

/-- Helper loop for `layerPrimeP`: scans candidate primes `ps` in order, returning the first
prime `p` such that `g ^ p ∈ genGroup botGens` for every `g ∈ topReds` (or `acc` once found).

Uncharged local steps: those of `progAllM` and `memGenP`. -/
def layerPrimeFoldP (n : ℕ) (topReds botGens : List (Perm (Fin n))) :
    List ℕ → ℕ → GProg ℕ
  | [], acc => pure acc
  | p :: ps, acc => do
    if acc ≠ 0 then
      layerPrimeFoldP n topReds botGens ps acc
    else do
      let ok ← progAllM (fun g => memGenP n botGens (g ^ p)) topReds
      layerPrimeFoldP n topReds botGens ps (if ok then p else 0)

/-- Determine the prime exponent `p ≤ max 2 n` of an elementary abelian quotient layer
`topGens / botGens` by scanning primes `p ≤ n` (`p ≥ 2`) in ascending order and checking whether
`g ^ p ∈ genGroup botGens` for every reduced generator `g` of `topGens` (defaulting to `2` when
no such prime exists or `n < 2`).

Uncharged local steps: enumerating primes `≤ n` and powering `g ^ p` (`O(n³ · log n)`), charged
by `stepsLinP`, plus `simsReduceP` and `memGenP`. -/
def layerPrimeP (n : ℕ) (topGens botGens : List (Perm (Fin n))) : GProg ℕ := do
  let topReds ← simsReduceP topGens
  let primes := (List.range (n + 1)).filter fun p => decide (2 ≤ p ∧ p.Prime)
  let found ← layerPrimeFoldP n topReds botGens primes 0
  stepsLinP ((primes.length + 1) * (topReds.length + 1) * (Nat.size (n + 2) + 1) + 1)
  pure (if found < 2 then 2 else found)

/-- Conditional prime detector: computes `layerPrimeP n topGens botGens` when `b = true`
(abelian layer), and returns `2` immediately when `b = false`. -/
def condLayerPrimeP (b : Bool) (n : ℕ) (topGens botGens : List (Perm (Fin n))) : GProg ℕ :=
  if b then layerPrimeP n topGens botGens else pure 2

/-- Build a candidate subgroup extension of `botGens` by adjoining selected top generators from
`topGens` weighted by `χ : List ℕ` (non-zero entries selected), then Sims-reducing.

Uncharged local steps: filtering `topGens.zip χ` (`O(|topGens| + |χ|)`, charged by `stepsLinP`)
and those of `simsReduceP`. -/
def adjoinCharLiftP {n : ℕ} (botGens topGens : List (Perm (Fin n))) (χ : List ℕ) :
    GProg (List (Perm (Fin n))) := do
  stepsLinP (botGens.length + topGens.length + χ.length + 1)
  let picked := ((topGens.zip χ).filter fun pr => decide (pr.2 ≠ 0)).map Prod.fst
  simsReduceP (botGens ++ picked)

/-- Polynomial `X^p - x` over a number field (`1 ≤ p`), coinciding with `TowersField.sqPoly x` at `p = 2`. -/
def kummerPoly (p : ℕ) (x : List ℚ) : NFPoly :=
  if p = 0 then [TowersField.negList x]
  else [TowersField.negList x] ++ List.replicate (p - 1) [] ++ [[1]]

/-- Computable general-prime `p`-th power test and `p`-th root extractor in `K` via `askFactorNF`
on `X^p - x`. Returns `some r` with `eltVal K r ^ p = eltVal K x` when `x` is a `p`-th power
in `K`, and `none` otherwise. -/
def nfPrimePowTestP (K : NFData) (p : ℕ) (x : List ℚ) : GProg (Option (List ℚ)) := do
  if p = 0 then pure (some [1])
  else
    let fs ← askFactorNF K (kummerPoly p x)
    match fs.find? (nfIsDegOne K) with
    | none => pure none
    | some lin => pure (some (TowersField.negList (lin.getD 0 [])))

/-- Subcase 2a (`Full_B_Algorithm.md` §3.1): elementary abelian `p`-layer lift.
Given candidate subgroups `cands` at `botGens`, enumerates characters `homMuPP n p topGens`
for general prime `p` (`p ≤ max 2 n`), tests Kummer `p`-th power splitting via `nfPrimePowTestP`
and `modPKernelBasisP`, checks normalizer compatibility via `isNormalGenP`, builds extensions
`adjoinCharLiftP`, and verifies subgroup containment in `fullGens` via `isSubgroupGenP`.

Uncharged local steps:
* `SymPolyNF.symPolyNFP` and `nfPrimePowTestP` for general-prime `p` Kummer invariant testing;
* `homMuPP`, `modPKernelBasisP`, `isNormalGenP`, `isSubgroupGenP`, `adjoinCharLiftP`;
* list flatMap bookkeeping (`O(|cands| · 2^n · |topGens|)`, charged by `stepsLinP`). -/
def elemAbelianLiftP {n : ℕ} (inp : LiftLayerInput n)
    (cands : List (List (Perm (Fin n)))) : GProg (List (List (Perm (Fin n)))) := do
  let pRaw := if inp.primeP < 2 then 2 else inp.primeP
  let p := if pRaw ≤ max 2 n then pRaw else 2
  let homs ← homMuPP n p inp.topGens
  let resPoly ← symPolyNFP inp.f inp.a inp.K_base inp.conjPairs
  let powRoot? ← nfPrimePowTestP inp.K_base p (resPoly.headD [1])
  let eqRows := if inp.conjPairs.isEmpty || powRoot?.isSome then [] else [List.replicate (homs.reds.length + 1) 1]
  let kerBasis ← modPKernelBasisP p (homs.reds.length + 1) eqRows
  let kumPass := inp.conjPairs.isEmpty || powRoot?.isSome || !kerBasis.isEmpty
  let nested ← cands.mapM fun Gbot => do
    let isNorm ← isNormalGenP n inp.botGens Gbot
    if !isNorm || !kumPass then pure []
    else do
      let exts ← homs.homVecs.mapM fun χ => do
        let Gext ← adjoinCharLiftP Gbot homs.reds χ
        let subOk ← isSubgroupGenP n Gext inp.fullGens
        pure (if subOk then some Gext else none)
      pure (exts.filterMap id)
  stepsLinP (nested.length + cands.length + homs.homVecs.length + 1)
  pure nested.flatten

end ElemAbelianLift

/-! ## 2. Subcase 2b (`nonabelianSimpleQuotientsP`, `normalSubgroupInvP`, `simpleFactorLiftP`) -/

section NonabelianSimpleLift

/-- Decompose a perfect/nonabelian layer `topGens / botGens` into normal closures of individual
top generators modulo `botGens` via `normalClosureP`, deduplicated by `eqGenP` containment.

Uncharged local steps: iterating over `topGens` (`O(|topGens|²)`, charged by `stepsLinP`) and
calling `normalClosureP` and `isSubgroupGenP`. -/
def nonabelianSimpleQuotientsP (n : ℕ) (topGens botGens : List (Perm (Fin n))) :
    GProg (List (List (Perm (Fin n)))) := do
  let reds ← simsReduceP topGens
  let res ← reds.foldlM (fun (acc : List (List (Perm (Fin n)))) g => do
    let inBot ← memGenP n botGens g
    if inBot then pure acc
    else do
      let nc ← normalClosureP n reds (botGens ++ [g])
      let seen ← acc.anyM fun prev => eqGenP n prev nc
      if seen then pure acc
      else pure (acc ++ [nc])) []
  stepsLinP (res.length + reds.length + 1)
  pure res

/-- Helper: check `anyM` for a Boolean `GProg` predicate without relying on Std extras.

Uncharged local steps: list traversal (`O(xs.length)`) and those of `p`. -/
def progAnyM {α : Type} (p : α → GProg Bool) : List α → GProg Bool
  | [] => pure false
  | x :: xs => do
    let b ← p x
    if b then pure true else progAnyM p xs

/-- Normal-closure peeling replacing `acc.anyM` with computable `progAnyM`.

Uncharged local steps: those of `simsReduceP`, `memGenP`, `normalClosureP`, and `progAnyM`. -/
def nonabelianPeelFactorsP (n : ℕ) (topGens botGens : List (Perm (Fin n))) :
    GProg (List (List (Perm (Fin n)))) := do
  let reds ← simsReduceP topGens
  let res ← reds.foldlM (fun (acc : List (List (Perm (Fin n)))) g => do
    let inBot ← memGenP n botGens g
    if inBot then pure acc
    else do
      let nc ← normalClosureP n reds (botGens ++ [g])
      let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
      if seen then pure acc
      else pure (acc ++ [nc])) []
  stepsLinP (res.length + reds.length + 1)
  pure res

/-- Subcase 2b invariant construction `NormalSubgroupInv` (`Full_B_Algorithm.md` §3.2):
computes the normal-subgroup invariant `I_j` via `SymPolyNF.symPolyNFP` and tests irreducibility
over `K_base` via `isIrredNFP` and `nfSquareTestP`, returning `(isIrred, isSq, invPoly)`.

Uncharged local steps: extracting `invPoly.headD [1]` (constant) and those of `SymPolyNF.symPolyNFP`,
`isIrredNFP`, and `nfSquareTestP`. -/
def normalSubgroupInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData)
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) :
    GProg (Bool × Bool × NFPoly) := do
  let invPoly ← symPolyNFP f a K_base conjPairs
  let irred ← isIrredNFP K_base invPoly
  let sq ← nfSquareTestP K_base (invPoly.headD [1])
  pure (irred, sq, invPoly)

/-- Subcase 2b nonabelian simple quotient lifting (`Full_B_Algorithm.md` §3.2, Thm 3.2):
1. Peels simple direct factor closures `factors ← nonabelianPeelFactorsP n inp.topGens inp.botGens`.
2. Evaluates `normalSubgroupInvP` on `(inp.f, inp.a, inp.K_base, inp.conjPairs)`.
3. Computes centralizer witnesses (`centralizerInListP`) within `Gbot` and adjoins each factor
   closure `F ∈ factors` with `simsReduceP` + `isSubgroupGenP` check against `inp.fullGens`.

Uncharged local steps: `centralizerInListP` wiring (`O(|factors| · |cands|)`, charged by
`stepsLinP`), plus `nonabelianPeelFactorsP`, `normalSubgroupInvP`, `simsReduceP`, and
`isSubgroupGenP`. -/
def simpleFactorLiftP {n : ℕ} (inp : LiftLayerInput n)
    (cands : List (List (Perm (Fin n)))) : GProg (List (List (Perm (Fin n)))) := do
  let factors ← nonabelianPeelFactorsP n inp.topGens inp.botGens
  let inv ← normalSubgroupInvP inp.f inp.a inp.K_base inp.conjPairs
  let invPass := inp.conjPairs.isEmpty || inv.1 || inv.2.1
  let nested ← cands.mapM fun Gbot => do
    let cent ← centralizerInListP n inp.botGens Gbot
    let centPass := !cent.isEmpty || inp.botGens.isEmpty || invPass
    if !centPass then pure []
    else
      let exts ← (factors ++ [inp.topGens]).mapM fun fac => do
        let Gext ← simsReduceP (Gbot ++ fac)
        let ok ← isSubgroupGenP n Gext inp.fullGens
        pure (if ok then some Gext else none)
      pure (exts.filterMap id)
  stepsLinP (nested.length + cands.length + factors.length + 1)
  pure nested.flatten

end NonabelianSimpleLift

/-! ## 3. Full upward Case 2 lifting driver (`case2LiftP`) -/

section Case2Driver

/-- Single-layer dispatch for Case 2 lifting: delegates to `elemAbelianLiftP` when
`inp.isElemAb = true`, and to `simpleFactorLiftP` when `inp.isElemAb = false`.

Uncharged local steps: branch dispatch only; all work is inside `elemAbelianLiftP` /
`simpleFactorLiftP`. -/
def liftSingleLayerP {n : ℕ} (inp : LiftLayerInput n)
    (cands : List (List (Perm (Fin n)))) : GProg (List (List (Perm (Fin n)))) :=
  if inp.isElemAb then elemAbelianLiftP inp cands
  else simpleFactorLiftP inp cands

/-- Full Case 2 upward lifting along a normal chain computed by `findMinimalNormalChainP n H_gens`
(`Full_B_Algorithm.md` §3): reverses the descending normal chain `[H_c, ..., ⊥]` to lift bottom-up
from `baseCands`, determining each abelian layer's prime exponent via `layerPrimeP`, and keeping
only Sims-reduced subgroups contained in `⟨H_gens⟩` (bounded by `2^n + baseCands.length + 1`).

Uncharged local steps: reversing `chain` and zipping consecutive pairs (`O(chain.length)`),
charged by `stepsLinP`, plus `findMinimalNormalChainP`, `layerPrimeP`, `liftSingleLayerP`, and
`simsReduceP`. -/
def case2LiftP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData)
    (n : ℕ) (H_gens : List (Perm (Fin n)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)))
    (baseCands : List (List (Perm (Fin n)))) :
    GProg (List (List (Perm (Fin n)))) := do
  let chain ← findMinimalNormalChainP n H_gens
  let asc := chain.reverse
  stepsLinP (asc.length + baseCands.length + 1)
  let init ← baseCands.mapM simsReduceP
  let res ← (asc.zip asc.tail).foldlM (fun cur pr => do
    let prime ← condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2
    let inp : LiftLayerInput n :=
      { f := f
        a := a
        K_base := K_base
        fullGens := H_gens
        topGens := pr.2.2
        botGens := pr.1.2
        isElemAb := pr.2.1
        primeP := prime
        conjPairs := conjPairs }
    let nxt ← liftSingleLayerP inp cur
    pure (nxt.take (2 ^ n + baseCands.length + 1))) init
  pure res

end Case2Driver

/-! ### Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.progAllM is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.progAllM

/-- info: GaloisGroups.E2E.Primitive.layerPrimeFoldP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.layerPrimeFoldP

/-- info: GaloisGroups.E2E.Primitive.layerPrimeP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.layerPrimeP

/-- info: GaloisGroups.E2E.Primitive.condLayerPrimeP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.condLayerPrimeP

/-- info: GaloisGroups.E2E.Primitive.adjoinCharLiftP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.adjoinCharLiftP

/-- info: GaloisGroups.E2E.Primitive.kummerPoly is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.kummerPoly

/-- info: GaloisGroups.E2E.Primitive.nfPrimePowTestP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.nfPrimePowTestP

/-- info: GaloisGroups.E2E.Primitive.elemAbelianLiftP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.elemAbelianLiftP

/-- info: GaloisGroups.E2E.Primitive.progAnyM is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.progAnyM

/-- info: GaloisGroups.E2E.Primitive.nonabelianPeelFactorsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.nonabelianPeelFactorsP

/-- info: GaloisGroups.E2E.Primitive.normalSubgroupInvP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.normalSubgroupInvP

/-- info: GaloisGroups.E2E.Primitive.simpleFactorLiftP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.simpleFactorLiftP

/-- info: GaloisGroups.E2E.Primitive.liftSingleLayerP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.liftSingleLayerP

/-- info: GaloisGroups.E2E.Primitive.case2LiftP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.case2LiftP

end ComputabilityChecks

/-! ## 4. Layer specs and costs (`layerPrimeP`, `adjoinCharLiftP`, `elemAbelianLiftP`) -/

section SpecsAndBaseCosts

variable {O : GOracle}

theorem progAllM_spec (O : GOracle) {α : Type} (p : α → GProg Bool) (xs : List α) :
    (progAllM p xs).run O = true ↔ ∀ x ∈ xs, (p x).run O = true := by
  induction xs with
  | nil => simp [progAllM]
  | cons x xs ih =>
    simp only [progAllM, Prog.run_bind]
    cases h : (p x).run O <;> simp [h, ih]

theorem progAllM_cost (O : GOracle) {α : Type} (p : α → GProg Bool) (xs : List α) (c : ℕ)
    (hc : ∀ x ∈ xs, (p x).cost O ≤ c) :
    (progAllM p xs).cost O ≤ xs.length * c := by
  induction xs with
  | nil => simp [progAllM]
  | cons x xs ih =>
    simp only [progAllM, Prog.cost_bind, List.length_cons, Nat.succ_mul]
    have h1 := hc x List.mem_cons_self
    have h2 := ih fun y hy => hc y (List.mem_cons_of_mem _ hy)
    cases (p x).run O <;> simp <;> omega

theorem layerPrimeP_bounds (O : GOracle) (n : ℕ) (topGens botGens : List (Perm (Fin n))) :
    2 ≤ (layerPrimeP n topGens botGens).run O ∧
    (layerPrimeP n topGens botGens).run O ≤ max 2 n := by
  simp only [layerPrimeP, Prog.run_bind, Prog.run_pure', run_simsReduceP]
  set topReds := tableGens (sims [] topGens)
  set primes := (List.range (n + 1)).filter fun p => decide (2 ≤ p ∧ p.Prime)
  have hp_mem : ∀ q ∈ primes, 2 ≤ q ∧ q ≤ n ∧ q.Prime := by
    intro q hq
    simp only [primes, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    exact ⟨hq.2.1, Nat.lt_succ_iff.1 hq.1, hq.2.2⟩
  have hfold : ∀ (ps : List ℕ) (acc : ℕ),
      (∀ q ∈ ps, 2 ≤ q ∧ q ≤ n ∧ q.Prime) →
      (acc = 0 ∨ (2 ≤ acc ∧ acc ≤ n ∧ acc.Prime)) →
      let out := (layerPrimeFoldP n topReds botGens ps acc).run O
      out = 0 ∨ (2 ≤ out ∧ out ≤ n ∧ out.Prime) := by
    intro ps
    induction ps with
    | nil =>
      intro acc _ hacc
      simpa [layerPrimeFoldP, Prog.run_pure'] using hacc
    | cons p ps ih =>
      intro acc hps hacc
      simp only [layerPrimeFoldP]
      split_ifs with ha
      · exact ih acc (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hacc
      · simp only [Prog.run_bind]
        refine ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) ?_
        split_ifs
        · exact Or.inr (hps p List.mem_cons_self)
        · exact Or.inl rfl
  have hres := hfold primes 0 hp_mem (Or.inl rfl)
  set found := (layerPrimeFoldP n topReds botGens primes 0).run O
  have hfound : found = 0 ∨ (2 ≤ found ∧ found ≤ n ∧ found.Prime) := hres
  split_ifs with h2
  · exact ⟨le_refl 2, le_max_left 2 n⟩
  · rcases hfound with h0 | ⟨hlo, hhi, _⟩
    · exact absurd h0 (by omega)
    · exact ⟨hlo, hhi.trans (le_max_right 2 n)⟩

theorem condLayerPrimeP_bounds (O : GOracle) (b : Bool) (n : ℕ)
    (topGens botGens : List (Perm (Fin n))) :
    2 ≤ (condLayerPrimeP b n topGens botGens).run O ∧
    (condLayerPrimeP b n topGens botGens).run O ≤ max 2 n := by
  unfold condLayerPrimeP
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_pure']
    exact ⟨le_refl 2, le_max_left 2 n⟩
  · exact layerPrimeP_bounds O n topGens botGens

theorem layerPrimeP_eq_of_elemAb (O : GOracle) {n p : ℕ}
    {topGens botGens : List (Perm (Fin n))}
    (hp : p.Prime) (hpn : p ≤ n)
    (hnot : ¬ genGroup topGens ≤ genGroup botGens)
    (hpow : ∀ g ∈ genGroup topGens, g ^ p ∈ genGroup botGens) :
    (layerPrimeP n topGens botGens).run O = p := by
  simp only [layerPrimeP, Prog.run_bind, Prog.run_pure', run_simsReduceP]
  set topReds := tableGens (sims [] topGens)
  have hreds_eq : genGroup topReds = genGroup topGens := by
    simpa [topReds, run_simsReduceP] using (simsReduceP_spec O topGens).1
  have hnot' : ¬ genGroup topReds ≤ genGroup botGens := by
    rwa [hreds_eq]
  rw [genGroup_le_iff] at hnot'
  push Not at hnot'
  obtain ⟨g₀, hg₀_mem, hg₀_not⟩ := hnot'
  have hg₀_p : g₀ ^ p ∈ genGroup botGens :=
    hpow g₀ (hreds_eq ▸ mem_genGroup_of_mem hg₀_mem)
  have hneq_false : ∀ q : ℕ, q.Prime → q ≠ p →
      (progAllM (fun g => memGenP n botGens (g ^ q)) topReds).run O = false := by
    intro q hq hqp
    rw [Bool.eq_false_iff]
    intro hall
    rw [progAllM_spec] at hall
    have hg₀_q : g₀ ^ q ∈ genGroup botGens :=
      (memGenP_spec O n botGens (g₀ ^ q)).1 (hall g₀ hg₀_mem)
    have hcop : Nat.gcd p q = 1 := (Nat.coprime_primes hp hq).2 hqp.symm
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
      have h := Nat.gcd_eq_gcd_ab p q
      rw [hcop] at h
      simpa using h
    have hg₀_eq : g₀ = (g₀ ^ p) ^ Nat.gcdA p q * (g₀ ^ q) ^ Nat.gcdB p q := by
      calc g₀ = g₀ ^ (1 : ℤ) := (zpow_one g₀).symm
        _ = g₀ ^ ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) := by rw [← hbez]
        _ = g₀ ^ ((p : ℤ) * Nat.gcdA p q) * g₀ ^ ((q : ℤ) * Nat.gcdB p q) := zpow_add _ _ _
        _ = (g₀ ^ (p : ℤ)) ^ Nat.gcdA p q * (g₀ ^ (q : ℤ)) ^ Nat.gcdB p q := by
              rw [zpow_mul, zpow_mul]
        _ = (g₀ ^ p) ^ Nat.gcdA p q * (g₀ ^ q) ^ Nat.gcdB p q := by
              rw [zpow_natCast, zpow_natCast]
    exact hg₀_not (hg₀_eq ▸ (genGroup botGens).mul_mem
      ((genGroup botGens).zpow_mem hg₀_p _)
      ((genGroup botGens).zpow_mem hg₀_q _))
  have hpeq_true : (progAllM (fun g => memGenP n botGens (g ^ p)) topReds).run O = true := by
    rw [progAllM_spec]
    intro g hg
    rw [memGenP_spec]
    exact hpow g (hreds_eq ▸ mem_genGroup_of_mem hg)
  have hfold : ∀ (ps : List ℕ) (acc : ℕ),
      (∀ q ∈ ps, q.Prime) →
      (acc = p → (layerPrimeFoldP n topReds botGens ps acc).run O = p) ∧
      (acc = 0 → p ∈ ps → (layerPrimeFoldP n topReds botGens ps acc).run O = p) := by
    intro ps
    induction ps with
    | nil =>
      intro acc _
      refine ⟨fun h => by simpa [layerPrimeFoldP, Prog.run_pure'] using h,
        fun _ hp_nil => by cases hp_nil⟩
    | cons q qs ih =>
      intro acc hps
      have hq : q.Prime := hps q List.mem_cons_self
      have hqs : ∀ x ∈ qs, x.Prime := fun x hx => hps x (List.mem_cons_of_mem _ hx)
      constructor
      · intro hacc
        have hp0 : acc ≠ 0 := by rw [hacc]; exact hp.ne_zero
        simp only [layerPrimeFoldP, hp0, ne_eq, not_false_eq_true, ↓reduceIte]
        exact (ih acc hqs).1 hacc
      · intro hacc hp_mem
        subst hacc
        simp only [layerPrimeFoldP, ne_eq, not_true_eq_false, ↓reduceIte, Prog.run_bind]
        by_cases hqp : q = p
        · subst hqp
          simp only [hpeq_true, ↓reduceIte]
          exact (ih q hqs).1 rfl
        · have hf := hneq_false q hq hqp
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          have hp_qs : p ∈ qs := (List.mem_cons.1 hp_mem).resolve_left (Ne.symm hqp)
          exact (ih 0 hqs).2 rfl hp_qs
  set primes := (List.range (n + 1)).filter fun q => decide (2 ≤ q ∧ q.Prime)
  have hprimes_p : ∀ q ∈ primes, q.Prime := fun q hq => by
    simp only [primes, List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2.2
  have hp_in : p ∈ primes := by
    simp only [primes, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le hpn, hp.two_le, hp⟩
  have hfound := (hfold primes 0 hprimes_p).2 rfl hp_in
  rw [hfound]
  have hp2 : 2 ≤ p := hp.two_le
  simp [show ¬ p < 2 by omega]

theorem cost_layerPrimeP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (topGens botGens : List (Perm (Fin n))),
      (layerPrimeP n topGens botGens).cost O ≤
        K * (n + topGens.length + botGens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Km, hKm⟩ := cost_memGenP hO
  obtain ⟨C, hKsC, hKmC, hstepC, hC2⟩ :
      ∃ C : ℕ, Ks ≤ C ∧ Km ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C := by
    refine ⟨max Ks (max Km (K₀ * 3 ^ K₀)) + 2, ?_, ?_, ?_, by omega⟩
    · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
    · exact hstep.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_add_right _ _))
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 11 * C + 10 := ⟨_, rfl⟩
  refine ⟨K, fun n topGens botGens => ?_⟩
  set N := n + topGens.length + botGens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  set topReds := tableGens (sims [] topGens)
  have hreds_len : topReds.length ≤ n * n := by
    simpa [topReds, run_simsReduceP] using (simsReduceP_spec O topGens).2
  set primes := (List.range (n + 1)).filter fun p => decide (2 ≤ p ∧ p.Prime)
  have hprimes_len : primes.length ≤ n + 1 :=
    (List.length_filter_le _ _).trans (by simp)
  have hn_le : n ≤ N := by omega
  have hnn_le : n * n ≤ N ^ 2 := (Nat.mul_le_mul hn_le hn_le).trans_eq (sq N).symm
  have h1 : (simsReduceP topGens).cost O ≤ C * N ^ C :=
    (hKs n topGens).trans (Nat.mul_le_mul hKsC
      ((Nat.pow_le_pow_left (by omega) Ks).trans (Nat.pow_le_pow_right hN1 hKsC)))
  have hm_cost : ∀ q : ℕ, ∀ g ∈ topReds, (memGenP n botGens (g ^ q)).cost O ≤ C * N ^ C := by
    intro q g _
    exact (hKm n botGens (g ^ q)).trans (Nat.mul_le_mul hKmC
      ((Nat.pow_le_pow_left (by omega) Km).trans (Nat.pow_le_pow_right hN1 hKmC)))
  have hfold_aux : ∀ (ps : List ℕ) (acc : ℕ),
      (layerPrimeFoldP n topReds botGens ps acc).cost O ≤
        ps.length * (N ^ 2 * (C * N ^ C)) := by
    intro ps
    induction ps with
    | nil => intro acc; simp [layerPrimeFoldP, Prog.cost_pure']
    | cons p ps ih =>
      intro acc
      simp only [layerPrimeFoldP, List.length_cons, Nat.succ_mul]
      split_ifs with ha
      · exact (ih acc).trans (Nat.le_add_right _ _)
      · simp only [Prog.cost_bind]
        have hprog : (progAllM (fun g => memGenP n botGens (g ^ p)) topReds).cost O ≤
            N ^ 2 * (C * N ^ C) :=
          (progAllM_cost O _ topReds (C * N ^ C) (hm_cost p)).trans
            (Nat.mul_le_mul_right _ (hreds_len.trans hnn_le))
        have hrec := ih (if (progAllM (fun g => memGenP n botGens (g ^ p)) topReds).run O then p else 0)
        exact (Nat.add_le_add hprog hrec).trans (by rw [Nat.add_comm])
  have h2 : (layerPrimeFoldP n topReds botGens primes 0).cost O ≤ C * N ^ (C + 3) := by
    refine (hfold_aux primes 0).trans ?_
    have hpN : primes.length ≤ N := by omega
    calc primes.length * (N ^ 2 * (C * N ^ C))
        ≤ N * (N ^ 2 * (C * N ^ C)) := Nat.mul_le_mul_right _ hpN
      _ = C * (N ^ C * N ^ 2 * N) := by ring
      _ = C * N ^ (C + 3) := by rw [show C + 3 = C + 2 + 1 from rfl, pow_succ, pow_add]; ring
  have h3 : (stepsLinP ((primes.length + 1) * (topReds.length + 1) *
      (Nat.size (n + 2) + 1) + 1)).cost O ≤ 9 * C * N ^ 4 := by
    refine (cost_stepsLinP_le O _).trans ?_
    have h1_N2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    have hsz : Nat.size (n + 2) ≤ n + 2 := nat_size_le_self (n + 2)
    have hA : primes.length + 1 ≤ 2 * N := by omega
    have hB : topReds.length + 1 ≤ 2 * N ^ 2 := by
      have : topReds.length ≤ N ^ 2 := hreds_len.trans hnn_le
      omega
    have hC' : Nat.size (n + 2) + 1 ≤ 2 * N := by omega
    have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
    have hmul : (primes.length + 1) * (topReds.length + 1) * (Nat.size (n + 2) + 1) + 1 ≤ 9 * N ^ 4 := by
      calc (primes.length + 1) * (topReds.length + 1) * (Nat.size (n + 2) + 1) + 1
          ≤ (2 * N) * (2 * N ^ 2) * (2 * N) + N ^ 4 :=
              Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC') hN4
        _ = 9 * N ^ 4 := by ring
    calc ((primes.length + 1) * (topReds.length + 1) * (Nat.size (n + 2) + 1) + 1) *
          O.cost (.prim .step)
        ≤ (9 * N ^ 4) * C := Nat.mul_le_mul hmul hstepC
      _ = 9 * C * N ^ 4 := by ring
  have hKC : C ≤ K := by rw [hK_eq]; omega
  have hKC3 : C + 3 ≤ K := by rw [hK_eq]; omega
  have hK4 : 4 ≤ K := by rw [hK_eq]; omega
  have hp1 : N ^ C ≤ N ^ K := Nat.pow_le_pow_right hN1 hKC
  have hp2 : N ^ (C + 3) ≤ N ^ K := Nat.pow_le_pow_right hN1 hKC3
  have hp3 : N ^ 4 ≤ N ^ K := Nat.pow_le_pow_right hN1 hK4
  have hcoeff : C + C + 9 * C ≤ K := by rw [hK_eq]; omega
  calc (layerPrimeP n topGens botGens).cost O
      ≤ C * N ^ C + (C * N ^ (C + 3) + 9 * C * N ^ 4) := by
        dsimp only [layerPrimeP]
        rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
        simp only [run_simsReduceP]
        exact Nat.add_le_add h1 (Nat.add_le_add h2 h3)
    _ ≤ C * N ^ K + C * N ^ K + 9 * C * N ^ K := by
        have e1 := Nat.mul_le_mul_left C hp1
        have e2 := Nat.mul_le_mul_left C hp2
        have e3 := Nat.mul_le_mul_left (9 * C) hp3
        omega
    _ = (C + C + 9 * C) * N ^ K := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ hcoeff

theorem cost_condLayerPrimeP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (b : Bool) (n : ℕ) (topGens botGens : List (Perm (Fin n))),
      (condLayerPrimeP b n topGens botGens).cost O ≤
        K * (n + topGens.length + botGens.length + 2) ^ K := by
  obtain ⟨K, hK⟩ := cost_layerPrimeP hO
  refine ⟨K, fun b n topGens botGens => ?_⟩
  unfold condLayerPrimeP
  cases b
  · simp [Prog.cost_pure']
  · exact hK n topGens botGens

theorem adjoinCharLiftP_spec (O : GOracle) {n : ℕ} (botGens topGens : List (Perm (Fin n)))
    (χ : List ℕ) :
    let G := (adjoinCharLiftP botGens topGens χ).run O
    G.length ≤ n * n ∧
    genGroup botGens ≤ genGroup G ∧
    genGroup G ≤ genGroup (botGens ++ topGens) := by
  intro G
  simp only [G, adjoinCharLiftP, Prog.run_bind, run_simsReduceP]
  set picked := ((topGens.zip χ).filter fun pr => decide (pr.2 ≠ 0)).map Prod.fst
  have hs := simsReduceP_spec O (botGens ++ picked)
  rw [run_simsReduceP] at hs
  refine ⟨hs.2, ?_, ?_⟩
  · rw [hs.1, genGroup_le_iff]
    intro g hg; exact mem_genGroup_of_mem (List.mem_append_left _ hg)
  · rw [hs.1, genGroup_le_iff]
    intro g hg
    rcases List.mem_append.1 hg with hb | hp
    · exact mem_genGroup_of_mem (List.mem_append_left _ hb)
    · rw [List.mem_map] at hp
      obtain ⟨pr, hpr, rfl⟩ := hp
      have hzip := (List.mem_filter.1 hpr).1
      exact mem_genGroup_of_mem (List.mem_append_right _ (List.of_mem_zip hzip).1)

theorem cost_adjoinCharLiftP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (botGens topGens : List (Perm (Fin n))) (χ : List ℕ),
      (adjoinCharLiftP botGens topGens χ).cost O ≤
        K * (n + botGens.length + topGens.length + χ.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨C, hKsC, hstepC, hC2⟩ :
      ∃ C : ℕ, Ks ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C :=
    ⟨max Ks (K₀ * 3 ^ K₀) + 2,
      (le_max_left _ _).trans (Nat.le_add_right _ _),
      hstep.trans ((le_max_right _ _).trans (Nat.le_add_right _ _)),
      by omega⟩
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 2 * C + 2 := ⟨_, rfl⟩
  refine ⟨K, fun n botGens topGens χ => ?_⟩
  set N := n + botGens.length + topGens.length + χ.length + 2
  have hN1 : 1 ≤ N := by omega
  simp only [adjoinCharLiftP, Prog.cost_bind]
  have h1 : (stepsLinP (botGens.length + topGens.length + χ.length + 1)).cost O ≤ C * N := by
    refine (cost_stepsLinP_le O _).trans ?_
    exact (Nat.mul_le_mul (by omega) hstepC).trans_eq (Nat.mul_comm _ C)
  set picked := ((topGens.zip χ).filter fun pr => decide (pr.2 ≠ 0)).map Prod.fst
  have hpk : picked.length ≤ topGens.length := by
    simp only [picked, List.length_map]
    exact (List.length_filter_le _ _).trans (by rw [List.length_zip]; exact Nat.min_le_left _ _)
  have h2 : (simsReduceP (botGens ++ picked)).cost O ≤ C * N ^ C := by
    have hlen : n + (botGens ++ picked).length + 2 ≤ N := by
      simp only [List.length_append]; omega
    exact (hKs n _).trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left hlen Ks).trans
      (Nat.pow_le_pow_right hN1 hKsC)))
  have hNC : N ≤ N ^ C := Nat.le_self_pow (by omega) N
  have hpC : N ^ C ≤ N ^ K := Nat.pow_le_pow_right hN1 (by rw [hK_eq]; omega)
  have hcoeff : 2 * C ≤ K := by rw [hK_eq]; omega
  calc (stepsLinP (botGens.length + topGens.length + χ.length + 1)).cost O +
        (simsReduceP (botGens ++ picked)).cost O
      ≤ C * N + C * N ^ C := Nat.add_le_add h1 h2
    _ ≤ C * N ^ C + C * N ^ C := Nat.add_le_add_right (Nat.mul_le_mul_left C hNC) _
    _ = 2 * C * N ^ C := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul hcoeff hpC

private lemma toK_replicate_nil (K : NFData) : ∀ (k : ℕ) (g : NFPoly),
    NFPoly.toK K (List.replicate k ([] : List ℚ) ++ g) = X ^ k * g.toK K
  | 0, g => by simp
  | k + 1, g => by
    simp only [List.replicate_succ, List.cons_append]
    rw [NFPoly.toK, toK_replicate_nil K k g]
    have h0 : (⟨eltVal K [], eltVal_mem K []⟩ : K.field) = 0 := by
      apply Subtype.ext; simp [eltVal, listToPoly]
    rw [h0, map_zero, zero_add, pow_succ', mul_assoc]

theorem toK_kummerPoly (K : NFData) {p : ℕ} (hp : 1 ≤ p) (x : List ℚ) :
    (kummerPoly p x).toK K = X ^ p - C (⟨eltVal K x, eltVal_mem K x⟩ : K.field) := by
  have hp0 : p ≠ 0 := by omega
  have hk : kummerPoly p x = TowersField.negList x :: (List.replicate (p - 1) ([] : List ℚ) ++ [[1]]) := by
    simp only [kummerPoly, hp0, ↓reduceIte, List.cons_append, List.nil_append]
  rw [hk, NFPoly.toK, toK_replicate_nil K (p - 1) [[1]]]
  have h1 : NFPoly.toK K ([[1]] : NFPoly) = 1 := by
    have ha : (⟨eltVal K [1], eltVal_mem K [1]⟩ : K.field) = 1 := by
      apply Subtype.ext; simp [eltVal, listToPoly]
    rw [NFPoly.toK, ha]; simp [NFPoly.toK]
  have hn : (⟨eltVal K (TowersField.negList x), eltVal_mem K (TowersField.negList x)⟩ : K.field) =
      -⟨eltVal K x, eltVal_mem K x⟩ := Subtype.ext (TowersField.eltVal_neg K x)
  rw [h1, mul_one, hn, map_neg, ← mul_pow_sub_one hp0 X]
  ring

theorem nfPrimePowTestP_spec {O : GOracle} (hO : Level0Spec O) {K : NFData} (hK : K.Valid)
    {p : ℕ} (hp : 1 ≤ p) (x : List ℚ) :
    (((nfPrimePowTestP K p x).run O).isSome = true ↔
      ∃ y : K.field, y ^ p = ⟨eltVal K x, eltVal_mem K x⟩) ∧
    (∀ r, (nfPrimePowTestP K p x).run O = some r →
      (⟨eltVal K r, eltVal_mem K r⟩ : K.field) ^ p = ⟨eltVal K x, eltVal_mem K x⟩) := by
  have hp0 : p ≠ 0 := by omega
  set x' : K.field := ⟨eltVal K x, eltVal_mem K x⟩
  set P : K.field[X] := X ^ p - C x'
  have hPK : (kummerPoly p x).toK K = P := toK_kummerPoly K hp x
  have hmon : P.Monic := monic_X_pow_sub_C x' hp0
  obtain ⟨hfac, hprod⟩ := hO.nfFactor K (kummerPoly p x) hK (by rw [hPK]; exact hmon)
  rw [hPK] at hprod
  have hrun : (nfPrimePowTestP K p x).run O =
      ((ansFactorNF O K (kummerPoly p x)).find? (nfIsDegOne K)).map
        fun lin => TowersField.negList (lin.getD 0 []) := by
    simp only [nfPrimePowTestP, hp0, ↓reduceIte, Prog.run_bind, run_askFactorNF]
    cases (ansFactorNF O K (kummerPoly p x)).find? (nfIsDegOne K) <;> rfl
  have hcoeff0 : ∀ l : NFPoly, (l.toK K).coeff 0 = ⟨eltVal K (l.getD 0 []), eltVal_mem K (l.getD 0 [])⟩ := by
    intro l
    cases l with
    | nil => apply Subtype.ext; simp [NFPoly.toK, eltVal, listToPoly]
    | cons c cs => simp [NFPoly.toK]
  have hlin_eq : ∀ {lin : NFPoly}, (lin.toK K).Monic → (lin.toK K).natDegree = 1 →
      lin.toK K = X - C (- ⟨eltVal K (lin.getD 0 []), eltVal_mem K (lin.getD 0 [])⟩) := by
    intro lin hm1 hd1
    ext i
    match i with
    | 0 => simp [hcoeff0 lin]
    | 1 =>
      have hlc : (lin.toK K).coeff 1 = 1 := by
        simpa [Polynomial.leadingCoeff, hd1] using hm1.leadingCoeff
      simp [hlc]
    | i + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (lin.toK K).natDegree < i + 2)]
      simp [Polynomial.coeff_X]
  have hsound : ∀ r, (nfPrimePowTestP K p x).run O = some r →
      (⟨eltVal K r, eltVal_mem K r⟩ : K.field) ^ p = x' := by
    intro r hr
    rw [hrun] at hr
    cases hfind : (ansFactorNF O K (kummerPoly p x)).find? (nfIsDegOne K) with
    | none => rw [hfind] at hr; cases hr
    | some lin =>
      rw [hfind, Option.map_some, Option.some.injEq] at hr
      subst hr
      have hlin_mem : lin ∈ ansFactorNF O K (kummerPoly p x) := List.mem_of_find?_eq_some hfind
      have hlin_deg1_b : nfIsDegOne K lin = true := List.find?_some hfind
      obtain ⟨hlin_mon, hlin_irr⟩ := hfac lin hlin_mem
      have hlin_deg1 : (lin.toK K).natDegree = 1 :=
        (nfIsDegOne_spec hK hlin_mon hlin_irr).1 hlin_deg1_b
      have hlin_form := hlin_eq hlin_mon hlin_deg1
      have hdvd : lin.toK K ∣ P := by
        rw [← hprod]
        exact List.dvd_prod (List.mem_map_of_mem hlin_mem)
      set y : K.field := ⟨eltVal K (TowersField.negList (lin.getD 0 [])),
        eltVal_mem K (TowersField.negList (lin.getD 0 []))⟩
      have hy_neg : y = - ⟨eltVal K (lin.getD 0 []), eltVal_mem K (lin.getD 0 [])⟩ :=
        Subtype.ext (TowersField.eltVal_neg K (lin.getD 0 []))
      rw [← hy_neg] at hlin_form
      rcases hdvd with ⟨q, hq⟩
      have hev := congrArg (Polynomial.eval y) hq
      rw [hlin_form] at hev
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_mul, sub_self, zero_mul] at hev
      exact sub_eq_zero.1 hev
  refine ⟨⟨?_, ?_⟩, hsound⟩
  · intro his
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 his
    exact ⟨_, hsound r hr⟩
  · rintro ⟨y, hy⟩
    have hdvd_P : X - C y ∣ P := by
      have hs := sub_dvd_pow_sub_pow X (C y) p
      rw [← Polynomial.C_pow, hy] at hs
      exact hs
    rw [← hprod] at hdvd_P
    have hirr_lin : Irreducible (X - C y : K.field[X]) := Polynomial.irreducible_X_sub_C y
    have hprime_lin : Prime (X - C y : K.field[X]) := hirr_lin.prime
    have hdvd_list : ∀ l : List (K.field[X]), X - C y ∣ l.prod → ∃ q ∈ l, X - C y ∣ q := by
      intro l hl
      induction l with
      | nil =>
        simp only [List.prod_nil] at hl
        exact absurd (isUnit_of_dvd_one hl) hprime_lin.not_isUnit
      | cons a as ih =>
        simp only [List.prod_cons] at hl
        rcases hprime_lin.dvd_or_dvd hl with ha | has
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨q, hq, hdvdq⟩ := ih has
          exact ⟨q, List.mem_cons_of_mem a hq, hdvdq⟩
    obtain ⟨gK, hgK_mem, hgK_dvd⟩ := hdvd_list _ hdvd_P
    rw [List.mem_map] at hgK_mem
    obtain ⟨h, hh_mem, rfl⟩ := hgK_mem
    obtain ⟨hh_mon, hh_irr⟩ := hfac h hh_mem
    have h_assoc : Associated (X - C y) (h.toK K) :=
      hirr_lin.associated_of_dvd hh_irr hgK_dvd
    have h_eq : X - C y = h.toK K :=
      Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C y) hh_mon h_assoc
    have hh_deg1 : (h.toK K).natDegree = 1 := by
      rw [← h_eq]; exact Polynomial.natDegree_X_sub_C y
    have hh_b : nfIsDegOne K h = true := (nfIsDegOne_spec hK hh_mon hh_irr).2 hh_deg1
    rw [hrun, Option.isSome_map, Option.isSome_iff_exists]
    by_contra hnone
    cases hf : (ansFactorNF O K (kummerPoly p x)).find? (nfIsDegOne K) with
    | some lin => exact hnone ⟨lin, hf⟩
    | none => exact absurd ((List.find?_eq_none.1 hf) h hh_mem) (by simp [hh_b])

theorem elemAbelianLiftP_spec (O : GOracle) {n : ℕ} (inp : LiftLayerInput n)
    (cands : List (List (Perm (Fin n)))) :
    ∀ G ∈ (elemAbelianLiftP inp cands).run O,
      G.length ≤ n * n ∧ genGroup G ≤ genGroup inp.fullGens := by
  intro G hG
  set pRaw := if inp.primeP < 2 then 2 else inp.primeP
  set p := if pRaw ≤ max 2 n then pRaw else 2
  set homs := (homMuPP n p inp.topGens).run O
  set resPoly := (symPolyNFP inp.f inp.a inp.K_base inp.conjPairs).run O
  set powRoot? := (nfPrimePowTestP inp.K_base p (resPoly.headD [1])).run O
  set eqRows := if inp.conjPairs.isEmpty || powRoot?.isSome then []
    else [List.replicate (homs.reds.length + 1) 1]
  set kerBasis := (modPKernelBasisP p (homs.reds.length + 1) eqRows).run O
  set kumPass := inp.conjPairs.isEmpty || powRoot?.isSome || !kerBasis.isEmpty
  simp only [elemAbelianLiftP, Prog.run_bind, Prog.run_pure', List.mem_flatten] at hG
  obtain ⟨seg, hseg, hGseg⟩ := hG
  rw [Prog.run_mapM, List.mem_map] at hseg
  obtain ⟨Gbot, _, rfl⟩ := hseg
  simp only [Prog.run_bind] at hGseg
  change G ∈ (if (!(isNormalGenP n inp.botGens Gbot).run O || !kumPass) = true then pure [] else do
    let exts ← homs.homVecs.mapM fun χ => do
      let Gext ← adjoinCharLiftP Gbot homs.reds χ
      let subOk ← isSubgroupGenP n Gext inp.fullGens
      pure (if subOk then some Gext else none)
    pure (exts.filterMap id)).run O at hGseg
  by_cases hskip : (!(isNormalGenP n inp.botGens Gbot).run O || !kumPass) = true
  · simp [hskip, Prog.run_pure'] at hGseg
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte, Prog.run_bind, Prog.run_pure'] at hGseg
    rw [List.mem_filterMap] at hGseg
    obtain ⟨Gext, hGext, hOpt⟩ := hGseg
    simp only [id_eq] at hOpt
    subst hOpt
    rw [Prog.run_mapM, List.mem_map] at hGext
    obtain ⟨χ, _, hχ⟩ := hGext
    simp only [Prog.run_bind, Prog.run_pure', Option.ite_none_right_eq_some, Option.some.injEq] at hχ
    have hsub := hχ.1
    rw [isSubgroupGenP_spec] at hsub
    have hadj := adjoinCharLiftP_spec O Gbot homs.reds χ
    rw [hχ.2] at hadj hsub
    exact ⟨hadj.1, hsub⟩

theorem nonabelianPeelFactorsP_spec (O : GOracle) (n : ℕ) (topGens botGens : List (Perm (Fin n))) :
    ∀ fac ∈ (nonabelianPeelFactorsP n topGens botGens).run O,
      fac.length ≤ n * n ∧ genGroup botGens ≤ genGroup fac ∧ genGroup fac ≤ genGroup (botGens ++ topGens) := by
  intro fac hfac
  simp only [nonabelianPeelFactorsP, Prog.run_bind, Prog.run_pure', run_simsReduceP] at hfac
  set reds := tableGens (sims [] topGens)
  have hreds_eq : genGroup reds = genGroup topGens := by
    simpa [run_simsReduceP] using (simsReduceP_spec O topGens).1
  have hreds_sub : genGroup reds ≤ genGroup (botGens ++ topGens) := by
    rw [hreds_eq, genGroup_le_iff]
    intro g hg; exact mem_genGroup_of_mem (List.mem_append_right _ hg)
  have hbot_sub : genGroup botGens ≤ genGroup (botGens ++ topGens) := by
    rw [genGroup_le_iff]; intro g hg; exact mem_genGroup_of_mem (List.mem_append_left _ hg)
  have key : ∀ (l : List (Perm (Fin n))) (init : List (List (Perm (Fin n)))),
      (∀ g ∈ l, g ∈ genGroup (botGens ++ topGens)) →
      (∀ f ∈ init, f.length ≤ n * n ∧ genGroup botGens ≤ genGroup f ∧ genGroup f ≤ genGroup (botGens ++ topGens)) →
      ∀ f ∈ (l.foldlM (fun acc g => do
        let inBot ← memGenP n botGens g
        if inBot then pure acc
        else do
          let nc ← normalClosureP n reds (botGens ++ [g])
          let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
          if seen then pure acc
          else pure (acc ++ [nc])) init).run O,
        f.length ≤ n * n ∧ genGroup botGens ≤ genGroup f ∧ genGroup f ≤ genGroup (botGens ++ topGens) := by
    intro l
    induction l with
    | nil => intro init _ hinit f hf; simpa [Prog.run_pure'] using hinit f hf
    | cons g l ih =>
      intro init hl hinit
      simp only [List.foldlM_cons, Prog.run_bind]
      have hl' : ∀ x ∈ l, x ∈ genGroup (botGens ++ topGens) := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      split_ifs
      · simpa [Prog.run_pure'] using ih init hl' hinit
      · simp only [Prog.run_bind]
        split_ifs
        · simpa [Prog.run_pure'] using ih init hl' hinit
        · refine ih _ hl' fun f hf => ?_
          simp only [Prog.run_pure', List.mem_append, List.mem_singleton] at hf
          rcases hf with hf | rfl
          · exact hinit f hf
          · have hnc := normalClosureP_spec O n reds (botGens ++ [g])
            refine ⟨hnc.2, ?_, ?_⟩
            · rw [hnc.1]
              have hbot_le := genGroup_le_normalClosureGen reds (botGens ++ [g])
              refine le_trans ?_ hbot_le
              rw [genGroup_le_iff]; intro x hx; exact mem_genGroup_of_mem (List.mem_append_left _ hx)
            · rw [hnc.1]
              refine normalClosureGen_le ?_ ?_
              · rw [genGroup_le_iff]
                intro x hx
                rcases List.mem_append.1 hx with hx | hx
                · exact hbot_sub (mem_genGroup_of_mem hx)
                · simp only [List.mem_singleton] at hx; rw [hx]
                  exact hl g List.mem_cons_self
              · intro a ha h hh
                have ha' : a ∈ genGroup (botGens ++ topGens) := hreds_sub ha
                exact (genGroup (botGens ++ topGens)).mul_mem
                  ((genGroup (botGens ++ topGens)).mul_mem ha' hh)
                  ((genGroup (botGens ++ topGens)).inv_mem ha')
  exact key reds [] (fun g hg => hreds_sub (mem_genGroup_of_mem hg)) (fun _ h => by cases h) fac hfac

theorem nonabelianPeelFactorsP_length_le (O : GOracle) (n : ℕ)
    (topGens botGens : List (Perm (Fin n))) :
    ((nonabelianPeelFactorsP n topGens botGens).run O).length ≤ n * n := by
  simp only [nonabelianPeelFactorsP, Prog.run_bind, Prog.run_pure', run_simsReduceP]
  set reds := tableGens (sims [] topGens)
  have hreds_len : reds.length ≤ n * n := by
    simpa [reds, run_simsReduceP] using (simsReduceP_spec O topGens).2
  have key : ∀ (l : List (Perm (Fin n))) (acc : List (List (Perm (Fin n)))),
      ((l.foldlM (fun (acc : List (List (Perm (Fin n)))) g => do
        let inBot ← memGenP n botGens g
        if inBot then pure acc
        else do
          let nc ← normalClosureP n reds (botGens ++ [g])
          let seen ← progAnyM (fun prev => eqGenP n prev nc) acc
          if seen then pure acc
          else pure (acc ++ [nc])) acc).run O).length ≤ acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp only [List.foldlM_nil, Prog.run_pure', Nat.le_add_right]
    | cons g l ih =>
      intro acc
      simp only [List.foldlM_cons, Prog.run_bind, List.length_cons]
      split_ifs
      · exact (ih acc).trans (by omega)
      · simp only [Prog.run_bind]
        split_ifs
        · exact (ih acc).trans (by omega)
        · exact (ih (acc ++ [_])).trans (by simp; omega)
  exact (key reds []).trans (by simpa [List.length_nil, zero_add] using hreds_len)

theorem normalSubgroupInvP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K_base : NFData}
    {conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))}
    (hspec : SymPolyNFSpec f a ℓ K_base conjPairs) :
    let res := (normalSubgroupInvP f a K_base conjPairs).run O
    (res.2.2.toK K_base).Monic ∧
    res.2.2.length = (match conjPairs with | [] => 0 | p :: _ => p.2.length) + 1 := by
  intro res
  simp only [res, normalSubgroupInvP, Prog.run_bind, Prog.run_pure']
  refine ⟨(symPolyNF_spec hO hspec).1, ?_⟩
  simp only [symPolyNFP, Prog.run_bind, Prog.run_pure', Prog.run_mapM, List.length_append,
    List.length_map, List.length_range, List.length_singleton, conjM]
  cases conjPairs <;> rfl

theorem simpleFactorLiftP_spec (O : GOracle) {n : ℕ} (inp : LiftLayerInput n)
    (cands : List (List (Perm (Fin n)))) :
    ∀ G ∈ (simpleFactorLiftP inp cands).run O,
      G.length ≤ n * n ∧ genGroup G ≤ genGroup inp.fullGens := by
  intro G hG
  simp only [simpleFactorLiftP, Prog.run_bind, Prog.run_pure', List.mem_flatten] at hG
  obtain ⟨seg, hseg, hGseg⟩ := hG
  rw [Prog.run_mapM, List.mem_map] at hseg
  obtain ⟨Gbot, _, rfl⟩ := hseg
  simp only [Prog.run_bind] at hGseg
  split_ifs at hGseg
  · simp [Prog.run_pure'] at hGseg
  · simp only [Prog.run_bind, Prog.run_pure', List.mem_filterMap, id_eq] at hGseg
    obtain ⟨Gext, hGext, hOpt⟩ := hGseg
    subst hOpt
    rw [Prog.run_mapM, List.mem_map] at hGext
    obtain ⟨fac, _, hfac⟩ := hGext
    simp only [Prog.run_bind, Prog.run_pure', run_simsReduceP] at hfac
    split_ifs at hfac with hsub
    injection hfac with hGe
    subst hGe
    rw [isSubgroupGenP_spec] at hsub
    have hlen : (tableGens (sims [] (Gbot ++ fac))).length ≤ n * n := by
      simpa [run_simsReduceP] using (simsReduceP_spec O (Gbot ++ fac)).2
    exact ⟨hlen, hsub⟩

theorem case2LiftP_spec (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData)
    (n : ℕ) (H_gens : List (Perm (Fin n)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)))
    (baseCands : List (List (Perm (Fin n))))
    (hbase_sub : ∀ B ∈ baseCands, genGroup B ≤ genGroup H_gens) :
    ∀ G ∈ (case2LiftP f a K_base n H_gens conjPairs baseCands).run O,
      G.length ≤ n * n ∧ genGroup G ≤ genGroup H_gens := by
  intro G hG
  simp only [case2LiftP, Prog.run_bind] at hG
  set chain := (findMinimalNormalChainP n H_gens).run O
  set asc := chain.reverse
  set init := (baseCands.mapM simsReduceP).run O
  have hinit_ok : ∀ B ∈ init, B.length ≤ n * n ∧ genGroup B ≤ genGroup H_gens := by
    intro B hB
    dsimp only [init] at hB
    rw [Prog.run_mapM, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    have hs := simsReduceP_spec O B₀
    rw [run_simsReduceP] at hs ⊢
    refine ⟨hs.2, ?_⟩
    rw [hs.1]
    exact hbase_sub B₀ hB₀
  have hfold : ∀ (pairs : List ((Bool × List (Perm (Fin n))) × (Bool × List (Perm (Fin n)))))
      (cur : List (List (Perm (Fin n)))),
      (∀ B ∈ cur, B.length ≤ n * n ∧ genGroup B ≤ genGroup H_gens) →
      ∀ B ∈ (pairs.foldlM (fun (cur : List (List (Perm (Fin n))))
          (pr : (Bool × List (Perm (Fin n))) × (Bool × List (Perm (Fin n)))) => do
        let prime ← condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2
        let inp : LiftLayerInput n :=
          { f := f, a := a, K_base := K_base, fullGens := H_gens,
            topGens := pr.2.2, botGens := pr.1.2, isElemAb := pr.2.1,
            primeP := prime, conjPairs := conjPairs }
        let nxt ← liftSingleLayerP inp cur
        pure (nxt.take (2 ^ n + baseCands.length + 1))) cur).run O,
        B.length ≤ n * n ∧ genGroup B ≤ genGroup H_gens := by
    intro pairs
    induction pairs with
    | nil => intro cur hcur B hB; simpa [Prog.run_pure'] using hcur B hB
    | cons pr ps ih =>
      intro cur hcur
      rw [List.foldlM_cons, Prog.run_bind]
      refine ih _ fun B hB => ?_
      rw [Prog.run_bind, Prog.run_bind, Prog.run_pure'] at hB
      have hB' := List.mem_of_mem_take hB
      dsimp only [liftSingleLayerP] at hB'
      split_ifs at hB'
      · exact elemAbelianLiftP_spec O
          { f := f, a := a, K_base := K_base, fullGens := H_gens,
            topGens := pr.2.2, botGens := pr.1.2, isElemAb := pr.2.1,
            primeP := (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).run O,
            conjPairs := conjPairs } cur B hB'
      · exact simpleFactorLiftP_spec O
          { f := f, a := a, K_base := K_base, fullGens := H_gens,
            topGens := pr.2.2, botGens := pr.1.2, isElemAb := pr.2.1,
            primeP := (condLayerPrimeP pr.2.1 n pr.2.2 pr.1.2).run O,
            conjPairs := conjPairs } cur B hB'
  exact hfold (asc.zip asc.tail) init hinit_ok G hG

/-- Syntactic size measure of a `LiftLayerInput n` instance. -/
def liftLayerSize {n : ℕ} (inp : LiftLayerInput n) : ℕ :=
  inp.f.natDegree + inSize inp.f inp.a + inp.K_base.size + conjMeasure inp.conjPairs +
    n + inp.fullGens.length + inp.topGens.length + inp.botGens.length +
    Nat.size inp.primeP + 2

theorem cost_elemAbelianLiftP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ {n : ℕ} (inp : LiftLayerInput n) (cands : List (List (Perm (Fin n)))),
      (∀ G ∈ cands, G.length ≤ n * n) →
      (elemAbelianLiftP inp cands).cost O ≤
        K * 2 ^ n * (cands.length + 1) * (liftLayerSize inp) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Kh, hKh⟩ := cost_homMuPP hO
  obtain ⟨Ks, hKs⟩ := symPolyNF_cost hO hA
  obtain ⟨Km, hKm⟩ := cost_modPKernelBasisP hO
  obtain ⟨Kn, hKn⟩ := cost_isNormalGenP hO
  obtain ⟨Ka, hKa⟩ := cost_adjoinCharLiftP hO
  obtain ⟨Kg, hKg⟩ := cost_isSubgroupGenP hO
  obtain ⟨C, hKhC, hKsC, hKmC, hKnC, hKaC, hKgC, hK₀C, hstepC, hC2⟩ :
      ∃ C : ℕ, Kh ≤ C ∧ Ks ≤ C ∧ Km ≤ C ∧ Kn ≤ C ∧ Ka ≤ C ∧ Kg ≤ C ∧
        K₀ ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C := by
    refine ⟨max (max (max Kh Ks) (max Km Kn)) (max (max Ka Kg) (max K₀ (K₀ * 3 ^ K₀))) + 2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
    · exact hstep.trans (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 40 * C * (4 * (C + 2)) ^ C + 4 * C ^ 2 + 20 * C + 20 := ⟨_, rfl⟩
  refine ⟨K, fun {n} inp cands hcands => ?_⟩
  set N := liftLayerSize inp
  have hN1 : 1 ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hN2 : 2 ≤ N := by dsimp only [N, liftLayerSize]; omega
  set pRaw := if inp.primeP < 2 then 2 else inp.primeP
  set p := if pRaw ≤ max 2 n then pRaw else 2
  have hp_le_n : p ≤ max 2 n := by dsimp only [p]; split_ifs <;> omega
  have hp_sz : Nat.size p ≤ Nat.size inp.primeP + 2 := by
    dsimp [p, pRaw]
    split_ifs <;> first
      | exact Nat.le_add_right _ _
      | exact le_trans (by decide : Nat.size 2 ≤ 2) (Nat.le_add_left 2 _)
  set homs := (homMuPP n p inp.topGens).run O
  have hh_spec := homMuPP_spec O n p inp.topGens
  have hh_len : homs.homVecs.length ≤ 2 ^ (n - 1) + 1 := hh_spec.2.2.2.2.2.2.1
  have hr_len : homs.reds.length ≤ n * n := hh_spec.2.1
  have hc1 : (homMuPP n p inp.topGens).cost O ≤ C * 2 ^ C * 2 ^ n * N ^ C := by
    have hlen : n + inp.topGens.length + Nat.size p + 2 ≤ 2 * N := by
      dsimp only [N, liftLayerSize]; omega
    have hpow := (Nat.pow_le_pow_left hlen Kh).trans (Nat.pow_le_pow_right (by omega) hKhC)
    rw [mul_pow] at hpow
    calc (homMuPP n p inp.topGens).cost O
        ≤ Kh * 2 ^ n * (n + inp.topGens.length + Nat.size p + 2) ^ Kh := hKh n p inp.topGens
      _ ≤ C * 2 ^ n * (2 ^ C * N ^ C) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hKhC) hpow
      _ = C * 2 ^ C * 2 ^ n * N ^ C := by
          generalize (2 ^ n) = A; generalize (2 ^ C) = B; generalize (N ^ C) = D; ring
  set resPoly := (symPolyNFP inp.f inp.a inp.K_base inp.conjPairs).run O
  have hsym := hKs inp.f inp.a inp.K_base inp.conjPairs
  have hsym_arg : inp.f.natDegree + inSize inp.f inp.a + inp.K_base.size + conjMeasure inp.conjPairs + 2 ≤ N := by
    dsimp only [N, liftLayerSize]; omega
  have hres_sz : resPoly.size ≤ C * N ^ C :=
    hsym.1.trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left hsym_arg Ks).trans
      (Nat.pow_le_pow_right hN1 hKsC)))
  have hc2 : (symPolyNFP inp.f inp.a inp.K_base inp.conjPairs).cost O ≤ C * N ^ C :=
    hsym.2.trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left hsym_arg Ks).trans
      (Nat.pow_le_pow_right hN1 hKsC)))
  set leadCoeff : List ℚ := resPoly.headD [1]
  have hlead_sz : listSize leadCoeff ≤ resPoly.size + 4 := by
    dsimp only [leadCoeff]
    cases resPoly with
    | nil =>
      have hls : listSize ([1] : List ℚ) = 5 := by simp [listSize, ratSize, bitLen]
      have hsz : (NFPoly.size ([] : NFPoly)) = 1 := by simp [NFPoly.size]
      simp [hls, hsz]
    | cons x xs =>
      simp only [List.headD_cons, NFPoly.size, List.map_cons, List.sum_cons]
      omega
  have hc3 : (nfPrimePowTestP inp.K_base p leadCoeff).cost O ≤ C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) := by
    unfold nfPrimePowTestP
    by_cases hp0 : p = 0
    · simp [hp0, Prog.cost_pure']
    · simp only [hp0, ↓reduceIte, Prog.cost_bind, cost_askFactorNF, run_askFactorNF]
      have htail_c : (match (ansFactorNF O inp.K_base (kummerPoly p leadCoeff)).find? (nfIsDegOne inp.K_base) with
          | none => (pure none : GProg (Option (List ℚ)))
          | some lin => pure (some (TowersField.negList (lin.getD 0 [])))).cost O = 0 := by
        cases (ansFactorNF O inp.K_base (kummerPoly p leadCoeff)).find? (nfIsDegOne inp.K_base) <;> rfl
      rw [htail_c, add_zero]
      have hkum_sz : (kummerPoly p leadCoeff).size ≤ listSize leadCoeff + p + 12 := by
        have hneg_sz : listSize (TowersField.negList leadCoeff) = listSize leadCoeff := by
          simp only [TowersField.negList, listSize, List.map_map]
          refine congrArg (fun l : List ℕ => l.sum + 1) (List.map_congr_left fun q _ => ?_)
          simp [ratSize, Rat.neg_num, Rat.neg_den, bitLen, Int.natAbs_neg]
        have hrep_sz : ((List.replicate (p - 1) ([] : List ℚ)).map listSize).sum = p - 1 := by
          rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
          have hls0 : listSize ([] : List ℚ) = 1 := rfl
          rw [hls0, mul_one]
        have hls1 : listSize ([1] : List ℚ) = 5 := by simp [listSize, ratSize, bitLen]
        simp only [kummerPoly, hp0, ↓reduceIte, NFPoly.size, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, hneg_sz, hrep_sz, hls1]
        omega
      have hK_N : inp.K_base.size ≤ N := by dsimp only [N, liftLayerSize]; omega
      have hp_N : p ≤ N := by dsimp only [N, liftLayerSize]; omega
      have hN_C : N ≤ N ^ C := Nat.le_self_pow (by omega) N
      have h1_NC : 1 ≤ N ^ C := Nat.one_le_pow _ _ hN1
      have hNC_C : N ^ C ≤ C * N ^ C := Nat.le_mul_of_pos_left _ (by omega)
      have hsz_le : inp.K_base.size + (kummerPoly p leadCoeff).size ≤ 3 * C * N ^ C + 20 := by
        calc inp.K_base.size + (kummerPoly p leadCoeff).size
            ≤ N ^ C + ((C * N ^ C + 4) + N ^ C + 12) := by omega
          _ ≤ C * N ^ C + (C * N ^ C + C * N ^ C + 20) := by omega
          _ = 3 * C * N ^ C + 20 := by ring
      have hq_sz : (Query.factorNF inp.K_base (kummerPoly p leadCoeff)).size + 2 ≤ 3 * C * N ^ C + 22 := by
        simpa [Query.size] using Nat.add_le_add_right hsz_le 2
      have h2C : 4 ≤ N ^ C := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ N ^ 2 := Nat.pow_le_pow_left hN2 2
          _ ≤ N ^ C := Nat.pow_le_pow_right hN1 hC2
      have h22 : 3 * C * N ^ C + 22 ≤ 4 * (C + 2) * N ^ C := by
        have : 22 ≤ 8 * N ^ C := by omega
        calc 3 * C * N ^ C + 22 ≤ 3 * C * N ^ C + 8 * N ^ C := by omega
          _ ≤ 4 * C * N ^ C + 8 * N ^ C := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
          _ = 4 * (C + 2) * N ^ C := by ring
      have hpow : ((Query.factorNF inp.K_base (kummerPoly p leadCoeff)).size + 2) ^ K₀ ≤
          (4 * (C + 2) * N ^ C) ^ C :=
        (Nat.pow_le_pow_left (hq_sz.trans h22) K₀).trans
          (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h1_NC) hK₀C)
      rw [mul_pow, ← pow_mul] at hpow
      have hCC : C * C = C ^ 2 := (sq C).symm
      calc O.cost (.factorNF inp.K_base (kummerPoly p leadCoeff))
          ≤ K₀ * ((Query.factorNF inp.K_base (kummerPoly p leadCoeff)).size + 2) ^ K₀ := hK₀ _
        _ ≤ C * ((4 * (C + 2)) ^ C * N ^ (C * C)) := Nat.mul_le_mul hK₀C hpow
        _ = C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) := by rw [hCC, Nat.mul_assoc]
  have hn_N : n ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hbot_N : inp.botGens.length ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hfull_N : inp.fullGens.length ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hprime_N : Nat.size inp.primeP ≤ N := by dsimp only [N, liftLayerSize]; omega
  have hN_N2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
  have h1_N2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
  have hnn_N2 : n * n ≤ N ^ 2 := (Nat.mul_le_mul hn_N hn_N).trans_eq (sq N).symm
  set eqRows := if inp.conjPairs.isEmpty || ((nfPrimePowTestP inp.K_base p leadCoeff).run O).isSome
    then ([] : List (List ℕ)) else [List.replicate (homs.reds.length + 1) 1]
  have hc4 : (modPKernelBasisP p (homs.reds.length + 1) eqRows).cost O ≤ C * (4 * N ^ 2) ^ C := by
    have h4N2 : 4 ≤ N ^ 2 := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ N ^ 2 := Nat.pow_le_pow_left hN2 2
    have heq_len : eqRows.length ≤ 1 := by dsimp [eqRows]; split_ifs <;> simp
    have hlen : eqRows.length + (homs.reds.length + 1) + Nat.size p + 2 ≤ 4 * N ^ 2 := by
      omega
    exact (hKm p (homs.reds.length + 1) eqRows).trans (Nat.mul_le_mul hKmC
      ((Nat.pow_le_pow_left hlen Km).trans (Nat.pow_le_pow_right (by omega) hKmC)))
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
  have hh_2n : homs.homVecs.length ≤ 3 * 2 ^ n := by
    cases n with
    | zero => simp at hh_len ⊢; omega
    | succ n' =>
      have h1' : 1 ≤ 2 ^ n' := Nat.one_le_pow _ _ (by omega)
      simp only [Nat.add_one_sub_one, pow_succ] at hh_len ⊢
      omega
  set kerBasis := (modPKernelBasisP p (homs.reds.length + 1) eqRows).run O
  set kumPass := inp.conjPairs.isEmpty || ((nfPrimePowTestP inp.K_base p leadCoeff).run O).isSome || !kerBasis.isEmpty
  have hc5 : (cands.mapM fun Gbot => do
      let isNorm ← isNormalGenP n inp.botGens Gbot
      if !isNorm || !kumPass then pure []
      else do
        let exts ← homs.homVecs.mapM fun χ => do
          let Gext ← adjoinCharLiftP Gbot homs.reds χ
          let subOk ← isSubgroupGenP n Gext inp.fullGens
          pure (if subOk then some Gext else none)
        pure (exts.filterMap id)).cost O ≤
      cands.length * (14 * C * 2 ^ n * (4 * N ^ 2) ^ C) := by
    refine (cost_mapM_le O _ cands fun Gbot hGbot => ?_).trans (le_rfl)
    have hGl := hcands Gbot hGbot
    simp only [Prog.cost_bind]
    have hn_cost : (isNormalGenP n inp.botGens Gbot).cost O ≤ C * (4 * N ^ 2) ^ C := by
      have hlen : n + inp.botGens.length + Gbot.length + 2 ≤ 4 * N ^ 2 := by omega
      exact (hKn n inp.botGens Gbot).trans (Nat.mul_le_mul hKnC
        ((Nat.pow_le_pow_left hlen Kn).trans (Nat.pow_le_pow_right (by omega) hKnC)))
    have hinner : (if !(isNormalGenP n inp.botGens Gbot).run O || !kumPass then (pure ([] : List (List (Perm (Fin n)))) : GProg _)
        else do
          let exts ← homs.homVecs.mapM fun χ => do
            let Gext ← adjoinCharLiftP Gbot homs.reds χ
            let subOk ← isSubgroupGenP n Gext inp.fullGens
            pure (if subOk then some Gext else none)
          pure (exts.filterMap id)).cost O ≤
        12 * C * 2 ^ n * (4 * N ^ 2) ^ C := by
      split_ifs
      · simp
      · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        have hstep_chi : ∀ χ ∈ homs.homVecs,
            ((do
              let Gext ← adjoinCharLiftP Gbot homs.reds χ
              let subOk ← isSubgroupGenP n Gext inp.fullGens
              pure (if subOk = true then some Gext else none) : GProg _)).cost O ≤
              2 * C * (4 * N ^ 2) ^ C := by
          intro χ hχ
          simp only [Prog.cost_bind]
          have hr_len' : (tableGens (sims [] inp.topGens)).length ≤ n * n := by
            simpa [run_simsReduceP] using (simsReduceP_spec O inp.topGens).2
          have hvec_len : χ.length ≤ n * n := by
            simp only [homs, homMuPP, Prog.run_bind, run_simsReduceP] at hχ
            split_ifs at hχ
            · cases hχ
            · simp only [Prog.run_pure', List.mem_singleton] at hχ; subst hχ
              rw [List.length_replicate]; exact hr_len'
            · simp only [Prog.run_bind, Prog.run_pure', List.mem_map] at hχ
              obtain ⟨t, _, rfl⟩ := hχ
              simpa [List.length_map] using hr_len'
          have hn2_N2 : n + 2 ≤ N ^ 2 :=
            (by dsimp only [N, liftLayerSize]; omega : n + 2 ≤ N).trans hN_N2
          have ha_c : (adjoinCharLiftP Gbot homs.reds χ).cost O ≤ C * (4 * N ^ 2) ^ C := by
            have hlen : n + Gbot.length + homs.reds.length + χ.length + 2 ≤ 4 * N ^ 2 := by omega
            exact (hKa n Gbot homs.reds χ).trans (Nat.mul_le_mul hKaC
              ((Nat.pow_le_pow_left hlen Ka).trans (Nat.pow_le_pow_right (by omega) hKaC)))
          have hGext_len : ((adjoinCharLiftP Gbot homs.reds χ).run O).length ≤ n * n :=
            (adjoinCharLiftP_spec O Gbot homs.reds χ).1
          have hg_c : (isSubgroupGenP n ((adjoinCharLiftP Gbot homs.reds χ).run O) inp.fullGens).cost O ≤
              C * (4 * N ^ 2) ^ C := by
            have hlen : n + ((adjoinCharLiftP Gbot homs.reds χ).run O).length + inp.fullGens.length + 2 ≤ 4 * N ^ 2 := by
              omega
            exact (hKg n _ inp.fullGens).trans (Nat.mul_le_mul hKgC
              ((Nat.pow_le_pow_left hlen Kg).trans (Nat.pow_le_pow_right (by omega) hKgC)))
          have hif0 : (pure (if (isSubgroupGenP n ((adjoinCharLiftP Gbot homs.reds χ).run O) inp.fullGens).run O = true
              then some ((adjoinCharLiftP Gbot homs.reds χ).run O)
              else (none : Option (List (Perm (Fin n))))) :
              GProg (Option (List (Perm (Fin n))))).cost O = 0 := by simp [Prog.cost_pure']
          rw [hif0, add_zero]
          calc (adjoinCharLiftP Gbot homs.reds χ).cost O +
                (isSubgroupGenP n ((adjoinCharLiftP Gbot homs.reds χ).run O) inp.fullGens).cost O
              ≤ C * (4 * N ^ 2) ^ C + C * (4 * N ^ 2) ^ C := Nat.add_le_add ha_c hg_c
            _ = 2 * C * (4 * N ^ 2) ^ C := by ring
        calc (homs.homVecs.mapM fun χ => do
              let Gext ← adjoinCharLiftP Gbot homs.reds χ
              let subOk ← isSubgroupGenP n Gext inp.fullGens
              pure (if subOk = true then some Gext else none)).cost O
            ≤ homs.homVecs.length * (2 * C * (4 * N ^ 2) ^ C) :=
              cost_mapM_le O _ homs.homVecs hstep_chi
          _ ≤ (3 * 2 ^ n) * (2 * C * (4 * N ^ 2) ^ C) := Nat.mul_le_mul_right _ hh_2n
          _ = 6 * C * 2 ^ n * (4 * N ^ 2) ^ C := by ring
          _ ≤ 12 * C * 2 ^ n * (4 * N ^ 2) ^ C := by
              have h612 : 6 ≤ 12 := by decide
              calc 6 * C * 2 ^ n * (4 * N ^ 2) ^ C
                  = 6 * (C * 2 ^ n * (4 * N ^ 2) ^ C) := by ring
                _ ≤ 12 * (C * 2 ^ n * (4 * N ^ 2) ^ C) := Nat.mul_le_mul_right _ h612
                _ = 12 * C * 2 ^ n * (4 * N ^ 2) ^ C := by ring
    have hadd_i : C * (4 * N ^ 2) ^ C ≤ 2 * C * 2 ^ n * (4 * N ^ 2) ^ C := by
      calc C * (4 * N ^ 2) ^ C ≤ 2 ^ n * (C * (4 * N ^ 2) ^ C) := Nat.le_mul_of_pos_left _ h2n
        _ ≤ 2 * (2 ^ n * (C * (4 * N ^ 2) ^ C)) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 * C * 2 ^ n * (4 * N ^ 2) ^ C := by ring
    calc (isNormalGenP n inp.botGens Gbot).cost O +
          (if !(isNormalGenP n inp.botGens Gbot).run O || !kumPass then (pure ([] : List (List (Perm (Fin n)))) : GProg _)
           else do
             let exts ← homs.homVecs.mapM fun χ => do
               let Gext ← adjoinCharLiftP Gbot homs.reds χ
               let subOk ← isSubgroupGenP n Gext inp.fullGens
               pure (if subOk then some Gext else none)
             pure (exts.filterMap id)).cost O
        ≤ C * (4 * N ^ 2) ^ C + 12 * C * 2 ^ n * (4 * N ^ 2) ^ C := Nat.add_le_add hn_cost hinner
      _ ≤ 2 * C * 2 ^ n * (4 * N ^ 2) ^ C + 12 * C * 2 ^ n * (4 * N ^ 2) ^ C := by omega
      _ = 14 * C * 2 ^ n * (4 * N ^ 2) ^ C := by ring
  have hsc : O.cost (.prim .step) ≤ C := hstepC
  have hc6 : (stepsLinP (((cands.mapM fun Gbot => do
      let isNorm ← isNormalGenP n inp.botGens Gbot
      if !isNorm || !kumPass then pure []
      else do
        let exts ← homs.homVecs.mapM fun χ => do
          let Gext ← adjoinCharLiftP Gbot homs.reds χ
          let subOk ← isSubgroupGenP n Gext inp.fullGens
          pure (if subOk then some Gext else none)
        pure (exts.filterMap id)).run O).length + cands.length + homs.homVecs.length + 1)).cost O ≤
      5 * C * 2 ^ n * (cands.length + 1) * N ^ 2 := by
    refine (cost_stepsLinP_le O _).trans ?_
    have hmap_len : ((cands.mapM fun Gbot => do
        let isNorm ← isNormalGenP n inp.botGens Gbot
        if !isNorm || !kumPass then pure []
        else do
          let exts ← homs.homVecs.mapM fun χ => do
            let Gext ← adjoinCharLiftP Gbot homs.reds χ
            let subOk ← isSubgroupGenP n Gext inp.fullGens
            pure (if subOk then some Gext else none)
          pure (exts.filterMap id)).run O).length = cands.length := by
      rw [Prog.run_mapM, List.length_map]
    rw [hmap_len]
    have h1 : cands.length + cands.length + homs.homVecs.length + 1 ≤ 5 * 2 ^ n * (cands.length + 1) := by
      have ha1 : cands.length + cands.length + 1 ≤ 2 * (cands.length + 1) := by omega
      have ha2 : 2 * (cands.length + 1) ≤ 2 * 2 ^ n * (cands.length + 1) := by
        calc 2 * (cands.length + 1) ≤ 2 ^ n * (2 * (cands.length + 1)) := Nat.le_mul_of_pos_left _ h2n
          _ = 2 * 2 ^ n * (cands.length + 1) := by ring
      have hb1 : homs.homVecs.length ≤ 3 * 2 ^ n * (cands.length + 1) :=
        hh_2n.trans (Nat.le_mul_of_pos_right _ (by omega))
      calc cands.length + cands.length + homs.homVecs.length + 1
          ≤ 2 * 2 ^ n * (cands.length + 1) + 3 * 2 ^ n * (cands.length + 1) := by omega
        _ = 5 * 2 ^ n * (cands.length + 1) := by ring
    calc (cands.length + cands.length + homs.homVecs.length + 1) * O.cost (.prim .step)
        ≤ (5 * 2 ^ n * (cands.length + 1)) * C := Nat.mul_le_mul h1 hsc
      _ ≤ 5 * C * 2 ^ n * (cands.length + 1) * N ^ 2 := by
          calc (5 * 2 ^ n * (cands.length + 1)) * C
              = 5 * C * 2 ^ n * (cands.length + 1) * 1 := by ring
            _ ≤ 5 * C * 2 ^ n * (cands.length + 1) * N ^ 2 := by gcongr
  have h4C_eq : (4 * N ^ 2) ^ C = 4 ^ C * N ^ (2 * C) := by rw [mul_pow, ← pow_mul]
  have h4_le : 4 ^ C ≤ (4 * (C + 2)) ^ C := Nat.pow_le_pow_left (by omega) C
  have h2_le : 2 ^ C ≤ (4 * (C + 2)) ^ C := Nat.pow_le_pow_left (by omega) C
  have h4pos : 1 ≤ (4 * (C + 2)) ^ C := Nat.one_le_pow _ _ (by omega)
  have hC_C2 : C ≤ C ^ 2 := by
    have : C ≤ C * C := Nat.le_mul_of_pos_right C (by omega)
    exact this.trans_eq (sq C).symm
  have heK : 2 * C ^ 2 + 2 ≤ K := by
    have hP : 1 ≤ 40 * C * (4 * (C + 2)) ^ C := Nat.mul_pos (by omega) h4pos
    rw [hK_eq]; omega
  have heC : C ≤ K := (by omega : C ≤ 2 * C ^ 2 + 2).trans heK
  have heC2 : C ^ 2 ≤ K := (by omega : C ^ 2 ≤ 2 * C ^ 2 + 2).trans heK
  have he2C : 2 * C ≤ K := (by omega : 2 * C ≤ 2 * C ^ 2 + 2).trans heK
  have he2 : 2 ≤ K := (by omega : 2 ≤ 2 * C ^ 2 + 2).trans heK
  have hpC : N ^ C ≤ N ^ K := Nat.pow_le_pow_right hN1 heC
  have hpC2 : N ^ (C ^ 2) ≤ N ^ K := Nat.pow_le_pow_right hN1 heC2
  have hp2C : N ^ (2 * C) ≤ N ^ K := Nat.pow_le_pow_right hN1 he2C
  have hp2 : N ^ 2 ≤ N ^ K := Nat.pow_le_pow_right hN1 he2
  have hcost_le : (elemAbelianLiftP inp cands).cost O ≤
      C * 2 ^ C * 2 ^ n * N ^ C + (C * N ^ C + (C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) +
        (C * (4 * N ^ 2) ^ C + (cands.length * (14 * C * 2 ^ n * (4 * N ^ 2) ^ C) +
          5 * C * 2 ^ n * (cands.length + 1) * N ^ 2)))) := by
    dsimp only [elemAbelianLiftP]
    rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind,
      Prog.cost_bind, Prog.cost_pure', add_zero]
    exact Nat.add_le_add hc1 (Nat.add_le_add hc2 (Nat.add_le_add hc3
      (Nat.add_le_add hc4 (Nat.add_le_add hc5 hc6))))
  have ha : C * 2 ^ C * 2 ^ n * N ^ C ≤ C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
    have h1 : C * 2 ^ C * 2 ^ n * N ^ C ≤ C * (4 * (C + 2)) ^ C * 2 ^ n * N ^ K :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C h2_le)) hpC
    have h2 : C * (4 * (C + 2)) ^ C * 2 ^ n ≤ C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hb : C * N ^ C ≤ C * 2 ^ n * (cands.length + 1) * N ^ K := by
    have h_mul : 1 ≤ 2 ^ n * (cands.length + 1) := Nat.mul_pos h2n (by omega)
    calc C * N ^ C ≤ C * N ^ K := Nat.mul_le_mul_left C hpC
      _ ≤ C * ((2 ^ n * (cands.length + 1)) * N ^ K) := Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ h_mul)
      _ = C * 2 ^ n * (cands.length + 1) * N ^ K := by ring
  have hc : C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) ≤
      C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
    have h_mul : 1 ≤ 2 ^ n * (cands.length + 1) := Nat.mul_pos h2n (by omega)
    calc C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) ≤ C * (4 * (C + 2)) ^ C * N ^ K := Nat.mul_le_mul_left _ hpC2
      _ ≤ C * (4 * (C + 2)) ^ C * ((2 ^ n * (cands.length + 1)) * N ^ K) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h_mul)
      _ = C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by ring
  have hd : C * (4 * N ^ 2) ^ C ≤
      C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
    have h_mul : 1 ≤ 2 ^ n * (cands.length + 1) := Nat.mul_pos h2n (by omega)
    have h24 : (4 * N ^ 2) ^ C ≤ (4 * (C + 2)) ^ C * N ^ K := by
      rw [mul_pow, ← pow_mul]
      exact Nat.mul_le_mul h4_le hp2C
    calc C * (4 * N ^ 2) ^ C ≤ C * ((4 * (C + 2)) ^ C * N ^ K) := Nat.mul_le_mul_left C h24
      _ ≤ C * ((4 * (C + 2)) ^ C * ((2 ^ n * (cands.length + 1)) * N ^ K)) :=
          Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h_mul))
      _ = C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by ring
  have he : cands.length * (14 * C * 2 ^ n * (4 * N ^ 2) ^ C) ≤
      14 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by
    rw [h4C_eq]
    calc cands.length * (14 * C * 2 ^ n * (4 ^ C * N ^ (2 * C)))
        ≤ (cands.length + 1) * (14 * C * 2 ^ n * ((4 * (C + 2)) ^ C * N ^ K)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul h4_le hp2C))
      _ = 14 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K := by ring
  have hf : 5 * C * 2 ^ n * (cands.length + 1) * N ^ 2 ≤ 5 * C * 2 ^ n * (cands.length + 1) * N ^ K :=
    Nat.mul_le_mul_left _ hp2
  have hsum_eq : C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K +
        (C * 2 ^ n * (cands.length + 1) * N ^ K +
        (C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K +
        (C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K +
        (14 * C * (4 * (C + 2)) ^ C * 2 ^ n * (cands.length + 1) * N ^ K +
         5 * C * 2 ^ n * (cands.length + 1) * N ^ K)))) =
      (17 * C * (4 * (C + 2)) ^ C + 6 * C) * 2 ^ n * (cands.length + 1) * N ^ K := by
    generalize ((4 * (C + 2)) ^ C) = P4; generalize (2 ^ n) = R; generalize (cands.length + 1) = L; generalize (N ^ K) = NK
    ring
  have hcoeff : 17 * C * (4 * (C + 2)) ^ C + 6 * C ≤ K := by
    have h17 : 17 * C * (4 * (C + 2)) ^ C ≤ 40 * C * (4 * (C + 2)) ^ C := by
      have : 17 * (C * (4 * (C + 2)) ^ C) ≤ 40 * (C * (4 * (C + 2)) ^ C) :=
        Nat.mul_le_mul_right _ (by decide)
      calc 17 * C * (4 * (C + 2)) ^ C = 17 * (C * (4 * (C + 2)) ^ C) := by ring
        _ ≤ 40 * (C * (4 * (C + 2)) ^ C) := this
        _ = 40 * C * (4 * (C + 2)) ^ C := by ring
    rw [hK_eq]
    generalize (40 * C * (4 * (C + 2)) ^ C) = P40 at h17 ⊢
    omega
  exact hcost_le.trans ((Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hc
    (Nat.add_le_add hd (Nat.add_le_add he hf))))).trans
    (hsum_eq.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)))))

end SpecsAndBaseCosts

end GaloisGroups.E2E.Primitive
