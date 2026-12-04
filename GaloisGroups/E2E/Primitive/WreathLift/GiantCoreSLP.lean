import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBSGS
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreDAG
import GaloisGroups.E2E.Core.PairCheck
import GaloisGroups.E2E.Core.LabApprox
import GaloisGroups.E2E.Core.TransCost
import GaloisGroups.E2E.Core.StableSep
import GaloisGroups.E2E.Main.GroupOrder

/-!
# Giant-Core Tree SLP Algorithm and Certified Separation Oracles (`O2_GiantCoreTree.md` Theorem 2.4)

This module provides:
1. Certified separating-integer oracles (`sepPairsRelabelP`, `sepFromOneP`, `sepDistinctSLPsP`,
   `findSepIntP`), all verified `#assert_computable`, with complete soundness/completeness and
   polynomial-in-`(M, slpΔ, inSize f a)` cost bounds.
2. The full fueled Giant-Core Tree recursion (`giantCoreRecP`, `giantCoreSLPBndP`, `giantCoreSLPP`),
   zero `partial`, all verified `#assert_computable`, supporting both `H = GalLab f ℓ`
   (`giantCoreSLPP`, `orbitBound = 1`) and arbitrary subgroups `H ≤ GalLab f ℓ` with index bound
   `orbitBound` (`giantCoreSLPBndP`, for `Case2Abelian` and `Case2Simple`).
3. Structural `RootTree.internalNodes` lemmas bounding total recursion calls by `3 * n`.

The full inductive correctness, potential-conservation, circuit/height/Lipschitz bounds, and
`2^{O(n)} poly(inSize f a)` cost theorem live in `WreathLift/GiantCoreSpec.lean`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Certified separation oracles (`sepPairsRelabelP`, `sepFromOneP`, `sepDistinctSLPsP`) -/

section SeparationOracles

/-- Separation exponent for a conjugate-closed orbit of size at most `M` with SLP exponent `Δ`. -/
def sepK (f : ℤ[X]) (M Δ : ℕ) : ℕ :=
  (Δ * (polySize f + 2) + 2) * (M + 1) ^ 2

/-- Required root approximation precision for certified separation testing. -/
def sepPrecOf (f : ℤ[X]) (M Δ : ℕ) : ℕ :=
  sepK f M Δ + 3 + Δ * (polySize f + 4)

/-- Check that every pair `(u, v) ∈ ps` has squared distance strictly greater than `θ`.

Uncharged local steps: none beyond `distSqP` and `qleP` on each pair. -/
def checkPairsDistP (θ : ℚ) (ps : List ((ℚ × ℚ) × (ℚ × ℚ))) : GProg Bool :=
  ps.foldlM (fun ok p => do
    let d ← distSqP p.1 p.2
    let b ← qleP d θ
    pure (ok && !b)) true

/-- Certified test that `slpVal ℓ (E.relabel p.1) ≠ slpVal ℓ (E.relabel p.2)` for every
`p ∈ pairs`, assuming the `GalLab f ℓ`-orbit of `slpVal ℓ E` has cardinality at most `M`.

Uncharged local steps: `SLP.evalApprox` on `2 * pairs.length` relabellings of `E`
(`O(pairs.length * E.size)` rounded arithmetic ops, charged by `stepsLinP`). -/
def sepPairsRelabelP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (E : SLP f.natDegree)
    (pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))) : GProg Bool := do
  let Δ := slpΔ E
  let K := sepK f M Δ
  let P := sepPrecOf f M Δ
  let c ← labApproxP f a P
  let y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  stepsLinP ((pairs.length + 1) * (E.size + 1) + 1)
  let ps := pairs.map fun p =>
    ((E.relabel p.1).evalApprox P y, (E.relabel p.2).evalApprox P y)
  let θ ← powQP (1 / 4) (K + 1)
  checkPairsDistP θ ps

/-- Certified test that `slpVal ℓ (E.relabel g) ≠ slpVal ℓ E` for every `g ∈ testPerms`. -/
def sepFromOneP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (E : SLP f.natDegree)
    (testPerms : List (Perm (Fin f.natDegree))) : GProg Bool :=
  sepPairsRelabelP f a M E (testPerms.map fun g => (1, g))

/-- Certified test that the list `Es` of SLPs has pairwise distinct values `slpVal ℓ (Es[i])`,
assuming the union of their `GalLab f ℓ`-orbits has cardinality at most `M`.

Uncharged local steps: `SLP.evalApprox` on each `E ∈ Es` (charged by `stepsLinP`). -/
def sepDistinctSLPsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (Es : List (SLP f.natDegree)) :
    GProg Bool := do
  let Δ := (Es.map slpΔ).foldr max 1
  let K := sepK f M Δ
  let P := sepPrecOf f M Δ
  let c ← labApproxP f a P
  let y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  stepsLinP ((Es.map SLP.size).sum + 1)
  let vals := Es.map fun E => E.evalApprox P y
  let θ ← powQP (1 / 4) (K + 1)
  pairCheckP θ vals

/-- Deterministic integer search over `[start, start + bound]` for the first integer satisfying `test`. -/
def findSepIntAux (test : ℤ → GProg Bool) (fallback : ℤ) : ℕ → ℕ → GProg ℤ
  | _, 0 => pure fallback
  | cur, rem + 1 => do
    let ok ← test (cur : ℤ)
    if ok then pure (cur : ℤ) else findSepIntAux test fallback (cur + 1) rem

/-- Deterministic search over `start, start + 1, …, start + bound` (total `bound + 1` candidates). -/
def findSepIntP (start bound : ℕ) (test : ℤ → GProg Bool) : GProg ℤ :=
  findSepIntAux test (start : ℤ) start (bound + 1)

/-- info: GaloisGroups.E2E.Primitive.checkPairsDistP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.checkPairsDistP

/-- info: GaloisGroups.E2E.Primitive.sepPairsRelabelP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.sepPairsRelabelP

/-- info: GaloisGroups.E2E.Primitive.sepFromOneP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.sepFromOneP

/-- info: GaloisGroups.E2E.Primitive.sepDistinctSLPsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.sepDistinctSLPsP

/-- info: GaloisGroups.E2E.Primitive.findSepIntP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findSepIntP

end SeparationOracles

/-! ## 2. Giant-Core Tree Recursion (`GiantCoreOut`, `giantCoreRecP`, `giantCoreSLPBndP`, `giantCoreSLPP`) -/

section GiantCoreAlgorithm

mutual
/-- Count of internal (non-leaf) nodes in a `RootTree n`. -/
def RootTree.internalNodes {n : ℕ} : RootTree n → ℕ
  | .leaf _ => 0
  | .node cs => 1 + RootTree.internalNodesList cs

/-- Sum of internal node counts across a list of subtrees. -/
def RootTree.internalNodesList {n : ℕ} : List (RootTree n) → ℕ
  | [] => 0
  | c :: cs => c.internalNodes + RootTree.internalNodesList cs
end

/-- Output of `giantCoreRecP` / `giantCoreSLPBndP` / `giantCoreSLPP` (`O2_GiantCoreTree.md` Theorem 2.4). -/
structure GiantCoreOut (n : ℕ) : Type where
  uGens : List (Perm (Fin n))
  cosets : List (Perm (Fin n))
  zSLP : Option (SLP n)
  tree : RootTree n

/-- Extract the SLP from `GiantCoreOut`: `z` if `U < H`, or the constant `1` SLP if `U = H`. -/
def GiantCoreOut.zSLPOf {n : ℕ} (out : GiantCoreOut n) : SLP n :=
  out.zSLP.getD (slpConstOne n)

/-- Search for `t ∈ {0, …, r^3}` making the block products `∏_{x ∈ L_j} (t - X_x)` pairwise distinct,
returning the shared gate list, output indices, and chosen integer `t`. -/
def findBlockProdsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (Ls : List (List (Fin f.natDegree))) (r : ℕ) :
    GProg (List (SLPGate f.natDegree) × List ℕ × ℤ) := do
  let t ← findSepIntP 0 (r ^ 3) fun t =>
    sepDistinctSLPsP f a M (Ls.map (blockProdAtSLP f.natDegree t))
  let (gs, idxs) := emitBlockProds f.natDegree t Ls
  pure (gs, idxs, t)

/-- Combine two SLPs `z₁` and `z₂` into `z₁ + μ * z₂` with `μ ∈ {1, …, nonTrivCosets.length + 1}`
separating `nonTrivCosets` from `1`. -/
def combineSLPsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (z₁ z₂ : SLP f.natDegree)
    (nonTrivCosets : List (Perm (Fin f.natDegree))) : GProg (SLP f.natDegree) := do
  let μ ← findSepIntP 1 nonTrivCosets.length fun μ =>
    sepFromOneP f a M (slpAddConstMul z₁ z₂ μ) nonTrivCosets
  pure (slpAddConstMul z₁ z₂ μ)

/-- Build the `d` block-transporting representatives `blockReps : Fin d → Perm (Fin n)` from the
orbit `childOrb` returned by `stabChildP`. -/
def blockRepsFromOrb {n d : ℕ} (childOrb : List (Fin d × Perm (Fin n))) :
    Fin d → Perm (Fin n) :=
  fun j =>
    match childOrb.find? fun p => decide (p.1 = j) with
    | some p => p.2
    | none => 1

/-- Cross-bucket pairs `((g_j * c₁), (g_k * c₂))` for `j < k` and `c₁, c₂ ∈ u0Cosets`,
used to choose `μ₀` making the `d` coset buckets of `z₀' = z₀ + μ₀ * s₀` pairwise disjoint. -/
def crossBucketPairs {n d : ℕ} (blockReps : Fin d → Perm (Fin n))
    (u0Cosets : List (Perm (Fin n))) : List (Perm (Fin n) × Perm (Fin n)) :=
  (List.finRange d).flatMap fun j =>
    ((List.finRange d).filter fun k => decide (j.1 < k.1)).flatMap fun k =>
      u0Cosets.flatMap fun c₁ =>
        u0Cosets.map fun c₂ =>
          (normPerm (blockReps j * c₁), normPerm (blockReps k * c₂))

/-- Sequential Case I fold over children `cs` when every `g ∈ ⟨aGens⟩` fixes every child in `cs`,
using recursive callback `recCall`. -/
def runCaseIChildrenP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (recCall : List (Perm (Fin f.natDegree)) → RootTree f.natDegree →
      GProg (GiantCoreOut f.natDegree))
    (cs : List (RootTree f.natDegree)) (aGens : List (Perm (Fin f.natDegree))) :
    GProg (GiantCoreOut f.natDegree) := do
  let init : List (Perm (Fin f.natDegree)) × List (Perm (Fin f.natDegree)) ×
      Option (SLP f.natDegree) × List (RootTree f.natDegree) :=
    (aGens, [1], none, [])
  let (uGens, cosets, zOpt, revChildren) ← cs.foldlM (fun st c => do
    let (curGens, curCosets, curZOpt, builtRev) := st
    let outC ← recCall curGens c
    let newCosets := composeTransversals curCosets outC.cosets
    let newZOpt ←
      match curZOpt, outC.zSLP with
      | none, z2 => pure z2
      | some z1, none => pure (some z1)
      | some z1, some z2 => do
        let zComb ← combineSLPsP f a M z1 z2 newCosets.tail
        pure (some zComb)
    pure (outC.uGens, newCosets, newZOpt, outC.tree :: builtRev)) init
  pure ⟨uGens, cosets, zOpt, .node revChildren.reverse⟩

/-- Main fueled recursion for `O2_GiantCoreTree.md` Theorem 2.4.
Takes `fuel` (`3 * n + 1` at top level), polynomial `f`, root labels `a`, global Galois-orbit
bound `M`, ambient subgroup generators `aGens`, and valid block tree `T`.

Uncharged local steps: `orbit`, list filters/maps on `Fin d` (`d ≤ n`), `topPermOfTree`,
and `composeTransversals` (charged via the BSGS and separation oracle subprograms). -/
def giantCoreRecP : ℕ → (f : ℤ[X]) → List (ℚ × ℚ) → ℕ →
    List (Perm (Fin f.natDegree)) → RootTree f.natDegree →
    GProg (GiantCoreOut f.natDegree)
  | 0, _, _, _, aGens, T => pure ⟨aGens, [1], none, T⟩
  | fuel + 1, f, a, M, aGens, T => do
    let n := f.natDegree
    let reds ← simsReduceP aGens
    let leaves := T.leaves
    let r := leaves.length
    let fixesLeaves : Bool := reds.all fun g => leaves.all fun x => decide (g x = x)
    match T with
    | .leaf x => pure ⟨reds, [1], none, .leaf x⟩
    | .node cs =>
      if fixesLeaves then
        pure ⟨reds, [1], none, .node cs⟩
      else if hd2 : 2 ≤ cs.length then
        let d := cs.length
        let h0 : 0 < d := by omega
        let topGens := reds.map (topPermOfTree cs)
        if topGens.all fun σ => decide (σ = 1) then
          runCaseIChildrenP f a M (giantCoreRecP fuel f a M) cs reds
        else
          let orb0 := (orbit topGens ⟨0, h0⟩).map Prod.fst
          if orb0.length < d then
            let idx1 := (List.finRange d).filter fun i => orb0.elem i
            let idx2 := (List.finRange d).filter fun i => !(orb0.elem i)
            let mkSub (idxs : List (Fin d)) : RootTree n :=
              match idxs with
              | [i] => cs[i]
              | _ => .node (idxs.map fun i => cs[i])
            runCaseIChildrenP f a M (giantCoreRecP fuel f a M) [mkSub idx1, mkSub idx2] reds
          else
            let bsOpt ← findBlockSystemP d topGens
            match bsOpt with
            | some blocks =>
              let T_ref : RootTree n := .node (blocks.map fun B => .node (B.map fun i => cs[i]))
              giantCoreRecP fuel f a M reds T_ref
            | none =>
              let topOrd ← groupOrderP d topGens
              if d ≤ 4 || decide (2 * topOrd < d.factorial) then
                let (kGens, kOrb) ← kernelTopP n cs reds (4 ^ d)
                let kCosets := kOrb.map Prod.snd
                let outK ← runCaseIChildrenP f a M (giantCoreRecP fuel f a M) cs kGens
                let allCosets := composeTransversals kCosets outK.cosets
                let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
                let cVal ← findSepIntP 0 (d * kCosets.length) fun c =>
                  sepFromOneP f a M (hornerFromIdxs n c gs idxs) kCosets.tail
                let zTop := hornerFromIdxs n cVal gs idxs
                let zFinal ←
                  match outK.zSLP with
                  | none => pure zTop
                  | some zK => combineSLPsP f a M zK zTop allCosets.tail
                pure ⟨outK.uGens, allCosets, some zFinal, outK.tree⟩
              else
                let (eGens, eOrb) ← evenTopSubgroupP n cs reds
                let eCosets := eOrb.map Prod.snd
                let (h1Gens, childOrb) ← stabChildP n cs eGens ⟨0, h0⟩
                let blockReps := blockRepsFromOrb childOrb
                let out0 ← giantCoreRecP fuel f a M h1Gens cs[0]
                let T' : RootTree n := .node (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))
                let (uGensE, cosetsE, zEOpt, treeE) ←
                  match out0.zSLP with
                  | none => pure (eGens, ([1] : List (Perm (Fin n))), none, T')
                  | some z0 => do
                    let u0Chain ← stabChainP n out0.uGens
                    let (wG, wOrb) ← transversalStabP n cs blockReps u0Chain out0.cosets eGens
                    let wC := wOrb.map Prod.snd
                    let (_, _, tsVal) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
                    let s0 := blockProdAtSLP n tsVal cs[0].leaves
                    let cbPairs := crossBucketPairs blockReps out0.cosets
                    let μ0 ← findSepIntP 1 cbPairs.length fun μ =>
                      sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs
                    let z0' := slpAddConstMul z0 s0 μ0
                    let zs' := List.ofFn fun j : Fin d => z0'.relabel (blockReps j)
                    let tW ← findSepIntP 0 (d * wC.length) fun t =>
                      sepFromOneP f a M (prodShiftSLP n t zs') wC.tail
                    let zW := prodShiftSLP n tW zs'
                    let outW ← giantCoreRecP fuel f a M wG T'
                    let ewCosets := composeTransversals wC outW.cosets
                    let zEW ←
                      match outW.zSLP with
                      | none => pure zW
                      | some zSub => combineSLPsP f a M zW zSub ewCosets.tail
                    pure (outW.uGens, ewCosets, some zEW, outW.tree)
                if eCosets.length ≤ 1 then
                  pure ⟨uGensE, cosetsE, zEOpt, treeE⟩
                else
                  let allCosets := composeTransversals eCosets cosetsE
                  let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
                  let vdm := vdmFromIdxs n gs idxs
                  let zFinal ←
                    match zEOpt with
                    | none => pure vdm
                    | some zE => combineSLPsP f a M zE vdm allCosets.tail
                  pure ⟨uGensE, allCosets, some zFinal, treeE⟩
      else
        pure ⟨reds, [1], none, .node cs⟩

/-- Parameterized Giant-Core Tree SLP algorithm supporting any subgroup `H ≤ GalLab f ℓ` with
known index bound `[GalLab f ℓ : H] ≤ orbitBound` (`orbitBound ≥ 1`). -/
def giantCoreSLPBndP (f : ℤ[X]) (a : List (ℚ × ℚ)) (orbitBound : ℕ)
    (H_gens : List (Perm (Fin f.natDegree))) : GProg (GiantCoreOut f.natDegree) := do
  let reds ← simsReduceP H_gens
  let n := f.natDegree
  if n = 0 then
    pure ⟨reds, [1], none, .node []⟩
  else
    giantCoreRecP (4 * n + 1) f a (max orbitBound 1 * 8 ^ n) reds (RootTree.star (List.finRange n))

/-- Top-level Giant-Core Tree SLP algorithm (`O2_GiantCoreTree.md` Theorem 2.4) for `H = GalLab f ℓ`. -/
def giantCoreSLPP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (H_gens : List (Perm (Fin f.natDegree))) : GProg (GiantCoreOut f.natDegree) :=
  giantCoreSLPBndP f a 1 H_gens

/-- info: GaloisGroups.E2E.Primitive.RootTree.internalNodes is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.RootTree.internalNodes

/-- info: GaloisGroups.E2E.Primitive.GiantCoreOut.zSLPOf is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.GiantCoreOut.zSLPOf

/-- info: GaloisGroups.E2E.Primitive.findBlockProdsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findBlockProdsP

/-- info: GaloisGroups.E2E.Primitive.combineSLPsP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.combineSLPsP

/-- info: GaloisGroups.E2E.Primitive.crossBucketPairs is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.crossBucketPairs

/-- info: GaloisGroups.E2E.Primitive.runCaseIChildrenP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.runCaseIChildrenP

/-- info: GaloisGroups.E2E.Primitive.giantCoreRecP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.giantCoreRecP

/-- info: GaloisGroups.E2E.Primitive.giantCoreSLPBndP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.giantCoreSLPBndP

/-- info: GaloisGroups.E2E.Primitive.giantCoreSLPP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.giantCoreSLPP

end GiantCoreAlgorithm

/-! ## 3. Separation Oracle Specs, Costs, and Tree Fuel Lemmas -/

section SeparationSpecs

variable {O : GOracle}

theorem run_checkPairsDistP (hO : Level0Spec O) (θ : ℚ) (ps : List ((ℚ × ℚ) × (ℚ × ℚ))) :
    (checkPairsDistP θ ps).run O = true ↔ ∀ p ∈ ps, θ < distSq p.1 p.2 := by
  have hfold : ∀ (l : List ((ℚ × ℚ) × (ℚ × ℚ))) (b : Bool),
      (l.foldlM (fun ok (p : (ℚ × ℚ) × (ℚ × ℚ)) =>
        do let d ← distSqP p.1 p.2; let c ← qleP d θ; pure (ok && !c)) b).run O = true ↔
        b = true ∧ ∀ p ∈ l, θ < distSq p.1 p.2 := by
    intro l; induction l with
    | nil => intro b; simp
    | cons p tl ih =>
      intro b
      simp only [List.foldlM_cons, Prog.run_bind, run_distSqP hO, run_qleP hO, Prog.run_pure',
        ih, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le, List.mem_cons,
        forall_eq_or_imp]
      tauto
  simpa [checkPairsDistP] using hfold ps true

theorem queries_checkPairsDistP (θ : ℚ) (ps : List ((ℚ × ℚ) × (ℚ × ℚ))) :
    (checkPairsDistP θ ps).queries O ≤ ps.length * 6 := by
  unfold checkPairsDistP
  refine queries_foldlM_le O _ _ _ fun ok p _ => ?_
  simp only [Prog.queries_bind, queries_distSqP, queries_qleP]
  have hp : (pure (ok && !((qleP ((distSqP p.1 p.2).run O) θ).run O)) : GProg Bool).queries O = 0 := rfl
  omega

theorem allQ_checkPairsDistP (hO : Level0Spec O) (θ : ℚ) (ps : List ((ℚ × ℚ) × (ℚ × ℚ))) {W : ℕ}
    (hps : ∀ p ∈ ps, approxSize p.1 ≤ W ∧ approxSize p.2 ≤ W) :
    (checkPairsDistP θ ps).AllQ O fun q => q.size ≤ 16 * W + ratSize θ := by
  unfold checkPairsDistP
  refine allQ_foldlM O _ _ _ fun ok p hp => ?_
  have ⟨h1, h2⟩ := hps p hp
  simp only [allQ_bind, allQ_qleP, allQ_pure, and_true, run_distSqP hO]
  refine ⟨allQ_mono O (fun q hq => by omega) _ (allQ_distSqP hO p.1 p.2), ?_⟩
  simp only [Query.size, PrimOp.size]
  have := ratSize_distSq_le p.1 p.2
  omega

/-- Generic complex-approximation separation bridge: if two algebraic integers `v₁, v₂` in a
`GalLab f ℓ`-stable set of cardinality `≤ M` have norm `≤ 2^{Δ (polySize f + 2)}` and approximations
`w₁, w₂` within `2^{-(K + 3)}` (`K = sepK f M Δ`), then `(1/4)^(K + 1) < distSq w₁ w₂ ↔ v₁ ≠ v₂`. -/
theorem distSq_gt_quarter_pow_iff {f : ℤ[X]} (_hm : f.Monic) (_ℓ : Labelling f)
    {M Δ : ℕ} {Eset : Finset ℂ}
    (hEL : ∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ)
    (hEint : ∀ e ∈ Eset, IsIntegral ℤ e)
    (hEgal : ∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset)
    (hEcard : Eset.card ≤ M + 1)
    (hEB : ∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (Δ * (polySize f + 2)))
    {v₁ v₂ : ℂ} (hv₁ : v₁ ∈ Eset) (hv₂ : v₂ ∈ Eset)
    {w₁ w₂ : ℚ × ℚ}
    (he₁ : ‖toC w₁ - v₁‖ ≤ ((2 : ℝ) ^ (sepK f M Δ + 3))⁻¹)
    (he₂ : ‖toC w₂ - v₂‖ ≤ ((2 : ℝ) ^ (sepK f M Δ + 3))⁻¹) :
    ((1 / 4 : ℚ) ^ (sepK f M Δ + 1)) < distSq w₁ w₂ ↔ v₁ ≠ v₂ := by
  set K := sepK f M Δ
  have hcc : ConjClosed Eset := (conjClosed_iff_galStable (rootField (fQ f) ℂ) hEL).2 hEgal
  have hB1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Δ * (polySize f + 2)) := one_le_pow₀ (by norm_num)
  have hcast : (((1 / 4 : ℚ) ^ (K + 1) : ℚ) : ℝ) = (((2 : ℝ) ^ (K + 1))⁻¹) ^ 2 := by
    push_cast; rw [one_div, inv_pow, inv_pow, ← pow_mul, mul_comm (K + 1) 2, pow_mul]; norm_num
  have hdist : ((distSq w₁ w₂ : ℚ) : ℝ) = ‖toC w₁ - toC w₂‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [distSq, toC, Complex.normSq_apply]
  have hlt_iff : ((1 / 4 : ℚ) ^ (K + 1)) < distSq w₁ w₂ ↔
      ((2 : ℝ) ^ (K + 1))⁻¹ < ‖toC w₁ - toC w₂‖ := by
    rw [← Rat.cast_lt (K := ℝ), hcast, hdist]
    have hpos1 : (0 : ℝ) ≤ ((2 : ℝ) ^ (K + 1))⁻¹ := by positivity
    have hpos2 : (0 : ℝ) ≤ ‖toC w₁ - toC w₂‖ := norm_nonneg _
    exact sq_lt_sq₀ hpos1 hpos2
  rw [hlt_iff]
  constructor
  · intro hgt heq
    subst heq
    have htri : ‖toC w₁ - toC w₂‖ ≤ ‖toC w₁ - v₁‖ + ‖toC w₂ - v₁‖ := by
      simpa [sub_sub_sub_cancel_right] using norm_sub_le (toC w₁ - v₁) (toC w₂ - v₁)
    have hsum : ((2 : ℝ) ^ (K + 3))⁻¹ + ((2 : ℝ) ^ (K + 3))⁻¹ ≤ ((2 : ℝ) ^ (K + 1))⁻¹ := by
      have hpow : (2 : ℝ) ^ (K + 3) = 4 * (2 : ℝ) ^ (K + 1) := by ring
      rw [hpow]; field_simp; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (K + 1)]
    linarith
  · intro hne
    have hsep := separation_of_card_le hcc hEint hB1 hEB hEcard hv₁ hv₂ hne
    have h2B : (2 * (2 : ℝ) ^ (Δ * (polySize f + 2))) ^ ((M + 1) ^ 2) ≤ (2 : ℝ) ^ K := by
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by
        simp only [K, sepK]; exact Nat.mul_le_mul_right _ (by omega))
    have hgap : ((2 : ℝ) ^ K)⁻¹ ≤ ‖v₁ - v₂‖ :=
      (inv_anti₀ (by positivity) h2B).trans hsep
    have htri : ‖v₁ - v₂‖ ≤ ‖toC w₁ - toC w₂‖ + ‖toC w₁ - v₁‖ + ‖toC w₂ - v₂‖ := by
      have h1 : v₁ - v₂ = (toC w₁ - toC w₂) - (toC w₁ - v₁) + (toC w₂ - v₂) := by ring
      rw [h1]
      calc ‖(toC w₁ - toC w₂) - (toC w₁ - v₁) + (toC w₂ - v₂)‖
          ≤ ‖(toC w₁ - toC w₂) - (toC w₁ - v₁)‖ + ‖toC w₂ - v₂‖ := norm_add_le _ _
        _ ≤ (‖toC w₁ - toC w₂‖ + ‖toC w₁ - v₁‖) + ‖toC w₂ - v₂‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
    have h2K : ((2 : ℝ) ^ (K + 1))⁻¹ + 2 * ((2 : ℝ) ^ (K + 3))⁻¹ < ((2 : ℝ) ^ K)⁻¹ := by
      have hp1 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by ring
      have hp3 : (2 : ℝ) ^ (K + 3) = 8 * (2 : ℝ) ^ K := by ring
      rw [hp1, hp3]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      field_simp; linarith
    linarith

/-- **Exact soundness and completeness of `sepPairsRelabelP`**: if `E` is fixed by a subgroup
`U ≤ GalLab f ℓ` of index `≤ M` (so the `GalLab f ℓ`-orbit of `slpVal ℓ E` has size `≤ M`) and all
permutations in `pairs` lie in `GalLab f ℓ`, then `sepPairsRelabelP` returns `true` iff every pair
in `pairs` produces distinct values. -/
theorem sepPairsRelabelP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {M : ℕ} {E : SLP f.natDegree}
    {pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))}
    (horb : ∃ Eset : Finset ℂ,
      Eset.card ≤ M + 1 ∧
      (∀ e ∈ Eset, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ (E.relabel π)) ∧
      (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ σ : Perm (Fin f.natDegree),
        e = slpVal ℓ (E.relabel σ) → slpVal ℓ (E.relabel ⇑(π * σ)) ∈ Eset) ∧
      (∀ p ∈ pairs, slpVal ℓ (E.relabel p.1) ∈ Eset ∧ slpVal ℓ (E.relabel p.2) ∈ Eset)) :
    (sepPairsRelabelP f a M E pairs).run O = true ↔
      ∀ p ∈ pairs, slpVal ℓ (E.relabel p.1) ≠ slpVal ℓ (E.relabel p.2) := by
  obtain ⟨Eset, hEcard, hEform, hEstab, hEpairs⟩ := horb
  simp only [sepPairsRelabelP, Prog.run_bind, run_powQP hO, run_checkPairsDistP hO]
  set Δ := slpΔ E
  set K := sepK f M Δ
  set P := sepPrecOf f M Δ
  set c := (labApproxP f a P).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hEL : ∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ := fun e he => by
    obtain ⟨π, rfl⟩ := hEform e he
    rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _
  have hEint : ∀ e ∈ Eset, IsIntegral ℤ e := fun e he => by
    obtain ⟨π, rfl⟩ := hEform e he
    rw [slpVal_eq_exprVal]; exact isIntegral_exprVal hg.1 ℓ _
  have hEgal : ∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset := by
    intro σ x hx
    obtain ⟨π, hπ⟩ := hEform x.1 hx
    have hxeq : x = MvPolynomial.aeval (labL ℓ) (E.relabel π).toMvPolynomial := by
      apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]; exact hπ
    rw [hxeq, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
    have hrel : ((E.relabel π).relabel (permOfAut (fQ f) ℂ ℓ σ)) =
        E.relabel ⇑(permOfAut (fQ f) ℂ ℓ σ * π) := by
      simp only [SLP.relabel, List.map_map]; congr 1
      exact List.map_congr_left fun g _ => by cases g <;> rfl
    rw [hrel]
    exact hEstab _ (permOfAut_mem (fQ f) ℂ ℓ σ) x.1 hx π hπ
  have hroot : ∀ k : Fin f.natDegree, ‖(ℓ k : ℂ)‖ ≤ (2 : ℝ) ^ polySize f :=
    fun k => norm_root_le hg.1 (ℓ k).2
  have hEB : ∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (Δ * (polySize f + 2)) := fun e he => by
    obtain ⟨π, rfl⟩ := hEform e he
    have h1 := slp_val_le (E.relabel π) (fun k => (ℓ k : ℂ)) hroot
    rwa [slpΔ_relabel] at h1
  obtain ⟨-, hc⟩ := labApprox_spec hO hg P
  have hxy : ∀ k : Fin f.natDegree, ‖toC (y k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P)⁻¹ := fun k => by
    have := (hc k).le; rwa [zpow_neg, zpow_natCast] at this
  have herr : ∀ π : Perm (Fin f.natDegree),
      ‖toC ((E.relabel π).evalApprox P y) - slpVal ℓ (E.relabel π)‖ ≤ ((2 : ℝ) ^ (K + 3))⁻¹ := by
    intro π
    have hhp : slpΔ (E.relabel π) * (polySize f + 4) ≤ P := by
      rw [slpΔ_relabel]; exact Nat.le_add_left _ _
    have h1 := slp_err (E.relabel π) (fun k => (ℓ k : ℂ)) y hroot hxy hhp
    rw [slpΔ_relabel] at h1
    refine h1.trans (le_of_eq ?_)
    have hPdef : P = (K + 3) + Δ * (polySize f + 4) := rfl
    rw [hPdef, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  constructor
  · intro h p hp
    have hmem : ((E.relabel p.1).evalApprox P y, (E.relabel p.2).evalApprox P y) ∈
        pairs.map fun q => ((E.relabel q.1).evalApprox P y, (E.relabel q.2).evalApprox P y) :=
      List.mem_map.2 ⟨p, hp, rfl⟩
    exact (distSq_gt_quarter_pow_iff hg.1 ℓ hEL hEint hEgal hEcard hEB
      (hEpairs p hp).1 (hEpairs p hp).2 (herr p.1) (herr p.2)).1 (h _ hmem)
  · intro h q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact (distSq_gt_quarter_pow_iff hg.1 ℓ hEL hEint hEgal hEcard hEB
      (hEpairs p hp).1 (hEpairs p hp).2 (herr p.1) (herr p.2)).2 (h p hp)

/-- **Exact soundness and completeness of `sepDistinctSLPsP`**. -/
theorem sepDistinctSLPsP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {M : ℕ} {Es : List (SLP f.natDegree)}
    (horb : ∃ Eset : Finset ℂ,
      Eset.card ≤ M + 1 ∧
      (∀ e ∈ Eset, ∃ E ∈ Es, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ (E.relabel π)) ∧
      (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ E ∈ Es, ∀ σ : Perm (Fin f.natDegree),
        e = slpVal ℓ (E.relabel σ) → slpVal ℓ (E.relabel ⇑(π * σ)) ∈ Eset) ∧
      (∀ E ∈ Es, slpVal ℓ E ∈ Eset)) :
    (sepDistinctSLPsP f a M Es).run O = true ↔
      ∀ (i j : Fin Es.length), i ≠ j → slpVal ℓ Es[i] ≠ slpVal ℓ Es[j] := by
  obtain ⟨Eset, hEcard, hEform, hEstab, hEmem⟩ := horb
  simp only [sepDistinctSLPsP, Prog.run_bind, run_powQP hO, run_pairCheckP hO]
  set Δ := (Es.map slpΔ).foldr max 1
  set K := sepK f M Δ
  set P := sepPrecOf f M Δ
  set c := (labApproxP f a P).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hΔle : ∀ E ∈ Es, slpΔ E ≤ Δ := fun E hE => by
    have h1 : slpΔ E ≤ (Es.map slpΔ).foldr max 0 :=
      le_foldr_max (List.mem_map.2 ⟨E, hE, rfl⟩)
    have hfold : ∀ l : List ℕ, l.foldr max 0 ≤ l.foldr max 1 := by
      intro l; induction l with
      | nil => simp
      | cons x tl ih => simp only [List.foldr_cons]; exact max_le_max_left x ih
    exact h1.trans (hfold _)
  have hEL : ∀ e ∈ Eset, e ∈ rootField (fQ f) ℂ := fun e he => by
    obtain ⟨E, _, π, rfl⟩ := hEform e he
    rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _
  have hEint : ∀ e ∈ Eset, IsIntegral ℤ e := fun e he => by
    obtain ⟨E, _, π, rfl⟩ := hEform e he
    rw [slpVal_eq_exprVal]; exact isIntegral_exprVal hg.1 ℓ _
  have hEgal : ∀ σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      ∀ x : rootField (fQ f) ℂ, (x : ℂ) ∈ Eset → (σ x : ℂ) ∈ Eset := by
    intro σ x hx
    obtain ⟨E, hE, π, hπ⟩ := hEform x.1 hx
    have hxeq : x = MvPolynomial.aeval (labL ℓ) (E.relabel π).toMvPolynomial := by
      apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]; exact hπ
    rw [hxeq, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
    have hrel : ((E.relabel π).relabel (permOfAut (fQ f) ℂ ℓ σ)) =
        E.relabel ⇑(permOfAut (fQ f) ℂ ℓ σ * π) := by
      simp only [SLP.relabel, List.map_map]; congr 1
      exact List.map_congr_left fun g _ => by cases g <;> rfl
    rw [hrel]
    exact hEstab _ (permOfAut_mem (fQ f) ℂ ℓ σ) x.1 hx E hE π hπ
  have hroot : ∀ k : Fin f.natDegree, ‖(ℓ k : ℂ)‖ ≤ (2 : ℝ) ^ polySize f :=
    fun k => norm_root_le hg.1 (ℓ k).2
  have hEB : ∀ e ∈ Eset, ‖e‖ ≤ (2 : ℝ) ^ (Δ * (polySize f + 2)) := fun e he => by
    obtain ⟨E, hE, π, rfl⟩ := hEform e he
    have h1 := slp_val_le (E.relabel π) (fun k => (ℓ k : ℂ)) hroot
    rw [slpΔ_relabel] at h1
    exact h1.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (hΔle E hE)))
  obtain ⟨-, hc⟩ := labApprox_spec hO hg P
  have hxy : ∀ k : Fin f.natDegree, ‖toC (y k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P)⁻¹ := fun k => by
    have := (hc k).le; rwa [zpow_neg, zpow_natCast] at this
  have herr : ∀ E ∈ Es, ‖toC (E.evalApprox P y) - slpVal ℓ E‖ ≤ ((2 : ℝ) ^ (K + 3))⁻¹ := by
    intro E hE
    have hhp : slpΔ E * (polySize f + 4) ≤ P :=
      (Nat.mul_le_mul_right _ (hΔle E hE)).trans (by simp only [P, sepPrecOf]; omega)
    have h1 := slp_err E (fun k => (ℓ k : ℂ)) y hroot hxy hhp
    refine h1.trans ?_
    calc ((2 : ℝ) ^ P)⁻¹ * (2 : ℝ) ^ (slpΔ E * (polySize f + 4))
        ≤ ((2 : ℝ) ^ P)⁻¹ * (2 : ℝ) ^ (Δ * (polySize f + 4)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.mul_le_mul_right _ (hΔle E hE))) (by positivity)
      _ = ((2 : ℝ) ^ (K + 3))⁻¹ := by
          have hPdef : P = (K + 3) + Δ * (polySize f + 4) := rfl
          rw [hPdef, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  unfold pairOK
  constructor
  · intro h i j hij
    have h1 := h i.1 j.1 (by simp) (by simp) (Fin.val_ne_of_ne hij)
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp), List.getElem_map] at h1
    exact (distSq_gt_quarter_pow_iff hg.1 ℓ hEL hEint hEgal hEcard hEB
      (hEmem _ (List.getElem_mem _)) (hEmem _ (List.getElem_mem _))
      (herr _ (List.getElem_mem _)) (herr _ (List.getElem_mem _))).1 h1
  · intro h i j hi hj hij
    simp only [List.length_map] at hi hj
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
      List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
    exact (distSq_gt_quarter_pow_iff hg.1 ℓ hEL hEint hEgal hEcard hEB
      (hEmem _ (List.getElem_mem hi)) (hEmem _ (List.getElem_mem hj))
      (herr _ (List.getElem_mem hi)) (herr _ (List.getElem_mem hj))).2
      (h ⟨i, hi⟩ ⟨j, hj⟩ (fun hEq => hij (congrArg Fin.val hEq)))

/-- Specification of `findSepIntP`: if some integer in `[start, start + bound]` passes `test`,
then `findSepIntP` returns one in `[start, start + bound]` passing `test`. -/
theorem findSepIntP_spec (O : GOracle) (start bound : ℕ) (test : ℤ → GProg Bool)
    (hex : ∃ k : ℕ, k ≤ bound ∧ (test ((start + k : ℕ) : ℤ)).run O = true) :
    let t := (findSepIntP start bound test).run O
    (start : ℤ) ≤ t ∧ t ≤ ((start + bound : ℕ) : ℤ) ∧ (test t).run O = true := by
  have haux : ∀ (rem cur : ℕ) (fallback : ℤ),
      (∃ k : ℕ, k < rem ∧ (test ((cur + k : ℕ) : ℤ)).run O = true) →
      let t := (findSepIntAux test fallback cur rem).run O
      (cur : ℤ) ≤ t ∧ t < ((cur + rem : ℕ) : ℤ) ∧ (test t).run O = true := by
    intro rem
    induction rem with
    | zero => intro _ _ ⟨_, hk, _⟩; omega
    | succ rem ih =>
      intro cur fallback ⟨k, hk, htk⟩
      simp only [findSepIntAux, Prog.run_bind]
      cases hok : (test (cur : ℤ)).run O with
      | true =>
        simp only [↓reduceIte, Prog.run_pure']
        exact ⟨le_rfl, by omega, hok⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hkpos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          subst hk0; simp [hok] at htk
        obtain ⟨h1, h2, h3⟩ := ih (cur + 1) fallback ⟨k - 1, by omega, by
          have : cur + 1 + (k - 1) = cur + k := by omega
          rw [this]; exact htk⟩
        exact ⟨by omega, by omega, h3⟩
  obtain ⟨k, hk, htk⟩ := hex
  obtain ⟨h1, h2, h3⟩ := haux (bound + 1) start (start : ℤ) ⟨k, by omega, htk⟩
  unfold findSepIntP
  exact ⟨h1, by omega, h3⟩

/-- Cost of `findSepIntP`: bounded by `(bound + 1)` times the max candidate test cost. -/
theorem cost_findSepIntP_le (O : GOracle) (start bound C : ℕ) (test : ℤ → GProg Bool)
    (hc : ∀ k : ℕ, k ≤ bound → (test ((start + k : ℕ) : ℤ)).cost O ≤ C) :
    (findSepIntP start bound test).cost O ≤ (bound + 1) * C := by
  have haux : ∀ (rem cur : ℕ) (fallback : ℤ),
      (∀ k : ℕ, k < rem → (test ((cur + k : ℕ) : ℤ)).cost O ≤ C) →
      (findSepIntAux test fallback cur rem).cost O ≤ rem * C := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [findSepIntAux]
    | succ rem ih =>
      intro cur fallback h
      simp only [findSepIntAux, Prog.cost_bind]
      have h0 : (test (cur : ℤ)).cost O ≤ C := by simpa using h 0 (by omega)
      split_ifs
      · simp only [Prog.cost_pure', add_zero]
        calc (test (cur : ℤ)).cost O ≤ C := h0
          _ ≤ (rem + 1) * C := Nat.le_mul_of_pos_left C (by omega)
      · have hrest := ih (cur + 1) fallback fun k hk => by
          have := h (k + 1) (by omega)
          rwa [show cur + (k + 1) = cur + 1 + k by omega] at this
        rw [Nat.succ_mul]
        omega
  exact haux (bound + 1) start (start : ℤ) fun k hk => hc k (by omega)

/-- Uniform polynomial cost of `sepPairsRelabelP` in `M + slpMeasure E + pairs.length + inSize f a`. -/
theorem cost_sepPairsRelabelP (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (E : SLP f.natDegree)
      (pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))),
      (sepPairsRelabelP f a M E pairs).cost O ≤
        K * (M + slpMeasure E + pairs.length + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let ΔB : ℕ → ℕ := fun X => (X + 1) ^ 2 * (X + 1) + 1
  let KB : ℕ → ℕ := fun X => (ΔB X * (X + 2) + 2) * (X + 1) ^ 2
  let PB : ℕ → ℕ := fun X => KB X + 3 + ΔB X * (X + 4)
  let E' : ℕ → ℕ := fun X => (X + PB X) + matchExp (X + PB X) (X + PB X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let V : ℕ → ℕ := fun X => 2 * ((X + W X + 2) * X + 2 * PB X + 4)
  let QSz : ℕ → ℕ := fun X => 16 * V X + (4 * (KB X + 1) + 4)
  let G : ℕ → ℕ := fun X =>
    K₁ * (X + PB X + 2) ^ K₁ +
    ((X + 1) * (X + 1) + 1) * (K₀ * 3 ^ K₀) +
    (KB X + 1) * (K₀ * ((KB X + 2) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) +
    (X * 6) * (K₀ * (QSz X + 2) ^ K₀)
  have hΔB : PolyB ΔB := polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
    (polyB_add polyB_id (polyB_const 1))) (polyB_const 1)
  have hKB : PolyB KB := polyB_mul (polyB_add (polyB_mul hΔB (polyB_add polyB_id (polyB_const 2)))
    (polyB_const 2)) (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 3))
    (polyB_mul hΔB (polyB_add polyB_id (polyB_const 4)))
  have hXP : PolyB fun X => X + PB X := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hV : PolyB V := polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add polyB_id hW) (polyB_const 2)) polyB_id)
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))
  have hQSz : PolyB QSz := polyB_add (polyB_mul (polyB_const 16) hV)
    (polyB_add (polyB_mul (polyB_const 4) (polyB_add hKB (polyB_const 1))) (polyB_const 4))
  have hG : PolyB G := polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add hXP (polyB_const 2)) K₁))
    (polyB_mul (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
      (polyB_add polyB_id (polyB_const 1))) (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul (polyB_add hKB (polyB_const 1)) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_add hKB (polyB_const 2))
        (polyB_const (ratSize (1 / 4)))) (polyB_const (ratSize 1))) (polyB_const 2)) K₀))))
    (polyB_mul (polyB_mul polyB_id (polyB_const 6)) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add hQSz (polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M E pairs => ?_⟩
  set X := M + slpMeasure E + pairs.length + inSize f a
  have hKX := hK X
  have hps : polySize f ≤ X := by dsimp only [X, inSize]; omega
  have hEs : E.size ≤ X := by dsimp only [X, slpMeasure]; omega
  have hEd : E.deg ≤ X := by dsimp only [X, slpMeasure]; omega
  have hΔle : slpΔ E ≤ ΔB X := slpΔ_le E (by omega)
  have hKle : sepK f M (slpΔ E) ≤ KB X := by
    unfold sepK; simp only [KB]
    exact Nat.mul_le_mul (by have := Nat.mul_le_mul hΔle (by omega : polySize f + 2 ≤ X + 2); omega)
      (Nat.pow_le_pow_left (by omega) 2)
  have hPle : sepPrecOf f M (slpΔ E) ≤ PB X := by
    unfold sepPrecOf; simp only [PB]
    have := Nat.mul_le_mul hΔle (by omega : polySize f + 4 ≤ X + 4); omega
  set P := sepPrecOf f M (slpΔ E)
  set c := (labApproxP f a P).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hP' : matchPrec f a P ≤ E' X := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := X + PB X)
      (T := inSize f a + P + 2) (T' := X + PB X + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f (matchPrec f a P))
      change approxListSize (ansRoots O f (matchPrec f a P)) ≤ KA * (polySize f + matchPrec f a P + 2) ^ KA at h2
      have h3 : KA * (polySize f + matchPrec f a P + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hy : ∀ i, approxSize (y i) ≤ W X := fun i =>
    (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  have hval_sz : ∀ π : Perm (Fin f.natDegree),
      approxSize ((E.relabel π).evalApprox P y) ≤ V X := fun π => by
    have hcs := cSmall_evalApprox (S := X) (d := X) (E.relabel π) P y hy
      (by rw [slp_size_relabel]; exact hEs) (by rw [slp_deg_relabel]; exact hEd)
    have hD0 : 0 < 2 ^ P := by positivity
    have hDd : 2 ^ P ≤ 2 ^ PB X := Nat.pow_le_pow_right (by norm_num) hPle
    have h1 := ratSize_le_of_small hD0 hDd hcs.1
    have h2 := ratSize_le_of_small hD0 hDd hcs.2
    unfold approxSize; simp only [V]; omega
  simp only [sepPairsRelabelP, Prog.cost_bind, run_powQP hO]
  have hc1 : (labApproxP f a P).cost O ≤ K₁ * (X + PB X + 2) ^ K₁ :=
    (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hc2 : (stepsLinP ((pairs.length + 1) * (E.size + 1) + 1)).cost O ≤
      ((X + 1) * (X + 1) + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
      have := Nat.mul_le_mul (by omega : pairs.length + 1 ≤ X + 1) (by omega : E.size + 1 ≤ X + 1); omega))
  have hc3 : (powQP (1 / 4) (sepK f M (slpΔ E) + 1)).cost O ≤
      (KB X + 1) * (K₀ * ((KB X + 2) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) := by
    refine (cost_powQP hO hK₀ (1 / 4) _).trans ?_
    refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left ?_ K₀))
    have := Nat.mul_le_mul_right (ratSize (1 / 4)) (by omega : sepK f M (slpΔ E) + 1 + 1 ≤ KB X + 2)
    omega
  have hc4 : (checkPairsDistP ((1 / 4) ^ (sepK f M (slpΔ E) + 1))
      (pairs.map fun p => ((E.relabel p.1).evalApprox P y, (E.relabel p.2).evalApprox P y))).cost O ≤
      (X * 6) * (K₀ * (QSz X + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ (S := QSz X) _ ?_).trans ?_
    · refine allQ_mono O (fun q hq => ?_) _ (allQ_checkPairsDistP hO _ _ (W := V X) ?_)
      · have hq4 := ratSize_quarter_pow (sepK f M (slpΔ E) + 1)
        simp only [QSz]; omega
      · intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp; exact ⟨hval_sz q.1, hval_sz q.2⟩
    · refine Nat.mul_le_mul ?_ le_rfl
      refine (queries_checkPairsDistP _ _).trans ?_
      rw [List.length_map]; exact Nat.mul_le_mul_right 6 (by omega)
  refine le_trans ?_ hKX
  change (labApproxP f a P).cost O + ((stepsLinP ((pairs.length + 1) * (E.size + 1) + 1)).cost O +
    ((powQP (1 / 4) (sepK f M (slpΔ E) + 1)).cost O +
      (checkPairsDistP ((1 / 4) ^ (sepK f M (slpΔ E) + 1))
        (pairs.map fun p => ((E.relabel p.1).evalApprox P y, (E.relabel p.2).evalApprox P y))).cost O)) ≤ G X
  simp only [G]; omega

/-- Uniform polynomial cost of `sepDistinctSLPsP` in `M + Es.length + (Es.map slpMeasure).sum + inSize f a`. -/
theorem cost_sepDistinctSLPsP (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (Es : List (SLP f.natDegree)),
      (sepDistinctSLPsP f a M Es).cost O ≤
        K * (M + Es.length + (Es.map slpMeasure).sum + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let ΔB : ℕ → ℕ := fun X => (X + 1) ^ 2 * (X + 1) + 1
  let KB : ℕ → ℕ := fun X => (ΔB X * (X + 2) + 2) * (X + 1) ^ 2
  let PB : ℕ → ℕ := fun X => KB X + 3 + ΔB X * (X + 4)
  let E' : ℕ → ℕ := fun X => (X + PB X) + matchExp (X + PB X) (X + PB X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let V : ℕ → ℕ := fun X => 2 * ((X + W X + 2) * X + 2 * PB X + 4) + 6
  let QSz : ℕ → ℕ := fun X => 16 * V X + (4 * (KB X + 1) + 4)
  let G : ℕ → ℕ := fun X =>
    K₁ * (X + PB X + 2) ^ K₁ +
    (X + 1) * (K₀ * 3 ^ K₀) +
    (KB X + 1) * (K₀ * ((KB X + 2) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) +
    (X * X * 6) * (K₀ * (QSz X + 2) ^ K₀)
  have hΔB : PolyB ΔB := polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
    (polyB_add polyB_id (polyB_const 1))) (polyB_const 1)
  have hKB : PolyB KB := polyB_mul (polyB_add (polyB_mul hΔB (polyB_add polyB_id (polyB_const 2)))
    (polyB_const 2)) (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 3))
    (polyB_mul hΔB (polyB_add polyB_id (polyB_const 4)))
  have hXP : PolyB fun X => X + PB X := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hV : PolyB V := polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add polyB_id hW) (polyB_const 2)) polyB_id)
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))) (polyB_const 6)
  have hQSz : PolyB QSz := polyB_add (polyB_mul (polyB_const 16) hV)
    (polyB_add (polyB_mul (polyB_const 4) (polyB_add hKB (polyB_const 1))) (polyB_const 4))
  have hG : PolyB G := polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add hXP (polyB_const 2)) K₁))
    (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul (polyB_add hKB (polyB_const 1)) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_add hKB (polyB_const 2))
        (polyB_const (ratSize (1 / 4)))) (polyB_const (ratSize 1))) (polyB_const 2)) K₀))))
    (polyB_mul (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_const 6)) (polyB_mul (polyB_const K₀)
      (polyB_pow (polyB_add hQSz (polyB_const 2)) K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M Es => ?_⟩
  set X := M + Es.length + (Es.map slpMeasure).sum + inSize f a
  have hKX := hK X
  have hps : polySize f ≤ X := by dsimp only [X, inSize]; omega
  have hmemX : ∀ E ∈ Es, E.size ≤ X ∧ E.deg ≤ X := fun E hE => by
    have h1 : slpMeasure E ≤ (Es.map slpMeasure).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hE)
    dsimp only [X, slpMeasure] at h1 ⊢; omega
  have hΔle : (Es.map slpΔ).foldr max 1 ≤ ΔB X := by
    have haux : ∀ l : List (SLP f.natDegree), (∀ E ∈ l, slpMeasure E ≤ X) →
        (l.map slpΔ).foldr max 1 ≤ ΔB X := by
      intro l; induction l with
      | nil => intro _; simp [ΔB]
      | cons E tl ih =>
        intro hl
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (slpΔ_le E (hl E (by simp))) (ih fun Q hQ => hl Q (by simp [hQ]))
    exact haux Es fun E hE => (List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hE)).trans (by omega)
  set Δ := (Es.map slpΔ).foldr max 1
  have hKle : sepK f M Δ ≤ KB X := by
    unfold sepK; simp only [KB]
    exact Nat.mul_le_mul (by have := Nat.mul_le_mul hΔle (by omega : polySize f + 2 ≤ X + 2); omega)
      (Nat.pow_le_pow_left (by omega) 2)
  have hPle : sepPrecOf f M Δ ≤ PB X := by
    unfold sepPrecOf; simp only [PB]
    have := Nat.mul_le_mul hΔle (by omega : polySize f + 4 ≤ X + 4); omega
  set P := sepPrecOf f M Δ
  set c := (labApproxP f a P).run O
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hP' : matchPrec f a P ≤ E' X := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := X + PB X)
      (T := inSize f a + P + 2) (T' := X + PB X + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f (matchPrec f a P))
      change approxListSize (ansRoots O f (matchPrec f a P)) ≤ KA * (polySize f + matchPrec f a P + 2) ^ KA at h2
      have h3 : KA * (polySize f + matchPrec f a P + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hy : ∀ i, approxSize (y i) ≤ W X := fun i =>
    (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  have hval_sz : ∀ k : ℕ, approxSize ((Es.map fun E => E.evalApprox P y).getD k (0, 0)) ≤ V X := fun k => by
    by_cases hk : k < Es.length
    · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map]
      have ⟨hEs, hEd⟩ := hmemX Es[k] (List.getElem_mem hk)
      have hcs := cSmall_evalApprox Es[k] P y hy hEs hEd
      have hD0 : 0 < 2 ^ P := by positivity
      have hDd : 2 ^ P ≤ 2 ^ PB X := Nat.pow_le_pow_right (by norm_num) hPle
      have h1 := ratSize_le_of_small hD0 hDd hcs.1
      have h2 := ratSize_le_of_small hD0 hDd hcs.2
      unfold approxSize; simp only [V]; omega
    · rw [List.getD_eq_default _ _ (by simp; omega), approxSize_zero]; simp only [V]; omega
  simp only [sepDistinctSLPsP, Prog.cost_bind, run_powQP hO]
  have hc1 : (labApproxP f a P).cost O ≤ K₁ * (X + PB X + 2) ^ K₁ :=
    (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hc2 : (stepsLinP ((Es.map SLP.size).sum + 1)).cost O ≤ (X + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have hsum : (Es.map SLP.size).sum ≤ (Es.map slpMeasure).sum :=
      List.sum_le_sum fun Q _ => by unfold slpMeasure; omega
    omega
  have hc3 : (powQP (1 / 4) (sepK f M Δ + 1)).cost O ≤
      (KB X + 1) * (K₀ * ((KB X + 2) * ratSize (1 / 4) + ratSize 1 + 2) ^ K₀) := by
    refine (cost_powQP hO hK₀ (1 / 4) _).trans ?_
    refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left ?_ K₀))
    have := Nat.mul_le_mul_right (ratSize (1 / 4)) (by omega : sepK f M Δ + 1 + 1 ≤ KB X + 2)
    omega
  have hc4 : (pairCheckP ((1 / 4) ^ (sepK f M Δ + 1)) (Es.map fun E => E.evalApprox P y)).cost O ≤
      (X * X * 6) * (K₀ * (QSz X + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ (S := QSz X) _ ?_).trans ?_
    · refine allQ_mono O (fun q hq => ?_) _ (allQ_pairCheckP hO _ _ (W := V X) hval_sz)
      have hq4 := ratSize_quarter_pow (sepK f M Δ + 1)
      simp only [QSz]; omega
    · refine Nat.mul_le_mul ?_ le_rfl
      refine (queries_pairCheckP _ _).trans ?_
      rw [List.length_map]
      exact Nat.mul_le_mul_right 6 (Nat.mul_le_mul (by omega) (by omega))
  refine le_trans ?_ hKX
  change (labApproxP f a P).cost O + ((stepsLinP ((Es.map SLP.size).sum + 1)).cost O +
    ((powQP (1 / 4) (sepK f M Δ + 1)).cost O +
      (pairCheckP ((1 / 4) ^ (sepK f M Δ + 1)) (Es.map fun E => E.evalApprox P y)).cost O)) ≤ G X
  simp only [G]; omega

/-! ### `RootTree.internalNodes` structural fuel bounds -/

theorem RootTree.internalNodesList_eq_sum {n : ℕ} (cs : List (RootTree n)) :
    RootTree.internalNodesList cs = (cs.map RootTree.internalNodes).sum := by
  induction cs with
  | nil => rfl
  | cons c tl ih => simp [RootTree.internalNodesList, ih]

/-- Every valid `RootTree n` with `r` leaves has strictly fewer than `r` internal nodes. -/
theorem RootTree.internalNodes_lt_leaves {n : ℕ} {T : RootTree n} (hV : T.Valid) :
    T.internalNodes < T.leaves.length := by
  induction hV with
  | leaf _ => simp [RootTree.internalNodes, RootTree.leaves]
  | @node cs h2 hch _ ih =>
    have hsum : ∀ l : List (RootTree n), (∀ c ∈ l, c ∈ cs) →
        RootTree.internalNodesList l + l.length ≤ (RootTree.leavesList l).length := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.internalNodesList, RootTree.leavesList]
      | cons c tl ihL =>
        intro hl
        have hc := ih c (hl c (by simp))
        have htl := ihL fun x hx => hl x (by simp [hx])
        simp only [RootTree.internalNodesList, RootTree.leavesList, List.length_cons,
          List.length_append]
        omega
    have hcs := hsum cs fun _ h => h
    simp only [RootTree.internalNodes, RootTree.leaves]
    omega

/-- Fuel quantity `3 * T.leaves.length - 2 - T.internalNodes` is at least `1` for every valid tree. -/
theorem RootTree.fuel_pos_of_valid {n : ℕ} {T : RootTree n} (hV : T.Valid) :
    1 ≤ 3 * T.leaves.length - 2 - T.internalNodes := by
  have h1 := RootTree.internalNodes_lt_leaves hV
  have h2 := RootTree.leaves_length_pos_of_valid hV
  omega

end SeparationSpecs

end GaloisGroups.E2E.Primitive
