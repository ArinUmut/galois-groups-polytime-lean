import GaloisGroups.E2E.Interface.Oracles
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.Omega2fSLP
import GaloisGroups.E2E.Primitive.PhaseA_SD

/-!
# Computable Evaluator and `#eval` Benchmark Foundation (`GaloisGroups.E2E.Primitive.Bench`)

Provides:
1. `primEvalC`: computable evaluator for `PrimOp`, mirroring `PrimOp.eval`.
2. `BenchOracleHooks` and `mkBenchOracle`: computable `GOracle` constructor backed by `primEvalC`
   with lookup hooks for all level-0 query constructors.
3. Growing-input `#eval` benchmarks using `IO.monoMsNow` for:
   - `PolyTools` (`stabChainP`, `simsReduceP`, `memGenP`);
   - `Omega2fSLP` (`mProjSLPP`, `ryserPermSLPP`, `altFrameDetSLPP`);
   - `PhaseA_SD` (`encodeVec`/`decodeVec`, `sdCandidates`, `pairsLT`, `checkSimpleGroup`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.Bench

open Polynomial Equiv GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.Omega2fSLP

/-! ## 1. Computable Primitive Evaluator & Benchmark Oracle -/

/-- Exact computable evaluator for `PrimOp`, mirroring `PrimOp.eval`. -/
def primEvalC : (o : PrimOp) → o.Ans
  | .zadd a b => a + b
  | .zsub a b => a - b
  | .zmul a b => a * b
  | .zdiv a b => a / b
  | .zmod a b => a % b
  | .zle a b => decide (a ≤ b)
  | .qadd a b => a + b
  | .qsub a b => a - b
  | .qmul a b => a * b
  | .qdiv a b => a / b
  | .qle a b => decide (a ≤ b)
  | .qround a => (2 * a.num + (a.den : ℤ)).fdiv (2 * (a.den : ℤ))
  | .step => ()

/-- Hook table for non-primitive `Query` constructors in `mkBenchOracle`. -/
structure BenchOracleHooks where
  approxRoots : ℤ[X] → ℕ → List (ℚ × ℚ) := fun _ _ => []
  factorQ : ℤ[X] → List ℤ[X] := fun f => [f]
  factorNF : NFData → NFPoly → List NFPoly := fun _ _ => []
  landau : NFData → NFPoly → ℕ → Option LandauOut := fun _ _ _ => none
  subfieldChain : ℤ[X] → List (List ℚ) := fun _ => []
  cartesianFactor : (Γ : GraphData) → FHSOut Γ.N := fun Γ =>
    { s := 1
      sizes := fun _ => Γ.N
      factor := fun _ => Γ.adj
      coord := fun v _ => v }
  finiteField : ℕ → ℕ → ℤ[X] := fun _ _ => ⟨0⟩
  ffRoots : ℕ → ℤ[X] → ℤ[X] → List ℤ[X] := fun _ _ _ => []
  factorRefine : List ℕ → List ℕ := fun _ => []
  cost : Query → ℕ := fun _ => 1

/-- Construct a computable `GOracle` backed by `primEvalC` and lookup hooks `hooks`. -/
def mkBenchOracle (hooks : BenchOracleHooks := {}) : GOracle where
  ans
    | .approxRoots f P => hooks.approxRoots f P
    | .factorQ f => hooks.factorQ f
    | .factorNF K g => hooks.factorNF K g
    | .landau K g b => hooks.landau K g b
    | .subfieldChain f => hooks.subfieldChain f
    | .cartesianFactor Γ => hooks.cartesianFactor Γ
    | .finiteField p κ => hooks.finiteField p κ
    | .ffRoots p m g => hooks.ffRoots p m g
    | .factorRefine l => hooks.factorRefine l
    | .prim o => primEvalC o
  cost := hooks.cost

/-- Default benchmark oracle with empty lookup hooks and `primEvalC`. -/
def defaultBenchOracle : GOracle := mkBenchOracle {}

theorem primEvalC_eq_eval (o : PrimOp) : primEvalC o = o.eval := by
  cases o with
  | qround a =>
    change (2 * a.num + (a.den : ℤ)).fdiv (2 * (a.den : ℤ)) = round a
    rw [round_eq]
    symm
    rw [Int.floor_eq_iff]
    set num : ℤ := 2 * a.num + (a.den : ℤ)
    set den : ℤ := 2 * (a.den : ℤ)
    have hden_pos : (0 : ℤ) < den := by
      have : 0 < a.den := Nat.pos_of_ne_zero a.den_nz
      omega
    have hdiv_eq : num.fdiv den = num / den := Int.fdiv_eq_ediv_of_nonneg num (le_of_lt hden_pos)
    rw [hdiv_eq]
    have hlo : (num / den) * den ≤ num := by
      have h := Int.ediv_mul_add_emod num den
      have hr : 0 ≤ num % den := Int.emod_nonneg num (ne_of_gt hden_pos)
      linarith
    have hhi : num < (num / den + 1) * den := by
      have h := Int.ediv_mul_add_emod num den
      have hr : num % den < den := Int.emod_lt_of_pos num hden_pos
      linarith
    have ha : a + 1 / 2 = (num : ℚ) / (den : ℚ) := by
      have hden_q : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
      rw [← Rat.num_div_den a]
      dsimp only [num, den]
      push_cast
      field_simp [hden_q]
    have hden_qpos : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
    rw [ha]
    constructor
    · rw [le_div_iff₀ hden_qpos]
      exact_mod_cast hlo
    · rw [div_lt_iff₀ hden_qpos]
      have hhi' : (num : ℚ) < ((num / den + 1 : ℤ) : ℚ) * (den : ℚ) := by exact_mod_cast hhi
      simpa using hhi'
  | _ => rfl

/-! ## 2. Benchmark Helpers -/

/-- Tail-recursive evaluator for `GProg α` returning `(result, queryCount, totalCost)` in a single pass. -/
def runProgBench {α : Type} (O : GOracle) (p : GProg α) : α × ℕ × ℕ :=
  let rec go (qAcc cAcc : ℕ) : GProg α → α × ℕ × ℕ
    | .pure a => (a, qAcc, cAcc)
    | .query q k => go (qAcc + 1) (cAcc + O.cost q) (k (O.ans q))
  go 0 0 p

theorem runProgBench_go_eq {α : Type} (O : GOracle) (qAcc cAcc : ℕ) (p : GProg α) :
    runProgBench.go O qAcc cAcc p = (p.run O, qAcc + p.queries O, cAcc + p.cost O) := by
  induction p generalizing qAcc cAcc with
  | pure a => simp [runProgBench.go]
  | query q k ih =>
    simp only [runProgBench.go, Prog.run_query, Prog.queries_query, Prog.cost_query]
    rw [ih]
    ext <;> simp <;> omega

theorem runProgBench_eq {α : Type} (O : GOracle) (p : GProg α) :
    runProgBench O p = (p.run O, p.queries O, p.cost O) := by
  simpa [runProgBench] using runProgBench_go_eq O 0 0 p

/-- Run a `GProg` against `defaultBenchOracle` in `IO`, returning `(result, queries, cost, elapsedMs)`. -/
def benchProgIO {α : Type} (p : GProg α) : IO (α × ℕ × ℕ × Nat) := do
  let t0 ← IO.monoMsNow
  let (res, q, c) := runProgBench defaultBenchOracle p
  let t1 ← IO.monoMsNow
  pure (res, q, c, t1 - t0)

/-- Construct standard `S_n` generators `[swap 0 1, (0 1 ... n-1)]` when `2 ≤ n`. -/
def symStdGens (n : ℕ) : List (Perm (Fin n)) :=
  if hn : 2 ≤ n then
    let s : Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    let c : Perm (Fin n) := List.formPerm (List.finRange n)
    [s, c]
  else []

/-- Construct a redundant generator list of length `2 * m + 2` for `S_n` (`2 ≤ n`). -/
def redundantSymGens (n m : ℕ) : List (Perm (Fin n)) :=
  match symStdGens n with
  | [s, c] =>
    let pows := (List.range m).flatMap fun k =>
      let ck := c ^ (k + 1)
      [ck, s * ck]
    s :: c :: pows
  | gs => gs

/-- Construct dihedral `D_n` generators `[cycle, reflection]` in `Perm (Fin n)` when `2 ≤ n`. -/
def dihedralGens (n : ℕ) : List (Perm (Fin n)) :=
  if hn : 2 ≤ n then
    let c : Perm (Fin n) := List.formPerm (List.finRange n)
    let r : Perm (Fin n) :=
      { toFun := fun i => ⟨n - 1 - i.1, by omega⟩
        invFun := fun i => ⟨n - 1 - i.1, by omega⟩
        left_inv := fun i => by ext; dsimp; omega
        right_inv := fun i => by ext; dsimp; omega }
    [c, r]
  else []

/-- Run `PolyTools` benchmark for growing degree `n`: `simsReduceP` on `S_n` and `stabChainP`/`memGenP` on `D_n`. -/
def benchPolyToolsGrowingCase (n : ℕ) : IO String := do
  let redGens := redundantSymGens n n
  let dGens := dihedralGens n
  let t0 ← IO.monoMsNow
  let (red, qRed, _) := runProgBench defaultBenchOracle (simsReduceP redGens)
  let t1 ← IO.monoMsNow
  let (chain, qChain, _) := runProgBench defaultBenchOracle (stabChainP n dGens)
  let t2 ← IO.monoMsNow
  let probe := match dGens with | g :: _ => g | [] => 1
  let (isMem, qMem, _) := runProgBench defaultBenchOracle (memGenP n dGens probe)
  let t3 ← IO.monoMsNow
  pure s!"PolyTools(D_n) n={n}: simsReduce(|in|={redGens.length}, |out|={red.length}, q={qRed}, {t1 - t0}ms), stabChain(levels={chain.length}, q={qChain}, {t2 - t1}ms), memGen={isMem}(q={qMem}, {t3 - t2}ms)"

/-- Run `PolyTools` `stabChainP`/`memGenP` benchmark on full `S_n` for moderate degrees. -/
def benchPolyToolsSymCase (n : ℕ) : IO String := do
  let gens := symStdGens n
  let t0 ← IO.monoMsNow
  let (chain, qChain, _) := runProgBench defaultBenchOracle (stabChainP n gens)
  let t1 ← IO.monoMsNow
  let probe := match gens with | g :: _ => g | [] => 1
  let (isMem, qMem, _) := runProgBench defaultBenchOracle (memGenP n gens probe)
  let t2 ← IO.monoMsNow
  pure s!"PolyTools(S_n) n={n}: stabChain(levels={chain.length}, q={qChain}, {t1 - t0}ms), memGen={isMem}(q={qMem}, {t2 - t1}ms)"

/-- Construct `(B₁, Wθ, VS)` of dimensions `D × S` (`S = 2 * D`) with `B₁ * diag(x) * [Wθᵀ | VSᵀ] = diag(x_0, ..., x_{D-1})`. -/
def mkDiagMProjInputs (D : ℕ) : List (List ℤ) × List (List ℤ) × List (List ℤ) :=
  let S := 2 * D
  let rows : List (List ℤ) := (List.range D).map fun i =>
    (List.range S).map fun s => if s == i then 1 else 0
  let split := D / 2
  (rows, rows.take split, rows.drop split)

/-- Run `Omega2fSLP` benchmark for size `D`: `mProjSLPP`, `ryserPermSLPP`, `altFrameDetSLPP`. -/
def benchOmega2fSLPCase (D : ℕ) : IO String := do
  let S := 2 * D
  let (b1, wth, vs) := mkDiagMProjInputs D
  let t0 ← IO.monoMsNow
  let (mp, qMp, _) := runProgBench defaultBenchOracle (mProjSLPP D S b1 wth vs)
  let mpVal := mp.eval (fun s : Fin S => (s.1 : ℤ) + 1)
  let t1 ← IO.monoMsNow
  let (rp, qRp, _) := runProgBench defaultBenchOracle (ryserPermSLPP D)
  let rpVal := rp.eval (fun _ : Fin (D * D) => (1 : ℤ))
  let t2 ← IO.monoMsNow
  let (af, qAf, _) := runProgBench defaultBenchOracle (altFrameDetSLPP D)
  let afVal := af.eval (fun idx : Fin (D * D) =>
    if idx.1 / D == idx.1 % D then ((idx.1 / D : ℤ) + 1) else 0)
  let t3 ← IO.monoMsNow
  pure s!"Omega2fSLP D={D}: mProj(gates={mp.gates.length}, q={qMp}, val={mpVal}, {t1 - t0}ms), ryser(gates={rp.gates.length}, q={qRp}, perm(J)={rpVal}, {t2 - t1}ms), altFrame(gates={af.gates.length}, q={qAf}, det={afVal}, {t3 - t2}ms)"

/-- Cyclic group addition table on `Fin t` (non-simple abelian check baseline). -/
def cyclicMulT (t : ℕ) (ht : 0 < t) (a b : Fin t) : Fin t :=
  ⟨(a.1 + b.1) % t, Nat.mod_lt _ ht⟩

/-- Cyclic group inverse table on `Fin t`. -/
def cyclicInvT (t : ℕ) (ht : 0 < t) (a : Fin t) : Fin t :=
  if ha : a.1 = 0 then ⟨0, ht⟩ else ⟨t - a.1, Nat.sub_lt ht (Nat.pos_of_ne_zero ha)⟩

/-- Dihedral group `D_m` multiplication table on `Fin (2 * m)` (`x < m` is `r^x`, `x ≥ m` is `s r^{x - m}`). -/
def dihedralMulT (m : ℕ) (hm : 0 < m) (a b : Fin (2 * m)) : Fin (2 * m) :=
  let t := 2 * m
  have ht : 0 < t := by omega
  let ia := a.1 / m
  let ja := a.1 % m
  let ib := b.1 / m
  let jb := b.1 % m
  let jNew := if ib == 0 then (ja + jb) % m else (m + jb - ja % m) % m
  let iNew := (ia + ib) % 2
  ⟨iNew * m + jNew, by
    have hi : iNew < 2 := by dsimp only [iNew]; exact Nat.mod_lt _ (by omega)
    have hj : jNew < m := by
      dsimp only [jNew]
      split_ifs <;> exact Nat.mod_lt _ hm
    nlinarith⟩

/-- Construct a cycle graph `C_m` as `GraphData`. -/
def cycleGraphData (m : ℕ) : GraphData where
  N := m
  adj i j := decide ((i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1)

/-- Run `PhaseA_SD` benchmark for parameter `k`: `encodeVec`/`decodeVec`, `sdCandidates`, `pairsLT`, `checkSimpleGroup`, and `sdRelRecoverP`. -/
def benchPhaseASDCase (k : ℕ) : IO String := do
  let t := 60
  have ht : 0 < t := by omega
  let t0 ← IO.monoMsNow
  let v : Fin k → Fin t := fun j => ⟨(j.1 * 7 + 3) % t, Nat.mod_lt _ ht⟩
  let code := encodeVec t k v
  let dec := decodeVec t ht k code
  let roundOk := (List.finRange k).all fun j => dec j == v j
  let t1 ← IO.monoMsNow
  let mCand := 2 ^ (k + 10)
  let cands := sdCandidates mCand
  let t2 ← IO.monoMsNow
  let pairs := pairsLT (List.range (k * 4))
  let t3 ← IO.monoMsNow
  let dm := k + 2
  have hdm : 0 < dm := by omega
  let mulD := dihedralMulT dm hdm
  let invD := computeInvArr (2 * dm) (by omega) mulD
  let isSimp := checkSimpleGroup (2 * dm) (by omega) mulD (fun a => invD.getD a.1 ⟨0, by omega⟩)
  let cOrd := dm + 1
  let isSimpC := checkSimpleGroup cOrd (by omega) (cyclicMulT cOrd (by omega)) (cyclicInvT cOrd (by omega))
  let t4 ← IO.monoMsNow
  let (recOpt, qRec, _) := runProgBench defaultBenchOracle (sdRelRecoverP (k + 4) [cycleGraphData (k + 4)])
  let t5 ← IO.monoMsNow
  pure s!"PhaseA_SD k={k}: encode/decode={roundOk} ({t1 - t0}ms), sdCandidates(m=2^{k+10}, len={cands.length}, {t2 - t1}ms), pairsLT(n={k*4}, len={pairs.length}, {t3 - t2}ms), checkSimple(D_{dm}={isSimp}, C_{cOrd}={isSimpC}, {t4 - t3}ms), sdRelRecover(m={k+4}, ok={recOpt.isSome}, q={qRec}, {t5 - t4}ms)"

/-- Full benchmark runner printing per-suite timings and total elapsed ms. -/
def runBenchSuite : IO Unit := do
  let tStart ← IO.monoMsNow
  IO.println "=== GaloisGroups.E2E.Primitive.Bench ==="
  for n in [6, 10, 14, 18] do
    IO.println (← benchPolyToolsGrowingCase n)
  for n in [6, 8, 10] do
    IO.println (← benchPolyToolsSymCase n)
  for d in [2, 3, 4, 5] do
    IO.println (← benchOmega2fSLPCase d)
  for k in [4, 8, 12, 16] do
    IO.println (← benchPhaseASDCase k)
  let tEnd ← IO.monoMsNow
  IO.println s!"Total bench elapsed: {tEnd - tStart} ms"

section ComputabilityChecks

#assert_computable primEvalC mkBenchOracle defaultBenchOracle runProgBench
  benchProgIO symStdGens redundantSymGens dihedralGens benchPolyToolsGrowingCase
  benchPolyToolsSymCase mkDiagMProjInputs benchOmega2fSLPCase cyclicMulT cyclicInvT
  dihedralMulT cycleGraphData benchPhaseASDCase runBenchSuite

end ComputabilityChecks

/-! ## 3. `#eval` Benchmark Suites -/

#eval runBenchSuite

/-!
## 4. Extension Anchor for M6 Layer 2–3 Benchmarks

M6 will append growing-input `#eval` suites below for:
- `WreathLift` (`bfsTransversalP`, `giantCoreTreeP`);
- `PhaseC_HA` (`zvecEquivFin`, `permOfTables`, `f3AltB1ModelP`);
- `PhaseD_AS` (`buildDomClasses`, `algorithmGP`);
- `Main` end-to-end (`primitiveQRHFreeProg`, `primitiveMainQRHFreeProg`) via `mkBenchOracle`.
-/

end GaloisGroups.E2E.Primitive.Bench
