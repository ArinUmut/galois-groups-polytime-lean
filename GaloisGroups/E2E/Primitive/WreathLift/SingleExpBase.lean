import GaloisGroups.E2E.Core.ContractsWP1
import GaloisGroups.E2E.Three.AlgCore
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Main.GiantRelProg
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetupBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreTree
import GaloisGroups.E2E.Primitive.WreathLift.C2WreathExtract
import GaloisGroups.E2E.Primitive.WreathLift.Case2Lift

/-!
# Single-Exponential Galois Solver and Cameron Wreath Lifting Base (`SingleExpBase`)

Provides the computable programs, computability checks, correctness specifications, and
Cameron/Landau cost bounds from Section 4 of `Full_B_Algorithm.md` (Theorem 0.1 & Corollary 0.2):

1. `askSubfieldChainP`, `wreathBaseEmbedP`, `singleExpLandauP`, `singleExpImpBodyP`,
   `singleExpGalP`, `c2TopGalP`, and `cameronWreathLiftP`.
2. `#assert_computable` checks on all seven programs.
3. Unconditional generator-length bound `singleExpGalP_len_le` (`≤ f.natDegree ^ 2`), primitive
   CFSG-free & QRH-free completeness `singleExpGalP_prim_spec`, small-group (`|G| ≤ 4 ^ n`)
   general completeness `singleExpGalP_small_spec` (covering both primitive and imprimitive
   inputs), and `cameronWreathLiftP` branch specs and complexity bound.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Computable helper programs and top-level drivers -/

section Programs

/-- Query the Landau–Miller subfield chain `.subfieldChain f`.

Uncharged local steps: none (one oracle query). -/
def askSubfieldChainP (f : ℤ[X]) : GProg (List (List ℚ)) :=
  ask (.subfieldChain f)

/-- Embed a generating list `Pgens : List (Perm (Fin r))` into `Perm (Fin (m * r))` acting trivially
on fiber coordinates via `wrToFinPerm ⟨fun _ => 1, g⟩`.

Uncharged local steps: building the `m * r` permutation tables for `Pgens` (`O(|Pgens| · (m * r))`,
charged by `stepsLinP`). -/
def wreathBaseEmbedP (m r : ℕ) (Pgens : List (Perm (Fin r))) :
    GProg (List (Perm (Fin (m * r)))) := do
  stepsLinP ((Pgens.length + 1) * (m * r + 1) + 1)
  pure (Pgens.map fun g => wrToFinPerm (m := m) ⟨fun _ => 1, g⟩)

/-- Bounded-order Landau enumeration (`≤ 4 ^ f.natDegree`) with giant parity fallback (`A_n` / `S_n`),
Schreier–Sims-reduced so output length never exceeds `f.natDegree ^ 2`. -/
def singleExpLandauP (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let lan? ← Core.landauLabP f a (4 ^ f.natDegree)
  match lan? with
  | some els =>
    let reds ← simsReduceP els
    pure (some reds)
  | none =>
    let isAlt ← Core.parityP f a
    let reds ← simsReduceP (giantGens f.natDegree (!isAlt))
    pure (some reds)

/-- Subfield-chain decomposition and Case 2 / Case 1 wreath-lift driver for `r < f.natDegree`
(or `4 ^ f.natDegree < |Gal(f)|`).

Uncharged local steps: `4 ^ r` arithmetic, `Fin` casts, and `a.take r` (`O(r + n)`), plus
`askSubfieldChainP`, `nf.primElt`, `nf.minPoly`, `RelNF.landauLabRelP`, `case2LiftP`,
`c2WreathExtractP`, `wreathBaseEmbedP`, and `simsReduceP`. -/
def singleExpImpBodyP (nf : NFSubProg) (f : ℤ[X]) (a : List (ℚ × ℚ)) (rBound : ℕ) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let chain ← askSubfieldChainP f
  let r := min (max 1 chain.length) f.natDegree
  if _hr : 1 ≤ r ∧ r ≤ rBound then
    let m := f.natDegree / r
    if hmr : m * r = f.natDegree ∧ r ≤ a.length then
      let primOut ← nf.primElt towerRatNF (intPolyToNF f) (a.headD (0, 0))
      let K_base := primOut.1
      let h_fiber ← nf.minPoly towerRatNF K_base primOut.2.1 primOut.2.2
      let aSub := a.take r
      have haSub : aSub.length = r := by
        simp [aSub, List.length_take, hmr.2]
      let base? ← landauLabRelP towerRatNF (intPolyToNF f) aSub (4 ^ r)
      let Pgens : List (Perm (Fin r)) ← match base? with
        | some els => simsReduceP (els.map (Equiv.permCongr (finCongr haSub)))
        | none => simsReduceP (giantGens r true)
      let rel? ← landauLabRelP K_base h_fiber a (4 ^ min m rBound)
      match rel? with
      | some els =>
        let _relReds ← simsReduceP els
        let lifted ← case2LiftP f a K_base r Pgens [] [Pgens]
        match lifted.head? with
        | none => pure none
        | some Q =>
          let emb ← wreathBaseEmbedP m r Q
          let reds ← simsReduceP (emb.map (Equiv.permCongr (finCongr hmr.1)))
          pure (some reds)
      | none =>
        let cands ← c2WreathExtractP f a K_base m r Pgens []
        match cands.head? with
        | none => pure none
        | some cand =>
          let reds ← simsReduceP (cand.gens.map (Equiv.permCongr (finCongr hmr.1)))
          pure (some reds)
    else
      pure none
  else
    pure none

/-- **Theorem 0.1 (`Full_B_Algorithm.md`)**: deterministic single-exponential `2^{O(r)} poly(s)`
Galois group solver on labelled roots, CFSG-free and QRH-free. Uses `Core.landauLabP` whenever
`f.natDegree ≤ rBound` before falling back to `singleExpImpBodyP`. -/
def singleExpGalP (_stage : RootStageProg) (nf : NFSubProg) (f : ℤ[X])
    (a : List (ℚ × ℚ)) (rBound : ℕ) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let isPrim ← Core.primTest f
  if _hnr : isPrim = true ∧ f.natDegree ≤ rBound then
    singleExpLandauP f a
  else if _hdeg : f.natDegree ≤ rBound then
    let lan? ← Core.landauLabP f a (4 ^ f.natDegree)
    match lan? with
    | some els =>
      let reds ← simsReduceP els
      pure (some reds)
    | none =>
      singleExpImpBodyP nf f a rBound
  else
    singleExpImpBodyP nf f a rBound

/-- Top-level `C_2 ≀ T` quotient Galois solver targeting `|U| ≤ 2^r * r!`, delegating to
`singleExpGalP`. -/
def c2TopGalP (stage : RootStageProg) (nf : NFSubProg) (U : ℤ[X])
    (a : List (ℚ × ℚ)) (rBound : ℕ) :
    GProg (Option (List (Perm (Fin U.natDegree)))) :=
  singleExpGalP stage nf U a rBound

/-- **Corollary 0.2 (`Full_B_Algorithm.md`)**: `2^{O(r)} poly(m, r, s)` wreath-lifting driver for
Cameron / giant-tower groups, using `giantCoreTreeP` and `giantRelTestP` (for arbitrary `m`)
instead of `4 ^ m` Landau enumeration.

Uncharged local steps: those of `giantCoreTreeP`, `giantRelTestP`, `c2WreathExtractP`,
`simsReduceP`, `RelNF.landauLabRelP`, `case2LiftP`, and `wreathBaseEmbedP`. -/
def cameronWreathLiftP (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData) (h_fiber : NFPoly)
    (m r : ℕ) (Pgens : List (Perm (Fin r)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) :
    GProg (Option (List (Perm (Fin (m * r))))) := do
  let _tree ← giantCoreTreeP stage nf f a r Pgens
  let isGiant ← giantRelTestP stage K_base h_fiber
  if isGiant then
    let cands ← c2WreathExtractP f a K_base m r Pgens conjPairs
    match cands.head? with
    | none => pure none
    | some cand => pure (some cand.gens)
  else
    let P_red ← simsReduceP Pgens
    let _rel? ← landauLabRelP K_base h_fiber a (4 ^ min m r)
    let lifted ← case2LiftP f a K_base r P_red conjPairs [P_red]
    match lifted.head? with
    | none => pure none
    | some Q =>
      let emb ← wreathBaseEmbedP m r Q
      pure (some emb)

end Programs

/-! ## 2. Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.askSubfieldChainP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.askSubfieldChainP

/-- info: GaloisGroups.E2E.Primitive.wreathBaseEmbedP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.wreathBaseEmbedP

/-- info: GaloisGroups.E2E.Primitive.singleExpLandauP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.singleExpLandauP

/-- info: GaloisGroups.E2E.Primitive.singleExpImpBodyP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.singleExpImpBodyP

/-- info: GaloisGroups.E2E.Primitive.singleExpGalP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.singleExpGalP

/-- info: GaloisGroups.E2E.Primitive.c2TopGalP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.c2TopGalP

/-- info: GaloisGroups.E2E.Primitive.cameronWreathLiftP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.cameronWreathLiftP

end ComputabilityChecks

/-! ## 3. Algebraic, size, and generator-length helpers -/

noncomputable section SpecsAndCosts

theorem intPolyToNF_size_le (f : ℤ[X]) :
    (intPolyToNF f).size ≤ 3 * (f.natDegree + polySize f + 2) := by
  have hsum : ((intPolyToNF f).map listSize).sum =
      (∑ k ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff k)) + 3 * (f.natDegree + 1) := by
    simp only [intPolyToNF, List.map_map]
    have haux : ∀ m : ℕ, ((List.range m).map fun k => listSize [(f.coeff k : ℚ)]).sum =
        (∑ k ∈ Finset.range m, bitLen (f.coeff k)) + 3 * m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          Finset.sum_range_succ, ih]
        have hrat : ratSize (f.coeff k : ℚ) = bitLen (f.coeff k) + 2 := by
          simp [ratSize, Rat.num_intCast, Rat.den_intCast, bitLen]
        have hls : listSize [(f.coeff k : ℚ)] = ratSize (f.coeff k : ℚ) + 1 := by simp [listSize]
        omega
    exact haux (f.natDegree + 1)
  have hsz : (intPolyToNF f).size = ((intPolyToNF f).map listSize).sum + 1 := rfl
  have hps : ∑ k ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff k) = polySize f := rfl
  omega

theorem approxListSize_take_le (a : List (ℚ × ℚ)) (r : ℕ) :
    approxListSize (a.take r) ≤ approxListSize a := by
  induction a generalizing r with
  | nil => simp [approxListSize]
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [List.take_zero, approxListSize, List.map_nil, List.sum_nil]
      omega
    | succ r =>
      simp only [List.take_succ_cons, approxListSize, List.map_cons, List.sum_cons]
      have := ih r
      simp only [approxListSize] at this
      omega

theorem approxSize_headD_zero_le (a : List (ℚ × ℚ)) :
    approxSize (a.headD (0, 0)) ≤ approxListSize a + 6 := by
  cases a with
  | nil =>
    simp [approxSize, ratSize, bitLen]
  | cons x xs =>
    simp only [List.headD_cons, approxListSize, List.map_cons, List.sum_cons]
    omega

theorem se_landauLabRelP_length_le (O : GOracle) (K : NFData) (g : NFPoly)
    (a : List (ℚ × ℚ)) (b : ℕ) {els : List (Perm (Fin a.length))}
    (hres : (landauLabRelP K g a b).run O = some els) :
    els.length ≤ b := by
  simp only [landauLabRelP, Prog.run_bind] at hres
  cases hr : (landauQ K g b).run O with
  | none =>
    simp [hr, Prog.run_pure'] at hres
  | some out =>
    simp only [hr, Prog.run_bind, Prog.run_pure', assembleRel] at hres
    split_ifs at hres
    cases hres
    rw [List.length_map, List.length_take]
    exact Nat.min_le_left _ _

theorem length_swapGens_le (n : ℕ) : (swapGens n).length ≤ n * n := by
  have haux : ∀ (l : List (Fin n)),
      (l.flatMap fun a => ((List.finRange n).filter fun b => decide (a < b)).map (swap a)).length ≤
        l.length * n := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Nat.succ_mul]
      have h1 : ((List.finRange n).filter fun b => decide (a < b)).length ≤ n :=
        (List.length_filter_le _ _).trans (by simp)
      omega
  simpa [swapGens] using haux (List.finRange n)

theorem length_dswapGens_le (n : ℕ) : (dswapGens n).length ≤ n ^ 4 := by
  have haux : ∀ (l : List (Perm (Fin n))),
      (l.flatMap fun s => (swapGens n).map (s * ·)).length ≤ l.length * (swapGens n).length := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Nat.succ_mul]
      omega
  have hsw := length_swapGens_le n
  have hd : (dswapGens n).length ≤ (n * n) * (n * n) :=
    (haux (swapGens n)).trans (Nat.mul_le_mul hsw hsw)
  have hpow4 : (n * n) * (n * n) = n ^ 4 := by ring
  exact hd.trans_eq hpow4

theorem length_giantGens_le (n : ℕ) (b : Bool) : (giantGens n b).length ≤ n ^ 4 := by
  cases b with
  | true =>
    simp only [giantGens, ↓reduceIte]
    have hsw := length_swapGens_le n
    have hsq : n * n ≤ n ^ 4 := by
      cases n with
      | zero => simp
      | succ k =>
        have h1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
        calc (k + 1) * (k + 1) ≤ (k + 1) * (k + 1) * ((k + 1) * (k + 1)) :=
            Nat.le_mul_of_pos_right _ h1
          _ = (k + 1) ^ 4 := by ring
    exact hsw.trans hsq
  | false =>
    simpa [giantGens] using length_dswapGens_le n

theorem length_threeCyclesL_le (m : ℕ) : (threeCyclesL m).length ≤ m ^ 3 := by
  have h1 : (List.finRange m).length = m := List.length_finRange
  have hflat : ∀ (f : Fin m → List (Fin m × Fin m × Fin m)) (k : ℕ)
      (hf : ∀ a, (f a).length ≤ k) (l : List (Fin m)),
      (l.flatMap f).length ≤ l.length * k := by
    intro f k hf l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := hf a
      omega
  have hinner : ∀ a : Fin m,
      ((List.finRange m).flatMap fun b =>
        ((List.finRange m).filter fun c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)).map fun c => (a, b, c)).length ≤
        m * m := by
    intro a
    refine (hflat _ m (fun b => ?_) (List.finRange m)).trans (by simp [h1])
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have htr : (tripleList m).length ≤ m * (m * m) := by
    simpa [tripleList, h1] using hflat _ (m * m) hinner (List.finRange m)
  rw [threeCyclesL, List.length_map]
  calc (tripleList m).length ≤ m * (m * m) := htr
    _ = m ^ 3 := by ring

theorem c2WreathExtractP_gens_length_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (K : NFData) (m r : ℕ) (H_gens : List (Perm (Fin r)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)))
    {cand : WreathCandidate m r} (hcand : cand ∈ (c2WreathExtractP f a K m r H_gens conjPairs).run O) :
    cand.gens.length ≤ r * r + r * m ^ 3 := by
  simp only [c2WreathExtractP, Prog.run_bind, Prog.run_pure', List.mem_filterMap] at hcand
  obtain ⟨χ, -, hif⟩ := hcand
  split_ifs at hif
  cases hif
  simp only [liftC2CharacterGens, List.length_append, List.length_map]
  have hred := (homMuPP_spec O r 2 H_gens).2.1
  have htop : ((((homMuPP r 2 H_gens).run O).reds.zip χ)).length ≤ r * r :=
    (by rw [List.length_zip]; exact Nat.min_le_left _ _ :
      ((((homMuPP r 2 H_gens).run O).reds.zip χ)).length ≤ ((homMuPP r 2 H_gens).run O).reds.length).trans hred
  have halt : (altBaseGens m r).length ≤ r * m ^ 3 := by
    have hflat : ∀ (l : List (Fin r)),
        ((l.flatMap fun blk => (threeCyclesL m).map fun τ =>
          wrToFinPerm (m := m) ⟨fun j => if j = blk then τ else 1, 1⟩)).length ≤
          l.length * m ^ 3 := by
      intro l
      induction l with
      | nil => simp
      | cons blk l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          Nat.succ_mul]
        have := length_threeCyclesL_le m
        omega
    simpa [altBaseGens] using hflat (List.finRange r)
  omega

theorem exp_poly_pow_le {A B C r X E : ℕ} (hEC : E ≤ C) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    (A * 2 ^ (B * r) * X ^ B) ^ E ≤ A ^ C * 2 ^ (B * C * r) * X ^ (B * C) := by
  have h1 : 1 ≤ A * 2 ^ (B * r) * X ^ B :=
    Nat.mul_pos (Nat.mul_pos hA (Nat.one_le_pow _ 2 (by omega))) (Nat.one_le_pow _ X hX)
  calc (A * 2 ^ (B * r) * X ^ B) ^ E
      ≤ (A * 2 ^ (B * r) * X ^ B) ^ C := Nat.pow_le_pow_right h1 hEC
    _ = A ^ C * (2 ^ (B * r)) ^ C * (X ^ B) ^ C := by rw [mul_pow, mul_pow]
    _ = A ^ C * 2 ^ (B * C * r) * X ^ (B * C) := by
        rw [← pow_mul, ← pow_mul]; ring_nf

/-! ## 4. Generator length, primitive, and small-group specifications -/

private theorem singleExpImpBodyP_len_le {O : GOracle} {nf : NFSubProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {rBound : ℕ} {gens : List (Perm (Fin f.natDegree))}
    (hres : (singleExpImpBodyP nf f a rBound).run O = some gens) :
    gens.length ≤ f.natDegree ^ 2 := by
  unfold singleExpImpBodyP at hres
  simp only [Prog.run_bind] at hres
  split_ifs at hres with hr hmr
  · set chain := (askSubfieldChainP f).run O
    set r := min (max 1 chain.length) f.natDegree
    set m := f.natDegree / r
    set primOut := (nf.primElt towerRatNF (intPolyToNF f) (a.headD (0, 0))).run O
    set K_base := primOut.1
    set h_fiber := (nf.minPoly towerRatNF K_base primOut.2.1 primOut.2.2).run O
    set aSub := a.take r
    have haSub : aSub.length = r := by simp [aSub, List.length_take, hmr.2]
    set base? := (landauLabRelP towerRatNF (intPolyToNF f) aSub (4 ^ r)).run O
    have hrun_tail : ∀ Pgens : List (Perm (Fin r)), (do
        let rel? ← landauLabRelP K_base h_fiber a (4 ^ min m rBound)
        match rel? with
        | some els =>
          let _relReds ← simsReduceP els
          let lifted ← case2LiftP f a K_base r Pgens [] [Pgens]
          match lifted.head? with
          | none => pure none
          | some Q =>
            let emb ← wreathBaseEmbedP m r Q
            let reds ← simsReduceP (emb.map (Equiv.permCongr (finCongr hmr.1)))
            pure (some reds)
        | none =>
          let cands ← c2WreathExtractP f a K_base m r Pgens []
          match cands.head? with
          | none => pure none
          | some cand =>
            let reds ← simsReduceP (cand.gens.map (Equiv.permCongr (finCongr hmr.1)))
            pure (some reds) : GProg (Option (List (Perm (Fin f.natDegree))))).run O = some gens →
        gens.length ≤ f.natDegree ^ 2 := by
      intro Pgens hrun_rel
      rw [Prog.run_bind] at hrun_rel
      cases hrel : (landauLabRelP K_base h_fiber a (4 ^ min m rBound)).run O with
      | some els =>
        rw [hrel] at hrun_rel
        dsimp only at hrun_rel
        rw [Prog.run_bind, Prog.run_bind] at hrun_rel
        cases hhd : ((case2LiftP f a K_base r Pgens [] [Pgens]).run O).head? with
        | none => rw [hhd] at hrun_rel; simp [Prog.run_pure'] at hrun_rel
        | some Q =>
          rw [hhd] at hrun_rel
          dsimp only at hrun_rel
          rw [Prog.run_bind, Prog.run_bind, Prog.run_pure'] at hrun_rel
          injection hrun_rel with hgens
          subst hgens
          simpa [sq] using (simsReduceP_spec O _).2
      | none =>
        rw [hrel] at hrun_rel
        dsimp only at hrun_rel
        rw [Prog.run_bind] at hrun_rel
        cases hhd : ((c2WreathExtractP f a K_base m r Pgens []).run O).head? with
        | none => rw [hhd] at hrun_rel; simp [Prog.run_pure'] at hrun_rel
        | some cand =>
          rw [hhd] at hrun_rel
          dsimp only at hrun_rel
          rw [Prog.run_bind, Prog.run_pure'] at hrun_rel
          injection hrun_rel with hgens
          subst hgens
          simpa [sq] using (simsReduceP_spec O _).2
    rw [Prog.run_bind, Prog.run_bind, Prog.run_bind] at hres
    have hbase_eq : (landauLabRelP towerRatNF (intPolyToNF f)
        (List.take (min (max 1 (Prog.run O (askSubfieldChainP f)).length) f.natDegree) a)
        (4 ^ min (max 1 (Prog.run O (askSubfieldChainP f)).length) f.natDegree)).run O = base? := rfl
    cases hbase : base? with
    | some els =>
      rw [← hbase_eq] at hbase
      rw [hbase] at hres
      dsimp only at hres
      rw [Prog.run_bind] at hres
      exact hrun_tail _ hres
    | none =>
      rw [← hbase_eq] at hbase
      rw [hbase] at hres
      dsimp only at hres
      rw [Prog.run_bind] at hres
      exact hrun_tail _ hres
  all_goals simp [Prog.run_pure'] at hres

/-- Every output list returned by `singleExpGalP` has length at most `f.natDegree ^ 2`,
unconditionally on `O`, `stage`, `nf`, and `(f, a, rBound)`. -/
theorem singleExpGalP_len_le (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (rBound : ℕ) {gens : List (Perm (Fin f.natDegree))}
    (hres : (singleExpGalP stage nf f a rBound).run O = some gens) :
    gens.length ≤ f.natDegree ^ 2 := by
  unfold singleExpGalP at hres
  simp only [Prog.run_bind] at hres
  split_ifs at hres with hnr hdeg
  · simp only [singleExpLandauP, Prog.run_bind] at hres
    cases hlan : (Core.landauLabP f a (4 ^ f.natDegree)).run O with
    | some els =>
      simp only [hlan, Prog.run_bind, Prog.run_pure'] at hres
      injection hres with hgens
      subst hgens
      simpa [sq] using (simsReduceP_spec O els).2
    | none =>
      simp only [hlan, Prog.run_bind, Prog.run_pure'] at hres
      injection hres with hgens
      subst hgens
      simpa [sq] using (simsReduceP_spec O _).2
  · cases hlan : (Core.landauLabP f a (4 ^ f.natDegree)).run O with
    | some els =>
      simp only [hlan, Prog.run_bind, Prog.run_pure'] at hres
      injection hres with hgens
      subst hgens
      simpa [sq] using (simsReduceP_spec O els).2
    | none =>
      rw [Prog.run_bind, hlan] at hres
      exact singleExpImpBodyP_len_le hres
  · exact singleExpImpBodyP_len_le hres

private theorem genGroup_landau_eq {O : GOracle} {f : ℤ[X]} {ℓ : Labelling f}
    {els : List (Perm (Fin f.natDegree))}
    (hmem : ∀ g : Perm (Fin f.natDegree), g ∈ els ↔ g ∈ GalLab f ℓ) :
    genGroup ((simsReduceP els).run O) = GalLab f ℓ := by
  have hgen : genGroup els = GalLab f ℓ := by
    ext g
    constructor
    · intro hg'
      unfold genGroup at hg'
      induction hg' using Subgroup.closure_induction with
      | mem x hx => exact (hmem x).1 hx
      | one => exact (GalLab f ℓ).one_mem
      | mul _ _ _ _ hx hy => exact (GalLab f ℓ).mul_mem hx hy
      | inv _ _ hx => exact (GalLab f ℓ).inv_mem hx
    · intro hg'
      exact mem_genGroup_of_mem ((hmem g).2 hg')
  simpa [run_simsReduceP, hgen] using (simsReduceP_spec O els).1

/-- **General small-group specification**: for ANY (primitive or imprimitive) good input `(f, a, ℓ)`
with `f.natDegree ≤ rBound` and `Nat.card (GalLab f ℓ) ≤ 4 ^ f.natDegree`, `singleExpGalP` always
returns `some res` with `genGroup res = GalLab f ℓ`. -/
theorem singleExpGalP_small_spec {O : GOracle} (hO : Level0Spec O) (stage : RootStageProg)
    (nf : NFSubProg) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {rBound : ℕ} (hr : f.natDegree ≤ rBound)
    (hcard : Nat.card (GalLab f ℓ) ≤ 4 ^ f.natDegree) :
    ∃ res, (singleExpGalP stage nf f a rBound).run O = some res ∧
      genGroup res = GalLab f ℓ := by
  have hb : 1 ≤ 4 ^ f.natDegree := Nat.one_le_pow _ 4 (by omega)
  have hlan := Core.landauLab_spec hO (GoodInput.sepInput hg) hb
  obtain ⟨els, hrun, -, hmem⟩ := hlan.1 hcard
  have hgen := genGroup_landau_eq (O := O) hmem
  unfold singleExpGalP
  simp only [Prog.run_bind]
  by_cases hprim : (Core.primTest f).run O = true
  · simp only [hprim, hr, and_self, ↓reduceDIte, singleExpLandauP, Prog.run_bind, hrun, Prog.run_pure']
    exact ⟨_, rfl, hgen⟩
  · rw [dite_eq_right (fun h => hprim h.1), dite_eq_left hr, Prog.run_bind, hrun]
    simp only [Prog.run_bind, Prog.run_pure']
    exact ⟨_, rfl, hgen⟩

/-- **Theorem 0.1 (Correctness & Completeness on Primitive Polynomials, CFSG-free & QRH-free)**:
for any primitive input `(f, a, ℓ)` with `f.natDegree ≤ rBound`, `singleExpGalP` always returns
`some res` with `genGroup res = GalLab f ℓ`, using only `Level0Spec O` and `PraegerSaxl1980`
(no `SixTransitiveGiant`, no `QRH`). -/
theorem singleExpGalP_prim_spec {O : GOracle} (hO : Level0Spec O) (stage : RootStageProg)
    (hlit : PrimitiveLiterature) (nf : NFSubProg)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {rBound : ℕ} (hr : f.natDegree ≤ rBound) :
    ∃ res, (singleExpGalP stage nf f a rBound).run O = some res ∧
      genGroup res = GalLab f ℓ := by
  have hm := hg.1
  have hirr := hg.2.1
  have hprim_true : (Core.primTest f).run O = true :=
    ((Core.primTest_isPrimitivityTestAlg O hO).1 f hm hirr).2 hprim
  have hdeg_pos : 1 ≤ f.natDegree := by
    by_contra h0
    have h0' : f.natDegree = 0 := by omega
    have hc : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0'
    have hlc : f.coeff f.natDegree = 1 := hm.leadingCoeff
    rw [h0'] at hlc
    rw [hlc, map_one] at hc
    exact hirr.not_isUnit (hc ▸ isUnit_one)
  have hb : 1 ≤ 4 ^ f.natDegree := Nat.one_le_pow _ 4 (by omega)
  have hlan := Core.landauLab_spec hO (GoodInput.sepInput hg) hb
  simp only [singleExpGalP, Prog.run_bind, hprim_true, hr, and_self, ↓reduceDIte,
    singleExpLandauP]
  cases hres : (Core.landauLabP f a (4 ^ f.natDegree)).run O with
  | some els =>
    refine ⟨(simsReduceP els).run O, by simp, ?_⟩
    have hle : Nat.card (GalLab f ℓ) ≤ 4 ^ f.natDegree := by
      by_contra hgt
      have hnone := hlan.2 (by omega)
      rw [hnone] at hres
      cases hres
    obtain ⟨els', hrun', -, hmem⟩ := hlan.1 hle
    rw [hrun'] at hres
    injection hres with heq
    subst heq
    exact genGroup_landau_eq hmem
  | none =>
    have hgt : 4 ^ f.natDegree < Nat.card (GalLab f ℓ) := by
      by_contra hle
      obtain ⟨els, hrun, -⟩ := hlan.1 (by omega)
      rw [hrun] at hres
      cases hres
    have hpre : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) :=
      (isPrimitiveGal_iff ℓ).1 hprim
    have hcard_fin : Fintype.card (Fin f.natDegree) = f.natDegree := Fintype.card_fin _
    have hgiant : IsGiant (GalLab f ℓ) := by
      by_contra hnot
      have hps := hlit.praegerSaxl (Fin f.natDegree) (GalLab f ℓ)
        (by rw [hcard_fin]; exact hdeg_pos) hpre hnot
      rw [hcard_fin] at hps
      omega
    have h2 : 2 ≤ f.natDegree := by
      by_contra hlt
      have h1 : f.natDegree = 1 := by omega
      have hsub1 : Nat.card (GalLab f ℓ) ≤ 1 := by
        have hle_top := Subgroup.card_le_of_le (le_top : GalLab f ℓ ≤ ⊤)
        have hcard1 : Nat.card (⊤ : Subgroup (Perm (Fin f.natDegree))) = 1 := by
          rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, hcard_fin, h1]
          simp
        omega
      have h41 : 4 ^ f.natDegree = 4 := by rw [h1]; norm_num
      omega
    have hpar := Core.parity_spec hO hg
    set b := !(Core.parityP f a).run O
    refine ⟨(simsReduceP (giantGens f.natDegree b)).run O, by simp [b], ?_⟩
    have hgen_giant : genGroup (giantGens f.natDegree b) = GalLab f ℓ := by
      apply genGroup_giantGens h2 (GalLab f ℓ) hgiant b
      dsimp [b]
      rw [Core.eq_top_iff_isGiant_not_le (by rw [hcard_fin]; exact h2)]
      simp only [Bool.not_eq_true', hgiant, true_and]
      exact Bool.eq_false_iff.trans (not_congr hpar)
    simpa [run_simsReduceP, hgen_giant] using (simsReduceP_spec O (giantGens f.natDegree b)).1

/-- Output length bound for `c2TopGalP`. -/
theorem c2TopGalP_len_le (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (U : ℤ[X]) (a : List (ℚ × ℚ)) (rBound : ℕ) {gens : List (Perm (Fin U.natDegree))}
    (hres : (c2TopGalP stage nf U a rBound).run O = some gens) :
    gens.length ≤ U.natDegree ^ 2 :=
  singleExpGalP_len_le O stage nf U a rBound hres

/-- Small-group specification for `c2TopGalP`. -/
theorem c2TopGalP_small_spec {O : GOracle} (hO : Level0Spec O) (stage : RootStageProg)
    (nf : NFSubProg) {U : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling U}
    (hg : GoodInput U a ℓ) {rBound : ℕ} (hr : U.natDegree ≤ rBound)
    (hcard : Nat.card (GalLab U ℓ) ≤ 4 ^ U.natDegree) :
    ∃ res, (c2TopGalP stage nf U a rBound).run O = some res ∧ genGroup res = GalLab U ℓ :=
  singleExpGalP_small_spec hO stage nf hg hr hcard

/-- Primitive specification for `c2TopGalP`. -/
theorem c2TopGalP_prim_spec {O : GOracle} (hO : Level0Spec O) (stage : RootStageProg)
    (hlit : PrimitiveLiterature) (nf : NFSubProg)
    {U : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling U}
    (hg : GoodInput U a ℓ) (hprim : IsPrimitiveGal U)
    {rBound : ℕ} (hr : U.natDegree ≤ rBound) :
    ∃ res, (c2TopGalP stage nf U a rBound).run O = some res ∧ genGroup res = GalLab U ℓ :=
  singleExpGalP_prim_spec hO stage hlit nf hg hprim hr

/-! ## 5. Primitive Landau cost and `cameronWreathLiftP` specs & cost -/

theorem singleExpLandauP_cost (O : GOracle) (Kl Kr Kpar C : ℕ)
    (hKl : ∀ g a b, (Core.landauLabP g a b).cost O ≤ Kl * (b + inSize g a + 2) ^ Kl)
    (hKr : ∀ n l, (simsReduceP l : GProg (List (Perm (Fin n)))).cost O ≤ Kr * (n + l.length + 2) ^ Kr)
    (hKpar : ∀ g a, (Core.parityP g a).cost O ≤ Kpar * (inSize g a + 2) ^ Kpar)
    (hC_Kl : Kl ≤ C) (hC_Kr : Kr ≤ C) (hC_Kpar : Kpar ≤ C) (hC2 : 2 ≤ C)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (rBound : ℕ) (hr : f.natDegree ≤ rBound) :
    (singleExpLandauP f a).cost O ≤
      3 * C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (inSize f a + 2) ^ (2 * C ^ 2) := by
  set X := inSize f a
  have hC1 : 1 ≤ C := le_trans (by decide) hC2
  have hX1 : 1 ≤ X + 2 := by omega
  have hdegX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have h4deg : 4 ^ f.natDegree ≤ 4 ^ rBound := Nat.pow_le_pow_right (by omega) hr
  have h4eq : 4 ^ rBound = 2 ^ (2 * rBound) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h4_ge1 : 1 ≤ 2 ^ (2 * rBound) := Nat.one_le_pow _ 2 (by omega)
  have h2rc : 1 ≤ 2 ^ (2 * C * rBound) := Nat.one_le_pow _ 2 (by omega)
  have h2rc2 : 1 ≤ 2 ^ (2 * C ^ 2 * rBound) := Nat.one_le_pow _ 2 (by omega)
  have h4x : 4 ^ f.natDegree + inSize f a + 2 ≤ 2 * 2 ^ (2 * rBound) * (X + 2) := by
    have h1 : 4 ^ f.natDegree ≤ 2 ^ (2 * rBound) * (X + 2) :=
      (h4deg.trans_eq h4eq).trans (Nat.le_mul_of_pos_right _ hX1)
    have h2 : X + 2 ≤ 2 ^ (2 * rBound) * (X + 2) := Nat.le_mul_of_pos_left _ h4_ge1
    calc 4 ^ f.natDegree + inSize f a + 2 = 4 ^ f.natDegree + (X + 2) := rfl
      _ ≤ 2 ^ (2 * rBound) * (X + 2) + 2 ^ (2 * rBound) * (X + 2) := Nat.add_le_add h1 h2
      _ = 2 * 2 ^ (2 * rBound) * (X + 2) := by ring
  have hpow_base : (4 ^ f.natDegree + inSize f a + 2) ^ C ≤ 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by
    have hp := Nat.pow_le_pow_left h4x C
    rw [mul_pow, mul_pow, ← pow_mul] at hp
    simpa [Nat.mul_comm rBound C, Nat.mul_assoc] using hp
  have hlan_c : (Core.landauLabP f a (4 ^ f.natDegree)).cost O ≤
      C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by
    refine (hKl f a (4 ^ f.natDegree)).trans ?_
    have hpos_arg : 1 ≤ 4 ^ f.natDegree + inSize f a + 2 :=
      le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
    have hp := (Nat.pow_le_pow_right hpos_arg hC_Kl).trans hpow_base
    calc Kl * (4 ^ f.natDegree + inSize f a + 2) ^ Kl
        ≤ C * (2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C) := Nat.mul_le_mul hC_Kl hp
      _ = C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by ring
  have hC_sq : C ≤ C ^ 2 := by nlinarith
  have hC_2sq : 2 * C * rBound ≤ 2 * C ^ 2 * rBound :=
    Nat.mul_le_mul_right rBound (Nat.mul_le_mul_left 2 hC_sq)
  have hC_exp : C ≤ 2 * C ^ 2 := by omega
  have hpos_pow : 1 ≤ (2 * C * 2 ^ C) ^ C :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.one_le_pow _ 2 (by decide)))
  have hlan_le_big : C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C ≤
      C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
    have h21 : 2 ^ C ≤ (2 * C * 2 ^ C) ^ C := by
      have h2C_pos : 1 ≤ 2 * C * 2 ^ C := Nat.mul_pos (by omega) (Nat.one_le_pow _ 2 (by decide))
      calc 2 ^ C = 1 * 2 ^ C := (Nat.one_mul _).symm
        _ ≤ (2 * C) * 2 ^ C := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * C * 2 ^ C) ^ 1 := by ring
        _ ≤ (2 * C * 2 ^ C) ^ C := Nat.pow_le_pow_right h2C_pos hC1
    have h2r : 2 ^ (2 * C * rBound) ≤ 2 ^ (2 * C ^ 2 * rBound) :=
      Nat.pow_le_pow_right (by decide) hC_2sq
    have hxp : (X + 2) ^ C ≤ (X + 2) ^ (2 * C ^ 2) := Nat.pow_le_pow_right hX1 hC_exp
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left C h21) h2r) hxp
  simp only [singleExpLandauP, Prog.cost_bind]
  cases hlan_r : (Core.landauLabP f a (4 ^ f.natDegree)).run O with
  | some els =>
    have hels_len : els.length ≤ C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by
      have hmul : 1 ≤ C * 2 ^ C := Nat.mul_pos hC1 (Nat.one_le_pow _ 2 (by decide))
      have hxpow : 1 ≤ (X + 2) ^ C := Nat.one_le_pow _ _ hX1
      calc els.length ≤ 4 ^ f.natDegree := Core.landauLab_length hlan_r
        _ ≤ 2 ^ (2 * rBound) := h4deg.trans_eq h4eq
        _ ≤ 2 ^ (2 * C * rBound) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound (Nat.mul_le_mul_left 2 hC1))
        _ ≤ (C * 2 ^ C) * 2 ^ (2 * C * rBound) := Nat.le_mul_of_pos_left _ hmul
        _ ≤ (C * 2 ^ C * 2 ^ (2 * C * rBound)) * (X + 2) ^ C := Nat.le_mul_of_pos_right _ hxpow
    have hsims_c : (simsReduceP els).cost O ≤
        C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
      refine (hKr f.natDegree els).trans ?_
      have harg : f.natDegree + els.length + 2 ≤
          (2 * C * 2 ^ C) * 2 ^ (2 * C * rBound) * (X + 2) ^ (2 * C) := by
        have hx_c : f.natDegree + 2 ≤ (X + 2) ^ C :=
          (by omega : f.natDegree + 2 ≤ X + 2).trans (Nat.le_self_pow (by omega) (X + 2))
        have hcc : 1 ≤ C * 2 ^ C * 2 ^ (2 * C * rBound) :=
          Nat.mul_pos (Nat.mul_pos hC1 (Nat.one_le_pow _ 2 (by decide))) h2rc
        have h1 : f.natDegree + 2 ≤ C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C :=
          hx_c.trans (Nat.le_mul_of_pos_left _ hcc)
        have h2c : (X + 2) ^ C ≤ (X + 2) ^ (2 * C) := Nat.pow_le_pow_right hX1 (by omega)
        calc f.natDegree + els.length + 2
            ≤ 2 * (C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C) := by omega
          _ = (2 * C * 2 ^ C) * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by ring
          _ ≤ (2 * C * 2 ^ C) * 2 ^ (2 * C * rBound) * (X + 2) ^ (2 * C) := by gcongr
      have hpe' : (f.natDegree + els.length + 2) ^ Kr ≤
          (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
        have hpos_s : 1 ≤ f.natDegree + els.length + 2 := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
        have hp_le := ((Nat.pow_le_pow_right hpos_s hC_Kr).trans (Nat.pow_le_pow_left harg C)).trans
          (exp_poly_pow_le (A := 2 * C * 2 ^ C) (B := 2 * C) le_rfl
            (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))) hX1)
        simpa [sq, mul_assoc] using hp_le
      calc Kr * (f.natDegree + els.length + 2) ^ Kr
          ≤ C * ((2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2)) :=
            Nat.mul_le_mul hC_Kr hpe'
        _ = _ := by ring
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have h1 := Nat.add_le_add (hlan_c.trans hlan_le_big) hsims_c
    calc (Core.landauLabP f a (4 ^ f.natDegree)).cost O + (simsReduceP els).cost O
        ≤ 2 * (C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2)) :=
          h1.trans_eq (by ring)
      _ ≤ 3 * (C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2)) :=
          Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  | none =>
    have hpar_c : (Core.parityP f a).cost O ≤ C * (X + 2) ^ C :=
      (hKpar f a).trans (Nat.mul_le_mul hC_Kpar (Nat.pow_le_pow_right hX1 hC_Kpar))
    have hpC : (X + 2) ^ C ≤ (X + 2) ^ (2 * C ^ 2) := Nat.pow_le_pow_right hX1 hC_exp
    have hpar2 : C * (X + 2) ^ C ≤
        C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
      calc C * (X + 2) ^ C ≤ C * (X + 2) ^ (2 * C ^ 2) := Nat.mul_le_mul_left C hpC
        _ ≤ C * (((2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound)) * (X + 2) ^ (2 * C ^ 2)) :=
            Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.mul_pos hpos_pow h2rc2))
        _ = _ := by ring
    have hgiant_s : (simsReduceP (giantGens f.natDegree (!(Core.parityP f a).run O))).cost O ≤
        C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
      refine (hKr f.natDegree _).trans ?_
      have hglen := length_giantGens_le f.natDegree (!(Core.parityP f a).run O)
      have harg : f.natDegree + (giantGens f.natDegree (!(Core.parityP f a).run O)).length + 2 ≤
          (X + 2) ^ 4 := by
        have hfx4 : f.natDegree ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hdegX 4
        have hxp4 : X ^ 4 + X + 2 ≤ (X + 2) ^ 4 := by ring_nf; omega
        omega
      have hpow_g : (f.natDegree + (giantGens f.natDegree (!(Core.parityP f a).run O)).length + 2) ^ Kr ≤
          (X + 2) ^ (2 * C ^ 2) := by
        have h1 : (_ : ℕ) ^ Kr ≤ ((X + 2) ^ 4) ^ Kr := Nat.pow_le_pow_left harg Kr
        have h2 : ((X + 2) ^ 4) ^ Kr = (X + 2) ^ (4 * Kr) := (pow_mul _ _ _).symm
        have h3 : 4 * Kr ≤ 2 * C ^ 2 := by nlinarith
        exact h1.trans (h2 ▸ Nat.pow_le_pow_right hX1 h3)
      calc Kr * _ ^ Kr ≤ C * (X + 2) ^ (2 * C ^ 2) := Nat.mul_le_mul hC_Kr hpow_g
        _ ≤ C * (((2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound)) * (X + 2) ^ (2 * C ^ 2)) :=
            Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.mul_pos hpos_pow h2rc2))
        _ = _ := by ring
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have h1 := Nat.add_le_add (hlan_c.trans hlan_le_big) (Nat.add_le_add (hpar_c.trans hpar2) hgiant_s)
    exact h1.trans_eq (by ring)

/-- Bound for the non-primitive small-degree Landau filter (`Core.landauLabP` + optional `simsReduceP`). -/
theorem singleExpLandauSome_cost (O : GOracle) (Kl Kr C : ℕ)
    (hKl : ∀ g a b, (Core.landauLabP g a b).cost O ≤ Kl * (b + inSize g a + 2) ^ Kl)
    (hKr : ∀ n l, (simsReduceP l : GProg (List (Perm (Fin n)))).cost O ≤ Kr * (n + l.length + 2) ^ Kr)
    (hC_Kl : Kl ≤ C) (hC_Kr : Kr ≤ C) (hC2 : 2 ≤ C)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (rBound : ℕ) (hr : f.natDegree ≤ rBound) :
    (Core.landauLabP f a (4 ^ f.natDegree)).cost O +
      (match (Core.landauLabP f a (4 ^ f.natDegree)).run O with
        | some els => (simsReduceP els).cost O
        | none => 0) ≤
      2 * C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (inSize f a + 2) ^ (2 * C ^ 2) := by
  set X := inSize f a
  have hC1 : 1 ≤ C := le_trans (by decide) hC2
  have hX1 : 1 ≤ X + 2 := by omega
  have hdegX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have h4deg : 4 ^ f.natDegree ≤ 4 ^ rBound := Nat.pow_le_pow_right (by omega) hr
  have h4eq : 4 ^ rBound = 2 ^ (2 * rBound) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h4_ge1 : 1 ≤ 2 ^ (2 * rBound) := Nat.one_le_pow _ 2 (by omega)
  have h4x : 4 ^ f.natDegree + inSize f a + 2 ≤ 2 * 2 ^ (2 * rBound) * (X + 2) := by
    have h1 : 4 ^ f.natDegree ≤ 2 ^ (2 * rBound) * (X + 2) :=
      (h4deg.trans_eq h4eq).trans (Nat.le_mul_of_pos_right _ hX1)
    have h2 : X + 2 ≤ 2 ^ (2 * rBound) * (X + 2) := Nat.le_mul_of_pos_left _ h4_ge1
    calc 4 ^ f.natDegree + inSize f a + 2 = 4 ^ f.natDegree + (X + 2) := rfl
      _ ≤ 2 ^ (2 * rBound) * (X + 2) + 2 ^ (2 * rBound) * (X + 2) := Nat.add_le_add h1 h2
      _ = 2 * 2 ^ (2 * rBound) * (X + 2) := by ring
  have hpow_base : (4 ^ f.natDegree + inSize f a + 2) ^ C ≤ 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by
    have hp := Nat.pow_le_pow_left h4x C
    rw [mul_pow, mul_pow, ← pow_mul] at hp
    simpa [Nat.mul_comm rBound C, Nat.mul_assoc] using hp
  have hlan_c : (Core.landauLabP f a (4 ^ f.natDegree)).cost O ≤
      C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
    refine (hKl f a (4 ^ f.natDegree)).trans ?_
    have hpos_arg : 1 ≤ 4 ^ f.natDegree + inSize f a + 2 := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
    have hp := (Nat.pow_le_pow_right hpos_arg hC_Kl).trans hpow_base
    have h21 : 2 ^ C ≤ (2 * C * 2 ^ C) ^ C := by
      have h2C_pos : 1 ≤ 2 * C * 2 ^ C := Nat.mul_pos (by omega) (Nat.one_le_pow _ 2 (by decide))
      calc 2 ^ C = 1 * 2 ^ C := (Nat.one_mul _).symm
        _ ≤ (2 * C) * 2 ^ C := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * C * 2 ^ C) ^ 1 := by ring
        _ ≤ (2 * C * 2 ^ C) ^ C := Nat.pow_le_pow_right h2C_pos hC1
    have hC_2sq : 2 * C * rBound ≤ 2 * C ^ 2 * rBound :=
      Nat.mul_le_mul_right rBound (Nat.mul_le_mul_left 2 (by nlinarith : C ≤ C ^ 2))
    have h2r : 2 ^ (2 * C * rBound) ≤ 2 ^ (2 * C ^ 2 * rBound) := Nat.pow_le_pow_right (by decide) hC_2sq
    have hxp : (X + 2) ^ C ≤ (X + 2) ^ (2 * C ^ 2) := Nat.pow_le_pow_right hX1 (by nlinarith)
    calc Kl * _ ^ Kl ≤ C * (2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C) := Nat.mul_le_mul hC_Kl hp
      _ ≤ C * ((2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2)) :=
          Nat.mul_le_mul_left C (Nat.mul_le_mul (Nat.mul_le_mul h21 h2r) hxp)
      _ = _ := by ring
  cases hlan_r : (Core.landauLabP f a (4 ^ f.natDegree)).run O with
  | none =>
    simp only [add_zero]
    calc (Core.landauLabP f a (4 ^ f.natDegree)).cost O
        ≤ 1 * (C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2)) := by
          simpa using hlan_c
      _ ≤ 2 * (C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2)) :=
          Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  | some els =>
    have h2rc : 1 ≤ 2 ^ (2 * C * rBound) := Nat.one_le_pow _ 2 (by omega)
    have hels_len : els.length ≤ C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by
      have hmul : 1 ≤ C * 2 ^ C := Nat.mul_pos hC1 (Nat.one_le_pow _ 2 (by decide))
      have hxpow : 1 ≤ (X + 2) ^ C := Nat.one_le_pow _ _ hX1
      calc els.length ≤ 4 ^ f.natDegree := Core.landauLab_length hlan_r
        _ ≤ 2 ^ (2 * rBound) := h4deg.trans_eq h4eq
        _ ≤ 2 ^ (2 * C * rBound) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right rBound (Nat.mul_le_mul_left 2 hC1))
        _ ≤ (C * 2 ^ C) * 2 ^ (2 * C * rBound) := Nat.le_mul_of_pos_left _ hmul
        _ ≤ (C * 2 ^ C * 2 ^ (2 * C * rBound)) * (X + 2) ^ C := Nat.le_mul_of_pos_right _ hxpow
    have hsims_c : (simsReduceP els).cost O ≤
        C * (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
      refine (hKr f.natDegree els).trans ?_
      have harg : f.natDegree + els.length + 2 ≤
          (2 * C * 2 ^ C) * 2 ^ (2 * C * rBound) * (X + 2) ^ (2 * C) := by
        have hx_c : f.natDegree + 2 ≤ (X + 2) ^ C :=
          (by omega : f.natDegree + 2 ≤ X + 2).trans (Nat.le_self_pow (by omega) (X + 2))
        have hcc : 1 ≤ C * 2 ^ C * 2 ^ (2 * C * rBound) :=
          Nat.mul_pos (Nat.mul_pos hC1 (Nat.one_le_pow _ 2 (by decide))) h2rc
        have h1 : f.natDegree + 2 ≤ C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C :=
          hx_c.trans (Nat.le_mul_of_pos_left _ hcc)
        have h2c : (X + 2) ^ C ≤ (X + 2) ^ (2 * C) := Nat.pow_le_pow_right hX1 (by omega)
        calc f.natDegree + els.length + 2
            ≤ 2 * (C * 2 ^ C * 2 ^ (2 * C * rBound) * (X + 2) ^ C) := by omega
          _ = (2 * C * 2 ^ C) * 2 ^ (2 * C * rBound) * (X + 2) ^ C := by ring
          _ ≤ (2 * C * 2 ^ C) * 2 ^ (2 * C * rBound) * (X + 2) ^ (2 * C) := by gcongr
      have hpe' : (f.natDegree + els.length + 2) ^ Kr ≤
          (2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2) := by
        have hpos_s : 1 ≤ f.natDegree + els.length + 2 := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
        have hp_le := ((Nat.pow_le_pow_right hpos_s hC_Kr).trans (Nat.pow_le_pow_left harg C)).trans
          (exp_poly_pow_le (A := 2 * C * 2 ^ C) (B := 2 * C) le_rfl
            (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))) hX1)
        simpa [sq, mul_assoc] using hp_le
      calc Kr * (f.natDegree + els.length + 2) ^ Kr
          ≤ C * ((2 * C * 2 ^ C) ^ C * 2 ^ (2 * C ^ 2 * rBound) * (X + 2) ^ (2 * C ^ 2)) :=
            Nat.mul_le_mul hC_Kr hpe'
        _ = _ := by ring
    exact (Nat.add_le_add hlan_c hsims_c).trans_eq (by ring)

/-- **Corollary 0.2 (Giant branch specification for `cameronWreathLiftP`)**:
when `giantRelTestP` certifies a giant fiber (`IsGiant` under `SixTransitiveGiant`) and
`cameronWreathLiftP` returns `some res`, `res` is produced by `c2WreathExtractP` and contains all
block alternating 3-cycle generators `altBaseGens m r`. -/
theorem cameronWreathLiftP_giant_spec {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {K_base : NFData} {h_fiber : NFPoly}
    {m r : ℕ} {Pgens : List (Perm (Fin r))}
    {conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))}
    (hgiant : (giantRelTestP stage K_base h_fiber).run O = true)
    {res : List (Perm (Fin (m * r)))}
    (hres : (cameronWreathLiftP stage nf f a K_base h_fiber m r Pgens conjPairs).run O = some res) :
    ∃ cand ∈ (c2WreathExtractP f a K_base m r Pgens conjPairs).run O,
      res = cand.gens ∧
      (∀ τ ∈ altBaseGens m r, τ ∈ res) ∧
      cand.topChar ∈ ((homMuPP r 2 Pgens).run O).homVecs := by
  simp only [cameronWreathLiftP, Prog.run_bind, hgiant, ↓reduceIte] at hres
  set cands := (c2WreathExtractP f a K_base m r Pgens conjPairs).run O
  cases hhd : cands.head? with
  | none =>
    simp [hhd, Prog.run_pure'] at hres
  | some cand =>
    simp only [hhd, Prog.run_pure'] at hres
    injection hres with hceq
    have hmem := List.mem_of_head? hhd
    have hspec := (c2WreathExtractP_spec O f a K_base m r Pgens conjPairs).2 cand hmem
    refine ⟨cand, hmem, hceq.symm, ?_, hspec.2⟩
    intro τ hτ
    rw [← hceq]
    exact hspec.1 τ hτ

/-- **Corollary 0.2 (Non-giant Case 2 branch specification for `cameronWreathLiftP`)**:
when `giantRelTestP` returns `false` and `cameronWreathLiftP` returns `some res`, `res` has at most
`r²` generators embedded from a Case 2 subgroup `Q ≤ ⟨Pgens⟩`. -/
theorem cameronWreathLiftP_case2_spec {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {K_base : NFData} {h_fiber : NFPoly}
    {m r : ℕ} {Pgens : List (Perm (Fin r))}
    {conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))}
    (hnot : (giantRelTestP stage K_base h_fiber).run O = false)
    {res : List (Perm (Fin (m * r)))}
    (hres : (cameronWreathLiftP stage nf f a K_base h_fiber m r Pgens conjPairs).run O = some res) :
    res.length ≤ r * r ∧
    ∃ Q ∈ (case2LiftP f a K_base r (tableGens (sims [] Pgens)) conjPairs
        [tableGens (sims [] Pgens)]).run O,
      genGroup Q ≤ genGroup Pgens ∧
      res = Q.map (fun g => wrToFinPerm (m := m) ⟨fun _ => 1, g⟩) := by
  simp only [cameronWreathLiftP, Prog.run_bind, hnot, Bool.false_eq_true, ↓reduceIte,
    run_simsReduceP] at hres
  set P_red := tableGens (sims [] Pgens)
  have hP_eq : genGroup P_red = genGroup Pgens := by
    simpa [P_red, run_simsReduceP] using (simsReduceP_spec O Pgens).1
  set lifted := (case2LiftP f a K_base r P_red conjPairs [P_red]).run O
  cases hhd : lifted.head? with
  | none =>
    simp [hhd, Prog.run_pure'] at hres
  | some Q =>
    simp only [hhd, wreathBaseEmbedP, Prog.run_bind, Prog.run_pure'] at hres
    injection hres with hqeq
    have hQ_mem := List.mem_of_head? hhd
    have hQ_spec := case2LiftP_spec O f a K_base r P_red conjPairs [P_red]
      (fun B hB => by simp at hB; subst hB; exact le_rfl) Q hQ_mem
    refine ⟨?_, Q, hQ_mem, hQ_spec.2.trans hP_eq.le, hqeq.symm⟩
    rw [← hqeq, List.length_map]
    exact hQ_spec.1

private theorem cameronWreathLiftP_ite_pos_cost (O : GOracle)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData) (h_fiber : NFPoly)
    (m r : ℕ) (Pgens : List (Perm (Fin r)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) (Kc2 C : ℕ)
    (hKc2 : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData) (m r : ℕ) (H_gens : List (Perm (Fin r)))
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))),
      (c2WreathExtractP f a K m r H_gens conjPairs).cost O ≤
        Kc2 * 2 ^ r * (f.natDegree + inSize f a + K.size + conjMeasure conjPairs + m + r + H_gens.length + 2) ^ Kc2)
    (hKc2C : Kc2 ≤ C) (hC2 : 2 ≤ C) :
    ((do
      let cands ← c2WreathExtractP f a K_base m r Pgens conjPairs
      match cands.head? with | none => pure none | some cand => pure (some cand.gens)) :
      GProg (Option (List (Perm (Fin (m * r)))))).cost O ≤
    6 * C * 4 ^ C * 2 ^ (2 * C * r) *
      (f.natDegree + inSize f a + K_base.size + h_fiber.size +
        conjMeasure conjPairs + m + r + Pgens.length + 2) ^ (2 * C + 5) := by
  let N := f.natDegree + inSize f a + K_base.size + h_fiber.size +
    conjMeasure conjPairs + m + r + Pgens.length + 2
  have hN1 : 1 ≤ N := by omega
  simp only [Prog.cost_bind]
  have h_ext : (c2WreathExtractP f a K_base m r Pgens conjPairs).cost O ≤
      C * 2 ^ r * N ^ C := by
    refine (hKc2 f a K_base m r Pgens conjPairs).trans ?_
    have harg : f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs +
        m + r + Pgens.length + 2 ≤ N := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hKc2C)
      ((Nat.pow_le_pow_left harg Kc2).trans (Nat.pow_le_pow_right hN1 hKc2C))
  have h_tl : ∀ x : Option (WreathCandidate m r),
      ((match x with
        | none => pure (none : Option (List (Perm (Fin (m * r)))))
        | some cand => pure (some cand.gens)) : GProg (Option (List (Perm (Fin (m * r)))))).cost O = 0 := by
    intro x; cases x <;> simp [Prog.cost_pure']
  rw [h_tl _, add_zero]
  have h1_4C : 1 ≤ 4 ^ C := Nat.one_le_pow C 4 (by decide)
  have h2r_le : 2 ^ r ≤ 2 ^ (2 * C * r) := by
    have h2C_pos : 1 ≤ 2 * C := by omega
    have hr1 : 2 ^ r = 2 ^ (1 * r) := congrArg (2 ^ ·) (Nat.one_mul r).symm
    exact hr1 ▸ Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r h2C_pos)
  have hNC_le : N ^ C ≤ N ^ (2 * C + 5) := Nat.pow_le_pow_right hN1 (by omega)
  have s1 : C * 2 ^ r * N ^ C ≤ C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_mul_of_pos_right C h1_4C) h2r_le) hNC_le
    simpa only [Nat.mul_assoc] using h1
  have s2 : C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) ≤
      6 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) := by
    have h1 := Nat.mul_le_mul_right (C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5)) (by decide : 1 ≤ 6)
    rw [Nat.one_mul, ← Nat.mul_assoc 6, ← Nat.mul_assoc 6, ← Nat.mul_assoc 6] at h1
    exact h1
  exact Nat.le_trans (Nat.le_trans h_ext s1) s2

private theorem cameronWreathLiftP_ite_neg_cost (O : GOracle)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData) (h_fiber : NFPoly)
    (m r : ℕ) (Pgens : List (Perm (Fin r)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)))
    (Kr Krel Kc C : ℕ)
    (hKr : ∀ (n : ℕ) (gens : List (Perm (Fin n))), (simsReduceP gens).cost O ≤ Kr * (n + gens.length + 2) ^ Kr)
    (hKrel : ∀ (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (b : ℕ),
      (landauLabRelP K g a b).cost O ≤ Krel * (b + K.size + g.size + approxListSize a + 2) ^ Krel)
    (hKc : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData) (n : ℕ) (H_gens : List (Perm (Fin n)))
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) (baseCands : List (List (Perm (Fin n)))),
      (∀ B ∈ baseCands, B.length ≤ (n + 1) ^ 3 + H_gens.length) →
      (case2LiftP f a K_base n H_gens conjPairs baseCands).cost O ≤
        Kc * (4 ^ n * (baseCands.length + 1)) *
          (f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs + n + H_gens.length + baseCands.length + 2) ^ Kc)
    (hKrC : Kr ≤ C) (hKrelC : Krel ≤ C) (hKcC : Kc ≤ C)
    (hstepC : O.cost (.prim .step) ≤ C) (hC2 : 2 ≤ C) :
    ((do
      let P_red ← simsReduceP Pgens
      let _rel? ← landauLabRelP K_base h_fiber a (4 ^ min m r)
      let lifted ← case2LiftP f a K_base r P_red conjPairs [P_red]
      match lifted.head? with
      | none => pure none
      | some Q => do
        let emb ← wreathBaseEmbedP m r Q
        pure (some emb)) : GProg (Option (List (Perm (Fin (m * r)))))).cost O ≤
    6 * C * 4 ^ C * 2 ^ (2 * C * r) *
      (f.natDegree + inSize f a + K_base.size + h_fiber.size +
        conjMeasure conjPairs + m + r + Pgens.length + 2) ^ (2 * C + 5) := by
  have hC1 : 1 ≤ C := le_trans (by decide) hC2
  set N := f.natDegree + inSize f a + K_base.size + h_fiber.size +
    conjMeasure conjPairs + m + r + Pgens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hps_in : polySize f ≤ inSize f a := by simp [inSize]
  have ha_in : approxListSize a ≤ inSize f a := by simp [inSize]
  have hpsN : polySize f ≤ N := by omega
  have haN : approxListSize a ≤ N := by omega
  have h4r_1 : 1 ≤ 2 ^ (2 * C * r) := Nat.one_le_pow _ 2 (by decide)
  have h4eq : 4 ^ min m r ≤ 2 ^ (2 * r) := by
    calc 4 ^ min m r ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) (min_le_right m r)
      _ = (2 ^ 2) ^ r := by norm_num
      _ = 2 ^ (2 * r) := by rw [← pow_mul]
  simp only [Prog.cost_bind, run_simsReduceP]
  have ha : (simsReduceP Pgens).cost O ≤ C * N ^ C := by
    refine (hKr r Pgens).trans ?_
    have harg : r + Pgens.length + 2 ≤ N := by omega
    exact Nat.mul_le_mul hKrC ((Nat.pow_le_pow_left harg Kr).trans (Nat.pow_le_pow_right hN1 hKrC))
  set P_red := tableGens (sims [] Pgens)
  have hP_len : P_red.length ≤ r * r := by
    simpa [P_red, run_simsReduceP] using (simsReduceP_spec O Pgens).2
  have hP_N2 : P_red.length ≤ N ^ 2 := by
    have : r ≤ N := by omega
    nlinarith
  have hb : (landauLabRelP K_base h_fiber a (4 ^ min m r)).cost O ≤
      C * 4 ^ C * 2 ^ (2 * C * r) * N ^ C := by
    refine (hKrel K_base h_fiber a (4 ^ min m r)).trans ?_
    have h2r_pos : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ 2 (by decide)
    have harg : 4 ^ min m r + K_base.size + h_fiber.size + approxListSize a + 2 ≤
        2 * 2 ^ (2 * r) * N := by
      have h1' : 4 ^ min m r ≤ 2 ^ (2 * r) * N := h4eq.trans (Nat.le_mul_of_pos_right _ hN1)
      have h2' : K_base.size + h_fiber.size + approxListSize a + 2 ≤ N := by omega
      have h3' : K_base.size + h_fiber.size + approxListSize a + 2 ≤ 2 ^ (2 * r) * N :=
        h2'.trans (Nat.le_mul_of_pos_left _ h2r_pos)
      calc 4 ^ min m r + K_base.size + h_fiber.size + approxListSize a + 2
          = 4 ^ min m r + (K_base.size + h_fiber.size + approxListSize a + 2) := by ring
        _ ≤ 2 ^ (2 * r) * N + 2 ^ (2 * r) * N := Nat.add_le_add h1' h3'
        _ = 2 * 2 ^ (2 * r) * N := by ring
    have hpow := (Nat.pow_le_pow_left harg C).trans (by rw [mul_pow, mul_pow, ← pow_mul])
    have hpow1 := (Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _) : 1 ≤ _) hKrelC).trans hpow
    have h2C4 : 2 ^ C ≤ 4 ^ C := Nat.pow_le_pow_left (by decide) C
    calc Krel * _ ^ Krel ≤ C * (2 ^ C * 2 ^ (2 * r * C) * N ^ C) := Nat.mul_le_mul hKrelC hpow1
      _ ≤ C * (4 ^ C * 2 ^ (2 * C * r) * N ^ C) := by
          have h2rc : 2 * r * C = 2 * C * r := by ring
          rw [h2rc]; gcongr
      _ = C * 4 ^ C * 2 ^ (2 * C * r) * N ^ C := by ring
  have hc : (case2LiftP f a K_base r P_red conjPairs [P_red]).cost O ≤
      2 * C * 2 ^ C * 2 ^ (2 * r) * N ^ (2 * C) := by
    have hbase_len : ∀ B ∈ ([P_red] : List (List (Perm (Fin r)))), B.length ≤ (r + 1) ^ 3 + P_red.length := by
      intro B hB; simp only [List.mem_singleton] at hB; subst hB; omega
    refine (hKc f a K_base r P_red conjPairs [P_red] hbase_len).trans ?_
    have harg : f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs +
        r + P_red.length + ([P_red] : List (List (Perm (Fin r)))).length + 2 ≤ 2 * N ^ 2 := by
      have hN_N2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
      have hN2 : 2 ≤ N := by omega
      have hr2 : r + 2 ≤ N := by omega
      have hP1 : P_red.length + 1 ≤ N ^ 2 := by nlinarith
      have hrest : f.natDegree + inSize f a + K_base.size + conjMeasure conjPairs + r + 2 ≤ N := by omega
      simp only [List.length_singleton]
      omega
    have hpow := (Nat.pow_le_pow_left harg C).trans (by rw [mul_pow, ← pow_mul])
    have hpow1 := (Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _) : 1 ≤ _) hKcC).trans hpow
    have h4eq2 : 4 ^ r = 2 ^ (2 * r) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4eq2]
    simp only [List.length_singleton]
    calc Kc * (2 ^ (2 * r) * (1 + 1)) * _ ^ Kc
        ≤ C * (2 ^ (2 * r) * 2) * (2 ^ C * N ^ (2 * C)) := Nat.mul_le_mul (by gcongr) hpow1
      _ = 2 * C * 2 ^ C * 2 ^ (2 * r) * N ^ (2 * C) := by ring
  set lifted := (case2LiftP f a K_base r P_red conjPairs [P_red]).run O
  have hd : ((match lifted.head? with
      | none => pure (none : Option (List (Perm (Fin (m * r)))))
      | some Q => do
          let emb ← wreathBaseEmbedP m r Q
          pure (some emb)) : GProg (Option (List (Perm (Fin (m * r)))))).cost O ≤ C * N ^ 4 := by
    cases hhd : lifted.head? with
    | none => simp [Prog.cost_pure']
    | some Q =>
      have hQ_mem := List.mem_of_head? hhd
      have hQ_len : Q.length ≤ r * r :=
        (case2LiftP_spec O f a K_base r P_red conjPairs [P_red]
          (fun B hB => by simp at hB; subst hB; exact le_rfl) Q hQ_mem).1
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero, wreathBaseEmbedP]
      refine (cost_stepsLinP_le O _).trans ?_
      have hm2 : m + 2 ≤ N := by omega
      have hr2 : r + 2 ≤ N := by omega
      have hQ2 : Q.length + 2 ≤ N ^ 2 := by
        have hrr2 : r * r + 2 ≤ (r + 2) * (r + 2) := by
          calc r * r + 2 ≤ r * r + 4 * r + 4 := by omega
            _ = (r + 2) * (r + 2) := by ring
        calc Q.length + 2 ≤ r * r + 2 := Nat.add_le_add_right hQ_len 2
          _ ≤ (r + 2) * (r + 2) := hrr2
          _ ≤ N * N := Nat.mul_le_mul hr2 hr2
          _ = N ^ 2 := (sq N).symm
      have hmr2 : m * r + 2 ≤ N ^ 2 := by
        have hmm2 : m * r + 2 ≤ (m + 2) * (r + 2) := by
          calc m * r + 2 ≤ m * r + 2 * m + 2 * r + 4 := by omega
            _ = (m + 2) * (r + 2) := by ring
        calc m * r + 2 ≤ (m + 2) * (r + 2) := hmm2
          _ ≤ N * N := Nat.mul_le_mul hm2 hr2
          _ = N ^ 2 := (sq N).symm
      have h1' : (Q.length + 1) * (m * r + 1) + 1 ≤ N ^ 4 := by
        calc (Q.length + 1) * (m * r + 1) + 1
            ≤ (Q.length + 1) * (m * r + 1) + (Q.length + 1) + (m * r + 1) + 1 := by omega
          _ = (Q.length + 2) * (m * r + 2) := by ring
          _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul hQ2 hmr2
          _ = N ^ 4 := by ring
      exact (Nat.mul_le_mul h1' hstepC).trans_eq (by ring)
  have h1_4C : 1 ≤ 4 ^ C := Nat.one_le_pow C 4 (by decide)
  have h2C4 : 2 ^ C ≤ 4 ^ C := Nat.pow_le_pow_left (by decide) C
  have h2r_le : 2 ^ (2 * r) ≤ 2 ^ (2 * C * r) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r (by omega))
  have hNC : N ^ C ≤ N ^ (2 * C + 5) := Nat.pow_le_pow_right hN1 (by omega)
  have hN2C : N ^ (2 * C) ≤ N ^ (2 * C + 5) := Nat.pow_le_pow_right hN1 (by omega)
  have hN4 : N ^ 4 ≤ N ^ (2 * C + 5) := Nat.pow_le_pow_right hN1 (by omega)
  have ha' : C * N ^ C ≤ C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) :=
    Nat.mul_le_mul ((Nat.le_mul_of_pos_right C h1_4C).trans (Nat.le_mul_of_pos_right _ h4r_1)) hNC
  have hb' : C * 4 ^ C * 2 ^ (2 * C * r) * N ^ C ≤
      C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) :=
    Nat.mul_le_mul_left _ hNC
  have hc' : 2 * C * 2 ^ C * 2 ^ (2 * r) * N ^ (2 * C) ≤
      2 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2 * C) h2C4) h2r_le) hN2C
  have hd' : C * N ^ 4 ≤ C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) :=
    Nat.mul_le_mul ((Nat.le_mul_of_pos_right C h1_4C).trans (Nat.le_mul_of_pos_right _ h4r_1)) hN4
  let M := C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5)
  have h2M : 2 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) = 2 * M := by
    rw [Nat.mul_assoc 2 C, Nat.mul_assoc 2, Nat.mul_assoc 2]
  have hsum5_0 := Nat.add_le_add (ha.trans ha') (Nat.add_le_add (hb.trans hb') (Nat.add_le_add (hc.trans hc') (hd.trans hd')))
  change _ ≤ M + (M + (2 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) + M)) at hsum5_0
  rw [h2M] at hsum5_0
  have hsum5 : _ ≤ 5 * M := hsum5_0.trans_eq (by omega)
  have h56 : 5 * M ≤ 6 * M := Nat.mul_le_mul_right M (by decide)
  have h6M : 6 * M = 6 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) := by
    rw [← Nat.mul_assoc 6, ← Nat.mul_assoc 6, ← Nat.mul_assoc 6]
  exact (hsum5.trans h56).trans_eq h6M

/-- **Corollary 0.2 (`cameronWreathLiftP` runtime bound)**: `2^{O(r)} poly(m, r, inSize f a, K_base, h_fiber)`,
eliminating both the `4^m` Landau bound (for `m = ω(log n)`) and the `r!` factor. -/
theorem cameronWreathLiftP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} (hS : IsRootStageAlg stage)
    {nf : NFSubProg} (_hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K_base : NFData) (h_fiber : NFPoly)
      (m r : ℕ) (Pgens : List (Perm (Fin r)))
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))),
      (cameronWreathLiftP stage nf f a K_base h_fiber m r Pgens conjPairs).cost O ≤
        K * 2 ^ (K * r) *
          (f.natDegree + inSize f a + K_base.size + h_fiber.size +
            conjMeasure conjPairs + m + r + Pgens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨Kt, hKt⟩ := cost_giantCoreTreeP hS hO hA
  obtain ⟨Kg, hKg⟩ := giantRelTestP_cost hS hO
  obtain ⟨Kc2, hKc2⟩ := cost_c2WreathExtractP hO hA
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Krel, hKrel⟩ := landauLabRel_cost hO hA
  obtain ⟨Kc, hKc⟩ := case2LiftP_cost_remark33 hO hA
  obtain ⟨C, hKtC, hKgC, hKc2C, hKrC, hKrelC, hKcC, hstepC, hC2⟩ :
      ∃ C : ℕ, Kt ≤ C ∧ Kg ≤ C ∧ Kc2 ≤ C ∧ Kr ≤ C ∧ Krel ≤ C ∧ Kc ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C :=
    ⟨max (max Kt Kg) (max (max Kc2 Kr) (max Krel (max Kc (K₀ * ((Query.prim .step).size + 2) ^ K₀)))) + 2,
      (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _)),
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))),
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))),
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))),
      hstep.trans (((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))),
      Nat.le_add_left 2 _⟩
  refine ⟨16 * C * 4 ^ C + 8 * C + 12,
    fun f a K_base h_fiber m r Pgens conjPairs => ?_⟩
  set N := f.natDegree + inSize f a + K_base.size + h_fiber.size +
    conjMeasure conjPairs + m + r + Pgens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hps_in : polySize f ≤ inSize f a := by simp [inSize]
  have hpsN : polySize f ≤ N := by omega
  have h1 : (giantCoreTreeP stage nf f a r Pgens).cost O ≤ C * N ^ C := by
    refine (hKt nf f a r Pgens).trans ?_
    have harg : r + f.natDegree + polySize f + Pgens.length + 2 ≤ N := by omega
    exact Nat.mul_le_mul hKtC ((Nat.pow_le_pow_left harg Kt).trans (Nat.pow_le_pow_right hN1 hKtC))
  have h2 : (giantRelTestP stage K_base h_fiber).cost O ≤ C * N ^ C := by
    refine (hKg K_base h_fiber).trans ?_
    have harg : K_base.size + h_fiber.size + 2 ≤ N := by omega
    exact Nat.mul_le_mul hKgC ((Nat.pow_le_pow_left harg Kg).trans (Nat.pow_le_pow_right hN1 hKgC))
  have h4r_1 : 1 ≤ 2 ^ (2 * C * r) := Nat.one_le_pow _ 2 (by decide)
  have h3' : (if (giantRelTestP stage K_base h_fiber).run O then
        (do
          let cands ← c2WreathExtractP f a K_base m r Pgens conjPairs
          match cands.head? with | none => pure none | some cand => pure (some cand.gens))
      else
        (do
          let P_red ← simsReduceP Pgens
          let _rel? ← landauLabRelP K_base h_fiber a (4 ^ min m r)
          let lifted ← case2LiftP f a K_base r P_red conjPairs [P_red]
          match lifted.head? with
          | none => pure none
          | some Q => do
            let emb ← wreathBaseEmbedP m r Q
            pure (some emb)) : GProg (Option (List (Perm (Fin (m * r)))))).cost O ≤
      6 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) := by
    by_cases hgt : (giantRelTestP stage K_base h_fiber).run O = true
    · rw [ite_eq_left hgt]
      exact cameronWreathLiftP_ite_pos_cost O f a K_base h_fiber m r Pgens conjPairs Kc2 C hKc2 hKc2C hC2
    · rw [ite_eq_right hgt]
      exact cameronWreathLiftP_ite_neg_cost O f a K_base h_fiber m r Pgens conjPairs Kr Krel Kc C
        hKr hKrel hKc hKrC hKrelC hKcC hstepC hC2
  simp only [cameronWreathLiftP, Prog.cost_bind]
  let K := 16 * C * 4 ^ C + 8 * C + 12
  have hK2 : 2 * C + 5 ≤ K := by omega
  have hK3 : 2 * C ≤ K := by omega
  have h1_4C : 1 ≤ 4 ^ C := Nat.one_le_pow C 4 (by decide)
  have hNC : N ^ C ≤ N ^ (2 * C + 5) := Nat.pow_le_pow_right hN1 (by omega)
  have h1' : C * N ^ C ≤ C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) :=
    Nat.mul_le_mul ((Nat.le_mul_of_pos_right C h1_4C).trans (Nat.le_mul_of_pos_right _ h4r_1)) hNC
  let M := C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5)
  have h6M : 6 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) = 6 * M := by
    rw [Nat.mul_assoc 6 C, Nat.mul_assoc 6, Nat.mul_assoc 6]
  have hsum0 := Nat.add_le_add (h1.trans h1') (Nat.add_le_add (h2.trans h1') h3')
  change _ ≤ M + (M + 6 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5)) at hsum0
  rw [h6M] at hsum0
  have hsum8 : _ ≤ 8 * M := hsum0.trans_eq (by omega)
  have h8M : 8 * M = 8 * C * 4 ^ C * 2 ^ (2 * C * r) * N ^ (2 * C + 5) := by
    rw [← Nat.mul_assoc 8, ← Nat.mul_assoc 8, ← Nat.mul_assoc 8]
  have hsum := hsum8.trans_eq h8M
  have hk1 : 8 * C * 4 ^ C ≤ K :=
    (Nat.mul_le_mul_right (4 ^ C) (by omega : 8 * C ≤ 16 * C)).trans
      ((Nat.le_add_right _ (8 * C)).trans (Nat.le_add_right _ 12))
  have hk2 : 2 ^ (2 * C * r) ≤ 2 ^ (K * r) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r hK3)
  have hk3 : N ^ (2 * C + 5) ≤ N ^ K := Nat.pow_le_pow_right hN1 hK2
  exact hsum.trans (Nat.mul_le_mul (Nat.mul_le_mul hk1 hk2) hk3)

end SpecsAndCosts

end GaloisGroups.E2E.Primitive
