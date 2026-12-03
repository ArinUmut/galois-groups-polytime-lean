import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas

/-!
# Computable permutation-group, transversal, stabilizer, and block-system helpers

This module implements the foundational permutation-group `GProg` helpers for `WreathLift`:

1. `bfsTransversalP`: BFS orbit and transversal on `Fin n` via `orbitP`.
2. `pointStabChainP`: iterated Schreier–Sims point stabilizer of a subset/list `S`.
3. `findBlockSystemP`: Atkinson-style transitivity and block-system finder via diagonal
   pair-orbit BFS (`orbitP` on `Fin (n * n)`) and `graphComponentsP`.
-/

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Shared list/group/cost utilities -/

section SharedUtils

theorem cost_stepsLinP_le (O : GOracle) (k : ℕ) :
    (stepsLinP k).cost O ≤ k * O.cost (.prim .step) := by
  induction k with
  | zero => simp [stepsLinP]
  | succ k ih =>
    simp only [stepsLinP, Prog.cost_query, Nat.succ_mul]
    omega

theorem genGroup_nil_eq_bot {n : ℕ} : genGroup ([] : List (Perm (Fin n))) = ⊥ := by
  simp [genGroup]

theorem conj_pow {G : Type*} [Group G] (a t : G) (p : ℕ) :
    a * t ^ p * a⁻¹ = (a * t * a⁻¹) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, pow_succ, ← ih]
    group

theorem nat_size_le_self (p : ℕ) : Nat.size p ≤ p :=
  Nat.size_le.2 Nat.lt_two_pow_self

theorem biInf_cons {α β : Type*} [CompleteLattice β] (b : α) (l : List α) (f : α → β) :
    (⨅ x ∈ b :: l, f x) = f b ⊓ (⨅ x ∈ l, f x) := by
  apply le_antisymm
  · refine le_inf ?_ (le_iInf fun x => le_iInf fun hx =>
      (iInf_le _ x).trans (iInf_le _ (List.mem_cons_of_mem b hx)))
    exact (iInf_le _ b).trans (iInf_le _ List.mem_cons_self)
  · refine le_iInf fun x => le_iInf fun hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact inf_le_left
    · exact inf_le_right.trans ((iInf_le _ x).trans (iInf_le _ hx))

theorem getLastD_mem_of_ne_nil {α : Type*} {l : List α} {d : α} (hl : l ≠ []) :
    l.getLastD d ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp [List.getLastD]
    | cons b t' =>
      change (b :: t').getLastD d ∈ a :: b :: t'
      exact List.mem_cons_of_mem a (ih (by simp))

theorem mem_zip_iff_getElem {α β : Type*} {l₁ : List α} {l₂ : List β} {x : α × β} :
    x ∈ l₁.zip l₂ ↔ ∃ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length), (l₁[i], l₂[i]) = x := by
  constructor
  · intro hx
    induction l₁ generalizing l₂ with
    | nil => simp at hx
    | cons a l₁ ih =>
      cases l₂ with
      | nil => simp at hx
      | cons b l₂ =>
        simp only [List.zip_cons_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨0, by simp, by simp, rfl⟩
        · obtain ⟨i, h₁, h₂, hi⟩ := ih hx
          exact ⟨i + 1, Nat.succ_lt_succ h₁, Nat.succ_lt_succ h₂, hi⟩
  · rintro ⟨i, h₁, h₂, rfl⟩
    induction l₁ generalizing i l₂ with
    | nil => simp at h₁
    | cons a l₁ ih =>
      cases l₂ with
      | nil => simp at h₂
      | cons b l₂ =>
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.zip_cons_cons, List.mem_cons]
          exact Or.inr (ih i (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂))

end SharedUtils

/-! ## 2. BFS transversal (`bfsTransversalP`) and point stabilizer (`pointStabChainP`) -/

section TransversalAndStab

/-- Compute the orbit and Schreier transversal of `x₀ : Fin n` under `⟨gens⟩` by BFS
(after Sims-reducing `gens` to at most `n²` generators).

Uncharged local steps: those of `simsReduceP` and `orbitP`. -/
def bfsTransversalP (n : ℕ) (gens : List (Perm (Fin n))) (x₀ : Fin n) :
    GProg (List (Fin n × Perm (Fin n))) := do
  let reds ← simsReduceP gens
  orbitP reds x₀

/-- One step of `pointStabChainP`: compute the orbit of `b` and Sims-reduce its Schreier
generators.

Uncharged local steps: those of `orbitP`, `schreierGens`, and `simsReduceP`. -/
def pointStabStepP {n : ℕ} (cur : List (Perm (Fin n))) (b : Fin n) :
    GProg (List (Perm (Fin n))) := do
  let L ← orbitP cur b
  simsReduceP (schreierGens cur L)

/-- Iterated Schreier–Sims pointwise stabilizer of a list `S : List (Fin n)` inside `⟨gens⟩`.

Uncharged local steps: those of `simsReduceP` and `pointStabStepP`. -/
def pointStabChainP (n : ℕ) (gens : List (Perm (Fin n))) (S : List (Fin n)) :
    GProg (List (Perm (Fin n))) := do
  let reds ← simsReduceP gens
  S.foldlM pointStabStepP reds

end TransversalAndStab

/-! ## 3. Atkinson-style block-system finder (`findBlockSystemP`) -/

section BlockFinder

/-- Diagonal permutation `(i, j) ↦ (g i, g j)` transported to `Fin (n * n)`. -/
def diagPairPerm (n : ℕ) (g : Perm (Fin n)) : Perm (Fin (n * n)) :=
  finProdFinEquiv.permCongr (g.prodCongr g)

/-- Build the `GraphData` on `Fin n` whose edges are pairs `(i, j)` in the orbit list
`orb : List (Fin (n * n) × Perm (Fin (n * n)))` (symmetrized). -/
def orbitalGraphFromPairOrbit (n : ℕ) (orb : List (Fin (n * n) × Perm (Fin (n * n)))) :
    GraphData :=
  let arr : Array Bool :=
    orb.foldl (fun a e => a.set! e.1.1 true) (Array.replicate (n * n) false)
  ⟨n, fun i j => arr.getD (finProdFinEquiv (i, j)).1 false⟩

/-- Test a candidate base point `y : Fin n` (`y ≠ 0`) for a nontrivial block system of `⟨reds⟩`.

Uncharged local steps:
* mapping `diagPairPerm n` over `reds` (`O(|reds| · n²)`, charged by `stepsLinP`);
* building `orbitalGraphFromPairOrbit` (`O(n²)`, charged by `stepsLinP`);
* `orbitP` on `Fin (n * n)` and `graphComponentsP`. -/
def checkOrbitalBlockP (n : ℕ) (reds : List (Perm (Fin n))) (x₀ y : Fin n) :
    GProg (Option (List (List (Fin n)))) := do
  stepsLinP ((reds.length + 1) * (n * n + 1) + 1)
  let pairGens := reds.map (diagPairPerm n)
  let orb ← orbitP pairGens (finProdFinEquiv (x₀, y))
  stepsLinP (orb.length + n * n + 1)
  let Γ := orbitalGraphFromPairOrbit n orb
  let comps ← graphComponentsP Γ
  pure (if 1 < comps.length && comps.length < n then some comps else none)

/-- Atkinson-style block-system finder: returns `some B` with `1 < B.length < n` and
`IsBlockSystemOf B gens` if `⟨gens⟩` is transitive and imprimitive on `Fin n`, else `none`.

Uncharged local steps: `List.finRange n` filter (`O(n)`) and those of `simsReduceP`,
`bfsTransversalP`, and `checkOrbitalBlockP`. -/
def findBlockSystemP (n : ℕ) (gens : List (Perm (Fin n))) :
    GProg (Option (List (List (Fin n)))) := do
  if h : n ≤ 1 then
    pure none
  else
    let x₀ : Fin n := ⟨0, by omega⟩
    let reds ← simsReduceP gens
    let orb0 ← orbitP reds x₀
    if orb0.length < n then
      pure none
    else do
      let ys := (List.finRange n).filter fun y => decide (y ≠ x₀)
      ys.foldlM (fun acc y =>
        match acc with
        | some _ => pure acc
        | none => checkOrbitalBlockP n reds x₀ y) none

end BlockFinder

/-! ### Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.bfsTransversalP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.bfsTransversalP

/-- info: GaloisGroups.E2E.Primitive.pointStabStepP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.pointStabStepP

/-- info: GaloisGroups.E2E.Primitive.pointStabChainP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.pointStabChainP

/-- info: GaloisGroups.E2E.Primitive.checkOrbitalBlockP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.checkOrbitalBlockP

/-- info: GaloisGroups.E2E.Primitive.findBlockSystemP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.findBlockSystemP

end ComputabilityChecks

/-! ## 4. Correctness and cost theorems -/

section SpecsAndCosts

variable {O : GOracle}

/-! ### `bfsTransversalP` and `pointStabChainP` -/

theorem run_bfsTransversalP (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) (x₀ : Fin n) :
    (bfsTransversalP n gens x₀).run O = orbit (tableGens (sims [] gens)) x₀ := by
  simp only [bfsTransversalP, Prog.run_bind, run_simsReduceP, run_orbitP]

theorem bfsTransversalP_spec (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) (x₀ : Fin n) :
    let L := (bfsTransversalP n gens x₀).run O
    (orbKeys L).Nodup ∧
    L.length ≤ n ∧
    (∀ e ∈ L, e.2 ∈ genGroup gens ∧ e.2 x₀ = e.1) ∧
    (∀ x : Fin n, x ∈ orbKeys L ↔ ∃ g ∈ genGroup gens, g x₀ = x) := by
  rw [run_bfsTransversalP]
  set reds := tableGens (sims [] gens)
  have hreds : genGroup reds = genGroup gens := (simsReduceP_spec O gens).1 |> fun h => by
    simpa [run_simsReduceP] using h
  have hv := oValid_orbit reds x₀
  have hc := orbit_closed reds x₀
  have hb := prefix_orbit reds x₀
  have hnd := nodup_orbit reds x₀
  refine ⟨hnd, length_orbit_le reds x₀, fun e he => ?_, fun x => ?_⟩
  · have := hv e he
    rwa [hreds] at this
  · rw [mem_orbKeys_iff hv hc hb x, hreds]

theorem cost_bfsTransversalP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))) (x₀ : Fin n),
      (bfsTransversalP n gens x₀).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  refine ⟨Ks + K₀ * 3 ^ K₀ + 4, fun n gens x₀ => ?_⟩
  simp only [bfsTransversalP, Prog.cost_bind, run_simsReduceP]
  set N := n + gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have h1 := hKs n gens
  have hreds_len : (tableGens (sims [] gens)).length ≤ n * n := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).2
  have h2 : (orbitP (tableGens (sims [] gens)) x₀).cost O ≤ (K₀ * 3 ^ K₀) * N ^ 4 := by
    refine (cost_orbitP_le O _ x₀).trans ?_
    have hn : n ≤ N := by omega
    have hr : (tableGens (sims [] gens)).length ≤ N * N := hreds_len.trans (Nat.mul_le_mul hn hn)
    calc n * (n * (tableGens (sims [] gens)).length * O.cost (.prim .step))
        ≤ N * (N * (N * N) * (K₀ * 3 ^ K₀)) := by gcongr
      _ = (K₀ * 3 ^ K₀) * N ^ 4 := by ring
  set K := Ks + K₀ * 3 ^ K₀ + 4
  have e1 := Nat.mul_le_mul_left Ks (Nat.pow_le_pow_right hN1 (by omega : Ks ≤ K))
  have e2 := Nat.mul_le_mul_left (K₀ * 3 ^ K₀) (Nat.pow_le_pow_right hN1 (by omega : 4 ≤ K))
  calc _ ≤ Ks * N ^ Ks + (K₀ * 3 ^ K₀) * N ^ 4 := Nat.add_le_add h1 h2
    _ ≤ Ks * N ^ K + (K₀ * 3 ^ K₀) * N ^ K := Nat.add_le_add e1 e2
    _ = (Ks + K₀ * 3 ^ K₀) * N ^ K := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ (by omega)

theorem run_pointStabStepP (O : GOracle) {n : ℕ} (cur : List (Perm (Fin n))) (b : Fin n) :
    (pointStabStepP cur b).run O = tableGens (sims [] (schreierGens cur (orbit cur b))) := by
  simp only [pointStabStepP, Prog.run_bind, run_orbitP, run_simsReduceP]

theorem pointStabStepP_spec (O : GOracle) {n : ℕ} (cur : List (Perm (Fin n))) (b : Fin n) :
    genGroup ((pointStabStepP cur b).run O) =
      genGroup cur ⊓ MulAction.stabilizer (Perm (Fin n)) b ∧
    ((pointStabStepP cur b).run O).length ≤ n * n := by
  rw [run_pointStabStepP]
  have hv := oValid_orbit cur b
  have hc := orbit_closed cur b
  have hb := prefix_orbit cur b
  have hspec := sims_spec (n := n) tInv_nil (schreierGens cur (orbit cur b))
  refine ⟨?_, ?_⟩
  · have hg := hspec.2
    rw [tableGens_nil, List.append_nil] at hg
    rw [hg, genGroup_schreierGens hv hc hb]
  · rw [length_tableGens]
    exact length_le_of_tInv hspec.1

theorem pointStabChainP_spec (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) (S : List (Fin n)) :
    genGroup ((pointStabChainP n gens S).run O) =
      genGroup gens ⊓ ⨅ b ∈ S, MulAction.stabilizer (Perm (Fin n)) b ∧
    ((pointStabChainP n gens S).run O).length ≤ n * n := by
  simp only [pointStabChainP, Prog.run_bind, run_simsReduceP, run_foldlM]
  have hreds : genGroup (tableGens (sims [] gens)) = genGroup gens ∧
      (tableGens (sims [] gens)).length ≤ n * n := by
    simpa [run_simsReduceP] using simsReduceP_spec O gens
  have key : ∀ (L : List (Fin n)) (cur : List (Perm (Fin n))), cur.length ≤ n * n →
      genGroup (L.foldl (fun c b => (pointStabStepP c b).run O) cur) =
        genGroup cur ⊓ ⨅ b ∈ L, MulAction.stabilizer (Perm (Fin n)) b ∧
      (L.foldl (fun c b => (pointStabStepP c b).run O) cur).length ≤ n * n := by
    intro L
    induction L with
    | nil =>
      intro cur hlen
      simp [hlen]
    | cons b L ih =>
      intro cur hlen
      rw [List.foldl_cons]
      have hstep := pointStabStepP_spec O cur b
      obtain ⟨hg, hl⟩ := ih ((pointStabStepP cur b).run O) hstep.2
      refine ⟨?_, hl⟩
      rw [hg, hstep.1, biInf_cons]
      exact inf_assoc _ _ _
  obtain ⟨hg, hl⟩ := key S (tableGens (sims [] gens)) hreds.2
  rw [hreds.1] at hg
  exact ⟨hg, hl⟩

theorem cost_pointStabChainP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))) (S : List (Fin n)),
      (pointStabChainP n gens S).cost O ≤ K * (n + gens.length + S.length + 2) ^ K := by
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  have hstep_cost : ∀ (n : ℕ) (cur : List (Perm (Fin n))) (b : Fin n),
      cur.length ≤ n * n →
      (pointStabStepP cur b).cost O ≤
        (6 * n ^ 7) * (K₀ * 3 ^ K₀) := by
    intro n cur b hcur
    have hn1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    simp only [pointStabStepP, Prog.cost_bind, run_orbitP]
    have h1' : (orbitP cur b).cost O ≤ n ^ 4 * O.cost (.prim .step) := by
      refine (cost_orbitP_le O cur b).trans ?_
      calc n * (n * cur.length * O.cost (.prim .step))
          ≤ n * (n * (n * n) * O.cost (.prim .step)) := by gcongr
        _ = n ^ 4 * O.cost (.prim .step) := by ring
    have h2 : (simsReduceP (schreierGens cur (orbit cur b))).cost O ≤
        n ^ 3 * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))) := by
      refine (cost_simsReduceP_le O _).trans (Nat.mul_le_mul_right _ ?_)
      rw [length_schreierGens]
      have hL := length_orbit_le cur b
      calc cur.length * (orbit cur b).length ≤ (n * n) * n := Nat.mul_le_mul hcur hL
        _ = n ^ 3 := by ring
    calc (orbitP cur b).cost O + (simsReduceP (schreierGens cur (orbit cur b))).cost O
        ≤ n ^ 4 * O.cost (.prim .step) +
            n ^ 3 * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))) :=
          Nat.add_le_add h1' h2
      _ = (n ^ 4 + n ^ 3 * (n + 1) * (n * n + 1)) * O.cost (.prim .step) := by ring
      _ ≤ (6 * n ^ 7) * (K₀ * 3 ^ K₀) := by
          apply Nat.mul_le_mul _ hc
          have hn3 : n ^ 3 ≤ n ^ 7 := Nat.pow_le_pow_right hn1 (by omega)
          have hn4 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn1 (by omega)
          have hn5 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn1 (by omega)
          have hn6 : n ^ 6 ≤ n ^ 7 := Nat.pow_le_pow_right hn1 (by omega)
          have : n ^ 3 * (n + 1) * (n * n + 1) = n ^ 6 + n ^ 5 + n ^ 4 + n ^ 3 := by ring
          omega
  refine ⟨Kr + 6 * (K₀ * 3 ^ K₀) + 8, fun n gens S => ?_⟩
  simp only [pointStabChainP, Prog.cost_bind, run_simsReduceP]
  set N := n + gens.length + S.length + 2
  have hN1 : 1 ≤ N := by omega
  have h1 : (simsReduceP gens).cost O ≤ Kr * N ^ Kr :=
    (hKr n gens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hreds_len : (tableGens (sims [] gens)).length ≤ n * n := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).2
  have hfold := cost_foldlM_le_inv O (c := (6 * n ^ 7) * (K₀ * 3 ^ K₀))
    (fun cur : List (Perm (Fin n)) => cur.length ≤ n * n) pointStabStepP S
    (tableGens (sims [] gens)) hreds_len
    (fun cur _ b _ => (pointStabStepP_spec O cur b).2)
    (fun cur hcur b _ => hstep_cost n cur b hcur)
  have h2 : (S.foldlM pointStabStepP (tableGens (sims [] gens))).cost O ≤
      6 * (K₀ * 3 ^ K₀) * N ^ 8 := by
    refine hfold.trans ?_
    have hS : S.length ≤ N := by omega
    have hn : n ≤ N := by omega
    have hn7 : n ^ 7 ≤ N ^ 7 := Nat.pow_le_pow_left hn 7
    calc S.length * ((6 * n ^ 7) * (K₀ * 3 ^ K₀))
        ≤ N * ((6 * N ^ 7) * (K₀ * 3 ^ K₀)) := by gcongr
      _ = 6 * (K₀ * 3 ^ K₀) * N ^ 8 := by ring
  set K := Kr + 6 * (K₀ * 3 ^ K₀) + 8
  have e1 := Nat.mul_le_mul_left Kr (Nat.pow_le_pow_right hN1 (by omega : Kr ≤ K))
  have e2 := Nat.mul_le_mul_left (6 * (K₀ * 3 ^ K₀)) (Nat.pow_le_pow_right hN1 (by omega : 8 ≤ K))
  calc _ ≤ Kr * N ^ Kr + 6 * (K₀ * 3 ^ K₀) * N ^ 8 := Nat.add_le_add h1 h2
    _ ≤ Kr * N ^ K + 6 * (K₀ * 3 ^ K₀) * N ^ K := Nat.add_le_add e1 e2
    _ = (Kr + 6 * (K₀ * 3 ^ K₀)) * N ^ K := by ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ (by omega)

/-! ### `findBlockSystemP` -/

theorem diagPairPerm_apply (n : ℕ) (g : Perm (Fin n)) (i j : Fin n) :
    diagPairPerm n g (finProdFinEquiv (i, j)) = finProdFinEquiv (g i, g j) := by
  simp [diagPairPerm]

private theorem diagPairPerm_one (n : ℕ) : diagPairPerm n 1 = 1 := by
  ext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp [diagPairPerm_apply]

private theorem diagPairPerm_mul (n : ℕ) (a b : Perm (Fin n)) :
    diagPairPerm n (a * b) = diagPairPerm n a * diagPairPerm n b := by
  ext p
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp [diagPairPerm_apply]

private theorem diagPairPerm_inv (n : ℕ) (a : Perm (Fin n)) :
    diagPairPerm n a⁻¹ = (diagPairPerm n a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← diagPairPerm_mul, inv_mul_cancel, diagPairPerm_one]

theorem orbitalGraphFromPairOrbit_adj (n : ℕ) (orb : List (Fin (n * n) × Perm (Fin (n * n))))
    (i j : Fin n) :
    (orbitalGraphFromPairOrbit n orb).adj i j =
      decide (finProdFinEquiv (i, j) ∈ orbKeys orb) := by
  unfold orbitalGraphFromPairOrbit
  dsimp only
  have key : ∀ (l : List (Fin (n * n) × Perm (Fin (n * n)))) (a : Array Bool)
      (ha : a.size = n * n) (k : Fin (n * n)),
      (l.foldl (fun acc e => acc.set! e.1.1 true) a).getD k.1 false =
        (a.getD k.1 false || decide (k ∈ orbKeys l)) := by
    intro l
    induction l with
    | nil =>
      intro a ha k
      simp [orbKeys]
    | cons e l ih =>
      intro a ha k
      rw [List.foldl_cons]
      have ha' : (a.set! e.1.1 true).size = n * n := by simp [ha]
      rw [ih (a.set! e.1.1 true) ha' k]
      have hget : (a.set! e.1.1 true).getD k.1 false =
          (a.getD k.1 false || decide (k = e.1)) := by
        have he : e.1.1 < a.size := by rw [ha]; exact e.1.isLt
        have hk : k.1 < a.size := by rw [ha]; exact k.isLt
        have hk_set : k.1 < (a.setIfInBounds e.1.1 true).size := by
          simpa [Array.size_setIfInBounds] using hk
        rw [Array.set!_eq_setIfInBounds]
        simp only [Array.getD, Array.size_setIfInBounds, hk, ↓reduceDIte]
        change (a.setIfInBounds e.1.1 true)[k.1]'hk_set = (a[k.1]'hk || decide (k = e.1))
        rw [Array.getElem_setIfInBounds]
        · by_cases hke : e.1 = k
          · subst hke
            simp
          · have hk1 : e.1.1 ≠ k.1 := fun h => hke (Fin.ext h)
            simp [hk1, Ne.symm hke]
        · exact hk
      rw [hget]
      simp only [orbKeys, List.map_cons, List.mem_cons]
      by_cases h1 : a.getD k.1 false = true <;> by_cases h2 : k = e.1 <;>
        by_cases h3 : k ∈ List.map Prod.fst l <;> simp [h1, h2, h3]
  have hrep : (Array.replicate (n * n) false).size = n * n := by simp
  have h0 : ∀ k : Fin (n * n), (Array.replicate (n * n) false).getD k.1 false = false := by
    intro k; simp [Array.getD]
  rw [key orb (Array.replicate (n * n) false) hrep (finProdFinEquiv (i, j)), h0]
  simp

private lemma mem_diagPair_genGroup_iff {n : ℕ} {reds : List (Perm (Fin n))}
    {H : Perm (Fin (n * n))} (hH : H ∈ genGroup (reds.map (diagPairPerm n))) :
    ∃ h ∈ genGroup reds, H = diagPairPerm n h := by
  unfold genGroup at hH
  induction hH using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    exact ⟨r, mem_genGroup_of_mem hr, rfl⟩
  | one => exact ⟨1, Subgroup.one_mem _, (diagPairPerm_one n).symm⟩
  | mul a b _ _ ha hb =>
    obtain ⟨h₁, hh₁, rfl⟩ := ha
    obtain ⟨h₂, hh₂, rfl⟩ := hb
    exact ⟨h₁ * h₂, Subgroup.mul_mem _ hh₁ hh₂, (diagPairPerm_mul n h₁ h₂).symm⟩
  | inv a _ ha =>
    obtain ⟨h₁, hh₁, rfl⟩ := ha
    exact ⟨h₁⁻¹, Subgroup.inv_mem _ hh₁, (diagPairPerm_inv n h₁).symm⟩

theorem orbitalGraphFromPairOrbit_invariant {n : ℕ} {reds : List (Perm (Fin n))}
    (x₀ y : Fin n) :
    let orb := orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
    let Γ := orbitalGraphFromPairOrbit n orb
    ∀ g ∈ genGroup reds, ∀ i j : Fin Γ.N,
      Γ.toGraph.Adj (g i) (g j) ↔ Γ.toGraph.Adj i j := by
  intro orb Γ g hg i j
  have hv := oValid_orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
  have hc := orbit_closed (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
  have hb := prefix_orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
  have hdiag : ∀ h ∈ genGroup reds,
      diagPairPerm n h ∈ genGroup (reds.map (diagPairPerm n)) := by
    intro h hh
    unfold genGroup at hh ⊢
    induction hh using Subgroup.closure_induction with
    | mem s hs => exact Subgroup.subset_closure (List.mem_map_of_mem hs)
    | one => rw [diagPairPerm_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb =>
      rw [diagPairPerm_mul]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha =>
      rw [diagPairPerm_inv]; exact Subgroup.inv_mem _ ha
  have hadj_iff : ∀ u v : Fin n, Γ.adj u v = true ↔
      ∃ h ∈ genGroup reds, h x₀ = u ∧ h y = v := by
    intro u v
    rw [orbitalGraphFromPairOrbit_adj, decide_eq_true_eq, mem_orbKeys_iff hv hc hb]
    constructor
    · rintro ⟨H, hH, hHeq⟩
      obtain ⟨h, hh, rfl⟩ := mem_diagPair_genGroup_iff hH
      rw [diagPairPerm_apply] at hHeq
      have hp := finProdFinEquiv.injective hHeq
      exact ⟨h, hh, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨h, hh, rfl, rfl⟩
      exact ⟨diagPairPerm n h, hdiag h hh, diagPairPerm_apply n h x₀ y⟩
  have hsub : ∀ u v : Fin n, Γ.adj (g u) (g v) = Γ.adj u v := by
    intro u v
    rw [Bool.eq_iff_iff, hadj_iff, hadj_iff]
    constructor
    · rintro ⟨h, hh, hu, hv⟩
      exact ⟨g⁻¹ * h, Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hh,
        by simp [hu], by simp [hv]⟩
    · rintro ⟨h, hh, rfl, rfl⟩
      exact ⟨g * h, Subgroup.mul_mem _ hg hh, rfl, rfl⟩
  change (g i ≠ g j ∧ (Γ.adj (g i) (g j) = true ∨ Γ.adj (g j) (g i) = true)) ↔
    (i ≠ j ∧ (Γ.adj i j = true ∨ Γ.adj j i = true))
  have hinj : g i = g j ↔ i = j := g.injective.eq_iff
  simp only [ne_eq, hinj, hsub i j, hsub j i]

private lemma checkOrbitalBlockP_run (O : GOracle) (n : ℕ) (reds : List (Perm (Fin n)))
    (x₀ y : Fin n) :
    let orb := orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
    let comps := graphComponents (orbitalGraphFromPairOrbit n orb)
    (checkOrbitalBlockP n reds x₀ y).run O =
      if 1 < comps.length && comps.length < n then some comps else none := by
  simp only [checkOrbitalBlockP, Prog.run_bind, run_graphComponentsP, Prog.run_pure']
  rw [run_orbitP]
  rfl

theorem checkOrbitalBlockP_sound (O : GOracle) {n : ℕ} {reds : List (Perm (Fin n))}
    {x₀ y : Fin n} {B : List (List (Fin n))}
    (hres : (checkOrbitalBlockP n reds x₀ y).run O = some B) :
    1 < B.length ∧ B.length < n ∧ IsBlockSystemOf B reds := by
  rw [checkOrbitalBlockP_run] at hres
  set orb := orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
  set Γ := orbitalGraphFromPairOrbit n orb
  set comps := graphComponents Γ
  split_ifs at hres with hlen
  · injection hres with hB
    subst hB
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlen
    have hcomps_nodup : comps.Nodup := by
      rw [show comps = (compReps Γ).map (compBlock Γ) from graphComponents_eq Γ]
      refine List.Nodup.map_on ?_ ((List.nodup_finRange _).filter _)
      intro a ha b hb hab
      have ha_mem : a ∈ compBlock Γ a := (mem_compBlock_iff Γ a a).2 (SimpleGraph.Reachable.refl a)
      rw [hab, mem_compBlock_iff] at ha_mem
      have hb_mem : b ∈ compBlock Γ b := (mem_compBlock_iff Γ b b).2 (SimpleGraph.Reachable.refl b)
      rw [← hab, mem_compBlock_iff] at hb_mem
      rw [mem_compReps_iff] at ha hb
      exact Fin.ext (le_antisymm (ha b hb_mem) (hb a ha_mem))
    refine ⟨hlen.1, hlen.2, fun i => graphComponents_nonempty Γ comps[i] (List.getElem_mem i.isLt), ?_, ?_⟩
    · intro x
      obtain ⟨B₀, hB₀, hx⟩ := graphComponents_cover Γ x
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.1 hB₀
      refine ⟨i, hx, fun j hj => ?_⟩
      have hdisj := graphComponents_disjoint Γ comps[i] (List.getElem_mem _)
        comps[j] (List.getElem_mem _) x hx hj
      exact Fin.ext (hcomps_nodup.getElem_inj_iff.1 hdisj.symm)
    · intro g hg i
      have hinv := graphComponents_invariant (orbitalGraphFromPairOrbit_invariant x₀ y)
        g (mem_genGroup_of_mem hg) comps[i] (List.getElem_mem _)
      obtain ⟨B', hB', hB'iff⟩ := hinv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hB'
      refine ⟨⟨j, hj⟩, fun x hx => ?_⟩
      have hgx : g⁻¹ (g x) = x := by rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      exact (hB'iff (g x)).2 ((congrArg (· ∈ comps[i]) hgx).mpr hx)

private lemma isBlockSystemOf_genGroup {n : ℕ} {B₀ : List (List (Fin n))}
    {reds : List (Perm (Fin n))} (hB₀ : IsBlockSystemOf B₀ reds) :
    ∀ g ∈ genGroup reds, ∀ i : Fin B₀.length, ∃ j : Fin B₀.length, ∀ x ∈ B₀[i], g x ∈ B₀[j] := by
  intro g hg
  unfold genGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact hB₀.2.2 s hs
  | one =>
    intro i
    exact ⟨i, fun x hx => by simpa using hx⟩
  | mul a b _ _ ha hb =>
    intro i
    obtain ⟨j₁, hj₁⟩ := hb i
    obtain ⟨j₂, hj₂⟩ := ha j₁
    exact ⟨j₂, fun x hx => hj₂ (b x) (hj₁ x hx)⟩
  | inv a _ ih =>
    intro i
    obtain ⟨m, hmpos, hm1'⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite a)
    have ha_inv : a⁻¹ = a ^ (m - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hmpos, hm1']
    have hpow_block : ∀ r : ℕ, ∀ k : Fin B₀.length, ∃ j : Fin B₀.length,
        ∀ x ∈ B₀[k], (a ^ r) x ∈ B₀[j] := by
      intro r
      induction r with
      | zero => intro k; exact ⟨k, fun x hx => by simpa using hx⟩
      | succ r ihr =>
        intro k
        obtain ⟨j₁, hj₁⟩ := ihr k
        obtain ⟨j₂, hj₂⟩ := ih j₁
        exact ⟨j₂, fun x hx => by
          rw [pow_succ', Perm.mul_apply]
          exact hj₂ _ (hj₁ x hx)⟩
    rw [ha_inv]
    exact hpow_block (m - 1) i

theorem checkOrbitalBlockP_complete (O : GOracle) {n : ℕ} {reds : List (Perm (Fin n))}
    {B₀ : List (List (Fin n))} (hB₀ : IsBlockSystemOf B₀ reds)
    (h1 : 1 < B₀.length) (_hlt : B₀.length < n)
    {x₀ y : Fin n} (hne : x₀ ≠ y) {i₀ : Fin B₀.length} (hx₀ : x₀ ∈ B₀[i₀]) (hy : y ∈ B₀[i₀]) :
    ∃ B, (checkOrbitalBlockP n reds x₀ y).run O = some B ∧
      1 < B.length ∧ B.length < n ∧ IsBlockSystemOf B reds := by
  set orb := orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
  set Γ := orbitalGraphFromPairOrbit n orb
  set comps := graphComponents Γ
  have hB₀_grp := isBlockSystemOf_genGroup hB₀
  have hreach_same_block : ∀ u v : Fin n, Γ.toGraph.Reachable u v →
      ∀ i : Fin B₀.length, u ∈ B₀[i] → v ∈ B₀[i] := by
    have hadj_same : ∀ u v : Fin n, Γ.toGraph.Adj u v →
        ∀ i : Fin B₀.length, u ∈ B₀[i] → v ∈ B₀[i] := by
      intro u v ⟨_, hadj⟩ i hui
      have horb_mem : finProdFinEquiv (u, v) ∈ orbKeys orb ∨
          finProdFinEquiv (v, u) ∈ orbKeys orb := by
        rcases hadj with h | h
        · left; simpa [Γ, orbitalGraphFromPairOrbit_adj] using h
        · right; simpa [Γ, orbitalGraphFromPairOrbit_adj] using h
      have hpair_same : ∀ a b : Fin n, finProdFinEquiv (a, b) ∈ orbKeys orb →
          ∃ j : Fin B₀.length, a ∈ B₀[j] ∧ b ∈ B₀[j] := by
        intro a b hab
        have hv := oValid_orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
        have hc := orbit_closed (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
        have hb := prefix_orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
        rw [mem_orbKeys_iff hv hc hb] at hab
        obtain ⟨H, hH, hHeq⟩ := hab
        obtain ⟨g, hg, rfl⟩ := mem_diagPair_genGroup_iff hH
        rw [diagPairPerm_apply] at hHeq
        have hp := finProdFinEquiv.injective hHeq
        obtain ⟨j, hj⟩ := hB₀_grp g hg i₀
        have hfx : g x₀ = a := congrArg Prod.fst hp
        have hfy : g y = b := congrArg Prod.snd hp
        exact ⟨j, hfx ▸ hj x₀ hx₀, hfy ▸ hj y hy⟩
      rcases horb_mem with huv | hvu
      · obtain ⟨j, haj, hbj⟩ := hpair_same u v huv
        have hij : i = j := (hB₀.2.1 u).unique hui haj
        exact hij ▸ hbj
      · obtain ⟨j, hbj, haj⟩ := hpair_same v u hvu
        have hij : i = j := (hB₀.2.1 u).unique hui haj
        exact hij ▸ hbj
    intro u v ⟨w⟩
    induction w with
    | nil => intro i hui; exact hui
    | cons hadj _ ih =>
      intro i hui
      exact ih i (hadj_same _ _ hadj i hui)
  have h1_comps : 1 < comps.length := by
    have h0lt : 0 < B₀.length := by omega
    have h1lt : 1 < B₀.length := h1
    obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ (hB₀.1 ⟨0, h0lt⟩)
    obtain ⟨u₁, hu₁⟩ := List.exists_mem_of_ne_nil _ (hB₀.1 ⟨1, h1lt⟩)
    obtain ⟨C₀, hC₀, hu₀C⟩ := graphComponents_cover Γ u₀
    obtain ⟨C₁, hC₁, hu₁C⟩ := graphComponents_cover Γ u₁
    have hneC : C₀ ≠ C₁ := by
      intro heq
      rw [← heq] at hu₁C
      have hr : Γ.toGraph.Reachable u₀ u₁ :=
        (graphComponents_same_iff Γ u₀ u₁).1 ⟨C₀, hC₀, hu₀C, hu₁C⟩
      have hu₁0 := hreach_same_block u₀ u₁ hr ⟨0, h0lt⟩ hu₀
      have heq01 : (⟨0, h0lt⟩ : Fin B₀.length) = ⟨1, h1lt⟩ :=
        (hB₀.2.1 u₁).unique hu₁0 hu₁
      simp at heq01
    obtain ⟨iC₀, -, rfl⟩ := List.mem_iff_get.1 hC₀
    obtain ⟨iC₁, -, rfl⟩ := List.mem_iff_get.1 hC₁
    have hne_idx : iC₀ ≠ iC₁ := fun h => hneC (by simp [h])
    by_contra hle
    have hcard1 : comps.length ≤ 1 := by omega
    have hi0lt : iC₀.1 < comps.length := iC₀.2
    have hi1lt : iC₁.1 < comps.length := iC₁.2
    have hi0 : iC₀.1 = 0 := by omega
    have hi1 : iC₁.1 = 0 := by omega
    exact hne_idx (Fin.ext (hi0.trans hi1.symm))
  have hlt_comps : comps.length < n := by
    have hxy_orb : finProdFinEquiv (x₀, y) ∈ orbKeys orb := by
      have hv := oValid_orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
      have hc := orbit_closed (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
      have hb := prefix_orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))
      exact (mem_orbKeys_iff hv hc hb _).2 ⟨1, Subgroup.one_mem _, by simp⟩
    have hxy_adj : Γ.toGraph.Adj x₀ y := by
      refine ⟨hne, Or.inl ?_⟩
      simpa [Γ, orbitalGraphFromPairOrbit_adj] using hxy_orb
    obtain ⟨Cxy, hCxy, hxC, hyC⟩ :=
      (graphComponents_same_iff Γ x₀ y).2 hxy_adj.reachable
    have hcomps_nodup : comps.Nodup := by
      rw [show comps = (compReps Γ).map (compBlock Γ) from graphComponents_eq Γ]
      refine List.Nodup.map_on ?_ ((List.nodup_finRange _).filter _)
      intro a ha b hb hab
      have ha_mem : a ∈ compBlock Γ a := (mem_compBlock_iff Γ a a).2 (SimpleGraph.Reachable.refl a)
      rw [hab, mem_compBlock_iff] at ha_mem
      have hb_mem : b ∈ compBlock Γ b := (mem_compBlock_iff Γ b b).2 (SimpleGraph.Reachable.refl b)
      rw [← hab, mem_compBlock_iff] at hb_mem
      rw [mem_compReps_iff] at ha hb
      exact Fin.ext (le_antisymm (ha b hb_mem) (hb a ha_mem))
    have hdisj_all : ∀ a ∈ comps, ∀ b ∈ comps, a ≠ b → List.Disjoint a b :=
      fun a ha b hb hab x hxa hxb => hab (graphComponents_disjoint Γ a ha b hb x hxa hxb)
    have hsum_le : (comps.map List.length).sum ≤ n := by
      have hnd_flat : comps.flatten.Nodup :=
        List.nodup_flatten.2 ⟨fun B hB => graphComponents_nodup Γ B hB,
          hcomps_nodup.pairwise_of_forall_ne (fun a ha b hb hab => hdisj_all a ha b hb hab)⟩
      have hlen_flat : comps.flatten.length = (comps.map List.length).sum := List.length_flatten
      have hsub_fin : comps.flatten ⊆ List.finRange n := fun v _ => List.mem_finRange v
      have hcard_le : comps.flatten.toFinset.card ≤ (List.finRange n).toFinset.card :=
        Finset.card_le_card fun v hv => List.mem_toFinset.2 (hsub_fin (List.mem_toFinset.1 hv))
      rw [List.toFinset_card_of_nodup hnd_flat,
        List.toFinset_card_of_nodup (List.nodup_finRange n), List.length_finRange] at hcard_le
      omega
    have hCxy_len : 2 ≤ Cxy.length := by
      have hsub : [x₀, y] ⊆ Cxy := by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hxC
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact hyC
          · cases hz
      have hnd2 : ([x₀, y] : List (Fin n)).Nodup := by simp [hne]
      have hcard_le : ([x₀, y] : List (Fin n)).toFinset.card ≤ Cxy.toFinset.card :=
        Finset.card_le_card fun v hv => List.mem_toFinset.2 (hsub (List.mem_toFinset.1 hv))
      rw [List.toFinset_card_of_nodup hnd2] at hcard_le
      have h2 := hcard_le.trans (List.toFinset_card_le Cxy)
      simpa using h2
    have hge1 : ∀ C ∈ comps, 1 ≤ C.length := fun C hC =>
      List.length_pos_of_ne_nil (graphComponents_nonempty Γ C hC)
    have hlen_sum : comps.length + 1 ≤ (comps.map List.length).sum := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.1 hCxy
      clear hCxy
      have key : ∀ (l : List (List (Fin n))) (k : Fin l.length),
          (∀ C ∈ l, 1 ≤ C.length) → 2 ≤ l[k].length →
          l.length + 1 ≤ (l.map List.length).sum := by
        intro l
        induction l with
        | nil => intro k; exact Fin.elim0 k
        | cons a l ih =>
          intro k ha hk
          cases k using Fin.cases with
          | zero =>
            have hsum_l : l.length ≤ (l.map List.length).sum := by
              have : l.length = (l.map fun _ => 1).sum := by simp
              rw [this]
              exact List.sum_le_sum fun C hC => ha C (List.mem_cons_of_mem a hC)
            have hk0 : 2 ≤ a.length := by simpa using hk
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
          | succ k' =>
            have h1a : 1 ≤ a.length := ha a List.mem_cons_self
            have hk' : 2 ≤ l[k'].length := by
              simpa [List.getElem_cons_succ] using hk
            have hih := ih k' (fun C hC => ha C (List.mem_cons_of_mem a hC)) hk'
            simp only [List.length_cons, List.map_cons, List.sum_cons] at hih ⊢
            omega
      exact key comps i hge1 hCxy_len
    omega
  have hrun_eq : (checkOrbitalBlockP n reds x₀ y).run O = some comps := by
    rw [checkOrbitalBlockP_run]
    have hcond : (1 < comps.length && comps.length < n) = true :=
      Bool.and_eq_true_iff.2 ⟨decide_eq_true h1_comps, decide_eq_true hlt_comps⟩
    change (if (1 < comps.length && comps.length < n) = true then some comps else none) = some comps
    simp [hcond]
  exact ⟨comps, hrun_eq, h1_comps, hlt_comps, (checkOrbitalBlockP_sound O hrun_eq).2.2⟩

theorem cost_checkOrbitalBlockP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (reds : List (Perm (Fin n))) (x₀ y : Fin n),
      (checkOrbitalBlockP n reds x₀ y).cost O ≤
        K * (n + reds.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  obtain ⟨Kc, hKc⟩ := graphComponentsP_cost hO
  refine ⟨(Kc + K₀ * 3 ^ K₀ + 2) * 3 ^ (Kc + 1) + 12, fun n reds x₀ y => ?_⟩
  simp only [checkOrbitalBlockP, Prog.cost_bind]
  rw [run_orbitP]
  set pairGens := reds.map (diagPairPerm n)
  set orb := orbit pairGens (finProdFinEquiv (x₀, y))
  have horb_len : orb.length ≤ n * n := length_orbit_le pairGens (finProdFinEquiv (x₀, y))
  set N := n + reds.length + 2
  have hN1 : 1 ≤ N := by omega
  have h1 : (stepsLinP ((reds.length + 1) * (n * n + 1) + 1)).cost O ≤
      N ^ 5 * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP_le O _).trans ?_
    have hr2 : reds.length + 2 ≤ N := by omega
    have hn2 : n + 2 ≤ N := by omega
    have hnn : n * n + 1 ≤ N * N := by nlinarith
    have hmul : (reds.length + 1) * (n * n + 1) + 1 ≤ N ^ 5 := by
      have hN5 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
      have hN3 : (reds.length + 1) * (n * n + 1) + 1 ≤ N ^ 3 := by
        calc (reds.length + 1) * (n * n + 1) + 1
            ≤ (reds.length + 1) * (N * N) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hnn) 1
          _ ≤ N * (N * N) := by nlinarith
          _ = N ^ 3 := by ring
      exact hN3.trans hN5
    exact Nat.mul_le_mul hmul hstep
  have h2 : (orbitP pairGens (finProdFinEquiv (x₀, y))).cost O ≤
      N ^ 5 * (K₀ * 3 ^ K₀) := by
    refine (cost_orbitP_le O pairGens _).trans ?_
    have hpg : pairGens.length = reds.length := List.length_map _
    have hn : n ≤ N := by omega
    have hr : reds.length ≤ N := by omega
    have hmul : (n * n) * ((n * n) * pairGens.length) ≤ N ^ 5 := by
      rw [hpg]
      calc (n * n) * ((n * n) * reds.length)
          ≤ (N * N) * ((N * N) * N) := by gcongr
        _ = N ^ 5 := by ring
    calc (n * n) * ((n * n) * pairGens.length * O.cost (.prim .step))
        = ((n * n) * ((n * n) * pairGens.length)) * O.cost (.prim .step) := by ring
      _ ≤ N ^ 5 * (K₀ * 3 ^ K₀) := Nat.mul_le_mul hmul hstep
  have h3 : (stepsLinP (orb.length + n * n + 1)).cost O ≤
      N ^ 5 * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP_le O _).trans ?_
    have hn2 : n + 2 ≤ N := by omega
    have h1' : orb.length + n * n + 1 ≤ 2 * (n * n) + 1 := by omega
    have h2' : 2 * (n * n) + 1 ≤ N ^ 3 := by
      have hN2 : 2 ≤ N := by omega
      calc 2 * (n * n) + 1 ≤ 2 * (N * N) := by nlinarith
        _ ≤ N * (N * N) := Nat.mul_le_mul_right _ hN2
        _ = N ^ 3 := by ring
    have h3' : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
    exact Nat.mul_le_mul (h1'.trans (h2'.trans h3')) hstep
  have h4 : (graphComponentsP (orbitalGraphFromPairOrbit n orb)).cost O ≤
      Kc * N ^ Kc := by
    refine (hKc (orbitalGraphFromPairOrbit n orb)).trans ?_
    dsimp only [orbitalGraphFromPairOrbit]
    exact Nat.mul_le_mul_left Kc (Nat.pow_le_pow_left (by omega) Kc)
  set K := (Kc + K₀ * 3 ^ K₀ + 2) * 3 ^ (Kc + 1) + 12
  have hk5 : 5 ≤ K := by omega
  have hkKc : Kc ≤ K := by
    have h1p : 1 ≤ 3 ^ (Kc + 1) := Nat.one_le_pow _ _ (by omega)
    have hkc : Kc ≤ Kc * 3 ^ (Kc + 1) := Nat.le_mul_of_pos_right Kc h1p
    dsimp only [K]
    nlinarith
  have hp5 : N ^ 5 ≤ N ^ K := Nat.pow_le_pow_right hN1 hk5
  have hpKc : N ^ Kc ≤ N ^ K := Nat.pow_le_pow_right hN1 hkKc
  have hcost_pure : (pure (if 1 < (graphComponents (orbitalGraphFromPairOrbit n orb)).length ∧
      (graphComponents (orbitalGraphFromPairOrbit n orb)).length < n then
      some (graphComponents (orbitalGraphFromPairOrbit n orb)) else none) : GProg _).cost O = 0 := by
    simp
  simp only [run_graphComponentsP]
  have hsum : (stepsLinP ((reds.length + 1) * (n * n + 1) + 1)).cost O +
      ((orbitP pairGens (finProdFinEquiv (x₀, y))).cost O +
      ((stepsLinP (orb.length + n * n + 1)).cost O +
      ((graphComponentsP (orbitalGraphFromPairOrbit n orb)).cost O +
      (pure (if (decide (1 < (graphComponents (orbitalGraphFromPairOrbit n orb)).length) &&
          decide ((graphComponents (orbitalGraphFromPairOrbit n orb)).length < n)) = true then
        some (graphComponents (orbitalGraphFromPairOrbit n orb)) else none) : GProg _).cost O))) ≤
      N ^ 5 * (K₀ * 3 ^ K₀) + (N ^ 5 * (K₀ * 3 ^ K₀) + (N ^ 5 * (K₀ * 3 ^ K₀) + (Kc * N ^ Kc + 0))) := by
    refine Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 ?_)))
    simp
  calc _ ≤ N ^ 5 * (K₀ * 3 ^ K₀) + (N ^ 5 * (K₀ * 3 ^ K₀) +
          (N ^ 5 * (K₀ * 3 ^ K₀) + (Kc * N ^ Kc + 0))) := hsum
    _ ≤ N ^ K * (K₀ * 3 ^ K₀) + N ^ K * (K₀ * 3 ^ K₀) +
        N ^ K * (K₀ * 3 ^ K₀) + Kc * N ^ K := by
        have ha := Nat.mul_le_mul_right (K₀ * 3 ^ K₀) hp5
        have hb := Nat.mul_le_mul_left Kc hpKc
        omega
    _ = (3 * (K₀ * 3 ^ K₀) + Kc) * N ^ K := by ring
    _ ≤ K * N ^ K := by
        refine Nat.mul_le_mul_right _ ?_
        have h3p : 3 ≤ 3 ^ (Kc + 1) := by
          calc 3 = 3 ^ 1 := by ring
            _ ≤ 3 ^ (Kc + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp only [K]
        nlinarith

theorem findBlockSystemP_sound (O : GOracle) {n : ℕ} {gens : List (Perm (Fin n))}
    {B : List (List (Fin n))} (hres : (findBlockSystemP n gens).run O = some B) :
    1 < B.length ∧ B.length < n ∧ IsBlockSystemOf B gens := by
  unfold findBlockSystemP at hres
  split_ifs at hres with hn
  · cases hres
  · simp only [Prog.run_bind, run_simsReduceP, run_orbitP] at hres
    set x₀ : Fin n := ⟨0, by omega⟩
    set reds := tableGens (sims [] gens)
    have hreds : genGroup reds = genGroup gens := by
      simpa [run_simsReduceP] using (simsReduceP_spec O gens).1
    split_ifs at hres with horb
    · cases hres
    · set ys := (List.finRange n).filter fun y => decide (y ≠ x₀)
      have hfold : ∀ (l : List (Fin n)) (init : Option (List (List (Fin n)))) (B : List (List (Fin n))),
          (∀ B₀, init = some B₀ → 1 < B₀.length ∧ B₀.length < n ∧ IsBlockSystemOf B₀ reds) →
          (l.foldlM (fun acc y => match acc with
            | some _ => pure acc
            | none => checkOrbitalBlockP n reds x₀ y) init).run O = some B →
          1 < B.length ∧ B.length < n ∧ IsBlockSystemOf B reds := by
        intro l
        induction l with
        | nil =>
          intro init B hinit hrun
          simp only [List.foldlM_nil, Prog.run_pure'] at hrun
          exact hinit B hrun
        | cons y l ih =>
          intro init B hinit hrun
          simp only [List.foldlM_cons, Prog.run_bind] at hrun
          cases init with
          | some B₀ =>
            simp only [Prog.run_pure'] at hrun
            exact ih (some B₀) B (fun B' h => by injection h with h'; subst h'; exact hinit B₀ rfl) hrun
          | none =>
            refine ih ((checkOrbitalBlockP n reds x₀ y).run O) B (fun B' h => ?_) hrun
            exact checkOrbitalBlockP_sound O h
      have hB_reds := hfold ys none B (fun _ h => by cases h) hres
      refine ⟨hB_reds.1, hB_reds.2.1, hB_reds.2.2.1, hB_reds.2.2.2.1, fun g hg i => ?_⟩
      exact isBlockSystemOf_genGroup hB_reds.2.2 g (hreds ▸ mem_genGroup_of_mem hg) i

theorem findBlockSystemP_nodup (O : GOracle) {n : ℕ} {gens : List (Perm (Fin n))}
    {B : List (List (Fin n))} (hres : (findBlockSystemP n gens).run O = some B) :
    ∀ b ∈ B, b.Nodup := by
  unfold findBlockSystemP at hres
  split_ifs at hres with hn
  · cases hres
  · simp only [Prog.run_bind, run_simsReduceP, run_orbitP] at hres
    set x₀ : Fin n := ⟨0, by omega⟩
    set reds := tableGens (sims [] gens)
    split_ifs at hres with horb
    · cases hres
    · set ys := (List.finRange n).filter fun y => decide (y ≠ x₀)
      have hfold : ∀ (l : List (Fin n)) (init : Option (List (List (Fin n)))),
          (∀ B₀, init = some B₀ → ∀ b ∈ B₀, b.Nodup) →
          (l.foldlM (fun acc y => match acc with
            | some _ => pure acc
            | none => checkOrbitalBlockP n reds x₀ y) init).run O = some B →
          ∀ b ∈ B, b.Nodup := by
        intro l
        induction l with
        | nil =>
          intro init hinit hrun
          simp only [List.foldlM_nil, Prog.run_pure'] at hrun
          exact hinit B hrun
        | cons y l ih =>
          intro init hinit hrun
          simp only [List.foldlM_cons, Prog.run_bind] at hrun
          cases init with
          | some B₀ =>
            simp only [Prog.run_pure'] at hrun
            exact ih (some B₀) (fun B' h => by injection h with h'; subst h'; exact hinit B₀ rfl) hrun
          | none =>
            refine ih ((checkOrbitalBlockP n reds x₀ y).run O) (fun B' h => ?_) hrun
            rw [checkOrbitalBlockP_run] at h
            split_ifs at h
            · injection h with h'
              subst h'
              exact fun b hb => graphComponents_nodup
                (orbitalGraphFromPairOrbit n (orbit (reds.map (diagPairPerm n)) (finProdFinEquiv (x₀, y))))
                b hb
      exact hfold ys none (fun _ h => by cases h) hres

theorem sum_length_eq_of_isBlockSystemOf {n : ℕ} {B : List (List (Fin n))}
    {gens : List (Perm (Fin n))} (hB : IsBlockSystemOf B gens) (hnd : ∀ b ∈ B, b.Nodup) :
    (B.map List.length).sum = n := by
  have hpart := hB.2.1
  have hnd_flat : B.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨hnd, ?_⟩
    have hdisj : ∀ (i j : Fin B.length), i ≠ j → List.Disjoint B[i] B[j] := by
      intro i j hne x hxi hxj
      exact hne ((hpart x).unique hxi hxj)
    have aux : ∀ (l : List (List (Fin n))),
        (∀ (i j : Fin l.length), i ≠ j → List.Disjoint l[i] l[j]) → l.Pairwise List.Disjoint := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hl
        refine List.pairwise_cons.2 ⟨fun b hb => ?_, ih fun i j hne => ?_⟩
        · obtain ⟨j, _, rfl⟩ := List.mem_iff_get.1 hb
          exact hl ⟨0, by simp⟩ ⟨j.1 + 1, by simp⟩ (by simp [Fin.ext_iff])
        · exact hl ⟨i.1 + 1, by simp⟩ ⟨j.1 + 1, by simp⟩
            (by simp only [Fin.ext_iff, ne_eq, Nat.add_right_cancel_iff] at hne ⊢; exact hne)
    exact aux B hdisj
  have hmem_flat : ∀ x : Fin n, x ∈ B.flatten := fun x => by
    obtain ⟨i, hx, -⟩ := hpart x
    exact List.mem_flatten.2 ⟨B[i], List.getElem_mem _, hx⟩
  have hperm : B.flatten.Perm (List.finRange n) := by
    refine (List.perm_iff_count).2 fun x => ?_
    have hc1 : B.flatten.count x = 1 := List.count_eq_one_of_mem hnd_flat (hmem_flat x)
    have hc2 : (List.finRange n).count x = 1 := List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange x)
    omega
  rw [← List.length_flatten, hperm.length_eq, List.length_finRange]

theorem findBlockSystemP_complete (O : GOracle) {n : ℕ} {gens : List (Perm (Fin n))}
    (htrans : ∀ x y : Fin n, ∃ g ∈ genGroup gens, g x = y)
    {B₀ : List (List (Fin n))} (hB₀ : IsBlockSystemOf B₀ gens)
    (h1 : 1 < B₀.length) (hlt : B₀.length < n) :
    ∃ B, (findBlockSystemP n gens).run O = some B ∧
      1 < B.length ∧ B.length < n ∧ IsBlockSystemOf B gens := by
  have hn : ¬ n ≤ 1 := by omega
  set x₀ : Fin n := ⟨0, by omega⟩
  set reds := tableGens (sims [] gens)
  have hreds : genGroup reds = genGroup gens := by
    simpa [run_simsReduceP] using (simsReduceP_spec O gens).1
  have horb0_len : (orbit reds x₀).length = n := by
    have hv := oValid_orbit reds x₀
    have hc := orbit_closed reds x₀
    have hb := prefix_orbit reds x₀
    have hnd := nodup_orbit reds x₀
    have hsub : List.finRange n ⊆ orbKeys (orbit reds x₀) := by
      intro v _
      rw [mem_orbKeys_iff hv hc hb v, hreds]
      exact htrans x₀ v
    have hge : n ≤ (orbKeys (orbit reds x₀)).length := by
      have hc_le : (List.finRange n).toFinset.card ≤ (orbKeys (orbit reds x₀)).toFinset.card :=
        Finset.card_le_card fun v hv => List.mem_toFinset.2 (hsub (List.mem_toFinset.1 hv))
      rw [List.toFinset_card_of_nodup (List.nodup_finRange n), List.length_finRange] at hc_le
      exact hc_le.trans (List.toFinset_card_le _)
    have hle : (orbit reds x₀).length ≤ n := length_orbit_le reds x₀
    simp only [orbKeys, List.length_map] at hge
    omega
  obtain ⟨i₀, hx₀, -⟩ := hB₀.2.1 x₀
  have hex_y : ∃ y : Fin n, y ≠ x₀ ∧ y ∈ B₀[i₀] := by
    by_cases hgt : ∃ y ∈ B₀[i₀], y ≠ x₀
    · obtain ⟨y, hy, hne⟩ := hgt; exact ⟨y, hne, hy⟩
    · push Not at hgt
      have hsub_ge2 : ∃ j : Fin B₀.length, ∃ a b : Fin n, a ≠ b ∧ a ∈ B₀[j] ∧ b ∈ B₀[j] := by
        by_contra hle1
        push Not at hle1
        let f : Fin n → Fin B₀.length := fun x => Classical.choose (hB₀.2.1 x).exists
        have hinj : Function.Injective f := by
          intro x₁ x₂ heq
          have hx₁ := Classical.choose_spec (hB₀.2.1 x₁).exists
          have hx₂ := Classical.choose_spec (hB₀.2.1 x₂).exists
          have heq' : Classical.choose (hB₀.2.1 x₁).exists = Classical.choose (hB₀.2.1 x₂).exists := heq
          rw [← heq'] at hx₂
          by_contra hne
          exact hle1 (f x₁) x₁ x₂ hne hx₁ hx₂
        have hcard := Fintype.card_le_of_injective f hinj
        simp at hcard
        omega
      obtain ⟨j, a, b, hab, ha, hb⟩ := hsub_ge2
      obtain ⟨g, hg, hga⟩ := htrans a x₀
      have hB₀_grp := isBlockSystemOf_genGroup hB₀
      obtain ⟨k', hk'⟩ := hB₀_grp g hg j
      have hga_mem : x₀ ∈ B₀[k'] := hga ▸ hk' a ha
      have hk'_eq : k' = i₀ := ((hB₀.2.1 x₀).unique hga_mem hx₀)
      have hgb_mem : g b ∈ B₀[i₀] := hk'_eq ▸ hk' b hb
      have hgb_ne : g b ≠ x₀ := by
        intro h
        exact hab (g.injective (h.trans hga.symm).symm)
      exact absurd (hgt (g b) hgb_mem) hgb_ne
  obtain ⟨y₀, hy₀_ne, hy₀_mem⟩ := hex_y
  have hB₀_reds : IsBlockSystemOf B₀ reds := by
    refine ⟨hB₀.1, hB₀.2.1, fun r hr i => ?_⟩
    exact isBlockSystemOf_genGroup hB₀ r (hreds ▸ mem_genGroup_of_mem hr) i
  obtain ⟨By, hBy_run, hBy_1, hBy_lt, hBy_blk⟩ :=
    checkOrbitalBlockP_complete O hB₀_reds h1 hlt hy₀_ne.symm hx₀ hy₀_mem
  set ys := (List.finRange n).filter fun y => decide (y ≠ x₀)
  have hy₀_ys : y₀ ∈ ys := by simp [ys, hy₀_ne]
  have hfold_some : ∀ (l : List (Fin n)) (init : Option (List (List (Fin n)))),
      (init.isSome ∨ ∃ y ∈ l, ((checkOrbitalBlockP n reds x₀ y).run O).isSome) →
      ((l.foldlM (fun acc y => match acc with
        | some _ => pure acc
        | none => checkOrbitalBlockP n reds x₀ y) init).run O).isSome := by
    intro l
    induction l with
    | nil =>
      rintro init (hinit | ⟨y, hy, _⟩)
      · simpa using hinit
      · cases hy
    | cons y l ih =>
      intro init hcond
      simp only [List.foldlM_cons, Prog.run_bind]
      cases init with
      | some B₀ =>
        simp only [Prog.run_pure']
        exact ih (some B₀) (Or.inl rfl)
      | none =>
        rcases hcond with hinit | ⟨y', hy', hy'_some⟩
        · cases hinit
        · rcases List.mem_cons.1 hy' with rfl | hy'l
          · exact ih ((checkOrbitalBlockP n reds x₀ y').run O) (Or.inl hy'_some)
          · exact ih ((checkOrbitalBlockP n reds x₀ y).run O) (Or.inr ⟨y', hy'l, hy'_some⟩)
  have hres_some : ((findBlockSystemP n gens).run O).isSome := by
    unfold findBlockSystemP
    have horb0_lt : ¬ (orbit reds x₀).length < n := by omega
    simp only [hn, ↓reduceDIte, Prog.run_bind, run_simsReduceP, run_orbitP]
    change ((if (orbit reds x₀).length < n then pure none else
      ys.foldlM (fun acc y => match acc with
        | some _ => pure acc
        | none => checkOrbitalBlockP n reds x₀ y) none).run O).isSome = true
    simp only [horb0_lt, ↓reduceIte]
    exact hfold_some ys none (Or.inr ⟨y₀, hy₀_ys, by simp [hBy_run]⟩)
  cases hfin : (findBlockSystemP n gens).run O with
  | none => simp [hfin] at hres_some
  | some B =>
    have hs := findBlockSystemP_sound O hfin
    exact ⟨B, rfl, hs⟩

theorem cost_findBlockSystemP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (gens : List (Perm (Fin n))),
      (findBlockSystemP n gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  obtain ⟨Kc, hKc⟩ := cost_checkOrbitalBlockP hO
  refine ⟨Ks + Kc * 2 ^ Kc + K₀ * 3 ^ K₀ + 4, fun n gens => ?_⟩
  unfold findBlockSystemP
  split_ifs with hn
  · simp
  · simp only [Prog.cost_bind, run_simsReduceP, run_orbitP]
    set reds := tableGens (sims [] gens)
    have hreds_len : reds.length ≤ n * n := by
      simpa [run_simsReduceP] using (simsReduceP_spec O gens).2
    have h1 : (simsReduceP gens).cost O ≤ Ks * (n + gens.length + 2) ^ Ks := hKs n gens
    have h2 : (orbitP reds (⟨0, by omega⟩ : Fin n)).cost O ≤ (n ^ 4) * (K₀ * 3 ^ K₀) := by
      refine (cost_orbitP_le O reds _).trans ?_
      have hmul : n * (n * reds.length) ≤ n ^ 4 := by
        calc n * (n * reds.length) ≤ n * (n * (n * n)) := by gcongr
          _ = n ^ 4 := by ring
      calc n * (n * reds.length * O.cost (.prim .step))
          = (n * (n * reds.length)) * O.cost (.prim .step) := by ring
        _ ≤ n ^ 4 * (K₀ * 3 ^ K₀) := Nat.mul_le_mul hmul hstep
    set N := n + gens.length + 2
    have hN1 : 1 ≤ N := by omega
    have hN_reds : n + reds.length + 2 ≤ N ^ 2 := by
      have hnN : n + 2 ≤ N := by omega
      nlinarith
    have h3 : ((if (orbit reds (⟨0, by omega⟩ : Fin n)).length < n then
        (pure none : GProg (Option (List (List (Fin n)))))
        else ((List.finRange n).filter fun y => decide (y ≠ (⟨0, by omega⟩ : Fin n))).foldlM
          (fun acc y => match acc with
            | some _ => pure acc
            | none => checkOrbitalBlockP n reds (⟨0, by omega⟩ : Fin n) y) none)).cost O ≤
        n * (Kc * (N ^ 2) ^ Kc) := by
      split_ifs
      · simp
      · set ys := (List.finRange n).filter fun y => decide (y ≠ (⟨0, by omega⟩ : Fin n))
        have hys_len : ys.length ≤ n := by
          exact (List.length_filter_le _ _).trans (by simp)
        have hstep_y : ∀ (acc : Option (List (List (Fin n)))) (y : Fin n), y ∈ ys →
            (match acc with
              | some _ => pure acc
              | none => checkOrbitalBlockP n reds (⟨0, by omega⟩ : Fin n) y).cost O ≤
              Kc * (N ^ 2) ^ Kc := by
          intro acc y _
          cases acc with
          | some _ => simp
          | none =>
            exact (hKc n reds (⟨0, by omega⟩ : Fin n) y).trans
              (Nat.mul_le_mul_left Kc (Nat.pow_le_pow_left hN_reds Kc))
        have hfold : (ys.foldlM (fun acc (y : Fin n) => match acc with
            | some _ => pure acc
            | none => checkOrbitalBlockP n reds (⟨0, by omega⟩ : Fin n) y) none).cost O ≤
            ys.length * (Kc * (N ^ 2) ^ Kc) :=
          Prog.cost_foldlM_le O _ ys none hstep_y
        exact hfold.trans (Nat.mul_le_mul_right _ hys_len)
    have hpow_reds : (N ^ 2) ^ Kc = N ^ (2 * Kc) := (pow_mul N 2 Kc).symm
    set K := Ks + Kc * 2 ^ Kc + K₀ * 3 ^ K₀ + 4
    have hKs_le : Ks ≤ K := by omega
    have h4_le : 4 ≤ K := by omega
    have h2Kc_le : 2 * Kc + 1 ≤ K := by
      have : 2 * Kc ≤ Kc * 2 ^ Kc := by
        cases Kc with
        | zero => simp
        | succ k =>
          have : 2 ≤ 2 ^ (k + 1) := by
            calc 2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
      omega
    calc _ ≤ Ks * N ^ Ks + (n ^ 4 * (K₀ * 3 ^ K₀) + n * (Kc * (N ^ 2) ^ Kc)) := by gcongr
      _ ≤ Ks * N ^ K + (N ^ 4 * (K₀ * 3 ^ K₀) + N * (Kc * N ^ (2 * Kc))) := by
          have h1' := Nat.mul_le_mul_left Ks (Nat.pow_le_pow_right hN1 hKs_le)
          have h2' : n ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left (by omega) 4
          have h3' : n ≤ N := by omega
          rw [hpow_reds]
          gcongr
      _ ≤ Ks * N ^ K + ((K₀ * 3 ^ K₀) * N ^ K + Kc * N ^ K) := by
          have ha : N ^ 4 * (K₀ * 3 ^ K₀) ≤ (K₀ * 3 ^ K₀) * N ^ K := by
            rw [mul_comm (N ^ 4)]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 h4_le)
          have hb : N * (Kc * N ^ (2 * Kc)) ≤ Kc * N ^ K := by
            calc N * (Kc * N ^ (2 * Kc)) = Kc * N ^ (2 * Kc + 1) := by ring
              _ ≤ Kc * N ^ K := Nat.mul_le_mul_left Kc (Nat.pow_le_pow_right hN1 h2Kc_le)
          exact Nat.add_le_add_left (Nat.add_le_add ha hb) _
      _ = (Ks + K₀ * 3 ^ K₀ + Kc) * N ^ K := by ring
      _ ≤ K * N ^ K := by
          have : Kc ≤ Kc * 2 ^ Kc := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
          exact Nat.mul_le_mul_right _ (by omega)

end SpecsAndCosts

end GaloisGroups.E2E.Primitive
