import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetupBase

/-!
# Giant-Core Tree (`GiantCoreTree`)

Implements `BlockTree`, `BlockTree.potential`, `IsPStar`, `intPolyToNF`, `giantCoreTreeAuxP`,
and `giantCoreTreeP` (`_spec`, `cost_giantCoreTreeP`): recursive Atkinson block refinement with
`giantRelTestP` on primitive quotients, tree size `< 9 r^3`, and polynomial running time.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section GiantCoreTree

/-- Rooted block refinement tree (`O2_GiantCoreTree.md` §2.1). Leaves carry point labels
`idx : ℕ`; internal nodes carry `giant : Bool` and child subtrees. -/
inductive BlockTree : Type
  | leaf (idx : ℕ) : BlockTree
  | node (giant : Bool) (children : List BlockTree) : BlockTree
  deriving Repr

/-- Collect all leaf indices of a `BlockTree` in pre-order. -/
def BlockTree.leaves : BlockTree → List ℕ
  | .leaf idx => [idx]
  | .node _ cs => (cs.map BlockTree.leaves).flatten

/-- Total number of nodes (leaves + internal nodes) of a `BlockTree`. -/
def BlockTree.size : BlockTree → ℕ
  | .leaf _ => 1
  | .node _ cs => 1 + (cs.map BlockTree.size).sum

/-- Number of giant internal nodes in a `BlockTree`. -/
def BlockTree.giantCount : BlockTree → ℕ
  | .leaf _ => 0
  | .node g cs => (if g then 1 else 0) + (cs.map BlockTree.giantCount).sum

/-- Sum of local branching factors bounded by the `P^*` potential (`Φ ≤ 8^{r-1}` when every
block quotient is in `P^*`). -/
def BlockTree.potential : BlockTree → ℕ
  | .leaf _ => 1
  | .node true cs => max 1 (cs.map BlockTree.potential).sum
  | .node false cs => 8 * max 1 (cs.map BlockTree.potential).sum

/-- Class `P^*` (`O2_GiantCoreTree.md` §1): every nontrivial quotient of `H ≤ Perm (Fin r)` on a
block system `B` has solvable quotient index `[Q : Q^∞] ≤ 8 ^ (B.length - 1)`. -/
def IsPStar {r : ℕ} (H : Subgroup (Perm (Fin r))) : Prop :=
  ∀ (B : List (List (Fin r))) (hB : IsBlockSystemSubgroup B H),
    let Q := (⊤ : Subgroup H).map (induceOnBlocksHom B H hB)
    (⨅ m : ℕ, Subgroup.derivedSeries Q m).index ≤ 8 ^ (B.length - 1)

/-- Induced `NFPoly` over `ℚ` (`towerRatNF`) for an integer polynomial `f : ℤ[X]`. -/
def intPolyToNF (f : ℤ[X]) : NFPoly :=
  (List.range (f.natDegree + 1)).map fun k => [(f.coeff k : ℚ)]

/-- Recursive Atkinson block-system decomposition with `giantRelTestP` on primitive quotients.
At each nontrivial block system `B`, collapses `gens` onto `B` via `induceOnBlocks` and recurses
with strictly smaller degree `B.length < n`. -/
def giantCoreTreeAuxP (stage : RootStageProg) (nf : NFSubProg) (f : ℤ[X])
    (a : List (ℚ × ℚ)) (n : ℕ) :
    ℕ → List (Perm (Fin n)) → List ℕ → GProg BlockTree
  | 0, _, pts => do
    stepsLinP (pts.length + 1)
    pure (.node false (pts.map BlockTree.leaf))
  | fuel + 1, gens, pts => do
    if h0 : n ≤ 1 then
      stepsLinP (pts.length + 1)
      pure (.node false (pts.map BlockTree.leaf))
    else
      let ob ← findBlockSystemP n gens
      match ob with
      | some B =>
        stepsLinP ((gens.length + 1) * (B.length * B.length + n + 1) + pts.length + 1)
        let qGens := gens.map (induceOnBlocks B)
        let topTree ← giantCoreTreeAuxP stage nf f a B.length fuel qGens (List.range B.length)
        let subTrees := B.map fun blk =>
          .node false (blk.map fun x => .leaf (pts.getD x.1 x.1))
        pure (.node false (topTree :: subTrees))
      | none =>
        if h5 : 5 ≤ n ∧ n = f.natDegree then
          stepsLinP (f.natDegree + polySize f + pts.length + 1)
          let isG ← giantRelTestP stage towerRatNF (intPolyToNF f)
          pure (.node isG (pts.map BlockTree.leaf))
        else
          let orb0 ← orbitP gens ⟨0, by omega⟩
          stepsLinP (orb0.length + pts.length + n + 1)
          pure (.node false (pts.map BlockTree.leaf))

/-- Entry point for `giantCoreTreeP`: computes the Giant-Core Tree for `(f, a)` and permutation
group `⟨H_gens⟩ ≤ S_r` with bounded fuel `9 * r ^ 3 + 1` (`O2_GiantCoreTree.md` Thm 2.4). -/
def giantCoreTreeP (stage : RootStageProg) (nf : NFSubProg) (f : ℤ[X])
    (a : List (ℚ × ℚ)) (r : ℕ) (H_gens : List (Perm (Fin r))) : GProg BlockTree :=
  giantCoreTreeAuxP stage nf f a r (9 * r ^ 3 + 1) H_gens (List.range r)

end GiantCoreTree

section ComputabilityChecks

#assert_computable GaloisGroups.E2E.Primitive.giantCoreTreeAuxP
#assert_computable GaloisGroups.E2E.Primitive.giantCoreTreeP

end ComputabilityChecks

section SpecsAndCosts

theorem blockTree_size_pos (T : BlockTree) : 1 ≤ T.size := by
  cases T with
  | leaf _ => simp [BlockTree.size]
  | node _ cs => simp [BlockTree.size]

theorem blockTree_potential_pos (T : BlockTree) : 1 ≤ T.potential := by
  cases T with
  | leaf _ => simp [BlockTree.potential]
  | node g cs =>
    cases g
    · simp only [BlockTree.potential]
      have h1 : 1 ≤ max 1 (cs.map BlockTree.potential).sum := le_max_left 1 _
      omega
    · simp only [BlockTree.potential]
      exact le_max_left 1 _

private lemma sum_map_size_leaf {α : Type*} (l : List α) (g : α → ℕ) :
    ((l.map fun x => BlockTree.leaf (g x)).map BlockTree.size).sum = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, BlockTree.size, ih]
    omega

theorem blockTree_size_giantCoreTreeAuxP_le (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ∀ (fuel n : ℕ) (gens : List (Perm (Fin n))) (pts : List ℕ),
      ((giantCoreTreeAuxP stage nf f a n fuel gens pts).run O).size ≤
        (fuel + 1) * (3 * n + 3) + pts.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro n gens pts
    simp only [giantCoreTreeAuxP, Prog.run_bind, Prog.run_pure', BlockTree.size]
    have hmap : ((pts.map BlockTree.leaf).map BlockTree.size).sum = pts.length := by
      simpa using sum_map_size_leaf pts id
    rw [hmap]
    have hmul : 1 ≤ (0 + 1) * (3 * n + 3) := by omega
    omega
  | succ k ih =>
    intro n gens pts
    dsimp only [giantCoreTreeAuxP]
    by_cases h0 : n ≤ 1
    · rw [dite_eq_left_of_eq_true (eq_true h0)]
      simp only [Prog.run_bind, Prog.run_pure', BlockTree.size]
      have hmap : ((pts.map BlockTree.leaf).map BlockTree.size).sum = pts.length := by
        simpa using sum_map_size_leaf pts id
      rw [hmap]
      have hmul : 1 ≤ (k + 1 + 1) * (3 * n + 3) := Nat.mul_pos (by omega) (by omega)
      omega
    · rw [dite_eq_right_of_eq_false (eq_false h0), Prog.run_bind]
      cases hob : (findBlockSystemP n gens).run O with
      | some B =>
        have hsound := findBlockSystemP_sound O hob
        have hnd := findBlockSystemP_nodup O hob
        have hBn : B.length < n := hsound.2.1
        have hB_sum : (B.map List.length).sum = n :=
          sum_length_eq_of_isBlockSystemOf hsound.2.2 hnd
        set qGens := gens.map (induceOnBlocks B)
        set topTree := (giantCoreTreeAuxP stage nf f a B.length k qGens (List.range B.length)).run O
        set subTrees := B.map fun blk => BlockTree.node false (blk.map fun x => .leaf (pts.getD x.1 x.1))
        have hrec := ih B.length qGens (List.range B.length)
        simp only [List.length_range] at hrec
        have hsub_sum : (subTrees.map BlockTree.size).sum = B.length + n := by
          have hsub_eq : subTrees.map BlockTree.size = B.map fun blk => 1 + blk.length := by
            simp only [subTrees, List.map_map]
            congr 1; funext blk
            simp only [Function.comp_def, BlockTree.size]
            rw [sum_map_size_leaf blk (fun x => pts.getD x.1 x.1)]
          rw [hsub_eq]
          have hsum_add : ∀ (l : List (List (Fin n))),
              (l.map fun blk => 1 + blk.length).sum = l.length + (l.map List.length).sum := by
            intro l
            induction l with | nil => simp | cons _ _ ihl => simp only [List.map_cons, List.sum_cons, List.length_cons, ihl]; omega
          rw [hsum_add B, hB_sum]
        have hres_size : (BlockTree.node false (topTree :: subTrees)).size =
            1 + topTree.size + (B.length + n) := by
          simp only [BlockTree.size, List.map_cons, List.sum_cons, hsub_sum]
          omega
        simp only [Prog.run_bind, Prog.run_pure']
        change (BlockTree.node false (topTree :: subTrees)).size ≤ _
        rw [hres_size]
        have hB3 : 3 * B.length + 3 ≤ 3 * n + 3 := by omega
        have hstep_b : 1 + B.length + (B.length + n) ≤ 3 * n + 3 := by omega
        have hrec' : 1 + topTree.size + (B.length + n) ≤
            1 + ((k + 1) * (3 * B.length + 3) + B.length) + (B.length + n) :=
          Nat.add_le_add_right (Nat.add_le_add_left hrec 1) (B.length + n)
        have hmul3 : (k + 1) * (3 * B.length + 3) ≤ (k + 1) * (3 * n + 3) :=
          Nat.mul_le_mul_left (k + 1) hB3
        calc 1 + topTree.size + (B.length + n)
            ≤ 1 + ((k + 1) * (3 * B.length + 3) + B.length) + (B.length + n) := hrec'
          _ ≤ (k + 1) * (3 * n + 3) + (1 + B.length + (B.length + n)) := by omega
          _ ≤ (k + 1) * (3 * n + 3) + (3 * n + 3) := Nat.add_le_add_left hstep_b _
          _ = (k + 1 + 1) * (3 * n + 3) := by ring
          _ ≤ (k + 1 + 1) * (3 * n + 3) + pts.length := Nat.le_add_right _ _
      | none =>
        dsimp only
        by_cases h5 : 5 ≤ n ∧ n = f.natDegree
        · rw [dite_eq_left_of_eq_true (eq_true h5)]
          simp only [Prog.run_bind, Prog.run_pure', BlockTree.size]
          have hmap : ((pts.map BlockTree.leaf).map BlockTree.size).sum = pts.length := by
            simpa using sum_map_size_leaf pts id
          rw [hmap]
          have hmul : 1 ≤ (k + 1 + 1) * (3 * n + 3) := Nat.mul_pos (by omega) (by omega)
          omega
        · rw [dite_eq_right_of_eq_false (eq_false h5)]
          simp only [Prog.run_bind, Prog.run_pure', BlockTree.size]
          have hmap : ((pts.map BlockTree.leaf).map BlockTree.size).sum = pts.length := by
            simpa using sum_map_size_leaf pts id
          rw [hmap]
          have hmul : 1 ≤ (k + 1 + 1) * (3 * n + 3) := Nat.mul_pos (by omega) (by omega)
          omega

theorem giantCoreTreeP_spec (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (r : ℕ) (H_gens : List (Perm (Fin r))) :
    let T := (giantCoreTreeP stage nf f a r H_gens).run O
    1 ≤ T.size ∧
    1 ≤ T.potential ∧
    T.size ≤ (9 * r ^ 3 + 2) * (3 * r + 3) + r ∧
    (∀ cs, T = BlockTree.node true cs →
      5 ≤ r ∧ r = f.natDegree ∧ (giantRelTestP stage NFData.rat (intPolyToNF f)).run O = true) := by
  intro T
  refine ⟨blockTree_size_pos T, blockTree_potential_pos T, ?_, ?_⟩
  · simpa [T, giantCoreTreeP, List.length_range] using
      blockTree_size_giantCoreTreeAuxP_le O stage nf f a (9 * r ^ 3 + 1) r H_gens (List.range r)
  · intro cs hnode
    dsimp only [T, giantCoreTreeP, giantCoreTreeAuxP] at hnode
    by_cases h0 : r ≤ 1
    · rw [dite_eq_left_of_eq_true (eq_true h0)] at hnode
      simp only [Prog.run_bind, Prog.run_pure', BlockTree.node.injEq] at hnode
      exact absurd hnode.1 (by decide)
    · rw [dite_eq_right_of_eq_false (eq_false h0), Prog.run_bind] at hnode
      cases hob : (findBlockSystemP r H_gens).run O with
      | some B =>
        rw [hob] at hnode
        simp only [Prog.run_bind, Prog.run_pure', BlockTree.node.injEq] at hnode
        exact absurd hnode.1 (by decide)
      | none =>
        rw [hob] at hnode
        dsimp only at hnode
        by_cases h5 : 5 ≤ r ∧ r = f.natDegree
        · rw [dite_eq_left_of_eq_true (eq_true h5)] at hnode
          simp only [Prog.run_bind, Prog.run_pure', BlockTree.node.injEq, towerRatNF_eq] at hnode
          exact ⟨h5.1, h5.2, hnode.1⟩
        · rw [dite_eq_right_of_eq_false (eq_false h5)] at hnode
          simp only [Prog.run_bind, Prog.run_pure', BlockTree.node.injEq] at hnode
          exact absurd hnode.1 (by decide)

private lemma intPolyToNF_size_le (f : ℤ[X]) :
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

private theorem giantCoreTreeAuxP_cost_le {stage : RootStageProg} {O : GOracle} {Kb Kg C : ℕ}
    (hstepC : O.cost (.prim .step) ≤ C) (hC2 : 2 ≤ C)
    (hKb : ∀ n gens, (findBlockSystemP n gens).cost O ≤ Kb * (n + gens.length + 2) ^ Kb)
    (hKg : ∀ K g, (giantRelTestP stage K g).cost O ≤
      Kg * (g.length ^ 6 * K.μ.natDegree + K.size + g.size + 2) ^ Kg)
    (hKbC : Kb ≤ C) (hKgC : Kg ≤ C)
    (nf : NFSubProg) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    ∀ (fuel n : ℕ) (gens : List (Perm (Fin n))) (pts : List ℕ),
      pts.length ≤ n + gens.length →
      (giantCoreTreeAuxP stage nf f a n fuel gens pts).cost O ≤
        (fuel + 1) * (12 * C * 10 ^ C * (n + f.natDegree + polySize f + gens.length + 2) ^ (6 * C + 8)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n gens pts hpts
    simp only [giantCoreTreeAuxP, Prog.cost_bind, Prog.cost_pure', add_zero]
    refine (cost_stepsLinP_le O _).trans ?_
    set N := n + f.natDegree + polySize f + gens.length + 2
    have hN1 : 1 ≤ N := by omega
    have h1 : pts.length + 1 ≤ N := by omega
    have hNpow : N ≤ N ^ (6 * C + 8) := Nat.le_self_pow (by omega) N
    have h10c : 1 ≤ 10 ^ C := Nat.one_le_pow _ _ (by omega)
    have h12c : C ≤ 12 * C * 10 ^ C := by
      calc C ≤ C * 10 ^ C := Nat.le_mul_of_pos_right C h10c
        _ ≤ 12 * (C * 10 ^ C) := Nat.le_mul_of_pos_left _ (by omega)
        _ = 12 * C * 10 ^ C := by ring
    calc (pts.length + 1) * O.cost (.prim .step) ≤ N * C := Nat.mul_le_mul h1 hstepC
      _ = C * N := Nat.mul_comm N C
      _ ≤ 12 * C * 10 ^ C * N ^ (6 * C + 8) := Nat.mul_le_mul h12c hNpow
      _ = (0 + 1) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) := (Nat.one_mul _).symm
  | succ k ih =>
    intro n gens pts hpts
    set N := n + f.natDegree + polySize f + gens.length + 2
    have hN1 : 1 ≤ N := by omega
    dsimp only [giantCoreTreeAuxP]
    by_cases h0 : n ≤ 1
    · rw [dite_eq_left_of_eq_true (eq_true h0)]
      simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      refine (cost_stepsLinP_le O _).trans ?_
      have h1 : pts.length + 1 ≤ N := by omega
      have hNpow : N ≤ N ^ (6 * C + 8) := Nat.le_self_pow (by omega) N
      have h10c : 1 ≤ 10 ^ C := Nat.one_le_pow _ _ (by omega)
      have h12c : C ≤ 12 * C * 10 ^ C := by
        calc C ≤ C * 10 ^ C := Nat.le_mul_of_pos_right C h10c
          _ ≤ 12 * (C * 10 ^ C) := Nat.le_mul_of_pos_left _ (by omega)
          _ = 12 * C * 10 ^ C := by ring
      calc (pts.length + 1) * O.cost (.prim .step) ≤ N * C := Nat.mul_le_mul h1 hstepC
        _ = C * N := Nat.mul_comm N C
        _ ≤ 12 * C * 10 ^ C * N ^ (6 * C + 8) := Nat.mul_le_mul h12c hNpow
        _ ≤ (k + 1 + 1) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) := Nat.le_mul_of_pos_left _ (by omega)
    · rw [dite_eq_right_of_eq_false (eq_false h0), Prog.cost_bind]
      have hfb : (findBlockSystemP n gens).cost O ≤ C * N ^ C :=
        (hKb n gens).trans (Nat.mul_le_mul hKbC ((Nat.pow_le_pow_left (by omega) Kb).trans
          (Nat.pow_le_pow_right hN1 hKbC)))
      cases hob : (findBlockSystemP n gens).run O with
      | some B =>
        have hsound := findBlockSystemP_sound O hob
        have hB_lt : B.length < n := hsound.2.1
        set qGens := gens.map (induceOnBlocks B)
        have hq_len : qGens.length = gens.length := List.length_map _
        have hN_rec : B.length + f.natDegree + polySize f + qGens.length + 2 ≤ N := by
          rw [hq_len]; omega
        have hrec := (ih B.length qGens (List.range B.length) (by simp)).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_rec (6 * C + 8))))
        have hs1 : (stepsLinP ((gens.length + 1) * (B.length * B.length + n + 1) + pts.length + 1)).cost O ≤
            3 * C * N ^ 3 := by
          refine (cost_stepsLinP_le O _).trans ?_
          have ha : gens.length + 1 ≤ N := by omega
          have hb : B.length * B.length + n + 1 ≤ 2 * N ^ 2 := by
            have hBN : B.length ≤ N := by omega
            have hsq : B.length * B.length ≤ N ^ 2 := (Nat.mul_le_mul hBN hBN).trans_eq (sq N).symm
            have hN_2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
            omega
          have hc : pts.length + 1 ≤ N ^ 3 :=
            (by omega : pts.length + 1 ≤ N).trans (Nat.le_self_pow (by omega) N)
          have hmul : (gens.length + 1) * (B.length * B.length + n + 1) + pts.length + 1 ≤ 3 * N ^ 3 := by
            rw [Nat.add_assoc _ pts.length 1]
            calc (gens.length + 1) * (B.length * B.length + n + 1) + (pts.length + 1)
                ≤ N * (2 * N ^ 2) + N ^ 3 := Nat.add_le_add (Nat.mul_le_mul ha hb) hc
              _ = 3 * N ^ 3 := by ring
          exact (Nat.mul_le_mul hmul hstepC).trans_eq (by ring)
        have hpC : N ^ C ≤ N ^ (6 * C + 8) := Nat.pow_le_pow_right hN1 (by omega)
        have hp3 : N ^ 3 ≤ N ^ (6 * C + 8) := Nat.pow_le_pow_right hN1 (by omega)
        have h10c : 1 ≤ 10 ^ C := Nat.one_le_pow _ _ (by omega)
        have h12_pos : C * N ^ (6 * C + 8) + 3 * C * N ^ (6 * C + 8) ≤ 12 * C * 10 ^ C * N ^ (6 * C + 8) := by
          generalize (N ^ (6 * C + 8)) = NK
          generalize (10 ^ C) = P10 at h10c ⊢
          have h412 : 4 * (C * NK) ≤ (12 * P10) * (C * NK) :=
            Nat.mul_le_mul_right _ (by have := Nat.le_mul_of_pos_right 12 h10c; omega)
          calc C * NK + 3 * C * NK = 4 * (C * NK) := by ring
            _ ≤ (12 * P10) * (C * NK) := h412
            _ = 12 * C * P10 * NK := by ring
        simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        have h1 : (findBlockSystemP n gens).cost O ≤ C * N ^ (6 * C + 8) :=
          hfb.trans (Nat.mul_le_mul_left C hpC)
        have h2 : (stepsLinP ((gens.length + 1) * (B.length * B.length + n + 1) + pts.length + 1)).cost O ≤
            3 * C * N ^ (6 * C + 8) := hs1.trans (Nat.mul_le_mul_left (3 * C) hp3)
        calc (findBlockSystemP n gens).cost O +
              ((stepsLinP ((gens.length + 1) * (B.length * B.length + n + 1) + pts.length + 1)).cost O +
                (giantCoreTreeAuxP stage nf f a B.length k qGens (List.range B.length)).cost O)
            ≤ C * N ^ (6 * C + 8) + (3 * C * N ^ (6 * C + 8) +
                (k + 1) * (12 * C * 10 ^ C * N ^ (6 * C + 8))) :=
                Nat.add_le_add h1 (Nat.add_le_add h2 hrec)
          _ = (C * N ^ (6 * C + 8) + 3 * C * N ^ (6 * C + 8)) +
                (k + 1) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) := (Nat.add_assoc _ _ _).symm
          _ ≤ 12 * C * 10 ^ C * N ^ (6 * C + 8) + (k + 1) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) :=
                Nat.add_le_add_right h12_pos _
          _ = (k + 1 + 1) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) := by
              generalize (N ^ (6 * C + 8)) = NK; generalize (10 ^ C) = P10; ring
      | none =>
        dsimp only
        by_cases h5 : 5 ≤ n ∧ n = f.natDegree
        · rw [dite_eq_left_of_eq_true (eq_true h5)]
          simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
          have hs1 : (stepsLinP (f.natDegree + polySize f + pts.length + 1)).cost O ≤ 2 * C * N := by
            refine (cost_stepsLinP_le O _).trans ?_
            have : f.natDegree + polySize f + pts.length + 1 ≤ 2 * N := by omega
            exact (Nat.mul_le_mul this hstepC).trans_eq (by ring)
          have hgr : (giantRelTestP stage towerRatNF (intPolyToNF f)).cost O ≤ C * 10 ^ C * N ^ (6 * C) := by
            have hrat_sz : towerRatNF.size ≤ 9 := by
              rw [towerRatNF_eq]
              simp only [NFData.size, NFData.rat, polySize, natDegree_X, Finset.sum_range_succ,
                Finset.sum_range_zero, coeff_X_zero, coeff_X_one, bitLen, Int.natAbs_zero,
                Int.natAbs_one, Nat.size_zero, Nat.size_one, approxSize, ratSize, Rat.num_zero,
                Rat.den_zero, zero_add]
              norm_num
            have hrat_deg : towerRatNF.μ.natDegree ≤ 6 := by
              rw [towerRatNF_eq]
              simp [NFData.rat]
            have hint := intPolyToNF_size_le f
            have hlen : (intPolyToNF f).length ≤ N := by
              simp only [intPolyToNF, List.length_map, List.length_range]; omega
            have hpow6 : (intPolyToNF f).length ^ 6 ≤ N ^ 6 := Nat.pow_le_pow_left hlen 6
            have h1N6 : 1 ≤ N ^ 6 := Nat.one_le_pow 6 N hN1
            have hNN6 : N ≤ N ^ 6 := Nat.le_self_pow (by omega) N
            have h2N6 : 64 ≤ N ^ 6 := by
              have h2N : 2 ≤ N := by omega
              exact Nat.pow_le_pow_left h2N 6
            have hsum_sz : (intPolyToNF f).length ^ 6 * towerRatNF.μ.natDegree +
                towerRatNF.size + (intPolyToNF f).size + 2 ≤ 10 * N ^ 6 := by
              have hterm1 : (intPolyToNF f).length ^ 6 * towerRatNF.μ.natDegree ≤ 6 * N ^ 6 :=
                (Nat.mul_le_mul hpow6 hrat_deg).trans_eq (Nat.mul_comm _ 6)
              have hterm2 : towerRatNF.size + (intPolyToNF f).size + 2 ≤ 4 * N ^ 6 := by
                have h3n : 3 * (f.natDegree + polySize f + 2) ≤ 3 * N := by omega
                omega
              omega
            have hg' := (hKg towerRatNF (intPolyToNF f)).trans (Nat.mul_le_mul hKgC
              ((Nat.pow_le_pow_left hsum_sz Kg).trans (Nat.pow_le_pow_right (by omega) hKgC)))
            rw [mul_pow, ← pow_mul] at hg'
            exact hg'.trans_eq (by rw [← Nat.mul_assoc, Nat.mul_comm 6 C])
          have hpN : N ≤ N ^ (6 * C + 8) := Nat.le_self_pow (by omega) N
          have hpC : N ^ C ≤ N ^ (6 * C + 8) := Nat.pow_le_pow_right hN1 (by omega)
          have hp6C : N ^ (6 * C) ≤ N ^ (6 * C + 8) := Nat.pow_le_pow_right hN1 (by omega)
          have h10c : 1 ≤ 10 ^ C := Nat.one_le_pow _ _ (by omega)
          have hsum_b : C * N ^ (6 * C + 8) + (2 * C * N ^ (6 * C + 8) + C * 10 ^ C * N ^ (6 * C + 8)) ≤
              12 * C * 10 ^ C * N ^ (6 * C + 8) := by
            generalize (N ^ (6 * C + 8)) = NK
            generalize (10 ^ C) = P10 at h10c ⊢
            calc C * NK + (2 * C * NK + C * P10 * NK)
                = (3 + P10) * (C * NK) := by ring
              _ ≤ (12 * P10) * (C * NK) :=
                Nat.mul_le_mul_right _ (by have := Nat.le_mul_of_pos_right 11 h10c; omega)
              _ = 12 * C * P10 * NK := by ring
          calc (findBlockSystemP n gens).cost O +
                ((stepsLinP (f.natDegree + polySize f + pts.length + 1)).cost O +
                (giantRelTestP stage towerRatNF (intPolyToNF f)).cost O)
              ≤ C * N ^ C + (2 * C * N + C * 10 ^ C * N ^ (6 * C)) :=
                Nat.add_le_add hfb (Nat.add_le_add hs1 hgr)
            _ ≤ C * N ^ (6 * C + 8) + (2 * C * N ^ (6 * C + 8) + C * 10 ^ C * N ^ (6 * C + 8)) :=
                Nat.add_le_add (Nat.mul_le_mul_left C hpC)
                  (Nat.add_le_add (Nat.mul_le_mul_left (2 * C) hpN) (Nat.mul_le_mul_left (C * 10 ^ C) hp6C))
            _ ≤ 12 * C * 10 ^ C * N ^ (6 * C + 8) := hsum_b
            _ ≤ (k + 1 + 1) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) := Nat.le_mul_of_pos_left _ (by omega)
        · rw [dite_eq_right_of_eq_false (eq_false h5)]
          simp only [Prog.cost_bind, Prog.cost_pure', add_zero, run_orbitP]
          have horb_len : (orbit gens ⟨0, by omega⟩).length ≤ n := length_orbit_le gens _
          have horb_c : (orbitP gens ⟨0, by omega⟩).cost O ≤ C * N ^ 3 := by
            refine (cost_orbitP_le O gens _).trans ?_
            have hn : n ≤ N := by omega
            have hgl : gens.length ≤ N := by omega
            have hmul : n * (n * gens.length) ≤ N ^ 3 := by
              calc n * (n * gens.length) ≤ N * (N * N) :=
                    Nat.mul_le_mul hn (Nat.mul_le_mul hn hgl)
                _ = N ^ 3 := by ring
            calc n * (n * gens.length * O.cost (.prim .step))
                = (n * (n * gens.length)) * O.cost (.prim .step) := by ring
              _ ≤ N ^ 3 * C := Nat.mul_le_mul hmul hstepC
              _ = C * N ^ 3 := Nat.mul_comm _ _
          have hs1 : (stepsLinP ((orbit gens ⟨0, by omega⟩).length + pts.length + n + 1)).cost O ≤
              3 * C * N := by
            refine (cost_stepsLinP_le O _).trans ?_
            have h1 : (orbit gens ⟨0, by omega⟩).length + pts.length + n + 1 ≤ 3 * N := by omega
            exact (Nat.mul_le_mul h1 hstepC).trans_eq (by ring)
          have hpC : N ^ C ≤ N ^ (6 * C + 8) := Nat.pow_le_pow_right hN1 (by omega)
          have hp2 : N ^ 3 ≤ N ^ (6 * C + 8) := Nat.pow_le_pow_right hN1 (by omega)
          have hp1 : N ≤ N ^ (6 * C + 8) := Nat.le_self_pow (by omega) N
          have h10c : 1 ≤ 10 ^ C := Nat.one_le_pow _ _ (by omega)
          have hsum_b : C * N ^ (6 * C + 8) + (C * N ^ (6 * C + 8) + 3 * C * N ^ (6 * C + 8)) ≤
              12 * C * 10 ^ C * N ^ (6 * C + 8) := by
            generalize (N ^ (6 * C + 8)) = NK
            generalize (10 ^ C) = P10 at h10c ⊢
            calc C * NK + (C * NK + 3 * C * NK)
                = 5 * (C * NK) := by ring
              _ ≤ (12 * P10) * (C * NK) :=
                Nat.mul_le_mul_right _ (by have := Nat.le_mul_of_pos_right 12 h10c; omega)
              _ = 12 * C * P10 * NK := by ring
          calc (findBlockSystemP n gens).cost O +
                ((orbitP gens ⟨0, by omega⟩).cost O +
                (stepsLinP ((orbit gens ⟨0, by omega⟩).length + pts.length + n + 1)).cost O)
              ≤ C * N ^ C + (C * N ^ 3 + 3 * C * N) :=
                Nat.add_le_add hfb (Nat.add_le_add horb_c hs1)
            _ ≤ C * N ^ (6 * C + 8) + (C * N ^ (6 * C + 8) + 3 * C * N ^ (6 * C + 8)) :=
                Nat.add_le_add (Nat.mul_le_mul_left C hpC)
                  (Nat.add_le_add (Nat.mul_le_mul_left C hp2) (Nat.mul_le_mul_left (3 * C) hp1))
            _ ≤ 12 * C * 10 ^ C * N ^ (6 * C + 8) := hsum_b
            _ ≤ (k + 1 + 1) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) := Nat.le_mul_of_pos_left _ (by omega)

theorem cost_giantCoreTreeP {stage : RootStageProg} (hS : IsRootStageAlg stage)
    {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (nf : NFSubProg) (f : ℤ[X]) (a : List (ℚ × ℚ))
      (r : ℕ) (H_gens : List (Perm (Fin r))),
      (giantCoreTreeP stage nf f a r H_gens).cost O ≤
        K * (r + f.natDegree + polySize f + H_gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  simp only [Query.size, PrimOp.size] at hstep
  obtain ⟨Kb, hKb⟩ := cost_findBlockSystemP hO
  obtain ⟨Kg, hKg⟩ := (giantRel_isAlg hS O hO).2 hA
  obtain ⟨C, hKbC, hKgC, hstepC, hC2⟩ :
      ∃ C : ℕ, Kb ≤ C ∧ Kg ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C := by
    refine ⟨max (max Kb Kg) (K₀ * (1 + 2) ^ K₀) + 2, ?_, ?_, ?_, by omega⟩
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact hstep.trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
  refine ⟨120 * C * 10 ^ C + 6 * C + 12, fun nf f a r H_gens => ?_⟩
  set N := r + f.natDegree + polySize f + H_gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hfuel : 9 * r ^ 3 + 2 ≤ 9 * N ^ 3 := by
    have hr1 : r + 1 ≤ N := by omega
    have hrc : (r + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hr1 3
    have hexp : 9 * r ^ 3 + 2 ≤ 9 * (r + 1) ^ 3 := by
      have : r ^ 3 + 1 ≤ (r + 1) ^ 3 := by
        calc r ^ 3 + 1 ≤ r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by omega
          _ = (r + 1) ^ 3 := by ring
      omega
    exact hexp.trans (Nat.mul_le_mul_left 9 hrc)
  have haux := giantCoreTreeAuxP_cost_le hstepC hC2 hKb hKg hKbC hKgC nf f a
    (9 * r ^ 3 + 1) r H_gens (List.range r) (by simp)
  set K := 120 * C * 10 ^ C + 6 * C + 12
  have h10c : 1 ≤ 10 ^ C := Nat.one_le_pow _ _ (by omega)
  have he : 6 * C + 11 ≤ K := by dsimp [K]; omega
  have hpow : N ^ (6 * C + 11) ≤ N ^ K := Nat.pow_le_pow_right hN1 he
  have hcoef : 108 * C * 10 ^ C ≤ K := by
    have hmul : 108 * C * 10 ^ C ≤ 120 * C * 10 ^ C := by
      calc 108 * C * 10 ^ C = 108 * (C * 10 ^ C) := by ring
        _ ≤ 120 * (C * 10 ^ C) := Nat.mul_le_mul_right _ (by decide)
        _ = 120 * C * 10 ^ C := by ring
    dsimp [K]
    omega
  calc (giantCoreTreeP stage nf f a r H_gens).cost O
      ≤ (9 * r ^ 3 + 2) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) := haux
    _ ≤ (9 * N ^ 3) * (12 * C * 10 ^ C * N ^ (6 * C + 8)) := Nat.mul_le_mul_right _ hfuel
    _ = (108 * C * 10 ^ C) * (N ^ 3 * N ^ (6 * C + 8)) := by ring
    _ = (108 * C * 10 ^ C) * N ^ (6 * C + 11) := by rw [← pow_add]; ring_nf
    _ ≤ K * N ^ K := Nat.mul_le_mul hcoef hpow

end SpecsAndCosts

end GaloisGroups.E2E.Primitive
