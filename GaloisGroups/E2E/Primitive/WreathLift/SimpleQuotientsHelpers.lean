import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBSGS
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsPullback
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsSmall
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsPrim

/-!
# Orbit Decomposition, Block Kernels, and Helpers for `SimpleQuotients`

Provides the building blocks for `findSimpleQuotientsP`:
1. `computeOrbitsP`: computes a partition of `Fin d` into `G`-orbits (`orbs : List (List (Fin d))`),
   proving `Nodup`, `G`-invariance, disjointness, exact element sum `d`, transitivity when
   `orbs.length = 1`, and polynomial cost in `d` and `|gens|`.
2. `computeBlockKernelP`: computes reduced generators for `ker(induceOnBlocksHom B G)` of length
   `≤ d * d`, proving `IsBlockSystemSubgroup B G` and `induceOnBlocks B g = blockPermOf B g` on `G`.
3. `SimpleQuotCand.Valid.of_genGroup_eq`, `primitiveSimpleQuotientsP_diag_len_le`, and
   `nat_two_pow_sum_le` / `div_two_sum_le` for candidate-count and `2^{O(d)}` cost induction.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Orbit partition (`computeOrbitsP`) -/

section Orbits

/-- Single step of `computeOrbitsP`: add the orbit of `x₀` unless already seen. -/
def computeOrbitsStepP (d : ℕ) (gens : List (Perm (Fin d)))
    (st : List (Fin d) × List (List (Fin d))) (x₀ : Fin d) :
    GProg (List (Fin d) × List (List (Fin d))) :=
  if x₀ ∈ st.1 then pure st
  else do
    let orb ← actionOrbitBFSP (fun g x => g x) gens x₀ d
    let pts := orb.map Prod.fst
    pure (st.1 ++ pts, st.2 ++ [pts])

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.computeOrbitsStepP

/-- Partition `Fin d` into pairwise disjoint `⟨gens⟩`-orbits. -/
def computeOrbitsP (d : ℕ) (gens : List (Perm (Fin d))) : GProg (List (List (Fin d))) := do
  if _hd : 1 ≤ d then
    let st ← (List.finRange d).foldlM (computeOrbitsStepP d gens) ([], [])
    pure st.2
  else
    pure []

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.computeOrbitsP

private def OrbitStateInv {d : ℕ} (G : Subgroup (Perm (Fin d))) (pref : List (Fin d))
    (st : List (Fin d) × List (List (Fin d))) : Prop :=
  (∀ pts ∈ st.2, pts ≠ [] ∧ pts.Nodup ∧ (∀ g ∈ G, ∀ y ∈ pts, g y ∈ pts) ∧
    (∀ x y : Fin d, x ∈ pts → y ∈ pts → ∃ g ∈ G, g x = y) ∧
    (∀ y ∈ pts, y ∈ st.1)) ∧
  (∀ y ∈ st.1, ∃ pts ∈ st.2, y ∈ pts) ∧
  st.2.Pairwise List.Disjoint ∧
  (∀ y ∈ pref, y ∈ st.1)

private lemma orbit_step_inv (O : GOracle) {d : ℕ} (hd : 1 ≤ d)
    (gens : List (Perm (Fin d))) (pref : List (Fin d))
    (st : List (Fin d) × List (List (Fin d))) (x₀ : Fin d)
    (hInv : OrbitStateInv (genGroup gens) pref st) :
    OrbitStateInv (genGroup gens) (pref ++ [x₀])
      ((computeOrbitsStepP d gens st x₀).run O) := by
  dsimp only [computeOrbitsStepP]
  by_cases hseen : x₀ ∈ st.1
  · split_ifs
    rw [Prog.run_pure']
    refine ⟨hInv.1, hInv.2.1, hInv.2.2.1, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact hInv.2.2.2 y hy
    · simp only [List.mem_singleton] at hy
      subst hy
      exact hseen
  · split_ifs
    rw [Prog.run_bind, Prog.run_pure']
    set orb := (actionOrbitBFSP (fun g x => g x) gens x₀ d).run O
    set pts := orb.map Prod.fst
    have hact : IsLeftActionOn (genGroup gens) (fun g x => g x) :=
      ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩
    have hfin : ∃ S : Finset (Fin d), S.card ≤ d ∧ ∀ g ∈ genGroup gens, g x₀ ∈ S :=
      ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
    have horb := actionOrbitBFSP_spec O hd hact hfin
    have hpts_ne : pts ≠ [] := by
      obtain ⟨p, hp_mem, hp1⟩ := horb.2.2.2.1 1 (genGroup gens).one_mem
      intro hemp
      have : p.1 ∈ pts := List.mem_map_of_mem hp_mem
      rw [hemp] at this
      cases this
    have hpts_nodup : pts.Nodup := horb.1
    have hpts_inv : ∀ g ∈ genGroup gens, ∀ y ∈ pts, g y ∈ pts := by
      intro g hg y hy
      rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩
      have hpg : p.2 ∈ genGroup gens ∧ p.2 x₀ = p.1 := horb.2.2.1 p hp
      obtain ⟨q, hq_mem, hq1⟩ := horb.2.2.2.1 (g * p.2) ((genGroup gens).mul_mem hg hpg.1)
      have hgy : g p.1 = q.1 := by
        rw [← hpg.2]
        exact hq1.symm
      rw [hgy]
      exact List.mem_map_of_mem hq_mem
    have hpts_trans : ∀ x y : Fin d, x ∈ pts → y ∈ pts → ∃ g ∈ genGroup gens, g x = y := by
      intro x y hx hy
      rcases List.mem_map.1 hx with ⟨px, hpx, rfl⟩
      rcases List.mem_map.1 hy with ⟨py, hpy, rfl⟩
      have hgx := horb.2.2.1 px hpx
      have hgy := horb.2.2.1 py hpy
      refine ⟨py.2 * px.2⁻¹, (genGroup gens).mul_mem hgy.1 ((genGroup gens).inv_mem hgx.1), ?_⟩
      simp [← hgx.2, hgy.2]
    have hx₀_pts : x₀ ∈ pts := by
      obtain ⟨p, hp_mem, hp1⟩ := horb.2.2.2.1 1 (genGroup gens).one_mem
      have : p.1 = x₀ := by simpa using hp1
      rw [← this]
      exact List.mem_map_of_mem hp_mem
    have hpts_disj : ∀ q ∈ st.2, List.Disjoint q pts := by
      intro q hq y hyq hypts
      obtain ⟨g, hg, hgx⟩ := hpts_trans y x₀ hypts hx₀_pts
      have hx_q : x₀ ∈ q := by
        rw [← hgx]
        exact (hInv.1 q hq).2.2.1 g hg y hyq
      exact hseen ((hInv.1 q hq).2.2.2.2 x₀ hx_q)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨hne, hnd, hstab, htr, hin⟩ := hInv.1 q hq
        exact ⟨hne, hnd, hstab, htr, fun y hy => List.mem_append_left _ (hin y hy)⟩
      · simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨hpts_ne, hpts_nodup, hpts_inv, hpts_trans, fun y hy => List.mem_append_right _ hy⟩
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨q, hq, hyq⟩ := hInv.2.1 y hy
        exact ⟨q, List.mem_append_left _ hq, hyq⟩
      · exact ⟨pts, List.mem_append_right _ List.mem_cons_self, hy⟩
    · rw [List.pairwise_append]
      refine ⟨hInv.2.2.1, List.pairwise_singleton _ _, fun q hq q' hq' => ?_⟩
      simp only [List.mem_singleton] at hq'
      subst hq'
      exact hpts_disj q hq
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ (hInv.2.2.2 y hy)
      · simp only [List.mem_singleton] at hy
        subst hy
        exact List.mem_append_right _ hx₀_pts

theorem computeOrbitsP_spec (O : GOracle) {d : ℕ} (hd : 1 ≤ d) (gens : List (Perm (Fin d))) :
    let orbs := (computeOrbitsP d gens).run O
    orbs ≠ [] ∧
    (∀ pts ∈ orbs, pts ≠ [] ∧ pts.Nodup ∧ (∀ g ∈ genGroup gens, ∀ y ∈ pts, g y ∈ pts) ∧
      (∀ x y : Fin d, x ∈ pts → y ∈ pts → ∃ g ∈ genGroup gens, g x = y)) ∧
    orbs.Pairwise List.Disjoint ∧
    (∀ x : Fin d, ∃ pts ∈ orbs, x ∈ pts) ∧
    (orbs.map List.length).sum = d := by
  dsimp only [computeOrbitsP]
  rw [dite_eq_left hd, Prog.run_bind, Prog.run_pure']
  have hfold : ∀ (l pref : List (Fin d)) (st : List (Fin d) × List (List (Fin d))),
      OrbitStateInv (genGroup gens) pref st →
      OrbitStateInv (genGroup gens) (pref ++ l)
        ((l.foldlM (computeOrbitsStepP d gens) st).run O) := by
    intro l
    induction l with
    | nil =>
      intro pref st hInv
      simpa using hInv
    | cons a l ih =>
      intro pref st hInv
      rw [List.foldlM_cons, Prog.run_bind]
      have h1 := orbit_step_inv O hd gens pref st a hInv
      simpa [List.append_assoc] using ih (pref ++ [a]) ((computeOrbitsStepP d gens st a).run O) h1
  have hinit : OrbitStateInv (genGroup gens) [] ([], []) := by
    unfold OrbitStateInv
    refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, List.Pairwise.nil, fun _ h => by simp at h⟩
  have hfinal := hfold (List.finRange d) [] ([], []) hinit
  simp only [List.nil_append] at hfinal
  set orbs := ((List.finRange d).foldlM (computeOrbitsStepP d gens) ([], [])).run O |>.2
  have hcov : ∀ x : Fin d, ∃ pts ∈ orbs, x ∈ pts := fun x =>
    hfinal.2.1 x (hfinal.2.2.2 x (List.mem_finRange x))
  have hne : orbs ≠ [] := by
    intro hemp
    obtain ⟨pts, hpts, _⟩ := hcov ⟨0, by omega⟩
    rw [hemp] at hpts
    cases hpts
  have hnd_flat : orbs.flatten.Nodup :=
    List.nodup_flatten.2 ⟨fun pts hpts => (hfinal.1 pts hpts).2.1, hfinal.2.2.1⟩
  have hflat_mem : ∀ x : Fin d, x ∈ orbs.flatten := fun x =>
    List.mem_flatten.2 (hcov x)
  have hsum : (orbs.map List.length).sum = d := by
    rw [← List.length_flatten]
    have hperm : orbs.flatten.Perm (List.finRange d) :=
      List.perm_of_nodup_nodup_toFinset_eq hnd_flat (List.nodup_finRange d) (by
        ext x
        simp [List.mem_toFinset, hflat_mem x])
    simpa [List.length_finRange] using hperm.length_eq
  refine ⟨hne, fun pts hpts => ?_, hfinal.2.2.1, hcov, hsum⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := hfinal.1 pts hpts
  exact ⟨h1, h2, h3, h4⟩

theorem cost_computeOrbitsP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (d : ℕ) (gens : List (Perm (Fin d))),
      (computeOrbitsP d gens).cost O ≤ K * (d + gens.length + 2) ^ K := by
  obtain ⟨Ko, hKo⟩ := cost_actionOrbitBFSP hO
  let C : ℕ := Ko * 3 ^ Ko + Ko + 2
  refine ⟨C, fun d gens => ?_⟩
  dsimp only [computeOrbitsP]
  by_cases hd : 1 ≤ d
  · rw [dite_eq_left hd, Prog.cost_bind, Prog.cost_pure', add_zero]
    have hstep : ∀ (st : List (Fin d) × List (List (Fin d))) (x₀ : Fin d),
        (computeOrbitsStepP d gens st x₀).cost O ≤
          (Ko * 3 ^ Ko) * (d + gens.length + 2) ^ Ko := by
      intro st x₀
      dsimp only [computeOrbitsStepP]
      split_ifs
      · rw [Prog.cost_pure']; exact Nat.zero_le _
      · rw [Prog.cost_bind, Prog.cost_pure', add_zero]
        calc (actionOrbitBFSP (fun g x => g x) gens x₀ d).cost O
            ≤ Ko * (d + d + gens.length + 2) ^ Ko := hKo d (fun g x => g x) gens x₀ d
          _ ≤ Ko * (3 * (d + gens.length + 2)) ^ Ko :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ = (Ko * 3 ^ Ko) * (d + gens.length + 2) ^ Ko := by rw [mul_pow]; ring
    have hfold := Prog.cost_foldlM_le O (computeOrbitsStepP d gens) (List.finRange d) ([], [])
      fun st x₀ _ => hstep st x₀
    rw [List.length_finRange] at hfold
    have hX1 : 1 ≤ d + gens.length + 2 := by omega
    have hdX : d ≤ d + gens.length + 2 := by omega
    have hKo1_C : Ko + 1 ≤ C := by dsimp only [C]; omega
    have hcoeff : Ko * 3 ^ Ko ≤ C := by dsimp only [C]; omega
    calc _ ≤ d * ((Ko * 3 ^ Ko) * (d + gens.length + 2) ^ Ko) := hfold
      _ ≤ (d + gens.length + 2) * ((Ko * 3 ^ Ko) * (d + gens.length + 2) ^ Ko) :=
        Nat.mul_le_mul_right _ hdX
      _ = (Ko * 3 ^ Ko) * (d + gens.length + 2) ^ (Ko + 1) := by rw [pow_succ']; ring
      _ ≤ (Ko * 3 ^ Ko) * (d + gens.length + 2) ^ C :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKo1_C)
      _ ≤ C * (d + gens.length + 2) ^ C := Nat.mul_le_mul_right _ hcoeff
  · rw [dite_eq_right hd, Prog.cost_pure']; exact Nat.zero_le _

end Orbits

/-! ## 2. Block-action homomorphism & kernel (`computeBlockKernelP`) -/

section BlockKernel

/-- Lift `IsBlockSystemOf B gens` to `IsBlockSystemSubgroup B (genGroup gens)`. -/
theorem isBlockSystemSubgroup_of_isBlockSystemOf {d : ℕ} {B : List (List (Fin d))}
    {gens : List (Perm (Fin d))} (hB : IsBlockSystemOf B gens) :
    IsBlockSystemSubgroup B (genGroup gens) := by
  obtain ⟨hne, hpart, hstab⟩ := hB
  refine ⟨hne, hpart, fun g hg => ?_⟩
  unfold genGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hstab x hx
  | one =>
    intro i
    exact ⟨i, fun y hy => by simpa using hy⟩
  | mul x y _ _ ihx ihy =>
    intro i
    obtain ⟨j, hj⟩ := ihy i
    obtain ⟨k, hk⟩ := ihx j
    exact ⟨k, fun z hz => hk _ (hj z hz)⟩
  | inv x _ ihx =>
    let σ : Fin B.length → Fin B.length := fun i => Classical.choose (ihx i)
    have hσ : ∀ i : Fin B.length, ∀ y ∈ B[i], x y ∈ B[σ i] :=
      fun i => Classical.choose_spec (ihx i)
    have hsurj : Function.Surjective σ := by
      intro j₀
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hne j₀)
      obtain ⟨i, hi, _⟩ := hpart (x⁻¹ y)
      refine ⟨i, ?_⟩
      have h1 : x (x⁻¹ y) ∈ B[σ i] := hσ i (x⁻¹ y) hi
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
      exact (hpart y).unique h1 hy
    have hinj : Function.Injective σ := (Finite.injective_iff_surjective).2 hsurj
    intro j₀
    obtain ⟨i, hi⟩ := hsurj j₀
    refine ⟨i, fun y hy => ?_⟩
    obtain ⟨i', hi', _⟩ := hpart (x⁻¹ y)
    have h1 : x (x⁻¹ y) ∈ B[σ i'] := hσ i' (x⁻¹ y) hi'
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
    have hσeq : σ i' = j₀ := (hpart y).unique h1 hy
    have hii' : i' = i := hinj (hσeq.trans hi.symm)
    rwa [← hii']

/-- On any group `G` stabilizing `B`, `induceOnBlocks B g` coincides with `induceOnBlocksHom B G hB`. -/
theorem induceOnBlocks_eq_hom {d : ℕ} {B : List (List (Fin d))} {G : Subgroup (Perm (Fin d))}
    (hB : IsBlockSystemSubgroup B G) {g : Perm (Fin d)} (hg : g ∈ G) :
    induceOnBlocks B g = induceOnBlocksHom B G hB ⟨g, hg⟩ := by
  have hB_single : IsBlockSystemOf B [g] :=
    ⟨hB.1, hB.2.1, fun g' hg' => by rw [List.mem_singleton] at hg'; rw [hg']; exact hB.2.2 g hg⟩
  apply Perm.ext
  intro i
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hB.1 i)
  have h1 := induceOnBlocks_spec hB_single List.mem_cons_self i x hx
  have h2 := blockPermOf_spec hB hg i x hx
  exact (hB.2.1 (g x)).unique h1 h2

/-- Compute reduced generators of `K_blk = ker(induceOnBlocksHom B (genGroup gens))`. -/
def computeBlockKernelP (d : ℕ) (gens : List (Perm (Fin d))) (B : List (List (Fin d))) :
    GProg (List (Perm (Fin d))) := do
  let q := B.length
  let liftPairs := gens.map fun g => pairPerm g (induceOnBlocks B g)
  let kStab ← pointStabChainP (d + q) liftPairs ((List.finRange q).map (Fin.natAdd d))
  simsReduceP (kStab.map (fstPerm d q))

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.computeBlockKernelP

theorem computeBlockKernelP_spec (O : GOracle) {d : ℕ} (gens : List (Perm (Fin d)))
    {B : List (List (Fin d))} (hB : IsBlockSystemOf B gens) :
    let hB_sub := isBlockSystemSubgroup_of_isBlockSystemOf hB
    let kBlk := (computeBlockKernelP d gens B).run O
    genGroup kBlk = ((Subgroup.subtype (genGroup gens)).comp
      (induceOnBlocksHom B (genGroup gens) hB_sub).ker.subtype).range ∧
    kBlk.length ≤ d * d ∧
    (∀ k ∈ genGroup kBlk, k ∈ genGroup gens ∧ induceOnBlocks B k = 1) ∧
    (∀ k ∈ genGroup gens, induceOnBlocks B k = 1 → k ∈ genGroup kBlk) ∧
    (∀ g ∈ genGroup gens, ∀ k ∈ genGroup kBlk, g * k * g⁻¹ ∈ genGroup kBlk) := by
  intro hB_sub kBlk
  set q := B.length
  set liftPairs := gens.map fun g => pairPerm g (induceOnBlocks B g)
  set kStab := (pointStabChainP (d + q) liftPairs ((List.finRange q).map (Fin.natAdd d))).run O
  have hrun : kBlk = (simsReduceP (kStab.map (fstPerm d q))).run O := by
    simp [kBlk, computeBlockKernelP, Prog.run_bind, run_simsReduceP, liftPairs, kStab, q]
  have hsims := simsReduceP_spec O (kStab.map (fstPerm d q))
  have hStab_lp : ∀ p ∈ liftPairs, PairStableElt d q p := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨g, _, rfl⟩
    intro i; rw [pairPerm_castAdd]; exact (g i).isLt
  let φ := induceOnBlocksHom B (genGroup gens) hB_sub
  have hφ_in : ∀ g (hg : g ∈ genGroup gens), pairPerm g (φ ⟨g, hg⟩) ∈ genGroup liftPairs := by
    have hmem_all : ∀ g ∈ genGroup gens, ∀ (hg : g ∈ genGroup gens), pairPerm g (φ ⟨g, hg⟩) ∈ genGroup liftPairs := by
      intro g hg
      unfold genGroup at hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        intro hg'
        refine mem_genGroup_of_mem ?_
        rw [← induceOnBlocks_eq_hom hB_sub hg']
        exact List.mem_map_of_mem hg
      | one =>
        intro hg'
        have h1 : φ ⟨1, hg'⟩ = 1 := map_one φ
        rw [h1, pairPerm_one]
        exact (genGroup liftPairs).one_mem
      | mul x y hx hy ihx ihy =>
        intro hxy
        have hmul : φ ⟨x * y, hxy⟩ = φ ⟨x, hx⟩ * φ ⟨y, hy⟩ := by
          change φ (⟨x, hx⟩ * ⟨y, hy⟩) = _; exact map_mul φ _ _
        rw [hmul, pairPerm_mul]
        exact (genGroup liftPairs).mul_mem (ihx hx) (ihy hy)
      | inv x hx ihx =>
        intro hx'
        have hinv : φ ⟨x⁻¹, hx'⟩ = (φ ⟨x, hx⟩)⁻¹ := by
          change φ (⟨x, hx⟩⁻¹) = _; exact map_inv φ _
        rw [hinv, pairPerm_inv]
        exact (genGroup liftPairs).inv_mem (ihx hx)
    exact fun g hg => hmem_all g hg hg
  have hlp_mem : ∀ p, p ∈ genGroup liftPairs ↔ ∃ hg : fstPerm d q p ∈ genGroup gens,
      PairStableElt d q p ∧ sndPerm d q p = φ ⟨fstPerm d q p, hg⟩ := by
    intro p
    constructor
    · intro hp
      unfold genGroup at hp
      induction hp using Subgroup.closure_induction with
      | mem x hx =>
        rcases List.mem_map.1 hx with ⟨g, hg, rfl⟩
        have hgG := mem_genGroup_of_mem hg
        refine ⟨by rw [fstPerm_pairPerm]; exact hgG,
          fun i => by rw [pairPerm_castAdd]; exact (g i).isLt, ?_⟩
        rw [sndPerm_pairPerm]
        exact (induceOnBlocks_eq_hom hB_sub hgG).trans
          (congrArg φ (Subtype.ext (fstPerm_pairPerm g (induceOnBlocks B g)).symm))
      | one =>
        rw [fstPerm_one, sndPerm_one]
        refine ⟨(genGroup gens).one_mem, pairStableElt_one d q, ?_⟩
        have h1 : φ 1 = 1 := map_one φ
        exact h1.symm
      | mul x y hx hy ihx ihy =>
        obtain ⟨hxG, hx_s, hxs⟩ := ihx
        obtain ⟨hyG, hy_s, hys⟩ := ihy
        rw [fstPerm_mul hx_s hy_s, sndPerm_mul hx_s hy_s]
        refine ⟨(genGroup gens).mul_mem hxG hyG, pairStableElt_mul hx_s hy_s, ?_⟩
        have hmul : φ ⟨fstPerm d q x * fstPerm d q y, (genGroup gens).mul_mem hxG hyG⟩ =
            φ ⟨fstPerm d q x, hxG⟩ * φ ⟨fstPerm d q y, hyG⟩ := by
          change φ (⟨fstPerm d q x, hxG⟩ * ⟨fstPerm d q y, hyG⟩) = _
          exact map_mul φ _ _
        rw [hxs, hys, hmul]
      | inv x hx ihx =>
        obtain ⟨hxG, hx_s, hxs⟩ := ihx
        rw [fstPerm_inv hx_s, sndPerm_inv hx_s]
        refine ⟨(genGroup gens).inv_mem hxG, pairStableElt_inv hx_s, ?_⟩
        have hinv : φ ⟨(fstPerm d q x)⁻¹, (genGroup gens).inv_mem hxG⟩ =
            (φ ⟨fstPerm d q x, hxG⟩)⁻¹ := by
          change φ (⟨fstPerm d q x, hxG⟩⁻¹) = _
          exact map_inv φ _
        rw [hxs, hinv]
    · rintro ⟨hgG, hp_s, hps⟩
      rw [← pairPerm_fst_snd_eq hp_s, hps]
      exact hφ_in (fstPerm d q p) hgG
  have hkStab_spec := pointStabChainP_spec O (d + q) liftPairs ((List.finRange q).map (Fin.natAdd d))
  have hk_mem_iff : ∀ k : Perm (Fin d), k ∈ genGroup kBlk ↔
      ∃ hkG : k ∈ genGroup gens, φ ⟨k, hkG⟩ = 1 := by
    have heq_k : genGroup kBlk = genGroup (kStab.map (fstPerm d q)) := by
      rw [hrun]; exact hsims.1
    rw [heq_k]
    intro k
    constructor
    · intro hk
      unfold genGroup at hk
      induction hk using Subgroup.closure_induction with
      | mem x hx =>
        rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
        have hp_gen : p ∈ genGroup kStab := mem_genGroup_of_mem hp
        change p ∈ genGroup ((pointStabChainP (d + q) liftPairs ((List.finRange q).map (Fin.natAdd d))).run O) at hp_gen
        rw [hkStab_spec.1] at hp_gen
        obtain ⟨hgG, hp_s, hps⟩ := (hlp_mem p).1 hp_gen.1
        refine ⟨hgG, ?_⟩
        rw [← hps]
        have hinv := pairPerm_fst_snd_eq hp_s
        apply Perm.ext
        intro j
        have hj := Subgroup.mem_iInf.1 hp_gen.2 (Fin.natAdd d j)
        have hfix : p (Fin.natAdd d j) = Fin.natAdd d j :=
          Subgroup.mem_iInf.1 hj (List.mem_map_of_mem (List.mem_finRange j))
        have h0 := congrFun (congrArg DFunLike.coe hinv) (Fin.natAdd d j)
        rw [pairPerm_natAdd, hfix] at h0
        have h0v := congrArg Fin.val h0
        simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at h0v
        exact Fin.ext (by simpa [Perm.one_apply] using h0v)
      | one => exact ⟨(genGroup gens).one_mem, map_one φ⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨hx, hφx⟩ := ihx
        obtain ⟨hy, hφy⟩ := ihy
        refine ⟨(genGroup gens).mul_mem hx hy, ?_⟩
        change φ (⟨x, hx⟩ * ⟨y, hy⟩) = 1
        rw [map_mul, hφx, hφy, mul_one]
      | inv x _ ihx =>
        obtain ⟨hx, hφx⟩ := ihx
        refine ⟨(genGroup gens).inv_mem hx, ?_⟩
        change φ (⟨x, hx⟩⁻¹) = 1
        rw [map_inv, hφx, inv_one]
    · rintro ⟨hkG, hφk⟩
      have hp_lp : pairPerm k 1 ∈ genGroup liftPairs := (hlp_mem _).2
        ⟨by rw [fstPerm_pairPerm]; exact hkG,
          fun i => by rw [pairPerm_castAdd]; exact (k i).isLt, by
          rw [sndPerm_pairPerm]
          exact ((congrArg φ (Subtype.ext (fstPerm_pairPerm k 1))).trans hφk).symm⟩
      have hp_inf : pairPerm k 1 ∈ ⨅ y ∈ (List.finRange q).map (Fin.natAdd d),
          MulAction.stabilizer (Perm (Fin (d + q))) y := by
        rw [Subgroup.mem_iInf]; intro y; rw [Subgroup.mem_iInf]; intro hy
        rcases List.mem_map.1 hy with ⟨j, _, rfl⟩
        change pairPerm k (1 : Perm (Fin q)) (Fin.natAdd d j) = Fin.natAdd d j
        rw [pairPerm_natAdd, Perm.one_apply]
      have hp_kstab : pairPerm k 1 ∈ genGroup kStab := by
        change pairPerm k 1 ∈ genGroup ((pointStabChainP (d + q) liftPairs ((List.finRange q).map (Fin.natAdd d))).run O)
        rw [hkStab_spec.1]
        exact ⟨hp_lp, hp_inf⟩
      have hfst_map : ∀ w ∈ genGroup kStab, fstPerm d q w ∈ genGroup (kStab.map (fstPerm d q)) := by
        intro w hw
        have hle : genGroup kStab ≤ genGroup liftPairs := by
          change genGroup ((pointStabChainP (d + q) liftPairs _).run O) ≤ genGroup liftPairs
          rw [hkStab_spec.1]; exact inf_le_left
        unfold genGroup at hw
        induction hw using Subgroup.closure_induction with
        | mem u hu => exact mem_genGroup_of_mem (List.mem_map_of_mem hu)
        | one => rw [fstPerm_one]; exact (genGroup _).one_mem
        | mul x y hx hy ihx ihy =>
          rw [fstPerm_mul (pairStableElt_genGroup hStab_lp x (hle hx))
            (pairStableElt_genGroup hStab_lp y (hle hy))]
          exact (genGroup _).mul_mem ihx ihy
        | inv x hx ihx =>
          rw [fstPerm_inv (pairStableElt_genGroup hStab_lp x (hle hx))]
          exact (genGroup _).inv_mem ihx
      have hfst_mem := hfst_map (pairPerm k 1) hp_kstab
      rwa [fstPerm_pairPerm] at hfst_mem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext k
    rw [hk_mem_iff k]
    constructor
    · rintro ⟨hkG, hφk⟩
      exact ⟨⟨⟨k, hkG⟩, hφk⟩, rfl⟩
    · rintro ⟨⟨⟨k', hkG'⟩, hφk'⟩, hkk'⟩
      have hk_eq : k' = k := hkk'
      cases hk_eq
      exact ⟨hkG', hφk'⟩
  · rw [hrun]; exact hsims.2
  · intro k hk
    obtain ⟨hkG, hφk⟩ := (hk_mem_iff k).1 hk
    exact ⟨hkG, (induceOnBlocks_eq_hom hB_sub hkG).trans hφk⟩
  · intro k hk hind
    exact (hk_mem_iff k).2 ⟨hk, (induceOnBlocks_eq_hom hB_sub hk).symm.trans hind⟩
  · intro g hg k hk
    obtain ⟨hkG, hφk⟩ := (hk_mem_iff k).1 hk
    have hconjG := (genGroup gens).mul_mem ((genGroup gens).mul_mem hg hkG) ((genGroup gens).inv_mem hg)
    refine (hk_mem_iff _).2 ⟨hconjG, ?_⟩
    have heq : (⟨g * k * g⁻¹, hconjG⟩ : genGroup gens) = ⟨g, hg⟩ * ⟨k, hkG⟩ * ⟨g, hg⟩⁻¹ := rfl
    rw [heq, map_mul, map_mul, map_inv, hφk, mul_one, mul_inv_cancel]

theorem cost_computeBlockKernelP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (d : ℕ) (gens : List (Perm (Fin d))) (B : List (List (Fin d))),
      B.length ≤ d →
      (computeBlockKernelP d gens B).cost O ≤ K * (d + gens.length + 2) ^ K := by
  obtain ⟨Kp, hKp⟩ := cost_pointStabChainP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  let C : ℕ := Kp * 3 ^ Kp + Kr * 9 ^ Kr + 2 * Kr + Kp + 2
  refine ⟨C, fun d gens B hBd => ?_⟩
  set q := B.length
  set liftPairs := gens.map fun g => pairPerm g (induceOnBlocks B g)
  set X : ℕ := d + gens.length + 2
  have hX1 : 1 ≤ X := by dsimp only [X]; omega
  have hX2 : 2 ≤ X := by dsimp only [X]; omega
  have hKp_C : Kp ≤ C := by dsimp only [C]; omega
  have h2Kr_C : 2 * Kr ≤ C := by dsimp only [C]; omega
  have hc1 : (pointStabChainP (d + q) liftPairs ((List.finRange q).map (Fin.natAdd d))).cost O ≤
      (Kp * 3 ^ Kp) * X ^ C := by
    have harg : d + q + liftPairs.length + ((List.finRange q).map (Fin.natAdd d)).length + 2 ≤ 3 * X := by
      simp only [liftPairs, List.length_map, List.length_finRange]; dsimp only [X]; omega
    calc (pointStabChainP (d + q) liftPairs _).cost O
        ≤ Kp * (d + q + liftPairs.length + ((List.finRange q).map (Fin.natAdd d)).length + 2) ^ Kp :=
          hKp (d + q) liftPairs _
      _ ≤ Kp * (3 * X) ^ Kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = (Kp * 3 ^ Kp) * X ^ Kp := by rw [mul_pow]; ring
      _ ≤ (Kp * 3 ^ Kp) * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKp_C)
  set kStab := (pointStabChainP (d + q) liftPairs ((List.finRange q).map (Fin.natAdd d))).run O
  have hkStab_len : kStab.length ≤ (d + q) * (d + q) :=
    (pointStabChainP_spec O (d + q) liftPairs ((List.finRange q).map (Fin.natAdd d))).2
  have hc2 : (simsReduceP (kStab.map (fstPerm d q))).cost O ≤ (Kr * 9 ^ Kr) * X ^ C := by
    have hdq : d + q ≤ 2 * X := by dsimp only [X]; omega
    have hk_sq : kStab.length ≤ 4 * (X * X) := by
      calc kStab.length ≤ (d + q) * (d + q) := hkStab_len
        _ ≤ (2 * X) * (2 * X) := Nat.mul_le_mul hdq hdq
        _ = 4 * (X * X) := by ring
    have hX_sq : X ≤ X * X := Nat.le_mul_of_pos_right X hX1
    have h2_sq : 2 ≤ X * X := by nlinarith
    have harg : d + (kStab.map (fstPerm d q)).length + 2 ≤ 9 * (X * X) := by
      simp only [List.length_map]; omega
    calc (simsReduceP (kStab.map (fstPerm d q))).cost O
        ≤ Kr * (d + (kStab.map (fstPerm d q)).length + 2) ^ Kr := hKr d _
      _ ≤ Kr * (9 * (X * X)) ^ Kr := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = (Kr * 9 ^ Kr) * (X ^ 2) ^ Kr := by rw [mul_pow, ← sq]; ring
      _ = (Kr * 9 ^ Kr) * X ^ (2 * Kr) := by rw [← pow_mul]
      _ ≤ (Kr * 9 ^ Kr) * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 h2Kr_C)
  dsimp only [computeBlockKernelP]
  rw [Prog.cost_bind]
  have hcoeff : Kp * 3 ^ Kp + Kr * 9 ^ Kr ≤ C := by dsimp only [C]; omega
  calc _ ≤ (Kp * 3 ^ Kp + Kr * 9 ^ Kr) * X ^ C := by nlinarith
    _ ≤ C * X ^ C := Nat.mul_le_mul_right _ hcoeff

end BlockKernel

/-! ## 3. Algebraic, candidate-size & exponential-sum inequalities -/

section Helpers

theorem valid_of_genGroup_eq {r : ℕ} {target : SimpleTarget}
    {gGens gGens' : List (Perm (Fin r))} (heq : genGroup gGens = genGroup gGens')
    {cand : SimpleQuotCand r target} (hV : cand.Valid gGens) :
    cand.Valid gGens' := by
  rcases hV with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨h1, ?_, ?_, h4, ?_, h6, h7, ?_, h9⟩
  · rwa [← heq]
  · intro g hg k hk; exact h3 g (heq ▸ hg) k hk
  · rwa [← heq]
  · intro g hg; exact h8 g (heq ▸ hg)

theorem primitiveSimpleQuotientsP_diag_len_le (O : GOracle) (q : ℕ)
    (gGens : List (Perm (Fin q))) (target : SimpleTarget) :
    ∀ cand ∈ (primitiveSimpleQuotientsP q gGens target).run O,
      cand.diagGens.length ≤ gGens.length + q * q + 2 := by
  dsimp only [primitiveSimpleQuotientsP]
  by_cases hq : q < 5
  · rw [dite_eq_left hq, Prog.run_pure']
    intro cand hc; cases hc
  · rw [dite_eq_right hq, Prog.run_bind, run_groupOrderP]
    by_cases hg : q.factorial ≤ 2 * Nat.card (genGroup gGens)
    · rw [dite_eq_left hg]
      by_cases heq : 2 * Nat.card (genGroup gGens) = q.factorial
      · rw [dite_eq_left heq]
        cases target with
        | alt m =>
          dsimp only [giantSimpleQuotientsP]
          rw [dite_eq_left (by omega : 5 ≤ q)]
          by_cases hqm : q = m
          · rw [dite_eq_left hqm, Prog.run_pure']
            intro cand hc
            simp only [List.mem_singleton] at hc
            subst hc
            simp [giantAltCand]
            omega
          · rw [dite_eq_right hqm, Prog.run_pure']
            intro cand hc; cases hc
        | order B =>
          dsimp only [giantSimpleQuotientsP]
          by_cases hcond : 5 ≤ q ∧ 60 ≤ B ∧ 2 * B = q.factorial
          · rw [dite_eq_left hcond, Prog.run_bind, Prog.run_pure']
            cases hopt : (checkTargetSelfP q gGens (.order B) B).run O with
            | none => simp
            | some c =>
              intro cand hc
              simp only [List.mem_singleton] at hc
              subst hc
              exact (checkTargetSelfP_sound O hopt).2.2.trans (by omega)
          · rw [dite_eq_right hcond, Prog.run_pure']
            intro cand hc; cases hc
      · rw [dite_eq_right heq, Prog.run_pure']
        intro cand hc; cases hc
    · rw [dite_eq_right hg]
      by_cases hcap : Nat.card (genGroup gGens) ≤ 4 ^ q
      · rw [dite_eq_left hcap]
        have hV := (smallGroupSimpleQuotientsP_sound_and_count O (2 * q + 1) q gGens target (4 ^ q)).1
        intro cand hc
        exact (hV cand hc).2
      · rw [dite_eq_right hcap, Prog.run_pure']
        intro cand hc; cases hc

theorem div_two_sum_le : ∀ l : List ℕ, (l.map (· / 2)).sum ≤ l.sum / 2
  | [] => by simp
  | a :: l => by
    have ih := div_two_sum_le l
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem two_pow_sum_ge_two {C : ℕ} (hC : 2 ≤ C) :
    ∀ l : List ℕ, 2 ≤ l.length → (∀ x ∈ l, 2 ≤ x) →
      2 * (l.map fun x => 2 ^ (C * x)).sum ≤ 2 ^ (C * l.sum - 1)
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | [x, y], _, hmem => by
    have hx : 2 ≤ x := hmem x List.mem_cons_self
    have hy : 2 ≤ y := hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hCx : C * x ≤ C * (x + y) - 3 := by
      have hCy4 : 4 ≤ C * y := by nlinarith
      rw [Nat.mul_add]; omega
    have hCy : C * y ≤ C * (x + y) - 3 := by
      have hCx4 : 4 ≤ C * x := by nlinarith
      rw [Nat.mul_add]; omega
    have h1 : 2 ^ (C * x) ≤ 2 ^ (C * (x + y) - 3) := Nat.pow_le_pow_right (by omega) hCx
    have h2 : 2 ^ (C * y) ≤ 2 ^ (C * (x + y) - 3) := Nat.pow_le_pow_right (by omega) hCy
    have hsum4 : 4 ≤ C * (x + y) := by nlinarith
    have hpow : 2 * (2 ^ (C * (x + y) - 3) + 2 ^ (C * (x + y) - 3)) = 2 ^ (C * (x + y) - 1) := by
      have hexp : C * (x + y) - 1 = C * (x + y) - 3 + 2 := by omega
      rw [hexp, pow_add]
      ring
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith
  | x :: y :: z :: rest, _, hmem => by
    have htail : 2 ≤ (y :: z :: rest).length := by simp
    have hmem_tail : ∀ w ∈ y :: z :: rest, 2 ≤ w := fun w hw => hmem w (List.mem_cons_of_mem _ hw)
    have ih := two_pow_sum_ge_two hC (y :: z :: rest) htail hmem_tail
    have hx : 2 ≤ x := hmem x List.mem_cons_self
    have hts : 4 ≤ (y :: z :: rest).sum := by
      have hy : 2 ≤ y := hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
      have hz : 2 ≤ z := hmem z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [List.sum_cons]; omega
    have hCts : 8 ≤ C * (y :: z :: rest).sum := by nlinarith
    have hCx_pos : 4 ≤ C * x := by nlinarith
    set S := (y :: z :: rest).sum
    have h1 : C * x + 1 ≤ C * (x + S) - 2 := by rw [Nat.mul_add]; omega
    have h2 : C * S ≤ C * (x + S) - 2 := by rw [Nat.mul_add]; omega
    have hp1 : 2 * 2 ^ (C * x) ≤ 2 ^ (C * (x + S) - 2) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) h1
    have hp2 : 2 * ((y :: z :: rest).map fun w => 2 ^ (C * w)).sum ≤ 2 ^ (C * (x + S) - 2) := by
      calc 2 * ((y :: z :: rest).map fun w => 2 ^ (C * w)).sum
          ≤ 2 ^ (C * S - 1) := ih
        _ ≤ 2 ^ (C * S) := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        _ ≤ 2 ^ (C * (x + S) - 2) := Nat.pow_le_pow_right (by omega) h2
    have hpow : 2 * 2 ^ (C * (x + S) - 2) = 2 ^ (C * (x + S) - 1) := by
      have hexp : C * (x + S) - 1 = C * (x + S) - 2 + 1 := by omega
      rw [hexp, pow_succ]
      ring
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    change 2 * (2 ^ (C * x) + ((y :: z :: rest).map fun w => 2 ^ (C * w)).sum) ≤
      2 ^ (C * (x + S) - 1)
    omega

theorem nat_two_pow_sum_le {C d : ℕ} (hC : 2 ≤ C) (_hd : 2 ≤ d)
    (l : List ℕ) (hge : ∀ x ∈ l, 2 ≤ x) (hlt : ∀ x ∈ l, x < d) (hsum : l.sum ≤ d) :
    2 * (l.map fun x => 2 ^ (C * x)).sum ≤ 2 ^ (C * d) := by
  by_cases hlen : 2 ≤ l.length
  · have h := two_pow_sum_ge_two hC l hlen hge
    have hexp : C * l.sum - 1 ≤ C * d := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left C hsum)
    exact h.trans (Nat.pow_le_pow_right (by omega) hexp)
  · cases l with
    | nil => simp
    | cons x l' =>
      cases l' with
      | nil =>
        have hx_lt : x < d := hlt x List.mem_cons_self
        have hexp : C * x + 1 ≤ C * d := by
          have : x + 1 ≤ d := hx_lt
          calc C * x + 1 ≤ C * x + C := by omega
            _ = C * (x + 1) := (Nat.mul_succ C x).symm
            _ ≤ C * d := Nat.mul_le_mul_left C this
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        calc 2 * 2 ^ (C * x) = 2 ^ (C * x + 1) := (pow_succ' 2 (C * x)).symm
          _ ≤ 2 ^ (C * d) := Nat.pow_le_pow_right (by omega) hexp
      | cons y rest =>
        exfalso; apply hlen; simp

end Helpers

end GaloisGroups.E2E.Primitive.SimpleQuotients
