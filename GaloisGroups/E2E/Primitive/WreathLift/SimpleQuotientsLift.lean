import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsPullback
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsSmall
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsConj

/-!
# Extending Normal-Subgroup Simple Quotients (`liftNormalSimpleQuotP`)

Given `K = ⟨kGens⟩ ≤ G = ⟨gGens⟩ ≤ Perm (Fin d)` (`K ◁ G`) and `subK : SimpleQuotCand d target`
valid on `kGens`, `liftNormalSimpleQuotP` checks whether the `K`-quotient extends to `G →* S`
and returns the unique extended `SimpleQuotCand d target` on `G` when it does.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Helper lemmas for `PairStableElt` & coordinate projections -/

section Helpers

private lemma siftLeftListP_run_length (O : GOracle) (a b : ℕ)
    (dg : List (Perm (Fin (a + b)))) (u : List (Perm (Fin a))) :
    ((siftLeftListP a b dg u).run O).length = u.length := by
  simp [siftLeftListP, Prog.run_bind, Prog.run_mapM]

private lemma fstPerm_eq_one_mem_stab {d t : ℕ} {p : Perm (Fin (d + t))}
    (hp : PairStableElt d t p) (hfst : fstPerm d t p = 1) :
    p ∈ ⨅ x ∈ (List.finRange d).map (Fin.castAdd t),
      MulAction.stabilizer (Perm (Fin (d + t))) x := by
  rw [Subgroup.mem_iInf]
  intro x
  rw [Subgroup.mem_iInf]
  intro hx
  rcases List.mem_map.1 hx with ⟨i, _, rfl⟩
  change p (Fin.castAdd t i) = Fin.castAdd t i
  have hinv := pairPerm_fst_snd_eq hp
  have h0 := congrFun (congrArg DFunLike.coe hinv) (Fin.castAdd t i)
  rw [pairPerm_castAdd, hfst, Perm.one_apply] at h0
  exact h0.symm

private lemma sndPerm_eq_one_iff_mem_stab {d t : ℕ} {p : Perm (Fin (d + t))}
    (hp : PairStableElt d t p) :
    sndPerm d t p = 1 ↔
      p ∈ ⨅ y ∈ (List.finRange t).map (Fin.natAdd d),
        MulAction.stabilizer (Perm (Fin (d + t))) y := by
  have hmap : ∀ j : Fin t, Fin.natAdd d (sndPerm d t p j) = p (Fin.natAdd d j) := by
    intro j
    have hinv := pairPerm_fst_snd_eq hp
    have h0 := congrFun (congrArg DFunLike.coe hinv) (Fin.natAdd d j)
    rw [pairPerm_natAdd] at h0
    exact h0
  constructor
  · intro hsnd
    rw [Subgroup.mem_iInf]
    intro y
    rw [Subgroup.mem_iInf]
    intro hy
    rcases List.mem_map.1 hy with ⟨j, _, rfl⟩
    change p (Fin.natAdd d j) = Fin.natAdd d j
    rw [← hmap j, hsnd, Perm.one_apply]
  · intro hmem
    rw [Subgroup.mem_iInf] at hmem
    ext j
    have hj := hmem (Fin.natAdd d j)
    rw [Subgroup.mem_iInf] at hj
    have hfix : p (Fin.natAdd d j) = Fin.natAdd d j :=
      hj (List.mem_map_of_mem (List.mem_finRange j))
    rw [← hmap j] at hfix
    have hval := congrArg Fin.val hfix
    simpa [Perm.one_apply] using hval

private lemma fstPerm_mem_genGroup {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
    (hStab : ∀ p ∈ dg, PairStableElt a b p) {p : Perm (Fin (a + b))} (hp : p ∈ genGroup dg) :
    fstPerm a b p ∈ genGroup (dg.map (fstPerm a b)) := by
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx => exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
  | one => rw [fstPerm_one]; exact (genGroup _).one_mem
  | mul x y hx hy ihx ihy =>
    rw [fstPerm_mul (pairStableElt_genGroup hStab x hx) (pairStableElt_genGroup hStab y hy)]
    exact (genGroup _).mul_mem ihx ihy
  | inv x hx ihx =>
    rw [fstPerm_inv (pairStableElt_genGroup hStab x hx)]
    exact (genGroup _).inv_mem ihx

private lemma sndPerm_mem_genGroup {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
    (hStab : ∀ p ∈ dg, PairStableElt a b p) {p : Perm (Fin (a + b))} (hp : p ∈ genGroup dg) :
    sndPerm a b p ∈ genGroup (dg.map (sndPerm a b)) := by
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx => exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
  | one => rw [sndPerm_one]; exact (genGroup _).one_mem
  | mul x y hx hy ihx ihy =>
    rw [sndPerm_mul (pairStableElt_genGroup hStab x hx) (pairStableElt_genGroup hStab y hy)]
    exact (genGroup _).mul_mem ihx ihy
  | inv x hx ihx =>
    rw [sndPerm_inv (pairStableElt_genGroup hStab x hx)]
    exact (genGroup _).inv_mem ihx

private lemma exists_fstPerm_eq_mem_genGroup {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
    (hStab : ∀ p ∈ dg, PairStableElt a b p) {g : Perm (Fin a)}
    (hg : g ∈ genGroup (dg.map (fstPerm a b))) :
    ∃ p ∈ genGroup dg, fstPerm a b p = g := by
  unfold genGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
    exact ⟨p, mem_genGroup_of_mem hp, rfl⟩
  | one => exact ⟨1, (genGroup dg).one_mem, fstPerm_one a b⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨px, hpx, rfl⟩ := ihx
    obtain ⟨py, hpy, rfl⟩ := ihy
    exact ⟨px * py, (genGroup dg).mul_mem hpx hpy,
      fstPerm_mul (pairStableElt_genGroup hStab px hpx)
        (pairStableElt_genGroup hStab py hpy)⟩
  | inv x _ ihx =>
    obtain ⟨px, hpx, rfl⟩ := ihx
    exact ⟨px⁻¹, (genGroup dg).inv_mem hpx,
      fstPerm_inv (pairStableElt_genGroup hStab px hpx)⟩

end Helpers

/-! ## 2. Normal quotient extension (`liftNormalSimpleQuotP`) -/

section NormalLift

/-- Compute the inner-automorphism image `u_g ∈ S` induced by conjugating `kGens` by `g`. -/
def liftStepP (d : ℕ) (target : SimpleTarget) (kGens : List (Perm (Fin d)))
    (subK : SimpleQuotCand d target) (sGens kImgs : List (Perm (Fin target.qDeg)))
    (g : Perm (Fin d)) : GProg (Option (Perm (Fin target.qDeg))) := do
  let t := target.qDeg
  let conjGens := kGens.map fun k => g * k * g⁻¹
  let bList ← siftLeftListP d t subK.diagGens conjGens
  findConjPermP target sGens kImgs bList

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.liftStepP

/-- Lift a simple-quotient candidate `subK` from `K = ⟨kGens⟩ ◁ G = ⟨gGens⟩` uniquely to `G`. -/
def liftNormalSimpleQuotP (d : ℕ) (gGens kGens : List (Perm (Fin d)))
    (target : SimpleTarget) (subK : SimpleQuotCand d target) :
    GProg (Option (SimpleQuotCand d target)) := do
  let t := target.qDeg
  let kImgs ← siftLeftListP d t subK.diagGens kGens
  let sGens := subK.diagGens.map (sndPerm d t)
  let uOpts ← gGens.mapM (liftStepP d target kGens subK sGens kImgs)
  match collectSome? uOpts with
  | none => pure none
  | some uList =>
    let rawDiag := List.zipWith pairPerm gGens uList ++ subK.diagGens
    let gKer ← pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))
    if (gKer.map (sndPerm d t)).all (· == 1) then
      let kStab ← pointStabChainP (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))
      let kerGens ← simsReduceP (kStab.map (fstPerm d t))
      let diagGens := List.zipWith pairPerm gGens uList ++ kerGens.map fun k => pairPerm k 1
      pure (some ⟨kerGens, diagGens⟩)
    else
      pure none

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.liftNormalSimpleQuotP

theorem liftNormalSimpleQuotP_sound (O : GOracle) {d : ℕ}
    {gGens kGens : List (Perm (Fin d))} {target : SimpleTarget}
    {subK cand : SimpleQuotCand d target}
    (hK_le : genGroup kGens ≤ genGroup gGens)
    (hSub : subK.Valid kGens)
    (hres : (liftNormalSimpleQuotP d gGens kGens target subK).run O = some cand) :
    cand.Valid gGens ∧
      genGroup cand.kerGens ⊓ genGroup kGens = genGroup subK.kerGens ∧
      cand.diagGens.length ≤ gGens.length + d * d := by
  set t := target.qDeg
  set sGens := subK.diagGens.map (sndPerm d t)
  set kImgs := (siftLeftListP d t subK.diagGens kGens).run O
  set uOpts := (gGens.mapM (liftStepP d target kGens subK sGens kImgs)).run O
  dsimp only [liftNormalSimpleQuotP] at hres
  rw [Prog.run_bind, Prog.run_bind] at hres
  cases hcol : collectSome? uOpts with
  | none =>
    rw [hcol] at hres
    simp only [Prog.run_pure'] at hres
    cases hres
  | some uList =>
    rw [hcol] at hres
    dsimp only at hres
    rw [Prog.run_bind] at hres
    set rawDiag := List.zipWith pairPerm gGens uList ++ subK.diagGens
    set gKer := (pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))).run O
    by_cases hgker : (gKer.map (sndPerm d t)).all (· == 1) = true
    · rw [ite_eq_left hgker, Prog.run_bind, Prog.run_bind, run_simsReduceP, Prog.run_pure'] at hres
      simp only [Option.some.injEq] at hres
      set kStab := (pointStabChainP (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))).run O
      set kerGens := (simsReduceP (kStab.map (fstPerm d t))).run O
      set diagGens := List.zipWith pairPerm gGens uList ++ kerGens.map fun k => pairPerm k 1
      have hcand_eq : cand = ⟨kerGens, diagGens⟩ := by
        simpa [kerGens, diagGens, run_simsReduceP] using hres.symm
      rw [hcand_eq]
      have huOpts_map : uOpts = uList.map some := (collectSome?_eq_some_iff uOpts uList).1 hcol
      have hlen_u : uList.length = gGens.length := by
        have huLen : uOpts.length = gGens.length := by simp [uOpts, Prog.run_mapM]
        rw [huOpts_map, List.length_map] at huLen
        exact huLen
      have hu_mem : ∀ u ∈ uList, u ∈ genGroup sGens := by
        intro u hu
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
        have hi_g : i < gGens.length := by omega
        have hstep_i : (liftStepP d target kGens subK sGens kImgs gGens[i]).run O = some uList[i] := by
          have hmapM : uOpts = gGens.map fun g =>
              (liftStepP d target kGens subK sGens kImgs g).run O := by
            simp [uOpts, Prog.run_mapM]
          have hopt := congrArg (fun l : List (Option (Perm (Fin t))) => l[i]?) huOpts_map
          rw [hmapM, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi_g,
            List.getElem?_eq_getElem hi, Option.map_some, Option.map_some, Option.some.injEq] at hopt
          exact hopt
        dsimp only [liftStepP] at hstep_i
        rw [Prog.run_bind] at hstep_i
        cases target with
        | alt m =>
          have hsnd := findConjPermAltP_sound O hstep_i
          have hAlt : genGroup sGens = alternatingGroup (Fin m) := hSub.2.2.2.2.2.2.2.2.2
          rw [hAlt]
          exact hsnd.2.2.1
        | order B =>
          have hcard : Nat.card (genGroup sGens) ≤ B := hSub.2.2.2.2.2.2.2.2.2.1.le
          have hsnd := findConjPermOrderP_sound O hcard hstep_i
          exact hsnd.2.2.1
      have hraw_stab : ∀ p ∈ rawDiag, PairStableElt d t p := by
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · rw [zipWith_eq_map_zip, List.mem_map] at hp
          rcases hp with ⟨pr, _, rfl⟩
          exact pairStableElt_pairPerm pr.1 pr.2
        · exact hSub.2.2.2.1 p hp
      have hraw_fst : genGroup (rawDiag.map (fstPerm d t)) = genGroup gGens := by
        have hzip_fst : (List.zipWith pairPerm gGens uList).map (fstPerm d t) = gGens := by
          rw [zipWith_eq_map_zip, List.map_map]
          calc (List.zip gGens uList).map (fstPerm d t ∘ fun pr => pairPerm pr.1 pr.2)
              = (List.zip gGens uList).map Prod.fst := List.map_congr_left fun pr _ => by
                change fstPerm d t (pairPerm pr.1 pr.2) = pr.1; exact fstPerm_pairPerm pr.1 pr.2
            _ = gGens := List.map_fst_zip (by omega)
        simp only [rawDiag, List.map_append, hzip_fst]
        apply le_antisymm
        · rw [genGroup_le_iff]
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact mem_genGroup_of_mem hx
          · have hkx : x ∈ genGroup (subK.diagGens.map (fstPerm d t)) := mem_genGroup_of_mem hx
            rw [hSub.2.2.2.2.1] at hkx
            exact hK_le hkx
        · rw [genGroup_le_iff]
          intro x hx
          exact mem_genGroup_of_mem (List.mem_append_left _ hx)
      have hraw_snd : genGroup (rawDiag.map (sndPerm d t)) = genGroup sGens := by
        have hzip_snd : (List.zipWith pairPerm gGens uList).map (sndPerm d t) = uList := by
          rw [zipWith_eq_map_zip, List.map_map]
          calc (List.zip gGens uList).map (sndPerm d t ∘ fun pr => pairPerm pr.1 pr.2)
              = (List.zip gGens uList).map Prod.snd := List.map_congr_left fun pr _ => by
                change sndPerm d t (pairPerm pr.1 pr.2) = pr.2; exact sndPerm_pairPerm pr.1 pr.2
            _ = uList := List.map_snd_zip (by omega)
        simp only [rawDiag, List.map_append, hzip_snd]
        apply le_antisymm
        · rw [genGroup_le_iff]
          intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · exact hu_mem y hy
          · exact mem_genGroup_of_mem hy
        · rw [genGroup_le_iff]
          intro y hy
          exact mem_genGroup_of_mem (List.mem_append_right _ hy)
      have hgker_spec := pointStabChainP_spec O (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))
      have hgraph_raw : ∀ p ∈ genGroup rawDiag, fstPerm d t p = 1 → sndPerm d t p = 1 := by
        have hgker_triv : ∀ w ∈ genGroup gKer, sndPerm d t w = 1 := by
          intro w hw
          have hgker_le : ∀ z, z ∈ genGroup gKer → z ∈ genGroup rawDiag := by
            intro z hz
            change z ∈ genGroup ((pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))).run O) at hz
            rw [hgker_spec.1] at hz
            exact hz.1
          induction hw using Subgroup.closure_induction with
          | mem u hu =>
            have hall := List.all_eq_true.1 hgker (sndPerm d t u) (List.mem_map_of_mem hu)
            simpa [beq_iff_eq] using hall
          | one => exact sndPerm_one d t
          | mul x y hx hy ihx ihy =>
            rw [sndPerm_mul (pairStableElt_genGroup hraw_stab x (hgker_le x hx))
              (pairStableElt_genGroup hraw_stab y (hgker_le y hy)), ihx, ihy, mul_one]
          | inv x hx ihx =>
            rw [sndPerm_inv (pairStableElt_genGroup hraw_stab x (hgker_le x hx)), ihx, inv_one]
        intro p hp hfst
        have hp_stab : PairStableElt d t p := pairStableElt_genGroup hraw_stab p hp
        have hp_inf := fstPerm_eq_one_mem_stab hp_stab hfst
        have hp_gker : p ∈ genGroup gKer := by
          change p ∈ genGroup ((pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))).run O)
          rw [hgker_spec.1]
          exact ⟨hp, hp_inf⟩
        exact hgker_triv p hp_gker
      have hkStab_spec := pointStabChainP_spec O (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))
      have hsims_ker := simsReduceP_spec O (kStab.map (fstPerm d t))
      have hker_len : kerGens.length ≤ d * d := hsims_ker.2
      have hker_iff : ∀ g : Perm (Fin d), g ∈ genGroup kerGens ↔
          g ∈ genGroup gGens ∧ pairPerm g 1 ∈ genGroup rawDiag := by
        have hker_eq : genGroup kerGens = genGroup (kStab.map (fstPerm d t)) := by
          simpa [kerGens, run_simsReduceP] using hsims_ker.1
        rw [hker_eq]
        intro g
        constructor
        · intro hg
          unfold genGroup at hg
          induction hg using Subgroup.closure_induction with
          | mem x hx =>
            rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
            have hp' : p ∈ genGroup rawDiag ⊓ ⨅ y ∈ (List.finRange t).map (Fin.natAdd d),
                MulAction.stabilizer (Perm (Fin (d + t))) y := by
              have hp_gen : p ∈ genGroup kStab := mem_genGroup_of_mem hp
              change p ∈ genGroup ((pointStabChainP (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))).run O) at hp_gen
              rwa [hkStab_spec.1] at hp_gen
            have hp_raw : p ∈ genGroup rawDiag := hp'.1
            have hp_stab : PairStableElt d t p := pairStableElt_genGroup hraw_stab p hp_raw
            have hp_snd : sndPerm d t p = 1 := (sndPerm_eq_one_iff_mem_stab hp_stab).2 hp'.2
            have hpfst_mem : fstPerm d t p ∈ genGroup gGens := by
              rw [← hraw_fst]; exact fstPerm_mem_genGroup hraw_stab hp_raw
            have hp_eq : pairPerm (fstPerm d t p) 1 = p := by
              rw [← hp_snd]; exact pairPerm_fst_snd_eq hp_stab
            exact ⟨hpfst_mem, hp_eq.symm ▸ hp_raw⟩
          | one =>
            rw [pairPerm_one]
            exact ⟨(genGroup gGens).one_mem, (genGroup rawDiag).one_mem⟩
          | mul x y _ _ ihx ihy =>
            refine ⟨(genGroup gGens).mul_mem ihx.1 ihy.1, ?_⟩
            rw [show (1 : Perm (Fin t)) = 1 * 1 from (mul_one 1).symm, pairPerm_mul]
            exact (genGroup rawDiag).mul_mem ihx.2 ihy.2
          | inv x _ ihx =>
            refine ⟨(genGroup gGens).inv_mem ihx.1, ?_⟩
            rw [show (1 : Perm (Fin t)) = 1⁻¹ from inv_one.symm, pairPerm_inv]
            exact (genGroup rawDiag).inv_mem ihx.2
        · rintro ⟨_, hp_mem⟩
          have hp_stab : PairStableElt d t (pairPerm g 1) := pairStableElt_pairPerm g 1
          have hp_inf : pairPerm g 1 ∈ ⨅ y ∈ (List.finRange t).map (Fin.natAdd d),
              MulAction.stabilizer (Perm (Fin (d + t))) y :=
            (sndPerm_eq_one_iff_mem_stab hp_stab).1 (sndPerm_pairPerm g 1)
          have hp_kstab : pairPerm g 1 ∈ genGroup kStab := by
            change pairPerm g 1 ∈ genGroup ((pointStabChainP (d + t) rawDiag _).run O)
            rw [hkStab_spec.1]
            exact ⟨hp_mem, hp_inf⟩
          have hkStab_raw : ∀ w ∈ kStab, PairStableElt d t w := fun w hw => by
            have hle : genGroup kStab ≤ genGroup rawDiag := by
              change genGroup ((pointStabChainP (d + t) rawDiag _).run O) ≤ genGroup rawDiag
              rw [hkStab_spec.1]; exact inf_le_left
            exact pairStableElt_genGroup hraw_stab w (hle (mem_genGroup_of_mem hw))
          have hfst_in := fstPerm_mem_genGroup hkStab_raw hp_kstab
          rwa [fstPerm_pairPerm] at hfst_in
      have hker_le : genGroup kerGens ≤ genGroup gGens := fun g hg => (hker_iff g).1 hg |>.1
      have hker_norm : ∀ g ∈ genGroup gGens, ∀ k ∈ genGroup kerGens, g * k * g⁻¹ ∈ genGroup kerGens := by
        intro g hg k hk
        have hg' : g ∈ genGroup gGens := hg
        rw [← hraw_fst] at hg
        obtain ⟨pg, hpg_raw, hpg_fst⟩ := exists_fstPerm_eq_mem_genGroup hraw_stab hg
        have hpk_raw : pairPerm k 1 ∈ genGroup rawDiag := (hker_iff k).1 hk |>.2
        have hconj_raw : pg * pairPerm k 1 * pg⁻¹ ∈ genGroup rawDiag :=
          (genGroup rawDiag).mul_mem ((genGroup rawDiag).mul_mem hpg_raw hpk_raw)
            ((genGroup rawDiag).inv_mem hpg_raw)
        have hpg_stab := pairStableElt_genGroup hraw_stab pg hpg_raw
        have hconj_stab := pairStableElt_genGroup hraw_stab _ hconj_raw
        have hfst_eq : fstPerm d t (pg * pairPerm k 1 * pg⁻¹) = g * k * g⁻¹ := by
          rw [fstPerm_mul (pairStableElt_genGroup hraw_stab _ ((genGroup rawDiag).mul_mem hpg_raw hpk_raw))
            (pairStableElt_inv hpg_stab),
            fstPerm_mul hpg_stab (pairStableElt_pairPerm k 1), fstPerm_inv hpg_stab,
            fstPerm_pairPerm, hpg_fst]
        have hsnd_eq : sndPerm d t (pg * pairPerm k 1 * pg⁻¹) = 1 := by
          rw [sndPerm_mul (pairStableElt_genGroup hraw_stab _ ((genGroup rawDiag).mul_mem hpg_raw hpk_raw))
            (pairStableElt_inv hpg_stab),
            sndPerm_mul hpg_stab (pairStableElt_pairPerm k 1), sndPerm_inv hpg_stab,
            sndPerm_pairPerm]
          group
        have hconj_pair : pairPerm (g * k * g⁻¹) 1 ∈ genGroup rawDiag := by
          have h := pairPerm_fst_snd_eq hconj_stab
          rw [hfst_eq, hsnd_eq] at h
          exact h.symm ▸ hconj_raw
        exact (hker_iff _).2 ⟨(genGroup gGens).mul_mem ((genGroup gGens).mul_mem hg' (hker_le hk))
          ((genGroup gGens).inv_mem hg'), hconj_pair⟩
      have hdiag_stab : ∀ p ∈ diagGens, PairStableElt d t p := by
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · rw [zipWith_eq_map_zip, List.mem_map] at hp
          rcases hp with ⟨pr, _, rfl⟩
          exact pairStableElt_pairPerm pr.1 pr.2
        · rcases List.mem_map.1 hp with ⟨k, _, rfl⟩
          exact pairStableElt_pairPerm k 1
      have hdiag_le_raw : genGroup diagGens ≤ genGroup rawDiag := by
        rw [genGroup_le_iff]
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact mem_genGroup_of_mem (List.mem_append_left _ hp)
        · rcases List.mem_map.1 hp with ⟨k, hk, rfl⟩
          exact (hker_iff k).1 (mem_genGroup_of_mem hk) |>.2
      have hdiag_fst : genGroup (diagGens.map (fstPerm d t)) = genGroup gGens := by
        have hzip_fst : (List.zipWith pairPerm gGens uList).map (fstPerm d t) = gGens := by
          rw [zipWith_eq_map_zip, List.map_map]
          calc (List.zip gGens uList).map (fstPerm d t ∘ fun pr => pairPerm pr.1 pr.2)
              = (List.zip gGens uList).map Prod.fst := List.map_congr_left fun pr _ => by
                change fstPerm d t (pairPerm pr.1 pr.2) = pr.1; exact fstPerm_pairPerm pr.1 pr.2
            _ = gGens := List.map_fst_zip (by omega)
        have htail_fst : (kerGens.map fun k => pairPerm k 1).map (fstPerm d t) = kerGens := by
          rw [List.map_map]
          calc kerGens.map (fstPerm d t ∘ fun k => pairPerm k (1 : Perm (Fin t)))
              = kerGens.map id := List.map_congr_left fun k _ => by
                change fstPerm d t (pairPerm k 1) = k; exact fstPerm_pairPerm k 1
            _ = kerGens := List.map_id _
        simp only [diagGens, List.map_append, hzip_fst, htail_fst]
        apply le_antisymm
        · rw [genGroup_le_iff]
          intro g hg
          rcases List.mem_append.1 hg with hg | hg
          · exact mem_genGroup_of_mem hg
          · exact hker_le (mem_genGroup_of_mem hg)
        · rw [genGroup_le_iff]
          intro g hg
          exact mem_genGroup_of_mem (List.mem_append_left _ hg)
      have hdiag_graph : ∀ p ∈ genGroup diagGens, fstPerm d t p = 1 → sndPerm d t p = 1 :=
        fun p hp hfst => hgraph_raw p (hdiag_le_raw hp) hfst
      have hdiag_ker : ∀ k ∈ kerGens, pairPerm k 1 ∈ genGroup diagGens := fun k hk =>
        mem_genGroup_of_mem (List.mem_append_right _ (List.mem_map_of_mem hk))
      have hdiag_lift : ∀ g ∈ genGroup gGens, ∃ q : Perm (Fin t),
          pairPerm g q ∈ genGroup diagGens ∧ (q = 1 ↔ g ∈ genGroup kerGens) := by
        intro g hg
        rw [← hdiag_fst] at hg
        obtain ⟨p, hp, hpfst⟩ := exists_fstPerm_eq_mem_genGroup hdiag_stab hg
        have hp_stab := pairStableElt_genGroup hdiag_stab p hp
        refine ⟨sndPerm d t p, ?_, ?_⟩
        · rw [← hpfst, pairPerm_fst_snd_eq hp_stab]; exact hp
        · constructor
          · intro hq
            have hpg : pairPerm g 1 ∈ genGroup rawDiag := by
              rw [← hq, ← hpfst, pairPerm_fst_snd_eq hp_stab]
              exact hdiag_le_raw hp
            exact (hker_iff g).2 ⟨by rwa [← hdiag_fst], hpg⟩
          · intro hgk
            have hpg : pairPerm g 1 ∈ genGroup rawDiag := (hker_iff g).1 hgk |>.2
            have hp_raw : p ∈ genGroup rawDiag := hdiag_le_raw hp
            have hdiff : (pairPerm g 1)⁻¹ * p ∈ genGroup rawDiag :=
              (genGroup rawDiag).mul_mem ((genGroup rawDiag).inv_mem hpg) hp_raw
            have hdiff_fst : fstPerm d t ((pairPerm g 1)⁻¹ * p) = 1 := by
              rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm g 1)) hp_stab,
                fstPerm_inv (pairStableElt_pairPerm g 1), fstPerm_pairPerm, hpfst, inv_mul_cancel]
            have hdiff_snd := hgraph_raw _ hdiff hdiff_fst
            rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm g 1)) hp_stab,
              sndPerm_inv (pairStableElt_pairPerm g 1), sndPerm_pairPerm, inv_one, one_mul] at hdiff_snd
            exact hdiff_snd
      have hdiag_snd : genGroup (diagGens.map (sndPerm d t)) = genGroup sGens := by
        apply le_antisymm
        · rw [← hraw_snd, genGroup_le_iff]
          intro y hy
          rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩
          exact sndPerm_mem_genGroup hraw_stab (hdiag_le_raw (mem_genGroup_of_mem hp))
        · rw [genGroup_le_iff]
          intro s hs
          rcases List.mem_map.1 hs with ⟨pk, hpk, rfl⟩
          have hpk_stab := hSub.2.2.2.1 pk hpk
          have hpk_fst : fstPerm d t pk ∈ genGroup gGens := by
            apply hK_le
            rw [← hSub.2.2.2.2.1]
            exact mem_genGroup_of_mem (List.mem_map_of_mem hpk)
          obtain ⟨q, hq_diag, _⟩ := hdiag_lift (fstPerm d t pk) hpk_fst
          have hdiff : pk⁻¹ * pairPerm (fstPerm d t pk) q ∈ genGroup rawDiag :=
            (genGroup rawDiag).mul_mem
              ((genGroup rawDiag).inv_mem (mem_genGroup_of_mem (List.mem_append_right _ hpk)))
              (hdiag_le_raw hq_diag)
          have hdiff_fst : fstPerm d t (pk⁻¹ * pairPerm (fstPerm d t pk) q) = 1 := by
            rw [fstPerm_mul (pairStableElt_inv hpk_stab) (pairStableElt_pairPerm _ _),
              fstPerm_inv hpk_stab, fstPerm_pairPerm, inv_mul_cancel]
          have hdiff_snd := hgraph_raw _ hdiff hdiff_fst
          rw [sndPerm_mul (pairStableElt_inv hpk_stab) (pairStableElt_pairPerm _ _),
            sndPerm_inv hpk_stab, sndPerm_pairPerm] at hdiff_snd
          have hsq : sndPerm d t pk = q := inv_mul_eq_one.1 hdiff_snd
          rw [hsq]
          have hq_snd : sndPerm d t (pairPerm (fstPerm d t pk) q) ∈ genGroup (diagGens.map (sndPerm d t)) :=
            sndPerm_mem_genGroup hdiag_stab hq_diag
          simpa [sndPerm_pairPerm] using hq_snd
      have hmatches : MatchesTarget target (genGroup (diagGens.map (sndPerm d t))) := by
        rw [hdiag_snd]
        exact hSub.2.2.2.2.2.2.2.2
      have hvalid : SimpleQuotCand.Valid gGens ⟨kerGens, diagGens⟩ :=
        ⟨hker_len, hker_le, hker_norm, hdiag_stab, hdiag_fst, hdiag_graph, hdiag_ker, hdiag_lift, hmatches⟩
      refine ⟨hvalid, ?_, ?_⟩
      · apply le_antisymm
        · intro k ⟨hk_cand, hk_K⟩
          have hk_raw : pairPerm k 1 ∈ genGroup rawDiag := (hker_iff k).1 hk_cand |>.2
          obtain ⟨q, hq_sub, hq_iff⟩ := hSub.2.2.2.2.2.2.2.1 k hk_K
          have hdiff : (pairPerm k 1)⁻¹ * pairPerm k q ∈ genGroup rawDiag :=
            (genGroup rawDiag).mul_mem ((genGroup rawDiag).inv_mem hk_raw)
              (by
                have hle : genGroup subK.diagGens ≤ genGroup rawDiag := by
                  rw [genGroup_le_iff]; intro p hp; exact mem_genGroup_of_mem (List.mem_append_right _ hp)
                exact hle hq_sub)
          have hdiff_fst : fstPerm d t ((pairPerm k 1)⁻¹ * pairPerm k q) = 1 := by
            rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm k 1)) (pairStableElt_pairPerm k q),
              fstPerm_inv (pairStableElt_pairPerm k 1), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
          have hdiff_snd := hgraph_raw _ hdiff hdiff_fst
          rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm k 1)) (pairStableElt_pairPerm k q),
            sndPerm_inv (pairStableElt_pairPerm k 1), sndPerm_pairPerm, sndPerm_pairPerm,
            inv_one, one_mul] at hdiff_snd
          exact hq_iff.1 hdiff_snd
        · intro k hk
          have hk_K : k ∈ genGroup kGens := hSub.2.1 hk
          have hk_diag : pairPerm k 1 ∈ genGroup subK.diagGens := by
            obtain ⟨q, hq_sub, hq_iff⟩ := hSub.2.2.2.2.2.2.2.1 k hk_K
            have hq1 : q = 1 := hq_iff.2 hk
            rwa [hq1] at hq_sub
          have hk_raw : pairPerm k 1 ∈ genGroup rawDiag := by
            have hle : genGroup subK.diagGens ≤ genGroup rawDiag := by
              rw [genGroup_le_iff]; intro p hp; exact mem_genGroup_of_mem (List.mem_append_right _ hp)
            exact hle hk_diag
          exact ⟨(hker_iff k).2 ⟨hK_le hk_K, hk_raw⟩, hk_K⟩
      · simp only [diagGens, List.length_append, List.length_zipWith, List.length_map, hlen_u, min_self]
        omega
    · rw [ite_eq_right hgker, Prog.run_pure'] at hres; cases hres

theorem liftNormalSimpleQuotP_complete (O : GOracle) {d : ℕ}
    {gGens kGens : List (Perm (Fin d))} {target : SimpleTarget}
    {subK : SimpleQuotCand d target}
    (hK_le : genGroup kGens ≤ genGroup gGens)
    (hK_norm : ∀ g ∈ genGroup gGens, ∀ k ∈ genGroup kGens, g * k * g⁻¹ ∈ genGroup kGens)
    (hSub : subK.Valid kGens)
    (M : Subgroup (Perm (Fin d))) [(M.subgroupOf (genGroup gGens)).Normal]
    (hMG : M ≤ genGroup gGens) (hNotK : ¬ genGroup kGens ≤ M)
    (hTarg : IsSimpleNonabelianTarget target (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)))
    (hKerK : M ⊓ genGroup kGens = genGroup subK.kerGens) :
    ∃ cand, (liftNormalSimpleQuotP d gGens kGens target subK).run O = some cand ∧
      cand.Valid gGens ∧ genGroup cand.kerGens = M := by
  let G := genGroup gGens
  let K := genGroup kGens
  set t := target.qDeg
  set sGens := subK.diagGens.map (sndPerm d t)
  let S := genGroup sGens
  have hS_matches : MatchesTarget target S := hSub.2.2.2.2.2.2.2.2
  let ψFun : K → Perm (Fin t) := fun k => Classical.choose (hSub.2.2.2.2.2.2.2.1 k.1 k.2)
  have hψ_spec : ∀ k : K, pairPerm k.1 (ψFun k) ∈ genGroup subK.diagGens ∧
      (ψFun k = 1 ↔ k.1 ∈ genGroup subK.kerGens) :=
    fun k => Classical.choose_spec (hSub.2.2.2.2.2.2.2.1 k.1 k.2)
  have hψ_mem : ∀ k : K, ψFun k ∈ S := fun k => by
    have hmem := sndPerm_mem_genGroup hSub.2.2.2.1 (hψ_spec k).1
    rwa [sndPerm_pairPerm] at hmem
  let ψ : K →* S :=
    { toFun := fun k => ⟨ψFun k, hψ_mem k⟩
      map_one' := by
        apply Subtype.ext
        have h1 := (hψ_spec 1).1
        have := hSub.2.2.2.2.2.1 (pairPerm (1 : Perm (Fin d)) (ψFun 1)) h1 (fstPerm_pairPerm 1 (ψFun 1))
        rwa [sndPerm_pairPerm] at this
      map_mul' := fun k₁ k₂ => by
        apply Subtype.ext
        have hmul : pairPerm (k₁ * k₂).1 (ψFun k₁ * ψFun k₂) ∈ genGroup subK.diagGens := by
          change pairPerm (k₁.1 * k₂.1) (ψFun k₁ * ψFun k₂) ∈ genGroup subK.diagGens
          rw [pairPerm_mul]
          exact (genGroup subK.diagGens).mul_mem (hψ_spec k₁).1 (hψ_spec k₂).1
        have hdiff : (pairPerm (k₁ * k₂).1 (ψFun (k₁ * k₂)))⁻¹ *
            pairPerm (k₁ * k₂).1 (ψFun k₁ * ψFun k₂) ∈ genGroup subK.diagGens :=
          (genGroup subK.diagGens).mul_mem ((genGroup subK.diagGens).inv_mem (hψ_spec (k₁ * k₂)).1) hmul
        have hfst : fstPerm d t ((pairPerm (k₁ * k₂).1 (ψFun (k₁ * k₂)))⁻¹ *
            pairPerm (k₁ * k₂).1 (ψFun k₁ * ψFun k₂)) = 1 := by
          rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
            fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
        have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
        rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
          sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, sndPerm_pairPerm] at hsnd
        exact inv_mul_eq_one.1 hsnd }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨s, hs⟩
    obtain ⟨p, hp, hps⟩ : ∃ p ∈ genGroup subK.diagGens, sndPerm d t p = s := by
      have hs' : s ∈ genGroup (subK.diagGens.map (sndPerm d t)) := hs
      unfold genGroup at hs'
      induction hs' using Subgroup.closure_induction with
      | mem x hx =>
        rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
        exact ⟨p, mem_genGroup_of_mem hp, rfl⟩
      | one => exact ⟨1, (genGroup _).one_mem, sndPerm_one d t⟩
      | mul x y hx hy ihx ihy =>
        obtain ⟨px, hpx, rfl⟩ := ihx hx
        obtain ⟨py, hpy, rfl⟩ := ihy hy
        exact ⟨px * py, (genGroup _).mul_mem hpx hpy,
          sndPerm_mul (pairStableElt_genGroup hSub.2.2.2.1 px hpx)
            (pairStableElt_genGroup hSub.2.2.2.1 py hpy)⟩
      | inv x hx ihx =>
        obtain ⟨px, hpx, rfl⟩ := ihx hx
        exact ⟨px⁻¹, (genGroup _).inv_mem hpx,
          sndPerm_inv (pairStableElt_genGroup hSub.2.2.2.1 px hpx)⟩
    have hpk : fstPerm d t p ∈ K := by
      dsimp only [K]
      rw [← hSub.2.2.2.2.1]
      exact fstPerm_mem_genGroup hSub.2.2.2.1 hp
    refine ⟨⟨fstPerm d t p, hpk⟩, ?_⟩
    apply Subtype.ext
    have hdiff : (pairPerm (fstPerm d t p) (ψFun ⟨fstPerm d t p, hpk⟩))⁻¹ * p ∈ genGroup subK.diagGens :=
      (genGroup subK.diagGens).mul_mem
        ((genGroup subK.diagGens).inv_mem (hψ_spec ⟨fstPerm d t p, hpk⟩).1) hp
    have hfst : fstPerm d t ((pairPerm (fstPerm d t p) (ψFun ⟨fstPerm d t p, hpk⟩))⁻¹ * p) = 1 := by
      rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _))
        (pairStableElt_genGroup hSub.2.2.2.1 p hp),
        fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, inv_mul_cancel]
    have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
    rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _))
      (pairStableElt_genGroup hSub.2.2.2.1 p hp),
      sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, hps] at hsnd
    exact inv_mul_eq_one.1 hsnd
  let Q := G ⧸ M.subgroupOf G
  let πG : G →* Q := QuotientGroup.mk' (M.subgroupOf G)
  let ι : K →* G := Subgroup.inclusion hK_le
  let πK : K →* Q := πG.comp ι
  have hπK_norm : πK.range.Normal := by
    refine ⟨fun x hx q => ?_⟩
    rcases hx with ⟨k, rfl⟩
    rcases QuotientGroup.mk'_surjective (M.subgroupOf G) q with ⟨g, rfl⟩
    refine ⟨⟨g.1 * k.1 * g.1⁻¹, hK_norm g.1 g.2 k.1 k.2⟩, ?_⟩
    change πG ⟨g.1 * k.1 * g.1⁻¹, _⟩ = πG g * πG (ι k) * (πG g)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  have hπK_nontriv : πK.range ≠ ⊥ := by
    intro hbot
    apply hNotK
    intro k hk
    have hmem : πK ⟨k, hk⟩ ∈ (⊥ : Subgroup Q) := hbot ▸ ⟨⟨k, hk⟩, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    change QuotientGroup.mk (ι ⟨k, hk⟩) = (1 : Q) at hmem
    rw [QuotientGroup.eq_one_iff] at hmem
    exact hmem
  obtain ⟨hQ_simp, _⟩ := isSimpleNonabelianTarget_simple_and_perf target hTarg
  have hπK_top : πK.range = ⊤ :=
    (hQ_simp.eq_bot_or_eq_top_of_normal πK.range).resolve_left hπK_nontriv
  have hπK_surj : Function.Surjective πK := MonoidHom.range_eq_top.1 hπK_top
  have hker_eq : πK.ker = ψ.ker := by
    ext k
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    have h1 : πK k = 1 ↔ k.1 ∈ M := by
      change QuotientGroup.mk (ι k) = (1 : Q) ↔ k.1 ∈ M
      rw [QuotientGroup.eq_one_iff]
      rfl
    have h2 : ψ k = 1 ↔ k.1 ∈ genGroup subK.kerGens := by
      rw [Subtype.ext_iff]
      exact (hψ_spec k).2
    rw [h1, h2, ← hKerK]
    exact ⟨fun hm => ⟨hm, k.2⟩, fun hm => hm.1⟩
  let e1 := QuotientGroup.quotientKerEquivOfSurjective πK hπK_surj
  let e2 := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
  let e3 := QuotientGroup.quotientMulEquivOfEq hker_eq
  let α : Q ≃* S := e1.symm.trans (e3.trans e2)
  let Φ : G →* S := α.toMonoidHom.comp πG
  have hΦ_ext : ∀ k : K, Φ (ι k) = ψ k := fun k => by
    have hq : e1 (QuotientGroup.mk k) = πK k := rfl
    have he1 : e1.symm (πK k) = QuotientGroup.mk k := by
      rw [← hq]; exact e1.symm_apply_apply _
    have he2 : e2 (QuotientGroup.mk k) = ψ k := rfl
    have he3 : e3 (QuotientGroup.mk k) = QuotientGroup.mk k := rfl
    change α (πK k) = ψ k
    simp only [α, MulEquiv.trans_apply, he1, he3, he2]
  have hΦ_ker : ∀ g : G, Φ g = 1 ↔ g.1 ∈ M := fun g => by
    change α (πG g) = 1 ↔ g.1 ∈ M
    rw [map_eq_one_iff _ α.injective]
    change QuotientGroup.mk g = (1 : Q) ↔ g.1 ∈ M
    rw [QuotientGroup.eq_one_iff]
    rfl
  have hsift_eval : ∀ (l : List (Perm (Fin d))) (hl : ∀ x ∈ l, x ∈ K),
      (siftLeftListP d t subK.diagGens l).run O =
        l.pmap (fun x hx => (ψ ⟨x, hx⟩).1) hl := by
    intro l hl
    have hs := siftLeftListP_spec O subK.diagGens hSub.2.2.2.1 hSub.2.2.2.2.2.1
      (fun u hu => ⟨ψFun ⟨u, hl u hu⟩, (hψ_spec ⟨u, hl u hu⟩).1⟩)
    apply List.ext_getElem (by simpa [List.length_pmap] using hs.1)
    intro i hi1 hi2
    have hi_l : i < l.length := by simpa [List.length_pmap] using hi2
    have hmem := hs.2 ⟨i, hi_l⟩
    have hdiff : (pairPerm l[i] (ψFun ⟨l[i], hl l[i] (List.getElem_mem _)⟩))⁻¹ *
        pairPerm l[i] (((siftLeftListP d t subK.diagGens l).run O)[i]'hi1) ∈ genGroup subK.diagGens :=
      (genGroup subK.diagGens).mul_mem
        ((genGroup subK.diagGens).inv_mem (hψ_spec ⟨l[i], hl l[i] (List.getElem_mem _)⟩).1) hmem
    have hfst : fstPerm d t ((pairPerm l[i] (ψFun ⟨l[i], hl l[i] (List.getElem_mem _)⟩))⁻¹ *
        pairPerm l[i] (((siftLeftListP d t subK.diagGens l).run O)[i]'hi1)) = 1 := by
      rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
        fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
    have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
    rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
      sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, sndPerm_pairPerm] at hsnd
    have heq_v : ((siftLeftListP d t subK.diagGens l).run O)[i]'hi1 =
        ψFun ⟨l[i], hl l[i] (List.getElem_mem _)⟩ :=
      (inv_mul_eq_one.1 hsnd).symm
    rw [List.getElem_pmap]
    exact heq_v
  set kImgs := (siftLeftListP d t subK.diagGens kGens).run O
  have hkImgs_len : kImgs.length = kGens.length := by
    dsimp only [kImgs]
    rw [hsift_eval kGens (fun x hx => mem_genGroup_of_mem hx), List.length_pmap]
  have hkImgs_eq : ∀ (i : ℕ) (hi : i < kGens.length),
      kImgs[i]'(hkImgs_len.symm ▸ hi) = (ψ ⟨kGens[i], mem_genGroup_of_mem (List.getElem_mem _)⟩).1 := by
    intro i hi
    have heval := hsift_eval kGens (fun x hx => mem_genGroup_of_mem hx)
    have hidx : ∀ (l₁ l₂ : List (Perm (Fin t))) (heq : l₁ = l₂) (h1 : i < l₁.length) (h2 : i < l₂.length),
        l₁[i]'h1 = l₂[i]'h2 := fun _ _ heq h1 h2 => by subst heq; rfl
    exact (hidx _ _ heval (hkImgs_len.symm ▸ hi) (by simp; exact hi)).trans (by simp [List.getElem_pmap])
  have hkImgs_gen : genGroup kImgs = S := by
    apply le_antisymm
    · rw [genGroup_le_iff]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
      have hi_k : i < kGens.length := hkImgs_len ▸ hi
      rw [hkImgs_eq i hi_k]
      exact (ψ ⟨kGens[i], mem_genGroup_of_mem (List.getElem_mem _)⟩).2
    · rintro s hs
      obtain ⟨⟨k, hk⟩, hks⟩ := hψ_surj ⟨s, hs⟩
      have hs_eq : (ψ ⟨k, hk⟩).1 = s := congrArg Subtype.val hks
      rw [← hs_eq]
      have h_in_kImgs : ∀ (w : Perm (Fin d)) (hw : w ∈ K), (ψ ⟨w, hw⟩).1 ∈ genGroup kImgs := by
        intro w hw
        induction hw using Subgroup.closure_induction with
        | mem x hx =>
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
          have heq := hkImgs_eq i hi
          have hmem : kImgs[i]'(hkImgs_len.symm ▸ hi) ∈ genGroup kImgs :=
            mem_genGroup_of_mem (List.getElem_mem _)
          rwa [← heq]
        | one =>
          have h1 : (⟨1, K.one_mem⟩ : K) = 1 := rfl
          rw [h1, map_one]
          exact (genGroup kImgs).one_mem
        | mul x y hx hy ihx ihy =>
          change (ψ (⟨x, hx⟩ * ⟨y, hy⟩)).1 ∈ genGroup kImgs
          rw [map_mul]
          exact (genGroup kImgs).mul_mem ihx ihy
        | inv x hx ihx =>
          change (ψ (⟨x, hx⟩⁻¹)).1 ∈ genGroup kImgs
          rw [map_inv]
          exact (genGroup kImgs).inv_mem ihx
      exact h_in_kImgs k hk
  have hstep_g : ∀ (g : Perm (Fin d)) (hg : g ∈ G),
      (liftStepP d target kGens subK sGens kImgs g).run O = some (Φ ⟨g, hg⟩).1 := by
    intro g hg
    dsimp only [liftStepP]
    rw [Prog.run_bind]
    set conjGens := kGens.map fun k => g * k * g⁻¹
    have hconj_K : ∀ x ∈ conjGens, x ∈ K := by
      intro x hx
      rcases List.mem_map.1 hx with ⟨k, hk, rfl⟩
      exact hK_norm g hg k (mem_genGroup_of_mem hk)
    set bList := (siftLeftListP d t subK.diagGens conjGens).run O
    have hb_eq : bList = conjGens.pmap (fun x hx => (ψ ⟨x, hx⟩).1) hconj_K :=
      hsift_eval conjGens hconj_K
    have hlen_kb : kImgs.length = bList.length := by
      rw [hkImgs_len, hb_eq, List.length_pmap]; simp [conjGens]
    let u : Perm (Fin t) := (Φ ⟨g, hg⟩).1
    have hu_S : u ∈ S := (Φ ⟨g, hg⟩).2
    have hconj_rel : ∀ pr ∈ List.zip kImgs bList, u * pr.1 * u⁻¹ = pr.2 := by
      intro pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hi_k : i < kGens.length := by
        simp only [List.length_zip, hkImgs_len, ← hlen_kb] at hi; omega
      have h1 : (List.zip kImgs bList)[i].1 =
          (ψ ⟨kGens[i], mem_genGroup_of_mem (List.getElem_mem _)⟩).1 := by
        rw [List.getElem_zip]
        exact hkImgs_eq i hi_k
      have h2 : (List.zip kImgs bList)[i].2 =
          (ψ ⟨g * kGens[i] * g⁻¹, hK_norm g hg _ (mem_genGroup_of_mem (List.getElem_mem _))⟩).1 := by
        rw [List.getElem_zip]
        simp [bList, hb_eq, conjGens, List.getElem_pmap]
      rw [h1, h2]
      have hmul_id : ι ⟨g * kGens[i] * g⁻¹, hK_norm g hg _ (mem_genGroup_of_mem (List.getElem_mem _))⟩ =
          ⟨g, hg⟩ * ι ⟨kGens[i], mem_genGroup_of_mem (List.getElem_mem _)⟩ * ⟨g, hg⟩⁻¹ := by
        ext; rfl
      have hΦ_conj := congrArg Φ hmul_id
      rw [map_mul, map_mul, map_inv] at hΦ_conj
      rw [hΦ_ext, hΦ_ext] at hΦ_conj
      exact (congrArg Subtype.val hΦ_conj).symm
    cases target with
    | alt m =>
      have hu_alt : u ∈ alternatingGroup (Fin m) := by
        rw [← hS_matches.2]; exact hu_S
      have hk_alt : genGroup kImgs = alternatingGroup (Fin m) := by
        rw [hkImgs_gen, hS_matches.2]
      exact findConjPermAltP_complete O hS_matches.1 hlen_kb hk_alt hu_alt hconj_rel
    | order B =>
      exact findConjPermOrderP_complete O hlen_kb hS_matches hkImgs_gen hu_S hconj_rel
  let uList := gGens.pmap (fun g hg => (Φ ⟨g, hg⟩).1) (fun g hg => mem_genGroup_of_mem hg)
  have huOpts_eq : (gGens.mapM (liftStepP d target kGens subK sGens kImgs)).run O = uList.map some := by
    rw [Prog.run_mapM]
    apply List.ext_getElem (by simp [uList])
    intro i hi1 hi2
    have hi_g : i < gGens.length := by simpa using hi1
    simp only [List.getElem_map, uList, List.getElem_pmap]
    exact hstep_g gGens[i] (mem_genGroup_of_mem (List.getElem_mem _))
  have hcol_some : collectSome? ((gGens.mapM (liftStepP d target kGens subK sGens kImgs)).run O) =
      some uList :=
    (collectSome?_eq_some_iff _ uList).2 huOpts_eq
  let rawDiag := List.zipWith pairPerm gGens uList ++ subK.diagGens
  have hraw_stab : ∀ p ∈ rawDiag, PairStableElt d t p := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rw [zipWith_eq_map_zip, List.mem_map] at hp
      rcases hp with ⟨pr, _, rfl⟩
      exact pairStableElt_pairPerm pr.1 pr.2
    · exact hSub.2.2.2.1 p hp
  have hraw_Φ : ∀ p ∈ genGroup rawDiag, ∃ hg : fstPerm d t p ∈ G,
      sndPerm d t p = (Φ ⟨fstPerm d t p, hg⟩).1 := by
    intro p hp
    unfold genGroup at hp
    induction hp using Subgroup.closure_induction with
    | mem x hx =>
      rcases List.mem_append.1 hx with hx | hx
      · rw [zipWith_eq_map_zip, List.mem_map] at hx
        rcases hx with ⟨⟨g, u⟩, hgu, rfl⟩
        obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.1 hgu
        have hi_g : i < gGens.length := by simp [uList] at hi; exact hi
        have hu_eq : u = (Φ ⟨gGens[i], mem_genGroup_of_mem (List.getElem_mem _)⟩).1 := by
          have := congrArg Prod.snd hgi
          simpa [uList, List.getElem_zip, List.getElem_pmap] using this.symm
        have hg_eq : g = gGens[i] := by
          have := congrArg Prod.fst hgi
          simpa [uList, List.getElem_zip] using this.symm
        subst hg_eq
        rw [fstPerm_pairPerm, sndPerm_pairPerm, hu_eq]
        exact ⟨mem_genGroup_of_mem (List.getElem_mem hi_g), rfl⟩
      · have hx_stab := hSub.2.2.2.1 x hx
        have hxK : fstPerm d t x ∈ K := by
          dsimp only [K]; rw [← hSub.2.2.2.2.1]; exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
        refine ⟨hK_le hxK, ?_⟩
        have hdiff : (pairPerm (fstPerm d t x) (ψFun ⟨fstPerm d t x, hxK⟩))⁻¹ * x ∈
            genGroup subK.diagGens :=
          (genGroup subK.diagGens).mul_mem
            ((genGroup subK.diagGens).inv_mem (hψ_spec ⟨fstPerm d t x, hxK⟩).1)
            (mem_genGroup_of_mem hx)
        have hfst : fstPerm d t ((pairPerm (fstPerm d t x) (ψFun ⟨fstPerm d t x, hxK⟩))⁻¹ * x) = 1 := by
          rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) hx_stab,
            fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, inv_mul_cancel]
        have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
        rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) hx_stab,
          sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm] at hsnd
        have h1 : sndPerm d t x = (ψ ⟨fstPerm d t x, hxK⟩).1 :=
          (inv_mul_eq_one.1 hsnd).symm
        rw [h1, ← hΦ_ext ⟨fstPerm d t x, hxK⟩]
        rfl
    | one =>
      rw [fstPerm_one, sndPerm_one]
      refine ⟨G.one_mem, ?_⟩
      have h1 : Φ ⟨1, G.one_mem⟩ = 1 := map_one Φ
      exact (congrArg Subtype.val h1).symm
    | mul x y hx hy ihx ihy =>
      obtain ⟨hxG, hxs⟩ := ihx
      obtain ⟨hyG, hys⟩ := ihy
      have hx_s := pairStableElt_genGroup hraw_stab x hx
      have hy_s := pairStableElt_genGroup hraw_stab y hy
      rw [fstPerm_mul hx_s hy_s, sndPerm_mul hx_s hy_s]
      refine ⟨G.mul_mem hxG hyG, ?_⟩
      rw [hxs, hys]
      have hmul : Φ ⟨fstPerm d t x * fstPerm d t y, G.mul_mem hxG hyG⟩ =
          Φ ⟨fstPerm d t x, hxG⟩ * Φ ⟨fstPerm d t y, hyG⟩ := by
        change Φ (⟨fstPerm d t x, hxG⟩ * ⟨fstPerm d t y, hyG⟩) = _
        exact map_mul Φ _ _
      exact (congrArg Subtype.val hmul).symm
    | inv x hx ihx =>
      obtain ⟨hxG, hxs⟩ := ihx
      have hx_s := pairStableElt_genGroup hraw_stab x hx
      rw [fstPerm_inv hx_s, sndPerm_inv hx_s]
      refine ⟨G.inv_mem hxG, ?_⟩
      rw [hxs]
      have hinv : Φ ⟨(fstPerm d t x)⁻¹, G.inv_mem hxG⟩ = (Φ ⟨fstPerm d t x, hxG⟩)⁻¹ := by
        change Φ (⟨fstPerm d t x, hxG⟩⁻¹) = _
        exact map_inv Φ _
      exact (congrArg Subtype.val hinv).symm
  set gKer := (pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))).run O
  have hgker_ok : (gKer.map (sndPerm d t)).all (· == 1) = true := by
    rw [List.all_eq_true]
    intro y hy
    rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩
    have hgker_spec := pointStabChainP_spec O (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))
    have hp' : p ∈ genGroup rawDiag ⊓ ⨅ x ∈ (List.finRange d).map (Fin.castAdd t),
        MulAction.stabilizer (Perm (Fin (d + t))) x := by
      have hp_gen : p ∈ genGroup gKer := mem_genGroup_of_mem hp
      change p ∈ genGroup ((pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))).run O) at hp_gen
      rw [← hgker_spec.1]
      exact hp_gen
    have hp_raw : p ∈ genGroup rawDiag := hp'.1
    have hp_stab := pairStableElt_genGroup hraw_stab p hp_raw
    have hfst : fstPerm d t p = 1 := by
      ext i
      rw [Perm.one_apply]
      have hi_mem := Subgroup.mem_iInf.1 hp'.2 (Fin.castAdd t i)
      have hi_fix : p (Fin.castAdd t i) = Fin.castAdd t i :=
        Subgroup.mem_iInf.1 hi_mem (List.mem_map_of_mem (List.mem_finRange i))
      have hinv := pairPerm_fst_snd_eq hp_stab
      have h0 := congrFun (congrArg DFunLike.coe hinv) (Fin.castAdd t i)
      rw [pairPerm_castAdd, hi_fix] at h0
      have hval := congrArg Fin.val h0
      simpa using hval
    obtain ⟨hgG, hps⟩ := hraw_Φ p hp_raw
    have h1 : (Φ ⟨fstPerm d t p, hgG⟩).1 = 1 := by
      have heq : (⟨fstPerm d t p, hgG⟩ : G) = 1 := Subtype.ext hfst
      rw [heq, map_one]
      rfl
    rw [beq_iff_eq, hps, h1]
  set kStab := (pointStabChainP (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))).run O
  set kerGens := (simsReduceP (kStab.map (fstPerm d t))).run O
  set diagGens := List.zipWith pairPerm gGens uList ++ kerGens.map fun k => pairPerm k 1
  have hrun : (liftNormalSimpleQuotP d gGens kGens target subK).run O =
      some ⟨kerGens, diagGens⟩ := by
    dsimp only [liftNormalSimpleQuotP]
    rw [Prog.run_bind, Prog.run_bind, hcol_some]
    dsimp only
    rw [Prog.run_bind, ite_eq_left hgker_ok, Prog.run_bind, Prog.run_bind, run_simsReduceP,
      Prog.run_pure']
    simp [kerGens, diagGens, run_simsReduceP, kStab, rawDiag, t]
  obtain ⟨hvalid, _, _⟩ := liftNormalSimpleQuotP_sound O hK_le hSub hrun
  refine ⟨⟨kerGens, diagGens⟩, hrun, hvalid, ?_⟩
  have hzip_mem : ∀ (w : Perm (Fin d)) (hw : w ∈ G),
      pairPerm w (Φ ⟨w, hw⟩).1 ∈ genGroup diagGens := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      refine mem_genGroup_of_mem (List.mem_append_left _ ?_)
      rw [zipWith_eq_map_zip, List.mem_map]
      refine ⟨(gGens[i], uList[i]'(by simp [uList]; exact hi)), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        exact ⟨i, by simp [uList, hi], by simp [List.getElem_zip]⟩
      · simp [uList, List.getElem_pmap]
    | one =>
      have h1 : (Φ ⟨1, G.one_mem⟩).1 = 1 := by
        have : (⟨1, G.one_mem⟩ : G) = 1 := rfl
        rw [this, map_one]; rfl
      rw [h1, pairPerm_one]
      exact (genGroup diagGens).one_mem
    | mul x y hx hy ihx ihy =>
      have hmul : (Φ ⟨x * y, G.mul_mem hx hy⟩).1 = (Φ ⟨x, hx⟩).1 * (Φ ⟨y, hy⟩).1 := by
        change (Φ (⟨x, hx⟩ * ⟨y, hy⟩)).1 = _; rw [map_mul]; rfl
      rw [hmul, pairPerm_mul]
      exact (genGroup diagGens).mul_mem ihx ihy
    | inv x hx ihx =>
      have hinv : (Φ ⟨x⁻¹, G.inv_mem hx⟩).1 = ((Φ ⟨x, hx⟩).1)⁻¹ := by
        change (Φ (⟨x, hx⟩⁻¹)).1 = _; rw [map_inv]; rfl
      rw [hinv, pairPerm_inv]
      exact (genGroup diagGens).inv_mem ihx
  apply le_antisymm
  · intro g hg
    have hgG : g ∈ G := hvalid.2.1 hg
    have hpair1 : pairPerm g (Φ ⟨g, hgG⟩).1 ∈ genGroup diagGens := hzip_mem g hgG
    obtain ⟨q, hq_mem, hq_iff⟩ := hvalid.2.2.2.2.2.2.2.1 g hgG
    have hq1 : q = 1 := hq_iff.2 hg
    rw [hq1] at hq_mem
    have hdiff : (pairPerm g 1)⁻¹ * pairPerm g (Φ ⟨g, hgG⟩).1 ∈ genGroup diagGens :=
      (genGroup diagGens).mul_mem ((genGroup diagGens).inv_mem hq_mem) hpair1
    have hfst : fstPerm d t ((pairPerm g 1)⁻¹ * pairPerm g (Φ ⟨g, hgG⟩).1) = 1 := by
      rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm g 1)) (pairStableElt_pairPerm g _),
        fstPerm_inv (pairStableElt_pairPerm g 1), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
    have hsnd := hvalid.2.2.2.2.2.1 _ hdiff hfst
    rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm g 1)) (pairStableElt_pairPerm g _),
      sndPerm_inv (pairStableElt_pairPerm g 1), sndPerm_pairPerm, sndPerm_pairPerm,
      inv_one, one_mul] at hsnd
    have hΦeq1 : Φ ⟨g, hgG⟩ = 1 := Subtype.ext hsnd
    exact (hΦ_ker ⟨g, hgG⟩).1 hΦeq1
  · intro g hg
    have hgG : g ∈ G := hMG hg
    have hΦ1 : (Φ ⟨g, hgG⟩).1 = 1 := congrArg Subtype.val ((hΦ_ker ⟨g, hgG⟩).2 hg)
    have hpair_mem : pairPerm g 1 ∈ genGroup diagGens := by
      rw [← hΦ1]
      exact hzip_mem g hgG
    obtain ⟨q, hq_mem, hq_iff⟩ := hvalid.2.2.2.2.2.2.2.1 g hgG
    have hdiff : (pairPerm g 1)⁻¹ * pairPerm g q ∈ genGroup diagGens :=
      (genGroup diagGens).mul_mem ((genGroup diagGens).inv_mem hpair_mem) hq_mem
    have hfst : fstPerm d t ((pairPerm g 1)⁻¹ * pairPerm g q) = 1 := by
      rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm g 1)) (pairStableElt_pairPerm g q),
        fstPerm_inv (pairStableElt_pairPerm g 1), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
    have hsnd := hvalid.2.2.2.2.2.1 _ hdiff hfst
    rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm g 1)) (pairStableElt_pairPerm g q),
      sndPerm_inv (pairStableElt_pairPerm g 1), sndPerm_pairPerm, sndPerm_pairPerm,
      inv_one, one_mul] at hsnd
    exact hq_iff.1 hsnd

theorem cost_liftNormalSimpleQuotP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (d : ℕ) (gGens kGens : List (Perm (Fin d)))
      (target : SimpleTarget) (subK : SimpleQuotCand d target),
      (liftNormalSimpleQuotP d gGens kGens target subK).cost O ≤
        K * (d + target.qDeg + gGens.length + kGens.length + subK.diagGens.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_siftLeftListP hO
  obtain ⟨Kc, hKc⟩ := cost_findConjPermP hO
  obtain ⟨Kp, hKp⟩ := cost_pointStabChainP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  let M1 : ℕ := Ks + Kc * 2 ^ Kc + 2
  let E1 : ℕ := max Ks Kc + 1
  let M2 : ℕ := Kp * 2 ^ Kp
  let M3 : ℕ := Kr * 3 ^ Kr
  let C : ℕ := Ks + M1 + M2 + M2 + M3 + E1 + 2 * Kr + Kc + Kp + 2
  refine ⟨C, fun d gGens kGens target subK => ?_⟩
  set t := target.qDeg
  set X : ℕ := d + t + gGens.length + kGens.length + subK.diagGens.length + 2
  have hX2 : 2 ≤ X := by dsimp only [X]; omega
  have hX1 : 1 ≤ X := by omega
  set kImgs := (siftLeftListP d t subK.diagGens kGens).run O
  set sGens := subK.diagGens.map (sndPerm d t)
  have hkImgs_len : kImgs.length = kGens.length := siftLeftListP_run_length O d t subK.diagGens kGens
  have hsGens_len : sGens.length = subK.diagGens.length := List.length_map _
  have hstep_cost : ∀ g ∈ gGens, (liftStepP d target kGens subK sGens kImgs g).cost O ≤ M1 * X ^ max Ks Kc := by
    intro g _
    dsimp only [liftStepP]
    rw [Prog.cost_bind]
    set conjGens := kGens.map fun k => g * k * g⁻¹
    set bList := (siftLeftListP d t subK.diagGens conjGens).run O
    have hconj_len : conjGens.length = kGens.length := List.length_map _
    have hb_len : bList.length = kGens.length := by
      rw [← hconj_len]; exact siftLeftListP_run_length O d t subK.diagGens conjGens
    have h1 : (siftLeftListP d t subK.diagGens conjGens).cost O ≤ Ks * X ^ Ks := by
      refine (hKs d t subK.diagGens conjGens).trans ?_
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      rw [hconj_len]; dsimp only [X]; omega
    have h2 : (findConjPermP target sGens kImgs bList).cost O ≤ (Kc * 2 ^ Kc) * X ^ Kc := by
      have harg : t + sGens.length + kImgs.length + bList.length + 2 ≤ 2 * X := by
        rw [hsGens_len, hkImgs_len, hb_len]; dsimp only [X]; omega
      calc (findConjPermP target sGens kImgs bList).cost O
          ≤ Kc * (t + sGens.length + kImgs.length + bList.length + 2) ^ Kc := hKc target sGens kImgs bList
        _ ≤ Kc * (2 * X) ^ Kc := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
        _ = (Kc * 2 ^ Kc) * X ^ Kc := by rw [mul_pow]; ring
    have h1' : (siftLeftListP d t subK.diagGens conjGens).cost O ≤ Ks * X ^ max Ks Kc :=
      h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (le_max_left _ _)))
    have h2' : (findConjPermP target sGens kImgs bList).cost O ≤ (Kc * 2 ^ Kc) * X ^ max Ks Kc :=
      h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (le_max_right _ _)))
    have hadd := Nat.add_le_add h1' h2'
    calc _ ≤ (Ks + Kc * 2 ^ Kc) * X ^ max Ks Kc := by nlinarith
      _ ≤ M1 * X ^ max Ks Kc := Nat.mul_le_mul_right _ (by dsimp only [M1]; omega)
  have hc_kImgs : (siftLeftListP d t subK.diagGens kGens).cost O ≤ Ks * X ^ C := by
    have hKs_C : Ks ≤ C := by dsimp only [C]; omega
    calc (siftLeftListP d t subK.diagGens kGens).cost O
        ≤ Ks * (d + t + subK.diagGens.length + kGens.length + 2) ^ Ks := hKs d t subK.diagGens kGens
      _ ≤ Ks * X ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [X]; omega) _)
      _ ≤ Ks * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKs_C)
  have hc_mapM : (gGens.mapM (liftStepP d target kGens subK sGens kImgs)).cost O ≤ M1 * X ^ C := by
    have hm := Prog.cost_mapM_le O (liftStepP d target kGens subK sGens kImgs) gGens hstep_cost
    have hE1_C : E1 ≤ C := by dsimp only [C]; omega
    have hgX : gGens.length ≤ X := by dsimp only [X]; omega
    calc (gGens.mapM (liftStepP d target kGens subK sGens kImgs)).cost O
        ≤ gGens.length * (M1 * X ^ max Ks Kc) := hm
      _ ≤ X * (M1 * X ^ max Ks Kc) := Nat.mul_le_mul_right _ hgX
      _ = M1 * X ^ (max Ks Kc + 1) := by rw [pow_succ']; ring
      _ = M1 * X ^ E1 := rfl
      _ ≤ M1 * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hE1_C)
  set uOpts := (gGens.mapM (liftStepP d target kGens subK sGens kImgs)).run O
  have hc_tail : (match collectSome? uOpts with
      | none => (pure none : GProg (Option (SimpleQuotCand d target)))
      | some uList => do
        let rawDiag := List.zipWith pairPerm gGens uList ++ subK.diagGens
        let gKer ← pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))
        if (gKer.map (sndPerm d t)).all (· == 1) then do
          let kStab ← pointStabChainP (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))
          let kerGens ← simsReduceP (kStab.map (fstPerm d t))
          let diagGens := List.zipWith pairPerm gGens uList ++ kerGens.map fun k => pairPerm k 1
          pure (some ⟨kerGens, diagGens⟩)
        else (pure none : GProg (Option (SimpleQuotCand d target)))).cost O ≤ (M2 + M2 + M3) * X ^ C := by
    cases hcol : collectSome? uOpts with
    | none => rw [Prog.cost_pure']; exact Nat.zero_le _
    | some uList =>
      dsimp only
      rw [Prog.cost_bind]
      set rawDiag := List.zipWith pairPerm gGens uList ++ subK.diagGens
      have hraw_len : rawDiag.length ≤ gGens.length + subK.diagGens.length := by
        simp [rawDiag, List.length_zipWith]
      have hKp_C : Kp ≤ C := by dsimp only [C]; omega
      have hc_gKer : (pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))).cost O ≤
          M2 * X ^ C := by
        have harg : d + t + rawDiag.length + ((List.finRange d).map (Fin.castAdd t)).length + 2 ≤ 2 * X := by
          simp only [List.length_map, List.length_finRange]; dsimp only [X]; omega
        calc (pointStabChainP (d + t) rawDiag _).cost O
            ≤ Kp * (d + t + rawDiag.length + _ + 2) ^ Kp := hKp (d + t) rawDiag _
          _ ≤ Kp * (2 * X) ^ Kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
          _ = M2 * X ^ Kp := by rw [mul_pow]; dsimp only [M2]; ring
          _ ≤ M2 * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKp_C)
      set gKer := (pointStabChainP (d + t) rawDiag ((List.finRange d).map (Fin.castAdd t))).run O
      have hc_if : (if (gKer.map (sndPerm d t)).all (· == 1) then do
          let kStab ← pointStabChainP (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))
          let kerGens ← simsReduceP (kStab.map (fstPerm d t))
          let diagGens := List.zipWith pairPerm gGens uList ++ kerGens.map fun k => pairPerm k 1
          pure (some ⟨kerGens, diagGens⟩) else (pure none : GProg (Option (SimpleQuotCand d target)))).cost O ≤
            (M2 + M3) * X ^ C := by
        by_cases hgker : (gKer.map (sndPerm d t)).all (· == 1) = true
        · rw [ite_eq_left hgker, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
          have hc_kStab : (pointStabChainP (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))).cost O ≤
              M2 * X ^ C := by
            have harg : d + t + rawDiag.length + ((List.finRange t).map (Fin.natAdd d)).length + 2 ≤ 2 * X := by
              simp only [List.length_map, List.length_finRange]; dsimp only [X]; omega
            calc (pointStabChainP (d + t) rawDiag _).cost O
                ≤ Kp * (d + t + rawDiag.length + _ + 2) ^ Kp := hKp (d + t) rawDiag _
              _ ≤ Kp * (2 * X) ^ Kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
              _ = M2 * X ^ Kp := by rw [mul_pow]; dsimp only [M2]; ring
              _ ≤ M2 * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKp_C)
          set kStab := (pointStabChainP (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))).run O
          have hkStab_len : kStab.length ≤ (d + t) * (d + t) :=
            (pointStabChainP_spec O (d + t) rawDiag ((List.finRange t).map (Fin.natAdd d))).2
          have h2Kr_C : 2 * Kr ≤ C := by dsimp only [C]; omega
          have hc_sims : (simsReduceP (kStab.map (fstPerm d t))).cost O ≤ M3 * X ^ C := by
            have hdt : d + t ≤ X := by dsimp only [X]; omega
            have hk_sq : kStab.length ≤ X * X := hkStab_len.trans (Nat.mul_le_mul hdt hdt)
            have hX_sq : X ≤ X * X := Nat.le_mul_of_pos_right X hX1
            have h2_sq : 2 ≤ X * X := by nlinarith
            have harg : d + (kStab.map (fstPerm d t)).length + 2 ≤ 3 * (X * X) := by
              simp only [List.length_map]; omega
            calc (simsReduceP (kStab.map (fstPerm d t))).cost O
                ≤ Kr * (d + (kStab.map (fstPerm d t)).length + 2) ^ Kr := hKr d _
              _ ≤ Kr * (3 * (X * X)) ^ Kr := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
              _ = M3 * (X ^ 2) ^ Kr := by rw [mul_pow, ← sq]; dsimp only [M3]; ring
              _ = M3 * X ^ (2 * Kr) := by rw [← pow_mul]
              _ ≤ M3 * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 h2Kr_C)
          calc _ ≤ M2 * X ^ C + M3 * X ^ C := Nat.add_le_add hc_kStab hc_sims
            _ = (M2 + M3) * X ^ C := by ring
        · rw [ite_eq_right hgker, Prog.cost_pure']; exact Nat.zero_le _
      calc _ ≤ M2 * X ^ C + (M2 + M3) * X ^ C := Nat.add_le_add hc_gKer hc_if
        _ = (M2 + M2 + M3) * X ^ C := by ring
  dsimp only [liftNormalSimpleQuotP]
  rw [Prog.cost_bind, Prog.cost_bind]
  have htot := Nat.add_le_add hc_kImgs (Nat.add_le_add hc_mapM hc_tail)
  have hcoeff : Ks + M1 + (M2 + M2 + M3) ≤ C := by dsimp only [C]; omega
  calc _ ≤ (Ks + M1 + (M2 + M2 + M3)) * X ^ C := by nlinarith
    _ ≤ C * X ^ C := Nat.mul_le_mul_right _ hcoeff

end NormalLift

end GaloisGroups.E2E.Primitive.SimpleQuotients
