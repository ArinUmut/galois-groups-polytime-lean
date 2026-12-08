import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPAux

/-!
# Lifting Alternating Quotients to Symmetric Quotients (`SubgroupInvSLPLift`)

Provides `SymQuotCand`, `liftAltStepP`, `liftAltQuotToSymP`, `liftAltQuotToSymP_sound`,
`liftAltQuotToSymP_complete`, and `cost_liftAltQuotToSymP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.SimpleQuotients

/-! ## 4. Lifting `A_m`-Quotients of `G ◁ H` to `S_m`/`A_m`-Quotients (`liftAltQuotToSymP`) -/

section LiftAltToSym

/-- Output candidate for a quotient `H / ⟨kerGens⟩` isomorphic to a giant `A_m ≤ Q ≤ Perm (Fin m)`,
accompanied by diagonal generators `{(h, ψ(h))}` in `Perm (Fin (r + m))`. -/
structure SymQuotCand (r m : ℕ) where
  kerGens : List (Perm (Fin r))
  diagGens : List (Perm (Fin (r + m)))

/-- Validity specification for a `SymQuotCand r m` on `H = genGroup hGens`. -/
def SymQuotCand.Valid {r m : ℕ} (hGens : List (Perm (Fin r))) (cand : SymQuotCand r m) : Prop :=
  5 ≤ m ∧
  cand.kerGens.length ≤ r * r ∧
  genGroup cand.kerGens ≤ genGroup hGens ∧
  (∀ h ∈ genGroup hGens, ∀ k ∈ genGroup cand.kerGens, h * k * h⁻¹ ∈ genGroup cand.kerGens) ∧
  (∀ p ∈ cand.diagGens, PairStableElt r m p) ∧
  genGroup (cand.diagGens.map (fstPerm r m)) = genGroup hGens ∧
  (∀ p ∈ genGroup cand.diagGens, fstPerm r m p = 1 → sndPerm r m p = 1) ∧
  (∀ k ∈ cand.kerGens, pairPerm k 1 ∈ genGroup cand.diagGens) ∧
  (∀ h ∈ genGroup hGens, ∃ q : Perm (Fin m),
    pairPerm h q ∈ genGroup cand.diagGens ∧ (q = 1 ↔ h ∈ genGroup cand.kerGens)) ∧
  alternatingGroup (Fin m) ≤ genGroup (cand.diagGens.map (sndPerm r m))

private lemma fstPerm_mem_genGroup' {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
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

private lemma sndPerm_mem_genGroup' {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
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

private lemma exists_fstPerm_eq_mem_genGroup' {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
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
      fstPerm_mul (pairStableElt_genGroup hStab px hpx) (pairStableElt_genGroup hStab py hpy)⟩
  | inv x _ ihx =>
    obtain ⟨px, hpx, rfl⟩ := ihx
    exact ⟨px⁻¹, (genGroup dg).inv_mem hpx, fstPerm_inv (pairStableElt_genGroup hStab px hpx)⟩

private lemma fstPerm_eq_one_mem_stab' {d t : ℕ} {p : Perm (Fin (d + t))}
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

private lemma sndPerm_eq_one_iff_mem_stab' {d t : ℕ} {p : Perm (Fin (d + t))}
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

private lemma conj_mem_alt' {m : ℕ} (τ : Perm (Fin m)) (a : alternatingGroup (Fin m)) :
    τ * a.1 * τ⁻¹ ∈ alternatingGroup (Fin m) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
    Equiv.Perm.mem_alternatingGroup.1 a.2]
  simp

/-- Single-generator conjugation step inside `liftAltQuotToSymP`. -/
def liftAltStepP (r m : ℕ) (gGens : List (Perm (Fin r)))
    (subG : SimpleQuotCand r (.alt m)) (kImgs : List (Perm (Fin m)))
    (h : Perm (Fin r)) : GProg (Option (Perm (Fin m))) := do
  let conjGens := gGens.map fun g => h * g * h⁻¹
  let bList ← siftLeftListP r m subG.diagGens conjGens
  findConjPermSymP m kImgs bList

#assert_computable GaloisGroups.E2E.Primitive.liftAltStepP

/-- Lift an alternating quotient `subG` on `G = ⟨gGens⟩ ◁ H = ⟨hGens⟩` to an action
`H →* Perm (Fin m)` whose image contains `A_m`. -/
def liftAltQuotToSymP (r m : ℕ) (hGens gGens : List (Perm (Fin r)))
    (subG : SimpleQuotCand r (.alt m)) : GProg (Option (SymQuotCand r m)) := do
  if _hm : 5 ≤ m then
    let kImgs ← siftLeftListP r m subG.diagGens gGens
    let uOpts ← hGens.mapM (liftAltStepP r m gGens subG kImgs)
    match collectSome? uOpts with
    | none => pure none
    | some uList =>
      let rawDiag := List.zipWith pairPerm hGens uList ++ subG.diagGens
      let gKer ← pointStabChainP (r + m) rawDiag ((List.finRange r).map (Fin.castAdd m))
      if (gKer.map (sndPerm r m)).all (· == 1) then
        let kStab ← pointStabChainP (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))
        let kerGens ← simsReduceP (kStab.map (fstPerm r m))
        let diagGens := List.zipWith pairPerm hGens uList ++ kerGens.map fun k => pairPerm k 1
        pure (some ⟨kerGens, diagGens⟩)
      else
        pure none
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.liftAltQuotToSymP

theorem liftAltQuotToSymP_sound (O : GOracle) {r m : ℕ}
    {hGens gGens : List (Perm (Fin r))} {subG : SimpleQuotCand r (.alt m)}
    {cand : SymQuotCand r m}
    (hG_le : genGroup gGens ≤ genGroup hGens)
    (hSub : subG.Valid gGens)
    (hres : (liftAltQuotToSymP r m hGens gGens subG).run O = some cand) :
    cand.Valid hGens ∧
      genGroup cand.kerGens ⊓ genGroup gGens = genGroup subG.kerGens ∧
      cand.diagGens.length ≤ hGens.length + r * r := by
  dsimp only [liftAltQuotToSymP] at hres
  by_cases hm : 5 ≤ m
  · rw [dite_eq_left hm, Prog.run_bind, Prog.run_bind] at hres
    set kImgs := (siftLeftListP r m subG.diagGens gGens).run O
    set uOpts := (hGens.mapM (liftAltStepP r m gGens subG kImgs)).run O
    cases hcol : collectSome? uOpts with
    | none =>
      rw [hcol, Prog.run_pure'] at hres
      cases hres
    | some uList =>
      rw [hcol] at hres
      dsimp only at hres
      rw [Prog.run_bind] at hres
      set rawDiag := List.zipWith pairPerm hGens uList ++ subG.diagGens
      set gKer := (pointStabChainP (r + m) rawDiag ((List.finRange r).map (Fin.castAdd m))).run O
      by_cases hgker : (gKer.map (sndPerm r m)).all (· == 1) = true
      · rw [ite_eq_left hgker, Prog.run_bind, Prog.run_bind, run_simsReduceP, Prog.run_pure'] at hres
        simp only [Option.some.injEq] at hres
        set kStab := (pointStabChainP (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))).run O
        set kerGens := (simsReduceP (kStab.map (fstPerm r m))).run O
        set diagGens := List.zipWith pairPerm hGens uList ++ kerGens.map fun k => pairPerm k 1
        have hcand_eq : cand = ⟨kerGens, diagGens⟩ := by
          simpa [kerGens, diagGens, run_simsReduceP] using hres.symm
        rw [hcand_eq]
        have huOpts_map : uOpts = uList.map some := (collectSome?_eq_some_iff uOpts uList).1 hcol
        have hlen_u : uList.length = hGens.length := by
          have huLen : uOpts.length = hGens.length := by simp [uOpts, Prog.run_mapM]
          rw [huOpts_map, List.length_map] at huLen
          exact huLen
        have hraw_stab : ∀ p ∈ rawDiag, PairStableElt r m p := by
          intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · rw [zipWith_eq_map_zip, List.mem_map] at hp
            rcases hp with ⟨pr, _, rfl⟩
            exact pairStableElt_pairPerm pr.1 pr.2
          · exact hSub.2.2.2.1 p hp
        have hraw_fst : genGroup (rawDiag.map (fstPerm r m)) = genGroup hGens := by
          have hzip_fst : (List.zipWith pairPerm hGens uList).map (fstPerm r m) = hGens := by
            rw [zipWith_eq_map_zip, List.map_map]
            calc (List.zip hGens uList).map (fstPerm r m ∘ fun pr => pairPerm pr.1 pr.2)
                = (List.zip hGens uList).map Prod.fst := List.map_congr_left fun pr _ =>
                  fstPerm_pairPerm pr.1 pr.2
              _ = hGens := List.map_fst_zip (by omega)
          simp only [rawDiag, List.map_append, hzip_fst]
          apply le_antisymm
          · rw [genGroup_le_iff]
            intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact mem_genGroup_of_mem hx
            · have hgx : x ∈ genGroup (subG.diagGens.map (fstPerm r m)) := mem_genGroup_of_mem hx
              rw [hSub.2.2.2.2.1] at hgx
              exact hG_le hgx
          · rw [genGroup_le_iff]
            intro x hx
            exact mem_genGroup_of_mem (List.mem_append_left _ hx)
        have hgker_spec := pointStabChainP_spec O (r + m) rawDiag ((List.finRange r).map (Fin.castAdd m))
        have hgraph_raw : ∀ p ∈ genGroup rawDiag, fstPerm r m p = 1 → sndPerm r m p = 1 := by
          have hgker_triv : ∀ w ∈ genGroup gKer, sndPerm r m w = 1 := by
            intro w hw
            have hgker_le : ∀ z, z ∈ genGroup gKer → z ∈ genGroup rawDiag := by
              intro z hz
              change z ∈ genGroup ((pointStabChainP (r + m) rawDiag
                ((List.finRange r).map (Fin.castAdd m))).run O) at hz
              rw [hgker_spec.1] at hz
              exact hz.1
            induction hw using Subgroup.closure_induction with
            | mem u hu =>
              have hall := List.all_eq_true.1 hgker (sndPerm r m u) (List.mem_map_of_mem hu)
              simpa [beq_iff_eq] using hall
            | one => exact sndPerm_one r m
            | mul x y hx hy ihx ihy =>
              rw [sndPerm_mul (pairStableElt_genGroup hraw_stab x (hgker_le x hx))
                (pairStableElt_genGroup hraw_stab y (hgker_le y hy)), ihx, ihy, mul_one]
            | inv x hx ihx =>
              rw [sndPerm_inv (pairStableElt_genGroup hraw_stab x (hgker_le x hx)), ihx, inv_one]
          intro p hp hfst
          have hp_stab : PairStableElt r m p := pairStableElt_genGroup hraw_stab p hp
          have hp_inf := fstPerm_eq_one_mem_stab' hp_stab hfst
          have hp_gker : p ∈ genGroup gKer := by
            change p ∈ genGroup ((pointStabChainP (r + m) rawDiag
              ((List.finRange r).map (Fin.castAdd m))).run O)
            rw [hgker_spec.1]
            exact ⟨hp, hp_inf⟩
          exact hgker_triv p hp_gker
        have hkStab_spec := pointStabChainP_spec O (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))
        have hsims_ker := simsReduceP_spec O (kStab.map (fstPerm r m))
        have hker_len : kerGens.length ≤ r * r := hsims_ker.2
        have hker_eq : genGroup kerGens = genGroup (kStab.map (fstPerm r m)) := by
          simpa [kerGens, run_simsReduceP] using hsims_ker.1
        have hker_iff : ∀ h : Perm (Fin r), h ∈ genGroup kerGens ↔
            h ∈ genGroup hGens ∧ pairPerm h 1 ∈ genGroup rawDiag := by
          intro h
          rw [hker_eq]
          constructor
          · intro hh
            have hk_stab : ∀ p ∈ genGroup kStab, p ∈ genGroup rawDiag ∧ sndPerm r m p = 1 := by
              intro p hp
              change p ∈ genGroup ((pointStabChainP (r + m) rawDiag
                ((List.finRange m).map (Fin.natAdd r))).run O) at hp
              rw [hkStab_spec.1] at hp
              have hp_s := pairStableElt_genGroup hraw_stab p hp.1
              exact ⟨hp.1, (sndPerm_eq_one_iff_mem_stab' hp_s).2 hp.2⟩
            unfold genGroup at hh
            induction hh using Subgroup.closure_induction with
            | mem x hx =>
              rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
              obtain ⟨hp_raw, hp_snd⟩ := hk_stab p (mem_genGroup_of_mem hp)
              have hp_s := pairStableElt_genGroup hraw_stab p hp_raw
              have hp_pair : pairPerm (fstPerm r m p) 1 = p := by
                rw [← hp_snd]; exact pairPerm_fst_snd_eq hp_s
              refine ⟨?_, ?_⟩
              · rw [← hraw_fst]; exact fstPerm_mem_genGroup' hraw_stab hp_raw
              · rwa [hp_pair]
            | one =>
              rw [pairPerm_one]
              exact ⟨(genGroup hGens).one_mem, (genGroup rawDiag).one_mem⟩
            | mul x y _ _ ihx ihy =>
              rw [← one_mul (1 : Perm (Fin m)), pairPerm_mul]
              exact ⟨(genGroup hGens).mul_mem ihx.1 ihy.1,
                (genGroup rawDiag).mul_mem ihx.2 ihy.2⟩
            | inv x _ ihx =>
              rw [← inv_one, pairPerm_inv]
              exact ⟨(genGroup hGens).inv_mem ihx.1, (genGroup rawDiag).inv_mem ihx.2⟩
          · rintro ⟨_, hpair⟩
            have hp_s := pairStableElt_pairPerm h (1 : Perm (Fin m))
            have hp_inf := (sndPerm_eq_one_iff_mem_stab' hp_s).1 (sndPerm_pairPerm h 1)
            have hp_k : pairPerm h 1 ∈ genGroup kStab := by
              change pairPerm h 1 ∈ genGroup ((pointStabChainP (r + m) rawDiag
                ((List.finRange m).map (Fin.natAdd r))).run O)
              rw [hkStab_spec.1]
              exact ⟨hpair, hp_inf⟩
            rw [← fstPerm_pairPerm h (1 : Perm (Fin m))]
            have hks_stab : ∀ p ∈ kStab, PairStableElt r m p := fun p hp => by
              have hpk : p ∈ genGroup kStab := mem_genGroup_of_mem hp
              change p ∈ genGroup ((pointStabChainP (r + m) rawDiag
                ((List.finRange m).map (Fin.natAdd r))).run O) at hpk
              rw [hkStab_spec.1] at hpk
              exact pairStableElt_genGroup hraw_stab p hpk.1
            exact fstPerm_mem_genGroup' hks_stab hp_k
        have hdiag_stab : ∀ p ∈ diagGens, PairStableElt r m p := by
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
        have hdiag_fst : genGroup (diagGens.map (fstPerm r m)) = genGroup hGens := by
          have hzip_fst : (List.zipWith pairPerm hGens uList).map (fstPerm r m) = hGens := by
            rw [zipWith_eq_map_zip, List.map_map]
            calc (List.zip hGens uList).map (fstPerm r m ∘ fun pr => pairPerm pr.1 pr.2)
                = (List.zip hGens uList).map Prod.fst := List.map_congr_left fun pr _ =>
                  fstPerm_pairPerm pr.1 pr.2
              _ = hGens := List.map_fst_zip (by omega)
          simp only [diagGens, List.map_append, hzip_fst]
          apply le_antisymm
          · rw [genGroup_le_iff]
            intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact mem_genGroup_of_mem hx
            · rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
              rcases List.mem_map.1 hp with ⟨k, hk, rfl⟩
              rw [fstPerm_pairPerm]
              exact (hker_iff k).1 (mem_genGroup_of_mem hk) |>.1
          · rw [genGroup_le_iff]
            intro x hx
            exact mem_genGroup_of_mem (List.mem_append_left _ hx)
        have hdiag_alt : alternatingGroup (Fin m) ≤ genGroup (diagGens.map (sndPerm r m)) := by
          intro a ha
          have hs_alt : genGroup (subG.diagGens.map (sndPerm r m)) = alternatingGroup (Fin m) :=
            hSub.2.2.2.2.2.2.2.2.2
          have ha' : a ∈ genGroup (subG.diagGens.map (sndPerm r m)) := hs_alt ▸ ha
          have hex_p : ∀ z ∈ genGroup (subG.diagGens.map (sndPerm r m)),
              ∃ p ∈ genGroup subG.diagGens, sndPerm r m p = z := by
            intro z hz
            unfold genGroup at hz
            induction hz using Subgroup.closure_induction with
            | mem x hx =>
              rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
              exact ⟨p, mem_genGroup_of_mem hp, rfl⟩
            | one => exact ⟨1, (genGroup _).one_mem, sndPerm_one r m⟩
            | mul x y _ _ ihx ihy =>
              obtain ⟨px, hpx, rfl⟩ := ihx
              obtain ⟨py, hpy, rfl⟩ := ihy
              exact ⟨px * py, (genGroup _).mul_mem hpx hpy,
                sndPerm_mul (pairStableElt_genGroup hSub.2.2.2.1 px hpx)
                  (pairStableElt_genGroup hSub.2.2.2.1 py hpy)⟩
            | inv x _ ihx =>
              obtain ⟨px, hpx, rfl⟩ := ihx
              exact ⟨px⁻¹, (genGroup _).inv_mem hpx,
                sndPerm_inv (pairStableElt_genGroup hSub.2.2.2.1 px hpx)⟩
          obtain ⟨p, hp_sub, hps⟩ := hex_p a ha'
          have hp_raw : p ∈ genGroup rawDiag := by
            have hle : genGroup subG.diagGens ≤ genGroup rawDiag := by
              rw [genGroup_le_iff]; intro z hz; exact mem_genGroup_of_mem (List.mem_append_right _ hz)
            exact hle hp_sub
          have hp_fst_G : fstPerm r m p ∈ genGroup gGens := by
            rw [← hSub.2.2.2.2.1]
            exact fstPerm_mem_genGroup' hSub.2.2.2.1 hp_sub
          have hp_fst_H : fstPerm r m p ∈ genGroup (diagGens.map (fstPerm r m)) := by
            rw [hdiag_fst]
            exact hG_le hp_fst_G
          obtain ⟨p', hp'_diag, hp'_fst⟩ := exists_fstPerm_eq_mem_genGroup' hdiag_stab hp_fst_H
          have hp'_raw : p' ∈ genGroup rawDiag := hdiag_le_raw hp'_diag
          have hdiff : p'⁻¹ * p ∈ genGroup rawDiag :=
            (genGroup rawDiag).mul_mem ((genGroup rawDiag).inv_mem hp'_raw) hp_raw
          have hfst_eq : fstPerm r m (p'⁻¹ * p) = 1 := by
            rw [fstPerm_mul (pairStableElt_inv (pairStableElt_genGroup hdiag_stab p' hp'_diag))
              (pairStableElt_genGroup hraw_stab p hp_raw),
              fstPerm_inv (pairStableElt_genGroup hdiag_stab p' hp'_diag), hp'_fst, inv_mul_cancel]
          have hsnd_eq := hgraph_raw _ hdiff hfst_eq
          rw [sndPerm_mul (pairStableElt_inv (pairStableElt_genGroup hdiag_stab p' hp'_diag))
            (pairStableElt_genGroup hraw_stab p hp_raw),
            sndPerm_inv (pairStableElt_genGroup hdiag_stab p' hp'_diag), hps] at hsnd_eq
          have ha_eq : a = sndPerm r m p' := (inv_mul_eq_one.1 hsnd_eq).symm
          rw [ha_eq]
          exact sndPerm_mem_genGroup' hdiag_stab hp'_diag
        have hker_norm : ∀ h ∈ genGroup hGens, ∀ k ∈ genGroup kerGens,
            h * k * h⁻¹ ∈ genGroup kerGens := by
          intro h hh k hk
          have hk' := (hker_iff k).1 hk
          have hh_fst : h ∈ genGroup (rawDiag.map (fstPerm r m)) := by rwa [hraw_fst]
          obtain ⟨ph, hph_raw, hph_fst⟩ := exists_fstPerm_eq_mem_genGroup' hraw_stab hh_fst
          have hconj_raw : ph * pairPerm k 1 * ph⁻¹ ∈ genGroup rawDiag :=
            (genGroup rawDiag).mul_mem ((genGroup rawDiag).mul_mem hph_raw hk'.2)
              ((genGroup rawDiag).inv_mem hph_raw)
          have hph_stab := pairStableElt_genGroup hraw_stab ph hph_raw
          have hpair_eq : ph * pairPerm k 1 * ph⁻¹ = pairPerm (h * k * h⁻¹) 1 := by
            have heq_f : fstPerm r m (ph * pairPerm k 1 * ph⁻¹) = h * k * h⁻¹ := by
              rw [fstPerm_mul ((pairStableElt_genGroup hraw_stab _ ((genGroup rawDiag).mul_mem hph_raw hk'.2)))
                (pairStableElt_inv hph_stab),
                fstPerm_mul hph_stab (pairStableElt_pairPerm k 1),
                fstPerm_inv hph_stab, hph_fst, fstPerm_pairPerm]
            have heq_s : sndPerm r m (ph * pairPerm k 1 * ph⁻¹) = 1 := by
              rw [sndPerm_mul ((pairStableElt_genGroup hraw_stab _ ((genGroup rawDiag).mul_mem hph_raw hk'.2)))
                (pairStableElt_inv hph_stab),
                sndPerm_mul hph_stab (pairStableElt_pairPerm k 1),
                sndPerm_inv hph_stab, sndPerm_pairPerm, mul_one, mul_inv_cancel]
            have hpair := pairPerm_fst_snd_eq (pairStableElt_genGroup hraw_stab _ hconj_raw)
            rw [heq_f, heq_s] at hpair
            exact hpair.symm
          rw [hpair_eq] at hconj_raw
          exact (hker_iff _).2 ⟨(genGroup hGens).mul_mem ((genGroup hGens).mul_mem hh hk'.1)
            ((genGroup hGens).inv_mem hh), hconj_raw⟩
        have hvalid : SymQuotCand.Valid hGens ⟨kerGens, diagGens⟩ := by
          refine ⟨hm, hker_len, fun k hk => (hker_iff k).1 hk |>.1, hker_norm,
            hdiag_stab, hdiag_fst, fun p hp hfst => hgraph_raw p (hdiag_le_raw hp) hfst,
            fun k hk => mem_genGroup_of_mem (List.mem_append_right _ (List.mem_map_of_mem hk)),
            fun h hh => ?_, hdiag_alt⟩
          have hh_fst : h ∈ genGroup (diagGens.map (fstPerm r m)) := by rwa [hdiag_fst]
          obtain ⟨p, hp_diag, hp_fst⟩ := exists_fstPerm_eq_mem_genGroup' hdiag_stab hh_fst
          have hp_stab := pairStableElt_genGroup hdiag_stab p hp_diag
          have hp_eq : pairPerm h (sndPerm r m p) = p := by
            rw [← hp_fst]; exact pairPerm_fst_snd_eq hp_stab
          refine ⟨sndPerm r m p, hp_eq.symm ▸ hp_diag, ?_⟩
          constructor
          · intro hq1
            rw [hq1] at hp_eq
            exact (hker_iff h).2 ⟨hh, hdiag_le_raw (hp_eq.symm ▸ hp_diag)⟩
          · intro hk
            have hp1_raw := (hker_iff h).1 hk |>.2
            have hdiff : (pairPerm h 1)⁻¹ * p ∈ genGroup rawDiag :=
              (genGroup rawDiag).mul_mem ((genGroup rawDiag).inv_mem hp1_raw) (hdiag_le_raw hp_diag)
            have hfst1 : fstPerm r m ((pairPerm h 1)⁻¹ * p) = 1 := by
              rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm h 1)) hp_stab,
                fstPerm_inv (pairStableElt_pairPerm h 1), fstPerm_pairPerm, hp_fst, inv_mul_cancel]
            have hsnd1 := hgraph_raw _ hdiff hfst1
            rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm h 1)) hp_stab,
              sndPerm_inv (pairStableElt_pairPerm h 1), sndPerm_pairPerm, inv_one, one_mul] at hsnd1
            exact hsnd1
        have hinter : genGroup kerGens ⊓ genGroup gGens = genGroup subG.kerGens := by
          apply le_antisymm
          · rintro g ⟨hg_ker, hg_G⟩
            have hpair1 : pairPerm g 1 ∈ genGroup rawDiag := (hker_iff g).1 hg_ker |>.2
            obtain ⟨q, hq_sub, hq_iff⟩ := hSub.2.2.2.2.2.2.2.1 g hg_G
            have hq_raw : pairPerm g q ∈ genGroup rawDiag := by
              have hle : genGroup subG.diagGens ≤ genGroup rawDiag := by
                rw [genGroup_le_iff]; intro p hp; exact mem_genGroup_of_mem (List.mem_append_right _ hp)
              exact hle hq_sub
            have hdiff : (pairPerm g 1)⁻¹ * pairPerm g q ∈ genGroup rawDiag :=
              (genGroup rawDiag).mul_mem ((genGroup rawDiag).inv_mem hpair1) hq_raw
            have hfst : fstPerm r m ((pairPerm g 1)⁻¹ * pairPerm g q) = 1 := by
              rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm g 1))
                (pairStableElt_pairPerm g q),
                fstPerm_inv (pairStableElt_pairPerm g 1), fstPerm_pairPerm, fstPerm_pairPerm,
                inv_mul_cancel]
            have hsnd := hgraph_raw _ hdiff hfst
            rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm g 1))
              (pairStableElt_pairPerm g q),
              sndPerm_inv (pairStableElt_pairPerm g 1), sndPerm_pairPerm, sndPerm_pairPerm,
              inv_one, one_mul] at hsnd
            exact hq_iff.1 hsnd
          · intro g hg
            have hg_G : g ∈ genGroup gGens := hSub.2.1 hg
            have hk_mem : ∀ k ∈ genGroup subG.kerGens, pairPerm k 1 ∈ genGroup subG.diagGens := by
              intro k hk
              obtain ⟨q, hq_sub, hq_iff⟩ := hSub.2.2.2.2.2.2.2.1 k (hSub.2.1 hk)
              rwa [hq_iff.2 hk] at hq_sub
            have hk_raw : pairPerm g 1 ∈ genGroup rawDiag := by
              have hle : genGroup subG.diagGens ≤ genGroup rawDiag := by
                rw [genGroup_le_iff]; intro p hp; exact mem_genGroup_of_mem (List.mem_append_right _ hp)
              exact hle (hk_mem g hg)
            exact ⟨(hker_iff g).2 ⟨hG_le hg_G, hk_raw⟩, hg_G⟩
        have hdiag_len : diagGens.length ≤ hGens.length + r * r := by
          simp only [diagGens, List.length_append, List.length_zipWith, List.length_map,
            hlen_u, min_self]
          omega
        exact ⟨hvalid, hinter, hdiag_len⟩
      · rw [ite_eq_right hgker, Prog.run_pure'] at hres
        cases hres
  · rw [dite_eq_right hm, Prog.run_pure'] at hres
    cases hres

private lemma liftAlt_φG_range_eq_alt {r m : ℕ} (hm : 5 ≤ m)
    {H G : Subgroup (Perm (Fin r))} (hG_le : G ≤ H)
    (hG_norm : ∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G)
    (φ : H →* Perm (Fin m)) (hAlt_le : alternatingGroup (Fin m) ≤ φ.range)
    (ρ : G →* alternatingGroup (Fin m)) (hρ_surj : Function.Surjective ρ)
    (hφG_ker : (φ.comp (Subgroup.inclusion hG_le)).ker = ρ.ker) :
    (φ.comp (Subgroup.inclusion hG_le)).range = alternatingGroup (Fin m) := by
  let ι : G →* H := Subgroup.inclusion hG_le
  let φG : G →* Perm (Fin m) := φ.comp ι
  let Q := alternatingGroup (Fin m)
  have hsimp : IsSimpleGroup Q :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hm)
  have hcardQ : Nat.card Q = Nat.card φG.range := by
    have hc1 : Nat.card (G ⧸ ρ.ker) = Nat.card Q :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ hρ_surj).toEquiv
    have hc2 : Nat.card (G ⧸ φG.ker) = Nat.card φG.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φG).toEquiv
    calc Nat.card Q = Nat.card (G ⧸ ρ.ker) := hc1.symm
      _ = Nat.card (G ⧸ φG.ker) := by rw [hφG_ker]
      _ = Nat.card φG.range := hc2
  have hinter_norm : (φG.range.comap Q.subtype).Normal := by
    refine ⟨fun n hn a => ?_⟩
    change (a.1 * n.1 * a.1⁻¹) ∈ φG.range
    have ha_φ : a.1 ∈ φ.range := hAlt_le a.2
    rcases ha_φ with ⟨h, hh⟩
    rcases hn with ⟨g, hg⟩
    have hconj_G : h.1 * g.1 * h.1⁻¹ ∈ G := hG_norm h.1 h.2 g.1 g.2
    refine ⟨⟨h.1 * g.1 * h.1⁻¹, hconj_G⟩, ?_⟩
    have heq : ι ⟨h.1 * g.1 * h.1⁻¹, hconj_G⟩ = h * ι g * h⁻¹ := by ext; rfl
    change φ (ι ⟨h.1 * g.1 * h.1⁻¹, hconj_G⟩) = a.1 * n.1 * a.1⁻¹
    rw [heq, map_mul, map_mul, map_inv, hh]
    change a.1 * φG g * a.1⁻¹ = a.1 * n.1 * a.1⁻¹
    rw [hg]
    rfl
  rcases hsimp.eq_bot_or_eq_top_of_normal (φG.range.comap Q.subtype) with hbot | htop
  · exfalso
    have hcard_inter : Nat.card ↥(φG.range ⊓ Q) = 1 := by
      have hc : Nat.card ↥(φG.range.comap Q.subtype) = 1 := by rw [hbot]; simp
      have heq : Nat.card ↥(φG.range ⊓ Q) = Nat.card ↥(φG.range.comap Q.subtype) := by
        let e : ↥(φG.range ⊓ Q) ≃ ↥(φG.range.comap Q.subtype) :=
          { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
            invFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        exact Nat.card_congr e
      rw [heq, hc]
    have hidx_le2 : (φG.range ⊓ Q).relIndex φG.range ≤ 2 := by
      have h1 : Q.relIndex φ.range ≤ 2 := by
        rcases alt_le_subgroup_cases (by omega : 2 ≤ m) hAlt_le with h | h
        · rw [h, Subgroup.relIndex_self]; omega
        · rw [h]
          have hrel_top : Q.relIndex (⊤ : Subgroup (Perm (Fin m))) = Q.index := by
            let e : (⊤ : Subgroup (Perm (Fin m))) ⧸ (Q.subgroupOf ⊤) → Perm (Fin m) ⧸ Q :=
              Quotient.lift (fun x : (⊤ : Subgroup (Perm (Fin m))) => QuotientGroup.mk x.1)
                fun x₁ x₂ hr => by
                  replace hr : x₁⁻¹ * x₂ ∈ Q.subgroupOf ⊤ := QuotientGroup.leftRel_apply.1 hr
                  exact Quotient.sound' (QuotientGroup.leftRel_apply.2 hr)
            have he_bij : Function.Bijective e := by
              refine ⟨fun q₁ q₂ hq => ?_, fun q => ?_⟩
              · induction q₁ using Quotient.inductionOn' with | _ x₁ =>
                induction q₂ using Quotient.inductionOn' with | _ x₂ =>
                have hq' : x₁.1⁻¹ * x₂.1 ∈ Q := QuotientGroup.eq.1 hq
                exact Quotient.sound' (QuotientGroup.leftRel_apply.2 hq')
              · induction q using Quotient.inductionOn' with | _ x =>
                exact ⟨QuotientGroup.mk ⟨x, Subgroup.mem_top _⟩, rfl⟩
            exact Nat.card_congr (Equiv.ofBijective e he_bij)
          rw [hrel_top]
          have hcA := card_alt_eq_half_fact (m := m) (by omega)
          have hmP := Subgroup.index_mul_card (alternatingGroup (Fin m))
          have hP : Nat.card (Perm (Fin m)) = m.factorial := by
            rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
          have hpos : 0 < Nat.card (alternatingGroup (Fin m)) := Nat.card_pos
          rw [hP] at hmP
          nlinarith
      let f : φG.range ⧸ ((φG.range ⊓ Q).subgroupOf φG.range) → φ.range ⧸ (Q.subgroupOf φ.range) :=
        Quotient.lift (fun x : φG.range => QuotientGroup.mk (⟨x.1, by
          rcases x.2 with ⟨g, hg⟩
          exact ⟨ι g, by simpa [φG] using hg⟩⟩ : φ.range)) fun x₁ x₂ hr => by
          replace hr : x₁⁻¹ * x₂ ∈ (φG.range ⊓ Q).subgroupOf φG.range :=
            QuotientGroup.leftRel_apply.1 hr
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          exact hr.2
      have hf_inj : Function.Injective f := fun q₁ q₂ h => by
        induction q₁ using Quotient.inductionOn' with | _ x₁ =>
        induction q₂ using Quotient.inductionOn' with | _ x₂ =>
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        have hq := QuotientGroup.eq.1 h
        exact ⟨φG.range.mul_mem (φG.range.inv_mem x₁.2) x₂.2, hq⟩
      exact (Nat.card_le_card_of_injective f hf_inj).trans h1
    have hm_inter : (φG.range ⊓ Q).relIndex φG.range * Nat.card ↥(φG.range ⊓ Q) = Nat.card ↥φG.range := by
      have hm := Subgroup.index_mul_card ((φG.range ⊓ Q).subgroupOf φG.range)
      have hc : Nat.card ↥((φG.range ⊓ Q).subgroupOf φG.range) = Nat.card ↥(φG.range ⊓ Q) := by
        let e : ↥((φG.range ⊓ Q).subgroupOf φG.range) ≃ ↥(φG.range ⊓ Q) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        exact Nat.card_congr e
      change (φG.range ⊓ Q).relIndex φG.range * Nat.card ↥((φG.range ⊓ Q).subgroupOf φG.range) =
          Nat.card ↥φG.range at hm
      rwa [hc] at hm
    rw [hcard_inter, mul_one] at hm_inter
    have hle_Q60 : 60 ≤ Nat.card Q := by
      have hcA := card_alt_eq_half_fact (m := m) (by omega)
      have hfac : Nat.factorial 5 ≤ m.factorial := Nat.factorial_le hm
      have h5 : Nat.factorial 5 = 120 := by decide
      change 60 ≤ Nat.card (alternatingGroup (Fin m))
      omega
    omega
  · have hQ_le : Q ≤ φG.range := fun a ha => by
      have ha' : (⟨a, ha⟩ : Q) ∈ φG.range.comap Q.subtype := htop ▸ Subgroup.mem_top _
      exact ha'
    exact (Subgroup.eq_of_le_of_card_ge hQ_le hcardQ.symm.le).symm

private lemma liftAlt_rawDiag_conj {r m : ℕ}
    {hGens gGens : List (Perm (Fin r))} {subG : SimpleQuotCand r (.alt m)}
    (hG_le : genGroup gGens ≤ genGroup hGens)
    (hG_norm : ∀ h ∈ genGroup hGens, ∀ g ∈ genGroup gGens, h * g * h⁻¹ ∈ genGroup gGens)
    (hSub : subG.Valid gGens)
    (ρ : genGroup gGens →* alternatingGroup (Fin m))
    (hρ_pair : ∀ g : genGroup gGens, pairPerm g.1 (ρ g).1 ∈ genGroup subG.diagGens)
    {uList : List (Perm (Fin m))} (hlen_u : uList.length = hGens.length)
    (hu_conj : ∀ (i : ℕ) (hi : i < hGens.length), ∀ g : genGroup gGens,
      uList[i]'(hlen_u.symm ▸ hi) * (ρ g).1 * (uList[i]'(hlen_u.symm ▸ hi))⁻¹ =
        (ρ ⟨hGens[i] * g.1 * hGens[i]⁻¹,
          hG_norm hGens[i] (mem_genGroup_of_mem (List.getElem_mem hi)) g.1 g.2⟩).1)
    {p : Perm (Fin (r + m))}
    (hp : p ∈ genGroup (List.zipWith pairPerm hGens uList ++ subG.diagGens)) :
    ∃ hpH : fstPerm r m p ∈ genGroup hGens,
      ∀ g : genGroup gGens, sndPerm r m p * (ρ g).1 * (sndPerm r m p)⁻¹ =
        (ρ ⟨fstPerm r m p * g.1 * (fstPerm r m p)⁻¹,
          hG_norm (fstPerm r m p) hpH g.1 g.2⟩).1 := by
  let H := genGroup hGens
  let G := genGroup gGens
  let rawDiag := List.zipWith pairPerm hGens uList ++ subG.diagGens
  have hraw_stab : ∀ q ∈ rawDiag, PairStableElt r m q := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · rw [zipWith_eq_map_zip, List.mem_map] at hq
      rcases hq with ⟨pr, _, rfl⟩
      exact pairStableElt_pairPerm pr.1 pr.2
    · exact hSub.2.2.2.1 q hq
  change p ∈ genGroup rawDiag at hp
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    rcases List.mem_append.1 hx with hx | hx
    · rw [zipWith_eq_map_zip, List.mem_map] at hx
      rcases hx with ⟨⟨h, u⟩, hhu, rfl⟩
      obtain ⟨i, hi, hhi⟩ := List.mem_iff_getElem.1 hhu
      have hi_h : i < hGens.length := by simp at hi; omega
      have hu_eq : u = uList[i]'(hlen_u.symm ▸ hi_h) := by
        have := congrArg Prod.snd hhi
        simpa [List.getElem_zip] using this.symm
      have hh_eq : h = hGens[i] := by
        have := congrArg Prod.fst hhi
        simpa [List.getElem_zip] using this.symm
      subst hh_eq
      rw [fstPerm_pairPerm, sndPerm_pairPerm, hu_eq]
      exact ⟨mem_genGroup_of_mem (List.getElem_mem hi_h), hu_conj i hi_h⟩
    · have hx_stab := hSub.2.2.2.1 x hx
      have hxG : fstPerm r m x ∈ G := by
        dsimp only [G]; rw [← hSub.2.2.2.2.1]; exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
      refine ⟨hG_le hxG, fun g => ?_⟩
      have hdiff : (pairPerm (fstPerm r m x) (ρ ⟨fstPerm r m x, hxG⟩).1)⁻¹ * x ∈
          genGroup subG.diagGens :=
        (genGroup subG.diagGens).mul_mem
          ((genGroup subG.diagGens).inv_mem (hρ_pair ⟨fstPerm r m x, hxG⟩))
          (mem_genGroup_of_mem hx)
      have hfst : fstPerm r m ((pairPerm (fstPerm r m x) (ρ ⟨fstPerm r m x, hxG⟩).1)⁻¹ * x) = 1 := by
        rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) hx_stab,
          fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, inv_mul_cancel]
      have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
      rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) hx_stab,
        sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm] at hsnd
      have h1 : sndPerm r m x = (ρ ⟨fstPerm r m x, hxG⟩).1 :=
        (inv_mul_eq_one.1 hsnd).symm
      rw [h1]
      have hconj_G : (⟨fstPerm r m x * g.1 * (fstPerm r m x)⁻¹,
          hG_norm _ (hG_le hxG) g.1 g.2⟩ : G) =
          ⟨fstPerm r m x, hxG⟩ * g * ⟨fstPerm r m x, hxG⟩⁻¹ := by ext; rfl
      rw [hconj_G, map_mul, map_mul, map_inv]
      rfl
  | one =>
    rw [fstPerm_one, sndPerm_one]
    exact ⟨H.one_mem, fun g => by simp⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨hxH, hxc⟩ := ihx
    obtain ⟨hyH, hyc⟩ := ihy
    have hx_s := pairStableElt_genGroup hraw_stab x hx
    have hy_s := pairStableElt_genGroup hraw_stab y hy
    rw [fstPerm_mul hx_s hy_s, sndPerm_mul hx_s hy_s]
    refine ⟨H.mul_mem hxH hyH, fun g => ?_⟩
    have yg : (fstPerm r m y) * g.1 * (fstPerm r m y)⁻¹ ∈ G := hG_norm _ hyH g.1 g.2
    have hlhs : (sndPerm r m x * sndPerm r m y) * (ρ g).1 * (sndPerm r m x * sndPerm r m y)⁻¹ =
        (ρ ⟨fstPerm r m x * (fstPerm r m y * g.1 * (fstPerm r m y)⁻¹) * (fstPerm r m x)⁻¹,
          hG_norm _ hxH _ yg⟩).1 := by
      calc (sndPerm r m x * sndPerm r m y) * (ρ g).1 * (sndPerm r m x * sndPerm r m y)⁻¹
          = sndPerm r m x * (sndPerm r m y * (ρ g).1 * (sndPerm r m y)⁻¹) * (sndPerm r m x)⁻¹ := by
            group
        _ = sndPerm r m x * (ρ ⟨fstPerm r m y * g.1 * (fstPerm r m y)⁻¹, yg⟩).1 * (sndPerm r m x)⁻¹ := by
            rw [hyc g]
        _ = (ρ ⟨fstPerm r m x * (fstPerm r m y * g.1 * (fstPerm r m y)⁻¹) * (fstPerm r m x)⁻¹,
            hG_norm _ hxH _ yg⟩).1 := hxc _
    have hsub_eq : (⟨fstPerm r m x * (fstPerm r m y * g.1 * (fstPerm r m y)⁻¹) * (fstPerm r m x)⁻¹,
        hG_norm _ hxH _ yg⟩ : G) =
        ⟨(fstPerm r m x * fstPerm r m y) * g.1 * (fstPerm r m x * fstPerm r m y)⁻¹,
          hG_norm _ (H.mul_mem hxH hyH) g.1 g.2⟩ :=
      Subtype.ext (by group)
    exact hlhs.trans (congrArg (fun z : alternatingGroup (Fin m) => z.1) (congrArg ρ hsub_eq))
  | inv x hx ihx =>
    obtain ⟨hxH, hxc⟩ := ihx
    have hx_s := pairStableElt_genGroup hraw_stab x hx
    rw [fstPerm_inv hx_s, sndPerm_inv hx_s]
    refine ⟨H.inv_mem hxH, fun g => ?_⟩
    have xg : (fstPerm r m x)⁻¹ * g.1 * ((fstPerm r m x)⁻¹)⁻¹ ∈ G :=
      hG_norm _ (H.inv_mem hxH) g.1 g.2
    have heq := hxc ⟨(fstPerm r m x)⁻¹ * g.1 * ((fstPerm r m x)⁻¹)⁻¹, xg⟩
    have hsub_eq : (⟨fstPerm r m x * ((fstPerm r m x)⁻¹ * g.1 * ((fstPerm r m x)⁻¹)⁻¹) *
        (fstPerm r m x)⁻¹, hG_norm _ hxH _ xg⟩ : G) = g := Subtype.ext (by group)
    have hval_eq := congrArg (fun z : alternatingGroup (Fin m) => z.1) (congrArg ρ hsub_eq)
    rw [hval_eq] at heq
    calc (sndPerm r m x)⁻¹ * (ρ g).1 * ((sndPerm r m x)⁻¹)⁻¹
        = (sndPerm r m x)⁻¹ * (sndPerm r m x * (ρ ⟨_, xg⟩).1 * (sndPerm r m x)⁻¹) *
          sndPerm r m x := by rw [heq]; group
      _ = (ρ ⟨_, xg⟩).1 := by group

theorem liftAltQuotToSymP_complete (O : GOracle) {r m : ℕ} (hm : 5 ≤ m)
    {hGens gGens : List (Perm (Fin r))} {subG : SimpleQuotCand r (.alt m)}
    (hG_le : genGroup gGens ≤ genGroup hGens)
    (hG_norm : ∀ h ∈ genGroup hGens, ∀ g ∈ genGroup gGens, h * g * h⁻¹ ∈ genGroup gGens)
    (hSub : subG.Valid gGens)
    (φ : genGroup hGens →* Perm (Fin m))
    (hAlt_le : alternatingGroup (Fin m) ≤ φ.range)
    (hKer_match : φ.ker.map (genGroup hGens).subtype ⊓ genGroup gGens = genGroup subG.kerGens) :
    ∃ cand, (liftAltQuotToSymP r m hGens gGens subG).run O = some cand ∧
      cand.Valid hGens ∧
      genGroup cand.kerGens = φ.ker.map (genGroup hGens).subtype := by
  let H := genGroup hGens
  let G := genGroup gGens
  set sGens := subG.diagGens.map (sndPerm r m)
  have hs_alt : genGroup sGens = alternatingGroup (Fin m) := hSub.2.2.2.2.2.2.2.2.2
  let ρFun : G → Perm (Fin m) := fun g => Classical.choose (hSub.2.2.2.2.2.2.2.1 g.1 g.2)
  have hρ_spec : ∀ g : G, pairPerm g.1 (ρFun g) ∈ genGroup subG.diagGens ∧
      (ρFun g = 1 ↔ g.1 ∈ genGroup subG.kerGens) :=
    fun g => Classical.choose_spec (hSub.2.2.2.2.2.2.2.1 g.1 g.2)
  have hρ_alt : ∀ g : G, ρFun g ∈ alternatingGroup (Fin m) := fun g => by
    rw [← hs_alt]
    have hmem := sndPerm_mem_genGroup' hSub.2.2.2.1 (hρ_spec g).1
    rwa [sndPerm_pairPerm] at hmem
  let ρ : G →* alternatingGroup (Fin m) :=
    { toFun := fun g => ⟨ρFun g, hρ_alt g⟩
      map_one' := by
        apply Subtype.ext
        have h1 := (hρ_spec 1).1
        have hsnd := hSub.2.2.2.2.2.1 (pairPerm (1 : Perm (Fin r)) (ρFun 1)) h1
          (fstPerm_pairPerm 1 (ρFun 1))
        rwa [sndPerm_pairPerm] at hsnd
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        have hmul : pairPerm (g₁ * g₂).1 (ρFun g₁ * ρFun g₂) ∈ genGroup subG.diagGens := by
          change pairPerm (g₁.1 * g₂.1) (ρFun g₁ * ρFun g₂) ∈ genGroup subG.diagGens
          rw [pairPerm_mul]
          exact (genGroup subG.diagGens).mul_mem (hρ_spec g₁).1 (hρ_spec g₂).1
        have hdiff : (pairPerm (g₁ * g₂).1 (ρFun (g₁ * g₂)))⁻¹ *
            pairPerm (g₁ * g₂).1 (ρFun g₁ * ρFun g₂) ∈ genGroup subG.diagGens :=
          (genGroup subG.diagGens).mul_mem ((genGroup subG.diagGens).inv_mem (hρ_spec (g₁ * g₂)).1) hmul
        have hfst : fstPerm r m ((pairPerm (g₁ * g₂).1 (ρFun (g₁ * g₂)))⁻¹ *
            pairPerm (g₁ * g₂).1 (ρFun g₁ * ρFun g₂)) = 1 := by
          rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
            fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
        have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
        rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
          sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, sndPerm_pairPerm] at hsnd
        exact inv_mul_eq_one.1 hsnd }
  have hρ_surj : Function.Surjective ρ := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ genGroup (subG.diagGens.map (sndPerm r m)) := hs_alt ▸ ha
    have hex_p : ∀ z ∈ genGroup (subG.diagGens.map (sndPerm r m)),
        ∃ p ∈ genGroup subG.diagGens, sndPerm r m p = z := by
      intro z hz
      unfold genGroup at hz
      induction hz using Subgroup.closure_induction with
      | mem x hx =>
        rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
        exact ⟨p, mem_genGroup_of_mem hp, rfl⟩
      | one => exact ⟨1, (genGroup _).one_mem, sndPerm_one r m⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨px, hpx, rfl⟩ := ihx
        obtain ⟨py, hpy, rfl⟩ := ihy
        exact ⟨px * py, (genGroup _).mul_mem hpx hpy,
          sndPerm_mul (pairStableElt_genGroup hSub.2.2.2.1 px hpx)
            (pairStableElt_genGroup hSub.2.2.2.1 py hpy)⟩
      | inv x _ ihx =>
        obtain ⟨px, hpx, rfl⟩ := ihx
        exact ⟨px⁻¹, (genGroup _).inv_mem hpx,
          sndPerm_inv (pairStableElt_genGroup hSub.2.2.2.1 px hpx)⟩
    obtain ⟨p, hp, hps⟩ := hex_p a ha'
    have hpg : fstPerm r m p ∈ G := by
      dsimp only [G]
      rw [← hSub.2.2.2.2.1]
      exact fstPerm_mem_genGroup' hSub.2.2.2.1 hp
    refine ⟨⟨fstPerm r m p, hpg⟩, Subtype.ext ?_⟩
    have hdiff : (pairPerm (fstPerm r m p) (ρFun ⟨fstPerm r m p, hpg⟩))⁻¹ * p ∈ genGroup subG.diagGens :=
      (genGroup subG.diagGens).mul_mem
        ((genGroup subG.diagGens).inv_mem (hρ_spec ⟨fstPerm r m p, hpg⟩).1) hp
    have hfst : fstPerm r m ((pairPerm (fstPerm r m p) (ρFun ⟨fstPerm r m p, hpg⟩))⁻¹ * p) = 1 := by
      rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _))
        (pairStableElt_genGroup hSub.2.2.2.1 p hp),
        fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, inv_mul_cancel]
    have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
    rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _))
      (pairStableElt_genGroup hSub.2.2.2.1 p hp),
      sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, hps] at hsnd
    exact inv_mul_eq_one.1 hsnd
  let ι : G →* H := Subgroup.inclusion hG_le
  let φG : G →* Perm (Fin m) := φ.comp ι
  have hφG_ker : φG.ker = ρ.ker := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    have h1 : φG g = 1 ↔ g.1 ∈ φ.ker.map H.subtype := by
      simp only [φG, MonoidHom.comp_apply, Subgroup.mem_map, Subgroup.coe_subtype,
        MonoidHom.mem_ker]
      constructor
      · intro h
        exact ⟨ι g, h, rfl⟩
      · rintro ⟨x, hx, hxg⟩
        have hEq : ι g = x := Subtype.ext hxg.symm
        rwa [hEq]
    have h2 : ρ g = 1 ↔ g.1 ∈ genGroup subG.kerGens := by
      rw [Subtype.ext_iff]
      exact (hρ_spec g).2
    rw [h1, h2, ← hKer_match]
    exact ⟨fun hm => ⟨hm, g.2⟩, fun hm => hm.1⟩
  have hφG_range : φG.range = alternatingGroup (Fin m) :=
    liftAlt_φG_range_eq_alt hm hG_le hG_norm φ hAlt_le ρ hρ_surj hφG_ker
  have hφG_alt : ∀ g : G, φG g ∈ alternatingGroup (Fin m) := fun g =>
    hφG_range ▸ ⟨g, rfl⟩
  let φG_alt : G →* alternatingGroup (Fin m) :=
    { toFun := fun g => ⟨φG g, hφG_alt g⟩
      map_one' := Subtype.ext (map_one φG)
      map_mul' := fun g₁ g₂ => Subtype.ext (map_mul φG g₁ g₂) }
  have hφG_surj : Function.Surjective φG_alt := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ φG.range := hφG_range.symm ▸ ha
    rcases ha' with ⟨g, hg⟩
    exact ⟨g, Subtype.ext hg⟩
  have hker_eq2 : φG_alt.ker = ρ.ker := by
    rw [← hφG_ker]
    ext g
    simp [φG_alt, MonoidHom.mem_ker, Subtype.ext_iff]
  let e1 := QuotientGroup.quotientKerEquivOfSurjective ρ hρ_surj
  let e2 := QuotientGroup.quotientKerEquivOfSurjective φG_alt hφG_surj
  let e3 := QuotientGroup.quotientMulEquivOfEq hker_eq2.symm
  let Φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m) := e1.symm.trans (e3.trans e2)
  have hΦ_ext : ∀ g : G, (Φ (ρ g)).1 = φG g := fun g => by
    have he1 : e1.symm (ρ g) = QuotientGroup.mk g := e1.symm_apply_apply (QuotientGroup.mk g)
    have hval : Φ (ρ g) = φG_alt g := by
      dsimp only [Φ]
      simp only [MulEquiv.trans_apply, he1]
      rfl
    exact congrArg Subtype.val hval
  set kImgs := (siftLeftListP r m subG.diagGens gGens).run O
  have hkg_list : ∀ g ∈ gGens, ∃ q : Perm (Fin m), pairPerm g q ∈ genGroup subG.diagGens :=
    fun g hg => let ⟨q, hq, _⟩ := hSub.2.2.2.2.2.2.2.1 g (mem_genGroup_of_mem hg); ⟨q, hq⟩
  have hkImgs_spec := siftLeftListP_spec O subG.diagGens hSub.2.2.2.1 hSub.2.2.2.2.2.1 hkg_list
  have hkImgs_eq : ∀ (i : ℕ) (hi : i < gGens.length),
      kImgs[i]'(hkImgs_spec.1.symm ▸ hi) = ρFun ⟨gGens[i], mem_genGroup_of_mem (List.getElem_mem hi)⟩ := by
    intro i hi
    have hp1 := hkImgs_spec.2 ⟨i, hi⟩
    have hp2 := (hρ_spec ⟨gGens[i], mem_genGroup_of_mem (List.getElem_mem hi)⟩).1
    have hdiff : (pairPerm gGens[i] (ρFun ⟨gGens[i], mem_genGroup_of_mem (List.getElem_mem hi)⟩))⁻¹ *
        pairPerm gGens[i] (kImgs[i]'(hkImgs_spec.1.symm ▸ hi)) ∈ genGroup subG.diagGens :=
      (genGroup subG.diagGens).mul_mem ((genGroup subG.diagGens).inv_mem hp2) hp1
    have hfst : fstPerm r m ((pairPerm gGens[i] (ρFun ⟨gGens[i], mem_genGroup_of_mem (List.getElem_mem hi)⟩))⁻¹ *
        pairPerm gGens[i] (kImgs[i]'(hkImgs_spec.1.symm ▸ hi))) = 1 := by
      rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
        fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
    have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
    rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
      sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, sndPerm_pairPerm] at hsnd
    exact (inv_mul_eq_one.1 hsnd).symm
  have hkImgs_gen : genGroup kImgs = genGroup sGens := by
    have hk_sub : kImgs.length = gGens.length := hkImgs_spec.1
    apply le_antisymm
    · rw [genGroup_le_iff]
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
      have hi_g : i < gGens.length := hk_sub ▸ hi
      rw [hkImgs_eq i hi_g, hs_alt]
      exact hρ_alt _
    · rw [hs_alt]
      have hρ_in : ∀ (w : Perm (Fin r)) (hw : w ∈ G), ρFun ⟨w, hw⟩ ∈ genGroup kImgs := by
        intro w hw
        induction hw using Subgroup.closure_induction with
        | mem x hx =>
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
          have hmem : kImgs[i]'(hk_sub.symm ▸ hi) ∈ kImgs := List.getElem_mem _
          rw [hkImgs_eq i hi] at hmem
          exact mem_genGroup_of_mem hmem
        | one =>
          have h1 : (ρ (1 : G)).1 = (1 : Perm (Fin m)) := by rw [map_one]; rfl
          change (ρ ⟨1, G.one_mem⟩).1 ∈ genGroup kImgs
          have h1' : (⟨1, G.one_mem⟩ : G) = 1 := rfl
          rw [h1', h1]
          exact (genGroup kImgs).one_mem
        | mul x y hx hy ihx ihy =>
          have hmul : ρFun ⟨x * y, G.mul_mem hx hy⟩ = ρFun ⟨x, hx⟩ * ρFun ⟨y, hy⟩ := by
            have := map_mul ρ ⟨x, hx⟩ ⟨y, hy⟩
            exact congrArg Subtype.val this
          rw [hmul]
          exact (genGroup kImgs).mul_mem ihx ihy
        | inv x hx ihx =>
          have hinv : ρFun ⟨x⁻¹, G.inv_mem hx⟩ = (ρFun ⟨x, hx⟩)⁻¹ := by
            have := map_inv ρ ⟨x, hx⟩
            exact congrArg Subtype.val this
          rw [hinv]
          exact (genGroup kImgs).inv_mem ihx
      intro a ha
      obtain ⟨g, hg⟩ := hρ_surj ⟨a, ha⟩
      have ha_eq : a = (ρ g).1 := (congrArg Subtype.val hg).symm
      rw [ha_eq]
      exact hρ_in g.1 g.2
  have hstep_h : ∀ (h : Perm (Fin r)) (hh : h ∈ hGens), ∃ u : Perm (Fin m),
      (liftAltStepP r m gGens subG kImgs h).run O = some u ∧
      ∀ g : G, u * (ρ g).1 * u⁻¹ = (ρ ⟨h * g.1 * h⁻¹, hG_norm h (mem_genGroup_of_mem hh) g.1 g.2⟩).1 := by
    intro h hh
    have hhH : h ∈ H := mem_genGroup_of_mem hh
    obtain ⟨u, hu_conj⟩ := aut_alternating_conj_symm hm Φ.symm (φ ⟨h, hhH⟩)
    refine ⟨u, ?_, ?_⟩
    · dsimp only [liftAltStepP]
      rw [Prog.run_bind]
      let conjGens := gGens.map fun g => h * g * h⁻¹
      set bList := (siftLeftListP r m subG.diagGens conjGens).run O
      have hcg_list : ∀ c ∈ conjGens, ∃ q : Perm (Fin m), pairPerm c q ∈ genGroup subG.diagGens := by
        intro c hc
        rcases List.mem_map.1 hc with ⟨g, hg, rfl⟩
        obtain ⟨q, hq, _⟩ := hSub.2.2.2.2.2.2.2.1 _ (hG_norm h hhH g (mem_genGroup_of_mem hg))
        exact ⟨q, hq⟩
      have hb_spec := siftLeftListP_spec O subG.diagGens hSub.2.2.2.1 hSub.2.2.2.2.2.1 hcg_list
      have hb_eq : ∀ (i : ℕ) (hi : i < gGens.length),
          bList[i]'(by rw [hb_spec.1]; simpa [conjGens] using hi) =
            ρFun ⟨h * gGens[i] * h⁻¹, hG_norm h hhH _ (mem_genGroup_of_mem (List.getElem_mem hi))⟩ := by
        intro i hi
        have hi_c : i < conjGens.length := by simpa [conjGens] using hi
        have hc_mem : conjGens[i] = h * gGens[i] * h⁻¹ := by simp [conjGens]
        have hg_G : conjGens[i] ∈ G := by
          rw [hc_mem]; exact hG_norm h hhH _ (mem_genGroup_of_mem (List.getElem_mem hi))
        have hp1 := hb_spec.2 ⟨i, hi_c⟩
        have hp2 := (hρ_spec ⟨conjGens[i], hg_G⟩).1
        have hdiff : (pairPerm conjGens[i] (ρFun ⟨conjGens[i], hg_G⟩))⁻¹ *
            pairPerm conjGens[i] (bList[i]'(hb_spec.1.symm ▸ hi_c)) ∈ genGroup subG.diagGens :=
          (genGroup subG.diagGens).mul_mem ((genGroup subG.diagGens).inv_mem hp2) hp1
        have hfst : fstPerm r m ((pairPerm conjGens[i] (ρFun ⟨conjGens[i], hg_G⟩))⁻¹ *
            pairPerm conjGens[i] (bList[i]'(hb_spec.1.symm ▸ hi_c))) = 1 := by
          rw [fstPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
            fstPerm_inv (pairStableElt_pairPerm _ _), fstPerm_pairPerm, fstPerm_pairPerm, inv_mul_cancel]
        have hsnd := hSub.2.2.2.2.2.1 _ hdiff hfst
        rw [sndPerm_mul (pairStableElt_inv (pairStableElt_pairPerm _ _)) (pairStableElt_pairPerm _ _),
          sndPerm_inv (pairStableElt_pairPerm _ _), sndPerm_pairPerm, sndPerm_pairPerm] at hsnd
        have heq := (inv_mul_eq_one.1 hsnd).symm
        have hsub_c : (⟨conjGens[i], hg_G⟩ : G) =
            ⟨h * gGens[i] * h⁻¹, hG_norm h hhH _ (mem_genGroup_of_mem (List.getElem_mem hi))⟩ :=
          Subtype.ext hc_mem
        simpa [hsub_c] using heq
      have hlen_kb : kImgs.length = bList.length := by
        rw [hkImgs_spec.1, hb_spec.1]; simp [conjGens]
      have hconj_zip : ∀ pr ∈ List.zip kImgs bList, u * pr.1 * u⁻¹ = pr.2 := by
        intro pr hpr
        obtain ⟨i, hi, hpr_eq⟩ := List.mem_iff_getElem.1 hpr
        have hi_k : i < kImgs.length := by simp [List.length_zip] at hi; omega
        have hi_g : i < gGens.length := by rw [← hkImgs_spec.1]; exact hi_k
        have hpr' : pr = (kImgs[i], bList[i]) := by rw [← hpr_eq, List.getElem_zip]
        rw [hpr']
        dsimp only
        rw [hkImgs_eq i hi_g, hb_eq i hi_g]
        have hg_mem : gGens[i] ∈ G := mem_genGroup_of_mem (List.getElem_mem hi_g)
        have hcg_mem : h * gGens[i] * h⁻¹ ∈ G := hG_norm h hhH _ hg_mem
        change u * (ρ ⟨gGens[i], hg_mem⟩).1 * u⁻¹ = (ρ ⟨h * gGens[i] * h⁻¹, hcg_mem⟩).1
        have hu_g := hu_conj (Φ (ρ ⟨gGens[i], hg_mem⟩))
        have hΦ_inv : Φ.symm (Φ (ρ ⟨gGens[i], hg_mem⟩)) = ρ ⟨gGens[i], hg_mem⟩ :=
          Φ.symm_apply_apply _
        have hconj_val : φ ⟨h, hhH⟩ * (Φ (ρ ⟨gGens[i], hg_mem⟩)).1 * (φ ⟨h, hhH⟩)⁻¹ =
            (Φ (ρ ⟨h * gGens[i] * h⁻¹, hcg_mem⟩)).1 := by
          rw [hΦ_ext ⟨gGens[i], hg_mem⟩, hΦ_ext ⟨h * gGens[i] * h⁻¹, hcg_mem⟩]
          have hconj_H : (⟨h * gGens[i] * h⁻¹, hG_le hcg_mem⟩ : H) =
              ⟨h, hhH⟩ * ι ⟨gGens[i], hg_mem⟩ * ⟨h, hhH⟩⁻¹ := by ext; rfl
          change φ ⟨h, hhH⟩ * φ (ι ⟨gGens[i], hg_mem⟩) * (φ ⟨h, hhH⟩)⁻¹ =
            φ ⟨h * gGens[i] * h⁻¹, hG_le hcg_mem⟩
          rw [hconj_H, map_mul, map_mul, map_inv]
        have hconj_inner : (⟨φ ⟨h, hhH⟩ * (Φ (ρ ⟨gGens[i], hg_mem⟩)).1 * (φ ⟨h, hhH⟩)⁻¹,
            conj_mem_alt' (φ ⟨h, hhH⟩) (Φ (ρ ⟨gGens[i], hg_mem⟩))⟩ : alternatingGroup (Fin m)) =
            Φ (ρ ⟨h * gGens[i] * h⁻¹, hcg_mem⟩) := Subtype.ext hconj_val
        rw [hconj_inner, Φ.symm_apply_apply, hΦ_inv] at hu_g
        exact hu_g.symm
      exact findConjPermSymP_complete O hm hlen_kb (hkImgs_gen.trans hs_alt) hconj_zip
    · intro g
      have hu_g := hu_conj (Φ (ρ g))
      have hconj_val : φ ⟨h, hhH⟩ * (Φ (ρ g)).1 * (φ ⟨h, hhH⟩)⁻¹ =
          (Φ (ρ ⟨h * g.1 * h⁻¹, hG_norm h hhH g.1 g.2⟩)).1 := by
        rw [hΦ_ext g, hΦ_ext ⟨h * g.1 * h⁻¹, hG_norm h hhH g.1 g.2⟩]
        have hconj_H : (⟨h * g.1 * h⁻¹, hG_le (hG_norm h hhH g.1 g.2)⟩ : H) =
            ⟨h, hhH⟩ * ι g * ⟨h, hhH⟩⁻¹ := by ext; rfl
        change φ ⟨h, hhH⟩ * φ (ι g) * (φ ⟨h, hhH⟩)⁻¹ = φ ⟨h * g.1 * h⁻¹, _⟩
        rw [hconj_H, map_mul, map_mul, map_inv]
      have hconj_inner : (⟨φ ⟨h, hhH⟩ * (Φ (ρ g)).1 * (φ ⟨h, hhH⟩)⁻¹,
          conj_mem_alt' (φ ⟨h, hhH⟩) (Φ (ρ g))⟩ : alternatingGroup (Fin m)) =
          Φ (ρ ⟨h * g.1 * h⁻¹, hG_norm h hhH g.1 g.2⟩) := Subtype.ext hconj_val
      rw [hconj_inner, Φ.symm_apply_apply, Φ.symm_apply_apply] at hu_g
      exact hu_g.symm
  let uList := hGens.pmap (fun h hh => (hstep_h h hh).choose) (fun _ hh => hh)
  have hlen_u : uList.length = hGens.length := by simp [uList]
  have huOpts_eq : (hGens.mapM (liftAltStepP r m gGens subG kImgs)).run O = uList.map some := by
    rw [Prog.run_mapM]
    apply List.ext_getElem (by simp [uList])
    intro i hi1 hi2
    have hi_h : i < hGens.length := by simpa using hi1
    simp only [List.getElem_map, uList, List.getElem_pmap]
    exact (hstep_h hGens[i] (List.getElem_mem hi_h)).choose_spec.1
  have hcol_some : collectSome? ((hGens.mapM (liftAltStepP r m gGens subG kImgs)).run O) =
      some uList := (collectSome?_eq_some_iff _ uList).2 huOpts_eq
  let rawDiag := List.zipWith pairPerm hGens uList ++ subG.diagGens
  have hraw_stab : ∀ p ∈ rawDiag, PairStableElt r m p := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rw [zipWith_eq_map_zip, List.mem_map] at hp
      rcases hp with ⟨pr, _, rfl⟩
      exact pairStableElt_pairPerm pr.1 pr.2
    · exact hSub.2.2.2.1 p hp
  have hu_conj_idx : ∀ (i : ℕ) (hi : i < hGens.length), ∀ g : G,
      uList[i]'(hlen_u.symm ▸ hi) * (ρ g).1 * (uList[i]'(hlen_u.symm ▸ hi))⁻¹ =
        (ρ ⟨hGens[i] * g.1 * hGens[i]⁻¹,
          hG_norm hGens[i] (mem_genGroup_of_mem (List.getElem_mem hi)) g.1 g.2⟩).1 :=
    fun i hi => by
      have hueq : uList[i]'(hlen_u.symm ▸ hi) = (hstep_h hGens[i] (List.getElem_mem hi)).choose := by
        simp [uList, List.getElem_pmap]
      rw [hueq]
      exact (hstep_h hGens[i] (List.getElem_mem hi)).choose_spec.2
  have hraw_conj : ∀ p ∈ genGroup rawDiag, ∃ hpH : fstPerm r m p ∈ H,
      ∀ g : G, sndPerm r m p * (ρ g).1 * (sndPerm r m p)⁻¹ =
        (ρ ⟨fstPerm r m p * g.1 * (fstPerm r m p)⁻¹,
          hG_norm (fstPerm r m p) hpH g.1 g.2⟩).1 :=
    fun p hp => liftAlt_rawDiag_conj hG_le hG_norm hSub ρ (fun g => (hρ_spec g).1) hlen_u hu_conj_idx hp
  set gKer := (pointStabChainP (r + m) rawDiag ((List.finRange r).map (Fin.castAdd m))).run O
  have hgker_ok : (gKer.map (sndPerm r m)).all (· == 1) = true := by
    rw [List.all_eq_true]
    intro y hy
    rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩
    have hgker_spec := pointStabChainP_spec O (r + m) rawDiag ((List.finRange r).map (Fin.castAdd m))
    have hp' : p ∈ genGroup rawDiag ⊓ ⨅ x ∈ (List.finRange r).map (Fin.castAdd m),
        MulAction.stabilizer (Perm (Fin (r + m))) x := by
      have hp_gen : p ∈ genGroup gKer := mem_genGroup_of_mem hp
      change p ∈ genGroup ((pointStabChainP (r + m) rawDiag
        ((List.finRange r).map (Fin.castAdd m))).run O) at hp_gen
      rw [← hgker_spec.1]
      exact hp_gen
    have hp_raw : p ∈ genGroup rawDiag := hp'.1
    have hp_stab := pairStableElt_genGroup hraw_stab p hp_raw
    have hfst : fstPerm r m p = 1 := by
      ext i
      rw [Perm.one_apply]
      have hi_mem := Subgroup.mem_iInf.1 hp'.2 (Fin.castAdd m i)
      have hi_fix : p (Fin.castAdd m i) = Fin.castAdd m i :=
        Subgroup.mem_iInf.1 hi_mem (List.mem_map_of_mem (List.mem_finRange i))
      have hinv := pairPerm_fst_snd_eq hp_stab
      have h0 := congrFun (congrArg DFunLike.coe hinv) (Fin.castAdd m i)
      rw [pairPerm_castAdd, hi_fix] at h0
      have hval := congrArg Fin.val h0
      simpa using hval
    obtain ⟨hpH, hconj_p⟩ := hraw_conj p hp_raw
    have hcomm : ∀ a ∈ alternatingGroup (Fin m), sndPerm r m p * a = a * sndPerm r m p := by
      intro a ha
      obtain ⟨g, hg⟩ := hρ_surj ⟨a, ha⟩
      have ha_eq : a = (ρ g).1 := (congrArg Subtype.val hg).symm
      rw [ha_eq]
      have hc := hconj_p g
      have hsub_g : (⟨fstPerm r m p * g.1 * (fstPerm r m p)⁻¹, hG_norm _ hpH g.1 g.2⟩ : G) = g := by
        apply Subtype.ext
        change fstPerm r m p * g.1 * (fstPerm r m p)⁻¹ = g.1
        rw [hfst, one_mul, inv_one, mul_one]
      rw [hsub_g] at hc
      calc sndPerm r m p * (ρ g).1 = (sndPerm r m p * (ρ g).1 * (sndPerm r m p)⁻¹) * sndPerm r m p := by
            group
        _ = (ρ g).1 * sndPerm r m p := by rw [hc]
    have h1 := centralizer_alternating_trivial (by rw [Fintype.card_fin]; omega) hcomm
    rw [beq_iff_eq, h1]
  set kStab := (pointStabChainP (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))).run O
  set kerGens := (simsReduceP (kStab.map (fstPerm r m))).run O
  set diagGens := List.zipWith pairPerm hGens uList ++ kerGens.map fun k => pairPerm k 1
  have hrun : (liftAltQuotToSymP r m hGens gGens subG).run O =
      some ⟨kerGens, diagGens⟩ := by
    dsimp only [liftAltQuotToSymP]
    rw [dite_eq_left hm, Prog.run_bind, Prog.run_bind, hcol_some]
    dsimp only
    rw [Prog.run_bind, ite_eq_left hgker_ok, Prog.run_bind, Prog.run_bind, run_simsReduceP,
      Prog.run_pure']
    simp [kerGens, diagGens, run_simsReduceP, kStab, rawDiag]
  obtain ⟨hvalid, _, _⟩ := liftAltQuotToSymP_sound O hG_le hSub hrun
  refine ⟨⟨kerGens, diagGens⟩, hrun, hvalid, ?_⟩
  obtain ⟨_, _, hker_le_H, _, hdiag_stab, hdiag_fst, _, _, hdiag_q, _⟩ := hvalid
  have hdiag_le_raw : genGroup diagGens ≤ genGroup rawDiag := by
    rw [genGroup_le_iff]
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact mem_genGroup_of_mem (List.mem_append_left _ hp)
    · rcases List.mem_map.1 hp with ⟨k, hk, rfl⟩
      have hkStab_spec := pointStabChainP_spec O (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))
      have hsims := simsReduceP_spec O (kStab.map (fstPerm r m))
      have hk' : k ∈ genGroup (kStab.map (fstPerm r m)) := by
        rw [← hsims.1]; exact mem_genGroup_of_mem hk
      have hk_pair : ∀ x ∈ genGroup (kStab.map (fstPerm r m)),
          pairPerm x 1 ∈ genGroup rawDiag := by
        intro x hx
        unfold genGroup at hx
        induction hx using Subgroup.closure_induction with
        | mem z hz =>
          rcases List.mem_map.1 hz with ⟨q, hq, rfl⟩
          have hq_k : q ∈ genGroup kStab := mem_genGroup_of_mem hq
          change q ∈ genGroup ((pointStabChainP (r + m) rawDiag _).run O) at hq_k
          rw [hkStab_spec.1] at hq_k
          have hq_s := pairStableElt_genGroup hraw_stab q hq_k.1
          have hq_snd := (sndPerm_eq_one_iff_mem_stab' hq_s).2 hq_k.2
          have hq_eq : pairPerm (fstPerm r m q) 1 = q := by
            rw [← hq_snd]; exact pairPerm_fst_snd_eq hq_s
          rw [hq_eq]
          exact hq_k.1
        | one => rw [pairPerm_one]; exact (genGroup rawDiag).one_mem
        | mul a b _ _ iha ihb =>
          rw [← one_mul (1 : Perm (Fin m)), pairPerm_mul]
          exact (genGroup rawDiag).mul_mem iha ihb
        | inv a _ iha =>
          rw [← inv_one, pairPerm_inv]
          exact (genGroup rawDiag).inv_mem iha
      exact hk_pair k hk'
  ext h
  change h ∈ genGroup kerGens ↔ h ∈ φ.ker.map H.subtype
  rw [Subgroup.mem_map]
  simp only [Subgroup.coe_subtype, MonoidHom.mem_ker]
  constructor
  · intro hh_ker
    have hhH : h ∈ H := hker_le_H hh_ker
    have hpair1 : pairPerm h 1 ∈ genGroup diagGens := by
      obtain ⟨q, hq_mem, hq_iff⟩ := hdiag_q h hhH
      rwa [hq_iff.2 hh_ker] at hq_mem
    have hpair1_raw : pairPerm h 1 ∈ genGroup rawDiag := hdiag_le_raw hpair1
    obtain ⟨hpH, hconj⟩ := hraw_conj _ hpair1_raw
    have hcomm : ∀ a ∈ alternatingGroup (Fin m), φ ⟨h, hhH⟩ * a = a * φ ⟨h, hhH⟩ := by
      intro a ha
      obtain ⟨g, hg⟩ := hφG_surj ⟨a, ha⟩
      have ha_eq : a = φG g := (congrArg Subtype.val hg).symm
      rw [ha_eq]
      have hc := hconj g
      have hsub_h : (⟨fstPerm r m (pairPerm h 1) * g.1 * (fstPerm r m (pairPerm h 1))⁻¹,
          hG_norm _ hpH g.1 g.2⟩ : G) = ⟨h * g.1 * h⁻¹, hG_norm h hhH g.1 g.2⟩ := by
        apply Subtype.ext
        change fstPerm r m (pairPerm h 1) * g.1 * (fstPerm r m (pairPerm h 1))⁻¹ = h * g.1 * h⁻¹
        rw [fstPerm_pairPerm]
      rw [hsub_h, sndPerm_pairPerm, one_mul, inv_one, mul_one] at hc
      have hconj_H : (⟨h * g.1 * h⁻¹, hG_le (hG_norm h hhH g.1 g.2)⟩ : H) =
          ⟨h, hhH⟩ * ι g * ⟨h, hhH⟩⁻¹ := by ext; rfl
      have hΦ_eq := congrArg (fun z : alternatingGroup (Fin m) => (Φ z).1)
        (Subtype.ext hc : ρ g = ρ ⟨h * g.1 * h⁻¹, hG_norm h hhH g.1 g.2⟩)
      rw [hΦ_ext g, hΦ_ext ⟨h * g.1 * h⁻¹, hG_norm h hhH g.1 g.2⟩] at hΦ_eq
      change φG g = φ ⟨h * g.1 * h⁻¹, _⟩ at hΦ_eq
      rw [hconj_H, map_mul, map_mul, map_inv] at hΦ_eq
      change φG g = φ ⟨h, hhH⟩ * φG g * (φ ⟨h, hhH⟩)⁻¹ at hΦ_eq
      calc φ ⟨h, hhH⟩ * φG g
          = (φ ⟨h, hhH⟩ * φG g * (φ ⟨h, hhH⟩)⁻¹) * φ ⟨h, hhH⟩ := by group
        _ = φG g * φ ⟨h, hhH⟩ := by rw [← hΦ_eq]
    have h1 := centralizer_alternating_trivial (by rw [Fintype.card_fin]; omega) hcomm
    exact ⟨⟨h, hhH⟩, h1, rfl⟩
  · rintro ⟨⟨h', hhH⟩, hφ1, rfl⟩
    have hh_fst : h' ∈ genGroup (rawDiag.map (fstPerm r m)) := by
      have : h' ∈ genGroup (diagGens.map (fstPerm r m)) := by rw [hdiag_fst]; exact hhH
      obtain ⟨p, hp, hpf⟩ := exists_fstPerm_eq_mem_genGroup' hdiag_stab this
      have hp_raw : p ∈ genGroup rawDiag := hdiag_le_raw hp
      rw [← hpf]
      exact fstPerm_mem_genGroup' hraw_stab hp_raw
    obtain ⟨p, hp_raw, hp_fst⟩ := exists_fstPerm_eq_mem_genGroup' hraw_stab hh_fst
    obtain ⟨hpH, hconj⟩ := hraw_conj p hp_raw
    have hcomm : ∀ a ∈ alternatingGroup (Fin m), sndPerm r m p * a = a * sndPerm r m p := by
      intro a ha
      obtain ⟨g, hg⟩ := hρ_surj ⟨a, ha⟩
      have ha_eq : a = (ρ g).1 := (congrArg Subtype.val hg).symm
      rw [ha_eq]
      have hc := hconj g
      have hconj_eq : ρ ⟨fstPerm r m p * g.1 * (fstPerm r m p)⁻¹, hG_norm _ hpH g.1 g.2⟩ = ρ g := by
        apply Φ.injective
        apply Subtype.ext
        rw [hΦ_ext g, hΦ_ext ⟨fstPerm r m p * g.1 * (fstPerm r m p)⁻¹, hG_norm _ hpH g.1 g.2⟩]
        have hconj_H : (⟨fstPerm r m p * g.1 * (fstPerm r m p)⁻¹, hG_le (hG_norm _ hpH g.1 g.2)⟩ : H) =
            ⟨h', hhH⟩ * ι g * ⟨h', hhH⟩⁻¹ := by
          apply Subtype.ext
          change fstPerm r m p * g.1 * (fstPerm r m p)⁻¹ = h' * g.1 * h'⁻¹
          rw [hp_fst]
        change φ ⟨fstPerm r m p * g.1 * (fstPerm r m p)⁻¹, _⟩ = φG g
        rw [hconj_H, map_mul, map_mul, map_inv, hφ1, one_mul, inv_one, mul_one]
        rfl
      have hval_eq := congrArg (fun z : alternatingGroup (Fin m) => z.1) hconj_eq
      rw [hval_eq] at hc
      calc sndPerm r m p * (ρ g).1
          = (sndPerm r m p * (ρ g).1 * (sndPerm r m p)⁻¹) * sndPerm r m p := by group
        _ = (ρ g).1 * sndPerm r m p := by rw [hc]
    have hsnd1 := centralizer_alternating_trivial (by rw [Fintype.card_fin]; omega) hcomm
    have hp_s := pairStableElt_genGroup hraw_stab p hp_raw
    have hp_pair : pairPerm h' 1 = p := by
      rw [← hp_fst, ← hsnd1]; exact pairPerm_fst_snd_eq hp_s
    have hpair1_raw : pairPerm h' 1 ∈ genGroup rawDiag := hp_pair ▸ hp_raw
    have hp_inf := (sndPerm_eq_one_iff_mem_stab' (pairStableElt_pairPerm h' (1 : Perm (Fin m)))).1
      (sndPerm_pairPerm h' 1)
    have hkStab_spec := pointStabChainP_spec O (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))
    have hsims := simsReduceP_spec O (kStab.map (fstPerm r m))
    have hp_k : pairPerm h' 1 ∈ genGroup kStab := by
      change pairPerm h' 1 ∈ genGroup ((pointStabChainP (r + m) rawDiag _).run O)
      rw [hkStab_spec.1]; exact ⟨hpair1_raw, hp_inf⟩
    have hk_sub : h' ∈ genGroup (kStab.map (fstPerm r m)) := by
      rw [← fstPerm_pairPerm h' (1 : Perm (Fin m))]
      have hks_stab : ∀ q ∈ kStab, PairStableElt r m q := fun q hq => by
        have hqk : q ∈ genGroup kStab := mem_genGroup_of_mem hq
        change q ∈ genGroup ((pointStabChainP (r + m) rawDiag _).run O) at hqk
        rw [hkStab_spec.1] at hqk
        exact pairStableElt_genGroup hraw_stab q hqk.1
      exact fstPerm_mem_genGroup' hks_stab hp_k
    change h' ∈ genGroup kerGens
    rw [show genGroup kerGens = genGroup (kStab.map (fstPerm r m)) from by
      simpa [kerGens, run_simsReduceP] using hsims.1]
    exact hk_sub

theorem cost_liftAltQuotToSymP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (r m : ℕ) (hGens gGens : List (Perm (Fin r))) (subG : SimpleQuotCand r (.alt m)),
      (liftAltQuotToSymP r m hGens gGens subG).cost O ≤
        K * (r + m + hGens.length + gGens.length + subG.diagGens.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_siftLeftListP hO
  obtain ⟨Kc, hKc⟩ := cost_findConjPermSymP hO
  obtain ⟨Kp, hKp⟩ := cost_pointStabChainP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  let M1 : ℕ := Ks + Kc * 2 ^ Kc + 2
  let E1 : ℕ := max Ks Kc + 1
  let M2 : ℕ := Kp * 2 ^ Kp
  let M3 : ℕ := Kr * 3 ^ Kr
  let C : ℕ := Ks + M1 + M2 + M2 + M3 + E1 + 2 * Kr + Kc + Kp + 2
  refine ⟨C, fun r m hGens gGens subG => ?_⟩
  dsimp only [liftAltQuotToSymP]
  by_cases hm : 5 ≤ m
  · rw [dite_eq_left hm]
    set X : ℕ := r + m + hGens.length + gGens.length + subG.diagGens.length + 2
    have hX2 : 2 ≤ X := by dsimp only [X]; omega
    have hX1 : 1 ≤ X := by omega
    set kImgs := (siftLeftListP r m subG.diagGens gGens).run O
    have hkImgs_len : kImgs.length = gGens.length := by
      simp [kImgs, siftLeftListP, Prog.run_bind, run_stabChainP, Prog.run_mapM]
    have hstep_cost : ∀ h ∈ hGens, (liftAltStepP r m gGens subG kImgs h).cost O ≤ M1 * X ^ max Ks Kc := by
      intro h _
      dsimp only [liftAltStepP]
      rw [Prog.cost_bind]
      set conjGens := gGens.map fun g => h * g * h⁻¹
      set bList := (siftLeftListP r m subG.diagGens conjGens).run O
      have hconj_len : conjGens.length = gGens.length := List.length_map _
      have hb_len : bList.length = gGens.length := by
        simp [bList, conjGens, siftLeftListP, Prog.run_bind, run_stabChainP, Prog.run_mapM]
      have hc1 : (siftLeftListP r m subG.diagGens conjGens).cost O ≤ Ks * X ^ max Ks Kc := by
        have harg : r + m + subG.diagGens.length + conjGens.length + 2 ≤ X := by
          rw [hconj_len]; dsimp only [X]; omega
        calc (siftLeftListP r m subG.diagGens conjGens).cost O
            ≤ Ks * (r + m + subG.diagGens.length + conjGens.length + 2) ^ Ks := hKs r m _ _
          _ ≤ Ks * X ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
          _ ≤ Ks * X ^ max Ks Kc := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (le_max_left _ _))
      have hc2 : (findConjPermSymP m kImgs bList).cost O ≤ (Kc * 2 ^ Kc) * X ^ max Ks Kc := by
        have harg : m + kImgs.length + bList.length + 2 ≤ 2 * X := by
          rw [hkImgs_len, hb_len]; dsimp only [X]; omega
        calc (findConjPermSymP m kImgs bList).cost O
            ≤ Kc * (m + kImgs.length + bList.length + 2) ^ Kc := hKc m kImgs bList
          _ ≤ Kc * (2 * X) ^ Kc := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
          _ = (Kc * 2 ^ Kc) * X ^ Kc := by rw [mul_pow]; ring
          _ ≤ (Kc * 2 ^ Kc) * X ^ max Ks Kc := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (le_max_right _ _))
      calc _ ≤ (Ks + Kc * 2 ^ Kc) * X ^ max Ks Kc := by nlinarith
        _ ≤ M1 * X ^ max Ks Kc := Nat.mul_le_mul_right _ (by dsimp only [M1]; omega)
    have hc_kImgs : (siftLeftListP r m subG.diagGens gGens).cost O ≤ Ks * X ^ C := by
      have hKs_C : Ks ≤ C := by dsimp only [C]; omega
      calc (siftLeftListP r m subG.diagGens gGens).cost O
          ≤ Ks * (r + m + subG.diagGens.length + gGens.length + 2) ^ Ks := hKs r m subG.diagGens gGens
        _ ≤ Ks * X ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [X]; omega) _)
        _ ≤ Ks * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKs_C)
    have hc_mapM : (hGens.mapM (liftAltStepP r m gGens subG kImgs)).cost O ≤ M1 * X ^ C := by
      have hm1 := Prog.cost_mapM_le O (liftAltStepP r m gGens subG kImgs) hGens hstep_cost
      have hE1_C : E1 ≤ C := by dsimp only [C]; omega
      have hhX : hGens.length ≤ X := by dsimp only [X]; omega
      calc (hGens.mapM (liftAltStepP r m gGens subG kImgs)).cost O
          ≤ hGens.length * (M1 * X ^ max Ks Kc) := hm1
        _ ≤ X * (M1 * X ^ max Ks Kc) := Nat.mul_le_mul_right _ hhX
        _ = M1 * X ^ (max Ks Kc + 1) := by rw [pow_succ']; ring
        _ = M1 * X ^ E1 := rfl
        _ ≤ M1 * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hE1_C)
    set uOpts := (hGens.mapM (liftAltStepP r m gGens subG kImgs)).run O
    have hc_tail : (match collectSome? uOpts with
        | none => (pure none : GProg (Option (SymQuotCand r m)))
        | some uList => do
          let rawDiag := List.zipWith pairPerm hGens uList ++ subG.diagGens
          let gKer ← pointStabChainP (r + m) rawDiag ((List.finRange r).map (Fin.castAdd m))
          if (gKer.map (sndPerm r m)).all (· == 1) then do
            let kStab ← pointStabChainP (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))
            let kerGens ← simsReduceP (kStab.map (fstPerm r m))
            let diagGens := List.zipWith pairPerm hGens uList ++ kerGens.map fun k => pairPerm k 1
            pure (some ⟨kerGens, diagGens⟩)
          else (pure none : GProg (Option (SymQuotCand r m)))).cost O ≤ (M2 + M2 + M3) * X ^ C := by
      cases hcol : collectSome? uOpts with
      | none => rw [Prog.cost_pure']; exact Nat.zero_le _
      | some uList =>
        dsimp only
        rw [Prog.cost_bind]
        set rawDiag := List.zipWith pairPerm hGens uList ++ subG.diagGens
        have hraw_len : rawDiag.length ≤ hGens.length + subG.diagGens.length := by
          simp [rawDiag, List.length_zipWith]
        have hKp_C : Kp ≤ C := by dsimp only [C]; omega
        have hc_gKer : (pointStabChainP (r + m) rawDiag ((List.finRange r).map (Fin.castAdd m))).cost O ≤
            M2 * X ^ C := by
          have harg : r + m + rawDiag.length + ((List.finRange r).map (Fin.castAdd m)).length + 2 ≤ 2 * X := by
            simp only [List.length_map, List.length_finRange]; dsimp only [X]; omega
          calc (pointStabChainP (r + m) rawDiag _).cost O
              ≤ Kp * (r + m + rawDiag.length + _ + 2) ^ Kp := hKp (r + m) rawDiag _
            _ ≤ Kp * (2 * X) ^ Kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
            _ = M2 * X ^ Kp := by rw [mul_pow]; dsimp only [M2]; ring
            _ ≤ M2 * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKp_C)
        set gKer := (pointStabChainP (r + m) rawDiag ((List.finRange r).map (Fin.castAdd m))).run O
        have hc_if : (if (gKer.map (sndPerm r m)).all (· == 1) then do
            let kStab ← pointStabChainP (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))
            let kerGens ← simsReduceP (kStab.map (fstPerm r m))
            let diagGens := List.zipWith pairPerm hGens uList ++ kerGens.map fun k => pairPerm k 1
            pure (some ⟨kerGens, diagGens⟩) else (pure none : GProg (Option (SymQuotCand r m)))).cost O ≤
              (M2 + M3) * X ^ C := by
          by_cases hgker : (gKer.map (sndPerm r m)).all (· == 1) = true
          · rw [ite_eq_left hgker, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
            have hc_kStab : (pointStabChainP (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))).cost O ≤
                M2 * X ^ C := by
              have harg : r + m + rawDiag.length + ((List.finRange m).map (Fin.natAdd r)).length + 2 ≤ 2 * X := by
                simp only [List.length_map, List.length_finRange]; dsimp only [X]; omega
              calc (pointStabChainP (r + m) rawDiag _).cost O
                  ≤ Kp * (r + m + rawDiag.length + _ + 2) ^ Kp := hKp (r + m) rawDiag _
                _ ≤ Kp * (2 * X) ^ Kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                _ = M2 * X ^ Kp := by rw [mul_pow]; dsimp only [M2]; ring
                _ ≤ M2 * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKp_C)
            set kStab := (pointStabChainP (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))).run O
            have hkStab_len : kStab.length ≤ (r + m) * (r + m) :=
              (pointStabChainP_spec O (r + m) rawDiag ((List.finRange m).map (Fin.natAdd r))).2
            have h2Kr_C : 2 * Kr ≤ C := by dsimp only [C]; omega
            have hc_sims : (simsReduceP (kStab.map (fstPerm r m))).cost O ≤ M3 * X ^ C := by
              have hrm : r + m ≤ X := by dsimp only [X]; omega
              have hr_sq : r ≤ X * X := by
                have hr_le : r ≤ X := by omega
                nlinarith
              have hk_sq : kStab.length ≤ X * X := hkStab_len.trans (Nat.mul_le_mul hrm hrm)
              have h2_sq : 2 ≤ X * X := by nlinarith
              have harg : r + (kStab.map (fstPerm r m)).length + 2 ≤ 3 * (X * X) := by
                simp only [List.length_map]; omega
              calc (simsReduceP (kStab.map (fstPerm r m))).cost O
                  ≤ Kr * (r + (kStab.map (fstPerm r m)).length + 2) ^ Kr := hKr r _
                _ ≤ Kr * (3 * (X * X)) ^ Kr := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                _ = M3 * (X ^ 2) ^ Kr := by rw [mul_pow, ← sq]; dsimp only [M3]; ring
                _ = M3 * X ^ (2 * Kr) := by rw [← pow_mul]
                _ ≤ M3 * X ^ C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 h2Kr_C)
            calc _ ≤ M2 * X ^ C + M3 * X ^ C := Nat.add_le_add hc_kStab hc_sims
              _ = (M2 + M3) * X ^ C := by ring
          · rw [ite_eq_right hgker, Prog.cost_pure']; exact Nat.zero_le _
        calc _ ≤ M2 * X ^ C + (M2 + M3) * X ^ C := Nat.add_le_add hc_gKer hc_if
          _ = (M2 + M2 + M3) * X ^ C := by ring
    rw [Prog.cost_bind, Prog.cost_bind]
    have htot := Nat.add_le_add hc_kImgs (Nat.add_le_add hc_mapM hc_tail)
    have hcoeff : Ks + M1 + (M2 + M2 + M3) ≤ C := by dsimp only [C]; omega
    calc _ ≤ (Ks + M1 + (M2 + M2 + M3)) * X ^ C := by nlinarith
      _ ≤ C * X ^ C := Nat.mul_le_mul_right _ hcoeff
  · rw [dite_eq_right hm, Prog.cost_pure']; exact Nat.zero_le _

end LiftAltToSym

end GaloisGroups.E2E.Primitive
