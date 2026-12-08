import Mathlib
import GaloisGroups.LinkingTest
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBSGS
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsPullback

/-!
# Conjugation Inner-Automorphism Finder for `SimpleQuotients` (`SimpleQuotientsConj`)

Provides:
- `collectSome?` and `permFromFun`: pure computable list/bijection helpers;
- `findConjPermAltP`: finds the unique `p ∈ A_m` conjugating `aList` to `bList` in poly(`m`, `|aList|`)
  using `actionOrbitBFSP` on `Fin m` and `siftLeftListP_preimage` on the zipped graph `{(w, u w u⁻¹)}`;
- `findConjPermOrderP`: scans `allGroupEltsP B sGens B` for regular simple target `|S| = B`;
- `findConjPermP`: target-uniform wrapper with unconditional soundness, completeness, and polynomial
  cost bound.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Option collection & computable permutation reconstruction -/

section PureHelpers

/-- Collect `List (Option α)` into `Option (List α)`. -/
def collectSome? {α : Type*} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (collectSome? xs).map (x :: ·)

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.collectSome?

theorem collectSome?_eq_some_iff {α : Type*} :
    ∀ (l : List (Option α)) (xs : List α), collectSome? l = some xs ↔ l = xs.map some := by
  intro l
  induction l with
  | nil =>
    intro xs
    cases xs <;> simp [collectSome?]
  | cons a l ih =>
    intro xs
    cases a with
    | none =>
      cases xs <;> simp [collectSome?]
    | some x =>
      cases xs with
      | nil => simp [collectSome?]
      | cons y ys =>
        simp only [collectSome?, List.map_cons, Option.map_eq_some_iff, List.cons.injEq,
          Option.some.injEq]
        constructor
        · rintro ⟨zs, hzs, rfl, rfl⟩
          exact ⟨rfl, (ih zs).1 hzs⟩
        · rintro ⟨rfl, hl⟩
          exact ⟨ys, (ih ys).2 hl, rfl, rfl⟩

/-- Reconstruct `Perm (Fin m)` from a function `f : Fin m → Fin m` when `f` is bijective. -/
def permFromFun {m : ℕ} (f : Fin m → Fin m) : Option (Perm (Fin m)) :=
  let inv : Fin m → Fin m := fun b =>
    ((List.finRange m).find? fun a => decide (f a = b)).getD b
  if hL : (List.finRange m).all (fun a => decide (inv (f a) = a)) = true then
    if hR : (List.finRange m).all (fun b => decide (f (inv b) = b)) = true then
      some ⟨f, inv,
        fun a => by
          simpa [beq_iff_eq] using (List.all_eq_true.1 hL) a (List.mem_finRange a),
        fun b => by
          simpa [beq_iff_eq] using (List.all_eq_true.1 hR) b (List.mem_finRange b)⟩
    else none
  else none

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.permFromFun

theorem permFromFun_eq_some_iff {m : ℕ} {f : Fin m → Fin m} {p : Perm (Fin m)} :
    permFromFun f = some p ↔ ∀ x : Fin m, p x = f x := by
  constructor
  · intro hp x
    dsimp only [permFromFun] at hp
    split_ifs at hp with hL hR
    simp only [Option.some.injEq] at hp
    subst hp
    rfl
  · intro hf
    have hinv_eq : ∀ b : Fin m,
        ((List.finRange m).find? fun a => decide (f a = b)).getD b = p⁻¹ b := by
      intro b
      cases hfind : (List.finRange m).find? fun a => decide (f a = b) with
      | none =>
        exfalso
        have hfalse := List.find?_eq_none.1 hfind (p⁻¹ b) (List.mem_finRange (p⁻¹ b))
        have hpb : f (p⁻¹ b) = b := by rw [← hf (p⁻¹ b)]; exact p.apply_symm_apply b
        exact absurd hpb (by simpa using hfalse)
      | some a =>
        have ha : decide (f a = b) = true :=
          List.find?_some (p := fun a => decide (f a = b)) hfind
        rw [decide_eq_true_eq] at ha
        have hpa : p a = b := (hf a).trans ha
        simpa [Option.getD_some] using p.injective (hpa.trans (p.apply_symm_apply b).symm)
    have hL : (List.finRange m).all (fun a =>
        decide (((List.finRange m).find? fun a' => decide (f a' = f a)).getD (f a) = a)) = true := by
      rw [List.all_eq_true]
      intro a _
      have hinvs : p⁻¹ (p a) = a := p.symm_apply_apply a
      rw [decide_eq_true_eq, hinv_eq (f a), ← hf a, hinvs]
    have hR : (List.finRange m).all (fun b =>
        decide (f (((List.finRange m).find? fun a => decide (f a = b)).getD b) = b)) = true := by
      rw [List.all_eq_true]
      intro b _
      have happ : p (p⁻¹ b) = b := p.apply_symm_apply b
      rw [decide_eq_true_eq, hinv_eq b, ← hf (p⁻¹ b), happ]
    dsimp only [permFromFun]
    rw [dite_eq_left hL, dite_eq_left hR, Option.some.injEq]
    refine Equiv.Perm.ext fun x => (hf x).symm

theorem zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ) (l₁ : List α) (l₂ : List β) :
    List.zipWith f l₁ l₂ = (List.zip l₁ l₂).map fun pr => f pr.1 pr.2 := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simp [ih]

theorem pairStableElt_pairPerm {a b : ℕ} (g : Perm (Fin a)) (h : Perm (Fin b)) :
    PairStableElt a b (pairPerm g h) := by
  intro i
  simp [(g i).isLt]

end PureHelpers

/-! ## 2. Inner-automorphism finder for `.alt m` and `.order B` -/

section ConjFinder

/-- Find `p ∈ alternatingGroup (Fin m)` conjugating `aList` to `bList` in poly(`m`, `|aList|`). -/
def findConjPermAltP (m : ℕ) (aList bList : List (Perm (Fin m))) :
    GProg (Option (Perm (Fin m))) := do
  if _hm : 5 ≤ m then
    if _hlen : aList.length = bList.length then
      let orb ← actionOrbitBFSP (fun g x => g x) aList ⟨0, by omega⟩ m
      let conjPairs := List.zipWith pairPerm aList bList
      let w'List ← siftLeftListP m m conjPairs (orb.map Prod.snd)
      let pairs := List.zip (orb.map Prod.fst) w'List
      let candForY : Fin m → Option (Perm (Fin m)) := fun y =>
        let f : Fin m → Fin m := fun z =>
          match pairs.find? (fun pr => decide (pr.1 = z)) with
          | some (_, w') => w' y
          | none => z
        match permFromFun f with
        | some p =>
          if Equiv.Perm.sign p == 1 &&
              (List.zip aList bList).all (fun pr => decide (p * pr.1 * p⁻¹ = pr.2)) then
            some p
          else none
        | none => none
      pure ((List.finRange m).findSome? candForY)
    else pure none
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.findConjPermAltP

theorem findConjPermAltP_sound (O : GOracle) {m : ℕ} {aList bList : List (Perm (Fin m))}
    {p : Perm (Fin m)} (hres : (findConjPermAltP m aList bList).run O = some p) :
    5 ≤ m ∧ aList.length = bList.length ∧ p ∈ alternatingGroup (Fin m) ∧
      ∀ pr ∈ List.zip aList bList, p * pr.1 * p⁻¹ = pr.2 := by
  dsimp only [findConjPermAltP] at hres
  split_ifs at hres with hm hlen
  · simp only [Prog.run_bind, Prog.run_pure'] at hres
    obtain ⟨y, _, hy⟩ := List.exists_of_findSome?_eq_some hres
    cases hpf : permFromFun (fun z =>
        match (List.zip ((actionOrbitBFSP (fun g x => g x) aList ⟨0, by omega⟩ m).run O |>.map Prod.fst)
          ((siftLeftListP m m (List.zipWith pairPerm aList bList)
            ((actionOrbitBFSP (fun g x => g x) aList ⟨0, by omega⟩ m).run O |>.map Prod.snd)).run O)).find?
            (fun pr => decide (pr.1 = z)) with
        | some (_, w') => w' y
        | none => z) with
    | none => rw [hpf] at hy; simp at hy
    | some q =>
      rw [hpf] at hy
      dsimp only at hy
      split_ifs at hy with hchk
      · simp only [Option.some.injEq] at hy
        subst hy
        rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
        refine ⟨hm, hlen, Equiv.Perm.mem_alternatingGroup.2 hchk.1, fun pr hpr => ?_⟩
        have hpr' := hchk.2 pr hpr
        rwa [decide_eq_true_eq] at hpr'
  · cases hres
  · cases hres

private lemma trans_of_alternating {m : ℕ} (hm : 5 ≤ m) (z : Fin m) :
    ∃ w ∈ alternatingGroup (Fin m), w ⟨0, by omega⟩ = z := by
  by_cases hz : z = ⟨0, by omega⟩
  · subst hz
    exact ⟨1, (alternatingGroup (Fin m)).one_mem, rfl⟩
  · have hcard : 3 ≤ (((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).erase z).card := by
      have ha : (Finset.univ : Finset (Fin m)).card - 1 ≤
          ((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).card :=
        Finset.pred_card_le_card_erase
      have hb : ((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).card - 1 ≤
          (((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).erase z).card :=
        Finset.pred_card_le_card_erase
      rw [Finset.card_univ, Fintype.card_fin] at ha
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega :
      0 < (((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).erase z).card)
    have hne_z : w ≠ z := (Finset.mem_erase.1 hw).1
    have hne_0 : w ≠ ⟨0, by omega⟩ := (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1
    let σ : Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ w * Equiv.swap ⟨0, by omega⟩ z
    have hσ_alt : σ ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap hne_0.symm, Equiv.Perm.sign_swap (Ne.symm hz)]
      norm_num
    have hσ_0 : σ ⟨0, by omega⟩ = z := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_def,
        hne_z.symm, hz, ite_false]
    exact ⟨σ, hσ_alt, hσ_0⟩

private lemma conjPairs_mem_spec {m : ℕ} {aList bList : List (Perm (Fin m))}
    {u : Perm (Fin m)} (hconj : ∀ pr ∈ List.zip aList bList, u * pr.1 * u⁻¹ = pr.2)
    {p : Perm (Fin (m + m))} (hp : p ∈ genGroup (List.zipWith pairPerm aList bList)) :
    PairStableElt m m p ∧ u * fstPerm m m p * u⁻¹ = sndPerm m m p := by
  have hStab : ∀ q ∈ List.zipWith pairPerm aList bList, PairStableElt m m q := by
    intro q hq
    rw [zipWith_eq_map_zip, List.mem_map] at hq
    rcases hq with ⟨pr, _, rfl⟩
    exact pairStableElt_pairPerm pr.1 pr.2
  have hp_stab : PairStableElt m m p := pairStableElt_genGroup hStab p hp
  refine ⟨hp_stab, ?_⟩
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_ofPred_eq, zipWith_eq_map_zip, List.mem_map] at hx
    rcases hx with ⟨pr, hpr, rfl⟩
    rw [fstPerm_pairPerm, sndPerm_pairPerm]
    exact hconj pr hpr
  | one =>
    rw [fstPerm_one, sndPerm_one]
    group
  | mul x y hx hy ihx ihy =>
    have hx_s := pairStableElt_genGroup hStab x hx
    have hy_s := pairStableElt_genGroup hStab y hy
    rw [fstPerm_mul hx_s hy_s, sndPerm_mul hx_s hy_s]
    calc u * (fstPerm m m x * fstPerm m m y) * u⁻¹
        = (u * fstPerm m m x * u⁻¹) * (u * fstPerm m m y * u⁻¹) := by group
      _ = sndPerm m m x * sndPerm m m y := by rw [ihx hx_s, ihy hy_s]
  | inv x hx ihx =>
    have hx_s := pairStableElt_genGroup hStab x hx
    rw [fstPerm_inv hx_s, sndPerm_inv hx_s]
    calc u * (fstPerm m m x)⁻¹ * u⁻¹ = (u * fstPerm m m x * u⁻¹)⁻¹ := by group
      _ = (sndPerm m m x)⁻¹ := by rw [ihx hx_s]

private lemma pairPerm_conj_mem_conjPairs {m : ℕ} {aList bList : List (Perm (Fin m))}
    (hlen : aList.length = bList.length) {u : Perm (Fin m)}
    (hconj : ∀ pr ∈ List.zip aList bList, u * pr.1 * u⁻¹ = pr.2)
    {w : Perm (Fin m)} (hw : w ∈ genGroup aList) :
    pairPerm w (u * w * u⁻¹) ∈ genGroup (List.zipWith pairPerm aList bList) := by
  unfold genGroup at hw ⊢
  induction hw using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have hpr : (aList[i], bList[i]'(hlen ▸ hi)) ∈ List.zip aList bList := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simpa [List.length_zip, ← hlen] using hi, ?_⟩
      simp [List.getElem_zip]
    have hcb : u * aList[i] * u⁻¹ = bList[i]'(hlen ▸ hi) := hconj _ hpr
    rw [hcb]
    refine Subgroup.subset_closure ?_
    change pairPerm aList[i] (bList[i]'(hlen ▸ hi)) ∈ List.zipWith pairPerm aList bList
    rw [zipWith_eq_map_zip, List.mem_map]
    exact ⟨_, hpr, rfl⟩
  | one =>
    rw [mul_one, mul_inv_cancel, pairPerm_one]
    exact Subgroup.one_mem _
  | mul x y _ _ ihx ihy =>
    have hmul : u * (x * y) * u⁻¹ = (u * x * u⁻¹) * (u * y * u⁻¹) := by group
    rw [hmul, pairPerm_mul]
    exact Subgroup.mul_mem _ ihx ihy
  | inv x _ ihx =>
    have hinv : u * x⁻¹ * u⁻¹ = (u * x * u⁻¹)⁻¹ := by group
    rw [hinv, pairPerm_inv]
    exact Subgroup.inv_mem _ ihx

theorem findConjPermAltP_complete (O : GOracle) {m : ℕ} (hm : 5 ≤ m)
    {aList bList : List (Perm (Fin m))} (hlen : aList.length = bList.length)
    (hAlt : genGroup aList = alternatingGroup (Fin m)) {u : Perm (Fin m)}
    (hu : u ∈ alternatingGroup (Fin m))
    (hconj : ∀ pr ∈ List.zip aList bList, u * pr.1 * u⁻¹ = pr.2) :
    (findConjPermAltP m aList bList).run O = some u := by
  set orb := (actionOrbitBFSP (fun g x => g x) aList ⟨0, by omega⟩ m).run O
  set conjPairs := List.zipWith pairPerm aList bList
  set w'List := (siftLeftListP m m conjPairs (orb.map Prod.snd)).run O
  set pairs := List.zip (orb.map Prod.fst) w'List
  have hact : IsLeftActionOn (genGroup aList) (fun g x => g x) := ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  have hfin : ∃ S : Finset (Fin m), S.card ≤ m ∧ ∀ g ∈ genGroup aList, g ⟨0, by omega⟩ ∈ S :=
    ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
  have horb := actionOrbitBFSP_spec O (by omega : 1 ≤ m) hact hfin
  have hStab : ∀ p ∈ conjPairs, PairStableElt m m p := by
    intro p hp
    dsimp only [conjPairs] at hp
    rw [zipWith_eq_map_zip, List.mem_map] at hp
    rcases hp with ⟨pr, _, rfl⟩
    exact pairStableElt_pairPerm pr.1 pr.2
  have huList : ∀ w ∈ orb.map Prod.snd, ∃ q : Perm (Fin m), pairPerm w q ∈ genGroup conjPairs := by
    intro w hw
    rcases List.mem_map.1 hw with ⟨p, hp, rfl⟩
    have hwA : p.2 ∈ genGroup aList := (horb.2.2.1 p hp).1
    exact ⟨u * p.2 * u⁻¹, pairPerm_conj_mem_conjPairs hlen hconj hwA⟩
  have hsift := siftLeftListP_preimage O conjPairs hStab huList
  have hlen_w' : w'List.length = orb.length := by simpa [w'List] using hsift.1
  have hzip_mem : ∀ z : Fin m, ∃ i : Fin orb.length,
      orb[i].1 = z ∧ u * orb[i].2 * u⁻¹ = w'List[i]'(by omega) := by
    intro z
    obtain ⟨w, hwA, hwz⟩ := trans_of_alternating hm z
    rw [← hAlt] at hwA
    obtain ⟨p, hp_mem, hp1⟩ := horb.2.2.2.1 w hwA
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp_mem
    have hi_orb : i < orb.length := hi
    refine ⟨⟨i, hi_orb⟩, hp1.trans hwz, ?_⟩
    have hmem_pair : pairPerm orb[i].2 (w'List[i]'(hlen_w'.symm ▸ hi_orb)) ∈ genGroup conjPairs := by
      have hs2 := hsift.2 ⟨i, by simp; exact hi_orb⟩
      simpa [w'List] using hs2
    simpa [fstPerm_pairPerm, sndPerm_pairPerm] using (conjPairs_mem_spec hconj hmem_pair).2
  let y₀ : Fin m := u ⟨0, by omega⟩
  let f₀ : Fin m → Fin m := fun z =>
    match pairs.find? (fun pr => decide (pr.1 = z)) with
    | some (_, w') => w' y₀
    | none => z
  have hf₀ : ∀ z : Fin m, f₀ z = u z := by
    intro z
    obtain ⟨i0, hi0_fst, _⟩ := hzip_mem z
    cases hfind : pairs.find? (fun pr => decide (pr.1 = z)) with
    | none =>
      exfalso
      have hmem_p : (orb[i0].1, w'List[i0]'(by omega)) ∈ pairs := by
        rw [List.mem_iff_getElem]
        refine ⟨i0, by simp [pairs, hlen_w'], ?_⟩
        simp [pairs]
      have hf := List.find?_eq_none.1 hfind _ hmem_p
      exact hf (by simpa using hi0_fst)
    | some pr =>
      have hpr_mem : pr ∈ pairs := List.mem_of_find?_eq_some hfind
      have hpr_eq : decide (pr.1 = z) = true :=
        List.find?_some (p := fun pr : Fin m × Perm (Fin m) => decide (pr.1 = z)) hfind
      rw [decide_eq_true_eq] at hpr_eq
      obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.1 hpr_mem
      have hj_lt : j < orb.length := by simp only [pairs, List.length_zip, List.length_map, hlen_w'] at hj_len; omega
      have hpr_pair : pr = (orb[j].1, w'List[j]'(by omega)) := by
        simpa [pairs] using hj_eq.symm
      have hj1 : orb[j].1 = z := by rw [← hpr_eq, hpr_pair]
      have hmem_j : pairPerm orb[j].2 (w'List[j]'(by omega)) ∈ genGroup conjPairs := by
        simpa [w'List] using hsift.2 ⟨j, by simpa using hj_lt⟩
      have hconj_j := (conjPairs_mem_spec hconj hmem_j).2
      rw [fstPerm_pairPerm, sndPerm_pairPerm] at hconj_j
      have horb_j : orb[j].2 ⟨0, by omega⟩ = orb[j].1 := (horb.2.2.1 orb[j] (List.getElem_mem _)).2
      have hpr2 : pr.2 = w'List[j]'(by omega) := by rw [hpr_pair]
      dsimp only [f₀]
      rw [hfind]
      dsimp only
      rw [hpr2, ← hconj_j]
      calc (u * orb[j].2 * u⁻¹) y₀ = u (orb[j].2 (u⁻¹ (u ⟨0, by omega⟩))) := rfl
        _ = u (orb[j].2 ⟨0, by omega⟩) := by simp
        _ = u orb[j].1 := by rw [horb_j]
        _ = u z := by rw [hj1]
  have hpf₀ : permFromFun f₀ = some u := permFromFun_eq_some_iff.2 (fun z => (hf₀ z).symm)
  have hcand_y0 : (match permFromFun f₀ with
      | some p =>
        if Equiv.Perm.sign p == 1 &&
            (List.zip aList bList).all (fun pr => decide (p * pr.1 * p⁻¹ = pr.2)) then
          some p
        else none
      | none => none) = some u := by
    rw [hpf₀]
    have hsign : Equiv.Perm.sign u = 1 := Equiv.Perm.mem_alternatingGroup.1 hu
    have hall : (List.zip aList bList).all (fun pr => decide (u * pr.1 * u⁻¹ = pr.2)) = true := by
      rw [List.all_eq_true]
      intro pr hpr
      rw [decide_eq_true_eq]
      exact hconj pr hpr
    simp [hsign, hall]
  have hne_none : (findConjPermAltP m aList bList).run O ≠ none := by
    dsimp only [findConjPermAltP]
    rw [dite_eq_left hm, dite_eq_left hlen, Prog.run_bind, Prog.run_bind, Prog.run_pure']
    intro hnone
    rw [List.findSome?_eq_none_iff] at hnone
    have h0 := hnone y₀ (List.mem_finRange y₀)
    change (match permFromFun f₀ with
      | some p => if Equiv.Perm.sign p == 1 &&
            (List.zip aList bList).all (fun pr => decide (p * pr.1 * p⁻¹ = pr.2)) then some p else none
      | none => none) = none at h0
    rw [hcand_y0] at h0
    cases h0
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne_none
  have hsnd := findConjPermAltP_sound O hp
  have hcomm : ∀ a ∈ alternatingGroup (Fin m), (u⁻¹ * p) * a = a * (u⁻¹ * p) := by
    intro a ha
    rw [← hAlt] at ha
    unfold genGroup at ha
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have hpr : (aList[i], bList[i]'(hlen ▸ hi)) ∈ List.zip aList bList := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simpa [List.length_zip, ← hlen] using hi, by simp [List.getElem_zip]⟩
      have h1 := hconj _ hpr
      have h2 := hsnd.2.2.2 _ hpr
      dsimp only at h1 h2
      calc (u⁻¹ * p) * aList[i] = u⁻¹ * (p * aList[i] * p⁻¹) * p := by group
        _ = u⁻¹ * (u * aList[i] * u⁻¹) * p := by rw [h2, h1]
        _ = aList[i] * (u⁻¹ * p) := by group
    | one => simp
    | mul x y _ _ ihx ihy =>
      calc (u⁻¹ * p) * (x * y) = ((u⁻¹ * p) * x) * y := by group
        _ = (x * (u⁻¹ * p)) * y := by rw [ihx]
        _ = x * ((u⁻¹ * p) * y) := by group
        _ = x * (y * (u⁻¹ * p)) := by rw [ihy]
        _ = (x * y) * (u⁻¹ * p) := by group
    | inv x _ ihx =>
      have heq := congrArg (fun t => x⁻¹ * t * x⁻¹) ihx
      simpa [mul_assoc] using heq.symm
  have htriv : u⁻¹ * p = 1 :=
    centralizer_alternating_trivial (by rw [Fintype.card_fin]; omega) hcomm
  have hpu : p = u := by
    calc p = u * (u⁻¹ * p) := by group
      _ = u := by rw [htriv, mul_one]
  rwa [hpu] at hp

/-- Find `p ∈ ⟨sGens⟩` conjugating `aList` to `bList` for a regular simple group `|S| = B`. -/
def findConjPermOrderP (B : ℕ) (sGens aList bList : List (Perm (Fin B))) :
    GProg (Option (Perm (Fin B))) := do
  if _hB : 60 ≤ B then
    if _hlen : aList.length = bList.length then
      let qElts ← allGroupEltsP B sGens B
      pure (qElts.find? fun p =>
        (List.zip aList bList).all fun pr => decide (p * pr.1 * p⁻¹ = pr.2))
    else pure none
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.findConjPermOrderP

theorem findConjPermOrderP_sound (O : GOracle) {B : ℕ}
    {sGens aList bList : List (Perm (Fin B))} (hcard : Nat.card (genGroup sGens) ≤ B)
    {p : Perm (Fin B)}
    (hres : (findConjPermOrderP B sGens aList bList).run O = some p) :
    60 ≤ B ∧ aList.length = bList.length ∧ p ∈ genGroup sGens ∧
      ∀ pr ∈ List.zip aList bList, p * pr.1 * p⁻¹ = pr.2 := by
  dsimp only [findConjPermOrderP] at hres
  split_ifs at hres with hB hlen
  · simp only [Prog.run_bind, Prog.run_pure'] at hres
    have helts := allGroupEltsP_spec O sGens (by omega : 1 ≤ B) hcard
    have hmem : p ∈ (allGroupEltsP B sGens B).run O := List.mem_of_find?_eq_some hres
    have hchk : (List.zip aList bList).all (fun pr => decide (p * pr.1 * p⁻¹ = pr.2)) = true :=
      List.find?_some
        (p := fun q : Perm (Fin B) => (List.zip aList bList).all fun pr => decide (q * pr.1 * q⁻¹ = pr.2))
        hres
    rw [List.all_eq_true] at hchk
    refine ⟨hB, hlen, (helts.2.2.2 p).1 hmem, fun pr hpr => ?_⟩
    have := hchk pr hpr
    rwa [decide_eq_true_eq] at this
  · cases hres
  · cases hres

theorem findConjPermOrderP_complete (O : GOracle) {B : ℕ}
    {sGens aList bList : List (Perm (Fin B))} (hlen : aList.length = bList.length)
    (hm : MatchesTarget (.order B) (genGroup sGens))
    (hA_eq : genGroup aList = genGroup sGens) {u : Perm (Fin B)}
    (hu : u ∈ genGroup sGens)
    (hconj : ∀ pr ∈ List.zip aList bList, u * pr.1 * u⁻¹ = pr.2) :
    (findConjPermOrderP B sGens aList bList).run O = some u := by
  obtain ⟨hB60, hcard, hsimp, hperf, _⟩ := hm
  have helts := allGroupEltsP_spec O sGens (by omega : 1 ≤ B) hcard.le
  have hne_none : (findConjPermOrderP B sGens aList bList).run O ≠ none := by
    dsimp only [findConjPermOrderP]
    rw [dite_eq_left hB60, dite_eq_left hlen, Prog.run_bind, Prog.run_pure']
    intro hnone
    have hu_mem := (helts.2.2.2 u).2 hu
    have hf := List.find?_eq_none.1 hnone u hu_mem
    have hall : (List.zip aList bList).all (fun pr => decide (u * pr.1 * u⁻¹ = pr.2)) = true := by
      rw [List.all_eq_true]
      intro pr hpr
      rw [decide_eq_true_eq]
      exact hconj pr hpr
    simp [hall] at hf
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne_none
  have hsnd := findConjPermOrderP_sound O hcard.le hp
  have hz : (⟨u⁻¹ * p, (genGroup sGens).mul_mem ((genGroup sGens).inv_mem hu) hsnd.2.2.1⟩ :
      genGroup sGens) ∈ Subgroup.center (genGroup sGens) := by
    rw [Subgroup.mem_center_iff]
    rintro ⟨a, ha⟩
    apply Subtype.ext
    change a * (u⁻¹ * p) = (u⁻¹ * p) * a
    rw [← hA_eq] at ha
    unfold genGroup at ha
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have hpr : (aList[i], bList[i]'(hlen ▸ hi)) ∈ List.zip aList bList := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simpa [List.length_zip, ← hlen] using hi, by simp [List.getElem_zip]⟩
      have h1 := hconj _ hpr
      have h2 := hsnd.2.2.2 _ hpr
      dsimp only at h1 h2
      calc aList[i] * (u⁻¹ * p) = u⁻¹ * (u * aList[i] * u⁻¹) * p := by group
        _ = u⁻¹ * (p * aList[i] * p⁻¹) * p := by rw [h1, h2]
        _ = (u⁻¹ * p) * aList[i] := by group
    | one => simp
    | mul x y _ _ ihx ihy =>
      calc (x * y) * (u⁻¹ * p) = x * (y * (u⁻¹ * p)) := by group
        _ = x * ((u⁻¹ * p) * y) := by rw [ihy]
        _ = (x * (u⁻¹ * p)) * y := by group
        _ = ((u⁻¹ * p) * x) * y := by rw [ihx]
        _ = (u⁻¹ * p) * (x * y) := by group
    | inv x _ ihx =>
      have heq := congrArg (fun t => x⁻¹ * t * x⁻¹) ihx
      simpa [mul_assoc] using heq.symm
  have hcenter_bot : Subgroup.center (genGroup sGens) = ⊥ := by
    rcases hsimp.eq_bot_or_eq_top_of_normal (Subgroup.center (genGroup sGens)) with hbot | htop
    · exact hbot
    · exfalso
      have hcomm : ∀ x y : genGroup sGens, x * y = y * x := fun x y => by
        have hx : x ∈ Subgroup.center (genGroup sGens) := htop ▸ Subgroup.mem_top x
        exact (Subgroup.mem_center_iff.1 hx y).symm
      have hcomm_top : (⁅(⊤ : Subgroup (genGroup sGens)), (⊤ : Subgroup (genGroup sGens))⁆ :
          Subgroup (genGroup sGens)) = ⊥ := by
        rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
        intro x _ y _
        exact (hcomm x y).symm
      rw [hperf] at hcomm_top
      have hnt := Subgroup.card_top (G := genGroup sGens)
      have hbt := Subgroup.card_bot (G := genGroup sGens)
      rw [hcomm_top, hbt] at hnt
      dsimp only [SimpleTarget.qDeg] at hB60 hcard
      omega
  rw [hcenter_bot, Subgroup.mem_bot] at hz
  have huinv : u⁻¹ * p = 1 := congrArg Subtype.val hz
  have hpu : p = u := by
    calc p = u * (u⁻¹ * p) := by group
      _ = u := by rw [huinv, mul_one]
  rwa [hpu] at hp

/-- Target-uniform inner-automorphism finder. -/
def findConjPermP (target : SimpleTarget) (sGens aList bList : List (Perm (Fin target.qDeg))) :
    GProg (Option (Perm (Fin target.qDeg))) :=
  match target with
  | .alt m => findConjPermAltP m aList bList
  | .order B => findConjPermOrderP B sGens aList bList

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.findConjPermP

theorem cost_findConjPermP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (target : SimpleTarget) (sGens aList bList : List (Perm (Fin target.qDeg))),
      (findConjPermP target sGens aList bList).cost O ≤
        K * (target.qDeg + sGens.length + aList.length + bList.length + 2) ^ K := by
  obtain ⟨Ko, hKo⟩ := cost_actionOrbitBFSP hO
  obtain ⟨Ks, hKs⟩ := cost_siftLeftListP hO
  obtain ⟨Ka, hKa⟩ := cost_allGroupEltsP hO
  let C : ℕ := Ko * 2 ^ Ko + Ks * 3 ^ Ks + Ka * 2 ^ Ka + Ko + Ks + Ka + 2
  refine ⟨C, fun target sGens aList bList => ?_⟩
  have hKo_C : Ko ≤ C := by dsimp only [C]; omega
  have hKs_C : Ks ≤ C := by dsimp only [C]; omega
  have hKa_C : Ka ≤ C := by dsimp only [C]; omega
  set X : ℕ := target.qDeg + sGens.length + aList.length + bList.length + 2
  have hX1 : 1 ≤ X := by dsimp only [X]; omega
  cases target with
  | alt m =>
    dsimp only [findConjPermP, findConjPermAltP, SimpleTarget.qDeg]
    have hX_def : X = m + sGens.length + aList.length + bList.length + 2 := rfl
    by_cases hm : 5 ≤ m
    · rw [dite_eq_left hm]
      by_cases hlen : aList.length = bList.length
      · rw [dite_eq_left hlen, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
        set orb := (actionOrbitBFSP (fun g x => g x) aList ⟨0, by omega⟩ m).run O
        have hact : IsLeftActionOn (genGroup aList) (fun g x => g x) :=
          ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩
        have hfin : ∃ S : Finset (Fin m), S.card ≤ m ∧ ∀ g ∈ genGroup aList, g ⟨0, by omega⟩ ∈ S :=
          ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
        have horb_len : orb.length ≤ m :=
          (actionOrbitBFSP_spec O (by omega : 1 ≤ m) hact hfin).2.1
        have harg1 : m + m + aList.length + 2 ≤ 2 * X := by rw [hX_def]; omega
        have harg2 : m + m + (List.zipWith pairPerm aList bList).length +
            (orb.map Prod.snd).length + 2 ≤ 3 * X := by
          simp only [List.length_zipWith, List.length_map]
          rw [hX_def]; omega
        have hc1 : (actionOrbitBFSP (fun g x => g x) aList ⟨0, by omega⟩ m).cost O ≤
            (Ko * 2 ^ Ko) * X ^ Ko := by
          calc (actionOrbitBFSP (fun g x => g x) aList ⟨0, by omega⟩ m).cost O
              ≤ Ko * (m + m + aList.length + 2) ^ Ko :=
                hKo m (fun g (x : Fin m) => g x) aList ⟨0, by omega⟩ m
            _ ≤ Ko * (2 * X) ^ Ko := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg1 _)
            _ = (Ko * 2 ^ Ko) * X ^ Ko := by rw [mul_pow]; ring
        have hc2 : (siftLeftListP m m (List.zipWith pairPerm aList bList) (orb.map Prod.snd)).cost O ≤
            (Ks * 3 ^ Ks) * X ^ Ks := by
          calc (siftLeftListP m m (List.zipWith pairPerm aList bList) (orb.map Prod.snd)).cost O
              ≤ Ks * (m + m + (List.zipWith pairPerm aList bList).length + (orb.map Prod.snd).length + 2) ^ Ks :=
                hKs m m _ _
            _ ≤ Ks * (3 * X) ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg2 _)
            _ = (Ks * 3 ^ Ks) * X ^ Ks := by rw [mul_pow]; ring
        have hXKo : X ^ Ko ≤ X ^ C := Nat.pow_le_pow_right hX1 hKo_C
        have hXKs : X ^ Ks ≤ X ^ C := Nat.pow_le_pow_right hX1 hKs_C
        have h1 : (actionOrbitBFSP (fun g x => g x) aList ⟨0, by omega⟩ m).cost O ≤ (Ko * 2 ^ Ko) * X ^ C :=
          hc1.trans (Nat.mul_le_mul_left _ hXKo)
        have h2 : (siftLeftListP m m (List.zipWith pairPerm aList bList) (orb.map Prod.snd)).cost O ≤
            (Ks * 3 ^ Ks) * X ^ C :=
          hc2.trans (Nat.mul_le_mul_left _ hXKs)
        have hcoeff : Ko * 2 ^ Ko + Ks * 3 ^ Ks ≤ C := by dsimp only [C]; omega
        calc _ ≤ (Ko * 2 ^ Ko + Ks * 3 ^ Ks) * X ^ C := by nlinarith
          _ ≤ C * X ^ C := Nat.mul_le_mul_right _ hcoeff
      · rw [dite_eq_right hlen, Prog.cost_pure']; exact Nat.zero_le _
    · rw [dite_eq_right hm, Prog.cost_pure']; exact Nat.zero_le _
  | order B =>
    dsimp only [findConjPermP, findConjPermOrderP, SimpleTarget.qDeg]
    have hX_def : X = B + sGens.length + aList.length + bList.length + 2 := rfl
    by_cases hB : 60 ≤ B
    · rw [dite_eq_left hB]
      by_cases hlen : aList.length = bList.length
      · rw [dite_eq_left hlen, Prog.cost_bind, Prog.cost_pure', add_zero]
        have harg : B + B + sGens.length + 2 ≤ 2 * X := by rw [hX_def]; omega
        have hKa_pow : X ^ Ka ≤ X ^ C := Nat.pow_le_pow_right hX1 hKa_C
        have hcoeff : Ka * 2 ^ Ka ≤ C := by dsimp only [C]; omega
        calc (allGroupEltsP B sGens B).cost O
            ≤ Ka * (B + B + sGens.length + 2) ^ Ka := hKa B sGens B
          _ ≤ Ka * (2 * X) ^ Ka := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
          _ = (Ka * 2 ^ Ka) * X ^ Ka := by rw [mul_pow]; ring
          _ ≤ (Ka * 2 ^ Ka) * X ^ C := Nat.mul_le_mul_left _ hKa_pow
          _ ≤ C * X ^ C := Nat.mul_le_mul_right _ hcoeff
      · rw [dite_eq_right hlen, Prog.cost_pure']; exact Nat.zero_le _
    · rw [dite_eq_right hB, Prog.cost_pure']; exact Nat.zero_le _

end ConjFinder

end GaloisGroups.E2E.Primitive.SimpleQuotients
