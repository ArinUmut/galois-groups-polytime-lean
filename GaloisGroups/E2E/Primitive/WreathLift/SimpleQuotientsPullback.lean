import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsReg

/-!
# Quotient Target Testing & Subgroup Pullback Helpers for `SimpleQuotients`

This module provides two shared computable building blocks used across primitive
minimal-normal peeling (`SimpleQuotientsPrim`) and imprimitive block descent (`SimpleQuotients`):

1. `castFinPerm`, `IsSimpleNonabelianTarget`, and `checkTargetSelfP`: checks whether
   `Q = ⟨qGens⟩ ≤ Perm (Fin q)` (`|Q| ≤ cap`) itself matches `target : SimpleTarget` (`M = ⊥`).
2. `pullbackQuotMapP`: pulls back any `subCand : SimpleQuotCand q target` across a computable
   projection `proj : Perm (Fin d) → Perm (Fin q)` representing a group homomorphism
   `G →* Perm (Fin q)` with kernel `C = ⟨cGens⟩`, recovering `M = π⁻¹(K)` via
   `siftLeftListP_preimage` and diagonal generators via `siftLeftListP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Abstract isomorphism condition `IsSimpleNonabelianTarget` & `castFinPerm` -/

section SelfTarget

/-- Abstract isomorphism/simplicity predicate matching `MatchesTarget` on `Q`
up to isomorphism (independent of the faithful permutation degree). -/
def IsSimpleNonabelianTarget (target : SimpleTarget) (G : Type*) [Group G] : Prop :=
  match target with
  | .alt m => 5 ≤ m ∧ Nonempty (G ≃* alternatingGroup (Fin m))
  | .order B =>
    60 ≤ B ∧ Nat.card G = B ∧ IsSimpleGroup G ∧
      (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) = ⊤

/-- Any group satisfying `MatchesTarget target` satisfies `IsSimpleNonabelianTarget target`. -/
theorem isSimpleNonabelianTarget_of_matchesTarget :
    ∀ (target : SimpleTarget) (Q : Subgroup (Perm (Fin target.qDeg))),
      MatchesTarget target Q → IsSimpleNonabelianTarget target Q
  | .alt _, _, ⟨hm, hQ⟩ =>
    ⟨hm, ⟨(MulEquiv.subgroupCongr hQ).trans (MulEquiv.refl _)⟩⟩
  | .order _, _, ⟨hB, hcard, hsimp, hperf, _⟩ => ⟨hB, hcard, hsimp, hperf⟩

/-- `IsSimpleNonabelianTarget` transfers backward along a group isomorphism `e : H ≃* G`. -/
theorem isSimpleNonabelianTarget_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : H ≃* G) :
    ∀ (target : SimpleTarget), IsSimpleNonabelianTarget target G → IsSimpleNonabelianTarget target H
  | .alt m, ⟨hm, ⟨e'⟩⟩ => ⟨hm, ⟨e.trans e'⟩⟩
  | .order B, ⟨hB, hcard, hsimp, hperf⟩ => by
    refine ⟨hB, ?_, ?_, ?_⟩
    · rw [Nat.card_congr e.toEquiv, hcard]
    · have : Nontrivial H := e.toEquiv.nontrivial
      refine ⟨fun K hK => ?_⟩
      let K' : Subgroup G := K.map e.toMonoidHom
      have hK'_norm : K'.Normal := by
        refine ⟨fun k hk g => ?_⟩
        rcases Subgroup.mem_map.1 hk with ⟨x, hx, rfl⟩
        refine ⟨e.symm g * x * (e.symm g)⁻¹, hK.conj_mem _ hx _, ?_⟩
        simp [map_mul, map_inv]
      have : K'.Normal := hK'_norm
      rcases hsimp.eq_bot_or_eq_top_of_normal K' with hbot | htop
      · left
        rw [eq_bot_iff]
        intro x hx
        have hx' : e x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_map_of_mem e.toMonoidHom hx
        rw [Subgroup.mem_bot] at hx'
        exact Subgroup.mem_bot.2 (e.injective (hx'.trans (map_one e).symm))
      · right
        rw [eq_top_iff]
        intro x _
        have hx' : e x ∈ K' := htop ▸ Subgroup.mem_top (e x)
        rcases Subgroup.mem_map.1 hx' with ⟨y, hy, hyx⟩
        have hxy : x = y := e.injective hyx.symm
        rwa [hxy]
    · rw [eq_top_iff]
      intro x _
      have hx' : e x ∈ (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) := by
        rw [hperf]; exact Subgroup.mem_top (e x)
      have hmap : (⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ : Subgroup H).map e.toMonoidHom =
          (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) := by
        rw [Subgroup.map_commutator]
        have ht : (⊤ : Subgroup H).map e.toMonoidHom = ⊤ :=
          Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
        rw [ht]
      rw [← hmap] at hx'
      rcases Subgroup.mem_map.1 hx' with ⟨y, hy, hyx⟩
      have hxy : x = y := e.injective hyx.symm
      rwa [hxy]

/-- Transport a permutation on `Fin a` across an equality `h : a = b`. -/
def castFinPerm {a b : ℕ} (h : a = b) (p : Perm (Fin a)) : Perm (Fin b) :=
  Equiv.permCongr (finCongr h) p

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.castFinPerm

@[simp] theorem castFinPerm_one {a b : ℕ} (h : a = b) :
    castFinPerm h (1 : Perm (Fin a)) = 1 := by
  ext i; simp [castFinPerm]

@[simp] theorem castFinPerm_mul {a b : ℕ} (h : a = b) (p q : Perm (Fin a)) :
    castFinPerm h (p * q) = castFinPerm h p * castFinPerm h q := by
  simp [castFinPerm, Equiv.permCongr_mul]

@[simp] theorem castFinPerm_inv {a b : ℕ} (h : a = b) (p : Perm (Fin a)) :
    castFinPerm h p⁻¹ = (castFinPerm h p)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.1
  rw [← castFinPerm_mul, inv_mul_cancel, castFinPerm_one]

/-- `castFinPerm h` packaged as a `MulEquiv` `Perm (Fin a) ≃* Perm (Fin b)`. -/
def castFinPermEquiv {a b : ℕ} (h : a = b) : Perm (Fin a) ≃* Perm (Fin b) where
  toFun := castFinPerm h
  invFun := castFinPerm h.symm
  left_inv p := by ext i; simp [castFinPerm]
  right_inv p := by ext i; simp [castFinPerm]
  map_mul' := castFinPerm_mul h

theorem castFinPerm_injective {a b : ℕ} (h : a = b) : Function.Injective (castFinPerm h) :=
  (castFinPermEquiv h).injective

/-- Check whether `Q = ⟨qGens⟩ ≤ Perm (Fin q)` (`|Q| ≤ cap`) is isomorphic to `A_m` (`m ≥ 5`). -/
def checkTargetSelfAltP (q m : ℕ) (qGens : List (Perm (Fin q))) (cap : ℕ) :
    GProg (Option (SimpleQuotCand q (.alt m))) := do
  let dOpt ← findAltIsoP q qGens m cap
  match dOpt with
  | none => pure none
  | some dg => pure (some ⟨[], dg⟩)

/-- Check whether `Q = ⟨qGens⟩ ≤ Perm (Fin q)` (`|Q| ≤ cap`) is a nonabelian simple group of order `B`. -/
def checkTargetSelfOrderP (q B : ℕ) (qGens : List (Perm (Fin q))) (cap : ℕ) :
    GProg (Option (SimpleQuotCand q (.order B))) := do
  let ord ← groupOrderP q qGens
  if _ : ord = B ∧ 60 ≤ B ∧ ord ≤ cap then
    let elts ← allGroupEltsP q qGens cap
    let cosets := leftCosetsList [1] elts
    if hc : cosets.length = B then
      let qRegGens := qGens.map fun g => castFinPerm hc (leftCosetPerm [1] cosets g)
      let ok ← isNonabelianSimpleRegularP B qRegGens
      if ok then
        pure (some ⟨[], List.zipWith pairPerm qGens qRegGens⟩)
      else
        pure none
    else
      pure none
  else
    pure none

/-- Test whether `Q = ⟨qGens⟩ ≤ Perm (Fin q)` (`|Q| ≤ cap`) matches `target : SimpleTarget`
directly (`M = ⊥`), returning `some cand` with `cand.kerGens = []`. -/
def checkTargetSelfP (q : ℕ) (qGens : List (Perm (Fin q))) (target : SimpleTarget) (cap : ℕ) :
    GProg (Option (SimpleQuotCand q target)) :=
  match target with
  | .alt m => checkTargetSelfAltP q m qGens cap
  | .order B => checkTargetSelfOrderP q B qGens cap

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.checkTargetSelfAltP
#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.checkTargetSelfOrderP
#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.checkTargetSelfP

private lemma fstPerm_zipWith_pairPerm {a b : ℕ}
    (xs : List (Perm (Fin a))) (ys : List (Perm (Fin b))) (hxy : ys.length = xs.length) :
    (List.zipWith pairPerm xs ys).map (fstPerm a b) = xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      simp only [List.length_cons] at hxy
      simp [fstPerm_pairPerm, ih ys (by omega)]

private lemma sndPerm_zipWith_pairPerm {a b : ℕ}
    (xs : List (Perm (Fin a))) (ys : List (Perm (Fin b))) (hxy : ys.length = xs.length) :
    (List.zipWith pairPerm xs ys).map (sndPerm a b) = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
      simp only [List.length_cons] at hxy
      simp [sndPerm_pairPerm, ih ys (by omega)]

private lemma zipWith_hom_properties {a b : ℕ} (xs : List (Perm (Fin a)))
    (φ : genGroup xs →* Perm (Fin b)) (ys : List (Perm (Fin b)))
    (hylen : ys.length = xs.length)
    (hmatch : ∀ i : Fin xs.length,
      ys[i.1]'(by omega) = φ ⟨xs[i.1], mem_genGroup_of_mem (List.getElem_mem _)⟩) :
    let dg := List.zipWith pairPerm xs ys
    (∀ p ∈ dg, PairStableElt a b p) ∧
    genGroup (dg.map (fstPerm a b)) = genGroup xs ∧
    genGroup (dg.map (sndPerm a b)) = genGroup ys ∧
    (∀ p ∈ genGroup dg, PairStableElt a b p ∧
      ∃ hx : fstPerm a b p ∈ genGroup xs, sndPerm a b p = φ ⟨fstPerm a b p, hx⟩) ∧
    (∀ g (hg : g ∈ genGroup xs), pairPerm g (φ ⟨g, hg⟩) ∈ genGroup dg) := by
  intro dg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_iff_getElem.1 hp with ⟨i, hi, rfl⟩
    rw [List.getElem_zipWith]
    intro k; simp
  · rw [fstPerm_zipWith_pairPerm xs ys hylen]
  · rw [sndPerm_zipWith_pairPerm xs ys hylen]
  · intro p hp
    unfold genGroup at hp
    induction hp using Subgroup.closure_induction with
    | mem x hx =>
      rcases List.mem_iff_getElem.1 hx with ⟨i, hi, rfl⟩
      have hi_len : i < xs.length := by
        have h' : i < min xs.length ys.length := by simpa [dg] using hi
        omega
      simp only [dg, List.getElem_zipWith]
      refine ⟨fun k => by simp, ?_⟩
      have hfst : fstPerm a b (pairPerm xs[i] ys[i]) = xs[i] := fstPerm_pairPerm _ _
      have hsnd : sndPerm a b (pairPerm xs[i] ys[i]) = ys[i] := sndPerm_pairPerm _ _
      have hx_mem : fstPerm a b (pairPerm xs[i] ys[i]) ∈ genGroup xs := by
        rw [hfst]; exact mem_genGroup_of_mem (List.getElem_mem _)
      refine ⟨hx_mem, hsnd.trans ?_⟩
      exact (hmatch ⟨i, hi_len⟩).trans (congrArg φ (Subtype.ext hfst.symm))
    | one =>
      have h1_mem : fstPerm a b (1 : Perm (Fin (a + b))) ∈ genGroup xs := by
        rw [fstPerm_one]; exact (genGroup xs).one_mem
      refine ⟨pairStableElt_one a b, h1_mem, ?_⟩
      have h1 : (⟨fstPerm a b (1 : Perm (Fin (a + b))), h1_mem⟩ : genGroup xs) = 1 :=
        Subtype.ext (fstPerm_one a b)
      rw [h1, map_one, sndPerm_one]
    | mul x y _ _ ihx ihy =>
      obtain ⟨hxst, hxmem, hxeq⟩ := ihx
      obtain ⟨hyst, hymem, hyeq⟩ := ihy
      refine ⟨pairStableElt_mul hxst hyst, ?_⟩
      have hfst : fstPerm a b (x * y) = fstPerm a b x * fstPerm a b y := fstPerm_mul hxst hyst
      have hmem : fstPerm a b (x * y) ∈ genGroup xs := by
        rw [hfst]; exact (genGroup xs).mul_mem hxmem hymem
      refine ⟨hmem, ?_⟩
      rw [sndPerm_mul hxst hyst, hxeq, hyeq, ← map_mul]
      exact congrArg φ (Subtype.ext hfst.symm)
    | inv x _ ihx =>
      obtain ⟨hxst, hxmem, hxeq⟩ := ihx
      refine ⟨pairStableElt_inv hxst, ?_⟩
      have hfst : fstPerm a b x⁻¹ = (fstPerm a b x)⁻¹ := fstPerm_inv hxst
      have hmem : fstPerm a b x⁻¹ ∈ genGroup xs := by
        rw [hfst]; exact (genGroup xs).inv_mem hxmem
      refine ⟨hmem, ?_⟩
      rw [sndPerm_inv hxst, hxeq, ← map_inv]
      exact congrArg φ (Subtype.ext hfst.symm)
  · intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases List.mem_iff_getElem.1 hx with ⟨i, hi, rfl⟩
      have hlt : i < min xs.length ys.length := by omega
      have hmem : pairPerm xs[i] ys[i] ∈ dg := by
        have hg_get : dg[i]'(by simp [dg]; omega) = pairPerm xs[i] ys[i] := List.getElem_zipWith
        rw [← hg_get]
        exact List.getElem_mem _
      have hsub_mem : ys[i] = φ ⟨xs[i], mem_genGroup_of_mem (List.getElem_mem _)⟩ :=
        hmatch ⟨i, hi⟩
      rw [← hsub_mem]
      exact mem_genGroup_of_mem hmem
    | one =>
      have h1 : (⟨1, (genGroup xs).one_mem⟩ : genGroup xs) = 1 := rfl
      rw [h1, map_one, pairPerm_one]
      exact (genGroup dg).one_mem
    | mul x y hx hy ihx ihy =>
      have hx' : x ∈ genGroup xs := hx
      have hy' : y ∈ genGroup xs := hy
      have hmul : (⟨x * y, (genGroup xs).mul_mem hx' hy'⟩ : genGroup xs) =
          ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [hmul, map_mul, pairPerm_mul]
      exact (genGroup dg).mul_mem ihx ihy
    | inv x hx ihx =>
      have hx' : x ∈ genGroup xs := hx
      have hinv : (⟨x⁻¹, (genGroup xs).inv_mem hx'⟩ : genGroup xs) = (⟨x, hx'⟩ : genGroup xs)⁻¹ := rfl
      rw [hinv, map_inv, pairPerm_inv]
      exact (genGroup dg).inv_mem ihx

theorem checkTargetSelfP_sound (O : GOracle) {q cap : ℕ} {qGens : List (Perm (Fin q))}
    {target : SimpleTarget} {cand : SimpleQuotCand q target}
    (hres : (checkTargetSelfP q qGens target cap).run O = some cand) :
    cand.Valid qGens ∧ genGroup cand.kerGens = ⊥ ∧
      cand.diagGens.length ≤ qGens.length + 2 := by
  cases target with
  | alt m =>
    dsimp only [checkTargetSelfP, checkTargetSelfAltP] at hres
    rw [Prog.run_bind] at hres
    cases hd : (findAltIsoP q qGens m cap).run O with
    | none => rw [hd] at hres; simp at hres
    | some dg =>
      rw [hd] at hres
      simp only [Prog.run_pure', Option.some.injEq] at hres
      subst hres
      obtain ⟨hm, hdg_len, hstab, hfst, hsnd, hker1, hker2, hcov⟩ := findAltIsoP_sound O hd
      have hbot : genGroup ([] : List (Perm (Fin q))) = ⊥ := by
        unfold genGroup; simp
      refine ⟨⟨by simp, bot_le.trans_eq' hbot.symm, fun g _ k hk => by
          rw [hbot, Subgroup.mem_bot] at hk; simp [hk, hbot],
        hstab, hfst, hker1, fun k hk => by simp at hk, fun g hg => ?_, ⟨hm, hsnd⟩⟩, hbot,
        by dsimp; rw [hdg_len]; omega⟩
      obtain ⟨a, _, ha⟩ := hcov g hg
      refine ⟨a, ha, ?_⟩
      rw [hbot, Subgroup.mem_bot]
      constructor
      · intro ha1
        rw [ha1] at ha
        have := hker2 (pairPerm g 1) ha (sndPerm_pairPerm g 1)
        rwa [fstPerm_pairPerm] at this
      · intro hg1
        subst hg1
        have := hker1 (pairPerm (1 : Perm (Fin q)) a) ha (fstPerm_pairPerm 1 a)
        rwa [sndPerm_pairPerm] at this
  | order B =>
    dsimp only [checkTargetSelfP, checkTargetSelfOrderP] at hres
    rw [Prog.run_bind, run_groupOrderP] at hres
    by_cases hOrd : Nat.card (genGroup qGens) = B ∧ 60 ≤ B ∧ Nat.card (genGroup qGens) ≤ cap
    · rw [dite_eq_left hOrd, Prog.run_bind] at hres
      have hcap1 : 1 ≤ cap := by omega
      have helts := allGroupEltsP_spec O qGens hcap1 hOrd.2.2
      let elts := (allGroupEltsP q qGens cap).run O
      let cosets := leftCosetsList [1] elts
      have hbot_mem : ∀ x : Perm (Fin q), x ∈ ([1] : List (Perm (Fin q))) ↔ x ∈ (⊥ : Subgroup (Perm (Fin q))) := by
        intro x; simp [Subgroup.mem_bot]
      have hcos := leftCosetsList_spec hbot_mem helts.2.2.2 bot_le
      have hcos_len : cosets.length = B := by
        have hc1 : Nat.card (⊥ : Subgroup (Perm (Fin q))) = 1 := Subgroup.card_bot
        have hleft := hcos.2.2.2.2.2
        rw [hc1, mul_one, hOrd.1] at hleft
        exact hleft
      rw [dite_eq_left hcos_len, Prog.run_bind] at hres
      let qRegGens := qGens.map fun g => castFinPerm hcos_len (leftCosetPerm [1] cosets g)
      by_cases hok : (isNonabelianSimpleRegularP B qRegGens).run O = true
      · rw [ite_eq_left hok, Prog.run_pure', Option.some.injEq] at hres
        subst hres
        have hMatch : MatchesTarget (.order B) (genGroup qRegGens) :=
          (isNonabelianSimpleRegularP_spec O B qRegGens).1 hok
        have hbot_norm : ∀ g ∈ genGroup qGens, ∀ c ∈ (⊥ : Subgroup (Perm (Fin q))),
            g * c * g⁻¹ ∈ (⊥ : Subgroup (Perm (Fin q))) := by
          intro g _ c hc; rw [Subgroup.mem_bot] at hc; subst hc; simp
        have hperm := leftCosetPerm_spec hbot_mem hbot_norm hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1
        let φ : genGroup qGens →* Perm (Fin B) :=
          { toFun := fun g => castFinPerm hcos_len (leftCosetPerm [1] cosets g.1)
            map_one' := by
              have hc1 : leftCosetPerm [1] cosets (1 : Perm (Fin q)) = 1 :=
                (hperm.2.2.1 1 (genGroup qGens).one_mem).2 (Subgroup.mem_bot.2 rfl)
              change castFinPerm hcos_len (leftCosetPerm [1] cosets 1) = 1
              rw [hc1, castFinPerm_one]
            map_mul' := fun g₁ g₂ => by
              change castFinPerm hcos_len (leftCosetPerm [1] cosets (g₁.1 * g₂.1)) =
                castFinPerm hcos_len (leftCosetPerm [1] cosets g₁.1) *
                  castFinPerm hcos_len (leftCosetPerm [1] cosets g₂.1)
              rw [hperm.2.1 g₁.1 g₁.2 g₂.1 g₂.2, castFinPerm_mul] }
        have hylen : qRegGens.length = qGens.length := List.length_map _
        have hprops := zipWith_hom_properties qGens φ qRegGens hylen fun i => by
          simp [qRegGens, φ]
        obtain ⟨hstab, hfst, hsnd, hgraph, hcov⟩ := hprops
        have hbot : genGroup ([] : List (Perm (Fin q))) = ⊥ := by
          unfold genGroup; simp
        have hlen_le : (List.zipWith pairPerm qGens qRegGens).length ≤ qGens.length + 2 := by
          simp [List.length_zipWith, hylen]
        refine ⟨⟨by simp, bot_le.trans_eq' hbot.symm, fun g _ k hk => by
            rw [hbot, Subgroup.mem_bot] at hk; simp [hk, hbot],
          hstab, hfst, ?_, fun k hk => by simp at hk, fun g hg => ?_, ?_⟩, hbot, hlen_le⟩
        · intro p hp hfp1
          obtain ⟨hxst, hxmem, hxeq⟩ := hgraph p hp
          have hx1 : (⟨fstPerm q B p, hxmem⟩ : genGroup qGens) = 1 := Subtype.ext hfp1
          rw [hxeq, hx1, map_one]
        · refine ⟨φ ⟨g, hg⟩, hcov g hg, ?_⟩
          rw [hbot, Subgroup.mem_bot]
          constructor
          · intro hφ1
            have hc1 : leftCosetPerm [1] cosets g = 1 :=
              castFinPerm_injective hcos_len (hφ1.trans (castFinPerm_one hcos_len).symm)
            exact Subgroup.mem_bot.1 ((hperm.2.2.1 g hg).1 hc1)
          · intro hg1
            subst hg1
            exact map_one φ
        · rw [hsnd]
          exact hMatch
      · rw [ite_eq_right hok, Prog.run_pure'] at hres; cases hres
    · rw [dite_eq_right hOrd, Prog.run_pure'] at hres; cases hres

theorem checkTargetSelfP_complete (O : GOracle) {q cap : ℕ} {qGens : List (Perm (Fin q))}
    {target : SimpleTarget}
    (hcap : Nat.card (genGroup qGens) ≤ cap)
    (htarg : IsSimpleNonabelianTarget target (genGroup qGens)) :
    ((checkTargetSelfP q qGens target cap).run O).isSome = true := by
  cases target with
  | alt m =>
    dsimp only [IsSimpleNonabelianTarget] at htarg
    dsimp only [checkTargetSelfP, checkTargetSelfAltP]
    rw [Prog.run_bind]
    have his : ((findAltIsoP q qGens m cap).run O).isSome = true :=
      findAltIsoP_complete O htarg.1 hcap htarg.2
    cases hres : (findAltIsoP q qGens m cap).run O with
    | none => rw [hres] at his; simp at his
    | some dg => simp
  | order B =>
    dsimp only [IsSimpleNonabelianTarget] at htarg
    obtain ⟨hB60, hcard, hsimp, hperf⟩ := htarg
    dsimp only [checkTargetSelfP, checkTargetSelfOrderP]
    rw [Prog.run_bind, run_groupOrderP]
    have hOrd : Nat.card (genGroup qGens) = B ∧ 60 ≤ B ∧ Nat.card (genGroup qGens) ≤ cap :=
      ⟨hcard, hB60, hcap⟩
    rw [dite_eq_left hOrd, Prog.run_bind]
    have hcap1 : 1 ≤ cap := by omega
    have helts := allGroupEltsP_spec O qGens hcap1 hcap
    let cosets := leftCosetsList [1] ((allGroupEltsP q qGens cap).run O)
    have hbot_mem : ∀ x : Perm (Fin q), x ∈ ([1] : List (Perm (Fin q))) ↔ x ∈ (⊥ : Subgroup (Perm (Fin q))) := by
      intro x; simp [Subgroup.mem_bot]
    have hcos := leftCosetsList_spec hbot_mem helts.2.2.2 bot_le
    have hcos_len : cosets.length = B := by
      have hc1 : Nat.card (⊥ : Subgroup (Perm (Fin q))) = 1 := Subgroup.card_bot
      have hleft := hcos.2.2.2.2.2
      rw [hc1, mul_one, hcard] at hleft
      exact hleft
    rw [dite_eq_left hcos_len, Prog.run_bind]
    let qRegGens := qGens.map fun g => castFinPerm hcos_len (leftCosetPerm [1] cosets g)
    have hbot_norm : ∀ g ∈ genGroup qGens, ∀ c ∈ (⊥ : Subgroup (Perm (Fin q))),
        g * c * g⁻¹ ∈ (⊥ : Subgroup (Perm (Fin q))) := by
      intro g _ c hc; rw [Subgroup.mem_bot] at hc; subst hc; simp
    have hperm := leftCosetPerm_spec hbot_mem hbot_norm hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1
    let φ : genGroup qGens →* Perm (Fin B) :=
      { toFun := fun g => castFinPerm hcos_len (leftCosetPerm [1] cosets g.1)
        map_one' := by
          have hc1 : leftCosetPerm [1] cosets (1 : Perm (Fin q)) = 1 :=
            (hperm.2.2.1 1 (genGroup qGens).one_mem).2 (Subgroup.mem_bot.2 rfl)
          change castFinPerm hcos_len (leftCosetPerm [1] cosets 1) = 1
          rw [hc1, castFinPerm_one]
        map_mul' := fun g₁ g₂ => by
          change castFinPerm hcos_len (leftCosetPerm [1] cosets (g₁.1 * g₂.1)) =
            castFinPerm hcos_len (leftCosetPerm [1] cosets g₁.1) *
              castFinPerm hcos_len (leftCosetPerm [1] cosets g₂.1)
          rw [hperm.2.1 g₁.1 g₁.2 g₂.1 g₂.2, castFinPerm_mul] }
    have hrange : (φ.range : Subgroup (Perm (Fin B))) = genGroup qRegGens := by
      apply le_antisymm
      · rintro _ ⟨⟨g0, hg0⟩, rfl⟩
        have hmem_fn : ∀ x ∈ genGroup qGens, ∀ hx : x ∈ genGroup qGens,
            φ ⟨x, hx⟩ ∈ genGroup qRegGens := by
          intro x hx
          induction hx using Subgroup.closure_induction with
          | mem z hz =>
            intro hz'
            exact mem_genGroup_of_mem (List.mem_map.2 ⟨z, hz, rfl⟩)
          | one =>
            intro h1
            have : (⟨1, h1⟩ : genGroup qGens) = 1 := rfl
            rw [this, map_one]
            exact (genGroup qRegGens).one_mem
          | mul x y hx hy ihx ihy =>
            intro hxy
            have hx' : x ∈ genGroup qGens := hx
            have hy' : y ∈ genGroup qGens := hy
            have hmul : (⟨x * y, hxy⟩ : genGroup qGens) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
            rw [hmul, map_mul]
            exact (genGroup qRegGens).mul_mem (ihx hx') (ihy hy')
          | inv x hx ihx =>
            intro hxinv
            have hx' : x ∈ genGroup qGens := hx
            have hinv : (⟨x⁻¹, hxinv⟩ : genGroup qGens) = (⟨x, hx'⟩ : genGroup qGens)⁻¹ := rfl
            rw [hinv, map_inv]
            exact (genGroup qRegGens).inv_mem (ihx hx')
        exact hmem_fn g0 hg0 hg0
      · rw [genGroup_le_iff]
        rintro y hy
        rcases List.mem_map.1 hy with ⟨g, hg, rfl⟩
        exact ⟨⟨g, mem_genGroup_of_mem hg⟩, rfl⟩
    have hinj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      have hc1 : leftCosetPerm [1] cosets g.1 = 1 :=
        castFinPerm_injective hcos_len (hg.trans (castFinPerm_one hcos_len).symm)
      exact Subgroup.mem_bot.2 (Subtype.ext (Subgroup.mem_bot.1 ((hperm.2.2.1 g.1 g.2).1 hc1)))
    have e : genGroup qGens ≃* genGroup qRegGens :=
      (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
    have hTarg' : IsSimpleNonabelianTarget (.order B) (genGroup qRegGens) :=
      isSimpleNonabelianTarget_of_mulEquiv e.symm (.order B) ⟨hB60, hcard, hsimp, hperf⟩
    have hreg : ∀ σ ∈ genGroup qRegGens, ∀ x : Fin B, σ x = x → σ = 1 := by
      intro σ hσ x hσx
      rw [← hrange] at hσ
      rcases hσ with ⟨g, rfl⟩
      let i : Fin cosets.length := (finCongr hcos_len).symm x
      have hfix : leftCosetPerm [1] cosets g.1 i = i := by
        have heq := congrArg (finCongr hcos_len).symm hσx
        change (finCongr hcos_len).symm ((Equiv.permCongr (finCongr hcos_len) (leftCosetPerm [1] cosets g.1)) ((finCongr hcos_len) i)) = i at heq
        simpa [castFinPerm] using heq
      have hcos_mem : (cosets[leftCosetPerm [1] cosets g.1 i])⁻¹ * (g.1 * cosets[i]) ∈
          (⊥ : Subgroup (Perm (Fin q))) := hperm.1 g.1 g.2 i
      have hcos_eq : (cosets[leftCosetPerm [1] cosets g.1 i])⁻¹ * (g.1 * cosets[i]) =
          (cosets[i])⁻¹ * (g.1 * cosets[i]) := by
        have hcj : cosets[leftCosetPerm [1] cosets g.1 i] = cosets[i] :=
          congrArg (fun j : Fin cosets.length => cosets[j]) hfix
        rw [hcj]
      rw [hcos_eq, Subgroup.mem_bot] at hcos_mem
      have hconj1 : cosets[i]⁻¹ * (g.1 * cosets[i]) = 1 := hcos_mem
      have hg1 : g.1 = 1 := by
        calc g.1 = cosets[i] * (cosets[i]⁻¹ * (g.1 * cosets[i])) * cosets[i]⁻¹ := by group
          _ = cosets[i] * 1 * cosets[i]⁻¹ := by rw [hconj1]
          _ = 1 := by group
      have hg_sub : g = 1 := Subtype.ext hg1
      change φ g = 1
      rw [hg_sub, map_one]
    have hmatch : MatchesTarget (.order B) (genGroup qRegGens) :=
      ⟨hTarg'.1, hTarg'.2.1, hTarg'.2.2.1, hTarg'.2.2.2, hreg⟩
    have hok : (isNonabelianSimpleRegularP B qRegGens).run O = true :=
      (isNonabelianSimpleRegularP_spec O B qRegGens).2 hmatch
    rw [ite_eq_left hok, Prog.run_pure']
    rfl

theorem cost_checkTargetSelfP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (q : ℕ) (qGens : List (Perm (Fin q))) (target : SimpleTarget) (cap : ℕ),
      (checkTargetSelfP q qGens target cap).cost O ≤
        K * (cap + q + target.qDeg + qGens.length + 2) ^ K := by
  obtain ⟨Kf, hKf⟩ := cost_findAltIsoP hO
  obtain ⟨Ko, hKo⟩ := cost_groupOrderP hO
  obtain ⟨Ka, hKa⟩ := cost_allGroupEltsP hO
  obtain ⟨Kr, hKr⟩ := cost_isNonabelianSimpleRegularP hO
  let F : ℕ → ℕ := fun X =>
    Kf * (X + 2) ^ Kf + Ko * (X + 2) ^ Ko + Ka * (X + 2) ^ Ka + Kr * (X + 2) ^ Kr
  have hF : PolyB F :=
    polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_const Kf) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kf))
      (polyB_mul (polyB_const Ko) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ko)))
      (polyB_mul (polyB_const Ka) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ka)))
      (polyB_mul (polyB_const Kr) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kr))
  obtain ⟨K, hK⟩ := hF
  refine ⟨K, fun q qGens target cap => ?_⟩
  set N0 := cap + q + target.qDeg + qGens.length
  set N := N0 + 2
  cases target with
  | alt m =>
    dsimp only [checkTargetSelfP, checkTargetSelfAltP, SimpleTarget.qDeg] at ⊢
    rw [Prog.cost_bind]
    have hc1 : (findAltIsoP q qGens m cap).cost O ≤ Kf * (N0 + 2) ^ Kf :=
      (hKf q qGens m cap).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N0, SimpleTarget.qDeg]; omega) _))
    have hc2 : ((match (findAltIsoP q qGens m cap).run O with
        | none => (pure none : GProg (Option (SimpleQuotCand q (.alt m))))
        | some dg => pure (some ⟨[], dg⟩))).cost O = 0 := by
      cases (findAltIsoP q qGens m cap).run O <;> rfl
    rw [hc2, add_zero]
    have hle : Kf * (N0 + 2) ^ Kf ≤ F N0 := by dsimp only [F]; omega
    exact (hc1.trans hle).trans (hK N0)
  | order B =>
    dsimp only [checkTargetSelfP, checkTargetSelfOrderP, SimpleTarget.qDeg]
    rw [Prog.cost_bind, run_groupOrderP]
    have hc1 : (groupOrderP q qGens).cost O ≤ Ko * (N0 + 2) ^ Ko :=
      (hKo q qGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N0, SimpleTarget.qDeg]; omega) _))
    by_cases hOrd : Nat.card (genGroup qGens) = B ∧ 60 ≤ B ∧ Nat.card (genGroup qGens) ≤ cap
    · rw [dite_eq_left hOrd, Prog.cost_bind]
      have hc2 : (allGroupEltsP q qGens cap).cost O ≤ Ka * (N0 + 2) ^ Ka :=
        (hKa q qGens cap).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N0, SimpleTarget.qDeg]; omega) _))
      by_cases hc : (leftCosetsList [1] ((allGroupEltsP q qGens cap).run O)).length = B
      · rw [dite_eq_left hc, Prog.cost_bind]
        let qRegGens := qGens.map fun g => castFinPerm hc (leftCosetPerm [1] (leftCosetsList [1] ((allGroupEltsP q qGens cap).run O)) g)
        have hc3 : (isNonabelianSimpleRegularP B qRegGens).cost O ≤ Kr * (N0 + 2) ^ Kr :=
          (hKr B qRegGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
            dsimp only [N0, SimpleTarget.qDeg, qRegGens]
            rw [List.length_map]
            omega) _))
        have hc4 : (if (isNonabelianSimpleRegularP B qRegGens).run O = true then
            (pure (some ⟨[], List.zipWith pairPerm qGens qRegGens⟩) : GProg (Option (SimpleQuotCand q (.order B))))
            else pure none).cost O = 0 := by
          split_ifs <;> rfl
        rw [hc4, add_zero]
        have hsum : (groupOrderP q qGens).cost O + ((allGroupEltsP q qGens cap).cost O +
            (isNonabelianSimpleRegularP B qRegGens).cost O) ≤ F N0 := by
          dsimp only [F]
          omega
        exact hsum.trans (hK N0)
      · rw [dite_eq_right hc, Prog.cost_pure', add_zero]
        have hsum : (groupOrderP q qGens).cost O + (allGroupEltsP q qGens cap).cost O ≤ F N0 := by
          dsimp only [F]; omega
        exact hsum.trans (hK N0)
    · rw [dite_eq_right hOrd, Prog.cost_pure', add_zero]
      have hsum : (groupOrderP q qGens).cost O ≤ F N0 := by dsimp only [F]; omega
      exact hsum.trans (hK N0)

end SelfTarget

/-! ## 2. General quotient-map pullback (`pullbackQuotMapP`) -/

section QuotientPullback

/-- Pull back a `SimpleQuotCand q target` across a computable projection
`proj : Perm (Fin d) → Perm (Fin q)` representing a group homomorphism `G →* Perm (Fin q)`
with kernel `C = ⟨cGens⟩`, returning `⟨kerGens, diagGens⟩` on `Fin d`. -/
def pullbackQuotMapP (d q : ℕ) (gGens cGens : List (Perm (Fin d)))
    (proj : Perm (Fin d) → Perm (Fin q)) (target : SimpleTarget)
    (subCand : SimpleQuotCand q target) : GProg (SimpleQuotCand d target) := do
  let t := target.qDeg
  let qGens := gGens.map proj
  let imgs ← siftLeftListP q t subCand.diagGens qGens
  let quotMapDiag := gGens.map fun g => pairPerm (proj g) g
  let lifts ← siftLeftListP q d quotMapDiag subCand.kerGens
  let kerGens ← simsReduceP (cGens ++ lifts)
  let diagGens := List.zipWith pairPerm gGens imgs ++ kerGens.map fun k => pairPerm k 1
  pure ⟨kerGens, diagGens⟩

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.pullbackQuotMapP

private lemma genGroup_map_sndPerm_eq_tail {a b : ℕ}
    (dg : List (Perm (Fin (a + b)))) :
    ∀ kGens : List (Perm (Fin a)),
      genGroup ((dg ++ kGens.map fun k => pairPerm k 1).map (sndPerm a b)) =
        genGroup (dg.map (sndPerm a b)) := by
  intro kGens
  rw [List.map_append, List.map_map]
  have h1 : (kGens.map (sndPerm a b ∘ fun k => pairPerm k (1 : Perm (Fin b)))).Forall
      (fun x => x = 1) := by
    rw [List.forall_iff_forall_mem]
    intro x hx
    rcases List.mem_map.1 hx with ⟨k, _, rfl⟩
    exact sndPerm_pairPerm k 1
  apply le_antisymm
  · rw [genGroup_le_iff]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact mem_genGroup_of_mem hx
    · rcases List.mem_map.1 hx with ⟨k, _, rfl⟩
      simp [sndPerm_pairPerm, (genGroup _).one_mem]
  · rw [genGroup_le_iff]
    intro x hx
    exact mem_genGroup_of_mem (List.mem_append_left _ hx)

private lemma sndPerm_mem_genGroup_map {a b : ℕ} {dg : List (Perm (Fin (a + b)))}
    (hStab : ∀ p ∈ dg, PairStableElt a b p) :
    ∀ w ∈ genGroup dg, sndPerm a b w ∈ genGroup (dg.map (sndPerm a b)) := by
  intro w hw
  unfold genGroup at hw
  induction hw using Subgroup.closure_induction with
  | mem s hs => exact mem_genGroup_of_mem (List.mem_map_of_mem hs)
  | one => rw [sndPerm_one]; exact (genGroup _).one_mem
  | mul s₁ s₂ hs1 hs2 ih1 ih2 =>
    have h1 := pairStableElt_genGroup hStab s₁ hs1
    have h2 := pairStableElt_genGroup hStab s₂ hs2
    rw [sndPerm_mul h1 h2]; exact (genGroup _).mul_mem ih1 ih2
  | inv s hs ih =>
    have h1 := pairStableElt_genGroup hStab s hs
    rw [sndPerm_inv h1]; exact (genGroup _).inv_mem ih

theorem pullbackQuotMapP_spec (O : GOracle) {d q : ℕ} {gGens cGens : List (Perm (Fin d))}
    {proj : Perm (Fin d) → Perm (Fin q)} {target : SimpleTarget}
    {subCand : SimpleQuotCand q target}
    (hC_le : genGroup cGens ≤ genGroup gGens)
    (hHom : ∀ g₁ ∈ genGroup gGens, ∀ g₂ ∈ genGroup gGens, proj (g₁ * g₂) = proj g₁ * proj g₂)
    (hKer : ∀ g ∈ genGroup gGens, proj g = 1 ↔ g ∈ genGroup cGens)
    (hSub : subCand.Valid (gGens.map proj)) :
    let res := (pullbackQuotMapP d q gGens cGens proj target subCand).run O
    res.Valid gGens ∧
    res.diagGens.length ≤ gGens.length + d * d ∧
    (∀ g, g ∈ genGroup res.kerGens ↔ ∃ (_ : g ∈ genGroup gGens), proj g ∈ genGroup subCand.kerGens) := by
  intro res
  set t := target.qDeg
  set qGens := gGens.map proj
  set imgs := (siftLeftListP q t subCand.diagGens qGens).run O
  set quotMapDiag := gGens.map fun g => pairPerm (proj g) g
  set lifts := (siftLeftListP q d quotMapDiag subCand.kerGens).run O
  set kerGens := (simsReduceP (cGens ++ lifts)).run O
  have hres_eq : res = ⟨kerGens, List.zipWith pairPerm gGens imgs ++ kerGens.map fun k => pairPerm k 1⟩ := by
    simp [res, pullbackQuotMapP, Prog.run_bind, run_simsReduceP, imgs, quotMapDiag, lifts, kerGens, t, qGens]
  have hproj1 : proj 1 = 1 := (hKer 1 (genGroup gGens).one_mem).2 (genGroup cGens).one_mem
  have hproj_inv : ∀ g ∈ genGroup gGens, proj g⁻¹ = (proj g)⁻¹ := by
    intro g hg
    have hmul : proj g * proj g⁻¹ = 1 := by
      rw [← hHom g hg g⁻¹ ((genGroup gGens).inv_mem hg), mul_inv_cancel, hproj1]
    exact eq_inv_of_mul_eq_one_right hmul
  have hproj_mem : ∀ g ∈ genGroup gGens, proj g ∈ genGroup qGens := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
    | one => rw [hproj1]; exact (genGroup qGens).one_mem
    | mul x y hx hy ihx ihy =>
      rw [hHom x hx y hy]; exact (genGroup qGens).mul_mem ihx ihy
    | inv x hx ihx =>
      rw [hproj_inv x hx]; exact (genGroup qGens).inv_mem ihx
  have hpre_mem : ∀ u ∈ genGroup qGens, ∃ g ∈ genGroup gGens, proj g = u := by
    intro u hu
    unfold genGroup at hu
    induction hu using Subgroup.closure_induction with
    | mem y hy =>
      rcases List.mem_map.1 hy with ⟨g, hg, rfl⟩
      exact ⟨g, mem_genGroup_of_mem hg, rfl⟩
    | one => exact ⟨1, (genGroup gGens).one_mem, hproj1⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨gx, hgx, rfl⟩ := ihx
      obtain ⟨gy, hgy, rfl⟩ := ihy
      exact ⟨gx * gy, (genGroup gGens).mul_mem hgx hgy, hHom gx hgx gy hgy⟩
    | inv x _ ihx =>
      obtain ⟨gx, hgx, rfl⟩ := ihx
      exact ⟨gx⁻¹, (genGroup gGens).inv_mem hgx, hproj_inv gx hgx⟩
  have hQMD_stab : ∀ p ∈ quotMapDiag, PairStableElt q d p := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨g, _, rfl⟩
    intro i; simp
  have hQMD_struct : ∀ p ∈ genGroup quotMapDiag,
      PairStableElt q d p ∧ ∃ g ∈ genGroup gGens, sndPerm q d p = g ∧ fstPerm q d p = proj g := by
    intro p hp
    unfold genGroup at hp
    induction hp using Subgroup.closure_induction with
    | mem x hx =>
      rcases List.mem_map.1 hx with ⟨g, hg, rfl⟩
      exact ⟨fun i => by simp, g, mem_genGroup_of_mem hg, sndPerm_pairPerm _ _, fstPerm_pairPerm _ _⟩
    | one =>
      exact ⟨pairStableElt_one q d, 1, (genGroup gGens).one_mem, sndPerm_one q d, by rw [fstPerm_one, hproj1]⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨hxst, gx, hgx, hxg, hxproj⟩ := ihx
      obtain ⟨hyst, gy, hgy, hyg, hyproj⟩ := ihy
      refine ⟨pairStableElt_mul hxst hyst, gx * gy, (genGroup gGens).mul_mem hgx hgy, ?_, ?_⟩
      · rw [sndPerm_mul hxst hyst, hxg, hyg]
      · rw [fstPerm_mul hxst hyst, hxproj, hyproj, hHom gx hgx gy hgy]
    | inv x _ ihx =>
      obtain ⟨hxst, gx, hgx, hxg, hxproj⟩ := ihx
      refine ⟨pairStableElt_inv hxst, gx⁻¹, (genGroup gGens).inv_mem hgx, ?_, ?_⟩
      · rw [sndPerm_inv hxst, hxg]
      · rw [fstPerm_inv hxst, hxproj, hproj_inv gx hgx]
  have hSubK_le := hSub.2.1
  have hSubK_norm := hSub.2.2.1
  have hSubD_stab := hSub.2.2.2.1
  have hSubD_fst := hSub.2.2.2.2.1
  have hSubD_graph := hSub.2.2.2.2.2.1
  have hSubD_ker := hSub.2.2.2.2.2.2.1
  have hSubD_cov := hSub.2.2.2.2.2.2.2.1
  have hSubD_match := hSub.2.2.2.2.2.2.2.2
  have hlift_of_mem : ∀ g ∈ genGroup gGens, pairPerm (proj g) g ∈ genGroup quotMapDiag := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
    | one => rw [hproj1, pairPerm_one]; exact (genGroup _).one_mem
    | mul x y hx hy ihx ihy =>
      rw [hHom x hx y hy, pairPerm_mul]
      exact (genGroup _).mul_mem ihx ihy
    | inv x hx ihx =>
      rw [hproj_inv x hx, pairPerm_inv]
      exact (genGroup _).inv_mem ihx
  have hu_lifts : ∀ u ∈ subCand.kerGens, ∃ g : Perm (Fin d), pairPerm u g ∈ genGroup quotMapDiag := by
    intro u hu
    obtain ⟨g, hg, hgu⟩ := hpre_mem u (hSubK_le (mem_genGroup_of_mem hu))
    exact ⟨g, hgu ▸ hlift_of_mem g hg⟩
  have hlifts := siftLeftListP_preimage O quotMapDiag hQMD_stab hu_lifts
  have hsims := simsReduceP_spec O (cGens ++ lifts)
  have hlifts_spec : lifts.length = subCand.kerGens.length ∧
      ∀ i : Fin subCand.kerGens.length,
        lifts[i.1]'(by rw [hlifts.1]; exact i.isLt) ∈ genGroup gGens ∧
        proj (lifts[i.1]'(by rw [hlifts.1]; exact i.isLt)) = subCand.kerGens[i.1] := by
    refine ⟨hlifts.1, fun i => ?_⟩
    have hp := hlifts.2 i
    obtain ⟨_, g, hg, hgsnd, hgfst⟩ := hQMD_struct _ hp
    rw [sndPerm_pairPerm] at hgsnd
    rw [fstPerm_pairPerm] at hgfst
    subst hgsnd
    exact ⟨hg, hgfst.symm⟩
  have hker_char : ∀ g, g ∈ genGroup kerGens ↔
      ∃ (_ : g ∈ genGroup gGens), proj g ∈ genGroup subCand.kerGens := by
    have hker_eq : genGroup kerGens = genGroup (cGens ++ lifts) := by
      simpa [kerGens, run_simsReduceP] using hsims.1
    intro g
    rw [hker_eq]
    constructor
    · intro hg
      unfold genGroup at hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases List.mem_append.1 hx with hx | hx
        · have hxG : x ∈ genGroup gGens := hC_le (mem_genGroup_of_mem hx)
          exact ⟨hxG, by rw [(hKer x hxG).2 (mem_genGroup_of_mem hx)]; exact (genGroup _).one_mem⟩
        · rcases List.mem_iff_getElem.1 hx with ⟨i, hi, rfl⟩
          have hi' : i < subCand.kerGens.length := by omega
          have hl := hlifts_spec.2 ⟨i, hi'⟩
          refine ⟨hl.1, ?_⟩
          rw [hl.2]
          exact mem_genGroup_of_mem (List.getElem_mem _)
      | one => exact ⟨(genGroup gGens).one_mem, by rw [hproj1]; exact (genGroup _).one_mem⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨hxG, hxK⟩ := ihx
        obtain ⟨hyG, hyK⟩ := ihy
        exact ⟨(genGroup gGens).mul_mem hxG hyG, by
          rw [hHom x hxG y hyG]; exact (genGroup _).mul_mem hxK hyK⟩
      | inv x _ ihx =>
        obtain ⟨hxG, hxK⟩ := ihx
        exact ⟨(genGroup gGens).inv_mem hxG, by
          rw [hproj_inv x hxG]; exact (genGroup _).inv_mem hxK⟩
    · rintro ⟨hgG, hgK⟩
      have hsub_lift : ∀ u ∈ genGroup subCand.kerGens, ∃ w ∈ genGroup lifts, w ∈ genGroup gGens ∧ proj w = u := by
        intro u hu
        unfold genGroup at hu
        induction hu using Subgroup.closure_induction with
        | mem z hz =>
          rcases List.mem_iff_getElem.1 hz with ⟨i, hi, rfl⟩
          have hi_l : i < lifts.length := by omega
          exact ⟨lifts[i], mem_genGroup_of_mem (List.getElem_mem hi_l),
            (hlifts_spec.2 ⟨i, hi⟩).1, (hlifts_spec.2 ⟨i, hi⟩).2⟩
        | one => exact ⟨1, (genGroup lifts).one_mem, (genGroup gGens).one_mem, hproj1⟩
        | mul x y _ _ ihx ihy =>
          obtain ⟨wx, hwxL, hwxG, rfl⟩ := ihx
          obtain ⟨wy, hwyL, hwyG, rfl⟩ := ihy
          exact ⟨wx * wy, (genGroup lifts).mul_mem hwxL hwyL,
            (genGroup gGens).mul_mem hwxG hwyG, hHom wx hwxG wy hwyG⟩
        | inv x _ ihx =>
          obtain ⟨wx, hwxL, hwxG, rfl⟩ := ihx
          exact ⟨wx⁻¹, (genGroup lifts).inv_mem hwxL,
            (genGroup gGens).inv_mem hwxG, hproj_inv wx hwxG⟩
      obtain ⟨w, hwL, hwG, hwp⟩ := hsub_lift (proj g) hgK
      have hwg_G : w⁻¹ * g ∈ genGroup gGens := (genGroup gGens).mul_mem ((genGroup gGens).inv_mem hwG) hgG
      have hwg_1 : proj (w⁻¹ * g) = 1 := by
        rw [hHom w⁻¹ ((genGroup gGens).inv_mem hwG) g hgG, hproj_inv w hwG, hwp, inv_mul_cancel]
      have hwg_C : w⁻¹ * g ∈ genGroup cGens := (hKer _ hwg_G).1 hwg_1
      have hw_mem : w ∈ genGroup (cGens ++ lifts) := by
        have hle : genGroup lifts ≤ genGroup (cGens ++ lifts) := by
          rw [genGroup_le_iff]; intro z hz; exact mem_genGroup_of_mem (List.mem_append_right _ hz)
        exact hle hwL
      have hwg_mem : w⁻¹ * g ∈ genGroup (cGens ++ lifts) := by
        have hle : genGroup cGens ≤ genGroup (cGens ++ lifts) := by
          rw [genGroup_le_iff]; intro z hz; exact mem_genGroup_of_mem (List.mem_append_left _ hz)
        exact hle hwg_C
      have hg_eq : g = w * (w⁻¹ * g) := by group
      rw [hg_eq]
      exact (genGroup _).mul_mem hw_mem hwg_mem
  have himgs_req : ∀ u ∈ qGens, ∃ q' : Perm (Fin t), pairPerm u q' ∈ genGroup subCand.diagGens := by
    intro u hu
    obtain ⟨q', hq', _⟩ := hSubD_cov u (mem_genGroup_of_mem hu)
    exact ⟨q', hq'⟩
  have himgs := siftLeftListP_spec O subCand.diagGens hSubD_stab hSubD_graph himgs_req
  have himgs_len : imgs.length = gGens.length := by
    simpa [qGens] using himgs.1
  have hker_len : kerGens.length ≤ d * d := by simpa [kerGens, run_simsReduceP] using hsims.2
  have hSubK_diag : ∀ u ∈ genGroup subCand.kerGens, pairPerm u 1 ∈ genGroup subCand.diagGens := by
    intro u hu
    unfold genGroup at hu
    induction hu using Subgroup.closure_induction with
    | mem x hx => exact hSubD_ker x hx
    | one => rw [pairPerm_one]; exact (genGroup _).one_mem
    | mul x y _ _ ihx ihy => rw [← mul_one (1 : Perm (Fin t)), pairPerm_mul]; exact (genGroup _).mul_mem ihx ihy
    | inv x _ ihx => rw [← inv_one (G := Perm (Fin t)), pairPerm_inv]; exact (genGroup _).inv_mem ihx
  have hdiag_proj : ∀ p ∈ genGroup res.diagGens,
      PairStableElt d t p ∧ fstPerm d t p ∈ genGroup gGens ∧
        pairPerm (proj (fstPerm d t p)) (sndPerm d t p) ∈ genGroup subCand.diagGens := by
    intro p hp
    rw [hres_eq] at hp
    dsimp only at hp
    unfold genGroup at hp
    induction hp using Subgroup.closure_induction with
    | mem x hx =>
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_iff_getElem.1 hx with ⟨i, hi, rfl⟩
        have hi_g : i < gGens.length := by
          have : i < min gGens.length imgs.length := by simpa using hi
          omega
        have hi_q : i < qGens.length := by simpa [qGens] using hi_g
        rw [List.getElem_zipWith]
        refine ⟨fun k => by simp, ?_, ?_⟩
        · rw [fstPerm_pairPerm]; exact mem_genGroup_of_mem (List.getElem_mem _)
        · rw [fstPerm_pairPerm, sndPerm_pairPerm]
          have hpair := himgs.2 ⟨i, hi_q⟩
          simpa [qGens] using hpair
      · rcases List.mem_map.1 hx with ⟨k, hk, rfl⟩
        have hkG := (hker_char k).1 (mem_genGroup_of_mem hk)
        refine ⟨fun i => by simp, ?_, ?_⟩
        · rw [fstPerm_pairPerm]; exact hkG.1
        · rw [fstPerm_pairPerm, sndPerm_pairPerm]; exact hSubK_diag _ hkG.2
    | one =>
      refine ⟨pairStableElt_one d t, ?_, ?_⟩
      · rw [fstPerm_one]; exact (genGroup gGens).one_mem
      · rw [fstPerm_one, sndPerm_one, hproj1, pairPerm_one]; exact (genGroup _).one_mem
    | mul x y _ _ ihx ihy =>
      obtain ⟨hxst, hxG, hxD⟩ := ihx
      obtain ⟨hyst, hyG, hyD⟩ := ihy
      refine ⟨pairStableElt_mul hxst hyst, ?_, ?_⟩
      · rw [fstPerm_mul hxst hyst]; exact (genGroup gGens).mul_mem hxG hyG
      · rw [fstPerm_mul hxst hyst, sndPerm_mul hxst hyst, hHom _ hxG _ hyG, pairPerm_mul]
        exact (genGroup _).mul_mem hxD hyD
    | inv x _ ihx =>
      obtain ⟨hxst, hxG, hxD⟩ := ihx
      refine ⟨pairStableElt_inv hxst, ?_, ?_⟩
      · rw [fstPerm_inv hxst]; exact (genGroup gGens).inv_mem hxG
      · rw [fstPerm_inv hxst, sndPerm_inv hxst, hproj_inv _ hxG, pairPerm_inv]
        exact (genGroup _).inv_mem hxD
  have hfst_map : (List.zipWith pairPerm gGens imgs ++ kerGens.map fun k => pairPerm k 1).map (fstPerm d t) =
      gGens ++ kerGens := by
    rw [List.map_append, fstPerm_zipWith_pairPerm gGens imgs himgs_len, List.map_map]
    congr 1
    induction kerGens with
    | nil => rfl
    | cons k ks ih => simp [fstPerm_pairPerm, ih]
  have hfst_gen : genGroup (res.diagGens.map (fstPerm d t)) = genGroup gGens := by
    rw [hres_eq]
    dsimp only
    rw [hfst_map]
    apply le_antisymm
    · rw [genGroup_le_iff]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact mem_genGroup_of_mem hg
      · exact ((hker_char g).1 (mem_genGroup_of_mem hg)).1
    · rw [genGroup_le_iff]
      intro g hg
      exact mem_genGroup_of_mem (List.mem_append_left _ hg)
  have hcov_res : ∀ g ∈ genGroup gGens, ∃ q' : Perm (Fin t),
      pairPerm g q' ∈ genGroup res.diagGens ∧ (q' = 1 ↔ g ∈ genGroup res.kerGens) := by
    intro g hg
    have hcov_g : ∃ p ∈ genGroup res.diagGens, fstPerm d t p = g := by
      rw [← hfst_gen] at hg
      unfold genGroup at hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
        exact ⟨p, mem_genGroup_of_mem hp, rfl⟩
      | one => exact ⟨1, (genGroup _).one_mem, fstPerm_one d t⟩
      | mul x y _ _ ihx ihy =>
        obtain ⟨px, hpx, rfl⟩ := ihx
        obtain ⟨py, hpy, rfl⟩ := ihy
        exact ⟨px * py, (genGroup _).mul_mem hpx hpy, fstPerm_mul (hdiag_proj px hpx).1 (hdiag_proj py hpy).1⟩
      | inv x _ ihx =>
        obtain ⟨px, hpx, rfl⟩ := ihx
        exact ⟨px⁻¹, (genGroup _).inv_mem hpx, fstPerm_inv (hdiag_proj px hpx).1⟩
    obtain ⟨p, hpD, hpf⟩ := hcov_g
    have hst := (hdiag_proj p hpD).1
    have hpair_mem : pairPerm g (sndPerm d t p) ∈ genGroup res.diagGens := by
      rwa [← hpf, pairPerm_fst_snd_eq hst]
    have hsub_mem : pairPerm (proj g) (sndPerm d t p) ∈ genGroup subCand.diagGens := by
      have hp' := (hdiag_proj p hpD).2.2
      rwa [hpf] at hp'
    refine ⟨sndPerm d t p, hpair_mem, ?_⟩
    obtain ⟨q', hq'D, hq'1⟩ := hSubD_cov (proj g) (hproj_mem g hg)
    have hq_eq : sndPerm d t p = q' := by
      have hdiv : pairPerm (proj g) (sndPerm d t p) * (pairPerm (proj g) q')⁻¹ ∈ genGroup subCand.diagGens :=
        (genGroup _).mul_mem hsub_mem ((genGroup _).inv_mem hq'D)
      rw [← pairPerm_inv, ← pairPerm_mul, mul_inv_cancel] at hdiv
      have hs1 := hSubD_graph _ hdiv (fstPerm_pairPerm _ _)
      rw [sndPerm_pairPerm] at hs1
      exact eq_of_mul_inv_eq_one hs1
    rw [hq_eq, hq'1]
    constructor
    · intro hk; rw [hres_eq]; exact (hker_char g).2 ⟨hg, hk⟩
    · intro hgR; rw [hres_eq] at hgR; exact ((hker_char g).1 hgR).2
  have hsnd_eq : genGroup (res.diagGens.map (sndPerm d t)) =
      genGroup (subCand.diagGens.map (sndPerm q t)) := by
    apply le_antisymm
    · rw [genGroup_le_iff]
      intro y hy
      rcases List.mem_map.1 hy with ⟨p, hp, rfl⟩
      have hpD : p ∈ genGroup res.diagGens := mem_genGroup_of_mem hp
      have hsub_mem := (hdiag_proj p hpD).2.2
      have hw := sndPerm_mem_genGroup_map hSubD_stab _ hsub_mem
      rwa [sndPerm_pairPerm] at hw
    · rw [genGroup_le_iff]
      intro y hy
      rcases List.mem_map.1 hy with ⟨s, hs, rfl⟩
      have hsf_mem : fstPerm q t s ∈ genGroup qGens := by
        rw [← hSubD_fst]
        exact mem_genGroup_of_mem (List.mem_map_of_mem hs)
      obtain ⟨g, hgG, hpg⟩ := hpre_mem (fstPerm q t s) hsf_mem
      obtain ⟨q', hq'D, _⟩ := hcov_res g hgG
      have hres_stab : ∀ p ∈ res.diagGens, PairStableElt d t p := fun p hp =>
        (hdiag_proj p (mem_genGroup_of_mem hp)).1
      have hq'_in : q' ∈ genGroup (res.diagGens.map (sndPerm d t)) := by
        have hw := sndPerm_mem_genGroup_map hres_stab (pairPerm g q') hq'D
        rwa [sndPerm_pairPerm] at hw
      have hsub_q' : pairPerm (proj g) q' ∈ genGroup subCand.diagGens := by
        have hp := (hdiag_proj (pairPerm g q') hq'D).2.2
        rwa [fstPerm_pairPerm, sndPerm_pairPerm] at hp
      rw [hpg] at hsub_q'
      have hs_eq : pairPerm (fstPerm q t s) (sndPerm q t s) = s :=
        pairPerm_fst_snd_eq (hSubD_stab s hs)
      have hs_mem : pairPerm (fstPerm q t s) (sndPerm q t s) ∈ genGroup subCand.diagGens := by
        rw [hs_eq]; exact mem_genGroup_of_mem hs
      have hdiv : pairPerm (fstPerm q t s) q' * (pairPerm (fstPerm q t s) (sndPerm q t s))⁻¹ ∈
          genGroup subCand.diagGens := (genGroup _).mul_mem hsub_q' ((genGroup _).inv_mem hs_mem)
      rw [← pairPerm_inv, ← pairPerm_mul, mul_inv_cancel] at hdiv
      have hs1 := hSubD_graph _ hdiv (fstPerm_pairPerm _ _)
      rw [sndPerm_pairPerm] at hs1
      have hqq : sndPerm q t s = q' := (eq_of_mul_inv_eq_one hs1).symm
      rwa [hqq]
  have hdiag_len : res.diagGens.length ≤ gGens.length + d * d := by
    rw [hres_eq]
    dsimp only
    rw [List.length_append, List.length_zipWith, List.length_map, himgs_len, Nat.min_self]
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, hfst_gen, ?_, ?_, hcov_res, ?_⟩, hdiag_len, ?_⟩
  · rw [hres_eq]; exact hker_len
  · intro k hk
    rw [hres_eq] at hk
    exact ((hker_char k).1 hk).1
  · intro g hg k hk
    rw [hres_eq] at hk ⊢
    obtain ⟨hkG, hkK⟩ := (hker_char k).1 hk
    refine (hker_char (g * k * g⁻¹)).2 ⟨(genGroup gGens).mul_mem ((genGroup gGens).mul_mem hg hkG) ((genGroup gGens).inv_mem hg), ?_⟩
    rw [hHom (g * k) ((genGroup gGens).mul_mem hg hkG) g⁻¹ ((genGroup gGens).inv_mem hg),
      hHom g hg k hkG, hproj_inv g hg]
    exact hSubK_norm (proj g) (hproj_mem g hg) (proj k) hkK
  · intro p hp
    exact (hdiag_proj p (mem_genGroup_of_mem hp)).1
  · intro p hp hfst1
    have hp_sub := (hdiag_proj p hp).2.2
    rw [hfst1, hproj1] at hp_sub
    have h1 := hSubD_graph _ hp_sub (fstPerm_pairPerm _ _)
    rwa [sndPerm_pairPerm] at h1
  · intro k hk
    rw [hres_eq] at hk ⊢
    dsimp only
    exact mem_genGroup_of_mem (List.mem_append_right _ (List.mem_map_of_mem hk))
  · rw [hsnd_eq]
    exact hSubD_match
  · intro g
    rw [hres_eq]
    exact hker_char g

private lemma siftLeftListP_length (O : GOracle) {a b : ℕ}
    (diagGens : List (Perm (Fin (a + b)))) (uList : List (Perm (Fin a))) :
    ((siftLeftListP a b diagGens uList).run O).length = uList.length := by
  simp [siftLeftListP, Prog.run_bind, run_stabChainP, Prog.run_mapM]

theorem cost_pullbackQuotMapP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (d q : ℕ) (gGens cGens : List (Perm (Fin d)))
      (proj : Perm (Fin d) → Perm (Fin q)) (target : SimpleTarget)
      (subCand : SimpleQuotCand q target),
      (pullbackQuotMapP d q gGens cGens proj target subCand).cost O ≤
        K * (d + q + target.qDeg + gGens.length + cGens.length +
          subCand.kerGens.length + subCand.diagGens.length + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := cost_siftLeftListP hO
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  let F : ℕ → ℕ := fun X => Kl * (X + 2) ^ Kl + Kl * (X + 2) ^ Kl + Ks * (X + 2) ^ Ks
  have hF : PolyB F :=
    polyB_add (polyB_add
      (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kl))
      (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kl)))
      (polyB_mul (polyB_const Ks) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ks))
  obtain ⟨K, hK⟩ := hF
  refine ⟨K, fun d q gGens cGens proj target subCand => ?_⟩
  set N0 := d + q + target.qDeg + gGens.length + cGens.length +
    subCand.kerGens.length + subCand.diagGens.length
  set N := N0 + 2
  dsimp only [pullbackQuotMapP]
  rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
  have h1 : (siftLeftListP q target.qDeg subCand.diagGens (gGens.map proj)).cost O ≤ Kl * (N0 + 2) ^ Kl :=
    (hKl q target.qDeg subCand.diagGens (gGens.map proj)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        dsimp only [N0]; rw [List.length_map]; omega) _))
  have h2 : (siftLeftListP q d (gGens.map fun g => pairPerm (proj g) g) subCand.kerGens).cost O ≤
      Kl * (N0 + 2) ^ Kl :=
    (hKl q d _ subCand.kerGens).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        dsimp only [N0]; rw [List.length_map]; omega) _))
  have h3 : (simsReduceP (cGens ++
      (siftLeftListP q d (gGens.map fun g => pairPerm (proj g) g) subCand.kerGens).run O)).cost O ≤
      Ks * (N0 + 2) ^ Ks :=
    (hKs d _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        dsimp only [N0]
        rw [List.length_append, siftLeftListP_length]
        omega) _))
  have hsum : (siftLeftListP q target.qDeg subCand.diagGens (gGens.map proj)).cost O +
      ((siftLeftListP q d (gGens.map fun g => pairPerm (proj g) g) subCand.kerGens).cost O +
        (simsReduceP (cGens ++
          (siftLeftListP q d (gGens.map fun g => pairPerm (proj g) g) subCand.kerGens).run O)).cost O) ≤
      F N0 := by
    dsimp only [F]
    omega
  exact hsum.trans (hK N0)

end QuotientPullback

end GaloisGroups.E2E.Primitive.SimpleQuotients
