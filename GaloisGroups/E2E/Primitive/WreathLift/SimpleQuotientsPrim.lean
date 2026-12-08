import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBase
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsPullback
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsSmall

/-!
# Primitive Nonabelian Simple Quotients (`Full_B_Algorithm.md` Lemma 2.1(1)-(2))

Implements `primitiveSimpleQuotientsP q gGens target` for a primitive permutation group
`G = ⟨gGens⟩ ≤ Perm (Fin q)`:
1. For `q < 5`: returns `[]` (`|G| ≤ 24 < 60`).
2. For giant groups (`q! ≤ 2 * |G|`, equivalently `A_q ≤ G`):
   - Only `M = ⊥` and `G = A_q` can yield a nonabelian simple quotient `G / M`.
   - When `2 * |G| = q!`, `giantSimpleQuotientsP` handles `.alt m` (`m = q` directly via
     `castFinPerm`, avoiding any `q!` search) and `.order B` (`2 * B = q!` via `checkTargetSelfP`).
3. For non-giant primitive groups (`2 * |G| < q!`): Praeger–Saxl (`hlit.praegerSaxl`) ensures
   `|G| < 4 ^ q` (`4 ^ q < 2 ^ (2 * q + 1)`), so `smallGroupSimpleQuotientsP q gGens target (4 ^ q) (2 * q + 1)`
   enumerates all matching quotients with `2 * res.length ≤ q` in `2^{O(q)} poly(target.qDeg + |gGens|)`
   cost.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Giant-group quotient solver (`giantSimpleQuotientsP`) -/

section GiantQuotients

/-- Explicit diagonal candidate for `G = A_q` with `target = .alt m` (`q = m`, `M = ⊥`). -/
def giantAltCand {q m : ℕ} (hqm : q = m) (gGens : List (Perm (Fin q))) :
    SimpleQuotCand q (.alt m) where
  kerGens := []
  diagGens := gGens.map fun g => pairPerm g (castFinPerm hqm g)

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.giantAltCand

private lemma genGroup_nil_eq_bot {d : ℕ} : genGroup ([] : List (Perm (Fin d))) = ⊥ := by
  rw [eq_bot_iff, genGroup_le_iff]
  intro _ h
  cases h

theorem giantAltCand_valid {q m : ℕ} (hm : 5 ≤ m) (hqm : q = m)
    {gGens : List (Perm (Fin q))} (hAlt : genGroup gGens = alternatingGroup (Fin q)) :
    (giantAltCand hqm gGens).Valid gGens := by
  subst hqm
  have hcast : ∀ g : Perm (Fin q), castFinPerm (rfl : q = q) g = g := fun g => by
    ext i; simp [castFinPerm]
  have hdiag_mem : ∀ p ∈ genGroup (giantAltCand rfl gGens).diagGens,
      ∃ g ∈ genGroup gGens, p = pairPerm g g := by
    intro p hp
    unfold genGroup at hp
    induction hp using Subgroup.closure_induction with
    | mem x hx =>
      simp only [giantAltCand, List.mem_map] at hx
      rcases hx with ⟨g, hg, rfl⟩
      rw [hcast g]
      exact ⟨g, mem_genGroup_of_mem hg, rfl⟩
    | one => exact ⟨1, (genGroup gGens).one_mem, (pairPerm_one q q).symm⟩
    | mul a b _ _ iha ihb =>
      rcases iha with ⟨ga, hga, rfl⟩
      rcases ihb with ⟨gb, hgb, rfl⟩
      exact ⟨ga * gb, (genGroup gGens).mul_mem hga hgb, (pairPerm_mul ga gb ga gb).symm⟩
    | inv a _ iha =>
      rcases iha with ⟨ga, hga, rfl⟩
      exact ⟨ga⁻¹, (genGroup gGens).inv_mem hga, (pairPerm_inv ga ga).symm⟩
  have hmem_diag : ∀ g ∈ genGroup gGens, pairPerm g g ∈ genGroup (giantAltCand rfl gGens).diagGens := by
    intro g hg
    unfold genGroup at hg ⊢
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      refine Subgroup.subset_closure ?_
      simp only [giantAltCand, List.mem_map]
      exact ⟨x, hx, by rw [hcast x]⟩
    | one => rw [pairPerm_one]; exact Subgroup.one_mem _
    | mul a b _ _ iha ihb => rw [pairPerm_mul]; exact Subgroup.mul_mem _ iha ihb
    | inv a _ iha => rw [pairPerm_inv]; exact Subgroup.inv_mem _ iha
  refine ⟨by simp [giantAltCand], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [giantAltCand]
    rw [genGroup_nil_eq_bot]
    exact bot_le
  · intro g _ k hk
    dsimp only [giantAltCand] at hk
    rw [genGroup_nil_eq_bot, Subgroup.mem_bot] at hk
    subst hk
    dsimp only [giantAltCand]
    simp [genGroup_nil_eq_bot]
  · intro p hp i
    simp only [giantAltCand, List.mem_map] at hp
    rcases hp with ⟨g, _, rfl⟩
    simp [(g i).isLt]
  · simp only [giantAltCand, List.map_map]
    congr 1
    calc gGens.map (fstPerm q (SimpleTarget.alt q).qDeg ∘ fun g => pairPerm g (castFinPerm rfl g))
        = gGens.map id := List.map_congr_left fun g _ => by
          change fstPerm q q (pairPerm g (castFinPerm rfl g)) = g
          exact fstPerm_pairPerm g (castFinPerm rfl g)
      _ = gGens := List.map_id _
  · intro p hp hfst
    rcases hdiag_mem p hp with ⟨g, _, rfl⟩
    rw [fstPerm_pairPerm] at hfst
    subst hfst
    exact sndPerm_pairPerm 1 1
  · intro k hk; cases hk
  · intro g hg
    refine ⟨g, hmem_diag g hg, ?_⟩
    dsimp only [giantAltCand]
    rw [genGroup_nil_eq_bot, Subgroup.mem_bot]
  · refine ⟨hm, ?_⟩
    simp only [giantAltCand, List.map_map]
    have hmap : (gGens.map (sndPerm q q ∘ fun g => pairPerm g (castFinPerm rfl g))) = gGens := by
      calc (gGens.map (sndPerm q q ∘ fun g => pairPerm g (castFinPerm rfl g)))
          = gGens.map id := List.map_congr_left fun g _ => by
            change sndPerm q q (pairPerm g (castFinPerm rfl g)) = g
            rw [hcast g, sndPerm_pairPerm]
        _ = gGens := List.map_id _
    rw [hmap, hAlt]

/-- Giant-group simple-quotient enumeration for `G = A_q` (`5 ≤ q`, `2 * |G| = q!`). -/
def giantSimpleQuotientsP (q : ℕ) (gGens : List (Perm (Fin q))) :
    (target : SimpleTarget) → GProg (List (SimpleQuotCand q target))
  | .alt m =>
    if _h5 : 5 ≤ q then
      if hqm : q = m then pure [giantAltCand hqm gGens] else pure []
    else pure []
  | .order B =>
    if _h : 5 ≤ q ∧ 60 ≤ B ∧ 2 * B = q.factorial then do
      let opt ← checkTargetSelfP q gGens (.order B) B
      pure (match opt with | some c => [c] | none => [])
    else pure []

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.giantSimpleQuotientsP

private lemma factorial_inj_ge_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : a.factorial = b.factorial) : a = b := by
  have halt : ∀ x y : ℕ, 2 ≤ x → x < y → x.factorial < y.factorial := by
    intro x y hx hxy
    have hle : (x + 1).factorial ≤ y.factorial := Nat.factorial_le hxy
    rw [Nat.factorial_succ] at hle
    have hpos : 0 < x.factorial := Nat.factorial_pos x
    have hlt : 1 * x.factorial < (x + 1) * x.factorial :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    rw [one_mul] at hlt
    exact hlt.trans_le hle
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (ne_of_lt (halt a b ha hab))
  · rfl
  · exact absurd h.symm (ne_of_lt (halt b a hb hba))

private lemma alt_centralizer_eq_bot {q : ℕ} (hq : 5 ≤ q) (m : Perm (Fin q))
    (hm : ∀ a ∈ alternatingGroup (Fin q), m * a = a * m) : m = 1 := by
  ext x
  simp only [Perm.one_apply]
  by_contra hne
  let S : Finset (Fin q) := Finset.univ.filter fun y => y ≠ x ∧ y ≠ m x
  have hS_card : 3 ≤ S.card := by
    have hsub : Finset.univ ⊆ S ∪ {x, m x} := by
      intro z _
      by_cases h1 : z = x
      · subst h1; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · by_cases h2 : z = m x
        · subst h2; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
    have hle := Finset.card_le_card hsub
    have hu := Finset.card_union_le S {x, m x}
    have h2 : ({x, m x} : Finset (Fin q)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨y, hyS⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have hS'_card : 2 ≤ (S.erase y).card := by
    rw [Finset.card_erase_of_mem hyS]
    omega
  obtain ⟨z, hzS'⟩ := Finset.card_pos.1 (by omega : 0 < (S.erase y).card)
  have hyz : y ≠ z := (Finset.mem_erase.1 hzS').1.symm
  have hzS : z ∈ S := (Finset.mem_erase.1 hzS').2
  obtain ⟨_, hyx, hymx⟩ := Finset.mem_filter.1 hyS
  obtain ⟨_, hzx, hzmx⟩ := Finset.mem_filter.1 hzS
  let c : Perm (Fin q) := Equiv.swap x y * Equiv.swap x z
  have hc_alt : c ∈ alternatingGroup (Fin q) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap hyx.symm, Equiv.Perm.sign_swap hzx.symm]
    norm_num
  have hcomm := congrArg (fun p : Perm (Fin q) => p x) (hm c hc_alt)
  have hne' : m x ≠ x := fun h => hne (congrArg Fin.val h)
  have hc_x : c x = z := by
    simp only [c, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_def,
      hzx, hyz.symm, ite_false]
  have hc_mx : c (m x) = m x := by
    simp only [c, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      hne', hzmx.symm, hymx.symm, ite_false]
  change m (c x) = c (m x) at hcomm
  rw [hc_x, hc_mx] at hcomm
  exact hzx (m.injective hcomm)

private lemma giant_quotient_eq_bot_and_alt {q : ℕ} (hq : 5 ≤ q)
    {G : Subgroup (Perm (Fin q))} (hGiant : IsGiant G)
    (target : SimpleTarget) (M : Subgroup (Perm (Fin q))) [(M.subgroupOf G).Normal]
    (hMG : M ≤ G) (hTarg : IsSimpleNonabelianTarget target (G ⧸ M.subgroupOf G)) :
    M = ⊥ ∧ G = alternatingGroup (Fin q) := by
  have hQ60 : 60 ≤ Nat.card (G ⧸ M.subgroupOf G) := isSimpleNonabelianTarget_card_ge_60 target hTarg
  have hA_simp : IsSimpleGroup (alternatingGroup (Fin q)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
  have hMnorm : ∀ g ∈ G, ∀ m ∈ M, g * m * g⁻¹ ∈ M := fun g hg m hm =>
    ‹(M.subgroupOf G).Normal›.conj_mem ⟨m, hMG hm⟩ hm ⟨g, hg⟩
  have hA_card : 2 * Nat.card (alternatingGroup (Fin q)) = q.factorial :=
    two_mul_card_alternatingGroup_fin (by omega)
  have hA60 : 60 ≤ Nat.card (alternatingGroup (Fin q)) := by
    have h120 : 120 ≤ q.factorial := by
      have h5 : Nat.factorial 5 = 120 := by decide
      rw [← h5]; exact Nat.factorial_le hq
    omega
  have hG_card : Nat.card G ≤ q.factorial := by
    calc Nat.card G ≤ Nat.card (⊤ : Subgroup (Perm (Fin q))) := Subgroup.card_le_of_le le_top
      _ = Nat.card (Perm (Fin q)) := Subgroup.card_top
      _ = q.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hA_sub_norm : ((alternatingGroup (Fin q)).subgroupOf G).Normal := by
    refine ⟨fun ⟨a, _⟩ ha ⟨g, _⟩ => ?_⟩
    have ha' : Equiv.Perm.sign a = 1 := Equiv.Perm.mem_alternatingGroup.1 (Subgroup.mem_subgroupOf.1 ha)
    change g * a * g⁻¹ ∈ alternatingGroup (Fin q)
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, ha', mul_one, mul_inv_cancel]
  have hA_sub_card : Nat.card ((alternatingGroup (Fin q)).subgroupOf G) =
      Nat.card (alternatingGroup (Fin q)) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hGiant y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let K : Subgroup (alternatingGroup (Fin q)) := M.subgroupOf (alternatingGroup (Fin q))
  have hK_norm : K.Normal := by
    refine ⟨fun ⟨m, _⟩ hmM ⟨a, haA⟩ => ?_⟩
    exact hMnorm a (hGiant haA) m hmM
  have hinf : M ⊓ alternatingGroup (Fin q) = ⊥ := by
    rcases hA_simp.eq_bot_or_eq_top_of_normal K with hbot | htop
    · rw [eq_bot_iff]
      intro x ⟨hxM, hxA⟩
      have hxK : (⟨x, hxA⟩ : alternatingGroup (Fin q)) ∈ (⊥ : Subgroup (alternatingGroup (Fin q))) :=
        hbot ▸ (hxM : (⟨x, hxA⟩ : alternatingGroup (Fin q)) ∈ K)
      rw [Subgroup.mem_bot] at hxK
      exact Subgroup.mem_bot.2 (congrArg Subtype.val hxK)
    · exfalso
      have hAM : alternatingGroup (Fin q) ≤ M := fun a ha =>
        (htop ▸ Subgroup.mem_top (⟨a, ha⟩ : alternatingGroup (Fin q)) :
          (⟨a, ha⟩ : alternatingGroup (Fin q)) ∈ K)
      have hcardA_le_M : Nat.card (alternatingGroup (Fin q)) ≤ Nat.card M :=
        Subgroup.card_le_of_le hAM
      have hM_eq : Nat.card (M.subgroupOf G) = Nat.card M :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, hMG y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf G)
      rw [hM_eq] at hlag
      nlinarith
  have hM_bot : M = ⊥ := by
    rw [eq_bot_iff]
    intro m hmM
    rw [Subgroup.mem_bot]
    refine alt_centralizer_eq_bot hq m fun a haA => ?_
    have hcomm : m * a * m⁻¹ * a⁻¹ ∈ M ⊓ alternatingGroup (Fin q) := by
      refine ⟨?_, ?_⟩
      · have h1 : a * m⁻¹ * a⁻¹ ∈ M := hMnorm a (hGiant haA) m⁻¹ (M.inv_mem hmM)
        have heq : m * a * m⁻¹ * a⁻¹ = m * (a * m⁻¹ * a⁻¹) := by group
        rw [heq]; exact M.mul_mem hmM h1
      · have h1 : m * a * m⁻¹ ∈ alternatingGroup (Fin q) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
            Equiv.Perm.mem_alternatingGroup.1 haA, mul_one, mul_inv_cancel]
        exact (alternatingGroup (Fin q)).mul_mem h1 ((alternatingGroup (Fin q)).inv_mem haA)
    rw [hinf, Subgroup.mem_bot] at hcomm
    calc m * a = (m * a * m⁻¹ * a⁻¹) * (a * m) := by group
      _ = 1 * (a * m) := by rw [hcomm]
      _ = a * m := one_mul _
  have hG_alt : G = alternatingGroup (Fin q) := by
    have hMsub_bot : M.subgroupOf G = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨x, _⟩ hx
      rw [Subgroup.mem_subgroupOf, hM_bot, Subgroup.mem_bot] at hx
      exact Subgroup.mem_bot.2 (Subtype.ext hx)
    have ebot : (G ⧸ M.subgroupOf G) ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq hMsub_bot).trans QuotientGroup.quotientBot
    have hTargG := isSimpleNonabelianTarget_of_mulEquiv ebot.symm target hTarg
    obtain ⟨hG_simp, _⟩ := isSimpleNonabelianTarget_simple_and_perf target hTargG
    rcases hG_simp.eq_bot_or_eq_top_of_normal ((alternatingGroup (Fin q)).subgroupOf G) with hbot | htop
    · exfalso
      have h1 : Nat.card ((alternatingGroup (Fin q)).subgroupOf G) = 1 := by
        rw [hbot, Subgroup.card_bot]
      omega
    · refine le_antisymm ?_ hGiant
      intro g hg
      have htop_mem : (⟨g, hg⟩ : G) ∈ (alternatingGroup (Fin q)).subgroupOf G :=
        htop ▸ Subgroup.mem_top _
      exact htop_mem
  exact ⟨hM_bot, hG_alt⟩

end GiantQuotients

/-! ## 2. Primitive simple-quotient solver (`primitiveSimpleQuotientsP`) -/

section PrimitiveSolver

/-- Enumerate all nonabelian simple quotients matching `target` for a primitive permutation
group `G = ⟨gGens⟩ ≤ Perm (Fin q)`: handles small degrees (`q < 5`), giants (`A_q = G`), and
non-giants (`|G| < 4 ^ q` via Praeger–Saxl and `smallGroupSimpleQuotientsP`). -/
def primitiveSimpleQuotientsP (q : ℕ) (gGens : List (Perm (Fin q)))
    (target : SimpleTarget) : GProg (List (SimpleQuotCand q target)) := do
  if _hq : q < 5 then
    pure []
  else
    let ord ← groupOrderP q gGens
    if _hg : q.factorial ≤ 2 * ord then
      if _heq : 2 * ord = q.factorial then
        giantSimpleQuotientsP q gGens target
      else
        pure []
    else if _hcap : ord ≤ 4 ^ q then
      smallGroupSimpleQuotientsP q gGens target (4 ^ q) (2 * q + 1)
    else
      pure []

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.primitiveSimpleQuotientsP

private lemma giantSimpleQuotientsP_sound_and_len (O : GOracle) {q : ℕ}
    (hq : 5 ≤ q) {gGens : List (Perm (Fin q))}
    (hAlt : genGroup gGens = alternatingGroup (Fin q)) (target : SimpleTarget) :
    let res := (giantSimpleQuotientsP q gGens target).run O
    (∀ cand ∈ res, cand.Valid gGens) ∧ res.length ≤ q / 2 := by
  cases target with
  | alt m =>
    dsimp only [giantSimpleQuotientsP]
    rw [dite_eq_left hq]
    by_cases hqm : q = m
    · rw [dite_eq_left hqm, Prog.run_pure']
      refine ⟨fun cand hc => ?_, by simp; omega⟩
      simp only [List.mem_singleton] at hc
      subst hc
      exact giantAltCand_valid (by omega) hqm hAlt
    · rw [dite_eq_right hqm, Prog.run_pure']
      simp
  | order B =>
    dsimp only [giantSimpleQuotientsP]
    by_cases hcond : 5 ≤ q ∧ 60 ≤ B ∧ 2 * B = q.factorial
    · rw [dite_eq_left hcond, Prog.run_bind, Prog.run_pure']
      cases hopt : (checkTargetSelfP q gGens (.order B) B).run O with
      | none => simp
      | some c =>
        simp only [List.mem_singleton, List.length_singleton]
        refine ⟨fun cand hc => ?_, by omega⟩
        subst hc
        exact (checkTargetSelfP_sound O hopt).1
    · rw [dite_eq_right hcond, Prog.run_pure']
      simp

theorem primitiveSimpleQuotientsP_sound_and_count (O : GOracle) (q : ℕ)
    (gGens : List (Perm (Fin q))) (target : SimpleTarget) :
    let res := (primitiveSimpleQuotientsP q gGens target).run O
    (∀ cand ∈ res, cand.Valid gGens) ∧ res.length ≤ q / 2 := by
  dsimp only [primitiveSimpleQuotientsP]
  by_cases hq : q < 5
  · rw [dite_eq_left hq, Prog.run_pure']
    simp
  · rw [dite_eq_right hq, Prog.run_bind, run_groupOrderP]
    have hq5 : 5 ≤ q := by omega
    by_cases hg : q.factorial ≤ 2 * Nat.card (genGroup gGens)
    · rw [dite_eq_left hg]
      by_cases heq : 2 * Nat.card (genGroup gGens) = q.factorial
      · rw [dite_eq_left heq]
        have hGiant : IsGiant (genGroup gGens) := (isGiant_iff_card_ge (by omega) _).2 hg
        have hA_card : 2 * Nat.card (alternatingGroup (Fin q)) = q.factorial :=
          two_mul_card_alternatingGroup_fin (by omega)
        have hAlt : genGroup gGens = alternatingGroup (Fin q) :=
          (Subgroup.eq_of_le_of_card_ge hGiant (by omega)).symm
        exact giantSimpleQuotientsP_sound_and_len O hq5 hAlt target
      · rw [dite_eq_right heq, Prog.run_pure']
        simp
    · rw [dite_eq_right hg]
      by_cases hcap : Nat.card (genGroup gGens) ≤ 4 ^ q
      · rw [dite_eq_left hcap]
        obtain ⟨hV, hcnt⟩ :=
          smallGroupSimpleQuotientsP_sound_and_count O (2 * q + 1) q gGens target (4 ^ q)
        set res := (smallGroupSimpleQuotientsP q gGens target (4 ^ q) (2 * q + 1)).run O
        refine ⟨fun cand hc => (hV cand hc).1, ?_⟩
        cases hsc : res with
        | nil => simp
        | cons s ss =>
          have hs_mem : s ∈ res := by rw [hsc]; exact List.mem_cons_self
          obtain ⟨_, _, hpow⟩ := hcnt s hs_mem
          have h4pos : 1 ≤ 4 ^ q := Nat.one_le_pow q 4 (by omega)
          have hpow4 : 60 ^ res.length ≤ 4 ^ q := by
            have hle1 : max 1 (Nat.card (genGroup gGens)) ≤ 4 ^ q := max_le h4pos hcap
            exact hpow.trans hle1
          have hbound := simple_quotient_count_bound hpow4 (by omega : 2 ≤ q) (by omega : 2 ≤ 2)
          have hlen : 2 * res.length ≤ q := hbound.1
          rw [hsc] at hlen
          omega
      · rw [dite_eq_right hcap, Prog.run_pure']
        simp

theorem primitiveSimpleQuotientsP_complete (O : GOracle) (hlit : PrimitiveLiterature)
    {q : ℕ} (hq : 2 ≤ q) {gGens : List (Perm (Fin q))}
    (hprim : MulAction.IsPreprimitive (genGroup gGens) (Fin q)) (target : SimpleTarget)
    (M : Subgroup (Perm (Fin q))) [(M.subgroupOf (genGroup gGens)).Normal]
    (hMG : M ≤ genGroup gGens)
    (hTarg : IsSimpleNonabelianTarget target (genGroup gGens ⧸ M.subgroupOf (genGroup gGens))) :
    ∃ cand ∈ (primitiveSimpleQuotientsP q gGens target).run O, genGroup cand.kerGens = M := by
  have hQ60 : 60 ≤ Nat.card (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) :=
    isSimpleNonabelianTarget_card_ge_60 target hTarg
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf (genGroup gGens))
  have hM_pos : 0 < Nat.card (M.subgroupOf (genGroup gGens)) := Nat.card_pos
  have hG60 : 60 ≤ Nat.card (genGroup gGens) := by nlinarith
  have hG_le_fac : Nat.card (genGroup gGens) ≤ q.factorial := by
    calc Nat.card (genGroup gGens)
        ≤ Nat.card (⊤ : Subgroup (Perm (Fin q))) := Subgroup.card_le_of_le le_top
      _ = Nat.card (Perm (Fin q)) := Subgroup.card_top
      _ = q.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hq5 : 5 ≤ q := by
    by_contra hlt
    have h4 : q ≤ 4 := by omega
    have h24 : q.factorial ≤ 24 := by
      have : Nat.factorial 4 = 24 := by decide
      rw [← this]; exact Nat.factorial_le h4
    omega
  have hnot5 : ¬ q < 5 := by omega
  dsimp only [primitiveSimpleQuotientsP]
  rw [dite_eq_right hnot5, Prog.run_bind, run_groupOrderP]
  by_cases hg : q.factorial ≤ 2 * Nat.card (genGroup gGens)
  · rw [dite_eq_left hg]
    have hGiant : IsGiant (genGroup gGens) := (isGiant_iff_card_ge hq _).2 hg
    obtain ⟨hM_bot, hG_alt⟩ := giant_quotient_eq_bot_and_alt hq5 hGiant target M hMG hTarg
    have hA_card : 2 * Nat.card (alternatingGroup (Fin q)) = q.factorial :=
      two_mul_card_alternatingGroup_fin (by omega)
    have heq : 2 * Nat.card (genGroup gGens) = q.factorial := by rw [hG_alt]; exact hA_card
    rw [dite_eq_left heq]
    have hMsub_bot : M.subgroupOf (genGroup gGens) = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨x, _⟩ hx
      rw [Subgroup.mem_subgroupOf, hM_bot, Subgroup.mem_bot] at hx
      exact Subgroup.mem_bot.2 (Subtype.ext hx)
    have ebot : (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) ≃* genGroup gGens :=
      (QuotientGroup.quotientMulEquivOfEq hMsub_bot).trans QuotientGroup.quotientBot
    have hTargG := isSimpleNonabelianTarget_of_mulEquiv ebot.symm target hTarg
    cases target with
    | alt m =>
      rcases hTargG with ⟨hm5, ⟨eA⟩⟩
      have hcard_eq : Nat.card (genGroup gGens) = Nat.card (alternatingGroup (Fin m)) :=
        Nat.card_congr eA.toEquiv
      have hm_fac : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial :=
        two_mul_card_alternatingGroup_fin (by omega)
      have hqm : q = m := factorial_inj_ge_two (by omega) (by omega) (by omega)
      dsimp only [giantSimpleQuotientsP]
      rw [dite_eq_left hq5, dite_eq_left hqm, Prog.run_pure']
      refine ⟨giantAltCand hqm gGens, List.mem_singleton_self _, ?_⟩
      simp [giantAltCand, genGroup_nil_eq_bot, hM_bot]
    | order B =>
      have hTargG_ord : IsSimpleNonabelianTarget (.order B) (genGroup gGens) := hTargG
      obtain ⟨hB60, hcardB, _, _⟩ := hTargG
      have hB2 : 2 * B = q.factorial := by rw [← hcardB]; exact heq
      dsimp only [giantSimpleQuotientsP]
      rw [dite_eq_left (⟨hq5, hB60, hB2⟩ : 5 ≤ q ∧ 60 ≤ B ∧ 2 * B = q.factorial), Prog.run_bind,
        Prog.run_pure']
      obtain ⟨subCand, hself⟩ := Option.isSome_iff_exists.1
        (checkTargetSelfP_complete O (cap := B) hcardB.le hTargG_ord)
      rw [hself]
      refine ⟨subCand, List.mem_singleton_self _, ?_⟩
      rw [(checkTargetSelfP_sound O hself).2.1, hM_bot]
  · rw [dite_eq_right hg]
    have hnotGiant : ¬ IsGiant (genGroup gGens) := fun h => hg ((isGiant_iff_card_ge hq _).1 h)
    have hPS : Nat.card (genGroup gGens) < 4 ^ q := by
      have := hlit.praegerSaxl (Fin q) (genGroup gGens) (by rw [Fintype.card_fin]; omega) hprim hnotGiant
      simpa using this
    have hcap : Nat.card (genGroup gGens) ≤ 4 ^ q := hPS.le
    rw [dite_eq_left hcap]
    have hlt_pow : 4 ^ q < 2 ^ (2 * q + 1) := by
      have h4eq : 4 ^ q = 2 ^ (2 * q) := by
        calc 4 ^ q = (2 ^ 2) ^ q := by norm_num
          _ = 2 ^ (2 * q) := (pow_mul 2 2 q).symm
      rw [h4eq, pow_succ]
      omega
    exact smallGroupSimpleQuotientsP_complete O (2 * q + 1) q gGens target (4 ^ q) hcap hlt_pow M hMG hTarg

/-! ## 3. Cost bound (`cost_primitiveSimpleQuotientsP`) -/

theorem cost_primitiveSimpleQuotientsP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (q : ℕ) (gGens : List (Perm (Fin q))) (target : SimpleTarget),
      (primitiveSimpleQuotientsP q gGens target).cost O ≤
        K * 2 ^ (K * q) * (target.qDeg + gGens.length + 2) ^ K := by
  obtain ⟨Ko, hKo⟩ := cost_groupOrderP hO
  obtain ⟨Kself, hKself⟩ := cost_checkTargetSelfP hO
  obtain ⟨Ksm, hKsm⟩ := cost_smallGroupSimpleQuotientsP hO
  let C : ℕ := Ko * 2 ^ Ko + Kself * 4 ^ Kself + 4 * Ksm + 2 * Ksm + 2
  refine ⟨C, fun q gGens target => ?_⟩
  have hC_pos : 1 ≤ C := by dsimp only [C]; omega
  have hKo_le : Ko ≤ Ko * 2 ^ Ko := Nat.le_mul_of_pos_right Ko (Nat.one_le_pow _ _ (by omega))
  have hKself_le : Kself ≤ Kself * 4 ^ Kself :=
    Nat.le_mul_of_pos_right Kself (Nat.one_le_pow _ _ (by omega))
  have hC_Ko : Ko ≤ C := by dsimp only [C]; omega
  have hC_Kself : Kself ≤ C := by dsimp only [C]; omega
  have hC_Ksm : Ksm ≤ C := by dsimp only [C]; omega
  have hX1 : 2 ≤ target.qDeg + gGens.length + 2 := by omega
  have hpow2 : 1 ≤ 2 ^ (C * q) := Nat.one_le_pow _ 2 (by omega)
  have hpowX : 1 ≤ (target.qDeg + gGens.length + 2) ^ C := Nat.one_le_pow _ _ (by omega)
  have hq_pow : q ≤ 2 ^ q := Nat.lt_pow_self (a := 2) (by omega) |>.le
  dsimp only [primitiveSimpleQuotientsP]
  by_cases hq : q < 5
  · rw [dite_eq_left hq, Prog.cost_pure']
    exact Nat.zero_le _
  · rw [dite_eq_right hq, Prog.cost_bind, run_groupOrderP]
    have hc1 : (groupOrderP q gGens).cost O ≤ Ko * 2 ^ (Ko * q) * (target.qDeg + gGens.length + 2) ^ Ko := by
      have hord := hKo q gGens
      have harg : q + gGens.length + 2 ≤ 2 ^ q * (target.qDeg + gGens.length + 2) := by
        have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
        calc q + gGens.length + 2 ≤ 2 ^ q + (target.qDeg + gGens.length + 2) := by omega
          _ ≤ 2 ^ q * (target.qDeg + gGens.length + 2) := by
            have := Nat.mul_le_mul_left (2 ^ q) hX1
            nlinarith
      calc (groupOrderP q gGens).cost O
          ≤ Ko * (q + gGens.length + 2) ^ Ko := hord
        _ ≤ Ko * (2 ^ q * (target.qDeg + gGens.length + 2)) ^ Ko :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
        _ = Ko * 2 ^ (Ko * q) * (target.qDeg + gGens.length + 2) ^ Ko := by
          rw [mul_pow, ← pow_mul, mul_comm q Ko]; ring
    have hc1_C : (groupOrderP q gGens).cost O ≤ (Ko * 2 ^ Ko) * 2 ^ (C * q) *
        (target.qDeg + gGens.length + 2) ^ C := by
      have h2le : 2 ^ (Ko * q) ≤ 2 ^ (C * q) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right q hC_Ko)
      have hXle : (target.qDeg + gGens.length + 2) ^ Ko ≤ (target.qDeg + gGens.length + 2) ^ C :=
        Nat.pow_le_pow_right (by omega) hC_Ko
      calc (groupOrderP q gGens).cost O
          ≤ Ko * 2 ^ (Ko * q) * (target.qDeg + gGens.length + 2) ^ Ko := hc1
        _ ≤ (Ko * 2 ^ Ko) * 2 ^ (C * q) * (target.qDeg + gGens.length + 2) ^ C := by
          have h1k : 1 ≤ 2 ^ Ko := Nat.one_le_pow Ko 2 (by omega)
          have h2a := Nat.mul_le_mul (Nat.le_mul_of_pos_right Ko h1k) h2le
          exact Nat.mul_le_mul h2a hXle
    by_cases hg : q.factorial ≤ 2 * Nat.card (genGroup gGens)
    · rw [dite_eq_left hg]
      have hc_tail : (if _heq : 2 * Nat.card (genGroup gGens) = q.factorial then
            giantSimpleQuotientsP q gGens target else pure []).cost O ≤
          (Kself * 4 ^ Kself) * 2 ^ (C * q) * (target.qDeg + gGens.length + 2) ^ C := by
        by_cases heq : 2 * Nat.card (genGroup gGens) = q.factorial
        · rw [dite_eq_left heq]
          cases target with
          | alt m =>
            dsimp only [giantSimpleQuotientsP]
            by_cases h5 : 5 ≤ q
            · rw [dite_eq_left h5]
              by_cases hqm : q = m <;> simp [hqm, Prog.cost_pure']
            · rw [dite_eq_right h5, Prog.cost_pure']; exact Nat.zero_le _
          | order B =>
            dsimp only [giantSimpleQuotientsP]
            by_cases hcond : 5 ≤ q ∧ 60 ≤ B ∧ 2 * B = q.factorial
            · rw [dite_eq_left hcond, Prog.cost_bind, Prog.cost_pure', add_zero]
              have harg : B + q + B + gGens.length + 2 ≤ 4 * 2 ^ q * (B + gGens.length + 2) := by
                have h1 : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
                nlinarith
              calc (checkTargetSelfP q gGens (SimpleTarget.order B) B).cost O
                  ≤ Kself * (B + q + (SimpleTarget.order B).qDeg + gGens.length + 2) ^ Kself :=
                    hKself q gGens (SimpleTarget.order B) B
                _ ≤ Kself * (4 * 2 ^ q * (B + gGens.length + 2)) ^ Kself :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
                _ = (Kself * 4 ^ Kself) * 2 ^ (Kself * q) * (B + gGens.length + 2) ^ Kself := by
                  rw [mul_pow, mul_pow, ← pow_mul, mul_comm q Kself]; ring
                _ ≤ (Kself * 4 ^ Kself) * 2 ^ (C * q) * ((SimpleTarget.order B).qDeg + gGens.length + 2) ^ C := by
                  have h2le : 2 ^ (Kself * q) ≤ 2 ^ (C * q) :=
                    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right q hC_Kself)
                  have hXle : (B + gGens.length + 2) ^ Kself ≤ (B + gGens.length + 2) ^ C :=
                    Nat.pow_le_pow_right (by omega) hC_Kself
                  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2le) hXle
            · rw [dite_eq_right hcond, Prog.cost_pure']; exact Nat.zero_le _
        · rw [dite_eq_right heq, Prog.cost_pure']; exact Nat.zero_le _
      have htot := Nat.add_le_add hc1_C hc_tail
      have hcoeff : Ko * 2 ^ Ko + Kself * 4 ^ Kself ≤ C := by dsimp only [C]; omega
      calc (groupOrderP q gGens).cost O + _
          ≤ (Ko * 2 ^ Ko + Kself * 4 ^ Kself) * 2 ^ (C * q) * (target.qDeg + gGens.length + 2) ^ C := by
            nlinarith
        _ ≤ C * 2 ^ (C * q) * (target.qDeg + gGens.length + 2) ^ C :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)
    · rw [dite_eq_right hg]
      have hc_tail : (if _hcap : Nat.card (genGroup gGens) ≤ 4 ^ q then
            smallGroupSimpleQuotientsP q gGens target (4 ^ q) (2 * q + 1) else pure []).cost O ≤
          (4 * Ksm) * 2 ^ (C * q) * (target.qDeg + gGens.length + 2) ^ C := by
        by_cases hcap : Nat.card (genGroup gGens) ≤ 4 ^ q
        · rw [dite_eq_left hcap]
          have hsmall := hKsm (2 * q + 1) q gGens target (4 ^ q)
          have h4q : 4 ^ q = 2 ^ (2 * q) := by
            calc 4 ^ q = (2 ^ 2) ^ q := by norm_num
              _ = 2 ^ (2 * q) := (pow_mul 2 2 q).symm
          have hmax : max q (4 ^ q) = 4 ^ q := max_eq_right (Nat.lt_pow_self (a := 4) (by omega) |>.le)
          have harg : max q (4 ^ q) + target.qDeg + gGens.length + 2 ≤
              2 ^ (2 * q) * (target.qDeg + gGens.length + 2) := by
            rw [hmax, h4q]
            have h2_ge2 : 2 ≤ 2 ^ (2 * q) := by
              have hq1 : 1 ≤ q := by omega
              calc 2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by omega) (by omega)
            nlinarith
          have hpow22 : (2 * q + 1 + 1) ≤ 4 * 2 ^ (2 * q) := by
            have hlt : 2 * q < 2 ^ (2 * q) := Nat.lt_pow_self (by omega)
            have h1 : 1 ≤ 2 ^ (2 * q) := Nat.one_le_pow _ 2 (by omega)
            omega
          have hpowC : (2 * Ksm + 2) * q ≤ C * q := Nat.mul_le_mul_right q (by dsimp only [C]; omega)
          calc (smallGroupSimpleQuotientsP q gGens target (4 ^ q) (2 * q + 1)).cost O
              ≤ (2 * q + 1 + 1) * Ksm * (max q (4 ^ q) + target.qDeg + gGens.length + 2) ^ Ksm := hsmall
            _ ≤ (4 * 2 ^ (2 * q)) * Ksm * (2 ^ (2 * q) * (target.qDeg + gGens.length + 2)) ^ Ksm := by
              refine Nat.mul_le_mul (Nat.mul_le_mul_right _ hpow22)
                (Nat.pow_le_pow_left harg _)
            _ = (4 * Ksm) * 2 ^ ((2 * Ksm + 2) * q) * (target.qDeg + gGens.length + 2) ^ Ksm := by
              rw [mul_pow, ← pow_mul]
              have hexp : 2 * q + (2 * q) * Ksm = (2 * Ksm + 2) * q := by ring
              calc (4 * 2 ^ (2 * q)) * Ksm * (2 ^ ((2 * q) * Ksm) * (target.qDeg + gGens.length + 2) ^ Ksm)
                  = (4 * Ksm) * (2 ^ (2 * q) * 2 ^ ((2 * q) * Ksm)) * (target.qDeg + gGens.length + 2) ^ Ksm := by ring
                _ = (4 * Ksm) * 2 ^ (2 * q + (2 * q) * Ksm) * (target.qDeg + gGens.length + 2) ^ Ksm := by
                  rw [← pow_add]
                _ = (4 * Ksm) * 2 ^ ((2 * Ksm + 2) * q) * (target.qDeg + gGens.length + 2) ^ Ksm := by
                  rw [hexp]
            _ ≤ (4 * Ksm) * 2 ^ (C * q) * (target.qDeg + gGens.length + 2) ^ C := by
              have h2le : 2 ^ ((2 * Ksm + 2) * q) ≤ 2 ^ (C * q) := Nat.pow_le_pow_right (by omega) hpowC
              have hXle : (target.qDeg + gGens.length + 2) ^ Ksm ≤ (target.qDeg + gGens.length + 2) ^ C :=
                Nat.pow_le_pow_right (by omega) hC_Ksm
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h2le) hXle
        · rw [dite_eq_right hcap, Prog.cost_pure']; exact Nat.zero_le _
      have htot := Nat.add_le_add hc1_C hc_tail
      have hcoeff : Ko * 2 ^ Ko + 4 * Ksm ≤ C := by dsimp only [C]; omega
      calc (groupOrderP q gGens).cost O + _
          ≤ (Ko * 2 ^ Ko + 4 * Ksm) * 2 ^ (C * q) * (target.qDeg + gGens.length + 2) ^ C := by
            nlinarith
        _ ≤ C * 2 ^ (C * q) * (target.qDeg + gGens.length + 2) ^ C :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)

end PrimitiveSolver

end GaloisGroups.E2E.Primitive.SimpleQuotients
