import Mathlib
import GaloisGroups.E2E.Primitive.PhaseA_SD.Recover

/-!
# Completeness of `sdRelRecoverP`

Proves `sdRelRecoverP_complete`: whenever `ι : Fin m ≃ DiagSpace T k` conjugates
`G ≤ Perm (Fin m)` into `sdNormalCore T k ≤ G' ≤ sdTop T k` (`T` finite nonabelian simple,
`60 ≤ |T|`, `5 ≤ k`, `2 * |T| < k`) and `graphs` satisfies `SDGraphSpec m G graphs`,
`sdRelRecoverP m graphs` returns `some rec`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

noncomputable section

section RecoverCompleteness

private theorem rc_array_getD_set!_self {α : Type*} (a : Array α) (d v : α) {i : ℕ}
    (hi : i < a.size) :
    (a.set! i v).getD i d = v := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.set!, Array.setIfInBounds, hi]
  rw [array_getD_eq_getElem_of_lt _ _ (hsz ▸ hi)]
  simp [Array.set!, Array.setIfInBounds, hi]

private theorem rc_array_getD_set!_ne {α : Type*} (a : Array α) (d v : α) {i j : ℕ}
    (hi : i < a.size) (hj : j < a.size) (hne : i ≠ j) :
    (a.set! i v).getD j d = a.getD j d := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.set!, Array.setIfInBounds, hi]
  rw [array_getD_eq_getElem_of_lt _ _ (hsz ▸ hj), array_getD_eq_getElem_of_lt _ _ hj]
  simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte, Array.getElem_set, hne, ↓reduceIte]

private theorem rc_find?_mem {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {a : α}, l.find? p = some a → a ∈ l
  | [], _, h => by cases h
  | x :: xs, a, h => by
    simp only [List.find?] at h
    cases hpx : p x <;> simp [hpx] at h
    · exact List.mem_cons_of_mem x (rc_find?_mem h)
    · subst h; exact List.mem_cons_self

private theorem bfsNormalClosure_complete_aux {t : ℕ} (ht0 : 0 < t)
    (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) :
    letI := sdGroupOfTable t ht0 mulT invT hchk
    IsSimpleGroup (SDCarrier t) →
    ∀ {x : Fin t}, x ≠ ⟨0, ht0⟩ →
    ∀ fuel frontier all seen,
      seen.size = t →
      all.Nodup →
      (∀ w : Fin t, seen.getD w.1 false = true ↔ w ∈ all) →
      (⟨0, ht0⟩ ∈ all) →
      (x ∈ all) →
      (∀ w ∈ frontier, w ∈ all) →
      (∀ a ∈ all, a ∉ frontier →
        (∀ g : Fin t, mulT (mulT g a) (invT g) ∈ all) ∧
        (∀ b ∈ all, b ∉ frontier → mulT a b ∈ all)) →
      t ≤ all.length + fuel →
      (bfsNormalClosure t mulT invT fuel frontier all seen).length = t := by
  letI := sdGroupOfTable t ht0 mulT invT hchk
  intro hSimp x hx fuel
  induction fuel with
  | zero =>
    intro frontier all seen _ hnd _ _ _ _ _ hle
    have hcard : all.length ≤ t := by
      have hsub : all.toFinset ⊆ Finset.univ := Finset.subset_univ _
      have hle' := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at hle'
      exact hle'
    simp only [bfsNormalClosure]
    omega
  | succ fuel ih =>
    intro frontier all seen hsz hnd hseen he0 hxall hsub hcl hlen
    cases frontier with
    | nil =>
      let M : Submonoid (SDCarrier t) :=
        { carrier := {z : SDCarrier t | z.1 ∈ all}
          mul_mem' := fun {a b} ha hb => (hcl a.1 ha List.not_mem_nil).2 b.1 hb List.not_mem_nil
          one_mem' := he0 }
      let S : Subgroup (SDCarrier t) :=
        { toSubmonoid := M
          inv_mem' := fun {a} ha => by
            have hpow : ∀ n : ℕ, a ^ n ∈ M := fun n => by
              induction n with
              | zero => simpa using M.one_mem
              | succ n ihn => rw [pow_succ]; exact M.mul_mem ihn ha
            have hord : 0 < orderOf a := orderOf_pos a
            have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
              apply inv_eq_of_mul_eq_one_right
              rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
            rw [hinv]
            exact hpow _ }
      have hSN : S.Normal := ⟨fun n hn g => (hcl n.1 hn List.not_mem_nil).1 g.1⟩
      have hne_bot : S ≠ ⊥ := by
        intro hbot
        have hxs : (⟨x⟩ : SDCarrier t) ∈ S := hxall
        have h1 : (⟨x⟩ : SDCarrier t) ∈ (⊥ : Subgroup (SDCarrier t)) := hbot ▸ hxs
        exact hx (congrArg SDCarrier.val (Subgroup.mem_bot.1 h1))
      have htop : S = ⊤ := (hSimp.eq_bot_or_eq_top_of_normal S).resolve_left hne_bot
      have huniv : all.toFinset = Finset.univ := by
        apply Finset.eq_univ_iff_forall.2 fun z => List.mem_toFinset.2 ?_
        change (⟨z⟩ : SDCarrier t) ∈ S
        rw [htop]; trivial
      simp only [bfsNormalClosure]
      rw [← List.toFinset_card_of_nodup hnd, huniv, Finset.card_univ, Fintype.card_fin]
    | cons a0 as =>
      simp only [bfsNormalClosure]
      let Inv (st : Array Bool × List (Fin t) × List (Fin t)) : Prop :=
        st.1.size = t ∧ st.2.1.Nodup ∧ (∀ w : Fin t, st.1.getD w.1 false = true ↔ w ∈ st.2.1) ∧
        (∀ w ∈ all, w ∈ st.2.1) ∧ (∀ w ∈ st.2.2, w ∈ st.2.1) ∧
        (∀ w ∈ st.2.1, w ∈ all ∨ w ∈ st.2.2) ∧ (∀ w ∈ st.2.2, w ∉ all)
      have hpush : ∀ z st, Inv st → Inv (pushIfUnseen z st) ∧ z ∈ (pushIfUnseen z st).2.1 ∧
          (∀ w ∈ st.2.1, w ∈ (pushIfUnseen z st).2.1) := by
        intro z st hst
        have hp := pushIfUnseen_complete_inv z st hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.2.1
        refine ⟨⟨hp.1, hp.2.1, hp.2.2.1, fun w hw => hp.2.2.2.2.1 w (hst.2.2.2.1 w hw),
          hp.2.2.2.2.2.1, fun w hw => ?_, fun w hw => ?_⟩, hp.2.2.2.1, hp.2.2.2.2.1⟩
        · rcases hp.2.2.2.2.2.2.1 w hw with h1 | h2
          · rcases hst.2.2.2.2.2.1 w h1 with ha | hb
            · exact Or.inl ha
            · exact Or.inr (hp.2.2.2.2.2.2.2 w hb)
          · exact Or.inr h2
        · unfold pushIfUnseen at hw
          split_ifs at hw with hget
          · exact hst.2.2.2.2.2.2 w hw
          · rcases List.mem_cons.1 hw with rfl | hw'
            · intro hwa; exact hget ((hst.2.2.1 w).2 (hst.2.2.2.1 w hwa))
            · exact hst.2.2.2.2.2.2 w hw'
      let stepFn := fun (st : Array Bool × List (Fin t) × List (Fin t)) (a : Fin t) =>
        let st' := (List.finRange t).foldl (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st) st
        let curAll := st'.2.1
        curAll.foldl (fun st b => pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st)) st'
      have hf1 : ∀ a (g : Fin t) st, Inv st →
          Inv (pushIfUnseen (mulT (mulT g a) (invT g)) st) ∧
          ∀ w ∈ st.2.1, w ∈ (pushIfUnseen (mulT (mulT g a) (invT g)) st).2.1 :=
        fun a g st hs => ⟨(hpush _ st hs).1, (hpush _ st hs).2.2⟩
      have hf2 : ∀ a (b : Fin t) st, Inv st →
          Inv (pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st)) ∧
          ∀ w ∈ st.2.1, w ∈ (pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st)).2.1 := by
        intro a b st hs
        have h1 := hpush (mulT a b) st hs
        have h2 := hpush (mulT b a) (pushIfUnseen (mulT a b) st) h1.1
        exact ⟨h2.1, fun w hw => h2.2.2 w (h1.2.2 w hw)⟩
      have hfStep : ∀ a st, Inv st → Inv (stepFn st a) ∧ ∀ w ∈ st.2.1, w ∈ (stepFn st a).2.1 := by
        intro a st hs
        have h1 := foldl_mem_all Inv (List.finRange t) (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st)
          st (hf1 a) hs
        have h2 := foldl_mem_all Inv
          ((List.finRange t).foldl (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st) st).2.1
          (fun st b => pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st))
          _ (hf2 a) h1.1
        exact ⟨h2.1, fun w hw => h2.2 w (h1.2 w hw)⟩
      have hst0 : Inv (seen, all, []) :=
        ⟨hsz, hnd, hseen, fun _ h => h, fun _ h => absurd h List.not_mem_nil,
         fun _ h => Or.inl h, fun _ h => absurd h List.not_mem_nil⟩
      let st1 := (a0 :: as).foldl stepFn (seen, all, [])
      have hst1 : Inv st1 := (foldl_mem_all Inv (a0 :: as) stepFn (seen, all, []) hfStep hst0).1
      have ha_all : ∀ a ∈ (a0 :: as),
          (∀ g : Fin t, mulT (mulT g a) (invT g) ∈ st1.2.1) ∧
          (∀ b ∈ all, mulT a b ∈ st1.2.1 ∧ mulT b a ∈ st1.2.1) := by
        intro a ha
        refine ⟨fun g => ?_, fun b hb => ⟨?_, ?_⟩⟩
        · refine foldl_step_mem Inv (a0 :: as) stepFn (seen, all, []) hfStep hst0 ha fun s' hs' => ?_
          have h1 := foldl_mem_all Inv (List.finRange t) (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st)
            s' (hf1 a) hs'
          have h2 := foldl_mem_all Inv
            ((List.finRange t).foldl (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st) s').2.1
            (fun st b => pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st))
            _ (hf2 a) h1.1
          refine h2.2 _ (foldl_step_mem Inv (List.finRange t)
            (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st) s' (hf1 a) hs'
            (List.mem_finRange g) fun s'' hs'' => (hpush _ s'' hs'').2.1)
        · refine foldl_step_mem Inv (a0 :: as) stepFn (seen, all, []) hfStep hst0 ha fun s' hs' => ?_
          have h1 := foldl_mem_all Inv (List.finRange t) (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st)
            s' (hf1 a) hs'
          have hb1 : b ∈ ((List.finRange t).foldl (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st) s').2.1 :=
            h1.2 b (hs'.2.2.2.1 b hb)
          exact foldl_step_mem Inv
            ((List.finRange t).foldl (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st) s').2.1
            (fun st b => pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st))
            _ (hf2 a) h1.1 hb1 fun s'' hs'' =>
              (hpush _ _ (hpush _ s'' hs'').1).2.2 _ (hpush _ s'' hs'').2.1
        · refine foldl_step_mem Inv (a0 :: as) stepFn (seen, all, []) hfStep hst0 ha fun s' hs' => ?_
          have h1 := foldl_mem_all Inv (List.finRange t) (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st)
            s' (hf1 a) hs'
          have hb1 : b ∈ ((List.finRange t).foldl (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st) s').2.1 :=
            h1.2 b (hs'.2.2.2.1 b hb)
          exact foldl_step_mem Inv
            ((List.finRange t).foldl (fun st g => pushIfUnseen (mulT (mulT g a) (invT g)) st) s').2.1
            (fun st b => pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st))
            _ (hf2 a) h1.1 hb1 fun s'' hs'' => (hpush _ _ (hpush _ s'' hs'').1).2.1
      split_ifs with heq
      · exact beq_iff_eq.1 heq
      · have hne : st1.2.1.length ≠ t := by intro h; exact heq (beq_iff_eq.2 h)
        have hcl1 : ∀ a ∈ st1.2.1, a ∉ st1.2.2 →
            (∀ g : Fin t, mulT (mulT g a) (invT g) ∈ st1.2.1) ∧
            (∀ b ∈ st1.2.1, b ∉ st1.2.2 → mulT a b ∈ st1.2.1) := by
          obtain ⟨hst1_sz, hst1_nd, hst1_seen, hst1_all, hst1_fr, hst1_or, hst1_nf⟩ := hst1
          intro a ha1 ha_nf
          have ha0 : a ∈ all := (hst1_or a ha1).resolve_right ha_nf
          refine ⟨?_, fun b hb1 hb_nf => ?_⟩
          · by_cases haf : a ∈ (a0 :: as)
            · exact (ha_all a haf).1
            · exact fun g => hst1_all _ ((hcl a ha0 haf).1 g)
          · have hb0 : b ∈ all := (hst1_or b hb1).resolve_right hb_nf
            by_cases haf : a ∈ (a0 :: as)
            · exact (ha_all a haf).2 b hb0 |>.1
            · by_cases hbf : b ∈ (a0 :: as)
              · exact (ha_all b hbf).2 a ha0 |>.2
              · exact hst1_all _ ((hcl a ha0 haf).2 b hb0 hbf)
        have hfr_ne : st1.2.2 ≠ [] := by
          intro hnil
          let M : Submonoid (SDCarrier t) :=
            { carrier := {z : SDCarrier t | z.1 ∈ st1.2.1}
              mul_mem' := fun {a b} ha hb =>
                (hcl1 a.1 ha (by rw [hnil]; exact List.not_mem_nil)).2 b.1 hb
                  (by rw [hnil]; exact List.not_mem_nil)
              one_mem' := hst1.2.2.2.1 _ he0 }
          let S : Subgroup (SDCarrier t) :=
            { toSubmonoid := M
              inv_mem' := fun {a} ha => by
                have hpow : ∀ n : ℕ, a ^ n ∈ M := fun n => by
                  induction n with
                  | zero => simpa using M.one_mem
                  | succ n ihn => rw [pow_succ]; exact M.mul_mem ihn ha
                have hord : 0 < orderOf a := orderOf_pos a
                have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
                  apply inv_eq_of_mul_eq_one_right
                  rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
                rw [hinv]
                exact hpow _ }
          have hSN : S.Normal := ⟨fun n hn g =>
            (hcl1 n.1 hn (by rw [hnil]; exact List.not_mem_nil)).1 g.1⟩
          have hne_bot : S ≠ ⊥ := by
            intro hbot
            have hxs : (⟨x⟩ : SDCarrier t) ∈ S := hst1.2.2.2.1 _ hxall
            have h1 : (⟨x⟩ : SDCarrier t) ∈ (⊥ : Subgroup (SDCarrier t)) := hbot ▸ hxs
            exact hx (congrArg SDCarrier.val (Subgroup.mem_bot.1 h1))
          have htop : S = ⊤ := (hSimp.eq_bot_or_eq_top_of_normal S).resolve_left hne_bot
          have huniv : st1.2.1.toFinset = Finset.univ := by
            apply Finset.eq_univ_iff_forall.2 fun z => List.mem_toFinset.2 ?_
            change (⟨z⟩ : SDCarrier t) ∈ S
            rw [htop]; trivial
          apply hne
          rw [← List.toFinset_card_of_nodup hst1.2.1, huniv, Finset.card_univ, Fintype.card_fin]
        obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hfr_ne
        have hlt_len : all.length < st1.2.1.length := by
          rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hst1.2.1]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (fun w hw => List.mem_toFinset.2 (hst1.2.2.2.1 w (List.mem_toFinset.1 hw)))]
          exact ⟨u, List.mem_toFinset.2 (hst1.2.2.2.2.1 u hu),
            fun h => hst1.2.2.2.2.2.2 u hu (List.mem_toFinset.1 h)⟩
        exact ih st1.2.2 st1.2.1 st1.1 hst1.1 hst1.2.1 hst1.2.2.1
          (hst1.2.2.2.1 _ he0) (hst1.2.2.2.1 _ hxall) hst1.2.2.2.2.1 hcl1 (by omega)

theorem checkSimpleGroup_complete {t : ℕ} (ht0 : 0 < t) (h2t : 2 ≤ t)
    {mulT : Fin t → Fin t → Fin t} {invT : Fin t → Fin t}
    (hchk : checkGroupTable t ht0 mulT invT = true) :
    letI := sdGroupOfTable t ht0 mulT invT hchk
    IsSimpleGroup (SDCarrier t) →
    checkSimpleGroup t ht0 mulT invT = true := by
  letI := sdGroupOfTable t ht0 mulT invT hchk
  intro hSimp
  simp only [checkSimpleGroup, hchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.all_eq_true, List.mem_finRange, true_imp_iff]
  intro x
  split_ifs with hxe
  · rfl
  · have hxne : x ≠ ⟨0, ht0⟩ := fun h => hxe (beq_iff_eq.2 h)
    let e0 : Fin t := ⟨0, ht0⟩
    let seen0 := ((Array.replicate t false).set! e0.1 true).set! x.1 true
    have hseen0_sz : seen0.size = t := by simp [seen0]
    have hseen0_get : ∀ w : Fin t, seen0.getD w.1 false = true ↔ w ∈ [x, e0] := by
      intro w
      let s0 := Array.replicate t false
      have hs0 : s0.size = t := by simp [s0]
      let s1 := s0.set! e0.1 true
      have hs1 : s1.size = t := by simp [s1, hs0]
      have hs0_w : w.1 < s0.size := Nat.lt_of_lt_of_eq w.2 hs0.symm
      have hs0_e0 : e0.1 < s0.size := Nat.lt_of_lt_of_eq e0.2 hs0.symm
      have hs1_x : x.1 < s1.size := Nat.lt_of_lt_of_eq x.2 hs1.symm
      have hs1_w : w.1 < s1.size := Nat.lt_of_lt_of_eq w.2 hs1.symm
      simp only [List.mem_cons, List.mem_singleton]
      by_cases hwx : w = x
      · rw [hwx]
        change (s1.set! x.1 true).getD x.1 false = true ↔ _
        rw [rc_array_getD_set!_self s1 false true hs1_x]
        simp
      · have hne1 : x.1 ≠ w.1 := fun h => hwx (Fin.ext h.symm)
        have hg1 : seen0.getD w.1 false = s1.getD w.1 false :=
          rc_array_getD_set!_ne s1 false true hs1_x hs1_w hne1
        rw [hg1]
        by_cases hwe : w = e0
        · rw [hwe]
          change (s0.set! e0.1 true).getD e0.1 false = true ↔ _
          rw [rc_array_getD_set!_self s0 false true hs0_e0]
          simp
        · have hne2 : e0.1 ≠ w.1 := fun h => hwe (Fin.ext h.symm)
          have hg2 : s1.getD w.1 false = s0.getD w.1 false :=
            rc_array_getD_set!_ne s0 false true hs0_e0 hs0_w hne2
          rw [hg2]
          simp [s0, Array.getD, hs0_w, hwx, hwe]
    have hx_ne_e0 : x ≠ e0 := hxne
    have hres := bfsNormalClosure_complete_aux ht0 mulT invT hchk hSimp hxne t [x] [x, e0] seen0
      hseen0_sz (by simp [hx_ne_e0]) hseen0_get (by simp [e0]) (by simp)
      (fun _ h => by simp [List.mem_singleton.1 h])
      (fun a ha hanf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hanf
        rcases ha with rfl | rfl
        · exact absurd rfl hanf
        · refine ⟨fun g => ?_, fun b hb hbnf => ?_⟩
          · have : mulT (mulT g e0) (invT g) = e0 := by
              change SDCarrier.val ((⟨g⟩ : SDCarrier t) * ⟨e0⟩ * (⟨g⟩ : SDCarrier t)⁻¹) = SDCarrier.val (1 : SDCarrier t)
              rw [show (⟨e0⟩ : SDCarrier t) = 1 from rfl, mul_one, mul_inv_cancel]
            rw [this]; simp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hbnf
            rcases hb with rfl | rfl
            · exact absurd rfl hbnf
            · have : mulT e0 e0 = e0 := congrArg SDCarrier.val (one_mul (1 : SDCarrier t))
              rw [this]; simp)
      (by simp)
    exact beq_iff_eq.2 hres

private theorem sdSocle_transitive {T : Type*} [Group T] (k : ℕ) :
    MulAction.IsPretransitive (sdSocle T k) (DiagSpace T k) := by
  refine ⟨fun q₁ q₂ => ?_⟩
  induction q₁ using Quotient.inductionOn with
  | h x₁ =>
    induction q₂ using Quotient.inductionOn with
    | h x₂ =>
      let s : Fin k → T := fun u => x₂ u * (x₁ u)⁻¹
      refine ⟨⟨sdPerm s (MulEquiv.refl T) 1, ⟨s, rfl⟩⟩, ?_⟩
      change sdPerm s (MulEquiv.refl T) 1 (⟦x₁⟧ : DiagSpace T k) = ⟦x₂⟧
      simp [s]

private theorem sd_adj_recovery {T : Type} [Group T] [Finite T] [DecidableEq T]
    {k m : ℕ} (hk : 5 ≤ k) (h60 : 60 ≤ Nat.card T) (h2tk : 2 * Nat.card T < k)
    (hm : Nat.card T ^ (k - 1) = m)
    {ι : Fin m ≃ DiagSpace T k} {G : Subgroup (Perm (Fin m))}
    (hCore : sdNormalCore T k ≤ G.map (permCongrHom ι).toMonoidHom)
    (hTop : G.map (permCongrHom ι).toMonoidHom ≤ sdTop T k)
    {graphs : List GraphData} (hG : SDGraphSpec m G graphs) :
    ∀ x y : Fin m,
      sdUnionAdj m (sdFilterAdjs m k (Nat.card T) graphs) x y = true ↔ sdAdj (ι x) (ι y) := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  set t := Nat.card T
  let G' := G.map (permCongrHom ι).toMonoidHom
  have hm0 : 0 < m := hm ▸ Nat.pow_pos (by omega)
  let x₀ : Fin m := ⟨0, hm0⟩
  have htrG : ∀ a b : Fin m, ∃ g ∈ G, g a = b := by
    intro a b
    have hsoc : sdSocle T k ≤ G' := (sdSocle_le_sdNormalCore T k).trans hCore
    obtain ⟨⟨g', hg'⟩, hq⟩ := (sdSocle_transitive k).exists_smul_eq (ι a) (ι b)
    obtain ⟨g, hg, rfl⟩ := hsoc hg'
    exact ⟨g, hg, ι.injective (by simpa using hq)⟩
  have hdeg_iff : ∀ (p₀ : Fin 2 ↪ Fin m),
      (∀ Γ_adj : Fin m → Fin m → Bool,
        (∀ i j, Γ_adj i j = true ↔
          (∃ π ∈ G, π (p₀ 0) = i ∧ π (p₀ 1) = j) ∨
          (∃ π ∈ G, π (p₀ 0) = j ∧ π (p₀ 1) = i)) →
        ((List.finRange m).countP (fun v => Γ_adj x₀ v) ≤ k * (t - 1) ↔
          sdAdj (ι (p₀ 0)) (ι (p₀ 1)))) := by
    intro p₀ Γ_adj hΓ_adj
    obtain ⟨g₀, hg₀, hgp0⟩ := htrG (p₀ 0) x₀
    let q₀ := ι x₀
    let q₁ := ι (g₀ (p₀ 1))
    have hne_p : p₀ 0 ≠ p₀ 1 := p₀.injective.ne (by decide)
    have hne_q : q₀ ≠ q₁ := fun h => hne_p (g₀.injective (by rw [hgp0]; exact ι.injective h))
    have hsym_eq : ∀ i j : Fin m,
        ((∃ π ∈ G, π (p₀ 0) = i ∧ π (p₀ 1) = j) ∨
         (∃ π ∈ G, π (p₀ 0) = j ∧ π (p₀ 1) = i)) ↔
        ((∃ π ∈ G, π x₀ = i ∧ π (g₀ (p₀ 1)) = j) ∨
         (∃ π ∈ G, π x₀ = j ∧ π (g₀ (p₀ 1)) = i)) := by
      intro i j
      have h1 : ∀ a b : Fin m, (∃ π ∈ G, π (p₀ 0) = a ∧ π (p₀ 1) = b) ↔
          (∃ π ∈ G, π x₀ = a ∧ π (g₀ (p₀ 1)) = b) := fun a b => by
        constructor
        · rintro ⟨π, hπ, ha, hb⟩
          exact ⟨π * g₀⁻¹, G.mul_mem hπ (G.inv_mem hg₀),
            by simp [← hgp0, ha], by simp [hb]⟩
        · rintro ⟨π, hπ, ha, hb⟩
          exact ⟨π * g₀, G.mul_mem hπ hg₀, by simp [hgp0, ha], by simp [hb]⟩
      exact or_congr (h1 i j) (h1 j i)
    let symOrb : Set (DiagSpace T k) :=
      {q | (∃ g ∈ G', g q₀ = q₀ ∧ g q₁ = q) ∨ (∃ g ∈ G', g q₁ = q₀ ∧ g q₀ = q)}
    have hcard_eq : (List.finRange m).countP (fun v => Γ_adj x₀ v) = Nat.card symOrb := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      rw [Nat.card_eq_fintype_card]
      let eqv : {v : Fin m // v ∈ (List.finRange m).filter (fun v => Γ_adj x₀ v)} ≃ symOrb :=
        Equiv.ofBijective (fun v => ⟨ι v.1, by
          have hv := v.2
          simp only [List.mem_filter, List.mem_finRange, true_and] at hv
          rw [hΓ_adj, hsym_eq] at hv
          rcases hv with ⟨π, hπ, h1, h2⟩ | ⟨π, hπ, h1, h2⟩
          · exact Or.inl ⟨ι.permCongr π, ⟨π, hπ, rfl⟩,
              by simpa [q₀] using congrArg ι h1, by simpa [q₀, q₁] using congrArg ι h2⟩
          · exact Or.inr ⟨ι.permCongr π, ⟨π, hπ, rfl⟩,
              by simpa [q₁, q₀] using congrArg ι h2, by simpa [q₀] using congrArg ι h1⟩⟩)
        ⟨fun u v h => Subtype.ext (ι.injective (congrArg Subtype.val h)),
         by
          rintro ⟨q, hq⟩
          obtain ⟨v, rfl⟩ := ι.surjective q
          refine ⟨⟨v, ?_⟩, rfl⟩
          simp only [List.mem_filter, List.mem_finRange, true_and]
          rw [hΓ_adj, hsym_eq]
          rcases hq with ⟨_, ⟨π, hπ, rfl⟩, h1, h2⟩ | ⟨_, ⟨π, hπ, rfl⟩, h1, h2⟩
          · exact Or.inl ⟨π, hπ, ι.injective (by simpa [q₀] using h1),
              ι.injective (by simpa [q₁] using h2)⟩
          · exact Or.inr ⟨π, hπ, ι.injective (by simpa [q₀] using h2),
              ι.injective (by simpa [q₀, q₁] using h1)⟩⟩
      refine Eq.trans ?_ (Fintype.card_congr eqv)
      rw [Fintype.card_subtype]
      congr 1; ext v
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hiff_orb := sd_symm_orbital_deg_lt_iff hk h60 h2tk hCore hTop hne_q
    dsimp only at hiff_orb
    rw [hcard_eq]
    dsimp only [symOrb, G']
    rw [hiff_orb]
    have hg0_top : ι.permCongr g₀ ∈ sdTop T k := hTop ⟨g₀, hg₀, rfl⟩
    obtain ⟨t₀, α₀, τ₀, hgt⟩ := hg0_top
    have hq1 : q₁ = sdPerm t₀ α₀ τ₀ (ι (p₀ 1)) := by
      change ι (g₀ (p₀ 1)) = (ι.permCongr g₀) (ι (p₀ 1)) |> fun _ => _
      rw [← hgt]; simp [q₁]
    have hq0 : q₀ = sdPerm t₀ α₀ τ₀ (ι (p₀ 0)) := by
      rw [← hgt]; simp [q₀, hgp0]
    rw [hq0, hq1, sdPerm_preserves_sdAdj]
  intro x y
  constructor
  · intro h
    simp only [sdUnionAdj, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, Bool.or_eq_true] at h
    obtain ⟨hne, adj, hadj, hxy⟩ := h
    simp only [sdFilterAdjs, List.mem_filterMap] at hadj
    obtain ⟨Γ, hΓ, hΓf⟩ := hadj
    by_cases hN : Γ.N = m
    swap; · rw [dif_neg hN] at hΓf; cases hΓf
    rw [dif_pos hN, dif_pos hm0] at hΓf
    by_cases hdeg : (List.finRange m).countP (fun v => Γ.adj ⟨0, hN.symm ▸ hm0⟩ (finCongr hN.symm v)) ≤
        k * (t - 1)
    swap; · rw [if_neg hdeg] at hΓf; cases hΓf
    rw [if_pos hdeg] at hΓf
    injection hΓf with hadj_eq
    obtain ⟨hN', _, _, _, p₀, hp₀⟩ := hG.1 Γ hΓ
    have h0eq : (finCongr hN.symm x₀) = ⟨0, hN.symm ▸ hm0⟩ := Fin.ext rfl
    have hdeg' : (List.finRange m).countP (fun v => Γ.adj (finCongr hN.symm x₀) (finCongr hN.symm v)) ≤
        k * (t - 1) := by
      simpa [h0eq] using hdeg
    have hadj0 := (hdeg_iff p₀ (fun i j => Γ.adj (finCongr hN.symm i) (finCongr hN.symm j)) hp₀).1 hdeg'
    have hpair : (∃ π ∈ G, π (p₀ 0) = x ∧ π (p₀ 1) = y) ∨
        (∃ π ∈ G, π (p₀ 0) = y ∧ π (p₀ 1) = x) := by
      rcases hxy with h1 | h2
      · have h1' : Γ.adj (finCongr hN'.symm x) (finCongr hN'.symm y) = true := by
          simpa [← hadj_eq] using h1
        exact (hp₀ x y).1 h1'
      · have h2' : Γ.adj (finCongr hN'.symm y) (finCongr hN'.symm x) = true := by
          simpa [← hadj_eq] using h2
        exact Or.symm ((hp₀ y x).1 h2')
    rcases hpair with ⟨π, hπ, rfl, rfl⟩ | ⟨π, hπ, rfl, rfl⟩
    · have hgmem : (permCongrHom ι).toMonoidHom π ∈ G.map (permCongrHom ι).toMonoidHom := ⟨π, hπ, rfl⟩
      obtain ⟨t₀, α₀, τ₀, hgt⟩ := hTop hgmem
      have h1 : ι (π (p₀ 0)) = sdPerm t₀ α₀ τ₀ (ι (p₀ 0)) := by
        have := congrArg (fun σ => σ (ι (p₀ 0))) hgt.symm
        simpa [permCongrHom] using this.symm
      have h2 : ι (π (p₀ 1)) = sdPerm t₀ α₀ τ₀ (ι (p₀ 1)) := by
        have := congrArg (fun σ => σ (ι (p₀ 1))) hgt.symm
        simpa [permCongrHom] using this.symm
      rw [h1, h2, sdPerm_preserves_sdAdj]; exact hadj0
    · have hgmem : (permCongrHom ι).toMonoidHom π ∈ G.map (permCongrHom ι).toMonoidHom := ⟨π, hπ, rfl⟩
      obtain ⟨t₀, α₀, τ₀, hgt⟩ := hTop hgmem
      have h1 : ι (π (p₀ 0)) = sdPerm t₀ α₀ τ₀ (ι (p₀ 0)) := by
        have := congrArg (fun σ => σ (ι (p₀ 0))) hgt.symm
        simpa [permCongrHom] using this.symm
      have h2 : ι (π (p₀ 1)) = sdPerm t₀ α₀ τ₀ (ι (p₀ 1)) := by
        have := congrArg (fun σ => σ (ι (p₀ 1))) hgt.symm
        simpa [permCongrHom] using this.symm
      exact sdAdj_symm (by rw [h1, h2, sdPerm_preserves_sdAdj]; exact hadj0)
  · intro hadj
    have hne : x ≠ y := fun h => sdAdj_irrefl (ι x) (h ▸ hadj)
    let p₀ : Fin 2 ↪ Fin m :=
      { toFun := fun i => if i = 0 then x else y
        inj' := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all }
    obtain ⟨Γ, hΓ, hN, _, _, hp₀⟩ := hG.2 p₀
    have hdeg : (List.finRange m).countP (fun v => Γ.adj ⟨0, hN.symm ▸ hm0⟩ (finCongr hN.symm v)) ≤
        k * (t - 1) := by
      have h0eq : (⟨0, hN.symm ▸ hm0⟩ : Fin Γ.N) = finCongr hN.symm x₀ := Fin.ext rfl
      rw [h0eq]
      have hp00 : p₀ 0 = x := rfl
      have hp01 : p₀ 1 = y := rfl
      exact (hdeg_iff p₀ (fun i j => Γ.adj (finCongr hN.symm i) (finCongr hN.symm j)) hp₀).2
        (by rw [hp00, hp01]; exact hadj)
    simp only [sdUnionAdj, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, Bool.or_eq_true]
    refine ⟨hne, fun i j => Γ.adj (finCongr hN.symm i) (finCongr hN.symm j), ?_, Or.inl ?_⟩
    · simp only [sdFilterAdjs, List.mem_filterMap]
      refine ⟨Γ, hΓ, ?_⟩
      rw [dif_pos hN, dif_pos hm0, if_pos hdeg]
    · exact (hp₀ x y).2 (Or.inl ⟨1, G.one_mem, rfl, rfl⟩)

private theorem sd_card_nbrs {T : Type} [Group T] [Finite T] [DecidableEq T]
    {k : ℕ} (hk : 3 ≤ k) (q₀ : DiagSpace T k) :
    Nat.card {q : DiagSpace T k // sdAdj q₀ q} = k * (Nat.card T - 1) := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card]
  induction q₀ using Quotient.inductionOn with
  | h x =>
    let s₀ := sdPerm (fun u => (x u)⁻¹) (MulEquiv.refl T) 1
    have hs₀ : s₀ (⟦x⟧ : DiagSpace T k) = ⟦1⟧ := by
      simp only [s₀, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, _root_.inv_one]
      congr 1; funext u; simp
    have hbij : {q : DiagSpace T k // sdAdj (⟦x⟧ : DiagSpace T k) q} ≃
        {q : DiagSpace T k // sdAdj (⟦1⟧ : DiagSpace T k) q} :=
      { toFun := fun q => ⟨s₀ q.1, by
          rw [← hs₀, sdPerm_preserves_sdAdj]; exact q.2⟩
        invFun := fun q => ⟨s₀⁻¹ q.1, by
          have h := (sdPerm_preserves_sdAdj (fun u => (x u)⁻¹) (MulEquiv.refl T) 1 (⟦x⟧) (s₀⁻¹ q.1)).1
          exact h (by simpa [s₀, hs₀] using q.2)⟩
        left_inv := fun q => Subtype.ext (s₀.left_inv q.1)
        right_inv := fun q => Subtype.ext (s₀.right_inv q.1) }
    rw [Fintype.card_congr hbij]
    let pairEquiv : {q : DiagSpace T k // sdAdj (⟦1⟧ : DiagSpace T k) q} ≃
        Σ i : Fin k, {q : DiagSpace T k // q ≠ ⟦1⟧ ∧ q ∈ sdLine (⟦1⟧ : DiagSpace T k) i} :=
      { toFun := fun q =>
          let i := Classical.choose q.2.2
          ⟨i, ⟨q.1, q.2.1.symm, Classical.choose_spec q.2.2⟩⟩
        invFun := fun ⟨i, q⟩ => ⟨q.1, q.2.1.symm, i, q.2.2⟩
        left_inv := fun q => Subtype.ext rfl
        right_inv := fun ⟨i, q⟩ => by
          have hi : Classical.choose (⟨q.2.1.symm, i, q.2.2⟩ : sdAdj (⟦1⟧ : DiagSpace T k) q.1).2 = i :=
            sdLine_eq_of_mem_ne hk q.2.1.symm
              (Classical.choose_spec (⟨q.2.1.symm, i, q.2.2⟩ : sdAdj (⟦1⟧ : DiagSpace T k) q.1).2) q.2.2
          have hmk : ∀ (a b : Fin k) (hab : a = b)
              (qa : {q : DiagSpace T k // q ≠ ⟦1⟧ ∧ q ∈ sdLine (⟦1⟧ : DiagSpace T k) a})
              (qb : {q : DiagSpace T k // q ≠ ⟦1⟧ ∧ q ∈ sdLine (⟦1⟧ : DiagSpace T k) b}),
              qa.1 = qb.1 →
              (⟨a, qa⟩ : Σ j, {q : DiagSpace T k // q ≠ ⟦1⟧ ∧ q ∈ sdLine (⟦1⟧ : DiagSpace T k) j}) = ⟨b, qb⟩ := by
            rintro a _ rfl qa qb h; exact congrArg (Sigma.mk a) (Subtype.ext h)
          exact hmk _ i hi _ q rfl }
    rw [Fintype.card_congr pairEquiv, Fintype.card_sigma]
    have hline_card : ∀ i : Fin k,
        Fintype.card {q : DiagSpace T k // q ≠ ⟦1⟧ ∧ q ∈ sdLine (⟦1⟧ : DiagSpace T k) i} =
          Nat.card T - 1 := fun i => by
      have hcard := sdLine_card (T := T) (k := k) (by omega) (⟦1⟧ : DiagSpace T k) i
      have hfin : (Finset.univ.filter fun q : DiagSpace T k => q ∈ sdLine (⟦1⟧ : DiagSpace T k) i).card =
          Nat.card T := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hcard
      have hsub : Finset.univ.filter (fun q : DiagSpace T k => q ≠ ⟦1⟧ ∧ q ∈ sdLine (⟦1⟧ : DiagSpace T k) i) =
          (Finset.univ.filter fun q : DiagSpace T k => q ∈ sdLine (⟦1⟧ : DiagSpace T k) i).erase (⟦1⟧) := by
        ext q; simp [and_comm]
      rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_sdLine_self _ i⟩), hfin]
    simp [hline_card]

private theorem sd_lines0_spec {T : Type} [Group T] [Finite T] [DecidableEq T]
    {k m : ℕ} (hk : 5 ≤ k) (h60 : 60 ≤ Nat.card T) (hm : Nat.card T ^ (k - 1) = m)
    {ι : Fin m ≃ DiagSpace T k} {adj : Fin m → Fin m → Bool}
    (hadj : ∀ x y : Fin m, adj x y = true ↔ sdAdj (ι x) (ι y)) (x₀ : Fin m) :
    let nbrs : Fin m → List (Fin m) := fun i => (List.finRange m).filter (adj i)
    let uList := nbrs x₀
    let lines0 := dedupFirst (uList.map (lineFromAdj m adj x₀))
    uList.length = k * (Nat.card T - 1) ∧
    ∃ hlen : lines0.length = k,
    (∀ L ∈ lines0, L.length = Nat.card T ∧ x₀ ∈ L) ∧
    ∃ τ : Perm (Fin k), ∀ (j : Fin k) (y : Fin m),
      y ∈ lines0.get ⟨j.1, hlen ▸ j.2⟩ ↔ ι y ∈ sdLine (ι x₀) (τ j) := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  set t := Nat.card T
  intro nbrs uList lines0
  have hu_len : uList.length = k * (t - 1) := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    have heq : ((List.finRange m).filter (adj x₀)).toFinset =
        Finset.univ.filter fun y : Fin m => sdAdj (ι x₀) (ι y) := by
      ext y; simp [hadj]
    rw [heq, ← Fintype.card_subtype]
    have hbij : {y : Fin m // sdAdj (ι x₀) (ι y)} ≃ {q : DiagSpace T k // sdAdj (ι x₀) q} :=
      { toFun := fun y => ⟨ι y.1, y.2⟩
        invFun := fun q => ⟨ι.symm q.1, by simpa using q.2⟩
        left_inv := fun y => Subtype.ext (ι.left_inv y.1)
        right_inv := fun q => Subtype.ext (ι.right_inv q.1) }
    rw [Fintype.card_congr hbij, ← Nat.card_eq_fintype_card]
    exact sd_card_nbrs (by omega) (ι x₀)
  let lineList : Fin k → List (Fin m) := fun i =>
    (List.finRange m).filter fun y => decide (ι y ∈ sdLine (ι x₀) i)
  have hline_eq : ∀ u ∈ uList, ∃ i : Fin k, lineFromAdj m adj x₀ u = lineList i := by
    intro u hu
    simp only [uList, nbrs, List.mem_filter, List.mem_finRange, true_and, hadj] at hu
    obtain ⟨hne, i, hi⟩ := hu
    refine ⟨i, ?_⟩
    apply List.filter_congr fun y _ => ?_
    have hcn := sdLine_eq_commonNeighbors hk hne hi
    have hy_iff : ι y ∈ sdLine (ι x₀) i ↔
        (y = x₀ ∨ y = u ∨ (adj x₀ y = true ∧ adj u y = true)) := by
      rw [hcn, hadj, hadj]
      simp [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, ι.injective.eq_iff, or_assoc]
    apply Bool.eq_iff_iff.2
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]
    exact hy_iff.symm
  have hall_hit : ∀ i : Fin k, lineList i ∈ uList.map (lineFromAdj m adj x₀) := by
    intro i
    have hcard_line : Fintype.card {y : Fin m // y ≠ x₀ ∧ ι y ∈ sdLine (ι x₀) i} = t - 1 := by
      have hc := sdLine_card (T := T) (k := k) (by omega) (ι x₀) i
      have hbij : {y : Fin m // y ≠ x₀ ∧ ι y ∈ sdLine (ι x₀) i} ≃
          {q : DiagSpace T k // q ≠ ι x₀ ∧ q ∈ sdLine (ι x₀) i} :=
        { toFun := fun y => ⟨ι y.1, fun h => y.2.1 (ι.injective h), y.2.2⟩
          invFun := fun q => ⟨ι.symm q.1, fun h => q.2.1 (by have := congrArg ι h; simpa using this), by simpa using q.2.2⟩
          left_inv := fun y => Subtype.ext (ι.left_inv y.1)
          right_inv := fun q => Subtype.ext (ι.right_inv q.1) }
      rw [Fintype.card_congr hbij]
      have h1 : (Finset.univ.filter fun q : DiagSpace T k => q ∈ sdLine (ι x₀) i).card = t := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact hc
      have hsub : Finset.univ.filter (fun q : DiagSpace T k => q ≠ ι x₀ ∧ q ∈ sdLine (ι x₀) i) =
          (Finset.univ.filter fun q : DiagSpace T k => q ∈ sdLine (ι x₀) i).erase (ι x₀) := by
        ext q; simp [and_comm]
      rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_sdLine_self _ i⟩), h1]
    have hpos : 0 < Fintype.card {y : Fin m // y ≠ x₀ ∧ ι y ∈ sdLine (ι x₀) i} := by omega
    obtain ⟨⟨u, hune, hui⟩⟩ := Fintype.card_pos_iff.1 hpos
    have hu_mem : u ∈ uList := by
      simp only [uList, nbrs, List.mem_filter, List.mem_finRange, true_and, hadj]
      exact ⟨fun h => hune (ι.injective h.symm), i, hui⟩
    have hl_eq : lineFromAdj m adj x₀ u = lineList i := by
      apply List.filter_congr fun y _ => ?_
      have hcn := sdLine_eq_commonNeighbors hk (fun h => hune (ι.injective h.symm)) hui
      have hy_iff : ι y ∈ sdLine (ι x₀) i ↔
          (y = x₀ ∨ y = u ∨ (adj x₀ y = true ∧ adj u y = true)) := by
        rw [hcn, hadj, hadj]
        simp [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, ι.injective.eq_iff, or_assoc]
      apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]
      exact hy_iff.symm
    exact List.mem_map.2 ⟨u, hu_mem, hl_eq⟩
  have hlineList_inj : Function.Injective lineList := by
    intro i₁ i₂ heq
    have hset : sdLine (ι x₀) i₁ = sdLine (ι x₀) i₂ := by
      ext q
      obtain ⟨y, rfl⟩ := ι.surjective q
      have hm1 : y ∈ lineList i₁ ↔ y ∈ lineList i₂ := by rw [heq]
      simpa [lineList] using hm1
    have hnt : Nontrivial T := by
      rw [← Finite.one_lt_card_iff_nontrivial]; omega
    obtain ⟨a, ha⟩ := exists_ne (1 : T)
    induction hq : ι x₀ using Quotient.inductionOn with
    | h x =>
      let q' : DiagSpace T k := ⟦fun u => x u * coordElem i₁ a u⟧
      have hq'_ne : ⟦x⟧ ≠ q' := by
        intro heq'
        rw [diagSpace_mk_eq_mk_iff] at heq'
        obtain ⟨d, hd⟩ := heq'
        let u0 : Fin k := ⟨if i₁.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hu0 : u0 ≠ i₁ := fun h => by
          have := congrArg Fin.val h; simp [u0] at this; split_ifs at this <;> omega
        have hd1 : d = 1 := mul_left_cancel (a := x u0) (by simpa [coordElem_apply_ne hu0] using (hd u0).symm)
        exact ha (mul_left_cancel (a := x i₁) (by simpa [coordElem_apply_self, hd1] using (hd i₁).symm))
      have hmem1 : q' ∈ sdLine (ι x₀) i₁ := by rw [hq, sdLine_mk]; exact ⟨a, rfl⟩
      have hmem2 : q' ∈ sdLine (ι x₀) i₂ := hset ▸ hmem1
      exact sdLine_eq_of_mem_ne (by omega) (hq ▸ hq'_ne) hmem1 hmem2
  have hlines0_set : ∀ L, L ∈ lines0 ↔ ∃ i : Fin k, L = lineList i := by
    intro L
    rw [mem_dedupFirst, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hline_eq u hu
    · rintro ⟨i, rfl⟩; exact List.mem_map.1 (hall_hit i)
  have hcard_lines0 : lines0.length = k := by
    have hnd : lines0.Nodup := nodup_dedupFirst _
    rw [← List.toFinset_card_of_nodup hnd]
    have heq : lines0.toFinset = Finset.univ.image lineList := by
      ext L; simp [hlines0_set, eq_comm]
    rw [heq, Finset.card_image_of_injective _ hlineList_inj, Finset.card_univ, Fintype.card_fin]
  have hline_props : ∀ L ∈ lines0, L.length = t ∧ x₀ ∈ L := by
    intro L hL
    obtain ⟨i, rfl⟩ := (hlines0_set L).1 hL
    refine ⟨?_, ?_⟩
    · rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      have hc := sdLine_card (T := T) (k := k) (by omega) (ι x₀) i
      have heq : (lineList i).toFinset = (Finset.univ.filter fun q : DiagSpace T k =>
          q ∈ sdLine (ι x₀) i).image ι.symm := by
        ext y; simp [lineList, Equiv.symm_apply_eq]
      rw [heq, Finset.card_image_of_injective _ ι.symm.injective, ← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card]
      exact hc
    · simp [lineList, mem_sdLine_self]
  let idxToI : Fin k → Fin k := fun j =>
    Classical.choose ((hlines0_set (lines0.get ⟨j.1, hcard_lines0 ▸ j.2⟩)).1 (List.get_mem lines0 _))
  have hidxToI_spec : ∀ j : Fin k, lines0.get ⟨j.1, hcard_lines0 ▸ j.2⟩ = lineList (idxToI j) := fun j =>
    Classical.choose_spec ((hlines0_set (lines0.get ⟨j.1, hcard_lines0 ▸ j.2⟩)).1 (List.get_mem lines0 _))
  have hidx_inj : Function.Injective idxToI := by
    intro j₁ j₂ heq
    have hget : lines0.get ⟨j₁.1, hcard_lines0 ▸ j₁.2⟩ = lines0.get ⟨j₂.1, hcard_lines0 ▸ j₂.2⟩ := by
      rw [hidxToI_spec j₁, hidxToI_spec j₂, heq]
    have hnd := nodup_dedupFirst (uList.map (lineFromAdj m adj x₀))
    exact Fin.ext (congrArg (Fin.val : Fin lines0.length → ℕ) ((List.Nodup.get_inj_iff hnd).1 hget))
  let τ : Perm (Fin k) := Equiv.ofBijective idxToI ((Finite.injective_iff_bijective).1 hidx_inj)
  refine ⟨hu_len, hcard_lines0, hline_props, τ, fun j y => ?_⟩
  rw [hidxToI_spec j]
  simp [lineList, τ]

private theorem sqFromNbrs_complete {T : Type} [Group T] [Finite T] [DecidableEq T]
    {k m : ℕ} (hk : 5 ≤ k) {ι : Fin m ≃ DiagSpace T k} {adj : Fin m → Fin m → Bool}
    (hadj : ∀ x y : Fin m, adj x y = true ↔ sdAdj (ι x) (ι y))
    (b_vec : Fin k → T) {j₁ j₂ : Fin k} (hjne : j₁ ≠ j₂) {a₁ a₂ : T} (ha1 : a₁ ≠ 1) (ha2 : a₂ ≠ 1)
    {base p1 p2 : Fin m}
    (hbase : ι base = ⟦b_vec⟧)
    (hp1 : ι p1 = ⟦fun u => b_vec u * coordElem j₁ a₁ u⟧)
    (hp2 : ι p2 = ⟦fun u => b_vec u * coordElem j₂ a₂ u⟧) :
    let nbrs : Fin m → List (Fin m) := fun i => (List.finRange m).filter (adj i)
    let pt := ι.symm ⟦fun u => b_vec u * coordElem j₁ a₁ u * coordElem j₂ a₂ u⟧
    sqFromNbrs adj nbrs base p1 p2 = some pt := by
  intro nbrs pt
  have hcomm : ∀ u : Fin k, coordElem j₁ a₁ u * coordElem j₂ a₂ u =
      coordElem j₂ a₂ u * coordElem j₁ a₁ u := fun u => by
    by_cases h1 : u = j₁ <;> by_cases h2 : u = j₂ <;> simp [coordElem, h1, h2, hjne, hjne.symm]
  have hmem_pt : pt ∈ (nbrs p1).filter fun w => w != base && adj p2 w := by
    simp only [nbrs, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      bne_iff_ne, hadj]
    have hpt1 : p1 ≠ pt := by
      intro h; have := congrArg ι h; rw [hp1, ι.apply_symm_apply, diagSpace_mk_eq_mk_iff] at this
      obtain ⟨d, hd⟩ := this
      let u0 : Fin k := ⟨if j₁.1 ≠ 0 ∧ j₂.1 ≠ 0 then 0 else if j₁.1 ≠ 1 ∧ j₂.1 ≠ 1 then 1 else 2,
        by split_ifs <;> omega⟩
      have hu1 : u0 ≠ j₁ := fun h => by
        have := congrArg Fin.val h; simp only [u0] at this; split_ifs at this <;> omega
      have hu2 : u0 ≠ j₂ := fun h => by
        have := congrArg Fin.val h; simp only [u0] at this; split_ifs at this <;> omega
      have h0 := hd u0; have hj := hd j₂
      simp [coordElem_apply_ne hu1, coordElem_apply_ne hu2] at h0
      simp [coordElem_apply_ne hjne.symm, coordElem_apply_self] at hj
      simp [h0] at hj
      exact ha2 hj
    have hpt2 : p2 ≠ pt := by
      intro h; have := congrArg ι h; rw [hp2, ι.apply_symm_apply, diagSpace_mk_eq_mk_iff] at this
      obtain ⟨d, hd⟩ := this
      let u0 : Fin k := ⟨if j₁.1 ≠ 0 ∧ j₂.1 ≠ 0 then 0 else if j₁.1 ≠ 1 ∧ j₂.1 ≠ 1 then 1 else 2,
        by split_ifs <;> omega⟩
      have hu1 : u0 ≠ j₁ := fun h => by
        have := congrArg Fin.val h; simp only [u0] at this; split_ifs at this <;> omega
      have hu2 : u0 ≠ j₂ := fun h => by
        have := congrArg Fin.val h; simp only [u0] at this; split_ifs at this <;> omega
      have h0 := hd u0; have hj := hd j₁
      simp [coordElem_apply_ne hu1, coordElem_apply_ne hu2] at h0
      simp [coordElem_apply_self, coordElem_apply_ne hjne] at hj
      simp [h0] at hj
      exact ha1 hj
    have hbase_pt : pt ≠ base := by
      intro h; have := congrArg ι h; rw [hbase, ι.apply_symm_apply, diagSpace_mk_eq_mk_iff] at this
      obtain ⟨d, hd⟩ := this
      let u0 : Fin k := ⟨if j₁.1 ≠ 0 ∧ j₂.1 ≠ 0 then 0 else if j₁.1 ≠ 1 ∧ j₂.1 ≠ 1 then 1 else 2,
        by split_ifs <;> omega⟩
      have hu1 : u0 ≠ j₁ := fun h => by
        have := congrArg Fin.val h; simp only [u0] at this; split_ifs at this <;> omega
      have hu2 : u0 ≠ j₂ := fun h => by
        have := congrArg Fin.val h; simp only [u0] at this; split_ifs at this <;> omega
      have h0 := hd u0; have hj := hd j₁
      simp [coordElem_apply_ne hu1, coordElem_apply_ne hu2] at h0
      simp [coordElem_apply_self, coordElem_apply_ne hjne] at hj
      simp [h0] at hj
      exact ha1 hj
    refine ⟨⟨fun h => hpt1 (ι.injective h), j₂, ?_⟩, hbase_pt,
      fun h => hpt2 (ι.injective h), j₁, ?_⟩
    · rw [ι.apply_symm_apply, hp1, sdLine_mk]
      exact ⟨a₂, rfl⟩
    · rw [ι.apply_symm_apply, hp2, sdLine_mk]
      exact ⟨a₁, by congr 1; funext u; simp [mul_assoc, hcomm u]⟩
  have huniq : ∀ w ∈ (nbrs p1).filter fun w => w != base && adj p2 w, w = pt := by
    intro w hw
    simp only [nbrs, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
      bne_iff_ne, hadj] at hw
    obtain ⟨⟨_, r, hr⟩, hwbase, _, s, hs⟩ := hw
    let s₀ := sdPerm (fun u => (b_vec u)⁻¹) (MulEquiv.refl T) 1
    have hs₀_base : s₀ (ι base) = ⟦1⟧ := by
      rw [hbase, sdPerm_mk]; congr 1; funext u; simp
    have hs₀_p1 : s₀ (ι p1) = ⟦coordElem j₁ a₁⟧ := by
      rw [hp1, sdPerm_mk]; congr 1; funext u; simp
    have hs₀_p2 : s₀ (ι p2) = ⟦coordElem j₂ a₂⟧ := by
      rw [hp2, sdPerm_mk]; congr 1; funext u; simp
    have hr' : s₀ (ι w) ∈ sdLine (⟦coordElem j₁ a₁⟧ : DiagSpace T k) r := by
      have hm1 := sdPerm_maps_sdLine (fun u => (b_vec u)⁻¹) (MulEquiv.refl T) 1 (ι p1) r
      simp only [Perm.one_apply, show sdPerm (fun u => (b_vec u)⁻¹) (MulEquiv.refl T) 1 = s₀ from rfl, hs₀_p1] at hm1
      rw [← hm1]
      exact ⟨ι w, hr, rfl⟩
    have hs' : s₀ (ι w) ∈ sdLine (⟦coordElem j₂ a₂⟧ : DiagSpace T k) s := by
      have hm2 := sdPerm_maps_sdLine (fun u => (b_vec u)⁻¹) (MulEquiv.refl T) 1 (ι p2) s
      simp only [Perm.one_apply, show sdPerm (fun u => (b_vec u)⁻¹) (MulEquiv.refl T) 1 = s₀ from rfl, hs₀_p2] at hm2
      rw [← hm2]
      exact ⟨ι w, hs, rfl⟩
    rw [sdLine_mk] at hr' hs'
    obtain ⟨c, hc⟩ := hr'
    obtain ⟨d', hd'⟩ := hs'
    rw [hc, diagSpace_mk_eq_mk_iff] at hd'
    obtain ⟨t₀, ht₀⟩ := hd'
    have heq : ∀ u : Fin k, coordElem j₁ a₁ u * coordElem r c u =
        (coordElem j₂ a₂ u * coordElem s d' u) * t₀⁻¹ := fun u => eq_mul_inv_of_mul_eq (ht₀ u).symm
    obtain ⟨-, hrect⟩ := sd_grid_rectangle_unique_right hk hjne ha1 ha2 heq
    rcases hrect with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, hac, hbd⟩
    · apply ι.injective
      apply s₀.injective
      rw [hc]
      simp [pt, s₀, sdPerm_mk, mul_assoc]
    · exfalso
      apply hwbase
      apply ι.injective
      apply s₀.injective
      rw [hs₀_base, hc]
      congr 1; funext u
      by_cases hu : u = r
      · subst hu; simp [coordElem, hac]
      · simp [coordElem_apply_ne hu]
  have hnd : ((nbrs p1).filter fun w => w != base && adj p2 w).Nodup :=
    ((List.nodup_finRange m).filter _).filter _
  have hsub : (nbrs p1).filter (fun w => w != base && adj p2 w) = [pt] := by
    have h1 : ∀ w, w ∈ (nbrs p1).filter (fun w => w != base && adj p2 w) ↔ w = pt := fun w =>
      ⟨huniq w, fun h => h ▸ hmem_pt⟩
    cases hL : (nbrs p1).filter (fun w => w != base && adj p2 w) with
    | nil => exfalso; exact absurd hmem_pt (by rw [hL]; exact List.not_mem_nil)
    | cons a l =>
      have ha : a = pt := (h1 a).1 (hL ▸ List.mem_cons_self)
      subst ha
      cases l with
      | nil => rfl
      | cons b bs =>
        exfalso
        have hb : b = pt := (h1 b).1 (hL ▸ List.mem_cons_of_mem pt List.mem_cons_self)
        subst hb
        rw [hL] at hnd
        exact (List.nodup_cons.1 hnd).1 List.mem_cons_self
  simp [sqFromNbrs, hsub]

private theorem buildPhiAxesArr_complete {T : Type} [Group T] [Finite T] [DecidableEq T]
    {k m : ℕ} (hk : 5 ≤ k) (h60 : 60 ≤ Nat.card T) (hm : Nat.card T ^ (k - 1) = m)
    {ι : Fin m ≃ DiagSpace T k} {adj : Fin m → Fin m → Bool}
    (hadj : ∀ x y : Fin m, adj x y = true ↔ sdAdj (ι x) (ι y))
    (x₀ : Fin m) (hx₀ : ι x₀ = ⟦1⟧)
    (linePts : Fin k → Fin (Nat.card T) → Fin m)
    (α : Fin k → Fin (Nat.card T) ≃ T)
    (hα0 : ∀ j : Fin k, α j ⟨0, by omega⟩ = 1)
    (hα : ∀ (j : Fin k) (a : Fin (Nat.card T)), ι (linePts j a) = ⟦coordElem j (α j a)⟧) :
    let ht0 : 0 < Nat.card T := by omega
    let nbrs : Fin m → List (Fin m) := fun i => (List.finRange m).filter (adj i)
    ∃ arr : Array (Fin m),
      buildPhiAxesArr m k (Nat.card T) ht0 hk hm adj nbrs x₀ linePts = some arr ∧
      arr.size = m ∧
      ∀ v : Fin (k - 1) → Fin (Nat.card T),
        ι (arr.getD (encodeFin (Nat.card T) k m ht0 hm v).1 x₀) =
          ⟦fun u : Fin k => if h : u.1 = 0 then 1 else α ⟨u.1, by omega⟩ (v ⟨u.1 - 1, by omega⟩)⟧ := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  let t := Nat.card T
  intro ht0 nbrs
  let target : (Fin (k - 1) → Fin t) → DiagSpace T k := fun v =>
    ⟦fun u : Fin k => if h : u.1 = 0 then 1 else α ⟨u.1, by omega⟩ (v ⟨u.1 - 1, by omega⟩)⟧
  let Inv (w : ℕ) (acc : Option (Array (Fin m))) : Prop :=
    ∃ arr, acc = some arr ∧ arr.size = m ∧
      ∀ v : Fin (k - 1) → Fin t, vecWeight t (k - 1) ht0 v < w →
        ι (arr.getD (encodeFin t k m ht0 hm v).1 x₀) = target v
  have houter : ∀ W ≤ k, Inv W ((List.range W).foldl (fun acc w =>
      match acc with
      | none => none
      | some arr => (List.finRange m).foldl
          (fillWeightStep m k t ht0 hk hm adj nbrs x₀ linePts w) (some arr))
      (some (Array.replicate m x₀))) := by
    intro W hWk
    induction W with
    | zero =>
      refine ⟨Array.replicate m x₀, rfl, by simp, fun v hv => by omega⟩
    | succ w ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨arr0, harr0, hsz0, hlt0⟩ := ih (by omega)
      rw [harr0]
      dsimp only
      let InnerInv (done : List (Fin m)) (acc : Option (Array (Fin m))) : Prop :=
        ∃ arr, acc = some arr ∧ arr.size = m ∧
          (∀ v : Fin (k - 1) → Fin t, vecWeight t (k - 1) ht0 v < w →
            ι (arr.getD (encodeFin t k m ht0 hm v).1 x₀) = target v) ∧
          (∀ idx ∈ done, ∀ v : Fin (k - 1) → Fin t,
            encodeFin t k m ht0 hm v = idx → vecWeight t (k - 1) ht0 v = w →
            ι (arr.getD idx.1 x₀) = target v)
      have hinner_fold : ∀ (rest done : List (Fin m)) (acc : Option (Array (Fin m))),
          done.Nodup → rest.Nodup → (∀ x ∈ done, x ∉ rest) →
          InnerInv done acc →
          InnerInv (done ++ rest) (rest.foldl
            (fillWeightStep m k t ht0 hk hm adj nbrs x₀ linePts w) acc) := by
        intro rest
        induction rest with
        | nil =>
          intro done acc _ _ _ hI
          simpa using hI
        | cons idx rest' ih_r =>
          intro done acc hnd_d hnd_r hdisj hI
          rw [List.foldl_cons]
          have hnd_r' : rest'.Nodup := (List.nodup_cons.1 hnd_r).2
          have hidx_not_r : idx ∉ rest' := (List.nodup_cons.1 hnd_r).1
          have hidx_not_d : idx ∉ done := fun hm => hdisj idx hm List.mem_cons_self
          have hnd_d' : (done ++ [idx]).Nodup :=
            List.nodup_append.2 ⟨hnd_d, List.nodup_singleton idx, fun x hx y hy hxy =>
              by rcases List.mem_singleton.1 hy with rfl; exact hidx_not_d (hxy ▸ hx)⟩
          have hdisj' : ∀ x ∈ done ++ [idx], x ∉ rest' := by
            intro x hx
            rcases List.mem_append.1 hx with hx1 | hx2
            · exact fun hxr => hdisj x hx1 (List.mem_cons_of_mem idx hxr)
            · rw [List.mem_singleton.1 hx2]; exact hidx_not_r
          have hstepI : InnerInv (done ++ [idx])
              (fillWeightStep m k t ht0 hk hm adj nbrs x₀ linePts w acc idx) := by
            obtain ⟨arr, rfl, hsz, hlt_w, hdone_w⟩ := hI
            unfold fillWeightStep
            dsimp only
            set v := decodeFin t k m ht0 idx
            have henc : encodeFin t k m ht0 hm v = idx := encodeFin_decodeFin t k m ht0 hm idx
            by_cases hvw : vecWeight t (k - 1) ht0 v ≠ w
            · rw [if_pos hvw]
              refine ⟨arr, rfl, hsz, hlt_w, fun idx' hidx' v' hv' hvw' => ?_⟩
              rcases List.mem_append.1 hidx' with h1 | h2
              · exact hdone_w idx' h1 v' hv' hvw'
              · rw [List.mem_singleton.1 h2] at hv'
                have : v' = v := (encodeFin_bij t k m ht0 hm).1 (hv'.trans henc.symm)
                subst this; exact absurd hvw' hvw
            · rw [if_neg hvw]
              push Not at hvw
              by_cases hw0 : w = 0
              · rw [if_pos hw0]
                refine ⟨arr.set! idx.1 x₀, rfl, by simp [hsz], fun v' hv' => ?_,
                  fun idx' hidx' v' hv' hvw' => ?_⟩
                · omega
                · rcases List.mem_append.1 hidx' with h1 | h2
                  · exfalso
                    have hvne : v' ≠ v := fun h => by
                      have hidx_eq : idx' = idx := by rw [← hv', ← henc, h]
                      subst hidx_eq; exact hidx_not_d h1
                    have hv0 : ∀ j, v' j = ⟨0, ht0⟩ := fun j => by
                      by_contra hj
                      have hc : 0 < vecWeight t (k - 1) ht0 v' := by
                        rw [vecWeight, List.countP_pos_iff]
                        exact ⟨j, List.mem_finRange j, decide_eq_true hj⟩
                      omega
                    have hv0' : ∀ j, v j = ⟨0, ht0⟩ := fun j => by
                      by_contra hj
                      have hc : 0 < vecWeight t (k - 1) ht0 v := by
                        rw [vecWeight, List.countP_pos_iff]
                        exact ⟨j, List.mem_finRange j, decide_eq_true hj⟩
                      omega
                    exact hvne (funext fun j => (hv0 j).trans (hv0' j).symm)
                  · rw [List.mem_singleton.1 h2] at hv' ⊢
                    have hlt_a : idx.1 < arr.size := Nat.lt_of_lt_of_eq idx.2 hsz.symm
                    have hset : (arr.set! idx.1 x₀).getD idx.1 x₀ = x₀ :=
                      rc_array_getD_set!_self arr x₀ x₀ hlt_a
                    rw [hset, hx₀]
                    have hv0 : ∀ j, v' j = ⟨0, ht0⟩ := fun j => by
                      by_contra hj
                      have hc : 0 < vecWeight t (k - 1) ht0 v' := by
                        rw [vecWeight, List.countP_pos_iff]
                        exact ⟨j, List.mem_finRange j, decide_eq_true hj⟩
                      omega
                    have hα0' : ∀ j : Fin k, α j 0 = 1 := fun j => by simpa [t] using hα0 j
                    congr 1; funext u
                    by_cases hu : u.1 = 0
                    · simp [hu]
                    · simp [hu, hv0 _, hα0']
              · rw [if_neg hw0]
                by_cases hw1 : w = 1
                · rw [if_pos hw1]
                  have hexj : ∃ j, (List.finRange (k - 1)).find? (fun j => v j != ⟨0, ht0⟩) = some j := by
                    have hpos : 0 < ((List.finRange (k - 1)).filter fun j => v j != ⟨0, ht0⟩).length := by
                      rw [← List.countP_eq_length_filter]
                      have : (fun j => v j != ⟨0, ht0⟩) = fun j => decide (v j ≠ ⟨0, ht0⟩) := by
                        funext j; by_cases hv : v j = ⟨0, ht0⟩
                        · simp [hv]
                        · exact (bne_iff_ne.2 hv).trans (decide_eq_true hv).symm
                      rw [this]; change 0 < vecWeight t (k - 1) ht0 v; omega
                    obtain ⟨j, hj⟩ := List.length_pos_iff_exists_mem.1 hpos
                    cases hf : (List.finRange (k - 1)).find? (fun j => v j != ⟨0, ht0⟩) with
                    | none =>
                      exfalso
                      have hm := List.mem_filter.1 hj
                      have hnone := List.find?_eq_none.1 hf j hm.1
                      exact hnone hm.2
                    | some j' => exact ⟨j', rfl⟩
                  obtain ⟨j, hj⟩ := hexj
                  rw [hj]
                  dsimp only
                  have hj_ne0 : v j ≠ ⟨0, ht0⟩ := by
                    have := List.find?_some hj; simpa [bne_iff_ne] using this
                  have hj_uniq : ∀ i : Fin (k - 1), i ≠ j → v i = ⟨0, ht0⟩ := by
                    intro i hij
                    by_contra hine
                    have hcard2 : 2 ≤ ((List.finRange (k - 1)).filter fun r => decide (v r ≠ ⟨0, ht0⟩)).length := by
                      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
                      have hsub : {i, j} ⊆ ((List.finRange (k - 1)).filter fun r => decide (v r ≠ ⟨0, ht0⟩)).toFinset := by
                        intro r hr
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                        rcases hr with rfl | rfl <;>
                          exact List.mem_toFinset.2 (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true (by assumption)⟩)
                      have hc2 : ({i, j} : Finset (Fin (k - 1))).card = 2 := Finset.card_pair hij
                      exact hc2 ▸ Finset.card_le_card hsub
                    rw [← List.countP_eq_length_filter] at hcard2
                    change 2 ≤ vecWeight t (k - 1) ht0 v at hcard2
                    omega
                  let pt := linePts ⟨j.1 + 1, by omega⟩ (v j)
                  have hlt_a : idx.1 < arr.size := Nat.lt_of_lt_of_eq idx.2 hsz.symm
                  have hget_ne : ∀ idx' : Fin m, idx' ≠ idx →
                      (arr.set! idx.1 pt).getD idx'.1 x₀ = arr.getD idx'.1 x₀ := fun idx' hne => by
                    have hne1 : idx.1 ≠ idx'.1 := fun h => hne (Fin.ext h.symm)
                    have hlt' : idx'.1 < arr.size := Nat.lt_of_lt_of_eq idx'.2 hsz.symm
                    exact rc_array_getD_set!_ne arr x₀ pt hlt_a hlt' hne1
                  refine ⟨arr.set! idx.1 pt, rfl, by simp [hsz], fun v' hv' => ?_,
                    fun idx' hidx' v' hv' hvw' => ?_⟩
                  · have hne_idx : encodeFin t k m ht0 hm v' ≠ idx := fun h => by
                      have : v' = v := (encodeFin_bij t k m ht0 hm).1 (h.trans henc.symm)
                      subst this; omega
                    rw [hget_ne _ hne_idx]; exact hlt_w v' hv'
                  · rcases List.mem_append.1 hidx' with h1 | h2
                    · have hne_idx : idx' ≠ idx := fun h => by subst h; exact hidx_not_d h1
                      rw [hget_ne idx' hne_idx]; exact hdone_w idx' h1 v' hv' hvw'
                    · rw [List.mem_singleton.1 h2] at hv' ⊢
                      have hv_eq : v' = v := (encodeFin_bij t k m ht0 hm).1 (hv'.trans henc.symm)
                      subst hv_eq
                      have hset : (arr.set! idx.1 pt).getD idx.1 x₀ = pt :=
                        rc_array_getD_set!_self arr x₀ pt hlt_a
                      have hα' : ∀ (j : Fin k) (a : Fin t), ι (linePts j a) = ⟦coordElem j (α j a)⟧ := hα
                      have hα0' : ∀ j : Fin k, α j 0 = 1 := fun j => by simpa [t] using hα0 j
                      rw [hset, hα' ⟨j.1 + 1, by omega⟩ (v j)]
                      congr 1; funext u
                      by_cases hu0 : u.1 = 0
                      · simp [hu0, coordElem, show u ≠ ⟨j.1 + 1, by omega⟩ from fun h => by simp [h] at hu0]
                      · by_cases huj : u = ⟨j.1 + 1, by omega⟩
                        · subst huj; simp [coordElem]
                        · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero hu0
                          have hui : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j := fun h =>
                            huj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; show u.1 = j.1 + 1; omega))
                          simp [hu0, huj, coordElem, hj_uniq _ hui, hα0']
                · rw [if_neg hw1]
                  have hw2 : 2 ≤ w := by omega
                  let nz := (List.finRange (k - 1)).filter fun j => v j != ⟨0, ht0⟩
                  have hnz_len : nz.length = w := by
                    rw [← hvw]; dsimp only [nz, vecWeight]
                    rw [List.countP_eq_length_filter]
                    exact congrArg List.length (List.filter_congr fun j _ => by
                      by_cases hv : v j = ⟨0, ht0⟩
                      · simp [hv]
                      · exact (bne_iff_ne.2 hv).trans (decide_eq_true hv).symm)
                  have hnz_nd : nz.Nodup := (List.nodup_finRange _).filter _
                  obtain ⟨j₁, j₂, rest_nz, hnz⟩ : ∃ j₁ j₂ rest_nz, nz = j₁ :: j₂ :: rest_nz := by
                    cases hnz0 : nz with
                    | nil => rw [hnz0] at hnz_len; simp at hnz_len; omega
                    | cons a l =>
                      cases hl0 : l with
                      | nil => rw [hnz0, hl0] at hnz_len; simp at hnz_len; omega
                      | cons b bs => exact ⟨a, b, bs, rfl⟩
                  have hnz' : ((List.finRange (k - 1)).filter fun j => v j != ⟨0, ht0⟩) = j₁ :: j₂ :: rest_nz := hnz
                  simp only [hnz']
                  have hj1_ne : v j₁ ≠ ⟨0, ht0⟩ := by
                    have h1 : j₁ ∈ nz := hnz ▸ List.mem_cons_self
                    simpa [nz, bne_iff_ne] using (List.mem_filter.1 h1).2
                  have hj2_ne : v j₂ ≠ ⟨0, ht0⟩ := by
                    have h2 : j₂ ∈ nz := hnz ▸ List.mem_cons_of_mem j₁ List.mem_cons_self
                    simpa [nz, bne_iff_ne] using (List.mem_filter.1 h2).2
                  have hj12_ne : j₁ ≠ j₂ := by
                    rw [hnz] at hnz_nd
                    intro h; subst h; exact (List.nodup_cons.1 hnz_nd).1 List.mem_cons_self
                  let vBase : Fin (k - 1) → Fin t := fun j => if j = j₁ ∨ j = j₂ then ⟨0, ht0⟩ else v j
                  let v1 : Fin (k - 1) → Fin t := fun j => if j = j₂ then ⟨0, ht0⟩ else v j
                  let v2 : Fin (k - 1) → Fin t := fun j => if j = j₁ then ⟨0, ht0⟩ else v j
                  have hw_sub : ∀ (P : Fin (k - 1) → Bool),
                      (∀ j, P j = true → v j ≠ ⟨0, ht0⟩) →
                      vecWeight t (k - 1) ht0 (fun j => if P j then ⟨0, ht0⟩ else v j) =
                        w - (List.finRange (k - 1)).countP P := by
                    intro P hP
                    have h1 : ∀ j : Fin (k - 1),
                        decide ((if P j then ⟨0, ht0⟩ else v j) ≠ ⟨0, ht0⟩) =
                        (decide (v j ≠ ⟨0, ht0⟩) && !P j) := by
                      intro j
                      by_cases hp : P j = true
                      · simp [hp]
                      · have hpf : P j = false := Bool.eq_false_iff.2 hp
                        simp [hpf]
                        by_cases hv : v j = 0 <;> simp [hv]
                    simp only [vecWeight, h1]
                    have hsum : ∀ l : List (Fin (k - 1)),
                        (∀ j ∈ l, P j = true → v j ≠ ⟨0, ht0⟩) →
                        l.countP (fun j => decide (v j ≠ ⟨0, ht0⟩) && !P j) + l.countP P =
                          l.countP (fun j => decide (v j ≠ ⟨0, ht0⟩)) := by
                      intro l hl
                      induction l with
                      | nil => simp
                      | cons a l ih =>
                        simp only [List.countP_cons]
                        have ha := hl a List.mem_cons_self
                        have ihl := ih (fun j hj => hl j (List.mem_cons_of_mem a hj))
                        by_cases hpa : P a = true
                        · have hva : decide (v a ≠ ⟨0, ht0⟩) = true := decide_eq_true (ha hpa)
                          simp only [hpa, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                            hva, Nat.add_zero]
                          omega
                        · have hpa' : P a = false := Bool.eq_false_iff.2 hpa
                          simp only [hpa', Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
                            Nat.add_zero]
                          omega
                    have := hsum (List.finRange (k - 1)) (fun j _ => hP j)
                    change _ + _ = vecWeight t (k - 1) ht0 v at this
                    omega
                  have hvBase_w : vecWeight t (k - 1) ht0 vBase < w := by
                    have hc := hw_sub (fun j => decide (j = j₁ ∨ j = j₂)) (fun j hj => by
                      simp only [decide_eq_true_eq] at hj
                      rcases hj with rfl | rfl <;> assumption)
                    have hpos : 0 < (List.finRange (k - 1)).countP (fun j => decide (j = j₁ ∨ j = j₂)) := by
                      rw [List.countP_pos_iff]
                      exact ⟨j₁, List.mem_finRange j₁, decide_eq_true (Or.inl rfl)⟩
                    have hvb_eq : vBase = fun j => if decide (j = j₁ ∨ j = j₂) then ⟨0, ht0⟩ else v j := by
                      funext j; simp [vBase]
                    rw [hvb_eq, hc]; omega
                  have hv1_w : vecWeight t (k - 1) ht0 v1 < w := by
                    have hc := hw_sub (fun j => decide (j = j₂)) (fun j hj => by
                      simp only [decide_eq_true_eq] at hj; subst hj; exact hj2_ne)
                    have hpos : 0 < (List.finRange (k - 1)).countP (fun j => decide (j = j₂)) := by
                      rw [List.countP_pos_iff]; exact ⟨j₂, List.mem_finRange j₂, decide_eq_true rfl⟩
                    have hv1_eq : v1 = fun j => if decide (j = j₂) then ⟨0, ht0⟩ else v j := by
                      funext j; simp [v1]
                    rw [hv1_eq, hc]; omega
                  have hv2_w : vecWeight t (k - 1) ht0 v2 < w := by
                    have hc := hw_sub (fun j => decide (j = j₁)) (fun j hj => by
                      simp only [decide_eq_true_eq] at hj; subst hj; exact hj1_ne)
                    have hpos : 0 < (List.finRange (k - 1)).countP (fun j => decide (j = j₁)) := by
                      rw [List.countP_pos_iff]; exact ⟨j₁, List.mem_finRange j₁, decide_eq_true rfl⟩
                    have hv2_eq : v2 = fun j => if decide (j = j₁) then ⟨0, ht0⟩ else v j := by
                      funext j; simp [v2]
                    rw [hv2_eq, hc]; omega
                  let b_vec : Fin k → T := fun u =>
                    if h : u.1 = 0 then 1
                    else α ⟨u.1, by omega⟩ (vBase ⟨u.1 - 1, by omega⟩)
                  let j1' : Fin k := ⟨j₁.1 + 1, by omega⟩
                  let j2' : Fin k := ⟨j₂.1 + 1, by omega⟩
                  let a1 : T := α j1' (v j₁)
                  let a2 : T := α j2' (v j₂)
                  have hjne' : j1' ≠ j2' := fun h => hj12_ne (Fin.ext (by
                    have := congrArg Fin.val h; simp [j1', j2'] at this; exact this))
                  have ha1 : a1 ≠ 1 := fun h => hj1_ne ((α j1').injective (h.trans (hα0 j1').symm))
                  have ha2 : a2 ≠ 1 := fun h => hj2_ne ((α j2').injective (h.trans (hα0 j2').symm))
                  have hbase_eq : ι (arr.getD (encodeFin t k m ht0 hm vBase).1 x₀) = ⟦b_vec⟧ :=
                    hlt_w vBase hvBase_w
                  have hα0' : ∀ j : Fin k, α j 0 = 1 := fun j => by simpa [t] using hα0 j
                  have hp1_eq : ι (arr.getD (encodeFin t k m ht0 hm v1).1 x₀) =
                      ⟦fun u => b_vec u * coordElem j1' a1 u⟧ := by
                    rw [hlt_w v1 hv1_w]
                    dsimp only [target]
                    congr 1; funext u
                    by_cases hu0 : u.1 = 0
                    · simp [b_vec, hu0, coordElem, show u ≠ j1' from fun h => by simp [h, j1'] at hu0]
                    · by_cases huj : u = j1'
                      · subst huj
                        have hne2 : j₁ ≠ j₂ := hj12_ne
                        simp [b_vec, vBase, v1, j1', a1, hα0', coordElem, hne2]
                      · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero hu0
                        have hu_j1 : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j₁ := fun h =>
                          huj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; show u.1 = j₁.1 + 1; omega))
                        by_cases hu_j2 : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) = j₂
                        · simp [b_vec, vBase, v1, hu0, hu_j2, hα0', coordElem, huj]
                        · simp [b_vec, vBase, v1, hu0, hu_j1, hu_j2, coordElem, huj]
                  have hp2_eq : ι (arr.getD (encodeFin t k m ht0 hm v2).1 x₀) =
                      ⟦fun u => b_vec u * coordElem j2' a2 u⟧ := by
                    rw [hlt_w v2 hv2_w]
                    dsimp only [target]
                    congr 1; funext u
                    by_cases hu0 : u.1 = 0
                    · simp [b_vec, hu0, coordElem, show u ≠ j2' from fun h => by simp [h, j2'] at hu0]
                    · by_cases huj : u = j2'
                      · subst huj
                        have hne2 : j₂ ≠ j₁ := hj12_ne.symm
                        simp [b_vec, vBase, v2, j2', a2, hα0', coordElem, hne2]
                      · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero hu0
                        have hu_j2 : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j₂ := fun h =>
                          huj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; show u.1 = j₂.1 + 1; omega))
                        by_cases hu_j1 : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) = j₁
                        · simp [b_vec, vBase, v2, hu0, hu_j1, hα0', coordElem, huj]
                        · simp [b_vec, vBase, v2, hu0, hu_j1, hu_j2, coordElem, huj]
                  have hsq := sqFromNbrs_complete hk hadj b_vec hjne' ha1 ha2 hbase_eq hp1_eq hp2_eq
                  change InnerInv (done ++ [idx])
                    (match sqFromNbrs adj nbrs (arr.getD (encodeFin t k m ht0 hm vBase).1 x₀)
                        (arr.getD (encodeFin t k m ht0 hm v1).1 x₀)
                        (arr.getD (encodeFin t k m ht0 hm v2).1 x₀) with
                    | none => none
                    | some pt => some (arr.set! idx.1 pt))
                  rw [hsq]
                  dsimp only
                  let pt := ι.symm ⟦fun u => b_vec u * coordElem j1' a1 u * coordElem j2' a2 u⟧
                  have hlt_a : idx.1 < arr.size := Nat.lt_of_lt_of_eq idx.2 hsz.symm
                  have hget_ne : ∀ idx' : Fin m, idx' ≠ idx →
                      (arr.set! idx.1 pt).getD idx'.1 x₀ = arr.getD idx'.1 x₀ := fun idx' hne => by
                    have hne1 : idx.1 ≠ idx'.1 := fun h => hne (Fin.ext h.symm)
                    have hlt' : idx'.1 < arr.size := Nat.lt_of_lt_of_eq idx'.2 hsz.symm
                    exact rc_array_getD_set!_ne arr x₀ pt hlt_a hlt' hne1
                  refine ⟨arr.set! idx.1 pt, rfl, by simp [hsz], fun v' hv' => ?_,
                    fun idx' hidx' v' hv' hvw' => ?_⟩
                  · have hne_idx : encodeFin t k m ht0 hm v' ≠ idx := fun h => by
                      have : v' = v := (encodeFin_bij t k m ht0 hm).1 (h.trans henc.symm)
                      subst this; omega
                    rw [hget_ne _ hne_idx]; exact hlt_w v' hv'
                  · rcases List.mem_append.1 hidx' with h1 | h2
                    · have hne_idx : idx' ≠ idx := fun h => by subst h; exact hidx_not_d h1
                      rw [hget_ne idx' hne_idx]; exact hdone_w idx' h1 v' hv' hvw'
                    · rw [List.mem_singleton.1 h2] at hv' ⊢
                      have hv_eq : v' = v := (encodeFin_bij t k m ht0 hm).1 (hv'.trans henc.symm)
                      subst hv_eq
                      have hset : (arr.set! idx.1 pt).getD idx.1 x₀ = pt :=
                        rc_array_getD_set!_self arr x₀ pt hlt_a
                      rw [hset, ι.apply_symm_apply]
                      congr 1; funext u
                      by_cases hu0 : u.1 = 0
                      · have hu1 : u ≠ j1' := fun h => by simp [h, j1'] at hu0
                        have hu2 : u ≠ j2' := fun h => by simp [h, j2'] at hu0
                        simp [b_vec, hu0, coordElem_apply_ne hu1, coordElem_apply_ne hu2]
                      · by_cases huj1 : u = j1'
                        · subst huj1
                          simp [b_vec, vBase, j1', a1, hα0', coordElem_apply_self,
                            coordElem_apply_ne hjne']
                        · by_cases huj2 : u = j2'
                          · subst huj2
                            simp [b_vec, vBase, j2', a2, hα0', coordElem_apply_self,
                              coordElem_apply_ne hjne'.symm]
                          · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero hu0
                            have hu_j1 : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j₁ := fun h =>
                              huj1 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; show u.1 = j₁.1 + 1; omega))
                            have hu_j2 : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j₂ := fun h =>
                              huj2 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; show u.1 = j₂.1 + 1; omega))
                            simp [b_vec, vBase, hu0, hu_j1, hu_j2,
                              coordElem_apply_ne huj1, coordElem_apply_ne huj2]
          simpa [List.append_assoc] using ih_r (done ++ [idx]) _ hnd_d' hnd_r' hdisj' hstepI
      have hfin := hinner_fold (List.finRange m) [] (some arr0) List.nodup_nil
        (List.nodup_finRange m) (fun _ h => absurd h List.not_mem_nil)
        ⟨arr0, rfl, hsz0, hlt0, fun _ h => absurd h List.not_mem_nil⟩
      obtain ⟨arr1, harr1, hsz1, hlt1, hdone1⟩ := hfin
      refine ⟨arr1, harr1, hsz1, fun v hv => ?_⟩
      by_cases hvw : vecWeight t (k - 1) ht0 v < w
      · exact hlt1 v hvw
      · have hveq : vecWeight t (k - 1) ht0 v = w := by omega
        exact hdone1 (encodeFin t k m ht0 hm v) (by simp [List.mem_finRange]) v rfl hveq
  obtain ⟨arr, harr, hsz, hres⟩ := houter k le_rfl
  refine ⟨arr, ?_, hsz, fun v => ?_⟩
  · dsimp only [buildPhiAxesArr]; exact harr
  · exact hres v (by
      have hle : vecWeight t (k - 1) ht0 v ≤ k - 1 := by
        rw [vecWeight]
        exact List.countP_le_length.trans (by simp)
      omega)

private theorem sdAdj_map_mulEquiv {T₁ T₂ : Type*} [Group T₁] [Group T₂] {k : ℕ}
    (e : T₁ ≃* T₂) (x₁ x₂ : Fin k → T₁) :
    sdAdj (⟦fun u => e (x₁ u)⟧ : DiagSpace T₂ k) ⟦fun u => e (x₂ u)⟧ ↔
      sdAdj (⟦x₁⟧ : DiagSpace T₁ k) ⟦x₂⟧ := by
  have heq : ∀ x y : Fin k → T₁,
      (⟦fun u => e (x u)⟧ : DiagSpace T₂ k) = ⟦fun u => e (y u)⟧ ↔
        (⟦x⟧ : DiagSpace T₁ k) = ⟦y⟧ := fun x y => by
    rw [diagSpace_mk_eq_mk_iff, diagSpace_mk_eq_mk_iff]
    constructor
    · rintro ⟨d₂, hd₂⟩
      refine ⟨e.symm d₂, fun u => e.injective ?_⟩
      simpa using hd₂ u
    · rintro ⟨d₁, hd₁⟩
      refine ⟨e d₁, fun u => by simpa [← map_mul] using congrArg e (hd₁ u)⟩
  constructor
  · rintro ⟨hne, i, c₂, hc₂⟩
    refine ⟨fun h => hne ((heq x₁ x₂).2 h), i, e.symm c₂, ?_⟩
    have hfun : (fun u => e ((x₁ * coordElem i (e.symm c₂)) u)) =
        (fun u => e (x₁ u) * coordElem i c₂ u) := by
      funext u; by_cases hu : u = i <;> simp [coordElem, hu]
    exact ((heq (x₁ * coordElem i (e.symm c₂)) x₂).1 (by rw [hfun]; exact hc₂.symm)).symm
  · rintro ⟨hne, i, c₁, hc₁⟩
    refine ⟨fun h => hne ((heq x₁ x₂).1 h), i, e c₁, ?_⟩
    have hfun : (fun u => e (x₁ u) * coordElem i (e c₁) u) =
        (fun u => e ((x₁ * coordElem i c₁) u)) := by
      funext u; by_cases hu : u = i <;> simp [coordElem, hu]
    rw [hfun]
    exact ((heq (x₁ * coordElem i c₁) x₂).2 hc₁.symm).symm

private theorem mulEquiv_isSimpleGroup {T₁ T₂ : Type*} [Group T₁] [Group T₂]
    (e : T₁ ≃* T₂) (h : IsSimpleGroup T₂) : IsSimpleGroup T₁ := by
  letI : Nontrivial T₁ := ⟨⟨e.symm 1, e.symm (exists_ne (1 : T₂)).choose,
    fun heq => (exists_ne (1 : T₂)).choose_spec (e.symm.injective heq).symm⟩⟩
  refine ⟨fun N hN => ?_⟩
  let N₂ : Subgroup T₂ := N.map e.toMonoidHom
  haveI hN₂ : N₂.Normal := hN.map e.toMonoidHom e.surjective
  rcases h.eq_bot_or_eq_top_of_normal N₂ with hbot | htop
  · left
    rw [eq_bot_iff]
    intro x hx
    have hx2 : e x ∈ N₂ := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hx2
    exact e.injective (by simpa using hx2)
  · right
    rw [eq_top_iff]
    intro x _
    have hx2 : e x ∈ N₂ := htop ▸ Subgroup.mem_top (e x)
    obtain ⟨y, hy, hyx⟩ := hx2
    exact e.injective hyx ▸ hy

set_option maxHeartbeats 400000 in
theorem sdTryRecoverPure_complete {T : Type} [Group T] [Finite T] [DecidableEq T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ a b : T, a * b ≠ b * a)
    {k m : ℕ} (hk : 5 ≤ k) (h60 : 60 ≤ Nat.card T) (h2tk : 2 * Nat.card T < k)
    (hm : Nat.card T ^ (k - 1) = m)
    {ι : Fin m ≃ DiagSpace T k} {adj : Fin m → Fin m → Bool}
    (hadj : ∀ x y : Fin m, adj x y = true ↔ sdAdj (ι x) (ι y)) :
    let nbrs : Fin m → List (Fin m) := fun i => (List.finRange m).filter (adj i)
    ∃ rec : SDRecovery m,
      sdTryRecoverPure m k (Nat.card T) h60 hk h2tk hm adj nbrs = some rec := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  let t := Nat.card T
  have ht0 : 0 < t := by change 0 < Nat.card T; omega
  have hm0 : 0 < m := hm ▸ Nat.pow_pos ht0
  intro nbrs
  let x₀ : Fin m := ⟨0, hm0⟩
  obtain ⟨⟨s₀, hs₀⟩, hq₀⟩ := (sdSocle_transitive k).exists_smul_eq (ι x₀) (⟦1⟧ : DiagSpace T k)
  let e_soc : Perm (DiagSpace T k) := s₀
  let ι' : Fin m ≃ DiagSpace T k := ι.trans e_soc
  have hx₀' : ι' x₀ = ⟦1⟧ := by simpa [ι', e_soc] using hq₀
  have hadj' : ∀ x y : Fin m, adj x y = true ↔ sdAdj (ι' x) (ι' y) := fun x y => by
    obtain ⟨f, rfl⟩ := hs₀
    dsimp only [ι', e_soc]
    rw [Equiv.trans_apply, Equiv.trans_apply]
    change adj x y = true ↔ sdAdj (sdPerm f (MulEquiv.refl T) 1 (ι x)) (sdPerm f (MulEquiv.refl T) 1 (ι y))
    rw [sdPerm_preserves_sdAdj]
    exact hadj x y
  obtain ⟨hu_len, hlines_len, hline_props, τ, hτ⟩ := sd_lines0_spec hk h60 hm hadj' x₀
  dsimp only at hu_len hlines_len hline_props hτ
  let e_perm : Perm (DiagSpace T k) := sdPerm (fun _ => 1) (MulEquiv.refl T) τ⁻¹
  let ι'' : Fin m ≃ DiagSpace T k := ι'.trans e_perm
  have hx₀'' : ι'' x₀ = ⟦1⟧ := by
    dsimp only [ι'']
    rw [Equiv.trans_apply, hx₀']
    simp only [e_perm, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, _root_.inv_one]
    congr 1; funext i; simp
  have hadj'' : ∀ x y : Fin m, adj x y = true ↔ sdAdj (ι'' x) (ι'' y) := fun x y => by
    simp only [ι'', Equiv.trans_apply]
    dsimp only [e_perm]
    rw [sdPerm_preserves_sdAdj]
    exact hadj' x y
  let lines0 := dedupFirst ((nbrs x₀).map (lineFromAdj m adj x₀))
  have hlines0_len : lines0.length = k := hlines_len
  have hτ_aligned : ∀ (j : Fin k) (y : Fin m),
      y ∈ lines0.get ⟨j.1, hlines0_len ▸ j.2⟩ ↔
        ι'' y ∈ sdLine (ι'' x₀) j := by
    intro j y
    rw [hτ j y, hx₀', hx₀'']
    dsimp only [ι'']
    rw [Equiv.trans_apply, sdLine_mk, sdLine_mk]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      change e_perm (e_soc (ι y)) = _
      rw [hc]
      simp only [e_perm, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, _root_.inv_one,
        inv_inv, one_mul, mul_one]
      congr 1; funext u
      by_cases hu : u = j
      · subst hu; simp [coordElem]
      · simp [coordElem, hu, τ.injective.eq_iff]
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hc' : e_perm (⟦coordElem (τ j) c⟧ : DiagSpace T k) = ⟦coordElem j c⟧ := by
        simp only [e_perm, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, _root_.inv_one,
          inv_inv, one_mul, mul_one]
        congr 1; funext u
        by_cases hu : u = j
        · subst hu; simp [coordElem]
        · simp [coordElem, hu, τ.injective.eq_iff]
      have h1_mul : (fun u => (1 : Fin k → T) u * coordElem (τ j) c u) = coordElem (τ j) c := by
        funext u; simp
      have h2_mul : (fun u => (1 : Fin k → T) u * coordElem j c u) = coordElem j c := by
        funext u; simp
      rw [h1_mul]
      rw [h2_mul] at hc
      exact e_perm.injective (hc.trans hc'.symm)
  let linePts : Fin k → Fin t → Fin m := fun j a =>
    let L := lines0.get ⟨j.1, hlines0_len ▸ j.2⟩
    let pts := x₀ :: L.filter (· != x₀)
    pts.getD a.1 x₀
  have hpts_nodup : ∀ j : Fin k, (x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀)).Nodup := by
    intro j
    set L := lines0.get ⟨j.1, hlines0_len ▸ j.2⟩
    have hL_mem : L ∈ lines0 := List.get_mem lines0 ⟨j.1, hlines0_len ▸ j.2⟩
    have hL_in : L ∈ (nbrs x₀).map (lineFromAdj m adj x₀) := (mem_dedupFirst _ _).1 hL_mem
    obtain ⟨u, _, huL⟩ := List.mem_map.1 hL_in
    have hL_nd : L.Nodup := by rw [← huL]; exact (List.nodup_finRange m).filter _
    refine List.nodup_cons.2 ⟨?_, hL_nd.filter _⟩
    simp [List.mem_filter]
  have hpts_mem_iff : ∀ (j : Fin k) (y : Fin m),
      y ∈ x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀) ↔
        y ∈ lines0.get ⟨j.1, hlines0_len ▸ j.2⟩ := by
    intro j y
    have hx₀_L : x₀ ∈ lines0.get ⟨j.1, hlines0_len ▸ j.2⟩ := (hline_props _ (List.get_mem lines0 _)).2
    simp only [List.get_eq_getElem] at hx₀_L ⊢
    simp only [List.mem_cons, List.mem_filter, bne_iff_ne]
    constructor
    · rintro (rfl | ⟨hy, _⟩); exact hx₀_L; exact hy
    · intro hy; by_cases h : y = x₀; exact Or.inl h; exact Or.inr ⟨hy, h⟩
  have hpts_len : ∀ j : Fin k, (x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀)).length = t := by
    intro j
    rw [← List.toFinset_card_of_nodup (hpts_nodup j)]
    have heq : (x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀)).toFinset =
        (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).toFinset := by
      ext y; simp only [List.mem_toFinset]; exact hpts_mem_iff j y
    have hL_mem : lines0.get ⟨j.1, hlines0_len ▸ j.2⟩ ∈ lines0 := List.get_mem lines0 ⟨j.1, hlines0_len ▸ j.2⟩
    have hL_in : lines0.get ⟨j.1, hlines0_len ▸ j.2⟩ ∈ (nbrs x₀).map (lineFromAdj m adj x₀) := (mem_dedupFirst _ _).1 hL_mem
    obtain ⟨u, _, huL⟩ := List.mem_map.1 hL_in
    have hL_nd : (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).Nodup := by rw [← huL]; exact (List.nodup_finRange m).filter _
    rw [heq, List.toFinset_card_of_nodup hL_nd]
    exact (hline_props _ hL_mem).1
  have hlinePts_mem : ∀ (j : Fin k) (a : Fin t), ι'' (linePts j a) ∈ sdLine (⟦1⟧ : DiagSpace T k) j := by
    intro j a
    have hmem_pts : linePts j a ∈ x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀) := by
      change (x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀)).getD a.1 x₀ ∈ _
      rw [List.getD_eq_getElem _ _ (by rw [hpts_len j]; exact a.2)]
      exact List.getElem_mem _
    rw [← hx₀'']
    exact (hτ_aligned j (linePts j a)).1 ((hpts_mem_iff j _).1 hmem_pts)
  have hlinePts_inj : ∀ j : Fin k, Function.Injective (linePts j) := by
    intro j a₁ a₂ heq
    have h1 : (x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀)).get ⟨a₁.1, by rw [hpts_len j]; exact a₁.2⟩ =
        (x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀)).get ⟨a₂.1, by rw [hpts_len j]; exact a₂.2⟩ := by
      dsimp only [linePts] at heq
      rw [List.getD_eq_getElem _ _ (by rw [hpts_len j]; exact a₁.2),
        List.getD_eq_getElem _ _ (by rw [hpts_len j]; exact a₂.2)] at heq
      exact heq
    exact Fin.ext (congrArg (Fin.val : Fin (x₀ :: (lines0.get ⟨j.1, hlines0_len ▸ j.2⟩).filter (· != x₀)).length → ℕ)
      ((List.Nodup.get_inj_iff (hpts_nodup j)).1 h1))
  have hcoord_inj : ∀ j : Fin k, Function.Injective (fun c : T => (⟦coordElem j c⟧ : DiagSpace T k)) := by
    intro j c₁ c₂ heq
    rw [diagSpace_mk_eq_mk_iff] at heq
    obtain ⟨d, hd⟩ := heq
    let u0 : Fin k := ⟨if j.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
    have hu0 : u0 ≠ j := fun h => by
      have := congrArg Fin.val h; simp [u0] at this; split_ifs at this <;> omega
    have hd1 : d = 1 := by
      have := hd u0; simp [coordElem_apply_ne hu0] at this; exact this.symm
    have hj := hd j
    simpa [coordElem_apply_self, hd1] using hj.symm
  let toLineElt : ∀ (j : Fin k) (a : Fin t), T := fun j a =>
    Classical.choose (by have h := hlinePts_mem j a; rwa [sdLine_mk] at h)
  have htoLineElt_spec : ∀ (j : Fin k) (a : Fin t),
      ι'' (linePts j a) = ⟦coordElem j (toLineElt j a)⟧ := fun j a => by
    have hs := Classical.choose_spec (by have h := hlinePts_mem j a; rwa [sdLine_mk] at h)
    refine hs.trans ?_
    dsimp only [toLineElt]; congr 1; funext u; simp
  have htoLineElt_inj : ∀ j : Fin k, Function.Injective (toLineElt j) := by
    intro j a₁ a₂ heq
    apply hlinePts_inj j
    apply ι''.injective
    rw [htoLineElt_spec, htoLineElt_spec, heq]
  have htoLineElt_bij : ∀ j : Fin k, Function.Bijective (toLineElt j) := fun j =>
    (Fintype.bijective_iff_injective_and_card (toLineElt j)).2
      ⟨htoLineElt_inj j, by rw [Fintype.card_fin]; change Nat.card T = Fintype.card T; rw [Nat.card_eq_fintype_card]⟩
  let α : Fin k → Fin t ≃ T := fun j => Equiv.ofBijective (toLineElt j) (htoLineElt_bij j)
  have hα0 : ∀ j : Fin k, α j ⟨0, ht0⟩ = 1 := fun j => by
    apply hcoord_inj j
    have h0 : linePts j ⟨0, ht0⟩ = x₀ := by simp [linePts, List.getD]
    change ⟦coordElem j (toLineElt j ⟨0, ht0⟩)⟧ = ⟦coordElem j 1⟧
    rw [← htoLineElt_spec j ⟨0, ht0⟩, h0, hx₀'']
    congr 1; funext u; by_cases hu : u = j <;> simp [coordElem, hu]
  have hα : ∀ (j : Fin k) (a : Fin t), ι'' (linePts j a) = ⟦coordElem j (α j a)⟧ :=
    htoLineElt_spec
  obtain ⟨phiAxesArr, hphiAxes_eq, hphiAxes_sz, hphiAxes_spec⟩ :=
    buildPhiAxesArr_complete hk h60 hm hadj'' x₀ hx₀'' linePts α hα0 hα
  have hphiAxes_inj : Function.Injective fun idx : Fin m => phiAxesArr.getD idx.1 x₀ := by
    intro idx₁ idx₂ heq
    have hι : ι'' (phiAxesArr.getD idx₁.1 x₀) = ι'' (phiAxesArr.getD idx₂.1 x₀) := congrArg ι'' heq
    have h1 := hphiAxes_spec (decodeFin t k m ht0 idx₁)
    have h2 := hphiAxes_spec (decodeFin t k m ht0 idx₂)
    rw [encodeFin_decodeFin] at h1 h2
    rw [h1, h2, diagSpace_mk_eq_mk_iff] at hι
    obtain ⟨d, hd⟩ := hι
    have hd1 : d = 1 := by simpa using (hd ⟨0, by omega⟩).symm
    have hv_eq : decodeFin t k m ht0 idx₁ = decodeFin t k m ht0 idx₂ := by
      funext j
      have hj := hd ⟨j.1 + 1, by omega⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hd1, mul_one] at hj
      have hj' : (α ⟨j.1 + 1, by omega⟩) (decodeFin t k m ht0 idx₁ j) =
          (α ⟨j.1 + 1, by omega⟩) (decodeFin t k m ht0 idx₂ j) := by
        have hjj : (⟨j.1 + 1 - 1, by omega⟩ : Fin (k - 1)) = j := Fin.ext (Nat.add_sub_cancel j.1 1)
        simpa only [hjj] using hj.symm
      exact (α ⟨j.1 + 1, by omega⟩).injective hj'
    rw [← encodeFin_decodeFin t k m ht0 hm idx₁, ← encodeFin_decodeFin t k m ht0 hm idx₂, hv_eq]
  have hphiAxes_bij := (Finite.injective_iff_bijective).1 hphiAxes_inj
  let invAxesArr := invertFinArr m x₀ phiAxesArr
  have hinvAxes := invertFinArr_spec x₀ phiAxesArr hphiAxes_inj
  have hchkAxes : checkBij m hm0 phiAxesArr invAxesArr = true := by
    rw [checkBij]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_imp_iff]
    refine ⟨⟨hphiAxes_sz, hinvAxes.1⟩, fun x => ?_⟩
    obtain ⟨y, hy⟩ := hphiAxes_bij.2 x
    exact ⟨by rw [← hy, hinvAxes.2 y], hinvAxes.2 x⟩
  let alignFn : Fin (k - 1) → Fin t → Fin t := fun j a =>
    let qa := linePts ⟨0, by omega⟩ a
    let va := decodeFin t k m ht0 (invAxesArr.getD qa.1 x₀)
    va j
  let β : Fin t ≃ T :=
    { toFun := fun a => (α ⟨0, by omega⟩ a)⁻¹
      invFun := fun c => (α ⟨0, by omega⟩).symm c⁻¹
      left_inv := fun a => by simp
      right_inv := fun c => by simp }
  have hβ0 : β ⟨0, ht0⟩ = 1 := by
    have h0 : (α ⟨0, by omega⟩) 0 = 1 := hα0 ⟨0, by omega⟩
    simp [β, h0]
  have halign : ∀ (j : Fin (k - 1)) (a : Fin t),
      α ⟨j.1 + 1, by omega⟩ (alignFn j a) = β a := by
    intro j a
    let qa := linePts ⟨0, by omega⟩ a
    let va := decodeFin t k m ht0 (invAxesArr.getD qa.1 x₀)
    have hva_back : phiAxesArr.getD (encodeFin t k m ht0 hm va).1 x₀ = qa := by
      simp only [va, encodeFin_decodeFin]
      obtain ⟨y, hy⟩ := hphiAxes_bij.2 qa
      rw [← hy, hinvAxes.2 y]
    have hq_lhs := hphiAxes_spec va
    rw [hva_back, hα ⟨0, by omega⟩ a, diagSpace_mk_eq_mk_iff] at hq_lhs
    obtain ⟨d, hd⟩ := hq_lhs
    have hd0 : d = (α ⟨0, by omega⟩ a)⁻¹ := by
      have h0 := hd ⟨0, by omega⟩
      simp only [↓reduceDIte, coordElem_apply_self] at h0
      exact eq_inv_of_mul_eq_one_right h0.symm
    have hj := hd ⟨j.1 + 1, by omega⟩
    have hne0 : (⟨j.1 + 1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta, coordElem_apply_ne hne0, one_mul] at hj
    exact hj.trans hd0
  let phiArr : Array (Fin m) :=
    ((List.finRange m).map fun idx =>
      let w := decodeFin t k m ht0 idx
      let v := fun j => alignFn j (w j)
      phiAxesArr.getD (encodeFin t k m ht0 hm v).1 x₀).toArray
  have hphiArr_sz : phiArr.size = m := by simp [phiArr]
  have hphiArr_spec : ∀ w : Fin (k - 1) → Fin t,
      ι'' (phiArr.getD (encodeFin t k m ht0 hm w).1 x₀) =
        ⟦fun u : Fin k => if h : u.1 = 0 then 1 else β (w ⟨u.1 - 1, by omega⟩)⟧ := by
    intro w
    let idx := encodeFin t k m ht0 hm w
    have hget : phiArr.getD idx.1 x₀ =
        phiAxesArr.getD (encodeFin t k m ht0 hm fun j => alignFn j (w j)).1 x₀ := by
      rw [array_getD_eq_getElem_of_lt _ _ (by rw [hphiArr_sz]; exact idx.2)]
      simp [phiArr, Fin.eta, idx, decodeFin_encodeFin]
    rw [hget, hphiAxes_spec]
    congr 1; funext u
    by_cases hu0 : u.1 = 0
    · simp [hu0]
    · simp only [hu0, ↓reduceDIte]
      have hu_eq : (⟨(u.1 - 1) + 1, by omega⟩ : Fin k) = ⟨u.1, u.2⟩ := Fin.ext (by simp; omega)
      rw [← halign ⟨u.1 - 1, by omega⟩ (w ⟨u.1 - 1, by omega⟩), hu_eq]
  have hphiArr_inj : Function.Injective fun idx : Fin m => phiArr.getD idx.1 x₀ := by
    intro idx₁ idx₂ heq
    have hι := congrArg ι'' heq
    have h1 := hphiArr_spec (decodeFin t k m ht0 idx₁)
    have h2 := hphiArr_spec (decodeFin t k m ht0 idx₂)
    rw [encodeFin_decodeFin] at h1 h2
    rw [h1, h2, diagSpace_mk_eq_mk_iff] at hι
    obtain ⟨d, hd⟩ := hι
    have hd1 : d = 1 := (by simpa using hd ⟨0, by omega⟩ : 1 = d).symm
    have hw : decodeFin t k m ht0 idx₁ = decodeFin t k m ht0 idx₂ := by
      funext j
      have hj := hd ⟨j.1 + 1, by omega⟩
      have hjj : (⟨j.1 + 1 - 1, by omega⟩ : Fin (k - 1)) = j := Fin.ext (Nat.add_sub_cancel j.1 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hjj, hd1, mul_one] at hj
      exact β.injective hj.symm
    rw [← encodeFin_decodeFin t k m ht0 hm idx₁, ← encodeFin_decodeFin t k m ht0 hm idx₂, hw]
  have hphiArr_bij := (Finite.injective_iff_bijective).1 hphiArr_inj
  let phiInvArr := invertFinArr m x₀ phiArr
  have hinvPhi := invertFinArr_spec x₀ phiArr hphiArr_inj
  have hchkPhi : checkBij m hm0 phiArr phiInvArr = true := by
    rw [checkBij]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_imp_iff]
    refine ⟨⟨hphiArr_sz, hinvPhi.1⟩, fun x => ?_⟩
    obtain ⟨y, hy⟩ := hphiArr_bij.2 x
    exact ⟨by rw [← hy, hinvPhi.2 y], hinvPhi.2 x⟩
  let phiInvFn : Fin m → Fin (k - 1) → Fin t := fun x =>
    decodeFin t k m ht0 (phiInvArr.getD x.1 x₀)
  have hphi_cancel : ∀ w : Fin (k - 1) → Fin t,
      phiInvFn (phiArr.getD (encodeFin t k m ht0 hm w).1 x₀) = w := fun w => by
    simp only [phiInvFn]
    rw [hinvPhi.2 (encodeFin t k m ht0 hm w), decodeFin_encodeFin]
  have hι_phiInv : ∀ x : Fin m,
      ι'' x = ⟦fun u : Fin k => if h : u.1 = 0 then 1 else β (phiInvFn x ⟨u.1 - 1, by omega⟩)⟧ := by
    intro x
    obtain ⟨idx, hidx⟩ := hphiArr_bij.2 x
    dsimp only at hidx
    have hidx' : encodeFin t k m ht0 hm (decodeFin t k m ht0 idx) = idx := encodeFin_decodeFin t k m ht0 hm idx
    have hx_eq : x = phiArr.getD (encodeFin t k m ht0 hm (decodeFin t k m ht0 idx)).1 x₀ := by
      rw [hidx']; exact hidx.symm
    rw [hx_eq, hphiArr_spec, hphi_cancel]
  let j0 : Fin (k - 1) := ⟨0, by omega⟩
  let j1 : Fin (k - 1) := ⟨1, by omega⟩
  let j2 : Fin (k - 1) := ⟨2, by omega⟩
  let e0 : Fin t := ⟨0, ht0⟩
  let mulT : Fin t → Fin t → Fin t := fun b a =>
    if b == e0 then a
    else if a == e0 then b
    else
      let y := phiArr.getD (encodeFin t k m ht0 hm fun j => if j == j0 then b else e0).1 x₀
      let linesY := dedupFirst ((nbrs y).map (lineFromAdj m adj y))
      match linesY.find? fun L => L.any fun z =>
          let vz := phiInvFn z
          vz j1 == vz j2 && vz j1 != e0 with
      | none => e0
      | some L =>
        match L.find? fun z => phiInvFn z j1 == a with
        | none => e0
        | some z => phiInvFn z j0
  have hmulT_hom : ∀ b a : Fin t, β (mulT b a) = β b * β a := by
    intro b a
    by_cases hb0 : b = e0
    · subst hb0
      dsimp only [mulT]
      simp [beq_self_eq_true, show β e0 = 1 from hβ0]
    · by_cases ha0 : a = e0
      · subst ha0
        dsimp only [mulT]
        simp [beq_self_eq_true, beq_false_of_ne hb0, show β e0 = 1 from hβ0]
      · have hbe : (b == e0) = false := beq_false_of_ne hb0
        have hae : (a == e0) = false := beq_false_of_ne ha0
        dsimp only [mulT]
        rw [hbe, hae]
        let w_y : Fin (k - 1) → Fin t := fun j => if j == j0 then b else e0
        let y := phiArr.getD (encodeFin t k m ht0 hm w_y).1 x₀
        let linesY := dedupFirst ((nbrs y).map (lineFromAdj m adj y))
        have hy_spec : ι'' y = ⟦fun u : Fin k => if h : u.1 = 0 then 1 else if u.1 = 1 then β b else 1⟧ := by
          rw [hphiArr_spec w_y]
          congr 1; funext u
          by_cases hu0 : u.1 = 0
          · simp [hu0]
          · by_cases hu1 : u.1 = 1
            · simp [hu0, hu1, w_y, j0]
            · have hne0 : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j0 := fun h =>
                hu1 (by have := congrArg Fin.val h; simp [j0] at this; omega)
              simp only [hu0, hu1, ↓reduceDIte, ↓reduceIte, w_y]
              rw [if_neg (fun h => hne0 (beq_iff_eq.1 h)), hβ0]
        obtain ⟨_, hlinesY_len, _, τY, hτY⟩ := sd_lines0_spec hk h60 hm hadj'' y
        have hlinesY_len' : linesY.length = k := hlinesY_len
        let P_line : List (Fin m) → Bool := fun L =>
          L.any fun z =>
            let vz := phiInvFn z
            vz j1 == vz j2 && vz j1 != e0
        have hP_line : ∀ (i : Fin k) (L : List (Fin m)),
            (∀ z, z ∈ L ↔ ι'' z ∈ sdLine (ι'' y) i) →
            (P_line L = true ↔ i = ⟨0, by omega⟩) := by
          intro i L hL
          constructor
          · intro hP
            simp only [P_line, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hP
            obtain ⟨z, hzL, ⟨h12, hne1⟩⟩ := hP
            have hz_line := (hL z).1 hzL
            rw [hy_spec, hι_phiInv z, sdLine_mk] at hz_line
            obtain ⟨c, hc⟩ := hz_line
            rw [diagSpace_mk_eq_mk_iff] at hc
            obtain ⟨d, hd⟩ := hc
            by_contra hi0
            have hd1 : d = 1 := by
              have h0 := hd ⟨0, by omega⟩
              have hne0 : (⟨0, by omega⟩ : Fin k) ≠ i := fun h => hi0 h.symm
              simpa [coordElem_apply_ne hne0] using h0.symm
            by_cases hi2 : i = ⟨2, by omega⟩
            · have hu3 : (⟨3, by omega⟩ : Fin k) ≠ i := by rw [hi2]; simp [Fin.ext_iff]
              have h3 := hd ⟨3, by omega⟩
              simp only [Nat.ofNat_pos, ↓reduceDIte, coordElem_apply_ne hu3, mul_one, hd1] at h3
              have hv3 : phiInvFn z j2 = e0 := β.injective (by
                simp only [j2]; exact h3.symm.trans (show (1 : T) = β e0 from hβ0.symm))
              exact hne1 (h12.trans hv3)
            · have hu2 : (⟨2, by omega⟩ : Fin k) ≠ i := fun h => hi2 h.symm
              have h2 := hd ⟨2, by omega⟩
              simp only [Nat.ofNat_pos, ↓reduceDIte, coordElem_apply_ne hu2, mul_one, hd1] at h2
              have hv2 : phiInvFn z j1 = e0 := β.injective (by
                simp only [j1]; exact h2.symm.trans (show (1 : T) = β e0 from hβ0.symm))
              exact hne1 hv2
          · rintro rfl
            let w_z : Fin (k - 1) → Fin t := fun j =>
              if j == j0 then β.symm (β b * β a) else a
            let z := phiArr.getD (encodeFin t k m ht0 hm w_z).1 x₀
            have hz_in : ι'' z ∈ sdLine (ι'' y) ⟨0, by omega⟩ := by
              rw [hphiArr_spec w_z, hy_spec, sdLine_mk]
              refine ⟨(β a)⁻¹, ?_⟩
              rw [diagSpace_mk_eq_mk_iff]
              refine ⟨(β a)⁻¹, fun u => ?_⟩
              by_cases hu0 : u.1 = 0
              · have h0 : u = ⟨0, by omega⟩ := Fin.ext hu0
                simp [h0, coordElem]
              · have hne0 : u ≠ ⟨0, by omega⟩ := fun h => hu0 (congrArg Fin.val h)
                by_cases hu1 : u.1 = 1
                · simp [hu1, coordElem_apply_ne hne0, w_z, j0]
                · have hj : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j0 := fun h =>
                    hu1 (by have := congrArg Fin.val h; dsimp at this; simp [j0] at this; omega)
                  simp [hu0, hu1, coordElem_apply_ne hne0, w_z, hj]
            refine List.any_eq_true.2 ⟨z, (hL z).2 hz_in, ?_⟩
            have hj10 : j1 ≠ j0 := by simp [j1, j0, Fin.ext_iff]
            have hj20 : j2 ≠ j0 := by simp [j2, j0, Fin.ext_iff]
            have hz1 : phiInvFn z j1 = a := by
              dsimp only [z]; rw [hphi_cancel]; dsimp only [w_z]
              rw [if_neg (fun h => hj10 (beq_iff_eq.1 h))]
            have hz2 : phiInvFn z j2 = a := by
              dsimp only [z]; rw [hphi_cancel]; dsimp only [w_z]
              rw [if_neg (fun h => hj20 (beq_iff_eq.1 h))]
            simp [hz1, hz2, ha0]
        let i0 := τY.symm ⟨0, by omega⟩
        let L0 := linesY.get ⟨i0.1, hlinesY_len'.symm ▸ i0.2⟩
        have hL0_mem : L0 ∈ linesY := List.get_mem linesY ⟨i0.1, hlinesY_len'.symm ▸ i0.2⟩
        have hL0_iff : ∀ z, z ∈ L0 ↔ ι'' z ∈ sdLine (ι'' y) ⟨0, by omega⟩ := fun z => by
          simpa [L0, i0] using hτY i0 z
        have hL0_P : P_line L0 = true := (hP_line ⟨0, by omega⟩ L0 hL0_iff).2 rfl
        have hfind_isSome : (linesY.find? P_line).isSome = true :=
          List.find?_isSome.2 ⟨L0, hL0_mem, hL0_P⟩
        obtain ⟨L, hL_find⟩ := Option.isSome_iff_exists.1 hfind_isSome
        have hL_mem : L ∈ linesY := rc_find?_mem hL_find
        have hL_P : P_line L = true := List.find?_some hL_find
        obtain ⟨jL, hjL_lt, hjL⟩ := List.mem_iff_getElem.1 hL_mem
        let iL := τY ⟨jL, hlinesY_len' ▸ hjL_lt⟩
        have hL_iff : ∀ z, z ∈ L ↔ ι'' z ∈ sdLine (ι'' y) iL := fun z => by
          have := hτY ⟨jL, hlinesY_len' ▸ hjL_lt⟩ z
          simp only [List.get_eq_getElem] at this
          change z ∈ linesY[jL] ↔ ι'' z ∈ sdLine (ι'' y) iL at this
          rwa [hjL] at this
        have hiL0 : iL = ⟨0, by omega⟩ := (hP_line iL L hL_iff).1 hL_P
        have hL_iff0 : ∀ z, z ∈ L ↔ ι'' z ∈ sdLine (ι'' y) ⟨0, by omega⟩ := fun z => by
          simpa [hiL0] using hL_iff z
        let w_z : Fin (k - 1) → Fin t := fun j => if j == j0 then β.symm (β b * β a) else a
        let z0 := phiArr.getD (encodeFin t k m ht0 hm w_z).1 x₀
        have hz0_line : ι'' z0 ∈ sdLine (ι'' y) ⟨0, by omega⟩ := by
          rw [hphiArr_spec w_z, hy_spec, sdLine_mk]
          refine ⟨(β a)⁻¹, ?_⟩
          rw [diagSpace_mk_eq_mk_iff]
          refine ⟨(β a)⁻¹, fun u => ?_⟩
          by_cases hu0 : u.1 = 0
          · have h0 : u = ⟨0, by omega⟩ := Fin.ext hu0
            simp [h0, coordElem]
          · have hne0 : u ≠ ⟨0, by omega⟩ := fun h => hu0 (congrArg Fin.val h)
            by_cases hu1 : u.1 = 1
            · simp [hu1, coordElem_apply_ne hne0, w_z, j0]
            · have hj : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j0 := fun h =>
                hu1 (by have := congrArg Fin.val h; dsimp at this; simp [j0] at this; omega)
              simp [hu0, hu1, coordElem_apply_ne hne0, w_z, hj]
        have hz0_L : z0 ∈ L := (hL_iff0 z0).2 hz0_line
        have hz0_p : (phiInvFn z0 j1 == a) = true := by
          have hj10 : j1 ≠ j0 := by simp [j1, j0, Fin.ext_iff]
          dsimp only [z0]
          rw [hphi_cancel]
          simp [w_z, hj10]
        have hz_isSome : (L.find? fun z => phiInvFn z j1 == a).isSome = true :=
          List.find?_isSome.2 ⟨z0, hz0_L, hz0_p⟩
        obtain ⟨z, hz_find⟩ := Option.isSome_iff_exists.1 hz_isSome
        have hz_L : z ∈ L := rc_find?_mem hz_find
        have hz_j1 : phiInvFn z j1 = a :=
          beq_iff_eq.1 (List.find?_some (p := fun z => phiInvFn z j1 == a) hz_find)
        have hz_line := (hL_iff0 z).1 hz_L
        rw [hy_spec, hι_phiInv z, sdLine_mk] at hz_line
        obtain ⟨c, hc⟩ := hz_line
        rw [diagSpace_mk_eq_mk_iff] at hc
        obtain ⟨d, hd⟩ := hc
        have hd_eq : d = (β a)⁻¹ := by
          have h2 := hd ⟨2, by omega⟩
          have hne0 : (⟨2, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
          dsimp only at h2
          simp only [coordElem_apply_ne hne0, mul_one] at h2
          have h2' : (1 : T) = β (phiInvFn z j1) * d := by simpa [j1] using h2
          rw [hz_j1] at h2'
          exact eq_inv_of_mul_eq_one_right h2'.symm
        have h1_eq : β b * β a = β (phiInvFn z j0) := by
          have h1 := hd ⟨1, by omega⟩
          have hne01 : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
          dsimp only at h1
          simp only [coordElem_apply_ne hne01, mul_one] at h1
          have h1' : β b = β (phiInvFn z j0) * (β a)⁻¹ := by simpa [j0, hd_eq] using h1
          rw [h1', mul_assoc, inv_mul_cancel, mul_one]
        change β (match linesY.find? P_line with
          | none => e0
          | some L =>
            match L.find? fun z => phiInvFn z j1 == a with
            | none => e0
            | some z => phiInvFn z j0) = _
        rw [hL_find]
        dsimp only
        rw [hz_find]
        exact h1_eq.symm
  let mulArr : Array (Fin t) :=
    ((List.finRange (t * t)).map fun idx =>
      mulT ⟨idx.1 / t, Nat.div_lt_of_lt_mul idx.2⟩ ⟨idx.1 % t, Nat.mod_lt idx.1 ht0⟩).toArray
  let mulT' : Fin t → Fin t → Fin t := fun a b => mulArr.getD (a.1 * t + b.1) e0
  have hmulArr_sz : mulArr.size = t * t := by simp [mulArr]
  have hmulT'_eq : ∀ a b : Fin t, mulT' a b = mulT a b := fun a b => by
    have hlt : a.1 * t + b.1 < mulArr.size := by rw [hmulArr_sz]; nlinarith [a.2, b.2]
    rw [show mulT' a b = mulArr.getD (a.1 * t + b.1) e0 from rfl, array_getD_eq_getElem_of_lt _ _ hlt]
    simp only [mulArr, List.getElem_toArray, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
    have hdiv : (a.1 * t + b.1) / t = a.1 :=
      Nat.div_eq_of_lt_le (by nlinarith [a.2, b.2]) (by nlinarith [a.2, b.2])
    have hmod : (a.1 * t + b.1) % t = b.1 := by
      have hdm := Nat.div_add_mod (a.1 * t + b.1) t
      rw [hdiv, Nat.mul_comm t a.1] at hdm; omega
    exact congrArg₂ mulT (Fin.ext hdiv) (Fin.ext hmod)
  have hmulT'_hom : ∀ a b : Fin t, β (mulT' a b) = β a * β b := fun a b => by
    rw [hmulT'_eq]; exact hmulT_hom a b
  let invArrT := computeInvArr t ht0 mulT'
  let invT' : Fin t → Fin t := fun a => invArrT.getD a.1 e0
  have hinvArr_sz : invArrT.size = t := by simp [invArrT, computeInvArr]
  have hinvT'_hom : ∀ a : Fin t, β (invT' a) = (β a)⁻¹ := fun a => by
    have hlt : a.1 < invArrT.size := hinvArr_sz.symm ▸ a.2
    rw [show invT' a = invArrT.getD a.1 e0 from rfl, array_getD_eq_getElem_of_lt _ _ hlt]
    simp only [invArrT, computeInvArr, List.getElem_toArray, List.getElem_map,
      List.getElem_finRange, Fin.eta]
    have hex : ∃ b ∈ List.finRange t, (mulT' a b == e0 && mulT' b a == e0) = true := by
      refine ⟨β.symm (β a)⁻¹, List.mem_finRange _, by
        rw [Bool.and_eq_true]
        exact ⟨beq_iff_eq.2 (β.injective (by rw [hmulT'_hom, Equiv.apply_symm_apply, mul_inv_cancel, hβ0])),
          beq_iff_eq.2 (β.injective (by rw [hmulT'_hom, Equiv.apply_symm_apply, inv_mul_cancel, hβ0]))⟩⟩
    obtain ⟨b, hb_find⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
    have hand := List.find?_some (p := fun b => mulT' a b == e0 && mulT' b a == e0) hb_find
    simp only [Bool.and_eq_true, beq_iff_eq] at hand
    have hbm := hand.1
    have heq1 : (β a) * β b = 1 := by rw [← hmulT'_hom, hbm, hβ0]
    have hb_eq : β b = (β a)⁻¹ := eq_inv_of_mul_eq_one_right heq1
    change β (Option.getD ((List.finRange t).find? fun b => mulT' a b == e0 && mulT' b a == e0) e0) = _
    rw [hb_find]; exact hb_eq
  have hchkTable : checkGroupTable t ht0 mulT' invT' = true := by
    simp only [checkGroupTable, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      List.all_eq_true, List.any_eq_true, List.mem_finRange, true_imp_iff]
    refine ⟨⟨⟨fun a => ⟨β.injective (by rw [hmulT'_hom, show (⟨0, _⟩ : Fin t) = ⟨0, ht0⟩ from rfl, hβ0, one_mul]),
          β.injective (by rw [hmulT'_hom, show (⟨0, _⟩ : Fin t) = ⟨0, ht0⟩ from rfl, hβ0, mul_one])⟩,
        fun a b c => β.injective (by simp [hmulT'_hom, mul_assoc])⟩,
      fun a => ⟨β.injective (by rw [hmulT'_hom, hinvT'_hom, inv_mul_cancel, hβ0]),
        β.injective (by rw [hmulT'_hom, hinvT'_hom, mul_inv_cancel, hβ0])⟩⟩, ?_⟩
    obtain ⟨x1, x2, hx12⟩ := hNonab
    refine ⟨β.symm x1, True.intro, β.symm x2, True.intro, fun h => hx12 ?_⟩
    simpa [hmulT'_hom] using congrArg β h
  have hsimp : checkSimpleGroup t ht0 mulT' invT' = true := by
    let _ := sdGroupOfTable t ht0 mulT' invT' hchkTable
    let eβ : SDCarrier t ≃* T :=
      { toFun := fun x => β x.val
        invFun := fun y => ⟨β.symm y⟩
        left_inv := fun ⟨x⟩ => by simp
        right_inv := fun y => by simp
        map_mul' := fun ⟨a⟩ ⟨b⟩ => hmulT'_hom a b }
    exact checkSimpleGroup_complete ht0 (by omega) hchkTable (mulEquiv_isSimpleGroup eβ hSimple)
  have hadjM : checkAdjMatch m k t (by omega) ht0 hm phiInvArr mulT' invT' adj = true := by
    let _ := sdGroupOfTable t ht0 mulT' invT' hchkTable
    let eβ : SDCarrier t ≃* T :=
      { toFun := fun x => β x.val
        invFun := fun y => ⟨β.symm y⟩
        left_inv := fun ⟨x⟩ => by simp
        right_inv := fun y => by simp
        map_mul' := fun ⟨a⟩ ⟨b⟩ => hmulT'_hom a b }
    simp only [checkAdjMatch, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff,
      beq_iff_eq]
    intro x y
    have hvec := sdAdjVec_iff_sdAdj (by omega : 3 ≤ k) ht0 mulT' invT' hchkTable
      (phiInvFn x) (phiInvFn y)
    have hmap := sdAdj_map_mulEquiv eβ
      (fun u : Fin k => if h : u.1 = 0 then (1 : SDCarrier t) else ⟨phiInvFn x ⟨u.1 - 1, by omega⟩⟩)
      (fun u : Fin k => if h : u.1 = 0 then (1 : SDCarrier t) else ⟨phiInvFn y ⟨u.1 - 1, by omega⟩⟩)
    have hx_fn : (fun u : Fin k => eβ (if h : u.1 = 0 then 1 else ⟨phiInvFn x ⟨u.1 - 1, by omega⟩⟩)) =
        fun u => if h : u.1 = 0 then 1 else β (phiInvFn x ⟨u.1 - 1, by omega⟩) := by
      funext u; split_ifs <;> simp [eβ, show β (1 : SDCarrier t).val = 1 from hβ0]
    have hy_fn : (fun u : Fin k => eβ (if h : u.1 = 0 then 1 else ⟨phiInvFn y ⟨u.1 - 1, by omega⟩⟩)) =
        fun u => if h : u.1 = 0 then 1 else β (phiInvFn y ⟨u.1 - 1, by omega⟩) := by
      funext u; split_ifs <;> simp [eβ, show β (1 : SDCarrier t).val = 1 from hβ0]
    have hιx : ι'' x = ⟦fun u => eβ (if h : u.1 = 0 then 1 else ⟨phiInvFn x ⟨u.1 - 1, by omega⟩⟩)⟧ := by
      rw [hx_fn]; exact hι_phiInv x
    have hιy : ι'' y = ⟦fun u => eβ (if h : u.1 = 0 then 1 else ⟨phiInvFn y ⟨u.1 - 1, by omega⟩⟩)⟧ := by
      rw [hy_fn]; exact hι_phiInv y
    have hiff : sdAdjVec (by omega) ht0 mulT' invT' (phiInvFn x) (phiInvFn y) = true ↔ adj x y = true := by
      rw [hadj'' x y, hιx, hιy, hmap]
      exact hvec
    exact Bool.eq_iff_iff.2 hiff.symm
  refine ⟨⟨t, k, h60, hk, h2tk, hm, mulArr, invArrT, phiArr, phiInvArr⟩, ?_⟩
  unfold sdTryRecoverPure
  dsimp only
  rw [if_neg (not_not.2 hu_len), dif_neg (not_not.2 hlines_len)]
  have hall_l : ((dedupFirst ((nbrs x₀).map (lineFromAdj m adj x₀))).all
      fun L => L.length == t && x₀ ∈ L) = true := by
    rw [List.all_eq_true]
    intro L hL
    have h := hline_props L hL
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨h.1, h.2⟩
  rw [if_neg (by rw [hall_l]; decide)]
  change (match buildPhiAxesArr m k t ht0 hk hm adj nbrs x₀ linePts with
    | none => none
    | some _ => _) = _
  rw [hphiAxes_eq]
  change (if !checkBij m hm0 phiAxesArr invAxesArr then none else _) = _
  rw [if_neg (by rw [hchkAxes]; decide)]
  change (if !checkBij m hm0 phiArr phiInvArr then none else _) = _
  rw [if_neg (by rw [hchkPhi]; decide)]
  change (if !checkSimpleGroup t ht0 mulT' invT' then none
    else if !checkAdjMatch m k t (by omega) ht0 hm phiInvArr mulT' invT' adj then none
    else some (⟨t, k, h60, hk, h2tk, hm, mulArr, invArrT, phiArr, phiInvArr⟩ : SDRecovery m)) = _
  rw [if_neg (by rw [hsimp]; decide), if_neg (by rw [hadjM]; decide)]

private theorem foldlM_some_run (O : GOracle) (m : ℕ) (graphs : List GraphData)
    (l : List (ℕ × ℕ)) (r : SDRecovery m) :
    (l.foldlM (fun acc (p : ℕ × ℕ) =>
      match acc with
      | some _ => pure acc
      | none =>
        if h : 60 ≤ p.1 ∧ 5 ≤ p.2 ∧ 2 * p.1 < p.2 ∧ p.1 ^ (p.2 - 1) = m then do
          let hm0 : 0 < m := h.2.2.2 ▸ Nat.pow_pos (by omega)
          stepsLinP (graphs.length * (m * m + 1) + m * m * (p.2 + 1) + p.1 ^ 4 + 1)
          let adjs := sdFilterAdjs m p.2 p.1 graphs
          let adjArr := buildAdjArr m hm0 adjs
          let adj : Fin m → Fin m → Bool := fun i j => adjArr.getD (i.1 * m + j.1) false
          let nbrsArr := buildNbrsArr m adj
          let nbrs : Fin m → List (Fin m) := fun i => nbrsArr.getD i.1 []
          pure (sdTryRecoverPure m p.2 p.1 h.1 h.2.1 h.2.2.1 h.2.2.2 adj nbrs)
        else pure none) (some r)).run O = some r := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change ((pure (some r) : GProg (Option (SDRecovery m))) >>= fun acc => ps.foldlM _ acc).run O = some r
    rw [Prog.run_bind]
    exact ih

theorem sdRelRecoverP_complete (O : GOracle) {T : Type} [Group T] [Finite T] [DecidableEq T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ a b : T, a * b ≠ b * a)
    {k m : ℕ} (h60 : 60 ≤ Nat.card T) (hk : 5 ≤ k) (h2tk : 2 * Nat.card T < k)
    (hm : Nat.card T ^ (k - 1) = m)
    {ι : Fin m ≃ DiagSpace T k} {G : Subgroup (Perm (Fin m))}
    (hCore : sdNormalCore T k ≤ G.map (permCongrHom ι).toMonoidHom)
    (hTop : G.map (permCongrHom ι).toMonoidHom ≤ sdTop T k)
    {graphs : List GraphData} (hG : SDGraphSpec m G graphs) :
    ∃ rec : SDRecovery m, (sdRelRecoverP m graphs).run O = some rec := by
  classical
  set t := Nat.card T
  have ht2 : 2 ≤ t := by omega
  have hpow2 : 2 ^ (k - 1) ≤ m := hm ▸ Nat.pow_le_pow_left ht2 (k - 1)
  have hlog : k - 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) hpow2
  have hmem : (t, k) ∈ sdCandidates m := by
    simp only [sdCandidates, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq, List.mem_map, Prod.mk.injEq]
    refine ⟨k, ⟨by omega, hk⟩, t, ⟨by omega, h60, h2tk, hm⟩, rfl, rfl⟩
  let step : Option (SDRecovery m) → ℕ × ℕ → GProg (Option (SDRecovery m)) := fun acc (t, k) =>
    match acc with
    | some _ => pure acc
    | none =>
      if h : 60 ≤ t ∧ 5 ≤ k ∧ 2 * t < k ∧ t ^ (k - 1) = m then do
        let hm0 : 0 < m := h.2.2.2 ▸ Nat.pow_pos (by omega)
        stepsLinP (graphs.length * (m * m + 1) + m * m * (k + 1) + t ^ 4 + 1)
        let adjs := sdFilterAdjs m k t graphs
        let adjArr := buildAdjArr m hm0 adjs
        let adj : Fin m → Fin m → Bool := fun i j => adjArr.getD (i.1 * m + j.1) false
        let nbrsArr := buildNbrsArr m adj
        let nbrs : Fin m → List (Fin m) := fun i => nbrsArr.getD i.1 []
        pure (sdTryRecoverPure m k t h.1 h.2.1 h.2.2.1 h.2.2.2 adj nbrs)
      else pure none
  have hfold : ∀ (l : List (ℕ × ℕ)) (acc : Option (SDRecovery m)),
      (t, k) ∈ l → ∃ rec, (l.foldlM step acc).run O = some rec := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons p ps ih =>
      intro acc hmem_l
      rcases acc with _ | r
      · simp only [List.foldlM_cons]
        rw [Prog.run_bind]
        rcases List.mem_cons.1 hmem_l with rfl | hps
        · have hm0 : 0 < m := hm ▸ Nat.pow_pos (by omega)
          have hcond : 60 ≤ t ∧ 5 ≤ k ∧ 2 * t < k ∧ t ^ (k - 1) = m := ⟨h60, hk, h2tk, hm⟩
          let adjs := sdFilterAdjs m k t graphs
          let adjArr := buildAdjArr m hm0 adjs
          let adj : Fin m → Fin m → Bool := fun i j => adjArr.getD (i.1 * m + j.1) false
          let nbrsArr := buildNbrsArr m adj
          let nbrs : Fin m → List (Fin m) := fun i => nbrsArr.getD i.1 []
          have hadj_spec : ∀ x y : Fin m, adj x y = true ↔ sdAdj (ι x) (ι y) := fun x y => by
            change adjArr.getD (x.1 * m + y.1) false = true ↔ _
            rw [buildAdjArr_getD]
            exact sd_adj_recovery hk h60 h2tk hm hCore hTop hG x y
          have hnbrs_eq : nbrs = fun i => (List.finRange m).filter (adj i) := by
            funext i
            have hlt : i.1 < nbrsArr.size := by simp [nbrsArr, buildNbrsArr]
            rw [show nbrs i = nbrsArr.getD i.1 [] from rfl, array_getD_eq_getElem_of_lt _ _ hlt]
            simp [nbrsArr, buildNbrsArr]
          obtain ⟨rec, hrec⟩ := sdTryRecoverPure_complete hSimple hNonab hk h60 h2tk hm hadj_spec
          have hstep_eq : (step none (t, k)).run O = some rec := by
            change Prog.run O (if h : 60 ≤ t ∧ 5 ≤ k ∧ 2 * t < k ∧ t ^ (k - 1) = m then _ else _) = some rec
            rw [dif_pos hcond, Prog.run_bind]
            change sdTryRecoverPure m k t hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
              (fun i j => adjArr.getD (i.1 * m + j.1) false)
              (fun i => nbrsArr.getD i.1 []) = some rec
            rw [show (fun i => nbrsArr.getD i.1 []) = (fun i => (List.finRange m).filter (adj i)) from hnbrs_eq]
            exact hrec
          rw [hstep_eq]
          exact ⟨rec, foldlM_some_run O m graphs ps rec⟩
        · cases hstep : (step none p).run O with
          | none => exact ih none hps
          | some r => exact ⟨r, foldlM_some_run O m graphs ps r⟩
      · exact ⟨r, foldlM_some_run O m graphs (p :: ps) r⟩
  exact hfold (sdCandidates m) none hmem

end RecoverCompleteness

end

end GaloisGroups.E2E.Primitive