import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingField

/-!
# BFS Enumeration, `Fin 6 ⊕ Fin 6` Bridges, and Galois Transitivity Irreducibility

This module provides:
1. `permOfArr_eq_some_of_perm`: exact recovery of `σ : Perm (Fin n)` from `permOfArr` (`0 < n`).
2. `bfsGroupElems_spec`: exact enumeration of `genGroup gens` when `Nat.card (genGroup gens) = cap`.
3. `pairPerm6Hom`, `restrictPerm6L_pairPerm6Hom`, `restrictPerm6R_pairPerm6Hom`,
   `permCongrMulEquiv`, `permCongrHom`, and `galPermGroup_map_permCongrHom`.
4. `irred_of_galPermGroup_isPretransitive`: irreducibility over `K` from Galois transitivity.
-/

set_option autoImplicit false
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open scoped commutatorElement

section PermOfArrAndBfs

/-- `permOfArr` recovers `σ : Perm (Fin n)` (`0 < n`) when `fwd` agrees pointwise with `σ`. -/
lemma permOfArr_eq_some_of_perm {n : ℕ} (hn : 0 < n) {fwd : Array (Fin n)} (hsz : fwd.size = n)
    (σ : Perm (Fin n)) (hfwd : ∀ i : Fin n, fwd[i.1]'(by omega) = σ i) :
    permOfArr fwd = some σ := by
  have hn0 : n ≠ 0 := hn.ne'
  dsimp only [permOfArr]
  simp only [hn0, hsz, ↓reduceDIte]
  let inv : Array (Fin n) := Array.ofFn fun y : Fin n =>
    ((List.finRange n).find? fun x : Fin n => fwd[x.1]'(by omega) == y).getD y
  have hinv : ∀ y : Fin n, inv[y.1]'(by simp [inv]) = σ⁻¹ y := fun y => by
    have hnone : ((List.finRange n).find? fun x : Fin n => fwd[x.1]'(by omega) == y) ≠ none := by
      intro hno
      have hf := List.find?_eq_none.1 hno (σ⁻¹ y) (List.mem_finRange _)
      rw [hfwd (σ⁻¹ y)] at hf
      simp at hf
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hnone
    have hpx := List.find?_some (p := fun x : Fin n => fwd[x.1]'(by omega) == y) hx
    rw [hfwd x, beq_iff_eq] at hpx
    have hxi : x = σ⁻¹ y := (Equiv.eq_symm_apply σ).2 hpx
    dsimp only [inv]
    rw [Array.getElem_ofFn]
    simp [hx, hxi]
  have hokL : ((List.finRange n).all fun x : Fin n =>
      inv.getD (fwd[x.1]'(by omega)).1 ⟨0, Nat.pos_of_ne_zero hn0⟩ == x) = true := by
    rw [List.all_eq_true]
    intro x _
    have hlt : (σ x).1 < inv.size := by simp [inv]
    rw [beq_iff_eq, Array.getD_eq_getD_getElem?, hfwd x,
      Array.getElem?_eq_getElem hlt, Option.getD_some, hinv (σ x)]
    simp
  have hokR : ((List.finRange n).all fun y : Fin n =>
      fwd.getD (inv[y.1]'(by simp [inv])).1 ⟨0, Nat.pos_of_ne_zero hn0⟩ == y) = true := by
    rw [List.all_eq_true]
    intro y _
    have hlt : (σ⁻¹ y).1 < fwd.size := by omega
    rw [beq_iff_eq, Array.getD_eq_getD_getElem?, hinv y,
      Array.getElem?_eq_getElem hlt, Option.getD_some, hfwd (σ⁻¹ y)]
    simp
  split_ifs with hok
  · congr 1
    apply Equiv.ext
    intro x
    exact hfwd x
  · exact absurd ⟨hokL, hokR⟩ hok

private lemma finset_closed_mul_inv {n : ℕ} {S : Finset (Perm (Fin n))} {a : Perm (Fin n)}
    (hmul : ∀ x ∈ S, x * a ∈ S) : ∀ x ∈ S, x * a⁻¹ ∈ S := by
  have himg : S.image (· * a) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
      exact hmul x hx
    · rw [Finset.card_image_of_injective S (mul_left_injective a)]
  intro x hx
  have hx' : x ∈ S.image (· * a) := himg.symm ▸ hx
  rcases Finset.mem_image.1 hx' with ⟨y, hy, hyx⟩
  have hxy : y = x * a⁻¹ := by rw [← hyx, mul_inv_cancel_right]
  rwa [← hxy]

private lemma subgroup_subset_list_of_closed {n : ℕ} (gens : List (Perm (Fin n)))
    (all : List (Perm (Fin n))) (h1 : (1 : Perm (Fin n)) ∈ all)
    (hclosed : ∀ x ∈ all, ∀ g ∈ gens, x * g ∈ all) :
    ∀ h ∈ genGroup gens, h ∈ all := by
  let K : Subgroup (Perm (Fin n)) :=
    { carrier := {h : Perm (Fin n) | ∀ x ∈ all, x * h ∈ all}
      one_mem' := fun x hx => by simpa using hx
      mul_mem' := fun {a b} ha hb x hx => by simpa [mul_assoc] using hb (x * a) (ha x hx)
      inv_mem' := fun {a} ha x hx => by
        have hmul : ∀ y ∈ all.toFinset, y * a ∈ all.toFinset := fun y hy =>
          List.mem_toFinset.2 (ha y (List.mem_toFinset.1 hy))
        exact List.mem_toFinset.1 (finset_closed_mul_inv hmul x (List.mem_toFinset.2 hx)) }
  have hle : genGroup gens ≤ K := by
    rw [genGroup, Subgroup.closure_le]
    intro g hg x hx
    exact hclosed x hx g hg
  intro h hh
  simpa using hle hh 1 h1

private structure BfsInv {n : ℕ} (cap : ℕ) (gens : List (Perm (Fin n)))
    (all frontier : List (Perm (Fin n))) : Prop where
  nd : all.Nodup
  mem_G : ∀ x ∈ all, x ∈ genGroup gens
  fr_G : ∀ x ∈ frontier, x ∈ genGroup gens
  len_le : all.length ≤ cap
  one_mem : (1 : Perm (Fin n)) ∈ all
  closed_out : (∀ x ∈ all, x ∉ frontier → ∀ g ∈ gens, x * g ∈ all) ∨ all.length = cap

private lemma bfs_inner_step {n : ℕ} (cap : ℕ) (gens : List (Perm (Fin n))) (a : Perm (Fin n))
    (ha : a ∈ genGroup gens) (all fr : List (Perm (Fin n)))
    (hnd : all.Nodup) (hmem : ∀ x ∈ all, x ∈ genGroup gens) (hlen : all.length ≤ cap)
    (hfr_sub : ∀ x ∈ fr, x ∈ all) :
    let res := gens.foldl (fun (acc2 : List (Perm (Fin n)) × List (Perm (Fin n))) g =>
      let b := a * g
      if acc2.1.length < cap && !acc2.1.contains b then (b :: acc2.1, b :: acc2.2) else acc2) (all, fr)
    res.1.Nodup ∧ (∀ x ∈ res.1, x ∈ genGroup gens) ∧ res.1.length ≤ cap ∧
    res.1.length + fr.length = all.length + res.2.length ∧
    all.length ≤ res.1.length ∧
    (∀ x ∈ all, x ∈ res.1) ∧ (∀ x ∈ fr, x ∈ res.2) ∧
    (∀ x ∈ res.2, x ∈ res.1) ∧
    (∀ x ∈ res.1, x ∉ res.2 → x ∈ all ∧ x ∉ fr) ∧
    ((∀ g ∈ gens, a * g ∈ res.1) ∨ res.1.length = cap) := by
  let step : List (Perm (Fin n)) × List (Perm (Fin n)) → Perm (Fin n) →
      List (Perm (Fin n)) × List (Perm (Fin n)) := fun p g =>
    let b := a * g
    if p.1.length < cap && !p.1.contains b then (b :: p.1, b :: p.2) else p
  suffices h : ∀ (gs : List (Perm (Fin n))) (_hgs : ∀ g ∈ gs, g ∈ gens)
      (acc2 : List (Perm (Fin n)) × List (Perm (Fin n))),
      acc2.1.Nodup → (∀ x ∈ acc2.1, x ∈ genGroup gens) → acc2.1.length ≤ cap →
      (∀ x ∈ acc2.2, x ∈ acc2.1) →
      let res := gs.foldl step acc2
      res.1.Nodup ∧ (∀ x ∈ res.1, x ∈ genGroup gens) ∧ res.1.length ≤ cap ∧
      res.1.length + acc2.2.length = acc2.1.length + res.2.length ∧
      acc2.1.length ≤ res.1.length ∧
      (∀ x ∈ acc2.1, x ∈ res.1) ∧ (∀ x ∈ acc2.2, x ∈ res.2) ∧
      (∀ x ∈ res.2, x ∈ res.1) ∧
      (∀ x ∈ res.1, x ∉ res.2 → x ∈ acc2.1 ∧ x ∉ acc2.2) ∧
      ((∀ g ∈ gs, a * g ∈ res.1) ∨ res.1.length = cap) by
    exact h gens (fun _ hg => hg) (all, fr) hnd hmem hlen hfr_sub
  intro gs
  induction gs with
  | nil =>
    intro _ acc2 hnd2 hmem2 hlen2 hsub2
    exact ⟨hnd2, hmem2, hlen2, rfl, le_rfl, fun _ hx => hx, fun _ hx => hx, hsub2,
      fun _ hx hnx => ⟨hx, hnx⟩, Or.inl (fun g hg => by simp at hg)⟩
  | cons g gs ih =>
    intro hgs acc2 hnd2 hmem2 hlen2 hsub2
    have hgs' : ∀ x ∈ gs, x ∈ gens := fun x hx => hgs x (List.mem_cons_of_mem g hx)
    simp only [List.foldl_cons]
    by_cases hcond : (acc2.1.length < cap && !acc2.1.contains (a * g)) = true
    · have hstep_eq : step acc2 g = (a * g :: acc2.1, a * g :: acc2.2) := by
        dsimp only [step]
        simp only [hcond, ↓reduceIte]
      rw [hstep_eq]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_true_eq, decide_eq_false_iff_not] at hcond
      have hnd_next : (a * g :: acc2.1).Nodup := List.nodup_cons.2 ⟨hcond.2, hnd2⟩
      have hmem_next : ∀ x ∈ a * g :: acc2.1, x ∈ genGroup gens := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Subgroup.mul_mem _ ha (mem_genGroup_of_mem (hgs g List.mem_cons_self))
        · exact hmem2 x hx
      have hlen_next : (a * g :: acc2.1).length ≤ cap := by simp only [List.length_cons]; exact hcond.1
      have hsub_next : ∀ x ∈ a * g :: acc2.2, x ∈ a * g :: acc2.1 := fun x hx =>
        match List.mem_cons.1 hx with
        | Or.inl hx0 => hx0 ▸ List.mem_cons_self
        | Or.inr hx0 => List.mem_cons_of_mem _ (hsub2 x hx0)
      obtain ⟨r1, r2, r3, r4, rmono, r5, r6, rsub, r7, r8⟩ :=
        ih hgs' (a * g :: acc2.1, a * g :: acc2.2) hnd_next hmem_next hlen_next hsub_next
      refine ⟨r1, r2, r3, by simp only [List.length_cons] at r4 ⊢; omega,
        by simp only [List.length_cons] at rmono; omega,
        fun x hx => r5 x (List.mem_cons_of_mem _ hx),
        fun x hx => r6 x (List.mem_cons_of_mem _ hx), rsub, ?_, ?_⟩
      · intro x hx hnx
        obtain ⟨hx1, hx2⟩ := r7 x hx hnx
        simp only [List.mem_cons] at hx1 hx2
        refine ⟨?_, fun hxf => hx2 (Or.inr hxf)⟩
        rcases hx1 with rfl | hx1
        · exact absurd (Or.inl rfl) hx2
        · exact hx1
      · rcases r8 with r8 | r8
        · refine Or.inl fun g' hg' => ?_
          rcases List.mem_cons.1 hg' with hg' | hg'
          · rw [hg']; exact r5 (a * g) List.mem_cons_self
          · exact r8 g' hg'
        · exact Or.inr r8
    · have hstep_eq : step acc2 g = acc2 := by
        dsimp only [step]
        split_ifs
        rfl
      rw [hstep_eq]
      obtain ⟨r1, r2, r3, r4, rmono, r5, r6, rsub, r7, r8⟩ := ih hgs' acc2 hnd2 hmem2 hlen2 hsub2
      refine ⟨r1, r2, r3, r4, rmono, r5, r6, rsub, r7, ?_⟩
      by_cases hlt : acc2.1.length < cap
      · have hcontain : a * g ∈ acc2.1 := by
          by_contra hnot
          have hc : (acc2.1.length < cap && !acc2.1.contains (a * g)) = true := by simp [hlt, hnot]
          exact hcond hc
        rcases r8 with r8 | r8
        · refine Or.inl fun g' hg' => ?_
          rcases List.mem_cons.1 hg' with hg' | hg'
          · rw [hg']; exact r5 (a * g) hcontain
          · exact r8 g' hg'
        · exact Or.inr r8
      · exact Or.inr (le_antisymm r3 (by omega))

private lemma bfs_outer_step {n : ℕ} (cap : ℕ) (gens fr_orig : List (Perm (Fin n)))
    (hfr : ∀ a ∈ fr_orig, a ∈ genGroup gens) (all0 : List (Perm (Fin n)))
    (hnd0 : all0.Nodup) (hmem0 : ∀ x ∈ all0, x ∈ genGroup gens) (hlen0 : all0.length ≤ cap) :
    let nxt := fr_orig.foldl (fun (acc : List (Perm (Fin n)) × List (Perm (Fin n))) a =>
      gens.foldl (fun acc2 g =>
        let b := a * g
        if acc2.1.length < cap && !acc2.1.contains b then (b :: acc2.1, b :: acc2.2) else acc2) acc) (all0, [])
    nxt.1.Nodup ∧ (∀ x ∈ nxt.1, x ∈ genGroup gens) ∧ nxt.1.length ≤ cap ∧
    nxt.1.length = all0.length + nxt.2.length ∧
    (∀ x ∈ all0, x ∈ nxt.1) ∧ (∀ x ∈ nxt.2, x ∈ nxt.1) ∧
    (∀ x ∈ nxt.1, x ∉ nxt.2 → x ∈ all0) ∧
    ((∀ a ∈ fr_orig, ∀ g ∈ gens, a * g ∈ nxt.1) ∨ nxt.1.length = cap) := by
  let outer : List (Perm (Fin n)) × List (Perm (Fin n)) → Perm (Fin n) →
      List (Perm (Fin n)) × List (Perm (Fin n)) := fun acc a =>
    gens.foldl (fun acc2 g =>
      let b := a * g
      if acc2.1.length < cap && !acc2.1.contains b then (b :: acc2.1, b :: acc2.2) else acc2) acc
  suffices h : ∀ (fr : List (Perm (Fin n))) (_hfr : ∀ a ∈ fr, a ∈ genGroup gens)
      (acc : List (Perm (Fin n)) × List (Perm (Fin n))),
      acc.1.Nodup → (∀ x ∈ acc.1, x ∈ genGroup gens) → acc.1.length ≤ cap →
      (∀ x ∈ acc.2, x ∈ acc.1) →
      let nxt := fr.foldl outer acc
      nxt.1.Nodup ∧ (∀ x ∈ nxt.1, x ∈ genGroup gens) ∧ nxt.1.length ≤ cap ∧
      nxt.1.length + acc.2.length = acc.1.length + nxt.2.length ∧
      acc.1.length ≤ nxt.1.length ∧
      (∀ x ∈ acc.1, x ∈ nxt.1) ∧ (∀ x ∈ acc.2, x ∈ nxt.2) ∧
      (∀ x ∈ nxt.2, x ∈ nxt.1) ∧
      (∀ x ∈ nxt.1, x ∉ nxt.2 → x ∈ acc.1 ∧ x ∉ acc.2) ∧
      ((∀ a ∈ fr, ∀ g ∈ gens, a * g ∈ nxt.1) ∨ nxt.1.length = cap) by
    obtain ⟨r1, r2, r3, r4, _, r5, _, rsub, r7, r8⟩ :=
      h fr_orig hfr (all0, []) hnd0 hmem0 hlen0 (fun _ hx => by simp at hx)
    dsimp only [outer] at r4
    have r4' : (fr_orig.foldl (fun (acc : List (Perm (Fin n)) × List (Perm (Fin n))) a =>
        gens.foldl (fun acc2 g =>
          let b := a * g
          if acc2.1.length < cap && !acc2.1.contains b then (b :: acc2.1, b :: acc2.2) else acc2)
          acc) (all0, [])).1.length =
        all0.length + (fr_orig.foldl (fun (acc : List (Perm (Fin n)) × List (Perm (Fin n))) a =>
        gens.foldl (fun acc2 g =>
          let b := a * g
          if acc2.1.length < cap && !acc2.1.contains b then (b :: acc2.1, b :: acc2.2) else acc2)
          acc) (all0, [])).2.length := by simpa using r4
    exact ⟨r1, r2, r3, r4', r5, rsub, fun x hx hnx => (r7 x hx hnx).1, r8⟩
  intro fr
  induction fr with
  | nil =>
    intro _ acc hnd hmem hlen hsub
    exact ⟨hnd, hmem, hlen, rfl, le_rfl, fun _ hx => hx, fun _ hx => hx, hsub,
      fun _ hx hnx => ⟨hx, hnx⟩, Or.inl (fun a ha => by simp at ha)⟩
  | cons a fr ih =>
    intro hfr' acc hnd hmem hlen hsub
    simp only [List.foldl_cons]
    obtain ⟨s1, s2, s3, s4, smono, s5, s6, ssub, s7, s8⟩ :=
      bfs_inner_step cap gens a (hfr' a List.mem_cons_self) acc.1 acc.2 hnd hmem hlen hsub
    obtain ⟨t1, t2, t3, t4, tmono, t5, t6, tsub, t7, t8⟩ :=
      ih (fun x hx => hfr' x (List.mem_cons_of_mem a hx)) (outer acc a) s1 s2 s3 ssub
    have hs4_eq : (outer acc a).1.length + acc.2.length = acc.1.length + (outer acc a).2.length := by
      dsimp only [outer]; exact s4
    have ht4_eq : (fr.foldl outer (outer acc a)).1.length + (outer acc a).2.length =
        (outer acc a).1.length + (fr.foldl outer (outer acc a)).2.length := t4
    refine ⟨t1, t2, t3, by omega, smono.trans tmono, fun x hx => t5 x (s5 x hx),
      fun x hx => t6 x (s6 x hx), tsub, fun x hx hnx => ?_, ?_⟩
    · obtain ⟨hx1, hx2⟩ := t7 x hx hnx
      exact s7 x hx1 hx2
    · rcases t8 with t8 | t8
      · rcases s8 with s8 | s8
        · refine Or.inl fun a' ha' g hg => ?_
          rcases List.mem_cons.1 ha' with ha' | ha'
          · rw [ha']; exact t5 _ (s8 g hg)
          · exact t8 a' ha' g hg
        · exact Or.inr (le_antisymm t3 (le_trans (le_of_eq s8.symm) tmono))
      · exact Or.inr t8

private lemma list_eq_subgroup_of_length_eq_card {n cap : ℕ} (gens all : List (Perm (Fin n)))
    (hnd : all.Nodup) (hmem : ∀ x ∈ all, x ∈ genGroup gens) (hlen : all.length = cap)
    (hcard : Nat.card (genGroup gens) = cap) :
    ∀ x, x ∈ all ↔ x ∈ genGroup gens := by
  classical
  let S : Finset (Perm (Fin n)) := all.toFinset
  let T : Finset (Perm (Fin n)) := Finset.univ.filter fun x : Perm (Fin n) => x ∈ genGroup gens
  have hST : S ⊆ T := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, hmem x (List.mem_toFinset.1 hx)⟩
  have hScard : S.card = cap := by simpa [S, List.toFinset_card_of_nodup hnd] using hlen
  have hTcard : T.card = cap := by
    have heq : T.card = Fintype.card (genGroup gens) := by
      simpa [T] using (Fintype.card_subtype (fun x : Perm (Fin n) => x ∈ genGroup gens)).symm
    rw [heq, ← Nat.card_eq_fintype_card, hcard]
  have heqST : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
  intro x
  have h1 : x ∈ S ↔ x ∈ T := by rw [heqST]
  simpa [S, T] using h1

private lemma length_eq_cap_of_closed {n cap : ℕ} (gens all : List (Perm (Fin n)))
    (hnd : all.Nodup) (hlen : all.length ≤ cap) (h1 : (1 : Perm (Fin n)) ∈ all)
    (hclosed : ∀ x ∈ all, ∀ g ∈ gens, x * g ∈ all)
    (hcard : Nat.card (genGroup gens) = cap) :
    all.length = cap := by
  classical
  have hall : ∀ g ∈ genGroup gens, g ∈ all := subgroup_subset_list_of_closed gens all h1 hclosed
  let S : Finset (Perm (Fin n)) := all.toFinset
  let T : Finset (Perm (Fin n)) := Finset.univ.filter (· ∈ genGroup gens)
  have hTS : T ⊆ S := fun x hx => List.mem_toFinset.2 (hall x (Finset.mem_filter.1 hx).2)
  have hScard : S.card = all.length := List.toFinset_card_of_nodup hnd
  have hTcard : T.card = cap := by
    have := (Fintype.card_subtype (fun x : Perm (Fin n) => x ∈ genGroup gens)).symm
    rw [← Nat.card_eq_fintype_card, hcard] at this
    simpa [T] using this
  have hle := Finset.card_le_card hTS
  omega

private lemma bfs_go_spec {n cap : ℕ} (gens : List (Perm (Fin n)))
    (hcard : Nat.card (genGroup gens) = cap) :
    ∀ (fuel : ℕ) (all frontier : List (Perm (Fin n))),
      BfsInv cap gens all frontier → (all.length = cap ∨ cap < all.length + fuel) →
      let res := bfsGroupElems.go cap gens fuel all frontier
      res.Nodup ∧ (∀ x ∈ res, x ∈ genGroup gens) ∧ res.length = cap ∧
      ∀ x, x ∈ res ↔ x ∈ genGroup gens := by
  intro fuel
  induction fuel with
  | zero =>
    intro all frontier hinv hlen
    have hcap : all.length = cap := by
      have := hinv.len_le
      rcases hlen with h | h <;> omega
    exact ⟨hinv.nd, hinv.mem_G, hcap,
      list_eq_subgroup_of_length_eq_card gens all hinv.nd hinv.mem_G hcap hcard⟩
  | succ fuel ih =>
    intro all frontier hinv hlen
    cases frontier with
    | nil =>
      have hcap : all.length = cap := by
        rcases hinv.closed_out with hcl | hcap
        · exact length_eq_cap_of_closed gens all hinv.nd hinv.len_le hinv.one_mem
            (fun x hx => hcl x hx (by simp)) hcard
        · exact hcap
      exact ⟨hinv.nd, hinv.mem_G, hcap,
        list_eq_subgroup_of_length_eq_card gens all hinv.nd hinv.mem_G hcap hcard⟩
    | cons a fr =>
      dsimp only [bfsGroupElems.go]
      obtain ⟨r1, r2, r3, r4, r5, rsub, r6, r7⟩ :=
        bfs_outer_step cap gens (a :: fr) hinv.fr_G all hinv.nd hinv.mem_G hinv.len_le
      set nxt := (a :: fr).foldl (fun (acc : List (Perm (Fin n)) × List (Perm (Fin n))) b =>
          gens.foldl (fun acc2 g =>
            let c := b * g
            if acc2.1.length < cap && !acc2.1.contains c then (c :: acc2.1, c :: acc2.2) else acc2) acc)
          (all, [])
      have hclosed' : (∀ x ∈ nxt.1, x ∉ nxt.2 → ∀ g ∈ gens, x * g ∈ nxt.1) ∨ nxt.1.length = cap := by
        rcases r7 with r7 | r7
        · rcases hinv.closed_out with hcl | hcap
          · refine Or.inl fun x hx hnx g hg => ?_
            have hxall := r6 x hx hnx
            by_cases hxfr : x ∈ a :: fr
            · exact r7 x hxfr g hg
            · exact r5 _ (hcl x hxall hxfr g hg)
          · exact Or.inr (le_antisymm r3 (by omega))
        · exact Or.inr r7
      have hinv' : BfsInv cap gens nxt.1 nxt.2 :=
        ⟨r1, r2, fun x hx => r2 x (rsub x hx), r3, r5 1 hinv.one_mem, hclosed'⟩
      have hlen' : nxt.1.length = cap ∨ cap < nxt.1.length + fuel := by
        by_cases hcap : nxt.1.length = cap
        · exact Or.inl hcap
        · refine Or.inr ?_
          have hne_nil : nxt.2 ≠ [] := by
            intro hnil
            rcases hclosed' with hcl | hcap2
            · have hfull := length_eq_cap_of_closed gens nxt.1 r1 r3 (r5 1 hinv.one_mem)
                (fun x hx => hcl x hx (by simp [hnil])) hcard
              exact hcap hfull
            · exact hcap hcap2
          have hpos : 0 < nxt.2.length := List.length_pos_of_ne_nil hne_nil
          rcases hlen with hcap0 | hlt0
          · exfalso; exact hcap (le_antisymm r3 (by omega))
          · omega
      exact ih nxt.1 nxt.2 hinv' hlen'

/-- Exact BFS enumeration of `genGroup gens` when `1 ≤ cap` and `Nat.card (genGroup gens) = cap`. -/
lemma bfsGroupElems_spec {n cap : ℕ} (hcap : 1 ≤ cap) (gens : List (Perm (Fin n)))
    (hcard : Nat.card (genGroup gens) = cap) :
    let elems := bfsGroupElems cap gens
    elems.Nodup ∧ (∀ x ∈ elems, x ∈ genGroup gens) ∧ elems.length = cap ∧
    ∀ x, x ∈ elems ↔ x ∈ genGroup gens := by
  refine bfs_go_spec gens hcard cap [1] [1] ⟨List.nodup_singleton _, ?_, ?_, hcap,
    List.mem_singleton_self _, Or.inl ?_⟩ (Or.inr (by simp))
  · intro x hx; rw [List.mem_singleton.1 hx]; exact (genGroup gens).one_mem
  · intro x hx; rw [List.mem_singleton.1 hx]; exact (genGroup gens).one_mem
  · intro x hx hnx; rw [List.mem_singleton.1 hx] at hnx; exact absurd (List.mem_singleton_self _) hnx

end PermOfArrAndBfs

section PairPerm6HomAndCongr

/-- Equivalence between `Fin 6 ⊕ Fin 6` and `Fin 12`. -/
def sumFin6Equiv : Fin 6 ⊕ Fin 6 ≃ Fin 12 where
  toFun
    | .inl i => ⟨i.1, by omega⟩
    | .inr j => ⟨6 + j.1, by omega⟩
  invFun k := if hk : k.1 < 6 then .inl ⟨k.1, hk⟩ else .inr ⟨k.1 - 6, by omega⟩
  left_inv
    | .inl i => by simp
    | .inr j => by
      have hn : ¬ (6 + j.1 < 6) := by omega
      simp [hn]
  right_inv k := by
    dsimp only
    split_ifs with hk
    · ext; rfl
    · ext; dsimp only; omega

/-- Transport `Perm α` along `κ : α ≃ β` as a `MulEquiv`. -/
def permCongrMulEquiv {α β : Type*} (κ : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := Equiv.permCongr κ
  map_mul' σ τ := by ext x; simp [Equiv.permCongr_apply]

/-- Transport `Perm α` along `κ : α ≃ β` as a `MonoidHom`. -/
def permCongrHom {α β : Type*} (κ : α ≃ β) : Perm α →* Perm β :=
  (permCongrMulEquiv κ).toMonoidHom

/-- Group homomorphism embedding `Perm (Fin 6) × Perm (Fin 6)` into `Perm (Fin 12)`. -/
def pairPerm6Hom : (Perm (Fin 6) × Perm (Fin 6)) →* Perm (Fin 12) where
  toFun p := Equiv.permCongr sumFin6Equiv (Equiv.sumCongr p.1 p.2)
  map_one' := by
    ext x
    rcases sumFin6Equiv.surjective x with ⟨i | j, rfl⟩ <;>
      simp [Equiv.permCongr_apply]
  map_mul' p q := by
    ext x
    rcases sumFin6Equiv.surjective x with ⟨i | j, rfl⟩ <;>
      simp [Equiv.permCongr_apply]

lemma pairPerm6Hom_injective : Function.Injective pairPerm6Hom := by
  rintro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ h
  ext i
  · have h1 := congrArg (fun π : Perm (Fin 12) => (π ⟨i.1, by omega⟩).1) h
    have hs : sumFin6Equiv.symm ⟨i.1, by omega⟩ = Sum.inl i :=
      sumFin6Equiv.symm_apply_eq.2 rfl
    change (sumFin6Equiv (Equiv.sumCongr σ₁ σ₂ (sumFin6Equiv.symm ⟨i.1, by omega⟩))).1 =
      (sumFin6Equiv (Equiv.sumCongr τ₁ τ₂ (sumFin6Equiv.symm ⟨i.1, by omega⟩))).1 at h1
    rw [hs] at h1
    exact h1
  · have h2 := congrArg (fun π : Perm (Fin 12) => (π ⟨6 + i.1, by omega⟩).1) h
    have hs : sumFin6Equiv.symm ⟨6 + i.1, by omega⟩ = Sum.inr i :=
      sumFin6Equiv.symm_apply_eq.2 rfl
    change (sumFin6Equiv (Equiv.sumCongr σ₁ σ₂ (sumFin6Equiv.symm ⟨6 + i.1, by omega⟩))).1 =
      (sumFin6Equiv (Equiv.sumCongr τ₁ τ₂ (sumFin6Equiv.symm ⟨6 + i.1, by omega⟩))).1 at h2
    rw [hs] at h2
    change 6 + (σ₂ i).1 = 6 + (τ₂ i).1 at h2
    exact Nat.add_left_cancel h2

lemma restrictPerm6L_pairPerm6Hom (σ₁ σ₂ : Perm (Fin 6)) :
    restrictPerm6L (pairPerm6Hom (σ₁, σ₂)) = σ₁ := by
  unfold restrictPerm6L
  have hperm := permOfArr_eq_some_of_perm (n := 6) (by omega)
    (fwd := Array.ofFn fun i : Fin 6 =>
      let y := pairPerm6Hom (σ₁, σ₂) ⟨i.1, by omega⟩
      if hy : y.1 < 6 then ⟨y.1, hy⟩ else i)
    (by simp) σ₁ (fun i => by
      have hy_eq : pairPerm6Hom (σ₁, σ₂) ⟨i.1, by omega⟩ = ⟨(σ₁ i).1, by omega⟩ := by
        change sumFin6Equiv (Equiv.sumCongr σ₁ σ₂ (sumFin6Equiv.symm ⟨i.1, by omega⟩)) = _
        have hs : sumFin6Equiv.symm ⟨i.1, by omega⟩ = .inl i := by simp [sumFin6Equiv]
        rw [hs]; simp [sumFin6Equiv]
      simp only [Array.getElem_ofFn, hy_eq, Fin.isLt, ↓reduceDIte, Fin.eta])
  simp only [hperm, Option.getD_some]

lemma restrictPerm6R_pairPerm6Hom (σ₁ σ₂ : Perm (Fin 6)) :
    restrictPerm6R (pairPerm6Hom (σ₁, σ₂)) = σ₂ := by
  unfold restrictPerm6R
  have hperm := permOfArr_eq_some_of_perm (n := 6) (by omega)
    (fwd := Array.ofFn fun i : Fin 6 =>
      let y := pairPerm6Hom (σ₁, σ₂) ⟨6 + i.1, by omega⟩
      if hy : 6 ≤ y.1 ∧ y.1 < 12 then ⟨y.1 - 6, by omega⟩ else i)
    (by simp) σ₂ (fun i => by
      have hy_eq : pairPerm6Hom (σ₁, σ₂) ⟨6 + i.1, by omega⟩ = ⟨6 + (σ₂ i).1, by omega⟩ := by
        change sumFin6Equiv (Equiv.sumCongr σ₁ σ₂ (sumFin6Equiv.symm ⟨6 + i.1, by omega⟩)) = _
        have hn : ¬ (6 + i.1 < 6) := by omega
        have hs : sumFin6Equiv.symm ⟨6 + i.1, by omega⟩ = .inr i := by simp [sumFin6Equiv, hn]
        rw [hs]; simp [sumFin6Equiv]
      have hcond : 6 ≤ (⟨6 + (σ₂ i).1, by omega⟩ : Fin 12).1 ∧
          (⟨6 + (σ₂ i).1, by omega⟩ : Fin 12).1 < 12 := by
        dsimp only; omega
      simp only [Array.getElem_ofFn, hy_eq]
      split_ifs with hc
      · ext; dsimp only; omega
      · exact absurd hcond hc)
  simp only [hperm, Option.getD_some]

lemma genGroup_map_hom {n k : ℕ} (f : Perm (Fin n) →* Perm (Fin k)) (l : List (Perm (Fin n))) :
    genGroup (l.map f) = (genGroup l).map f := by
  unfold genGroup
  rw [MonoidHom.map_closure]
  congr 1; ext x; simp

lemma subgroup_map_commutator {G H : Type*} [Group G] [Group H] (f : G →* H) (A B : Subgroup G) :
    ⁅A, B⁆.map f = ⁅A.map f, B.map f⁆ := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
    intro a ha b hb
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.commutator_mem_commutator ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  · rw [Subgroup.commutator_le]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator ha hb, map_commutatorElement _ _ _⟩

lemma galPermGroup_map_permCongrHom {K E : Type*} [Field K] [Field E] [Algebra K E]
    (f : K[X]) [Fact ((f.map (algebraMap K E)).Splits)]
    {α β : Type*} (e : α ≃ f.rootSet E) (κ : α ≃ β) :
    (galPermGroup f E e).map (permCongrHom κ) = galPermGroup f E (κ.symm.trans e) := by
  ext π
  simp only [Subgroup.mem_map, galPermGroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    refine ⟨σ, ?_⟩
    ext x
    change (κ.permCongr (galPerm f E e σ)) x = galPerm f E (κ.symm.trans e) σ x
    simp [galPerm, Equiv.permCongr_apply]
  · rintro ⟨σ, rfl⟩
    refine ⟨galPerm f E e σ, ⟨σ, rfl⟩, ?_⟩
    ext x
    change (κ.permCongr (galPerm f E e σ)) x = galPerm f E (κ.symm.trans e) σ x
    simp [galPerm, Equiv.permCongr_apply]

end PairPerm6HomAndCongr

section IrredFromTransitive

/-- If `g.toK K` is monic and separable and `galPermGroup (g.toK K) ℂ e` acts transitively on `ι`,
then `g.toK K` is irreducible. -/
theorem irred_of_galPermGroup_isPretransitive {K : NFData} {ι : Type*} [Nonempty ι]
    {g : NFPoly} (hmon : (g.toK K).Monic) (hsep : (g.toK K).Separable)
    (e : ι ≃ (g.toK K).rootSet ℂ) (htr : IsPretransitive (galPermGroup (g.toK K) ℂ e) ι) :
    Irreducible (g.toK K) := by
  have : Fact (((g.toK K).map (algebraMap K.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let i0 : ι := Classical.arbitrary ι
  let r0 : (g.toK K).rootSet ℂ := e i0
  have hr0 : Polynomial.aeval (r0 : ℂ) (g.toK K) = 0 :=
    (Polynomial.mem_rootSet_of_ne hmon.ne_zero).1 r0.2
  have hint : IsIntegral K.field (r0 : ℂ) := ⟨g.toK K, hmon, hr0⟩
  set q := minpoly K.field (r0 : ℂ)
  have hall : ∀ z : (g.toK K).rootSet ℂ, Polynomial.aeval (z : ℂ) q = 0 := fun z => by
    obtain ⟨⟨_, σ, rfl⟩, hσ⟩ := htr.exists_smul_eq i0 (e.symm z)
    have hrσ : σ • r0 = z := by
      have h2 := congrArg e hσ
      change e (galPerm (g.toK K) ℂ e σ i0) = e (e.symm z) at h2
      rwa [galPerm_apply, Equiv.apply_symm_apply] at h2
    let sf := splittingFieldLabel (g.toK K) ℂ e
    have hsf0 : algebraMap (g.toK K).SplittingField ℂ (sf i0) = (r0 : ℂ) := by
      simpa using algebraMap_splittingFieldLabel (g.toK K) ℂ e i0
    have hsf_z : algebraMap (g.toK K).SplittingField ℂ (σ (sf i0)) = (z : ℂ) := by
      rw [← splittingFieldLabel_galPerm (g.toK K) ℂ e σ i0,
        algebraMap_splittingFieldLabel, galPerm_apply, hrσ]
    have h0_sf : Polynomial.aeval (sf i0 : (g.toK K).SplittingField) q = 0 := by
      apply (algebraMap (g.toK K).SplittingField ℂ).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hsf0]
      exact minpoly.aeval K.field (r0 : ℂ)
    have hσ_sf := Polynomial.aeval_algHom_apply σ.toAlgHom (sf i0 : (g.toK K).SplittingField) q
    rw [h0_sf, map_zero] at hσ_sf
    rw [← hsf_z]
    change Polynomial.aeval (algebraMap (g.toK K).SplittingField ℂ (σ.toAlgHom _)) q = 0
    rw [Polynomial.aeval_algebraMap_apply, hσ_sf, map_zero]
  have hle_deg : (g.toK K).natDegree ≤ q.natDegree := by
    let _instFin : Fintype (q.rootSet ℂ) := Fintype.ofFinite _
    have hcard_r := Polynomial.card_rootSet_eq_natDegree hsep
      (IsAlgClosed.splits ((g.toK K).map (algebraMap K.field ℂ)))
    have hle1 : Fintype.card ((g.toK K).rootSet ℂ) ≤ Fintype.card (q.rootSet ℂ) :=
      Fintype.card_le_of_injective
        (fun z => ⟨z.1, (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint)).2 (hall z)⟩)
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hle2 : Fintype.card (q.rootSet ℂ) ≤ q.natDegree := by
      rw [show Fintype.card (q.rootSet ℂ) = (q.aroots ℂ).toFinset.card from by
        rw [← Set.toFinset_card]; congr 1; ext z; rw [Set.mem_toFinset]; rfl]
      exact (Multiset.toFinset_card_le _).trans (by
        simpa [Polynomial.natDegree_map_eq_of_injective (algebraMap K.field ℂ).injective] using
          Polynomial.card_roots' (q.map (algebraMap K.field ℂ)))
    omega
  obtain ⟨u, hu⟩ := minpoly.dvd K.field (r0 : ℂ) hr0
  have hu0 : u ≠ 0 := fun h0 => hmon.ne_zero (by simpa [h0] using hu)
  have hu_deg : u.natDegree = 0 := by
    have hdm : (q * u).natDegree = q.natDegree + u.natDegree :=
      Polynomial.natDegree_mul (minpoly.ne_zero hint) hu0
    rw [← hu] at hdm; omega
  have hu_eq : u = Polynomial.C 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hint).leadingCoeff, one_mul] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg, ← Polynomial.leadingCoeff_C (u.coeff 0),
      ← Polynomial.eq_C_of_natDegree_eq_zero hu_deg, ← hlc]
  rw [hu, hu_eq, map_one, mul_one]
  exact minpoly.irreducible hint

end IrredFromTransitive

end GaloisGroups.E2E.Primitive
