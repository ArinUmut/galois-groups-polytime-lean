import Mathlib
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Arena
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Main.GroupOrderOrbit
import GaloisGroups.E2E.Geometry.YAffine
import GaloisGroups.E2E.CameronGalois.Resolvents

/-!
# QRH-free Complex–`A4` bridge for `(Q)`, `(Y2)`, `(Y)`, and `(L)`

This module provides:
* `cosetsP`: polynomial-time BFS coset transversal for `S ≤ A` when `[A : S] ≤ bound`, with
  `cosetsP_sound`, `cosetsP_complete`, and `cosetsP_cost`;
* `solveViaAlpha0P`: relative resolvent solver over `K₀ = ℚ(α₀)` using `mkAlpha0NF`,
  `GroupOrderOrbit.orbitP` / `transv`, `SymPolyNF.symPolyNFP`, `Core.resVals`, and
  `RelNF.landauLabRelP`, with `solveViaAlpha0P_spec` and `solveViaAlpha0P_cost`;
* `famYSepP` and `famLSepP`: computable `S₀`-invariant separators on `A₀ / S₀` for families `(Y)`
  and `(L)` (`MultilinearSepFamilyP` on `4`-tuple `A`-orbits plus `p1ResSLP` and `alpha0ScanP`);
* `complexA4BridgeAffQRHFreeP`: QRH-free solver covering `(Q)`, `(Y2)`, `(Y)`, and `(L)`.
-/

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv MulAction IntermediateField
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.OuterSubs GaloisGroups.E2E.Primitive

/-! ### Bounded BFS coset transversal `cosetsP` -/

section CosetsBFS

private def memCosetListP (n : ℕ) (sGens acc : List (Perm (Fin n))) (cand : Perm (Fin n)) :
    GProg Bool :=
  acc.foldlM (fun found c' =>
    if found = true then pure true
    else memGenListP n sGens [normPerm (c'⁻¹ * cand)]) false

private def cosetInsertP (n : ℕ) (sGens : List (Perm (Fin n))) (bound : ℕ)
    (acc : List (Perm (Fin n))) (cand : Perm (Fin n)) : GProg (Option (List (Perm (Fin n)))) := do
  let found ← memCosetListP n sGens acc cand
  if found then pure (some acc)
  else if acc.length < bound then pure (some (acc ++ [normPerm cand]))
  else pure none

private def cosetRoundP (n : ℕ) (sGens steps : List (Perm (Fin n))) (bound : ℕ)
    (acc : List (Perm (Fin n))) : GProg (Option (List (Perm (Fin n)))) :=
  let cands := acc.flatMap fun c => steps.map fun g => normPerm (g * c)
  cands.foldlM (fun st? cand =>
    match st? with
    | none => pure none
    | some cur => cosetInsertP n sGens bound cur cand) (some acc)

private def cosetsAuxP (n : ℕ) (sGens steps : List (Perm (Fin n))) (bound : ℕ) :
    ℕ → List (Perm (Fin n)) → GProg (Option (List (Perm (Fin n))))
  | 0, _ => pure none
  | k + 1, acc => do
    let next? ← cosetRoundP n sGens steps bound acc
    match next? with
    | none => pure none
    | some next =>
      if next.length = acc.length then pure (some acc)
      else cosetsAuxP n sGens steps bound k next

/-- Bounded BFS coset transversal of `⟨sGens⟩` in `⟨aGens⟩` with size limit `bound`.

Uncharged local steps: candidate multiplication `(g * c)` and list length checks; membership tests
use charged `PolyTools.memGenListP`. -/
def cosetsP (n : ℕ) (sGens aGens : List (Perm (Fin n))) (bound : ℕ) :
    GProg (Option (List (Perm (Fin n)))) :=
  if 0 < bound then
    let steps := aGens ++ aGens.map Inv.inv
    cosetsAuxP n sGens steps bound (bound + 1) [1]
  else pure none

private def CosetInv {n : ℕ} (S A : Subgroup (Perm (Fin n))) (bound : ℕ)
    (acc : List (Perm (Fin n))) : Prop :=
  [(1 : Perm (Fin n))] <+: acc ∧
  acc.length ≤ bound ∧
  (∀ c ∈ acc, c ∈ A) ∧
  ∀ j₁ j₂ : Fin acc.length, ∀ s ∈ S, acc.get j₁ = acc.get j₂ * s → j₁ = j₂

private theorem memCosetListP_spec (O : GOracle) (n : ℕ) (sGens acc : List (Perm (Fin n)))
    (cand : Perm (Fin n)) :
    (memCosetListP n sGens acc cand).run O = true ↔
      ∃ c' ∈ acc, c'⁻¹ * cand ∈ genGroup sGens := by
  have hfold : ∀ (l : List (Perm (Fin n))) (init : Bool),
      (l.foldlM (fun found c' =>
        if found = true then pure true
        else memGenListP n sGens [normPerm (c'⁻¹ * cand)]) init).run O = true ↔
        init = true ∨ ∃ c' ∈ l, c'⁻¹ * cand ∈ genGroup sGens := by
    intro l
    induction l with
    | nil =>
      intro init
      simp [Prog.run_pure']
    | cons a l ih =>
      intro init
      simp only [List.foldlM_cons, Prog.run_bind, ih]
      cases init
      · simp only [Bool.false_eq_true, false_or, ite_false]
        rw [memGenListP_spec]
        simp only [List.mem_singleton, forall_eq, normPerm_eq]
        constructor
        · rintro (h | ⟨c', hc', hm⟩)
          · exact ⟨a, List.mem_cons_self, h⟩
          · exact ⟨c', List.mem_cons_of_mem _ hc', hm⟩
        · rintro ⟨c', hc', hm⟩
          rcases List.mem_cons.1 hc' with rfl | hc'
          · exact Or.inl hm
          · exact Or.inr ⟨c', hc', hm⟩
      · simp [Prog.run_pure']
  simpa [memCosetListP] using hfold acc false

private theorem cosetInv_append {n : ℕ} {S A : Subgroup (Perm (Fin n))} {bound : ℕ}
    {acc : List (Perm (Fin n))} (hinv : CosetInv S A bound acc)
    {cand : Perm (Fin n)} (hcA : cand ∈ A)
    (hnew : ¬ ∃ c' ∈ acc, c'⁻¹ * cand ∈ S) (hlen : acc.length < bound) :
    CosetInv S A bound (acc ++ [normPerm cand]) := by
  obtain ⟨hpref, _, hA, huniq⟩ := hinv
  refine ⟨hpref.trans (List.prefix_append _ _), by simp; omega, fun c hc => ?_, fun j₁ j₂ s hs heq => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact hA c hc
    · rw [List.mem_singleton.1 hc, normPerm_eq]; exact hcA
  · rw [List.get_eq_getElem, List.get_eq_getElem] at heq
    have hlt₁ : j₁.1 < acc.length ∨ j₁.1 = acc.length := by have := j₁.2; simp at this; omega
    have hlt₂ : j₂.1 < acc.length ∨ j₂.1 = acc.length := by have := j₂.2; simp at this; omega
    rcases hlt₁ with h1 | h1 <;> rcases hlt₂ with h2 | h2
    · rw [List.getElem_append_left h1, List.getElem_append_left h2] at heq
      have hfin := huniq ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ s hs (by simpa [List.get_eq_getElem] using heq)
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · rw [List.getElem_append_left h1, List.getElem_append_right (by omega)] at heq
      simp only [h2, Nat.sub_self, List.getElem_cons_zero, normPerm_eq] at heq
      exfalso
      apply hnew
      refine ⟨acc[j₁.1], List.getElem_mem h1, ?_⟩
      have hmem : (acc[j₁.1])⁻¹ * cand = s⁻¹ := by
        calc (acc[j₁.1])⁻¹ * cand = (cand * s)⁻¹ * cand := by rw [← heq]
          _ = s⁻¹ := by group
      rw [hmem]
      exact S.inv_mem hs
    · rw [List.getElem_append_right (by omega), List.getElem_append_left h2] at heq
      simp only [h1, Nat.sub_self, List.getElem_cons_zero, normPerm_eq] at heq
      exfalso
      apply hnew
      refine ⟨acc[j₂.1], List.getElem_mem h2, ?_⟩
      have hmem : (acc[j₂.1])⁻¹ * cand = s := by
        calc (acc[j₂.1])⁻¹ * cand = (acc[j₂.1])⁻¹ * (acc[j₂.1] * s) := congrArg ((acc[j₂.1])⁻¹ * ·) heq
          _ = s := by group
      rw [hmem]
      exact hs
    · exact Fin.ext (h1.trans h2.symm)

private theorem cosetRoundP_inv (O : GOracle) {n : ℕ} {sGens steps : List (Perm (Fin n))}
    (hsteps : ∀ g ∈ steps, g ∈ genGroup steps)
    {A : Subgroup (Perm (Fin n))} (hsub : genGroup steps ≤ A) {bound : ℕ}
    {acc next : List (Perm (Fin n))} (hinv : CosetInv (genGroup sGens) A bound acc)
    (hcand : ∀ a ∈ steps, ∀ c ∈ acc, a * c ∈ A)
    (hrun : (cosetRoundP n sGens steps bound acc).run O = some next) :
    acc <+: next ∧ CosetInv (genGroup sGens) A bound next ∧
      (next.length = acc.length →
        ∀ g ∈ steps, ∀ c ∈ acc, ∃ c' ∈ acc, ∃ s ∈ genGroup sGens, g * c = c' * s) := by
  classical
  have hfold : ∀ (cands : List (Perm (Fin n))) (st : List (Perm (Fin n))),
      (∀ x ∈ cands, x ∈ A) →
      CosetInv (genGroup sGens) A bound st →
      (cands.foldlM (fun st? cand =>
        match st? with
        | none => pure none
        | some cur => cosetInsertP n sGens bound cur cand) (some st)).run O = some next →
      st <+: next ∧ CosetInv (genGroup sGens) A bound next ∧
        (next.length = st.length → ∀ cand ∈ cands, ∃ c' ∈ next, c'⁻¹ * cand ∈ genGroup sGens) := by
    intro cands
    induction cands with
    | nil =>
      intro st _ hst h0
      simp only [List.foldlM_nil, Prog.run_pure', Option.some.injEq] at h0
      subst h0
      exact ⟨List.prefix_rfl, hst, fun _ _ hx => by simp at hx⟩
    | cons cand rest ih =>
      intro st hcands hst h0
      simp only [List.foldlM_cons, Prog.run_bind] at h0
      have hcandA : cand ∈ A := hcands cand (List.mem_cons.2 (Or.inl rfl))
      have hrestA : ∀ x ∈ rest, x ∈ A := fun x hx => hcands x (List.mem_cons_of_mem _ hx)
      dsimp only [cosetInsertP] at h0
      rw [Prog.run_bind] at h0
      cases hmem : (memCosetListP n sGens st cand).run O
      · rw [hmem] at h0
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        split_ifs at h0 with hlt
        · rw [Prog.run_pure'] at h0
          have hnin : ¬ ∃ c' ∈ st, c'⁻¹ * cand ∈ genGroup sGens := by
            intro h
            have ht := (memCosetListP_spec O n sGens st cand).2 h
            rw [ht] at hmem
            simp at hmem
          have hst' := cosetInv_append hst hcandA hnin hlt
          obtain ⟨hpref, hinv', hlen⟩ := ih (st ++ [normPerm cand]) hrestA hst' h0
          have hpref_st : st <+: next := (List.prefix_append _ _).trans hpref
          refine ⟨hpref_st, hinv', fun heq => ?_⟩
          have : (st ++ [normPerm cand]).length ≤ next.length := hpref.length_le
          simp only [List.length_append, List.length_singleton] at this
          omega
        · rw [Prog.run_pure'] at h0
          have hnone : ∀ (l : List (Perm (Fin n))),
              (l.foldlM (fun st? cand =>
                match st? with
                | none => pure none
                | some cur => cosetInsertP n sGens bound cur cand) (none : Option (List (Perm (Fin n))))).run O = none := by
            intro l
            induction l with
            | nil => simp [Prog.run_pure']
            | cons _ l ihl => simp [List.foldlM_cons, ihl]
          have hnone' := hnone rest
          dsimp only [cosetInsertP] at hnone'
          rw [hnone'] at h0
          simp at h0
      · rw [hmem] at h0
        simp only [↓reduceIte, Prog.run_pure'] at h0
        obtain ⟨hpref, hinv', hlen⟩ := ih st hrestA hst h0
        refine ⟨hpref, hinv', fun heq cand' hcand' => ?_⟩
        rcases List.mem_cons.1 hcand' with rfl | hrest'
        · obtain ⟨c', hc', hm⟩ := (memCosetListP_spec O n sGens st cand').1 hmem
          exact ⟨c', hpref.subset hc', hm⟩
        · exact hlen heq cand' hrest'
  have hcandsA : ∀ x ∈ acc.flatMap fun c => steps.map fun g => normPerm (g * c), x ∈ A := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨c, hc, g, hg, rfl⟩ := hx
    rw [normPerm_eq]
    exact hcand g hg c hc
  obtain ⟨hpref, hinv', hclosed⟩ := hfold _ acc hcandsA hinv hrun
  refine ⟨hpref, hinv', fun heq g hg c hc => ?_⟩
  have hmem : normPerm (g * c) ∈ acc.flatMap fun c => steps.map fun g => normPerm (g * c) :=
    List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨g, hg, rfl⟩⟩
  obtain ⟨c', hc', hm⟩ := hclosed heq _ hmem
  rw [normPerm_eq] at hm
  exact ⟨c', ((hpref.eq_of_length heq.symm) ▸ hc'), c'⁻¹ * (g * c), hm, by group⟩

private theorem cosetInv_length_le_index {n : ℕ} {S A : Subgroup (Perm (Fin n))} {bound : ℕ}
    {acc : List (Perm (Fin n))} (hinv : CosetInv S A bound acc) :
    acc.length ≤ (S.subgroupOf A).index := by
  classical
  have hinj : Function.Injective (fun j : Fin acc.length =>
      (QuotientGroup.mk ⟨acc.get j, hinv.2.2.1 _ (List.get_mem acc j)⟩ : A ⧸ (S.subgroupOf A))) := by
    intro j₁ j₂ hq
    rw [QuotientGroup.eq] at hq
    have hinv_mem : (⟨acc.get j₁, _⟩ : A)⁻¹ * ⟨acc.get j₂, _⟩ ∈ S.subgroupOf A := hq
    rw [Subgroup.mem_subgroupOf] at hinv_mem
    have heq : acc.get j₁ = acc.get j₂ * ((acc.get j₁)⁻¹ * acc.get j₂)⁻¹ := by group
    exact hinv.2.2.2 j₁ j₂ _ (S.inv_mem hinv_mem) heq
  rw [← Fintype.card_fin acc.length, ← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective _ hinj).trans_eq (by rw [← Subgroup.index_eq_card])

private theorem cosetRoundP_complete (O : GOracle) {n : ℕ} {sGens steps : List (Perm (Fin n))}
    {A : Subgroup (Perm (Fin n))} {bound : ℕ} (hidx : ((genGroup sGens).subgroupOf A).index ≤ bound)
    {acc : List (Perm (Fin n))} (hinv : CosetInv (genGroup sGens) A bound acc)
    (hcand : ∀ a ∈ steps, ∀ c ∈ acc, a * c ∈ A) :
    ∃ next, (cosetRoundP n sGens steps bound acc).run O = some next := by
  have hfold : ∀ (cands : List (Perm (Fin n))) (st : List (Perm (Fin n))),
      (∀ x ∈ cands, x ∈ A) →
      CosetInv (genGroup sGens) A bound st →
      ∃ next, (cands.foldlM (fun st? cand =>
        match st? with
        | none => pure none
        | some cur => cosetInsertP n sGens bound cur cand) (some st)).run O = some next := by
    intro cands
    induction cands with
    | nil => intro st _ _; exact ⟨st, by simp [Prog.run_pure']⟩
    | cons cand rest ih =>
      intro st hcands hst
      simp only [List.foldlM_cons, Prog.run_bind]
      have hcandA : cand ∈ A := hcands cand (List.mem_cons.2 (Or.inl rfl))
      have hrestA : ∀ x ∈ rest, x ∈ A := fun x hx => hcands x (List.mem_cons_of_mem _ hx)
      dsimp only [cosetInsertP]
      rw [Prog.run_bind]
      cases hmem : (memCosetListP n sGens st cand).run O
      · have hnin : ¬ ∃ c' ∈ st, c'⁻¹ * cand ∈ genGroup sGens := by
          intro h
          have ht := (memCosetListP_spec O n sGens st cand).2 h
          rw [ht] at hmem
          simp at hmem
        have hst_weak : CosetInv (genGroup sGens) A (st.length + 1) st :=
          ⟨hst.1, Nat.le_succ _, hst.2.2.1, hst.2.2.2⟩
        have h1 : (st ++ [normPerm cand]).length ≤ ((genGroup sGens).subgroupOf A).index :=
          cosetInv_length_le_index (cosetInv_append hst_weak hcandA hnin (Nat.lt_succ_self _))
        have hlen_lt : st.length < bound := by
          simp only [List.length_append, List.length_singleton] at h1
          omega
        simp only [Bool.false_eq_true, ↓reduceIte, hlen_lt, Prog.run_pure']
        exact ih (st ++ [normPerm cand]) hrestA (cosetInv_append hst hcandA hnin hlen_lt)
      · simp only [↓reduceIte, Prog.run_pure']
        exact ih st hrestA hst
  have hcandsA : ∀ x ∈ acc.flatMap fun c => steps.map fun g => normPerm (g * c), x ∈ A := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨c, hc, g, hg, rfl⟩ := hx
    rw [normPerm_eq]
    exact hcand g hg c hc
  exact hfold _ acc hcandsA hinv

private theorem genGroup_steps_eq {n : ℕ} (aGens : List (Perm (Fin n))) :
    genGroup (aGens ++ aGens.map Inv.inv) = genGroup aGens := by
  refine le_antisymm ?_ ?_
  · rw [genGroup, Subgroup.closure_le]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Subgroup.subset_closure hx
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact (genGroup aGens).inv_mem (Subgroup.subset_closure ha)
  · rw [genGroup, Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure (List.mem_append.2 (Or.inl hx))

private theorem cosetsAuxP_sound (O : GOracle) {n : ℕ} {sGens aGens : List (Perm (Fin n))}
    {bound k : ℕ} {acc res : List (Perm (Fin n))}
    (hinv : CosetInv (genGroup sGens) (genGroup aGens) bound acc)
    (hrun : (cosetsAuxP n sGens (aGens ++ aGens.map Inv.inv) bound k acc).run O = some res) :
    acc <+: res ∧ CosetInv (genGroup sGens) (genGroup aGens) bound res ∧
      ∀ a ∈ genGroup aGens, ∀ j : Fin res.length,
        ∃ j' : Fin res.length, ∃ s ∈ genGroup sGens, a * res.get j = res.get j' * s := by
  induction k generalizing acc with
  | zero =>
    simp [cosetsAuxP, Prog.run_pure'] at hrun
  | succ k ih =>
    simp only [cosetsAuxP, Prog.run_bind] at hrun
    cases hround : (cosetRoundP n sGens (aGens ++ aGens.map Inv.inv) bound acc).run O with
    | none =>
      rw [hround] at hrun
      simp [Prog.run_pure'] at hrun
    | some next =>
      rw [hround] at hrun
      have hsteps_A : ∀ g ∈ aGens ++ aGens.map Inv.inv, g ∈ genGroup aGens := fun g hg => by
        rw [← genGroup_steps_eq aGens]
        exact Subgroup.subset_closure hg
      have hcand : ∀ a ∈ aGens ++ aGens.map Inv.inv, ∀ c ∈ acc, a * c ∈ genGroup aGens :=
        fun a ha c hc => (genGroup aGens).mul_mem (hsteps_A a ha) (hinv.2.2.1 c hc)
      obtain ⟨hpref, hinv', hcl⟩ := cosetRoundP_inv O
        (fun g hg => Subgroup.subset_closure hg)
        (genGroup_steps_eq aGens).le hinv hcand hround
      by_cases hlen : next.length = acc.length
      · dsimp only at hrun
        rw [if_pos hlen, Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        refine ⟨List.prefix_rfl, hinv, fun a ha j => ?_⟩
        rw [← genGroup_steps_eq aGens] at ha
        have hstep : ∀ g ∈ genGroup (aGens ++ aGens.map Inv.inv), ∀ j : Fin acc.length,
            ∃ j' : Fin acc.length, ∃ s ∈ genGroup sGens, g * acc.get j = acc.get j' * s := by
          intro g hg
          unfold genGroup at hg
          induction hg using Subgroup.closure_induction with
          | mem x hx =>
            intro j₀
            obtain ⟨c', hc', s, hs, heq⟩ := hcl hlen x hx (acc.get j₀) (List.get_mem acc j₀)
            obtain ⟨j', hj'⟩ := List.mem_iff_get.1 hc'
            exact ⟨j', s, hs, by rw [hj']; exact heq⟩
          | one => intro j₀; exact ⟨j₀, 1, (genGroup sGens).one_mem, by simp⟩
          | mul x y _ _ ihx ihy =>
            intro j₀
            obtain ⟨j₁, s₁, hs₁, h1⟩ := ihy j₀
            obtain ⟨j₂, s₂, hs₂, h2⟩ := ihx j₁
            exact ⟨j₂, s₂ * s₁, (genGroup sGens).mul_mem hs₂ hs₁, by
              calc (x * y) * acc.get j₀ = x * (y * acc.get j₀) := by group
                _ = x * (acc.get j₁ * s₁) := by rw [h1]
                _ = (x * acc.get j₁) * s₁ := by group
                _ = (acc.get j₂ * s₂) * s₁ := by rw [h2]
                _ = acc.get j₂ * (s₂ * s₁) := by group⟩
          | inv x _ ihx =>
            intro j₀
            let f : Fin acc.length → Fin acc.length := fun i => Classical.choose (ihx i)
            have hf_inj : Function.Injective f := by
              intro i₁ i₂ heq
              obtain ⟨s₁, hs₁, h1⟩ := Classical.choose_spec (ihx i₁)
              obtain ⟨s₂, hs₂, h2⟩ := Classical.choose_spec (ihx i₂)
              have hc : x * acc.get i₁ = acc.get (f i₁) * s₁ := h1
              have hd : x * acc.get i₂ = acc.get (f i₂) * s₂ := h2
              have heqc : acc.get (f i₁) = acc.get (f i₂) := congrArg acc.get heq
              have heq_f2 : acc.get (f i₂) = x * acc.get i₂ * s₂⁻¹ := by rw [hd]; group
              have hcos' : acc.get i₁ = acc.get i₂ * (s₂⁻¹ * s₁) := by
                calc acc.get i₁ = x⁻¹ * (x * acc.get i₁) := by group
                  _ = x⁻¹ * (acc.get (f i₁) * s₁) := by rw [hc]
                  _ = x⁻¹ * (acc.get (f i₂) * s₁) := by rw [heqc]
                  _ = x⁻¹ * ((x * acc.get i₂ * s₂⁻¹) * s₁) := by rw [heq_f2]
                  _ = acc.get i₂ * (s₂⁻¹ * s₁) := by group
              exact hinv.2.2.2 i₁ i₂ (s₂⁻¹ * s₁) ((genGroup sGens).mul_mem ((genGroup sGens).inv_mem hs₂) hs₁) hcos'
            obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf_inj j₀
            obtain ⟨s, hs, h1⟩ := Classical.choose_spec (ihx i)
            have h1' : x * acc.get i = acc.get j₀ * s := by simpa [f, hi] using h1
            exact ⟨i, s⁻¹, (genGroup sGens).inv_mem hs, by
              calc x⁻¹ * acc.get j₀ = x⁻¹ * (acc.get j₀ * s) * s⁻¹ := by group
                _ = x⁻¹ * (x * acc.get i) * s⁻¹ := by rw [← h1']
                _ = acc.get i * s⁻¹ := by group⟩
        exact hstep a ha j
      · dsimp only at hrun
        rw [if_neg hlen] at hrun
        obtain ⟨hpref', hinv'', hfin⟩ := ih hinv' hrun
        exact ⟨hpref.trans hpref', hinv'', hfin⟩

private theorem cosetsAuxP_complete (O : GOracle) {n : ℕ} {sGens aGens : List (Perm (Fin n))}
    {bound : ℕ} (hidx : ((genGroup sGens).subgroupOf (genGroup aGens)).index ≤ bound) :
    ∀ (k : ℕ) (acc : List (Perm (Fin n))),
      CosetInv (genGroup sGens) (genGroup aGens) bound acc →
      bound + 1 ≤ acc.length + k →
      ∃ res, (cosetsAuxP n sGens (aGens ++ aGens.map Inv.inv) bound k acc).run O = some res := by
  intro k
  induction k with
  | zero =>
    intro acc hinv hlen
    have := hinv.2.1
    omega
  | succ k ih =>
    intro acc hinv hlen
    simp only [cosetsAuxP, Prog.run_bind]
    have hsteps_A : ∀ g ∈ aGens ++ aGens.map Inv.inv, g ∈ genGroup aGens := fun g hg => by
      rw [← genGroup_steps_eq aGens]; exact Subgroup.subset_closure hg
    have hcand : ∀ a ∈ aGens ++ aGens.map Inv.inv, ∀ c ∈ acc, a * c ∈ genGroup aGens :=
      fun a ha c hc => (genGroup aGens).mul_mem (hsteps_A a ha) (hinv.2.2.1 c hc)
    obtain ⟨next, hround⟩ := cosetRoundP_complete O hidx hinv hcand
    rw [hround]
    have hinv_tup := cosetRoundP_inv O
      (fun g hg => Subgroup.subset_closure hg)
      (genGroup_steps_eq aGens).le hinv hcand hround
    by_cases hlen_eq : next.length = acc.length
    · exact ⟨acc, by simp [hlen_eq, Prog.run_pure']⟩
    · have hlt : acc.length < next.length := lt_of_le_of_ne hinv_tup.1.length_le (Ne.symm hlen_eq)
      simp only [hlen_eq, ↓reduceIte]
      exact ih next hinv_tup.2.1 (by omega)

theorem cosetsP_sound (O : GOracle) {n : ℕ} {sGens aGens : List (Perm (Fin n))} {bound : ℕ}
    {res : List (Perm (Fin n))} (hrun : (cosetsP n sGens aGens bound).run O = some res) :
    res.length ≤ bound ∧
    (1 : Perm (Fin n)) ∈ res ∧
    (∀ c ∈ res, c ∈ genGroup aGens) ∧
    (∀ a ∈ genGroup aGens, ∀ j : Fin res.length,
      ∃ j' : Fin res.length, ∃ s ∈ genGroup sGens, a * res.get j = res.get j' * s) ∧
    (∀ j₁ j₂ : Fin res.length, ∀ s ∈ genGroup sGens, res.get j₁ = res.get j₂ * s → j₁ = j₂) := by
  unfold cosetsP at hrun
  split_ifs at hrun with hpos
  · have hinv0 : CosetInv (genGroup sGens) (genGroup aGens) bound [1] :=
      ⟨List.prefix_rfl, Nat.succ_le_of_lt hpos, fun c hc => by
        rw [List.mem_singleton.1 hc]; exact (genGroup aGens).one_mem,
      fun j₁ j₂ _ _ _ => Fin.ext (by
        have h1 : j₁.1 < 1 := by simpa using j₁.2
        have h2 : j₂.1 < 1 := by simpa using j₂.2
        omega)⟩
    obtain ⟨hpref, hinv, hact⟩ := cosetsAuxP_sound O hinv0 hrun
    exact ⟨hinv.2.1, hinv.1.subset (by simp), hinv.2.2.1, hact, hinv.2.2.2⟩
  · simp [Prog.run_pure'] at hrun

theorem cosetsP_complete (O : GOracle) {n : ℕ} {sGens aGens : List (Perm (Fin n))} {bound : ℕ}
    (hpos : 0 < bound) (hidx : ((genGroup sGens).subgroupOf (genGroup aGens)).index ≤ bound) :
    ∃ res, (cosetsP n sGens aGens bound).run O = some res := by
  unfold cosetsP
  rw [if_pos hpos]
  have hinv0 : CosetInv (genGroup sGens) (genGroup aGens) bound [1] :=
    ⟨List.prefix_rfl, Nat.succ_le_of_lt hpos, fun c hc => by
      rw [List.mem_singleton.1 hc]; exact (genGroup aGens).one_mem,
    fun j₁ j₂ _ _ _ => Fin.ext (by
      have h1 : j₁.1 < 1 := by simpa using j₁.2
      have h2 : j₂.1 < 1 := by simpa using j₂.2
      omega)⟩
  exact cosetsAuxP_complete O hidx (bound + 1) [1] hinv0 (by simp)

theorem cosetsP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (sGens aGens : List (Perm (Fin n))) (bound : ℕ),
      (cosetsP n sGens aGens bound).cost O ≤
        K * (n + sGens.length + aGens.length + bound + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := cost_memGenListP hO
  let N : ℕ → ℕ → ℕ → ℕ → ℕ := fun n ls la b => n + ls + la + b
  have hmem_le : ∀ (n : ℕ) (sGens acc : List (Perm (Fin n))) (cand : Perm (Fin n)),
      (memCosetListP n sGens acc cand).cost O ≤
        acc.length * (Km * (n + sGens.length + 3) ^ Km) := by
    intro n sGens acc cand
    unfold memCosetListP
    have key : ∀ (l : List (Perm (Fin n))) (init : Bool),
        (l.foldlM (fun found c' =>
          if found = true then pure true else memGenListP n sGens [normPerm (c'⁻¹ * cand)]) init).cost O ≤
          l.length * (Km * (n + sGens.length + 3) ^ Km) := fun l init => by
      refine Prog.cost_foldlM_le O _ l init fun b c' _ => ?_
      cases b
      · exact (hKm n sGens [normPerm (c'⁻¹ * cand)]).trans (by simp [Nat.add_assoc])
      · simp
    exact key acc false
  have hround_le : ∀ (n : ℕ) (sGens steps acc : List (Perm (Fin n))) (bound : ℕ),
      acc.length ≤ bound →
      (cosetRoundP n sGens steps bound acc).cost O ≤
        bound * steps.length * (bound * (Km * (n + sGens.length + 3) ^ Km)) := by
    intro n sGens steps acc bound hacc
    unfold cosetRoundP
    have key : ∀ (cands : List (Perm (Fin n))) (st? : Option (List (Perm (Fin n)))),
        (∀ cur, st? = some cur → cur.length ≤ bound) →
        (cands.foldlM (fun st? cand =>
          match st? with
          | none => pure none
          | some cur => cosetInsertP n sGens bound cur cand) st?).cost O ≤
          cands.length * (bound * (Km * (n + sGens.length + 3) ^ Km)) := by
      intro cands
      induction cands with
      | nil => intro st? _; simp
      | cons cand rest ih =>
        intro st? hst
        simp only [List.foldlM_cons, Prog.cost_bind, List.length_cons]
        cases st? with
        | none =>
          simp only [Prog.cost_pure', Prog.run_pure', zero_add]
          exact (ih none (fun _ h => by simp at h)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
        | some cur =>
          have hcur : cur.length ≤ bound := hst cur rfl
          dsimp only [cosetInsertP]
          rw [Prog.cost_bind]
          have hstep : (memCosetListP n sGens cur cand).cost O ≤
              bound * (Km * (n + sGens.length + 3) ^ Km) :=
            (hmem_le n sGens cur cand).trans (Nat.mul_le_mul_right _ hcur)
          have hcont : ∀ b : Bool,
              ((if b then pure (some cur)
                else if cur.length < bound then pure (some (cur ++ [normPerm cand]))
                else pure none) : GProg (Option (List (Perm (Fin n))))).cost O = 0 := fun b => by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
            · simp
          have hrun_inv : ∀ next, ((do
              let found ← memCosetListP n sGens cur cand
              if found then pure (some cur)
              else if cur.length < bound then pure (some (cur ++ [normPerm cand]))
              else pure none)).run O = some next → next.length ≤ bound := by
            intro next hn
            rw [Prog.run_bind] at hn
            cases hfound : (memCosetListP n sGens cur cand).run O
            · rw [hfound] at hn; simp only [Bool.false_eq_true, ↓reduceIte] at hn
              split_ifs at hn with hlt
              · rw [Prog.run_pure', Option.some.injEq] at hn
                subst hn; simp; omega
              · simp [Prog.run_pure'] at hn
            · rw [hfound] at hn; simp only [↓reduceIte, Prog.run_pure', Option.some.injEq] at hn
              subst hn; exact hcur
          have ih_bound := ih _ hrun_inv
          have hc0 := hcont ((memCosetListP n sGens cur cand).run O)
          rw [hc0, add_zero]
          have htot := Nat.add_le_add hstep ih_bound
          rw [show bound * (Km * (n + sGens.length + 3) ^ Km) +
              rest.length * (bound * (Km * (n + sGens.length + 3) ^ Km)) =
            (rest.length + 1) * (bound * (Km * (n + sGens.length + 3) ^ Km)) by
              rw [Nat.add_mul, one_mul, add_comm]] at htot
          exact htot
    have hlen_cands : (acc.flatMap fun c => steps.map fun g => normPerm (g * c)).length ≤
        bound * steps.length := by
      have hf : (acc.flatMap fun c => steps.map fun g => normPerm (g * c)).length =
          acc.length * steps.length := by
        induction acc with
        | nil => simp
        | cons a l ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          rw [ih (Nat.le_of_succ_le hacc)]
          ring
      rw [hf]
      exact Nat.mul_le_mul_right _ hacc
    exact (key _ (some acc) (fun cur h => by cases h; exact hacc)).trans
      (Nat.mul_le_mul_right _ hlen_cands)
  have haux_le : ∀ (n : ℕ) (sGens steps : List (Perm (Fin n))) (bound k : ℕ)
      (acc : List (Perm (Fin n))), acc.length ≤ bound →
      (cosetsAuxP n sGens steps bound k acc).cost O ≤
        k * (bound * steps.length * (bound * (Km * (n + sGens.length + 3) ^ Km))) := by
    intro n sGens steps bound k
    induction k with
    | zero => intro acc _; simp [cosetsAuxP]
    | succ k ih =>
      intro acc hacc
      simp only [cosetsAuxP, Prog.cost_bind]
      have h1 := hround_le n sGens steps acc bound hacc
      have hcont : ((match (cosetRoundP n sGens steps bound acc).run O with
          | none => pure none
          | some next =>
            if next.length = acc.length then pure (some acc)
            else cosetsAuxP n sGens steps bound k next)).cost O ≤
          k * (bound * steps.length * (bound * (Km * (n + sGens.length + 3) ^ Km))) := by
        cases hrun : (cosetRoundP n sGens steps bound acc).run O
        · simp
        · rename_i next
          by_cases hlen : next.length = acc.length
          · simp [hlen, Prog.cost_pure']
          · simp only [hlen, ↓reduceIte]
            have hnext : next.length ≤ bound := by
              unfold cosetRoundP at hrun
              have hinv_fold : ∀ (cands : List (Perm (Fin n))) (st? : Option (List (Perm (Fin n)))),
                  (∀ cur, st? = some cur → cur.length ≤ bound) →
                  ∀ res, (cands.foldlM (fun st? cand =>
                    match st? with
                    | none => pure none
                    | some cur => cosetInsertP n sGens bound cur cand) st?).run O = some res →
                  res.length ≤ bound := by
                intro cands
                induction cands with
                | nil =>
                  intro st? hst res hr
                  exact hst res (by simpa [List.foldlM_nil, Prog.run_pure'] using hr)
                | cons cand rest ihc =>
                  intro st? hst res hr
                  simp only [List.foldlM_cons, Prog.run_bind] at hr
                  cases st? with
                  | none =>
                    exact ihc none (fun _ h => by simp at h) res hr
                  | some cur =>
                    refine ihc _ (fun cur' hc' => ?_) res hr
                    dsimp only [cosetInsertP] at hc'
                    rw [Prog.run_bind] at hc'
                    cases hfound : (memCosetListP n sGens cur cand).run O
                    · rw [hfound] at hc'; simp only [Bool.false_eq_true, ↓reduceIte] at hc'
                      split_ifs at hc' with hlt
                      · rw [Prog.run_pure', Option.some.injEq] at hc'
                        subst hc'; simp; omega
                      · simp [Prog.run_pure'] at hc'
                    · rw [hfound] at hc'; simp only [↓reduceIte, Prog.run_pure', Option.some.injEq] at hc'
                      subst hc'; exact hst cur rfl
              exact hinv_fold _ (some acc) (fun _ h => by cases h; exact hacc) next hrun
            exact ih next hnext
      rw [Nat.succ_mul]
      omega
  have hpoly : Core.PolyB fun X => (X + 1) * (X * (2 * X) * (X * (Km * (X + 3) ^ Km))) :=
    Core.polyB_mul (Core.polyB_add Core.polyB_id (Core.polyB_const 1))
      (Core.polyB_mul (Core.polyB_mul Core.polyB_id (Core.polyB_mul (Core.polyB_const 2) Core.polyB_id))
        (Core.polyB_mul Core.polyB_id (Core.polyB_mul (Core.polyB_const Km)
          (Core.polyB_pow (Core.polyB_add Core.polyB_id (Core.polyB_const 3)) Km))))
  obtain ⟨K, hK⟩ := hpoly
  refine ⟨K, fun n sGens aGens bound => (le_trans ?_ (hK (N n sGens.length aGens.length bound)))⟩
  unfold cosetsP
  split_ifs with hpos
  · have hlen1 : ([1] : List (Perm (Fin n))).length ≤ bound := Nat.succ_le_of_lt hpos
    refine (haux_le n sGens (aGens ++ aGens.map Inv.inv) bound (bound + 1) [1] hlen1).trans ?_
    set X := N n sGens.length aGens.length bound
    have hb : bound ≤ X := by dsimp only [X, N]; omega
    have hsteps : (aGens ++ aGens.map Inv.inv).length ≤ 2 * X := by
      dsimp only [X, N]; simp only [List.length_append, List.length_map]; omega
    have hns : n + sGens.length + 3 ≤ X + 3 := by dsimp only [X, N]; omega
    exact Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul hb hsteps)
        (Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hns _))))
  · simp

end CosetsBFS

/-! ### Relative resolvent solver over `K₀ = ℚ(α₀)`: `solveViaAlpha0P` -/

section SolveViaAlpha0

private theorem eval_var_slp {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    ({ gates := [SLPGate.var i] } : SLP n).eval x = x i := by
  simp [SLP.eval, SLP.values, slpScan_cons, slpScan_nil, SLPGate.eval, List.getLastD]

private theorem slp_cosets_stable_sub {n : ℕ} (S A : Subgroup (Perm (Fin n)))
    (cosets : List (Perm (Fin n)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (theta : SLP n)
    (htheta_inv : ∀ s ∈ S, ∀ x : Fin n → ℂ, (theta.relabel s).eval x = theta.eval x) :
    ∀ a ∈ A, ∀ x : Fin n → ℂ,
      Multiset.map (fun j : Fin cosets.length => ((theta.relabel (cosets.get j)).relabel a).eval x)
        Finset.univ.val =
      Multiset.map (fun j : Fin cosets.length => (theta.relabel (cosets.get j)).eval x)
        Finset.univ.val := by
  classical
  intro a ha x
  let step : Perm (Fin n) → Fin cosets.length → Fin cosets.length := fun g j =>
    if hg : g ∈ A then Classical.choose (hcos g hg j) else j
  have hstep_spec : ∀ g (hg : g ∈ A) j,
      ∃ s ∈ S, g * cosets.get j = cosets.get (step g j) * s := fun g hg j => by
    simp only [step, dif_pos hg]
    exact Classical.choose_spec (hcos g hg j)
  have hinv : Function.LeftInverse (step a⁻¹) (step a) ∧ Function.RightInverse (step a⁻¹) (step a) := by
    constructor <;> intro j
    · obtain ⟨s₁, hs₁, h1⟩ := hstep_spec a ha j
      obtain ⟨s₂, hs₂, h2⟩ := hstep_spec a⁻¹ (A.inv_mem ha) (step a j)
      have heq : cosets.get j = cosets.get (step a⁻¹ (step a j)) * (s₂ * s₁) := by
        calc cosets.get j = a⁻¹ * (a * cosets.get j) := by group
          _ = a⁻¹ * (cosets.get (step a j) * s₁) := by rw [h1]
          _ = (a⁻¹ * cosets.get (step a j)) * s₁ := by group
          _ = (cosets.get (step a⁻¹ (step a j)) * s₂) * s₁ := by rw [h2]
          _ = cosets.get (step a⁻¹ (step a j)) * (s₂ * s₁) := by group
      exact (hcos_uniq j (step a⁻¹ (step a j)) (s₂ * s₁) (S.mul_mem hs₂ hs₁) heq).symm
    · obtain ⟨s₁, hs₁, h1⟩ := hstep_spec a⁻¹ (A.inv_mem ha) j
      obtain ⟨s₂, hs₂, h2⟩ := hstep_spec a ha (step a⁻¹ j)
      have heq : cosets.get j = cosets.get (step a (step a⁻¹ j)) * (s₂ * s₁) := by
        calc cosets.get j = a * (a⁻¹ * cosets.get j) := by group
          _ = a * (cosets.get (step a⁻¹ j) * s₁) := by rw [h1]
          _ = (a * cosets.get (step a⁻¹ j)) * s₁ := by group
          _ = (cosets.get (step a (step a⁻¹ j)) * s₂) * s₁ := by rw [h2]
          _ = cosets.get (step a (step a⁻¹ j)) * (s₂ * s₁) := by group
      exact (hcos_uniq j (step a (step a⁻¹ j)) (s₂ * s₁) (S.mul_mem hs₂ hs₁) heq).symm
  let ea : Fin cosets.length ≃ Fin cosets.length := ⟨step a, step a⁻¹, hinv.1, hinv.2⟩
  have hval : ∀ j : Fin cosets.length,
      ((theta.relabel (cosets.get j)).relabel a).eval x =
        (theta.relabel (cosets.get (ea j))).eval x := fun j => by
    obtain ⟨s, hs, hst⟩ := hstep_spec a ha j
    have hcomp : ∀ (P : SLP n) (p q : Perm (Fin n)), (P.relabel q).relabel p = P.relabel (p * q) := by
      intro P p q
      cases P
      simp only [SLP.relabel, List.map_map]
      congr 1
      exact List.map_congr_left fun g _ => by cases g <;> rfl
    rw [hcomp, hst, ← hcomp, SLP.eval_relabel, htheta_inv s hs, ← SLP.eval_relabel]
    rfl
  simp_rw [hval]
  have heqU : Finset.univ.val.map (fun j => ea j) = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv ea)
  calc Multiset.map (fun j => (theta.relabel (cosets.get (ea j))).eval x) Finset.univ.val
      = Multiset.map (fun j => (theta.relabel (cosets.get j)).eval x)
          (Finset.univ.val.map (fun j => ea j)) := by rw [Multiset.map_map]; rfl
    _ = Multiset.map (fun j => (theta.relabel (cosets.get j)).eval x) Finset.univ.val := by
        rw [heqU]

/-- Solve `G / S` via `K₀ = ℚ(α₀)` (`mkAlpha0NF`), `SymPolyNF.symPolyNFP`, and `RelNF.landauLabRelP`
given a coset transversal `cosets ⊆ A₀` of `S₀` in `A₀` and an `S₀`-invariant separator `theta`.

Uncharged local steps: `List.finRange`, `SLP` relabelling, `resVals`, `transv` lookups, and
coset representative multiplication. -/
def solveViaAlpha0P (f : ℤ[X]) (a : List (ℚ × ℚ))
    (sGens aGens cosets : List (Perm (Fin f.natDegree)))
    (theta : SLP f.natDegree) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  if hpos : 0 < f.natDegree ∧ (1 : Perm (Fin f.natDegree)) ∈ cosets then
    let N := cosets.length
    have hN : 0 < N := List.length_pos_of_mem hpos.2
    let L ← orbitP aGens ⟨0, hpos.1⟩
    let E : Fin N → SLP f.natDegree := fun j => theta.relabel (cosets.get j)
    let M := f.natDegree * N
    let E_all : Fin M → SLP f.natDegree := fun k =>
      let i : Fin f.natDegree := ⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
      let j : Fin N := ⟨k.1 % N, Nat.mod_lt k.1 hN⟩
      (E j).relabel (transv L i)
    let prec := Core.resPrec f M E_all
    let Ksep := Core.resK f M E_all
    let c ← Core.labApproxP f a prec
    stepsP ((List.ofFn E).map SLP.size).sum
    let vals : List (ℚ × ℚ) := List.ofFn fun j : Fin N =>
      (E j).evalApprox prec fun i => c.getD i (0, 0)
    let thresh ← Core.powQP (1 / 4) (Ksep + 1)
    let ok ← Core.pairCheckP thresh vals
    if !ok then pure none
    else
      let K₀ ← mkAlpha0NF f a
      let p0_E := List.ofFn E
      let conjPairs := (List.finRange f.natDegree).map fun i =>
        (({ gates := [SLPGate.var i] } : SLP f.natDegree),
          p0_E.map fun Q => Q.relabel (transv L i))
      let H_rel ← symPolyNFP f a K₀ conjPairs
      let qEls? ← landauLabRelP K₀ H_rel vals N
      match qEls? with
      | none => pure none
      | some qEls =>
        if hlen : vals.length = N then
          let i0 : Fin N :=
            ((List.finRange N).find? fun i => decide (cosets.get i = 1)).getD ⟨0, hN⟩
          let c0inv : Perm (Fin f.natDegree) := (cosets.get i0)⁻¹
          let qReps := qEls.map fun τ =>
            let permN : Perm (Fin N) := Equiv.permCongr (finCongr hlen) τ
            normPerm (cosets.get (permN i0) * c0inv)
          stepsP (sGens.length + qReps.length + 1)
          pure (some (sGens ++ qReps))
        else pure none
  else pure none

private theorem nfPoly_toC_eq_map (K : NFData) (g : NFPoly) :
    g.toC K = (g.toK K).map (algebraMap K.field ℂ) := by
  induction g with
  | nil => simp [NFPoly.toC, NFPoly.toK]
  | cons c g ih =>
    simp only [NFPoly.toC, NFPoly.toK, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, ih]
    rfl

private theorem monic_toC_of_prod {K : NFData} {g : NFPoly} {N : ℕ} {v : Fin N → ℂ}
    (hm : (g.toK K).Monic) (hprod : g.toC K = ∏ j : Fin N, (X - C (v j))) :
    (g.toK K).natDegree = N := by
  have hmap : (g.toK K).map (algebraMap K.field ℂ) = ∏ j : Fin N, (X - C (v j)) := by
    rw [← nfPoly_toC_eq_map, hprod]
  have hd := congrArg Polynomial.natDegree hmap
  rw [hm.natDegree_map, Polynomial.natDegree_prod _ _ (fun j _ => X_sub_C_ne_zero _)] at hd
  simpa [Polynomial.natDegree_X_sub_C] using hd

private theorem separable_toK_of_prod {K : NFData} {g : NFPoly} {N : ℕ} {v : Fin N → ℂ}
    (hinj : Function.Injective v) (hprod : g.toC K = ∏ j : Fin N, (X - C (v j))) :
    (g.toK K).Separable := by
  have hsepC : ((g.toK K).map (algebraMap K.field ℂ)).Separable := by
    rw [← nfPoly_toC_eq_map, hprod, Polynomial.separable_prod_X_sub_C_iff]
    exact hinj
  exact (Polynomial.separable_map (algebraMap K.field ℂ)).1 hsepC

private noncomputable def relLabelOfProd {K : NFData} {g : NFPoly} {N : ℕ} {v : Fin N → ℂ}
    (hinj : Function.Injective v) (hprod : g.toC K = ∏ j : Fin N, (X - C (v j))) :
    Fin N ≃ (g.toK K).rootSet ℂ :=
  let hmem : ∀ j : Fin N, v j ∈ (g.toK K).rootSet ℂ := fun j => by
    have hne : g.toC K ≠ 0 := by rw [hprod]; exact Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero _
    have h0 : (g.toK K).map (algebraMap K.field ℂ) ≠ 0 := by rwa [← nfPoly_toC_eq_map]
    rw [Polynomial.mem_rootSet]
    refine ⟨(Polynomial.map_ne_zero_iff (algebraMap K.field ℂ).injective).1 h0, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← nfPoly_toC_eq_map, hprod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hcard : Fintype.card ((g.toK K).rootSet ℂ) = N := by
    have hsepC : ((g.toK K).map (algebraMap K.field ℂ)).Separable := by
      rw [← nfPoly_toC_eq_map, hprod, Polynomial.separable_prod_X_sub_C_iff]
      exact hinj
    have hspl : ((g.toK K).map (algebraMap K.field ℂ)).Splits := IsAlgClosed.splits _
    rw [Polynomial.card_rootSet_eq_natDegree ((Polynomial.separable_map (algebraMap K.field ℂ)).1 hsepC)
      (by simpa using hspl)]
    have hdeg := congrArg Polynomial.natDegree hprod
    have hnat : ((g.toK K).map (algebraMap K.field ℂ)).natDegree = (g.toK K).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap K.field ℂ).injective _
    rw [nfPoly_toC_eq_map, hnat, Polynomial.natDegree_prod _ _ (fun j _ => X_sub_C_ne_zero _)] at hdeg
    simpa [Polynomial.natDegree_X_sub_C] using hdeg
  Equiv.ofBijective (fun j => ⟨v j, hmem j⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun i j h => hinj (congrArg Subtype.val h), by simp [hcard]⟩)

private theorem relLabelOfProd_apply {K : NFData} {g : NFPoly} {N : ℕ} {v : Fin N → ℂ}
    (hinj : Function.Injective v) (hprod : g.toC K = ∏ j : Fin N, (X - C (v j))) (j : Fin N) :
    (relLabelOfProd hinj hprod j : ℂ) = v j := rfl

private theorem relLabelledBy_of_approx {K : NFData} {g : NFPoly} {N : ℕ} {v : Fin N → ℂ}
    (hinj : Function.Injective v) (hprod : g.toC K = ∏ j : Fin N, (X - C (v j)))
    {b : List (ℚ × ℚ)} (hb : ApproxLabels b v) :
    LabelledBy (g.toK K) b (relLabelOfProd hinj hprod) := by
  refine ⟨hb.1, fun i j hij => ?_⟩
  simpa [relLabelOfProd_apply] using hb.2 i j hij

private theorem landauLabRel_length {O : GOracle} {K : NFData} {g : NFPoly} {a : List (ℚ × ℚ)}
    {b : ℕ} {qEls : List (Perm (Fin a.length))}
    (h : (landauLabRelP K g a b).run O = some qEls) :
    qEls.length ≤ b := by
  unfold landauLabRelP at h
  rw [Prog.run_bind] at h
  change (match ansLandau O K g b with
    | none => pure none
    | some out => _ : GProg (Option (List (Perm (Fin a.length))))).run O = some qEls at h
  cases ho : ansLandau O K g b
  · rw [ho] at h
    simp [Prog.run_pure'] at h
  · rename_i out
    have hs := run_landauLabRelP_some (O := O) (K := K) (g := g) (a := a) (b := b) ho
    change (landauLabRelP K g a b).run O = _ at hs
    have hq' : (landauLabRelP K g a b).run O = some qEls := by
      unfold landauLabRelP
      rw [Prog.run_bind]
      change (match ansLandau O K g b with | none => pure none | some out => _ : GProg _).run O = some qEls
      rw [ho] at h ⊢
      exact h
    rw [hs] at hq'
    dsimp only at hq'
    unfold assembleRel at hq'
    split_ifs at hq' <;> first
      | exact Option.noConfusion hq'
      | (rw [Option.some.injEq] at hq'; rw [← hq', List.length_map]; exact List.length_take_le _ _)

private theorem slp_relabel_mul {n : ℕ} (P : SLP n) (p q : Perm (Fin n)) :
    P.relabel (p * q) = (P.relabel q).relabel p := by
  cases P
  simp only [SLP.relabel, List.map_map]
  congr 1
  exact List.map_congr_left fun g _ => by cases g <;> rfl

set_option maxHeartbeats 400000 in
theorem solveViaAlpha0P_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hpos : 0 < f.natDegree)
    (S A S₀ A₀ : Subgroup (Perm (Fin f.natDegree)))
    (sGens aGens : List (Perm (Fin f.natDegree)))
    (hsGens : genGroup sGens = S) (haGens : genGroup aGens = A)
    (hSG : S ≤ GalLab f ℓ) (hGA : GalLab f ℓ ≤ A)
    (hS_trans : ∀ i : Fin f.natDegree, ∃ s ∈ S, s ⟨0, hpos⟩ = i)
    (hS0_le : S₀ ≤ S)
    (hS0_stab : ∀ s ∈ S₀, s ⟨0, hpos⟩ = ⟨0, hpos⟩)
    (hA0_mem : ∀ g ∈ A, g ⟨0, hpos⟩ = ⟨0, hpos⟩ → g ∈ A₀)
    (hA0_le : A₀ ≤ A)
    (hA0_stab : ∀ g ∈ A₀, g ⟨0, hpos⟩ = ⟨0, hpos⟩)
    (hS0Norm : ∀ x ∈ A₀, ∀ s ∈ S₀, x * s * x⁻¹ ∈ S₀)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcosA0 : ∀ j : Fin cosets.length, cosets.get j ∈ A₀)
    (hc1 : (1 : Perm (Fin f.natDegree)) ∈ cosets)
    (hcos : ∀ x ∈ A₀, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S₀, x * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S₀,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (theta : SLP f.natDegree)
    (htheta_inv : ∀ s ∈ S₀, ∀ x : Fin f.natDegree → ℂ, (theta.relabel s).eval x = theta.eval x)
    (htheta_inj : Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j)))) :
    ∃ gens, (solveViaAlpha0P f a sGens aGens cosets theta).run O = some gens ∧
      genGroup gens = GalLab f ℓ ∧ gens.length ≤ sGens.length + cosets.length := by
  classical
  set N := cosets.length
  have hne : 0 < N := List.length_pos_of_mem hc1
  set L := orbit aGens ⟨0, hpos⟩
  have hL_run : (orbitP aGens ⟨0, hpos⟩).run O = L :=
    run_orbitP O aGens ⟨0, hpos⟩
  have hL_val := oValid_orbit aGens ⟨0, hpos⟩
  have hL_cl := orbit_closed aGens ⟨0, hpos⟩
  have hL_pref := prefix_orbit aGens ⟨0, hpos⟩
  have hL_keys : ∀ i : Fin f.natDegree, i ∈ orbKeys L := fun i => by
    rw [mem_orbKeys_iff hL_val hL_cl hL_pref]
    obtain ⟨s, hs, hsi⟩ := hS_trans i
    exact ⟨s, haGens.symm ▸ hGA (hSG hs), hsi⟩
  have htransv_mem : ∀ i : Fin f.natDegree, transv L i ∈ A := fun i => by
    rw [← haGens]
    exact (transv_spec hL_val (hL_keys i)).1
  have htransv_act : ∀ i : Fin f.natDegree, transv L i ⟨0, hpos⟩ = i := fun i =>
    (transv_spec hL_val (hL_keys i)).2
  have htransv_0 : transv L ⟨0, hpos⟩ = 1 :=
    transv_base hL_pref
  set E : Fin N → SLP f.natDegree := fun j => theta.relabel (cosets.get j)
  set M := f.natDegree * N
  let E_all : Fin M → SLP f.natDegree := fun k =>
    let i : Fin f.natDegree := ⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩
    let j : Fin N := ⟨k.1 % N, Nat.mod_lt k.1 hne⟩
    (E j).relabel (transv L i)
  have hA0_stab_E : ∀ x ∈ A₀, ∀ y : Fin f.natDegree → ℂ,
      Multiset.map (fun j : Fin N => ((E j).relabel x).eval y) Finset.univ.val =
      Multiset.map (fun j : Fin N => (E j).eval y) Finset.univ.val :=
    slp_cosets_stable_sub S₀ A₀ cosets hcos hcos_uniq theta htheta_inv
  have hGal_trans : ∀ π ∈ GalLab f ℓ, ∀ i : Fin f.natDegree,
      ∃ a₀ ∈ A₀, π * transv L i = transv L (π i) * a₀ := by
    intro π hπ i
    refine ⟨(transv L (π i))⁻¹ * π * transv L i, ?_, by group⟩
    refine hA0_mem _ (A.mul_mem (A.mul_mem (A.inv_mem (htransv_mem _)) (hGA hπ)) (htransv_mem _)) ?_
    simp only [Perm.mul_apply, htransv_act i]
    have h1 : (transv L (π i))⁻¹ (π i) = ⟨0, hpos⟩ := by
      rw [Perm.inv_eq_iff_eq]; exact (htransv_act (π i)).symm
    exact h1
  have hstab_all : ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun k : Fin M => slpVal ℓ ((E_all k).relabel π)) =
      Finset.univ.val.map fun k : Fin M => slpVal ℓ (E_all k) := by
    intro π hπ
    let eIJ : Fin f.natDegree × Fin N ≃ Fin M :=
      { toFun := fun p => ⟨p.1.1 * N + p.2.1, by
          calc p.1.1 * N + p.2.1 < p.1.1 * N + N := Nat.add_lt_add_left p.2.2 _
            _ = (p.1.1 + 1) * N := by ring
            _ ≤ f.natDegree * N := Nat.mul_le_mul_right N p.1.2⟩
        invFun := fun k =>
          (⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩,
           ⟨k.1 % N, Nat.mod_lt k.1 hne⟩)
        left_inv := fun ⟨i, j⟩ => Prod.ext
          (Fin.ext (by
            dsimp only
            rw [add_comm (i.1 * N), Nat.add_mul_div_right _ _ hne, Nat.div_eq_of_lt j.2, zero_add]))
          (Fin.ext (by
            dsimp only
            rw [add_comm (i.1 * N), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]))
        right_inv := fun k => Fin.ext (by
          dsimp only
          rw [Nat.mul_comm (k.1 / N) N, Nat.div_add_mod]) }
    have heval_pair : ∀ (i : Fin f.natDegree) (j : Fin N),
        E_all (eIJ (i, j)) = (E j).relabel (transv L i) := fun i j => by
      dsimp only [E_all, eIJ]
      have hd : (i.1 * N + j.1) / N = i.1 := by
        rw [add_comm (i.1 * N), Nat.add_mul_div_right _ _ hne, Nat.div_eq_of_lt j.2, zero_add]
      have hm : (i.1 * N + j.1) % N = j.1 := by
        rw [add_comm (i.1 * N), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      exact congrArg₂ (fun j' i' => (E j').relabel (transv L i')) (Fin.ext hm) (Fin.ext hd)
    have hre_univ : (Finset.univ.val : Multiset (Fin M)) =
        (Finset.univ.val : Multiset (Fin f.natDegree × Fin N)).map eIJ :=
      (congrArg Finset.val (Finset.map_univ_equiv eIJ)).symm
    rw [hre_univ, Multiset.map_map, Multiset.map_map]
    have hprod_bind : ∀ (F : Fin f.natDegree × Fin N → ℂ),
        Multiset.map F (Finset.univ.val : Multiset (Fin f.natDegree × Fin N)) =
        (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i =>
          Multiset.map (fun j : Fin N => F (i, j)) Finset.univ.val := fun F => by
      have hval : (Finset.univ.val : Multiset (Fin f.natDegree × Fin N)) =
          (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i =>
            Multiset.map (fun j : Fin N => (i, j)) Finset.univ.val := by
        rw [← Finset.univ_product_univ, Finset.product_val]
        rfl
      rw [hval, Multiset.map_bind]
      refine Multiset.bind_congr fun i _ => ?_
      rw [Multiset.map_map]
      rfl
    have h_step : ∀ i : Fin f.natDegree,
        Multiset.map (fun j : Fin N => slpVal ℓ (((E j).relabel (transv L i)).relabel π))
          Finset.univ.val =
        Multiset.map (fun j : Fin N => slpVal ℓ ((E j).relabel (transv L (π i))))
          Finset.univ.val := fun i => by
      obtain ⟨a₀, ha₀, heq⟩ := hGal_trans π hπ i
      have hsub : ∀ j : Fin N,
          slpVal ℓ (((E j).relabel (transv L i)).relabel π) =
          ((E j).relabel a₀).eval (fun idx => (ℓ (transv L (π i) idx) : ℂ)) := fun j => by
        simp only [slpVal]
        rw [← slp_relabel_mul, heq, slp_relabel_mul, SLP.eval_relabel]
        rfl
      have hrhs : ∀ j : Fin N,
          slpVal ℓ ((E j).relabel (transv L (π i))) =
          (E j).eval (fun idx => (ℓ (transv L (π i) idx) : ℂ)) := fun j => by
        simp only [slpVal, SLP.eval_relabel]; rfl
      simp_rw [hsub, hrhs]
      exact hA0_stab_E a₀ ha₀ _
    calc Multiset.map ((fun k => slpVal ℓ ((E_all k).relabel π)) ∘ eIJ) Finset.univ.val
        = (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i =>
            Multiset.map (fun j : Fin N => slpVal ℓ ((E_all (eIJ (i, j))).relabel π)) Finset.univ.val :=
              hprod_bind _
      _ = (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i =>
            Multiset.map (fun j : Fin N => slpVal ℓ ((E j).relabel (transv L (π i))))
              Finset.univ.val := by
              refine Multiset.bind_congr fun i _ => ?_
              simp_rw [heval_pair]
              exact h_step i
      _ = (Finset.univ.val.map π).bind fun i' =>
            Multiset.map (fun j : Fin N => slpVal ℓ ((E j).relabel (transv L i')))
              Finset.univ.val := by
              rw [Multiset.bind_map]
      _ = (Finset.univ.val : Multiset (Fin f.natDegree)).bind fun i' =>
            Multiset.map (fun j : Fin N => slpVal ℓ ((E j).relabel (transv L i')))
              Finset.univ.val := by
              rw [show (Finset.univ.val.map π : Multiset (Fin f.natDegree)) =
                (Finset.univ.map π.toEmbedding).val from rfl, Finset.map_univ_equiv]
      _ = Multiset.map ((fun k => slpVal ℓ (E_all k)) ∘ eIJ) Finset.univ.val := by
              rw [hprod_bind]
              simp only [Function.comp_def, heval_pair]
  set prec := Core.resPrec f M E_all
  set Ksep := Core.resK f M E_all
  set c := (Core.labApproxP f a prec).run O
  set vals : List (ℚ × ℚ) := List.ofFn fun j : Fin N => (E j).evalApprox prec fun i => c.getD i (0, 0)
  have herr : ∀ j : Fin N, ‖toC (vals.getD j (0, 0)) - slpVal ℓ (E j)‖ ≤ ((2 : ℝ) ^ (Ksep + 3))⁻¹ := by
    intro j
    have hm := hg.1
    obtain ⟨-, hc⟩ := Core.labApprox_spec hO hg prec
    have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => Core.norm_root_le hm (ℓ k).2
    have hxy : ∀ k : Fin f.natDegree, ‖toC (c.getD k (0, 0)) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ prec)⁻¹ := fun k => by
      have := (hc k).le; rwa [zpow_neg, zpow_natCast] at this
    let kj : Fin M := ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_left N hpos)⟩
    have hE_kj : E_all kj = (E j).relabel (transv L ⟨0, hpos⟩) := by
      dsimp only [E_all, kj]
      have hd : j.1 / N = 0 := Nat.div_eq_of_lt j.2
      have hm' : j.1 % N = j.1 := Nat.mod_eq_of_lt j.2
      have h0 : (⟨j.1 / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_le j.2 (Nat.le_mul_of_pos_right N hpos))⟩ :
          Fin f.natDegree) = ⟨0, hpos⟩ := Fin.ext hd
      have hj : (⟨j.1 % N, Nat.mod_lt _ hne⟩ : Fin N) = j := Fin.ext hm'
      rw [h0, hj]
    have hΔ_eq : Core.slpΔ (E j) = Core.slpΔ (E_all kj) := by
      rw [hE_kj]
      simp only [Core.slpΔ, slp_size_relabel, slp_deg_relabel]
    have hΔj : Core.slpΔ (E j) ≤ ((List.ofFn E_all).map Core.slpΔ).sum := by
      rw [hΔ_eq]; exact Core.slpΔ_le_sum_ofFn E_all kj
    have hprec : prec = Ksep + 3 + ((List.ofFn E_all).map Core.slpΔ).sum * (polySize f + 4) := rfl
    have hp : Core.slpΔ (E j) * (polySize f + 4) ≤ prec := by
      rw [hprec]
      calc Core.slpΔ (E j) * (polySize f + 4) ≤ ((List.ofFn E_all).map Core.slpΔ).sum * (polySize f + 4) :=
            Nat.mul_le_mul_right _ hΔj
        _ ≤ _ := Nat.le_add_left _ _
    have hget : vals.getD j (0, 0) = (E j).evalApprox prec fun i => c.getD i (0, 0) := by
      simp [vals, List.getD_eq_getElem, List.getElem_ofFn]
    rw [hget]
    refine (Core.slp_err (E j) (fun k => (ℓ k : ℂ)) _ hroot hxy hp).trans ?_
    calc ((2 : ℝ) ^ prec)⁻¹ * 2 ^ (Core.slpΔ (E j) * (polySize f + 4))
        ≤ ((2 : ℝ) ^ prec)⁻¹ * 2 ^ (((List.ofFn E_all).map Core.slpΔ).sum * (polySize f + 4)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔj)) (by positivity)
      _ = ((2 : ℝ) ^ (Ksep + 3))⁻¹ := by
          rw [hprec, pow_add, mul_inv]; field_simp
  have hE0 : ∀ q : Fin N,
      slpVal ℓ (E_all ⟨q.1, lt_of_lt_of_le q.2 (Nat.le_mul_of_pos_left N hpos)⟩) = slpVal ℓ (E q) := by
    intro q
    dsimp only [E_all]
    have h0 : (⟨q.1 / N, Nat.div_lt_of_lt_mul (lt_of_lt_of_le q.2 (Nat.le_mul_of_pos_right N hpos))⟩ :
        Fin f.natDegree) = ⟨0, hpos⟩ := Fin.ext (Nat.div_eq_of_lt q.2)
    have hq : (⟨q.1 % N, Nat.mod_lt _ hne⟩ : Fin N) = q := Fin.ext (Nat.mod_eq_of_lt q.2)
    rw [h0, hq, htransv_0]
    simp [slpVal, SLP.eval_relabel]
  have hsep_gap : ∀ i j : Fin N, i ≠ j →
      ((2 : ℝ) ^ Ksep)⁻¹ ≤ ‖slpVal ℓ (E i) - slpVal ℓ (E j)‖ := by
    intro i j hij
    have hne_val : slpVal ℓ (E i) ≠ slpVal ℓ (E j) := fun h => hij (htheta_inj h)
    rw [← hE0 i, ← hE0 j]
    exact Core.res_sep hg.1 ℓ E_all hstab_all (by rw [hE0 i, hE0 j]; exact hne_val)
  have hok_true : (Core.pairCheckP ((1 / 4) ^ (Ksep + 1)) vals).run O = true := by
    rw [Core.run_pairCheckP hO]
    intro i j hi hj hij
    have hvlen : vals.length = N := by simp [vals]
    rw [hvlen] at hi hj
    have hsep := hsep_gap ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))
    have e1 := herr ⟨i, hi⟩
    have e2 := herr ⟨j, hj⟩
    have hu : ((2 : ℝ) ^ (Ksep + 3))⁻¹ = ((2 : ℝ) ^ Ksep)⁻¹ / 8 := by
      rw [pow_add, mul_inv]; norm_num; ring
    rw [hu] at e1 e2
    have hθ : ((((1 / 4 : ℚ) ^ (Ksep + 1)) : ℚ) : ℝ) = (((2 : ℝ) ^ Ksep)⁻¹ / 2) ^ 2 := by
      rw [Core.quarter_pow_cast']
      congr 1
      rw [pow_succ, mul_inv]
      ring
    have tri : ‖slpVal ℓ (E ⟨i, hi⟩) - slpVal ℓ (E ⟨j, hj⟩)‖ ≤
        ‖slpVal ℓ (E ⟨i, hi⟩) - toC (vals.getD i (0, 0))‖ +
        ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ +
        ‖toC (vals.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj⟩)‖ := by
      calc _ = ‖(slpVal ℓ (E ⟨i, hi⟩) - toC (vals.getD i (0, 0))) +
            (toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))) +
            (toC (vals.getD j (0, 0)) - slpVal ℓ (E ⟨j, hj⟩))‖ := by congr 1; ring
        _ ≤ _ := norm_add₃_le
    rw [norm_sub_rev (slpVal ℓ (E ⟨i, hi⟩)) (toC (vals.getD i (0, 0)))] at tri
    have h3 : 3 * ((2 : ℝ) ^ Ksep)⁻¹ / 4 ≤ ‖toC (vals.getD i (0, 0)) - toC (vals.getD j (0, 0))‖ := by
      linarith
    rw [← Rat.cast_lt (K := ℝ), Core.distSq_cast, hθ]
    have h5 := pow_le_pow_left₀ (by positivity) h3 2
    have hpos_u : (0 : ℝ) < ((2 : ℝ) ^ Ksep)⁻¹ := by positivity
    nlinarith
  have happrox : ApproxLabels vals (fun j => slpVal ℓ (E j)) := by
    refine ⟨by simp [vals], fun i j hij => ?_⟩
    have hsep := hsep_gap i j hij
    have e1 := herr i
    have e2 := herr j
    have hu : ((2 : ℝ) ^ (Ksep + 3))⁻¹ = ((2 : ℝ) ^ Ksep)⁻¹ / 8 := by
      rw [pow_add, mul_inv]; norm_num; ring
    rw [hu] at e1 e2
    have hpos_u : (0 : ℝ) < ((2 : ℝ) ^ Ksep)⁻¹ := by positivity
    have tri := norm_sub_le_norm_sub_add_norm_sub (slpVal ℓ (E i)) (toC (vals.getD i (0, 0)))
      (slpVal ℓ (E j))
    rw [norm_sub_rev (slpVal ℓ (E i)) (toC (vals.getD i (0, 0)))] at tri
    linarith
  set K₀ := (mkAlpha0NF f a).run O
  obtain ⟨hK₀_val, hK₀_gen⟩ := mkAlpha0NF_valid_and_gen hO hg hpos
  have hK₀_μ : K₀.μ = f := by simp [K₀, run_mkAlpha0NF]
  set p0_E := List.ofFn E
  set conjPairs := (List.finRange f.natDegree).map fun i =>
    (({ gates := [SLPGate.var i] } : SLP f.natDegree),
      p0_E.map fun Q => Q.relabel (transv L i))
  have hfr_finRange : (List.finRange f.natDegree).head? = some ⟨0, hpos⟩ := by
    have hmem : ∀ (k : ℕ) (hk : 0 < k), (List.finRange k).head? = some ⟨0, hk⟩ := by
      rintro (_ | k) hk
      · exact absurd hk (Nat.lt_irrefl 0)
      · simp [List.finRange_succ]
    exact hmem f.natDegree hpos
  have hconj_spec : SymPolyNFSpec f a ℓ K₀ conjPairs := by
    refine ⟨hg, hK₀_val, by simp [conjPairs, hK₀_μ],
      ({ gates := [SLPGate.var ⟨0, hpos⟩] }, p0_E.map fun Q => Q.relabel (transv L ⟨0, hpos⟩)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.mem_map.2 ⟨⟨0, hpos⟩, List.mem_finRange _, rfl⟩
    · simp [conjPairs, List.head?_map, hfr_finRange]
    · exact hK₀_gen.symm
    · intro π hπ hfix
      have hfix0 : π ⟨0, hpos⟩ = ⟨0, hpos⟩ := ℓ.injective (Subtype.ext (by
        have h1 : slpVal ℓ (({ gates := [SLPGate.var ⟨0, hpos⟩] } : SLP f.natDegree).relabel π) =
            (ℓ (π ⟨0, hpos⟩) : ℂ) := by simp [slpVal, SLP.eval_relabel, eval_var_slp]
        rw [h1, hK₀_gen] at hfix; exact hfix))
      have hπA0 : π ∈ A₀ := hA0_mem π (hGA hπ) hfix0
      have hmap_lhs : (Multiset.map (fun Q : SLP f.natDegree => slpVal ℓ (Q.relabel π))
          (p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩))) =
          Multiset.map (fun j : Fin N => ((E j).relabel π).eval (fun idx => (ℓ idx : ℂ)))
            Finset.univ.val := by
        rw [htransv_0]
        rw [show (↑(p0_E.map fun Q : SLP f.natDegree => Q.relabel (1 : Perm (Fin f.natDegree))) :
              Multiset (SLP f.natDegree)) =
            Multiset.map (fun Q : SLP f.natDegree => Q.relabel (1 : Perm (Fin f.natDegree))) ↑p0_E from rfl,
          Multiset.map_map]
        simp only [Function.comp_def, slpVal, ← slp_relabel_mul, mul_one, p0_E]
        rw [show (↑(List.ofFn E) : Multiset (SLP f.natDegree)) = Finset.univ.val.map E from
          (Core.univ_val_map_eq_ofFn E).symm, Multiset.map_map]; rfl
      have hmap_rhs : (Multiset.map (slpVal ℓ)
          (p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩))) =
          Multiset.map (fun j : Fin N => (E j).eval (fun idx => (ℓ idx : ℂ)))
            Finset.univ.val := by
        rw [htransv_0]
        rw [show (↑(p0_E.map fun Q : SLP f.natDegree => Q.relabel (1 : Perm (Fin f.natDegree))) :
              Multiset (SLP f.natDegree)) =
            Multiset.map (fun Q : SLP f.natDegree => Q.relabel (1 : Perm (Fin f.natDegree))) ↑p0_E from rfl,
          Multiset.map_map]
        have h1 : ∀ Q : SLP f.natDegree, slpVal ℓ (Q.relabel (1 : Perm (Fin f.natDegree))) =
            Q.eval (fun idx => (ℓ idx : ℂ)) :=
          fun Q => by simp [slpVal, SLP.eval_relabel]
        simp_rw [Function.comp_def, h1, p0_E]
        rw [show (↑(List.ofFn E) : Multiset (SLP f.natDegree)) = Finset.univ.val.map E from
          (Core.univ_val_map_eq_ofFn E).symm, Multiset.map_map]; rfl
      dsimp only
      rw [show (↑((p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩)).map
            fun Q : SLP f.natDegree => slpVal ℓ (Q.relabel π)) : Multiset ℂ) =
          Multiset.map (fun Q : SLP f.natDegree => slpVal ℓ (Q.relabel π))
            ↑(p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩)) from rfl]
      rw [show (↑((p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩)).map
            (slpVal ℓ)) : Multiset ℂ) =
          Multiset.map (slpVal ℓ)
            ↑(p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩)) from rfl]
      rw [hmap_lhs, hmap_rhs]
      exact hA0_stab_E π hπA0 _
    · intro p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      simp
    · rw [List.map_map]
      have hfn : (fun x => slpVal ℓ (({ gates := [SLPGate.var x] } : SLP f.natDegree))) =
          fun i : Fin f.natDegree => (ℓ i : ℂ) := funext fun i => by simp [slpVal, eval_var_slp]
      change (List.map (fun x => slpVal ℓ ({ gates := [SLPGate.var x] } : SLP f.natDegree))
        (List.finRange f.natDegree)).Nodup
      rw [hfn]
      exact (List.nodup_finRange f.natDegree).map fun i j h => ℓ.injective (Subtype.ext h)
    · intro p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      rw [hK₀_μ]
      exact (ℓ i).2
    · intro p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
      have htrans_f : ∃ π ∈ GalLab f ℓ, π ⟨0, hpos⟩ = i := by
        have htr := galLab_isPretransitive hg.1 hg.2.1 ℓ
        obtain ⟨⟨π, hπ⟩, hπ0⟩ := @MulAction.IsPretransitive.exists_smul_eq (GalLab f ℓ) (Fin f.natDegree) _ htr ⟨0, hpos⟩ i
        exact ⟨π, hπ, hπ0⟩
      obtain ⟨π, hπ, hπ0⟩ := htrans_f
      refine ⟨π, hπ, ?_, ?_⟩
      · simp [slpVal, SLP.eval_relabel, eval_var_slp, hπ0]
      · let a₀ : Perm (Fin f.natDegree) := (transv L i)⁻¹ * π
        have ha₀_fix : a₀ ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
          simp only [a₀, Perm.mul_apply, hπ0]
          rw [Perm.inv_eq_iff_eq]; exact (htransv_act i).symm
        have ha₀ : a₀ ∈ A₀ := hA0_mem a₀ (A.mul_mem (A.inv_mem (htransv_mem i)) (hGA hπ)) ha₀_fix
        have hrel_eq : transv L i = π * a₀⁻¹ := by simp [a₀]
        have ha₀_inv : a₀⁻¹ ∈ A₀ := A₀.inv_mem ha₀
        have h_lhs : (Multiset.map (slpVal ℓ) (p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L i))) =
            Multiset.map (fun j : Fin N => ((E j).relabel ⇑(a₀⁻¹)).eval (fun idx => (ℓ (π idx) : ℂ)))
              Finset.univ.val := by
          rw [hrel_eq]
          rw [show (↑(p0_E.map fun Q : SLP f.natDegree => Q.relabel ⇑(π * a₀⁻¹)) : Multiset (SLP f.natDegree)) =
              Multiset.map (fun Q : SLP f.natDegree => Q.relabel ⇑(π * a₀⁻¹)) ↑p0_E from rfl,
            Multiset.map_map]
          have heq1 : ∀ Q : SLP f.natDegree, slpVal ℓ (Q.relabel ⇑(π * a₀⁻¹)) =
              (Q.relabel ⇑(a₀⁻¹)).eval (fun idx => (ℓ (π idx) : ℂ)) := fun Q => by
            rw [slpVal, slp_relabel_mul, SLP.eval_relabel]; rfl
          simp_rw [Function.comp_def, heq1, p0_E]
          rw [show (↑(List.ofFn E) : Multiset (SLP f.natDegree)) = Finset.univ.val.map E from
            (Core.univ_val_map_eq_ofFn E).symm, Multiset.map_map]; rfl
        have h_rhs : (Multiset.map (fun Q : SLP f.natDegree => slpVal ℓ (Q.relabel π))
            (p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩))) =
            Multiset.map (fun j : Fin N => (E j).eval (fun idx => (ℓ (π idx) : ℂ)))
              Finset.univ.val := by
          rw [htransv_0]
          rw [show (↑(p0_E.map fun Q : SLP f.natDegree => Q.relabel (1 : Perm (Fin f.natDegree))) :
                Multiset (SLP f.natDegree)) =
              Multiset.map (fun Q : SLP f.natDegree => Q.relabel (1 : Perm (Fin f.natDegree))) ↑p0_E from rfl,
            Multiset.map_map]
          have heq1 : ∀ Q : SLP f.natDegree, slpVal ℓ ((Q.relabel (1 : Perm (Fin f.natDegree))).relabel π) =
              Q.eval (fun idx => (ℓ (π idx) : ℂ)) := fun Q => by
            simp only [slpVal, ← slp_relabel_mul, mul_one, SLP.eval_relabel]; rfl
          simp_rw [Function.comp_def, heq1, p0_E]
          rw [show (↑(List.ofFn E) : Multiset (SLP f.natDegree)) = Finset.univ.val.map E from
            (Core.univ_val_map_eq_ofFn E).symm, Multiset.map_map]; rfl
        dsimp only
        rw [show (↑((p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L i)).map (slpVal ℓ)) : Multiset ℂ) =
            Multiset.map (slpVal ℓ) ↑(p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L i)) from rfl]
        rw [show (↑((p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩)).map
              fun Q : SLP f.natDegree => slpVal ℓ (Q.relabel π)) : Multiset ℂ) =
            Multiset.map (fun Q : SLP f.natDegree => slpVal ℓ (Q.relabel π))
              ↑(p0_E.map fun Q : SLP f.natDegree => Q.relabel (transv L ⟨0, hpos⟩)) from rfl]
        rw [h_lhs, h_rhs]
        exact hA0_stab_E a₀⁻¹ ha₀_inv _
  set H_rel := (symPolyNFP f a K₀ conjPairs).run O
  obtain ⟨hH_monic, hH_toC⟩ := symPolyNF_spec hO hconj_spec
  have hH_prod : H_rel.toC K₀ = ∏ j : Fin N, (X - C (slpVal ℓ (E j))) := by
    rw [hH_toC]
    simp only [conjPairs, List.head?_map, hfr_finRange, Option.map_some, Option.getD_some, htransv_0, p0_E]
    rw [List.map_map]
    have h_eq : ∀ j : Fin N, X - C (slpVal ℓ ((E j).relabel (1 : Perm (Fin f.natDegree)))) =
        X - C (slpVal ℓ (E j)) := fun j => by
      simp [slpVal, SLP.eval_relabel]
    rw [show (List.ofFn E).map ((fun Q => X - C (slpVal ℓ Q)) ∘ fun Q => Q.relabel (1 : Perm (Fin f.natDegree))) =
        List.ofFn (fun j => X - C (slpVal ℓ (E j))) by
      rw [List.map_ofFn]; exact congrArg List.ofFn (funext h_eq)]
    exact List.prod_ofFn
  have hH_sep : (H_rel.toK K₀).Separable := separable_toK_of_prod htheta_inj hH_prod
  let ℓ_H : Fin N ≃ (H_rel.toK K₀).rootSet ℂ := relLabelOfProd htheta_inj hH_prod
  have hlen_vals : vals.length = N := by simp [vals]
  let e_H : Fin vals.length ≃ (H_rel.toK K₀).rootSet ℂ := (finCongr hlen_vals).trans ℓ_H
  have hH_lab : LabelledBy (H_rel.toK K₀) vals e_H := by
    refine ⟨by simp [vals], fun i j hij => ?_⟩
    have h1 := happrox.2 (finCongr hlen_vals i) (finCongr hlen_vals j) (fun h => hij ((finCongr hlen_vals).injective h))
    simp only [e_H, Equiv.trans_apply, relLabelOfProd_apply]
    exact h1
  -- Relate `GalLab (H_rel.toK K₀) ℓ_H` over `K₀.field` to `G₀ = { π ∈ GalLab f ℓ | π 0 = 0 }`
  have hK₀_mem_f : K₀.gen ∈ (fQ f).rootSet ℂ := hK₀_gen ▸ (ℓ ⟨0, hpos⟩).2
  let F : IntermediateField ℚ ℂ := K₀.field
  let f_K : F[X] := (fQ f).map (algebraMap ℚ F)
  have hF_le0 : F ≤ rootField (fQ f) ℂ := IntermediateField.adjoin_le_iff.2
    (Set.singleton_subset_iff.2 (mem_rootField (fQ f) ℂ hK₀_mem_f))
  let E_f : IntermediateField F ℂ := IntermediateField.extendScalars hF_le0
  have hEF_eq : E_f.restrictScalars ℚ = rootField (fQ f) ℂ :=
    IntermediateField.extendScalars_restrictScalars hF_le0
  have hmem_ℓ : ∀ i : Fin f.natDegree, (ℓ i : ℂ) ∈ E_f := fun i => by
    have h := mem_rootField (fQ f) ℂ (ℓ i).2
    rw [← hEF_eq] at h
    exact h
  let y : Fin f.natDegree → E_f := fun i => ⟨(ℓ i : ℂ), hmem_ℓ i⟩
  have hy_val : ∀ i : Fin f.natDegree, (y i : ℂ) = (ℓ i : ℂ) := fun _ => rfl
  let v : Fin N → E_f := fun idx => ⟨slpVal ℓ (E idx), by
    have hm : ((E idx).eval y).1 = slpVal ℓ (E idx) := by
      change E_f.val.toRingHom ((E idx).eval y) = slpVal ℓ (E idx)
      rw [SLP.eval_map]; exact congrArg (fun z => (E idx).eval z) (funext hy_val)
    rw [← hm]; exact ((E idx).eval y).2⟩
  have hv_inj : Function.Injective v := fun i j h => htheta_inj (congrArg Subtype.val h)
  have hH_Ef : (H_rel.toK K₀).map (algebraMap F E_f) = ∏ j : Fin N, (X - C (v j)) := by
    apply Polynomial.map_injective (algebraMap E_f ℂ) (algebraMap E_f ℂ).injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F E_f ℂ, ← nfPoly_toC_eq_map, hH_prod,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [v]
  have hr_mem : ∀ r : (fQ f).rootSet ℂ, (r : ℂ) ∈ E_f := fun r => by
    have h := mem_rootField (fQ f) ℂ r.2
    rw [← hEF_eq] at h
    exact h
  let rootAct : Gal(E_f/F) → (fQ f).rootSet ℂ → (fQ f).rootSet ℂ := fun σ r =>
    ⟨(σ ⟨r.1, hr_mem r⟩ : ℂ),
     by
       have h0 : aeval (⟨r.1, hr_mem r⟩ : E_f) f_K = 0 := by
         have hrt := (mem_rootSet_of_ne (fQ_ne_zero hg.1.ne_zero)).1 r.2
         apply Subtype.ext
         change E_f.val (aeval (⟨r.1, hr_mem r⟩ : E_f) f_K) = 0
         rw [← Polynomial.aeval_algHom_apply]
         simpa [f_K, Polynomial.aeval_map_algebraMap] using hrt
       have hσ0 := congrArg σ h0
       rw [map_zero] at hσ0
       change σ.toAlgHom (aeval (⟨r.1, hr_mem r⟩ : E_f) f_K) = 0 at hσ0
       rw [← Polynomial.aeval_algHom_apply] at hσ0
       have h1 := congrArg E_f.val hσ0
       rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1
       exact (mem_rootSet_of_ne (fQ_ne_zero hg.1.ne_zero)).2 (by
         simpa [f_K, Polynomial.aeval_map_algebraMap] using h1)⟩
  let act_G0 : Gal(E_f/F) →* Perm (Fin f.natDegree) :=
    { toFun := fun σ => ℓ.trans ((Equiv.ofBijective (rootAct σ)
        ((Fintype.bijective_iff_injective_and_card (rootAct σ)).2
          ⟨fun r₁ r₂ h => by
            have hc : (σ ⟨r₁.1, hr_mem r₁⟩ : ℂ) = (σ ⟨r₂.1, hr_mem r₂⟩ : ℂ) :=
              congrArg (fun x : (fQ f).rootSet ℂ => (x : ℂ)) h
            exact Subtype.ext (congrArg (fun z : E_f => (z : ℂ)) (σ.injective (Subtype.ext hc))),
           rfl⟩)).trans ℓ.symm)
      map_one' := Equiv.ext fun i => ℓ.injective (Subtype.ext (by simp [rootAct]))
      map_mul' := fun σ τ => Equiv.ext fun i => ℓ.injective (Subtype.ext (by
        simp [rootAct])) }
  have hact_G0_val : ∀ (σ : Gal(E_f/F)) (i : Fin f.natDegree), σ (y i) = y (act_G0 σ i) := fun σ i => by
    apply Subtype.ext
    change (σ ⟨(ℓ i : ℂ), hmem_ℓ i⟩ : ℂ) = (ℓ (act_G0 σ i) : ℂ)
    simp [act_G0, rootAct]
  have hact_G0_mem : ∀ σ : Gal(E_f/F), act_G0 σ ∈ GalLab f ℓ := fun σ => by
    rw [GalLab, mem_galPermGroup_iff_adjoin]
    refine ⟨(IntermediateField.equivOfEq hEF_eq).symm.trans ((σ.restrictScalars ℚ).trans
      (IntermediateField.equivOfEq hEF_eq)), fun i => ?_⟩
    exact congrArg Subtype.val (hact_G0_val σ i)
  have hact_G0_fix : ∀ σ : Gal(E_f/F), act_G0 σ ⟨0, hpos⟩ = ⟨0, hpos⟩ := fun σ => by
    apply ℓ.injective; apply Subtype.ext
    have hK0_eq : y ⟨0, hpos⟩ = algebraMap F E_f ⟨K₀.gen, IntermediateField.mem_adjoin_simple_self ℚ K₀.gen⟩ := by
      apply Subtype.ext; exact hK₀_gen.symm
    have hfix := congrArg Subtype.val ((hact_G0_val σ ⟨0, hpos⟩).symm.trans (by
      rw [hK0_eq, AlgEquiv.commutes, ← hK0_eq]))
    simpa [hy_val] using hfix
  have hact_G0_surj : ∀ π ∈ GalLab f ℓ, π ⟨0, hpos⟩ = ⟨0, hpos⟩ →
      ∃ σ : Gal(E_f/F), act_G0 σ = π := fun π hπ hπ0 => by
    rw [GalLab, mem_galPermGroup_iff_adjoin] at hπ
    obtain ⟨χ, hχ⟩ := hπ
    have hχ_gen : χ ⟨K₀.gen, mem_rootField (fQ f) ℂ hK₀_mem_f⟩ =
        ⟨K₀.gen, mem_rootField (fQ f) ℂ hK₀_mem_f⟩ := by
      apply Subtype.ext
      have hk0 : (⟨K₀.gen, mem_rootField (fQ f) ℂ hK₀_mem_f⟩ : rootField (fQ f) ℂ) =
          ⟨(ℓ ⟨0, hpos⟩ : ℂ), mem_rootField (fQ f) ℂ (ℓ ⟨0, hpos⟩).2⟩ := Subtype.ext hK₀_gen
      rw [hk0]
      have := hχ ⟨0, hpos⟩
      simpa [hK₀_gen, hπ0] using this
    have hF_le : F ≤ (rootField (fQ f) ℂ) := by
      rw [← hEF_eq]
      exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2
        (by rw [hEF_eq]; exact mem_rootField (fQ f) ℂ hK₀_mem_f))
    have hχ_fix : ∀ c : F, (χ ⟨c.1, hF_le c.2⟩ : ℂ) = c.1 := by
      let g₁ : F →ₐ[ℚ] ℂ := (rootField (fQ f) ℂ).val.comp (χ.toAlgHom.comp (IntermediateField.inclusion hF_le))
      let g₂ : F →ₐ[ℚ] ℂ := F.val
      have hg12 : g₁ = g₂ := IntermediateField.adjoin_algHom_ext ℚ fun x hx => by
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact congrArg Subtype.val hχ_gen
      intro c
      exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ c) hg12
    have hz_mem : ∀ z : E_f, (z : ℂ) ∈ rootField (fQ f) ℂ := fun z =>
      hEF_eq ▸ (show (z : ℂ) ∈ E_f.restrictScalars ℚ from z.2)
    have hz_back : ∀ w : rootField (fQ f) ℂ, (w : ℂ) ∈ E_f := fun w => by
      change (w : ℂ) ∈ E_f.restrictScalars ℚ; rw [hEF_eq]; exact w.2
    let σ : Gal(E_f/F) :=
      { toFun := fun z => ⟨(χ ⟨z.1, hz_mem z⟩ : ℂ), hz_back (χ ⟨z.1, hz_mem z⟩)⟩
        invFun := fun z => ⟨(χ.symm ⟨z.1, hz_mem z⟩ : ℂ), hz_back (χ.symm ⟨z.1, hz_mem z⟩)⟩
        left_inv := fun z => Subtype.ext (congrArg Subtype.val (χ.symm_apply_apply ⟨z.1, hz_mem z⟩))
        right_inv := fun z => Subtype.ext (congrArg Subtype.val (χ.apply_symm_apply ⟨z.1, hz_mem z⟩))
        map_mul' := fun x y' => Subtype.ext (congrArg Subtype.val (χ.map_mul ⟨x.1, hz_mem x⟩ ⟨y'.1, hz_mem y'⟩))
        map_add' := fun x y' => Subtype.ext (congrArg Subtype.val (χ.map_add ⟨x.1, hz_mem x⟩ ⟨y'.1, hz_mem y'⟩))
        commutes' := fun c => Subtype.ext (hχ_fix c) }
    refine ⟨σ, Equiv.ext fun i => ℓ.injective (Subtype.ext ?_)⟩
    have h1 := congrArg Subtype.val (hact_G0_val σ i)
    have h2 : (σ (y i) : ℂ) = (χ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) := rfl
    rw [← h1, h2, hχ i]
  let stepA0 : Perm (Fin f.natDegree) → Fin N → Fin N := fun g idx =>
    if hg0 : g ∈ A₀ then Classical.choose (hcos g hg0 idx) else idx
  have hstep_spec : ∀ g (hg0 : g ∈ A₀) idx,
      ∃ s ∈ S₀, g * cosets.get idx = cosets.get (stepA0 g idx) * s := fun g hg0 idx => by
    simp only [stepA0, dif_pos hg0]; exact Classical.choose_spec (hcos g hg0 idx)
  have hstep_mul : ∀ g₁ g₂, g₁ ∈ A₀ → g₂ ∈ A₀ → ∀ idx, stepA0 (g₁ * g₂) idx = stepA0 g₁ (stepA0 g₂ idx) := by
    intro g₁ g₂ hg₁ hg₂ idx
    obtain ⟨s₁, hs₁, h1⟩ := hstep_spec g₂ hg₂ idx
    obtain ⟨s₂, hs₂, h2⟩ := hstep_spec g₁ hg₁ (stepA0 g₂ idx)
    obtain ⟨s₃, hs₃, h3⟩ := hstep_spec (g₁ * g₂) (A₀.mul_mem hg₁ hg₂) idx
    have heq : cosets.get (stepA0 (g₁ * g₂) idx) = cosets.get (stepA0 g₁ (stepA0 g₂ idx)) * ((s₂ * s₁) * s₃⁻¹) := by
      have hh1 : g₂ * cosets.get idx = cosets.get (stepA0 g₂ idx) * s₁ := h1
      have hh2 : g₁ * cosets.get (stepA0 g₂ idx) = cosets.get (stepA0 g₁ (stepA0 g₂ idx)) * s₂ := h2
      have hh3 : g₁ * g₂ * cosets.get idx = cosets.get (stepA0 (g₁ * g₂) idx) * s₃ := h3
      rw [← mul_inv_cancel_right (cosets.get (stepA0 (g₁ * g₂) idx)) s₃, ← hh3, mul_assoc g₁ g₂, hh1,
        ← mul_assoc g₁, hh2]
      group
    exact hcos_uniq _ _ _ (S₀.mul_mem (S₀.mul_mem hs₂ hs₁) (S₀.inv_mem hs₃)) heq
  have hstep_one : ∀ idx, stepA0 1 idx = idx := fun idx => by
    obtain ⟨s, hs, h1⟩ := hstep_spec 1 A₀.one_mem idx
    have h1' : cosets.get idx = cosets.get (stepA0 1 idx) * s := by simpa using h1
    exact (hcos_uniq idx (stepA0 1 idx) s hs h1').symm
  let cosetPerm : A₀ →* Perm (Fin N) :=
    { toFun := fun g =>
        ⟨stepA0 g.1, stepA0 g.1⁻¹,
          fun idx => by rw [← hstep_mul g.1⁻¹ g.1 (A₀.inv_mem g.2) g.2, inv_mul_cancel, hstep_one],
          fun idx => by rw [← hstep_mul g.1 g.1⁻¹ g.2 (A₀.inv_mem g.2), mul_inv_cancel, hstep_one]⟩
      map_one' := Equiv.ext fun idx => hstep_one idx
      map_mul' := fun g₁ g₂ => Equiv.ext fun idx => hstep_mul g₁.1 g₂.1 g₁.2 g₂.2 idx }
  let toA0 : Gal(E_f/F) →* A₀ :=
    { toFun := fun σ => ⟨act_G0 σ, hA0_mem _ (hGA (hact_G0_mem σ)) (hact_G0_fix σ)⟩
      map_one' := Subtype.ext act_G0.map_one
      map_mul' := fun σ τ => Subtype.ext (act_G0.map_mul σ τ) }
  let act_H : Gal(E_f/F) →* Perm (Fin N) := cosetPerm.comp toA0
  have hv_eq_eval : ∀ idx : Fin N, v idx = (E idx).eval y := fun idx => by
    apply Subtype.ext
    change slpVal ℓ (E idx) = (E_f.val.toRingHom ((E idx).eval y))
    rw [SLP.eval_map]
    exact congrArg (fun z => (E idx).eval z) (funext (fun i => (hy_val i).symm))
  have hveq : ∀ (σ : Gal(E_f/F)) (idx : Fin N), v (act_H σ idx) = σ (v idx) := by
    intro σ idx
    apply Subtype.ext
    have h1 : (σ (v idx) : ℂ) = (((E idx).eval (fun i => σ (y i)) : E_f) : ℂ) := by
      rw [hv_eq_eval idx]
      have hmap := SLP.eval_map σ.toRingHom (E idx) y
      exact congrArg Subtype.val hmap
    obtain ⟨s, hs, heq⟩ := hstep_spec (act_G0 σ) (hA0_mem _ (hGA (hact_G0_mem σ)) (hact_G0_fix σ)) idx
    have h2 : ((E idx).eval (fun i => σ (y i)) : E_f) =
        (theta.relabel (act_G0 σ * cosets.get idx)).eval y := by
      simp_rw [hact_G0_val σ]
      change (theta.relabel (cosets.get idx)).eval (y ∘ act_G0 σ) = _
      rw [← SLP.eval_relabel (theta.relabel (cosets.get idx)) (act_G0 σ) y, ← slp_relabel_mul]
    have hact_eq : act_H σ idx = stepA0 (act_G0 σ) idx := rfl
    have h3 : ((theta.relabel (cosets.get (stepA0 (act_G0 σ) idx) * s)).eval y : E_f) =
        ((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y := by
      rw [hact_eq, slp_relabel_mul]
    have h4 : (E_f.val (((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y) : ℂ) =
        ((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval (fun i => (ℓ i : ℂ)) := by
      have hm := SLP.eval_map E_f.val.toRingHom ((theta.relabel s).relabel (cosets.get (act_H σ idx))) y
      change E_f.val (((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y) = _
      rw [show E_f.val (((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y) =
          E_f.val.toRingHom (((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y) from rfl, hm]
      exact congrArg (fun z => ((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval z)
        (funext hy_val)
    rw [h1, congrArg Subtype.val h2, heq, congrArg Subtype.val h3]
    change _ = (E_f.val (((theta.relabel s).relabel (cosets.get (act_H σ idx))).eval y) : ℂ)
    rw [h4, SLP.eval_relabel, htheta_inv s hs, ← SLP.eval_relabel]
    rfl
  have hmem_H : ∀ τ : Perm (Fin N),
      τ ∈ galPermGroup (H_rel.toK K₀) ℂ ℓ_H ↔
      ∃ σ : Gal(E_f/F), ∀ idx : Fin N, act_H σ idx = τ idx := fun τ => by
    have hsepQ : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
    have hsepF : f_K.Separable := Polynomial.Separable.map (f := algebraMap ℚ F) hsepQ
    haveI : IsSplittingField ℚ (rootField (fQ f) ℂ) (fQ f) :=
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
    have hspl0 : ((fQ f).map (algebraMap ℚ (rootField (fQ f) ℂ))).Splits :=
      IsSplittingField.splits _ (fQ f)
    let eEF : E_f ≃ₐ[ℚ] rootField (fQ f) ℂ := IntermediateField.equivOfEq hEF_eq
    have hsplE : (f_K.map (algebraMap F E_f)).Splits := by
      have hmap : f_K.map (algebraMap F E_f) =
          ((fQ f).map (algebraMap ℚ (rootField (fQ f) ℂ))).map eEF.symm.toRingHom := by
        simp only [f_K, Polynomial.map_map]
        congr 1
      rw [hmap]
      exact hspl0.map eEF.symm.toRingHom
    have hadjE : Algebra.adjoin F (f_K.rootSet E_f) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz0 : eEF z ∈ Algebra.adjoin ℚ ((fQ f).rootSet (rootField (fQ f) ℂ)) := by
        rw [IsSplittingField.adjoin_rootSet (rootField (fQ f) ℂ) (fQ f)]
        trivial
      have hsub : Algebra.adjoin ℚ ((fQ f).rootSet (rootField (fQ f) ℂ)) ≤
          Subalgebra.comap eEF.symm.toAlgHom
            (Subalgebra.restrictScalars ℚ (Algebra.adjoin F (f_K.rootSet E_f))) := by
        rw [Algebra.adjoin_le_iff]
        intro w hw
        change eEF.symm w ∈ Subalgebra.restrictScalars ℚ (Algebra.adjoin F (f_K.rootSet E_f))
        rw [Subalgebra.mem_restrictScalars]
        apply Algebra.subset_adjoin
        rw [Polynomial.mem_rootSet_of_ne (fQ_ne_zero hg.1.ne_zero)] at hw
        rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots (Polynomial.map_ne_zero (Polynomial.map_ne_zero (fQ_ne_zero hg.1.ne_zero))),
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
        change aeval (eEF.symm w) ((fQ f).map (algebraMap ℚ F)) = 0
        rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply eEF.symm w (fQ f),
          hw, map_zero]
      have hz1 : eEF.symm (eEF z) ∈ Subalgebra.restrictScalars ℚ (Algebra.adjoin F (f_K.rootSet E_f)) :=
        hsub hz0
      rw [eEF.symm_apply_apply] at hz1
      exact hz1
    haveI : IsSplittingField F E_f f_K := ⟨hsplE, hadjE⟩
    haveI : FiniteDimensional F E_f := IsSplittingField.finiteDimensional E_f f_K
    haveI : IsGalois F E_f := IsGalois.of_separable_splitting_field hsepF
    haveI : Fact (((H_rel.toK K₀).map (algebraMap F ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    exact mem_galPermGroup_resolvent_of_tower act_H v hv_inj hveq (H_rel.toK K₀) hH_Ef
      (Equiv.refl (Fin N)) ℓ_H (fun idx => (relLabelOfProd_apply htheta_inj hH_prod idx)) τ
  let i0 : Fin N :=
    ((List.finRange N).find? fun i => decide (cosets.get i = 1)).getD ⟨0, hne⟩
  have hi0_eq : cosets.get i0 = 1 := by
    have hex1 : ∃ i : Fin N, cosets.get i = 1 := by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hc1
      exact ⟨⟨k, hk⟩, hget⟩
    obtain ⟨i_hit, hi_hit⟩ := hex1
    cases hf : (List.finRange N).find? (fun i => decide (cosets.get i = 1)) with
    | none =>
      exfalso
      have hff := List.find?_eq_none.1 hf i_hit (List.mem_finRange i_hit)
      simp only [decide_eq_true_eq] at hff
      exact hff hi_hit
    | some j0 =>
      have hj0 := List.find?_some hf
      simp only [decide_eq_true_eq] at hj0
      dsimp only [i0]
      rw [hf]
      exact hj0
  have hinj_eval : Function.Injective (fun τ : galPermGroup (H_rel.toK K₀) ℂ ℓ_H => τ.1 i0) := by
    intro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ heq
    obtain ⟨σ₁, hσ₁⟩ := (hmem_H τ₁).1 hτ₁
    obtain ⟨σ₂, hσ₂⟩ := (hmem_H τ₂).1 hτ₂
    have hj_eq : act_H σ₁ i0 = act_H σ₂ i0 := by
      dsimp only at heq; rw [hσ₁ i0, hσ₂ i0, heq]
    obtain ⟨s₁, hs₁, h1⟩ := hstep_spec (act_G0 σ₁) (hA0_mem _ (hGA (hact_G0_mem σ₁)) (hact_G0_fix σ₁)) i0
    obtain ⟨s₂, hs₂, h2⟩ := hstep_spec (act_G0 σ₂) (hA0_mem _ (hGA (hact_G0_mem σ₂)) (hact_G0_fix σ₂)) i0
    have hact_H_def : ∀ σ idx, act_H σ idx = stepA0 (act_G0 σ) idx := fun _ _ => rfl
    have hact_eq : act_G0 σ₂ = act_G0 σ₁ * (s₁⁻¹ * s₂) := by
      have ha1 : act_G0 σ₁ = cosets.get (act_H σ₁ i0) * s₁ := by
        rw [hact_H_def]
        calc act_G0 σ₁ = act_G0 σ₁ * cosets.get i0 := by rw [hi0_eq, mul_one]
          _ = cosets.get (stepA0 (act_G0 σ₁) i0) * s₁ := h1
      have ha2 : act_G0 σ₂ = cosets.get (act_H σ₂ i0) * s₂ := by
        rw [hact_H_def]
        calc act_G0 σ₂ = act_G0 σ₂ * cosets.get i0 := by rw [hi0_eq, mul_one]
          _ = cosets.get (stepA0 (act_G0 σ₂) i0) * s₂ := h2
      rw [ha1, ha2, hj_eq]; group
    have hper_eq : act_H σ₁ = act_H σ₂ := by
      refine Equiv.ext fun idx => ?_
      obtain ⟨t₁, ht₁, ht1⟩ := hstep_spec (act_G0 σ₁) (hA0_mem _ (hGA (hact_G0_mem σ₁)) (hact_G0_fix σ₁)) idx
      obtain ⟨t₂, ht₂, ht2⟩ := hstep_spec (act_G0 σ₂) (hA0_mem _ (hGA (hact_G0_mem σ₂)) (hact_G0_fix σ₂)) idx
      have hs_conj : (cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx ∈ S₀ := by
        simpa [inv_inv] using hS0Norm (cosets.get idx)⁻¹ (A₀.inv_mem (hcosA0 idx))
          (s₁⁻¹ * s₂) (S₀.mul_mem (S₀.inv_mem hs₁) hs₂)
      have ht1' : act_G0 σ₁ * cosets.get idx = cosets.get (act_H σ₁ idx) * t₁ := by
        rw [hact_H_def]; exact ht1
      have ht2' : act_G0 σ₂ * cosets.get idx = cosets.get (act_H σ₂ idx) * t₂ := by
        rw [hact_H_def]; exact ht2
      have heq_cos : cosets.get (act_H σ₂ idx) =
          cosets.get (act_H σ₁ idx) * (t₁ * ((cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx) * t₂⁻¹) := by
        calc cosets.get (act_H σ₂ idx)
            = act_G0 σ₂ * cosets.get idx * t₂⁻¹ := by rw [ht2']; group
          _ = (act_G0 σ₁ * (s₁⁻¹ * s₂)) * cosets.get idx * t₂⁻¹ := by rw [hact_eq]
          _ = (act_G0 σ₁ * cosets.get idx) * ((cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx) * t₂⁻¹ := by
                group
          _ = (cosets.get (act_H σ₁ idx) * t₁) *
                ((cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx) * t₂⁻¹ := by rw [ht1']
          _ = cosets.get (act_H σ₁ idx) *
                (t₁ * ((cosets.get idx)⁻¹ * (s₁⁻¹ * s₂) * cosets.get idx) * t₂⁻¹) := by group
      exact (hcos_uniq _ _ _ (S₀.mul_mem (S₀.mul_mem ht₁ hs_conj) (S₀.inv_mem ht₂)) heq_cos).symm
    apply Subtype.ext
    refine Equiv.ext fun idx => ?_
    rw [← hσ₁ idx, ← hσ₂ idx, hper_eq]
  have hcard_H : Nat.card (H_rel.toK K₀).Gal ≤ N := by
    have hgal_eq : Nat.card (galPermGroup (H_rel.toK K₀) ℂ e_H) = Nat.card (H_rel.toK K₀).Gal :=
      Nat.card_congr (galPermGroupEquiv (H_rel.toK K₀) ℂ e_H).symm.toEquiv
    have htr_card : Nat.card (galPermGroup (H_rel.toK K₀) ℂ ℓ_H) =
        Nat.card (galPermGroup (H_rel.toK K₀) ℂ e_H) := by
      let e_tr : galPermGroup (H_rel.toK K₀) ℂ e_H ≃ galPermGroup (H_rel.toK K₀) ℂ ℓ_H :=
        { toFun := fun τ => ⟨(finCongr hlen_vals).permCongr τ.1,
            (mem_galPermGroup_trans_field (finCongr hlen_vals) ℓ_H τ.1).1 τ.2⟩
          invFun := fun τ => ⟨(finCongr hlen_vals).symm.permCongr τ.1,
            (mem_galPermGroup_trans_field (finCongr hlen_vals) ℓ_H _).2 (by
              have heq : (finCongr hlen_vals).permCongr ((finCongr hlen_vals).symm.permCongr τ.1) = τ.1 := by
                ext k; simp [Equiv.permCongr_apply]
              rw [heq]; exact τ.2)⟩
          left_inv := fun τ => Subtype.ext (by ext k; simp [Equiv.permCongr_apply])
          right_inv := fun τ => Subtype.ext (by ext k; simp [Equiv.permCongr_apply]) }
      exact Nat.card_congr e_tr.symm
    rw [← hgal_eq, ← htr_card, Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective _ hinj_eval).trans (by simp)
  obtain ⟨qEls, hqEls_run, hqEls_gen⟩ :=
    (landauLabRel_spec hO hK₀_val hH_sep hH_lab hne).1 hcard_H
  have hqEls_len : qEls.length ≤ N := landauLabRel_length hqEls_run
  let c0inv : Perm (Fin f.natDegree) := (cosets.get i0)⁻¹
  have hc0inv : c0inv = 1 := by change (cosets.get i0)⁻¹ = 1; rw [hi0_eq, inv_one]
  let qReps := qEls.map fun τ =>
    normPerm (cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv)
  let φ : A₀ →* Perm (Fin N) := cosetPerm
  have hS0_le_A0 : ∀ s, s ∈ S₀ → s ∈ A₀ := fun s hs =>
    hA0_mem s (hGA (hSG (hS0_le hs))) (hS0_stab s hs)
  have hqReps_eq : qReps = qEls.map fun τ =>
      cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv := by
    simp only [qReps, normPerm_eq]
  have hker_S0 : ∀ s (hs : s ∈ S₀), cosetPerm ⟨s, hS0_le_A0 s hs⟩ = 1 := fun s hs => by
    refine Equiv.ext fun idx => ?_
    obtain ⟨t, ht, hst⟩ := hstep_spec s (hS0_le_A0 s hs) idx
    have hs_conj : (cosets.get idx)⁻¹ * s * cosets.get idx ∈ S₀ := by
      simpa [inv_inv] using hS0Norm (cosets.get idx)⁻¹ (A₀.inv_mem (hcosA0 idx)) s hs
    have heq : cosets.get (stepA0 s idx) =
        cosets.get idx * (((cosets.get idx)⁻¹ * s * cosets.get idx) * t⁻¹) := by
      have hst' : cosets.get (stepA0 s idx) = s * cosets.get idx * t⁻¹ := by rw [hst]; group
      rw [hst']; group
    exact hcos_uniq _ _ _ (S₀.mul_mem hs_conj (S₀.inv_mem ht)) heq
  have hrep_prop : ∀ τ ∈ qEls,
      cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv ∈ GalLab f ℓ ∧
      ((cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv) ⟨0, hpos⟩ = ⟨0, hpos⟩) ∧
      ∀ hmem : cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv ∈ A₀,
        cosetPerm ⟨cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv, hmem⟩ =
          Equiv.permCongr (finCongr hlen_vals) τ := by
    intro τ hτ
    have hτ_H : τ ∈ galPermGroup (H_rel.toK K₀) ℂ e_H := by
      rw [← hqEls_gen]
      exact Subgroup.subset_closure hτ
    have hτ_ℓ : Equiv.permCongr (finCongr hlen_vals) τ ∈ galPermGroup (H_rel.toK K₀) ℂ ℓ_H :=
      (mem_galPermGroup_trans_field (finCongr hlen_vals) ℓ_H τ).1 hτ_H
    obtain ⟨σ, hσ⟩ := (hmem_H _).1 hτ_ℓ
    have hτ_i0 : (Equiv.permCongr (finCongr hlen_vals) τ) i0 = act_H σ i0 := (hσ i0).symm
    obtain ⟨s, hs, hstep⟩ := hstep_spec (act_G0 σ)
      (hA0_mem _ (hGA (hact_G0_mem σ)) (hact_G0_fix σ)) i0
    have hact_H_def : act_H σ i0 = stepA0 (act_G0 σ) i0 := rfl
    have hstep' : cosets.get (act_H σ i0) = act_G0 σ * cosets.get i0 * s⁻¹ := by
      rw [hact_H_def]
      calc cosets.get (stepA0 (act_G0 σ) i0)
          = cosets.get (stepA0 (act_G0 σ) i0) * s * s⁻¹ := by group
        _ = act_G0 σ * cosets.get i0 * s⁻¹ := by rw [← hstep]
    have hreq : cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv = act_G0 σ * s⁻¹ := by
      rw [hc0inv, mul_one, hτ_i0, hstep', hi0_eq, mul_one]
    have hmemG : cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv ∈ GalLab f ℓ := by
      rw [hreq]; exact (GalLab f ℓ).mul_mem (hact_G0_mem σ) ((GalLab f ℓ).inv_mem (hSG (hS0_le hs)))
    have hfix : (cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv) ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
      rw [hreq, Perm.mul_apply, Perm.inv_eq_iff_eq.2 (hS0_stab s hs).symm, hact_G0_fix σ]
    refine ⟨hmemG, hfix, fun hmemA0 => ?_⟩
    have heq_sub : (⟨cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv, hmemA0⟩ : A₀) =
        toA0 σ * (⟨s, hS0_le_A0 s hs⟩)⁻¹ := Subtype.ext hreq
    rw [heq_sub, map_mul, map_inv, hker_S0 s hs, inv_one, mul_one]
    exact Equiv.ext fun idx => hσ idx
  have hgen_le : genGroup (sGens ++ qReps) ≤ GalLab f ℓ := by
    rw [genGroup, Subgroup.closure_le]
    intro g hg_mem
    have hg_mem' : g ∈ sGens ++ qReps := hg_mem
    rcases List.mem_append.1 hg_mem' with hg_mem | hg_mem
    · exact hSG (hsGens ▸ Subgroup.subset_closure hg_mem)
    · rw [hqReps_eq] at hg_mem
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hg_mem
      exact (hrep_prop τ hτ).1
  have hgen_eq : genGroup (sGens ++ qReps) = GalLab f ℓ := by
    refine le_antisymm hgen_le fun π hπ => ?_
    obtain ⟨t, htS, ht0⟩ := hS_trans (π ⟨0, hpos⟩)
    let π₀ := t⁻¹ * π
    have hπ₀G : π₀ ∈ GalLab f ℓ := (GalLab f ℓ).mul_mem ((GalLab f ℓ).inv_mem (hSG htS)) hπ
    have hπ₀_fix : π₀ ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
      simp only [π₀, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; exact ht0.symm
    obtain ⟨σ, hσ_eq⟩ := hact_G0_surj π₀ hπ₀G hπ₀_fix
    let τ_σ : Perm (Fin N) := act_H σ
    have hτ_ℓ : τ_σ ∈ galPermGroup (H_rel.toK K₀) ℂ ℓ_H := (hmem_H τ_σ).2 ⟨σ, fun idx => rfl⟩
    have hτ_e : (finCongr hlen_vals).symm.permCongr τ_σ ∈ galPermGroup (H_rel.toK K₀) ℂ e_H :=
      (mem_galPermGroup_trans_field (finCongr hlen_vals) ℓ_H _).2 (by
        have heq : (finCongr hlen_vals).permCongr ((finCongr hlen_vals).symm.permCongr τ_σ) = τ_σ := by
          ext k; simp [Equiv.permCongr_apply]
        rw [heq]; exact hτ_ℓ)
    have hτ_gen : (finCongr hlen_vals).symm.permCongr τ_σ ∈ genGroup qEls := hqEls_gen ▸ hτ_e
    have hlift_gen : ∀ x ∈ genGroup qEls,
        ∃ g ∈ genGroup qReps, ∃ hg : g ∈ A₀, cosetPerm ⟨g, hg⟩ = (finCongr hlen_vals).permCongr x := by
      intro x hx
      unfold genGroup at hx
      induction hx using Subgroup.closure_induction with
      | mem τ hτ =>
        have hr := hrep_prop τ hτ
        have hgA0 : cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv ∈ A₀ :=
          hA0_mem _ (hGA hr.1) hr.2.1
        refine ⟨cosets.get ((Equiv.permCongr (finCongr hlen_vals) τ) i0) * c0inv, ?_, hgA0, hr.2.2 hgA0⟩
        rw [hqReps_eq]
        exact Subgroup.subset_closure (List.mem_map.2 ⟨τ, hτ, rfl⟩)
      | one =>
        refine ⟨1, (genGroup qReps).one_mem, A₀.one_mem, ?_⟩
        rw [show (⟨1, A₀.one_mem⟩ : A₀) = 1 from rfl, map_one]
        ext x; simp
      | mul x y _ _ ihx ihy =>
        obtain ⟨g₁, hg₁, hg₁A, hc₁⟩ := ihx
        obtain ⟨g₂, hg₂, hg₂A, hc₂⟩ := ihy
        refine ⟨g₁ * g₂, (genGroup qReps).mul_mem hg₁ hg₂, A₀.mul_mem hg₁A hg₂A, ?_⟩
        rw [show (⟨g₁ * g₂, A₀.mul_mem hg₁A hg₂A⟩ : A₀) = ⟨g₁, hg₁A⟩ * ⟨g₂, hg₂A⟩ from rfl,
          map_mul, hc₁, hc₂, Equiv.permCongr_mul]
      | inv x _ ihx =>
        obtain ⟨g, hg, hgA, hcg⟩ := ihx
        refine ⟨g⁻¹, (genGroup qReps).inv_mem hg, A₀.inv_mem hgA, ?_⟩
        rw [show (⟨g⁻¹, A₀.inv_mem hgA⟩ : A₀) = (⟨g, hgA⟩)⁻¹ from rfl, map_inv, hcg,
          inv_eq_iff_mul_eq_one]
        calc (finCongr hlen_vals).permCongr x * (finCongr hlen_vals).permCongr x⁻¹
            = (finCongr hlen_vals).permCongr (x * x⁻¹) := (Equiv.permCongr_mul _ _ _).symm
          _ = 1 := by rw [mul_inv_cancel]; ext k; simp [Equiv.permCongr_apply]
    obtain ⟨g, hg_reps, hgA0, hcg⟩ := hlift_gen _ hτ_gen
    have hcg' : cosetPerm ⟨g, hgA0⟩ = τ_σ := by
      rw [hcg]; ext k; simp [Equiv.permCongr_apply]
    have hker_gp : cosetPerm ⟨g⁻¹ * act_G0 σ, A₀.mul_mem (A₀.inv_mem hgA0) (toA0 σ).2⟩ = 1 := by
      rw [show (⟨g⁻¹ * act_G0 σ, _⟩ : A₀) = (⟨g, hgA0⟩)⁻¹ * toA0 σ from rfl,
        map_mul, map_inv, hcg']
      exact inv_mul_cancel τ_σ
    have hstep_i0 : stepA0 (g⁻¹ * act_G0 σ) i0 = i0 := by
      have := congrArg (fun p : Perm (Fin N) => p i0) hker_gp
      simpa [cosetPerm] using this
    obtain ⟨s, hs, hst⟩ := hstep_spec (g⁻¹ * act_G0 σ) (A₀.mul_mem (A₀.inv_mem hgA0) (toA0 σ).2) i0
    have hga_eq : g⁻¹ * act_G0 σ = s := by
      rw [hstep_i0, hi0_eq, mul_one, one_mul] at hst
      exact hst
    have hpi_eq : π = t * (g * s) := by
      calc π = t * π₀ := by simp [π₀]
        _ = t * act_G0 σ := by rw [hσ_eq]
        _ = t * (g * (g⁻¹ * act_G0 σ)) := by group
        _ = t * (g * s) := by rw [hga_eq]
    rw [hpi_eq]
    have ht_mem : t ∈ genGroup (sGens ++ qReps) :=
      Subgroup.closure_mono (List.subset_append_left sGens qReps) (hsGens ▸ htS)
    have hs_mem : s ∈ genGroup (sGens ++ qReps) :=
      Subgroup.closure_mono (List.subset_append_left sGens qReps) (hsGens ▸ hS0_le hs)
    have hg_mem : g ∈ genGroup (sGens ++ qReps) :=
      Subgroup.closure_mono (List.subset_append_right sGens qReps) hg_reps
    exact (genGroup (sGens ++ qReps)).mul_mem ht_mem ((genGroup (sGens ++ qReps)).mul_mem hg_mem hs_mem)
  refine Exists.intro (sGens ++ qReps) (And.intro ?_ (And.intro hgen_eq ?_))
  · have hpos_cond : 0 < f.natDegree ∧ (1 : Perm (Fin f.natDegree)) ∈ cosets := ⟨hpos, hc1⟩
    unfold solveViaAlpha0P
    rw [dif_pos hpos_cond]
    dsimp only
    rw [Prog.run_bind, hL_run, Prog.run_bind, Prog.run_bind, Prog.run_bind, Prog.run_bind,
      Core.run_powQP hO]
    have hvals_def : (List.ofFn fun j : Fin N =>
        (E j).evalApprox prec fun i => ((Core.labApproxP f a prec).run O).getD i (0, 0)) = vals := rfl
    rw [hvals_def, hok_true]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
    have hK₀_def : (mkAlpha0NF f a).run O = K₀ := rfl
    have hH_def : (symPolyNFP f a K₀ conjPairs).run O = H_rel := rfl
    rw [hK₀_def, hH_def, hqEls_run]
    dsimp only
    rw [dif_pos hlen_vals, Prog.run_bind, Prog.run_pure']
  · simp only [List.length_append, qReps, List.length_map]
    omega

theorem solveViaAlpha0P_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ))
      (sGens aGens cosets : List (Perm (Fin f.natDegree))) (theta : SLP f.natDegree),
      (solveViaAlpha0P f a sGens aGens cosets theta).cost O ≤
        K * (f.natDegree + inSize f a + sGens.length + aGens.length + cosets.length +
          slpMeasure theta + 2) ^ K := by
  have ⟨K₀, hK₀⟩ := hO.cost
  have ⟨KA, hKA⟩ := hA
  have ⟨K₁, hK₁⟩ := Core.labApprox_cost hO hA
  have ⟨Ka_sz, hKa_sz⟩ := mkAlpha0NF_size_le hO hA
  have ⟨Ka_c, hKa_c⟩ := mkAlpha0NF_cost hO hA
  have ⟨Ks, hKs⟩ := symPolyNF_cost hO hA
  have ⟨Kl, hKl⟩ := landauLabRel_cost hO hA
  let KB : ℕ → ℕ := fun Y => (((Y * Y * ((Y + 1) ^ 3 + 1)) * (Y + 2) + 2) * ((Y * Y) * (Y * Y) + 1) ^ 2)
  let PB : ℕ → ℕ := fun Y => KB Y + 3 + (Y * Y * ((Y + 1) ^ 3 + 1)) * (Y + 4)
  let E' : ℕ → ℕ := fun Y => Y + PB Y + Core.matchExp (Y + PB Y) (Y + PB Y + 2) + 2
  let W : ℕ → ℕ := fun Y => KA * (Y + E' Y + 2) ^ KA + 12
  let AV : ℕ → ℕ := fun Y => 2 * ((Y + W Y + 2) * Y + 2 * PB Y + 4) + 6
  let CM : ℕ → ℕ := fun Y => Y + Y * (3 + Y + Y * Y)
  let KS : ℕ → ℕ := fun Y => Ka_sz * (Y + 2) ^ Ka_sz
  let HS : ℕ → ℕ := fun Y => Ks * (Y + KS Y + CM Y + 2) ^ Ks
  let VS : ℕ → ℕ := fun Y => Y * AV Y + 1
  let G : ℕ → ℕ := fun Y =>
    Y * (Y * Y * (K₀ * 3 ^ K₀)) +
    K₁ * (Y + PB Y + 2) ^ K₁ +
    (Y * Y) * (K₀ * 3 ^ K₀) +
    (KB Y + 1) * (K₀ * ((KB Y + 2) * 6 + 4 + 2) ^ K₀) +
    Y * Y * 6 * (K₀ * (16 * AV Y + (4 * (KB Y + 1) + 4) + 2) ^ K₀) +
    Ka_c * (Y + 2) ^ Ka_c +
    HS Y +
    Kl * (Y + KS Y + HS Y + VS Y + 2) ^ Kl +
    (Y + Y + 1) * (K₀ * 3 ^ K₀)
  have hKB : Core.PolyB KB := Core.polyB_mul
    (Core.polyB_add (Core.polyB_mul (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id)
      (Core.polyB_add (Core.polyB_pow (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) 3) (Core.polyB_const 1)))
      (Core.polyB_add Core.polyB_id (Core.polyB_const 2))) (Core.polyB_const 2))
    (Core.polyB_pow (Core.polyB_add (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id)
      (Core.polyB_mul Core.polyB_id Core.polyB_id)) (Core.polyB_const 1)) 2)
  have hPB : Core.PolyB PB := Core.polyB_add (Core.polyB_add hKB (Core.polyB_const 3))
    (Core.polyB_mul (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id)
      (Core.polyB_add (Core.polyB_pow (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) 3) (Core.polyB_const 1)))
      (Core.polyB_add Core.polyB_id (Core.polyB_const 4)))
  have hYPB : Core.PolyB fun Y => Y + PB Y := Core.polyB_add Core.polyB_id hPB
  have hE' : Core.PolyB E' := Core.polyB_add (Core.polyB_add hYPB
    (Core.polyB_comp (h := fun Y => Core.matchExp Y (Y + 2)) (g := fun X => X + PB X)
      Core.polyB_matchExp hYPB)) (Core.polyB_const 2)
  have hW : Core.PolyB W := Core.polyB_add (Core.polyB_mul (Core.polyB_const KA)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add Core.polyB_id hE') (Core.polyB_const 2)) KA)) (Core.polyB_const 12)
  have hAV : Core.PolyB AV := Core.polyB_add (Core.polyB_mul (Core.polyB_const 2)
    (Core.polyB_add (Core.polyB_add
      (Core.polyB_mul (Core.polyB_add (Core.polyB_add Core.polyB_id hW) (Core.polyB_const 2)) Core.polyB_id)
      (Core.polyB_mul (Core.polyB_const 2) hPB)) (Core.polyB_const 4))) (Core.polyB_const 6)
  have hCM : Core.PolyB CM := Core.polyB_add Core.polyB_id
    (Core.polyB_mul Core.polyB_id (Core.polyB_add (Core.polyB_add (Core.polyB_const 3) Core.polyB_id)
      (Core.polyB_mul Core.polyB_id Core.polyB_id)))
  have hKS : Core.PolyB KS := Core.polyB_mul (Core.polyB_const Ka_sz)
    (Core.polyB_pow (Core.polyB_add Core.polyB_id (Core.polyB_const 2)) Ka_sz)
  have hHS : Core.PolyB HS := Core.polyB_mul (Core.polyB_const Ks)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_add Core.polyB_id hKS) hCM) (Core.polyB_const 2)) Ks)
  have hVS : Core.PolyB VS := Core.polyB_add (Core.polyB_mul Core.polyB_id hAV) (Core.polyB_const 1)
  have hG : Core.PolyB G := by
    refine Core.polyB_add (Core.polyB_add (Core.polyB_add (Core.polyB_add
      (Core.polyB_add (Core.polyB_add (Core.polyB_add (Core.polyB_add ?_ ?_) ?_) ?_) ?_) ?_) hHS) ?_) ?_
    · exact Core.polyB_mul Core.polyB_id (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id) (Core.polyB_const _))
    · exact Core.polyB_mul (Core.polyB_const K₁) (Core.polyB_pow (Core.polyB_add hYPB (Core.polyB_const 2)) K₁)
    · exact Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id) (Core.polyB_const _)
    · exact Core.polyB_mul (Core.polyB_add hKB (Core.polyB_const 1))
        (Core.polyB_mul (Core.polyB_const K₀) (Core.polyB_pow
          (Core.polyB_add (Core.polyB_add (Core.polyB_mul (Core.polyB_add hKB (Core.polyB_const 2)) (Core.polyB_const 6))
            (Core.polyB_const 4)) (Core.polyB_const 2)) K₀))
    · exact Core.polyB_mul (Core.polyB_mul (Core.polyB_mul Core.polyB_id Core.polyB_id) (Core.polyB_const 6))
        (Core.polyB_mul (Core.polyB_const K₀) (Core.polyB_pow (Core.polyB_add (Core.polyB_add
          (Core.polyB_mul (Core.polyB_const 16) hAV)
          (Core.polyB_add (Core.polyB_mul (Core.polyB_const 4) (Core.polyB_add hKB (Core.polyB_const 1))) (Core.polyB_const 4)))
          (Core.polyB_const 2)) K₀))
    · exact Core.polyB_mul (Core.polyB_const Ka_c) (Core.polyB_pow (Core.polyB_add Core.polyB_id (Core.polyB_const 2)) Ka_c)
    · exact Core.polyB_mul (Core.polyB_const Kl) (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_add
        (Core.polyB_add Core.polyB_id hKS) hHS) hVS) (Core.polyB_const 2)) Kl)
    · exact Core.polyB_mul (Core.polyB_add (Core.polyB_add Core.polyB_id Core.polyB_id) (Core.polyB_const 1)) (Core.polyB_const _)
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a sGens aGens cosets theta => le_trans ?_ (hK _)⟩
  set Y := f.natDegree + inSize f a + sGens.length + aGens.length + cosets.length + slpMeasure theta
  unfold solveViaAlpha0P
  split_ifs with hpos
  · set N := cosets.length
    have hN : 0 < N := List.length_pos_of_mem hpos.2
    rw [Prog.cost_bind]
    have hc_orb : (orbitP aGens ⟨0, hpos.1⟩).cost O ≤ Y * (Y * Y * (K₀ * 3 ^ K₀)) := by
      have h1 := cost_orbitP_le O aGens ⟨0, hpos.1⟩
      have hcost : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
      exact h1.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hcost))
    set L := (orbitP aGens ⟨0, hpos.1⟩).run O
    set E : Fin N → SLP f.natDegree := fun j => theta.relabel (cosets.get j)
    set M := f.natDegree * N
    let E_all : Fin M → SLP f.natDegree := fun k =>
      (E ⟨k.1 % N, Nat.mod_lt k.1 hN⟩).relabel
        (transv L ⟨k.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact k.2)⟩)
    set prec := Core.resPrec f M E_all
    set Ksep := Core.resK f M E_all
    have hΔ_all : ((List.ofFn E_all).map Core.slpΔ).sum ≤ Y * Y * ((Y + 1) ^ 3 + 1) := by
      have hitem : ∀ Q ∈ (List.ofFn E_all).map Core.slpΔ, Q ≤ (Y + 1) ^ 3 + 1 := by
        intro Q hQ
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hQ
        obtain ⟨idx, rfl⟩ := List.mem_ofFn.1 ‹_›
        have hsz : (E_all idx).size = theta.size := by
          simp only [E_all, E, slp_size_relabel]
        have hdg : (E_all idx).deg = theta.deg := by
          simp only [E_all, E, slp_deg_relabel]
        have hsz_le : theta.size ≤ Y := by
          have : slpMeasure theta = theta.size + theta.deg := rfl
          omega
        have hdg_le : theta.deg ≤ Y := by
          have : slpMeasure theta = theta.size + theta.deg := rfl
          omega
        simp only [Core.slpΔ, hsz, hdg]
        have hp1 : (theta.size + 1) ^ 2 ≤ (Y + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hp2 : theta.deg + 1 ≤ Y + 1 := by omega
        calc (theta.size + 1) ^ 2 * (theta.deg + 1) + 1 ≤ (Y + 1) ^ 2 * (Y + 1) + 1 := by
              exact Nat.add_le_add_right (Nat.mul_le_mul hp1 hp2) 1
          _ = (Y + 1) ^ 3 + 1 := by ring
      have hsum := List.sum_le_length_nsmul ((List.ofFn E_all).map Core.slpΔ) ((Y + 1) ^ 3 + 1) hitem
      rw [List.length_map, List.length_ofFn, smul_eq_mul] at hsum
      exact hsum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega)))
    have hps : polySize f ≤ Y := by
      have h1 : polySize f ≤ inSize f a := by simp [inSize]
      omega
    have hKsep_le : Ksep ≤ KB Y := by
      simp only [Ksep, Core.resK, KB]
      have hM_le : M ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
      exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hΔ_all (by omega)) 2)
        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul hM_le hM_le) 1) 2)
    have hprec_le : prec ≤ PB Y := by
      simp only [prec, Core.resPrec, PB]
      exact Nat.add_le_add (Nat.add_le_add hKsep_le le_rfl) (Nat.mul_le_mul hΔ_all (by omega))
    have hc_approx : (Core.labApproxP f a prec).cost O ≤ K₁ * (Y + PB Y + 2) ^ K₁ :=
      (hK₁ f a prec).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc_st1 : (stepsP ((List.ofFn E).map SLP.size).sum).cost O ≤ (Y * Y) * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      have hitem : ∀ s ∈ (List.ofFn E).map SLP.size, s ≤ Y := fun s hs => by
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hs
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hQ
        have h1 : (E j).size = theta.size := slp_size_relabel _ _
        have h2 : slpMeasure theta = theta.size + theta.deg := rfl
        omega
      have hs := List.sum_le_length_nsmul ((List.ofFn E).map SLP.size) Y hitem
      rw [List.length_map, List.length_ofFn, smul_eq_mul] at hs
      exact hs.trans (Nat.mul_le_mul (by omega) le_rfl)
    have hr14 : ratSize (1 / 4 : ℚ) = 6 := by simp [ratSize, bitLen]; decide
    have hr1 : ratSize (1 : ℚ) = 4 := by simp [ratSize, bitLen]
    have hc_pow : (Core.powQP (1 / 4) (Ksep + 1)).cost O ≤
        (KB Y + 1) * (K₀ * ((KB Y + 2) * 6 + 4 + 2) ^ K₀) := by
      have h := Core.cost_powQP hO hK₀ (1 / 4) (Ksep + 1)
      rw [hr14, hr1] at h
      refine h.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      have := Nat.mul_le_mul_right 6 (by omega : Ksep + 1 + 1 ≤ KB Y + 2)
      omega
    set c := (Core.labApproxP f a prec).run O
    set vals : List (ℚ × ℚ) := List.ofFn fun j : Fin N => (E j).evalApprox prec fun i => c.getD i (0, 0)
    have hP'_le : Core.matchPrec f a prec ≤ E' Y := by
      have h1 := Core.matchPrec_le f a prec
      have h2 := Core.matchExp_mono (n := inSize f a + prec) (n' := Y + PB Y)
        (T := inSize f a + prec + 2) (T' := Y + PB Y + 2) (by omega) (by omega)
      simp only [E']; omega
    have hcw : ∀ w ∈ c, approxSize w ≤ KA * (Y + E' Y + 2) ^ KA + 6 := by
      intro w hw
      rcases Core.labApprox_mem hO hw with hw | rfl
      · have h1 := Core.approxSize_le_of_mem hw
        have h2 := hKA (.approxRoots f (Core.matchPrec f a prec))
        change approxListSize (ansRoots O f (Core.matchPrec f a prec)) ≤
          KA * (polySize f + Core.matchPrec f a prec + 2) ^ KA at h2
        have h3 : KA * (polySize f + Core.matchPrec f a prec + 2) ^ KA ≤ KA * (Y + E' Y + 2) ^ KA :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
      · rw [Core.approxSize_zero]; omega
    have hy : ∀ i, approxSize (c.getD i (0, 0)) ≤ W Y := fun i =>
      (Core.approxSize_getD_le hcw i).trans (by simp only [W]; omega)
    have hD0 : 0 < 2 ^ prec := by positivity
    have hval : ∀ w ∈ vals, approxSize w ≤ AV Y - 6 := fun w hw => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hw
      have hszE : (E j).size ≤ Y := by
        have : (E j).size = theta.size := slp_size_relabel _ _; have : slpMeasure theta = theta.size + theta.deg := rfl; omega
      have hdgE : (E j).deg ≤ Y := by
        have : (E j).deg = theta.deg := slp_deg_relabel _ _; have : slpMeasure theta = theta.size + theta.deg := rfl; omega
      have hs := Core.cSmall_evalApprox (E j) prec (fun i : Fin f.natDegree => c.getD i (0, 0))
        (fun i => hy i) hszE hdgE
      have h1 := Core.ratSize_le_of_small hD0 (le_refl (2 ^ prec)) hs.1
      have h2 := Core.ratSize_le_of_small hD0 (le_refl (2 ^ prec)) hs.2
      have hsz_mono : 2 * ((Y + W Y + 2) * Y + 2 * prec + 4) ≤ AV Y - 6 := by
        simp only [AV]; omega
      show approxSize ((E j).evalApprox prec fun i => c.getD i (0, 0)) ≤ AV Y - 6
      unfold approxSize
      omega
    have hvsum : approxListSize vals ≤ VS Y := by
      unfold approxListSize
      have hle := List.sum_le_length_nsmul (vals.map approxSize) (AV Y - 6) fun d hd => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd; exact hval w hw
      rw [List.length_map, smul_eq_mul, show vals.length = N by simp [vals]] at hle
      have e : N * (AV Y - 6) ≤ Y * AV Y := Nat.mul_le_mul (by omega) (by omega)
      simp only [VS]; omega
    have hc_pair : (Core.pairCheckP ((1 / 4) ^ (Ksep + 1)) vals).cost O ≤
        Y * Y * 6 * (K₀ * (16 * AV Y + (4 * (KB Y + 1) + 4) + 2) ^ K₀) := by
      have hv : ∀ k, approxSize (vals.getD k (0, 0)) ≤ AV Y := fun k =>
        (Core.approxSize_getD_le hval k).trans (by simp only [AV]; omega)
      refine (Core.cost_le_of_allQ_size O hK₀ _ (Core.allQ_mono O (fun q hq => ?_) _
        (Core.allQ_pairCheckP hO _ vals hv))).trans (Nat.mul_le_mul ?_ le_rfl)
      · have := Core.ratSize_quarter_pow (Ksep + 1); omega
      · refine (Core.queries_pairCheckP _ vals).trans ?_
        rw [show vals.length = N by simp [vals]]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
    rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Core.run_powQP hO]
    cases hok : (Core.pairCheckP ((1 / 4) ^ (Ksep + 1)) vals).run O
    · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]
      have hsum_cost : (orbitP aGens ⟨0, hpos.1⟩).cost O + ((Core.labApproxP f a prec).cost O +
          ((stepsP ((List.ofFn E).map SLP.size).sum).cost O + ((Core.powQP (1 / 4) (Ksep + 1)).cost O +
            (Core.pairCheckP ((1 / 4) ^ (Ksep + 1)) vals).cost O))) ≤ G Y := by
        have h1 := Nat.add_le_add hc_orb (Nat.add_le_add hc_approx (Nat.add_le_add hc_st1
          (Nat.add_le_add hc_pow hc_pair)))
        simp only [G]
        omega
      exact hsum_cost
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
      set K0_nf := (mkAlpha0NF f a).run O
      have hc_K0 : (mkAlpha0NF f a).cost O ≤ Ka_c * (Y + 2) ^ Ka_c :=
        (hKa_c f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hK0_sz : K0_nf.size ≤ KS Y :=
        (hKa_sz f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      set conjPairs := (List.finRange f.natDegree).map fun i =>
        (({ gates := [SLPGate.var i] } : SLP f.natDegree),
          (List.ofFn E).map fun Q => Q.relabel (transv L i))
      have hCM_le : conjMeasure conjPairs ≤ CM Y := by
        unfold conjMeasure
        have hlen_c : conjPairs.length = f.natDegree := by simp [conjPairs]
        have hitem : ∀ x ∈ conjPairs.map (fun p => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum),
            x ≤ 3 + Y + Y * Y := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
          have hm1 : slpMeasure ({ gates := [SLPGate.var i] } : SLP f.natDegree) ≤ 3 := by
            simp [slpMeasure, SLP.size, SLP.deg, SLP.degs, SLPGate.constBits, SLPGate.deg,
              slpScan_cons, slpScan_nil]
          have hlen2 : ((List.ofFn E).map fun Q => Q.relabel (transv L i)).length = N := by simp
          have hsum2 : (((List.ofFn E).map fun Q => Q.relabel (transv L i)).map slpMeasure).sum ≤
              Y * Y := by
            have hi2 : ∀ m ∈ (((List.ofFn E).map fun Q => Q.relabel (transv L i)).map slpMeasure),
                m ≤ Y := fun m hm => by
              obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hm
              obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.1 hQ
              obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hQ₀
              simp only [slpMeasure, E, slp_size_relabel, slp_deg_relabel]
              have : slpMeasure theta = theta.size + theta.deg := rfl
              omega
            have hs := List.sum_le_length_nsmul _ Y hi2
            simp only [List.length_map, List.length_ofFn, smul_eq_mul] at hs
            exact hs.trans (Nat.mul_le_mul (by omega) le_rfl)
          exact Nat.add_le_add (Nat.add_le_add hm1 (hlen2.le.trans (by omega))) hsum2
        have hs := List.sum_le_length_nsmul _ (3 + Y + Y * Y) hitem
        rw [List.length_map, hlen_c, smul_eq_mul] at hs
        simp only [CM]
        exact Nat.add_le_add (by omega) (hs.trans (Nat.mul_le_mul_right _ (by omega)))
      obtain ⟨hH_sz, hc_sym⟩ := hKs f a K0_nf conjPairs
      have hc_sym' : (symPolyNFP f a K0_nf conjPairs).cost O ≤ HS Y :=
        hc_sym.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hH_sz' : ((symPolyNFP f a K0_nf conjPairs).run O).size ≤ HS Y :=
        hH_sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hc_rel : (landauLabRelP K0_nf ((symPolyNFP f a K0_nf conjPairs).run O) vals N).cost O ≤
          Kl * (Y + KS Y + HS Y + VS Y + 2) ^ Kl :=
        (hKl K0_nf _ vals N).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      cases hq : (landauLabRelP K0_nf ((symPolyNFP f a K0_nf conjPairs).run O) vals N).run O
      · simp only [Prog.cost_pure', add_zero]
        have h1 := Nat.add_le_add hc_orb (Nat.add_le_add hc_approx (Nat.add_le_add hc_st1
          (Nat.add_le_add hc_pow (Nat.add_le_add hc_pair (Nat.add_le_add hc_K0 (Nat.add_le_add hc_sym' hc_rel))))))
        exact h1.trans (by simp only [G]; omega)
      · rename_i qEls
        have hq_len : qEls.length ≤ N := landauLabRel_length hq
        have hc_st2 : ∀ n0 ≤ N,
            (stepsP (sGens.length + n0 + 1)).cost O ≤ (Y + Y + 1) * (K₀ * 3 ^ K₀) :=
          fun n0 hn0 => (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
        dsimp only
        rw [dif_pos (by simp [vals]), Prog.cost_bind, Prog.cost_pure', add_zero]
        refine (Nat.add_le_add hc_orb (Nat.add_le_add hc_approx (Nat.add_le_add hc_st1
          (Nat.add_le_add hc_pow (Nat.add_le_add hc_pair (Nat.add_le_add hc_K0 (Nat.add_le_add hc_sym'
            (Nat.add_le_add hc_rel (hc_st2 _ (by simp only [List.length_map]; exact hq_len)))))))))).trans
          (by simp only [G]; omega)
  · simp

end SolveViaAlpha0

/-! ### Cyclic polynomial product modulo `Z^m - 1` in `SLPArena` -/

section CyclicPolyProd

private def padToLen {n : ℕ} (m : ℕ) (xs : List (SLP n)) : List (SLP n) :=
  (List.range m).map fun r => xs.getD r ⟨[.const 0]⟩

private def cyclicStepArena {n : ℕ} (m : ℕ) (ar : SLPArena n) (cur fRefs : List ℕ) :
    SLPArena n × List ℕ :=
  (List.range m).foldl (fun (st : SLPArena n × List ℕ) r =>
    let (aM, mRefs) := (List.range m).foldl (fun (stM : SLPArena n × List ℕ) a =>
      let b := (r + m - a) % m
      let (a', h) := stM.1.emitMul (cur.getD a 0) (fRefs.getD b 0)
      (a', stM.2 ++ [h])) (st.1, [])
    let (aS, hS) := aM.emitSum mRefs
    (aS, st.2 ++ [hS])) (ar, [])

/-- Product of degree-`< m` polynomials modulo `Z^m - 1`, represented as `m` `SLP n` coefficients
`(c_0, ..., c_{m-1})` for `∑_{r=0}^{m-1} c_r Z^r`, shared via a single `SLPArena`. -/
def cyclicPolyProdSLP {n : ℕ} (m : ℕ) (factors : List (List (SLP n))) : List (SLP n) :=
  if m = 0 then []
  else
    let ar0 := SLPArena.empty n
    let (ar1, h1) := ar0.emitConst 1
    let (ar2, h0) := ar1.emitConst 0
    let initRefs := h1 :: List.replicate (m - 1) h0
    let (arFin, outRefs) := factors.foldl (fun (st : SLPArena n × List ℕ) F =>
      let (arE, fRefs) := (List.range m).foldl (fun (stF : SLPArena n × List ℕ) r =>
        let (a', h) := stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)
        (a', stF.2 ++ [h])) (st.1, [])
      cyclicStepArena m arE st.2 fRefs) (ar2, initRefs)
    outRefs.map fun h => arFin.toSLPAt h

theorem cyclicPolyProdSLP_length {n : ℕ} {m : ℕ} (hm : 0 < m) (factors : List (List (SLP n))) :
    (cyclicPolyProdSLP m factors).length = m := by
  unfold cyclicPolyProdSLP
  rw [if_neg (by omega)]
  dsimp only
  have hstep : ∀ (ar : SLPArena n) (cur fRefs : List ℕ),
      (cyclicStepArena m ar cur fRefs).2.length = m := fun ar cur fRefs => by
    unfold cyclicStepArena
    have hg : ∀ (l : List ℕ) (st : SLPArena n × List ℕ),
        (l.foldl (fun (st : SLPArena n × List ℕ) r =>
          let (aM, mRefs) := (List.range m).foldl (fun (stM : SLPArena n × List ℕ) a =>
            let b := (r + m - a) % m
            let (a', h) := stM.1.emitMul (cur.getD a 0) (fRefs.getD b 0)
            (a', stM.2 ++ [h])) (st.1, [])
          let (aS, hS) := aM.emitSum mRefs
          (aS, st.2 ++ [hS])) st).2.length = st.2.length + l.length := by
      intro l
      induction l with
      | nil => intro st; simp
      | cons r l ih =>
        intro st
        simp only [List.foldl_cons, List.length_cons]
        rw [ih]; simp; omega
    rw [hg (List.range m) (ar, []), List.length_nil, zero_add, List.length_range]
  have hfold : ∀ (fs : List (List (SLP n))) (st : SLPArena n × List ℕ),
      st.2.length = m →
      (fs.foldl (fun (st : SLPArena n × List ℕ) F =>
        let (arE, fRefs) := (List.range m).foldl (fun (stF : SLPArena n × List ℕ) r =>
          let (a', h) := stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)
          (a', stF.2 ++ [h])) (st.1, [])
        cyclicStepArena m arE st.2 fRefs) st).2.length = m := by
    intro fs
    induction fs with
    | nil => intro st hs; exact hs
    | cons F fs ih =>
      intro st hs
      simp only [List.foldl_cons]
      exact ih _ (hstep _ _ _)
  simp only [List.length_map]
  exact hfold factors _ (by simp; omega)

private theorem valAt_of_prefix {n : ℕ} {R : Type*} [CommRing R]
    {a b : SLPArena n} (hp : a.gates <+: b.gates) (x : Fin n → R) {h : ℕ}
    (hh : h < a.gates.length) : b.valAt x h = a.valAt x h :=
  SLPArena.valAt_append a b hp x hh

theorem eval_cyclicPolyProdSLP_root {n : ℕ} {m : ℕ} (hm : 0 < m)
    (factors : List (List (SLP n))) (x : Fin n → ℂ) {ζ : ℂ} (hζ : ζ ^ m = 1) :
    (∑ r : Fin m, ((cyclicPolyProdSLP m factors).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) =
      (factors.map fun F => ∑ r : Fin m, (F.getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1).prod := by
  unfold cyclicPolyProdSLP
  rw [if_neg (by omega)]
  dsimp only
  set ar0 := SLPArena.empty n
  have h1 := ar0.emitConst_val (1 : ℤ) x
  set ar1 := (ar0.emitConst 1).1
  set c1 := (ar0.emitConst 1).2
  have h0 := ar1.emitConst_val (0 : ℤ) x
  set ar2 := (ar1.emitConst 0).1
  set c0 := (ar1.emitConst 0).2
  let initRefs := c1 :: List.replicate (m - 1) c0
  have hinit_len : initRefs.length = m := by simp [initRefs]; omega
  have hinit_lt : ∀ r ∈ initRefs, r < ar2.gates.length := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact lt_of_lt_of_le h1.2.1 h0.1.length_le
    · rw [List.mem_replicate.1 hr |>.2]; exact h0.2.1
  have hinit_val : (∑ r : Fin m, ar2.valAt x (initRefs.getD r.1 0) * ζ ^ r.1) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · have hc1 : ar2.valAt x (initRefs.getD 0 0) = 1 := by
        have hpr := h0.1
        rw [List.getD_cons_zero]
        have := valAt_of_prefix hpr x h1.2.1
        rw [this, h1.2.2]; simp
      change ar2.valAt x (initRefs.getD 0 0) * ζ ^ 0 = 1
      rw [hc1, pow_zero, mul_one]
    · intro r _ hr0
      have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
      have hrm : r.1 - 1 < m - 1 := by omega
      have hget : initRefs.getD r.1 0 = c0 := by
        rw [List.getD_eq_getElem _ _ (by rw [hinit_len]; exact r.2)]
        obtain ⟨k, hk⟩ : ∃ k, r.1 = k + 1 := ⟨r.1 - 1, by omega⟩
        simp only [initRefs, hk, List.getElem_cons_succ, List.getElem_replicate]
      rw [hget, h0.2.2]; simp
    · intro hm'; exact absurd (Finset.mem_univ _) hm'
  have hmStep : ∀ (ar : SLPArena n) (cur fRefs : List ℕ),
      ar.DegOK → cur.length = m → fRefs.length = m →
      (∀ r ∈ cur, r < ar.gates.length) → (∀ r ∈ fRefs, r < ar.gates.length) →
      let res := cyclicStepArena m ar cur fRefs
      res.1.DegOK ∧ ar.gates <+: res.1.gates ∧ res.2.length = m ∧
      (∀ r ∈ res.2, r < res.1.gates.length) ∧
      (∑ r : Fin m, res.1.valAt x (res.2.getD r.1 0) * ζ ^ r.1) =
        (∑ a : Fin m, ar.valAt x (cur.getD a.1 0) * ζ ^ a.1) *
          (∑ b : Fin m, ar.valAt x (fRefs.getD b.1 0) * ζ ^ b.1) := by
    intro ar cur fRefs hd hcl hfl hcur_lt hf_lt
    unfold cyclicStepArena
    have hmulFold : ∀ (r : ℕ) (l : List ℕ) (stM : SLPArena n × List ℕ),
        stM.1.DegOK → ar.gates <+: stM.1.gates →
        (∀ h ∈ stM.2, h < stM.1.gates.length) →
        (∀ a ∈ l, a < m) →
        let mres := l.foldl (fun (stM : SLPArena n × List ℕ) a =>
          let b := (r + m - a) % m
          let (a', h) := stM.1.emitMul (cur.getD a 0) (fRefs.getD b 0)
          (a', stM.2 ++ [h])) stM
        mres.1.DegOK ∧ stM.1.gates <+: mres.1.gates ∧ mres.2.length = stM.2.length + l.length ∧
        (∀ h ∈ mres.2, h < mres.1.gates.length) ∧
        mres.2.map (mres.1.valAt x) = stM.2.map (stM.1.valAt x) ++
          l.map (fun a => ar.valAt x (cur.getD a 0) * ar.valAt x (fRefs.getD ((r + m - a) % m) 0)) := by
      intro r l
      induction l with
      | nil =>
        intro stM hs hp hlt _
        exact ⟨hs, List.prefix_rfl, by simp, hlt, by simp⟩
      | cons a l ihl =>
        intro stM hs hp hlt hal
        simp only [List.foldl_cons]
        have ha_lt : a < m := hal a List.mem_cons_self
        have hb_lt : (r + m - a) % m < m := Nat.mod_lt _ hm
        have hcur_a : cur.getD a 0 < stM.1.gates.length := by
          apply lt_of_lt_of_le _ hp.length_le
          apply hcur_lt
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hf_b : fRefs.getD ((r + m - a) % m) 0 < stM.1.gates.length := by
          apply lt_of_lt_of_le _ hp.length_le
          apply hf_lt
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hmv := stM.1.emitMul_val (cur.getD a 0) (fRefs.getD ((r + m - a) % m) 0) x
        have hmd := stM.1.emitMul_deg hs (cur.getD a 0) (fRefs.getD ((r + m - a) % m) 0)
        set st1 := (stM.1.emitMul (cur.getD a 0) (fRefs.getD ((r + m - a) % m) 0)).1
        set hm1 := (stM.1.emitMul (cur.getD a 0) (fRefs.getD ((r + m - a) % m) 0)).2
        have hlt1 : ∀ h ∈ stM.2 ++ [hm1], h < st1.gates.length := fun h hh => by
          rcases List.mem_append.1 hh with hh | hh
          · exact lt_of_lt_of_le (hlt h hh) hmv.1.length_le
          · rw [List.mem_singleton.1 hh]; exact hmv.2.1
        have ih := ihl (st1, stM.2 ++ [hm1]) hmd.1 (hp.trans hmv.1) hlt1
          fun a' ha' => hal a' (List.mem_cons_of_mem _ ha')
        refine ⟨ih.1, hmv.1.trans ih.2.1, ?_, ih.2.2.2.1, ?_⟩
        · rw [ih.2.2.1]; simp; omega
        · rw [ih.2.2.2.2, List.map_append, List.map_singleton, hmv.2.2,
            valAt_of_prefix hp x (hcur_lt _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)),
            valAt_of_prefix hp x (hf_lt _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))]
          have hm_map : stM.2.map (st1.valAt x) = stM.2.map (stM.1.valAt x) :=
            List.map_congr_left fun h hh => valAt_of_prefix hmv.1 x (hlt h hh)
          rw [hm_map, List.append_assoc]; rfl
    have hrFold : ∀ (l : List ℕ) (st : SLPArena n × List ℕ),
        st.1.DegOK → ar.gates <+: st.1.gates → (∀ h ∈ st.2, h < st.1.gates.length) →
        let out := l.foldl (fun (st : SLPArena n × List ℕ) r =>
          let (aM, mRefs) := (List.range m).foldl (fun (stM : SLPArena n × List ℕ) a =>
            let b := (r + m - a) % m
            let (a', h) := stM.1.emitMul (cur.getD a 0) (fRefs.getD b 0)
            (a', stM.2 ++ [h])) (st.1, [])
          let (aS, hS) := aM.emitSum mRefs
          (aS, st.2 ++ [hS])) st
        out.1.DegOK ∧ st.1.gates <+: out.1.gates ∧ out.2.length = st.2.length + l.length ∧
        (∀ h ∈ out.2, h < out.1.gates.length) ∧
        out.2.map (out.1.valAt x) = st.2.map (st.1.valAt x) ++
          l.map (fun r => ∑ a : Fin m, ar.valAt x (cur.getD a.1 0) * ar.valAt x (fRefs.getD ((r + m - a.1) % m) 0)) := by
      intro l
      induction l with
      | nil => intro st hd' hp' hlt'; exact ⟨hd', List.prefix_rfl, by simp, hlt', by simp⟩
      | cons r l ih =>
        intro st hd' hp' hlt'
        simp only [List.foldl_cons]
        have hmF := hmulFold r (List.range m) (st.1, []) hd' hp' (by simp) (fun a ha => List.mem_range.1 ha)
        set aM := ((List.range m).foldl _ (st.1, [])).1
        set mRefs := ((List.range m).foldl _ (st.1, [])).2
        have hsum_b := SLPArena.emitSum_bounds hmF.1 mRefs ((List.foldr max 0 aM.degs) + 1)
          (fun y hy => ⟨hmF.2.2.2.1 y hy, (getD_le_foldr_max aM.degs y).trans (Nat.le_succ _)⟩)
        have hsum_v := aM.emitSum_val mRefs x hmF.2.2.2.1
        set aS := (aM.emitSum mRefs).1
        set hS := (aM.emitSum mRefs).2
        have hlt1 : ∀ h ∈ st.2 ++ [hS], h < aS.gates.length := fun h hh => by
          rcases List.mem_append.1 hh with hh | hh
          · exact lt_of_lt_of_le (hlt' h hh) (hmF.2.1.trans hsum_v.1).length_le
          · rw [List.mem_singleton.1 hh]; exact hsum_v.2.1
        have ihR := ih (aS, st.2 ++ [hS]) hsum_b.1 (hp'.trans (hmF.2.1.trans hsum_v.1)) hlt1
        refine ⟨ihR.1, (hmF.2.1.trans hsum_v.1).trans ihR.2.1, ?_, ihR.2.2.2.1, ?_⟩
        · rw [ihR.2.2.1]; simp; omega
        · rw [ihR.2.2.2.2, List.map_append, List.map_singleton, hsum_v.2.2]
          have hm_map : st.2.map (aS.valAt x) = st.2.map (st.1.valAt x) :=
            List.map_congr_left fun h hh => valAt_of_prefix (hmF.2.1.trans hsum_v.1) x (hlt' h hh)
          have hm_sum : (List.map (aM.valAt x) mRefs).sum =
              ∑ a : Fin m, ar.valAt x (cur.getD a.1 0) * ar.valAt x (fRefs.getD ((r + m - a.1) % m) 0) := by
            have hmp := hmF.2.2.2.2
            simp only [List.map_nil, List.nil_append] at hmp
            change mRefs.map (aM.valAt x) = _ at hmp
            have hof : (List.range m).map (fun a =>
                ar.valAt x (cur.getD a 0) * ar.valAt x (fRefs.getD ((r + m - a) % m) 0)) =
                List.ofFn (fun a : Fin m =>
                  ar.valAt x (cur.getD a.1 0) * ar.valAt x (fRefs.getD ((r + m - a.1) % m) 0)) :=
              List.ext_getElem (by simp) (fun i hi1 hi2 => by simp)
            rw [hmp, hof]
            exact List.sum_ofFn
          rw [hm_map, hm_sum, List.append_assoc]; rfl
    have hrF := hrFold (List.range m) (ar, []) hd List.prefix_rfl (by simp)
    set out := (List.range m).foldl _ (ar, [])
    refine ⟨hrF.1, hrF.2.1, by have h := hrF.2.2.1; simpa [out] using h, hrF.2.2.2.1, ?_⟩
    have hmp := hrF.2.2.2.2
    simp only [List.map_nil, List.nil_append] at hmp
    have hval_r : ∀ r : Fin m, out.1.valAt x (out.2.getD r.1 0) =
        ∑ a : Fin m, ar.valAt x (cur.getD a.1 0) * ar.valAt x (fRefs.getD ((r.1 + m - a.1) % m) 0) := fun r => by
      have hlen : out.2.length = m := by have h := hrF.2.2.1; simpa [out] using h
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact r.2)]
      have hget : out.1.valAt x (out.2[r.1]'(by omega)) = (out.2.map (out.1.valAt x))[r.1]'(by simp [hlen]) := by
        simp
      rw [hget]
      have hmp' : (out.2.map (out.1.valAt x))[r.1]'(by simp [hlen]) =
          ((List.range m).map (fun r => ∑ a : Fin m,
            ar.valAt x (cur.getD a.1 0) * ar.valAt x (fRefs.getD ((r + m - a.1) % m) 0)))[r.1]'(by simp) := by
        congr 1
      rw [hmp']
      simp
    simp_rw [hval_r, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    have hbij : ∑ r : Fin m, ar.valAt x (cur.getD a.1 0) * ar.valAt x (fRefs.getD ((r.1 + m - a.1) % m) 0) * ζ ^ r.1 =
        ∑ b : Fin m, ar.valAt x (cur.getD a.1 0) * ζ ^ a.1 * (ar.valAt x (fRefs.getD b.1 0) * ζ ^ b.1) := by
      refine Fintype.sum_bijective (fun r : Fin m => ⟨(r.1 + m - a.1) % m, Nat.mod_lt _ hm⟩)
        ⟨fun r₁ r₂ h => Fin.ext ?_, fun b => ⟨⟨(a.1 + b.1) % m, Nat.mod_lt _ hm⟩, Fin.ext ?_⟩⟩ _ _ fun r => ?_
      · have h1 := congrArg Fin.val h
        dsimp only at h1
        have hmod1 : (r₁.1 + m - a.1) % m = (r₁.1 + m - a.1) % m := rfl
        have ha1 : a.1 < m := a.2
        have hm1 : (a.1 + ((r₁.1 + m - a.1) % m)) % m = r₁.1 := by
          rw [Nat.add_mod_mod, show a.1 + (r₁.1 + m - a.1) = r₁.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r₁.2]
        have hm2 : (a.1 + ((r₂.1 + m - a.1) % m)) % m = r₂.1 := by
          rw [Nat.add_mod_mod, show a.1 + (r₂.1 + m - a.1) = r₂.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r₂.2]
        rw [← hm1, ← hm2, h1]
      · dsimp only
        have hab : (a.1 + b.1) % m + m - a.1 = m + b.1 ∨ (a.1 + b.1) % m + m - a.1 = b.1 := by
          by_cases hlt : a.1 + b.1 < m
          · rw [Nat.mod_eq_of_lt hlt]; left; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; right; omega
        rcases hab with heq | heq
        · rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt b.2]
        · rw [heq, Nat.mod_eq_of_lt b.2]
      · have hpow : ζ ^ ((a.1 + ((r.1 + m - a.1) % m)) % m) = ζ ^ a.1 * ζ ^ ((r.1 + m - a.1) % m) := by
          have hdiv : ∀ k : ℕ, ζ ^ (k % m) = ζ ^ k := fun k => by
            have heq := Nat.div_add_mod k m
            calc ζ ^ (k % m) = 1 ^ (k / m) * ζ ^ (k % m) := by simp
              _ = (ζ ^ m) ^ (k / m) * ζ ^ (k % m) := by rw [hζ]
              _ = ζ ^ (m * (k / m) + k % m) := by rw [← pow_mul, ← pow_add]
              _ = ζ ^ k := by rw [heq]
          rw [hdiv, pow_add]
        have hm1 : (a.1 + ((r.1 + m - a.1) % m)) % m = r.1 := by
          rw [Nat.add_mod_mod, show a.1 + (r.1 + m - a.1) = r.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
        have hpow' : ζ ^ r.1 = ζ ^ a.1 * ζ ^ ((r.1 + m - a.1) % m) := by
          calc ζ ^ r.1 = ζ ^ ((a.1 + ((r.1 + m - a.1) % m)) % m) := by rw [hm1]
            _ = ζ ^ a.1 * ζ ^ ((r.1 + m - a.1) % m) := hpow
        rw [hpow']
        ring
    rw [hbij]
  have har2_deg : ar2.DegOK := (ar1.emitConst_deg (ar0.emitConst_deg SLPArena.empty_degOK 1).1 0).1
  have hmain : ∀ (fs : List (List (SLP n))) (st : SLPArena n × List ℕ),
      st.1.DegOK → st.2.length = m → (∀ h ∈ st.2, h < st.1.gates.length) →
      let out := fs.foldl (fun (st : SLPArena n × List ℕ) F =>
        let (arE, fRefs) := (List.range m).foldl (fun (stF : SLPArena n × List ℕ) r =>
          let (a', h) := stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)
          (a', stF.2 ++ [h])) (st.1, [])
        cyclicStepArena m arE st.2 fRefs) st
      out.1.DegOK ∧ out.2.length = m ∧ (∀ h ∈ out.2, h < out.1.gates.length) ∧
      (∑ r : Fin m, out.1.valAt x (out.2.getD r.1 0) * ζ ^ r.1) =
        (∑ r : Fin m, st.1.valAt x (st.2.getD r.1 0) * ζ ^ r.1) *
          (fs.map fun F => ∑ r : Fin m, (F.getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1).prod := by
    intro fs
    induction fs with
    | nil => intro st hd' hl' hlt'; exact ⟨hd', hl', hlt', by simp⟩
    | cons F fs ih =>
      intro st hd' hl' hlt'
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have hfEmb : ∀ (l : List ℕ) (stF : SLPArena n × List ℕ),
          stF.1.DegOK → (∀ h ∈ stF.2, h < stF.1.gates.length) →
          let res := l.foldl (fun (stF : SLPArena n × List ℕ) r =>
            let (a', h) := stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)
            (a', stF.2 ++ [h])) stF
          res.1.DegOK ∧ stF.1.gates <+: res.1.gates ∧ res.2.length = stF.2.length + l.length ∧
          (∀ h ∈ res.2, h < res.1.gates.length) ∧
          res.2.map (res.1.valAt x) = stF.2.map (stF.1.valAt x) ++
            l.map (fun r => (F.getD r ⟨[.const 0]⟩).eval x) := by
        intro l
        induction l with
        | nil => intro stF hdF hltF; exact ⟨hdF, List.prefix_rfl, by simp, hltF, by simp⟩
        | cons r l ihl =>
          intro stF hdF hltF
          simp only [List.foldl_cons]
          have heb := stF.1.embedSLP_bounds hdF (F.getD r ⟨[.const 0]⟩)
          have hev := SLPArena.embedSLP_val stF.1 (F.getD r ⟨[.const 0]⟩) x
          set a1 := (stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)).1
          set h1 := (stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)).2
          have hlt1 : ∀ h ∈ stF.2 ++ [h1], h < a1.gates.length := fun h hh => by
            rcases List.mem_append.1 hh with hh | hh
            · exact lt_of_lt_of_le (hltF h hh) heb.2.2.1.length_le
            · rw [List.mem_singleton.1 hh]; exact heb.2.2.2.1
          have ihF := ihl (a1, stF.2 ++ [h1]) heb.1 hlt1
          refine ⟨ihF.1, heb.2.2.1.trans ihF.2.1, ?_, ihF.2.2.2.1, ?_⟩
          · rw [ihF.2.2.1]; simp; omega
          · rw [ihF.2.2.2.2, List.map_append, List.map_singleton, hev.2.2]
            have hmp : stF.2.map (a1.valAt x) = stF.2.map (stF.1.valAt x) :=
              List.map_congr_left fun h hh => valAt_of_prefix heb.2.2.1 x (hltF h hh)
            rw [hmp, List.append_assoc]; rfl
      have hFE := hfEmb (List.range m) (st.1, []) hd' (by simp)
      set arE := ((List.range m).foldl _ (st.1, [])).1
      set fRefs := ((List.range m).foldl _ (st.1, [])).2
      have hfLen : fRefs.length = m := by have h := hFE.2.2.1; simpa [fRefs] using h
      have hst_lt' : ∀ h ∈ st.2, h < arE.gates.length := fun h hh =>
        lt_of_lt_of_le (hlt' h hh) hFE.2.1.length_le
      have hStep := hmStep arE st.2 fRefs hFE.1 hl' hfLen hst_lt' hFE.2.2.2.1
      set arS := (cyclicStepArena m arE st.2 fRefs).1
      set curS := (cyclicStepArena m arE st.2 fRefs).2
      have ihS := ih (arS, curS) hStep.1 hStep.2.2.1 hStep.2.2.2.1
      refine ⟨ihS.1, ihS.2.1, ihS.2.2.1, ?_⟩
      rw [ihS.2.2.2, hStep.2.2.2.2]
      have hcur_eq : (∑ a : Fin m, arE.valAt x (st.2.getD a.1 0) * ζ ^ a.1) =
          ∑ a : Fin m, st.1.valAt x (st.2.getD a.1 0) * ζ ^ a.1 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hmem : st.2.getD a.1 0 ∈ st.2 := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        rw [valAt_of_prefix hFE.2.1 x (hlt' _ hmem)]
      have hf_eq : (∑ b : Fin m, arE.valAt x (fRefs.getD b.1 0) * ζ ^ b.1) =
          ∑ b : Fin m, (F.getD b.1 ⟨[.const 0]⟩).eval x * ζ ^ b.1 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hmp := hFE.2.2.2.2
        simp only [List.map_nil, List.nil_append] at hmp
        have hval : arE.valAt x (fRefs.getD b.1 0) = (F.getD b.1 ⟨[.const 0]⟩).eval x := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          have hget : arE.valAt x (fRefs[b.1]'(by omega)) = (fRefs.map (arE.valAt x))[b.1]'(by simp [hfLen]) := by simp
          rw [hget]
          have hmp' : (fRefs.map (arE.valAt x))[b.1]'(by simp [hfLen]) =
              ((List.range m).map (fun r => (F.getD r ⟨[.const 0]⟩).eval x))[b.1]'(by simp) := by
            congr 1
          rw [hmp']
          simp
        rw [hval]
      rw [hcur_eq, hf_eq, mul_assoc]
  have hmFin := hmain factors (ar2, initRefs) har2_deg hinit_len hinit_lt
  set arFin := (factors.foldl _ (ar2, initRefs)).1
  set outRefs := (factors.foldl _ (ar2, initRefs)).2
  have hev_out : ∀ r : Fin m,
      ((outRefs.map fun h => arFin.toSLPAt h).getD r.1 ⟨[.const 0]⟩).eval x =
        arFin.valAt x (outRefs.getD r.1 0) := fun r => by
    have hlt : r.1 < outRefs.length := by rw [hmFin.2.1]; exact r.2
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map,
      List.getD_eq_getElem _ _ hlt]
    exact arFin.eval_toSLPAt (hmFin.2.2.1 _ (List.getElem_mem hlt)) x
  simp_rw [hev_out]
  rw [hmFin.2.2.2, hinit_val, one_mul]

theorem cyclicPolyProdSLP_size_deg_le {n : ℕ} {m : ℕ} (hm : 0 < m)
    (factors : List (List (SLP n))) {S D : ℕ}
    (hS : ∀ F ∈ factors, ∀ P ∈ F, P.size ≤ S)
    (hD : ∀ F ∈ factors, ∀ P ∈ F, P.deg ≤ D) :
    ∀ P ∈ cyclicPolyProdSLP m factors,
      P.size ≤ factors.length * (m * (S + 4) + m * (2 * m + 3)) + 12 ∧
      P.deg ≤ factors.length * (D + m + 3) + 3 := by
  unfold cyclicPolyProdSLP
  rw [if_neg (by omega)]
  dsimp only
  set ar0 := SLPArena.empty n
  have h1 := ar0.emitConst_deg SLPArena.empty_degOK 1
  set ar1 := (ar0.emitConst 1).1
  set c1 := (ar0.emitConst 1).2
  have h0 := ar1.emitConst_deg h1.1 0
  set ar2 := (ar1.emitConst 0).1
  set c0 := (ar1.emitConst 0).2
  let initRefs := c1 :: List.replicate (m - 1) c0
  have har2_sz : ar2.size ≤ 7 := by
    have ha0 : ar0.size = 0 := SLPArena.empty_size
    have ha1 := h1.2.2.2.2.2.2.1
    have ha2 := h0.2.2.2.2.2.2.1
    have hb1 : bitLen (1 : ℤ) ≤ 2 := by decide
    have hb0 : bitLen (0 : ℤ) ≤ 1 := by decide
    omega
  have har2_deg : ∀ d ∈ ar2.degs, d ≤ 1 := fun d hd => by
    rcases h0.2.2.2.2.2.2.2 d hd with hd1 | rfl
    · rcases h1.2.2.2.2.2.2.2 d hd1 with hd0 | rfl
      · simp [ar0, SLPArena.empty] at hd0
      · exact le_rfl
    · exact le_rfl
  have hinit_len : initRefs.length = m := by simp [initRefs]; omega
  have hinit_lt : ∀ r ∈ initRefs, r < ar2.gates.length ∧ ar2.degs.getD r 0 ≤ 1 := fun r hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · refine ⟨lt_of_lt_of_le h1.2.2.1 h0.2.2.2.2.2.1.length_le, ?_⟩
      rw [SLPArena.emit_degs_getD_lt h0.2.2.2.2.1 (by rw [SLPArena.degOK_length h1.1]; exact h1.2.2.1),
        h1.2.2.2.1]
    · rw [List.mem_replicate.1 hr |>.2]; exact ⟨h0.2.2.1, h0.2.2.2.1.le⟩
  have hStepB : ∀ (ar : SLPArena n) (cur fRefs : List ℕ) (Dcur Df : ℕ),
      ar.DegOK → cur.length = m → fRefs.length = m →
      (∀ d ∈ ar.degs, d ≤ Dcur + Df + 1) →
      (∀ r ∈ cur, r < ar.gates.length ∧ ar.degs.getD r 0 ≤ Dcur) →
      (∀ r ∈ fRefs, r < ar.gates.length ∧ ar.degs.getD r 0 ≤ Df) →
      let res := cyclicStepArena m ar cur fRefs
      res.1.DegOK ∧ res.2.length = m ∧
      (∀ r ∈ res.2, r < res.1.gates.length ∧ res.1.degs.getD r 0 ≤ Dcur + Df + m + 1) ∧
      res.1.size ≤ ar.size + m * (2 * m + 3) ∧
      ∀ d ∈ res.1.degs, d ≤ Dcur + Df + m + 1 := by
    intro ar cur fRefs Dcur Df hd hcl hfl hDar hcur_lt hf_lt
    unfold cyclicStepArena
    have hmF : ∀ (r : ℕ) (l : List ℕ) (stM : SLPArena n × List ℕ) (Dhi : ℕ),
        Dcur + Df ≤ Dhi →
        stM.1.DegOK → (∀ d ∈ stM.1.degs, d ≤ Dhi) →
        (∀ h ∈ stM.2, h < stM.1.gates.length ∧ stM.1.degs.getD h 0 ≤ Dcur + Df) →
        (∀ a ∈ l, a < m) →
        (∀ x ∈ cur, x < stM.1.gates.length ∧ stM.1.degs.getD x 0 ≤ Dcur) →
        (∀ x ∈ fRefs, x < stM.1.gates.length ∧ stM.1.degs.getD x 0 ≤ Df) →
        let mres := l.foldl (fun (stM : SLPArena n × List ℕ) a =>
          let b := (r + m - a) % m
          let (a', h) := stM.1.emitMul (cur.getD a 0) (fRefs.getD b 0)
          (a', stM.2 ++ [h])) stM
        mres.1.DegOK ∧ mres.2.length = stM.2.length + l.length ∧
        (∀ h ∈ mres.2, h < mres.1.gates.length ∧ mres.1.degs.getD h 0 ≤ Dcur + Df) ∧
        mres.1.size ≤ stM.1.size + l.length ∧
        (∀ d ∈ mres.1.degs, d ≤ Dhi) ∧ stM.1.gates <+: mres.1.gates ∧ stM.1.degs <+: mres.1.degs := by
      intro r l
      induction l with
      | nil =>
        intro stM Dhi _ hs hD hlt _ _ _
        exact ⟨hs, by simp, hlt, by simp, hD, List.prefix_rfl, List.prefix_rfl⟩
      | cons a l ihl =>
        intro stM Dhi hDle hs hD hlt hal hc1 hf1
        simp only [List.foldl_cons]
        have ha : a < m := hal a List.mem_cons_self
        have hb : (r + m - a) % m < m := Nat.mod_lt _ hm
        have hmd := stM.1.emitMul_deg hs (cur.getD a 0) (fRefs.getD ((r + m - a) % m) 0)
        set st1 := (stM.1.emitMul (cur.getD a 0) (fRefs.getD ((r + m - a) % m) 0)).1
        set hm1 := (stM.1.emitMul (cur.getD a 0) (fRefs.getD ((r + m - a) % m) 0)).2
        have hca := hc1 (cur.getD a 0) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        have hfb := hf1 (fRefs.getD ((r + m - a) % m) 0) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        have hd1 : st1.degs.getD hm1 0 ≤ Dcur + Df := by rw [hmd.2.2.2.1]; omega
        have hD1 : ∀ d ∈ st1.degs, d ≤ Dhi := fun d hd' => by
          simp only [st1, SLPArena.emitMul, SLPArena.emit, List.mem_append, List.mem_singleton] at hd'
          rcases hd' with h' | rfl
          · exact hD d h'
          · have : SLPGate.deg (n := n) stM.1.degs (.mul (cur.getD a 0) (fRefs.getD ((r + m - a) % m) 0)) ≤ Dcur + Df := by
              simp only [SLPGate.deg]
              have := hca.2; have := hfb.2; omega
            exact this.trans hDle
        have hlt1 : ∀ h ∈ stM.2 ++ [hm1], h < st1.gates.length ∧ st1.degs.getD h 0 ≤ Dcur + Df := fun h hh => by
          rcases List.mem_append.1 hh with hh | hh
          · have h0 := hlt h hh
            refine ⟨lt_of_lt_of_le h0.1 hmd.2.2.2.2.2.1.length_le, ?_⟩
            rw [SLPArena.emit_degs_getD_lt hmd.2.2.2.2.1 (by rw [SLPArena.degOK_length hs]; exact h0.1)]
            exact h0.2
          · rw [List.mem_singleton.1 hh]; exact ⟨hmd.2.2.1, hd1⟩
        have hc2 : ∀ x ∈ cur, x < st1.gates.length ∧ st1.degs.getD x 0 ≤ Dcur := fun x hx => by
          have h0 := hc1 x hx
          refine ⟨lt_of_lt_of_le h0.1 hmd.2.2.2.2.2.1.length_le, ?_⟩
          rw [SLPArena.emit_degs_getD_lt hmd.2.2.2.2.1 (by rw [SLPArena.degOK_length hs]; exact h0.1)]
          exact h0.2
        have hf2 : ∀ x ∈ fRefs, x < st1.gates.length ∧ st1.degs.getD x 0 ≤ Df := fun x hx => by
          have h0 := hf1 x hx
          refine ⟨lt_of_lt_of_le h0.1 hmd.2.2.2.2.2.1.length_le, ?_⟩
          rw [SLPArena.emit_degs_getD_lt hmd.2.2.2.2.1 (by rw [SLPArena.degOK_length hs]; exact h0.1)]
          exact h0.2
        have ih := ihl (st1, stM.2 ++ [hm1]) Dhi hDle hmd.1 hD1 hlt1
          (fun a' ha' => hal a' (List.mem_cons_of_mem _ ha')) hc2 hf2
        refine ⟨ih.1, ?_, ih.2.2.1, ?_, ih.2.2.2.2.1, hmd.2.2.2.2.2.1.trans ih.2.2.2.2.2.1,
          hmd.2.2.2.2.1.trans ih.2.2.2.2.2.2⟩
        · rw [ih.2.1]; simp; omega
        · have hsz := hmd.2.2.2.2.2.2
          have ihsz := ih.2.2.2.1
          simp only [List.length_cons]
          calc (l.foldl _ (st1, stM.2 ++ [hm1])).1.size ≤ st1.size + l.length := ihsz
            _ ≤ stM.1.size + 1 + l.length := Nat.add_le_add_right hsz.le _
            _ = stM.1.size + (l.length + 1) := by ring
    have hrF : ∀ (l : List ℕ) (st : SLPArena n × List ℕ),
        st.1.DegOK → (∀ d ∈ st.1.degs, d ≤ Dcur + Df + m + 1) →
        (∀ h ∈ st.2, h < st.1.gates.length ∧ st.1.degs.getD h 0 ≤ Dcur + Df + m + 1) →
        (∀ x ∈ cur, x < st.1.gates.length ∧ st.1.degs.getD x 0 ≤ Dcur) →
        (∀ x ∈ fRefs, x < st.1.gates.length ∧ st.1.degs.getD x 0 ≤ Df) →
        let out := l.foldl (fun (st : SLPArena n × List ℕ) r =>
          let (aM, mRefs) := (List.range m).foldl (fun (stM : SLPArena n × List ℕ) a =>
            let b := (r + m - a) % m
            let (a', h) := stM.1.emitMul (cur.getD a 0) (fRefs.getD b 0)
            (a', stM.2 ++ [h])) (st.1, [])
          let (aS, hS) := aM.emitSum mRefs
          (aS, st.2 ++ [hS])) st
        out.1.DegOK ∧ out.2.length = st.2.length + l.length ∧
        (∀ h ∈ out.2, h < out.1.gates.length ∧ out.1.degs.getD h 0 ≤ Dcur + Df + m + 1) ∧
        out.1.size ≤ st.1.size + l.length * (2 * m + 3) ∧
        ∀ d ∈ out.1.degs, d ≤ Dcur + Df + m + 1 := by
      intro l
      induction l with
      | nil =>
        intro st hs hD hlt _ _
        exact ⟨hs, by simp, hlt, by simp, hD⟩
      | cons r l ih =>
        intro st hs hD hlt hc1 hf1
        simp only [List.foldl_cons]
        have hm1 := hmF r (List.range m) (st.1, []) (Dcur + Df + m + 1) (by omega)
          hs hD (by simp) (fun a ha => List.mem_range.1 ha) hc1 hf1
        set aM := ((List.range m).foldl _ (st.1, [])).1
        set mRefs := ((List.range m).foldl _ (st.1, [])).2
        have hmLen : mRefs.length = m := by have h := hm1.2.1; simpa [mRefs] using h
        have hsum := SLPArena.emitSum_bounds hm1.1 mRefs (Dcur + Df) hm1.2.2.1
        set aS := (aM.emitSum mRefs).1
        set hS := (aM.emitSum mRefs).2
        have hDs : ∀ d ∈ aS.degs, d ≤ Dcur + Df + m + 1 := fun d hd' => by
          have h := hsum.2.2.2.2.2.2 d hd'
          rw [hmLen] at h
          exact h.trans (max_le (foldr_max_le hm1.2.2.2.2.1) le_rfl)
        have hg_pr : st.1.gates <+: aS.gates := hm1.2.2.2.2.2.1.trans hsum.2.2.1
        have hd_pr : st.1.degs <+: aS.degs := hm1.2.2.2.2.2.2.trans hsum.2.1
        have hltS : ∀ h ∈ st.2 ++ [hS], h < aS.gates.length ∧ aS.degs.getD h 0 ≤ Dcur + Df + m + 1 := fun h hh => by
          rcases List.mem_append.1 hh with hh | hh
          · have h0 := hlt h hh
            refine ⟨lt_of_lt_of_le h0.1 hg_pr.length_le, ?_⟩
            rw [SLPArena.emit_degs_getD_lt hd_pr (by rw [SLPArena.degOK_length hs]; exact h0.1)]
            exact h0.2
          · rw [List.mem_singleton.1 hh]
            exact ⟨hsum.2.2.2.1, by have h := hsum.2.2.2.2.2.1; rw [hmLen] at h; exact h⟩
        have hc2 : ∀ x ∈ cur, x < aS.gates.length ∧ aS.degs.getD x 0 ≤ Dcur := fun x hx => by
          have h0 := hc1 x hx
          refine ⟨lt_of_lt_of_le h0.1 hg_pr.length_le, ?_⟩
          rw [SLPArena.emit_degs_getD_lt hd_pr (by rw [SLPArena.degOK_length hs]; exact h0.1)]
          exact h0.2
        have hf2 : ∀ x ∈ fRefs, x < aS.gates.length ∧ aS.degs.getD x 0 ≤ Df := fun x hx => by
          have h0 := hf1 x hx
          refine ⟨lt_of_lt_of_le h0.1 hg_pr.length_le, ?_⟩
          rw [SLPArena.emit_degs_getD_lt hd_pr (by rw [SLPArena.degOK_length hs]; exact h0.1)]
          exact h0.2
        have ihR := ih (aS, st.2 ++ [hS]) hsum.1 hDs hltS hc2 hf2
        have hszM : aM.size ≤ st.1.size + m := by have h := hm1.2.2.2.1; simpa [aM] using h
        have hszS : aS.size ≤ aM.size + m + 2 := by
          have h := hsum.2.2.2.2.1; rw [hmLen] at h; exact h
        refine ⟨ihR.1, ?_, ihR.2.2.1, ?_, ihR.2.2.2.2⟩
        · rw [ihR.2.1]; simp; omega
        · have hszI := ihR.2.2.2.1; simp only [List.length_cons]
          calc (l.foldl _ (aS, st.2 ++ [hS])).1.size ≤ aS.size + l.length * (2 * m + 3) := hszI
            _ ≤ st.1.size + (2 * m + 3) + l.length * (2 * m + 3) := by omega
            _ = st.1.size + (l.length + 1) * (2 * m + 3) := by ring
    have hr := hrF (List.range m) (ar, []) hd (fun d hd' => (hDar d hd').trans (by omega))
      (by simp) hcur_lt hf_lt
    simpa [List.length_range] using hr
  have hMain : ∀ (fs : List (List (SLP n))) (st : SLPArena n × List ℕ) (Dcur : ℕ),
      (∀ F ∈ fs, ∀ P ∈ F, P.size ≤ S) → (∀ F ∈ fs, ∀ P ∈ F, P.deg ≤ D) →
      1 ≤ Dcur → st.1.DegOK → st.2.length = m →
      (∀ d ∈ st.1.degs, d ≤ Dcur) →
      (∀ h ∈ st.2, h < st.1.gates.length ∧ st.1.degs.getD h 0 ≤ Dcur) →
      let out := fs.foldl (fun (st : SLPArena n × List ℕ) F =>
        let (arE, fRefs) := (List.range m).foldl (fun (stF : SLPArena n × List ℕ) r =>
          let (a', h) := stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)
          (a', stF.2 ++ [h])) (st.1, [])
        cyclicStepArena m arE st.2 fRefs) st
      out.1.DegOK ∧ out.2.length = m ∧ (∀ h ∈ out.2, h < out.1.gates.length) ∧
      out.1.size ≤ st.1.size + fs.length * (m * (S + 4) + m * (2 * m + 3)) ∧
      ∀ d ∈ out.1.degs, d ≤ Dcur + fs.length * (D + m + 3) := by
    intro fs
    induction fs with
    | nil =>
      intro st Dcur _ _ _ hd hl hD hlt
      exact ⟨hd, hl, fun h hh => (hlt h hh).1, by simp, fun d hd' => by simpa using hD d hd'⟩
    | cons F fs ih =>
      intro st Dcur hSf hDf hD1 hd hl hD hlt
      simp only [List.foldl_cons]
      have hFS : ∀ r : ℕ, (F.getD r ⟨[.const 0]⟩).size ≤ S + 2 := fun r => by
        by_cases hr : r < F.length
        · rw [List.getD_eq_getElem _ _ hr]
          exact (hSf F List.mem_cons_self _ (List.getElem_mem hr)).trans (Nat.le_add_right _ _)
        · have hnone : F[r]? = none := List.getElem?_eq_none (by omega)
          rw [List.getD_eq_getElem?_getD, hnone]
          simp only [Option.getD_none, SLP.size, SLPGate.constBits, List.length_singleton,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have : bitLen (0 : ℤ) ≤ 1 := by decide
          omega
      have hFD : ∀ r : ℕ, (F.getD r ⟨[.const 0]⟩).deg ≤ D + 1 := fun r => by
        by_cases hr : r < F.length
        · rw [List.getD_eq_getElem _ _ hr]
          exact (hDf F List.mem_cons_self _ (List.getElem_mem hr)).trans (Nat.le_succ _)
        · have hnone : F[r]? = none := List.getElem?_eq_none (by omega)
          rw [List.getD_eq_getElem?_getD, hnone]
          simp [SLP.deg, SLP.degs, SLPGate.deg, slpScan_cons, slpScan_nil]
      have hfEmb : ∀ (l : List ℕ) (stF : SLPArena n × List ℕ),
          stF.1.DegOK → (∀ d ∈ stF.1.degs, d ≤ max Dcur (D + 2)) →
          (∀ h ∈ stF.2, h < stF.1.gates.length ∧ stF.1.degs.getD h 0 ≤ D + 2) →
          (∀ h ∈ st.2, h < stF.1.gates.length ∧ stF.1.degs.getD h 0 ≤ Dcur) →
          let res := l.foldl (fun (stF : SLPArena n × List ℕ) r =>
            let (a', h) := stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)
            (a', stF.2 ++ [h])) stF
          res.1.DegOK ∧ res.2.length = stF.2.length + l.length ∧
          (∀ h ∈ res.2, h < res.1.gates.length ∧ res.1.degs.getD h 0 ≤ D + 2) ∧
          (∀ h ∈ st.2, h < res.1.gates.length ∧ res.1.degs.getD h 0 ≤ Dcur) ∧
          res.1.size ≤ stF.1.size + l.length * (S + 4) ∧
          ∀ d ∈ res.1.degs, d ≤ max Dcur (D + 2) := by
        intro l
        induction l with
        | nil =>
          intro stF hdF hDF hltF hltS
          exact ⟨hdF, by simp, hltF, hltS, by simp, hDF⟩
        | cons r l ihl =>
          intro stF hdF hDF hltF hltS
          simp only [List.foldl_cons]
          have heb := stF.1.embedSLP_bounds hdF (F.getD r ⟨[.const 0]⟩)
          set a1 := (stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)).1
          set h1 := (stF.1.embedSLP (F.getD r ⟨[.const 0]⟩)).2
          have hDa1 : ∀ d ∈ a1.degs, d ≤ max Dcur (D + 2) := fun d hd' =>
            (heb.2.2.2.2.2.2 d hd').trans (max_le (foldr_max_le hDF) ((Nat.add_le_add_right (hFD r) 1).trans (le_max_right _ _)))
          have hltF1 : ∀ h ∈ stF.2 ++ [h1], h < a1.gates.length ∧ a1.degs.getD h 0 ≤ D + 2 := fun h hh => by
            rcases List.mem_append.1 hh with hh | hh
            · have h0 := hltF h hh
              refine ⟨lt_of_lt_of_le h0.1 heb.2.2.1.length_le, ?_⟩
              rw [SLPArena.emit_degs_getD_lt heb.2.1 (by rw [SLPArena.degOK_length hdF]; exact h0.1)]
              exact h0.2
            · rw [List.mem_singleton.1 hh]
              exact ⟨heb.2.2.2.1, heb.2.2.2.2.2.1.trans (Nat.add_le_add_right (hFD r) 1)⟩
          have hltS1 : ∀ h ∈ st.2, h < a1.gates.length ∧ a1.degs.getD h 0 ≤ Dcur := fun h hh => by
            have h0 := hltS h hh
            refine ⟨lt_of_lt_of_le h0.1 heb.2.2.1.length_le, ?_⟩
            rw [SLPArena.emit_degs_getD_lt heb.2.1 (by rw [SLPArena.degOK_length hdF]; exact h0.1)]
            exact h0.2
          have ihF := ihl (a1, stF.2 ++ [h1]) heb.1 hDa1 hltF1 hltS1
          have hsz1 : a1.size ≤ stF.1.size + (S + 4) := heb.2.2.2.2.1.trans (by have := hFS r; omega)
          refine ⟨ihF.1, ?_, ihF.2.2.1, ihF.2.2.2.1, ?_, ihF.2.2.2.2.2⟩
          · rw [ihF.2.1]; simp; omega
          · have hszI := ihF.2.2.2.2.1; simp only [List.length_cons]
            calc (l.foldl _ (a1, stF.2 ++ [h1])).1.size ≤ a1.size + l.length * (S + 4) := hszI
              _ ≤ stF.1.size + (S + 4) + l.length * (S + 4) := by omega
              _ = stF.1.size + (l.length + 1) * (S + 4) := by ring
      have hFE := hfEmb (List.range m) (st.1, []) hd (fun d hd' => (hD d hd').trans (le_max_left _ _))
        (by simp) hlt
      set arE := ((List.range m).foldl _ (st.1, [])).1
      set fRefs := ((List.range m).foldl _ (st.1, [])).2
      have hDE : ∀ d ∈ arE.degs, d ≤ Dcur + (D + 2) + 1 := fun d hd' =>
        (hFE.2.2.2.2.2 d hd').trans (max_le (by omega) (by omega))
      have hfLen : fRefs.length = m := by have h := hFE.2.1; simpa [fRefs] using h
      have hStp := hStepB arE st.2 fRefs Dcur (D + 2) hFE.1 hl hfLen hDE hFE.2.2.2.1 hFE.2.2.1
      set arS := (cyclicStepArena m arE st.2 fRefs).1
      set curS := (cyclicStepArena m arE st.2 fRefs).2
      have ihS := ih (arS, curS) (Dcur + (D + 2) + m + 1)
        (fun G hG => hSf G (List.mem_cons_of_mem _ hG))
        (fun G hG => hDf G (List.mem_cons_of_mem _ hG))
        (by omega) hStp.1 hStp.2.1 hStp.2.2.2.2 hStp.2.2.1
      refine ⟨ihS.1, ihS.2.1, ihS.2.2.1, ?_, fun d hd' => ?_⟩
      · have hszE : arE.size ≤ st.1.size + m * (S + 4) := by simpa [arE, List.length_range] using hFE.2.2.2.2.1
        have hszS : arS.size ≤ arE.size + m * (2 * m + 3) := hStp.2.2.2.1
        have hszI := ihS.2.2.2.1
        simp only [List.length_cons]
        calc (fs.foldl _ (arS, curS)).1.size ≤ arS.size + fs.length * (m * (S + 4) + m * (2 * m + 3)) := hszI
          _ ≤ st.1.size + m * (S + 4) + m * (2 * m + 3) + fs.length * (m * (S + 4) + m * (2 * m + 3)) := by omega
          _ = st.1.size + (fs.length + 1) * (m * (S + 4) + m * (2 * m + 3)) := by ring
      · exact (ihS.2.2.2.2 d hd').trans (by simp only [List.length_cons]; ring_nf; omega)
  have hmFin := hMain factors (ar2, initRefs) 1 hS hD le_rfl
    (ar1.emitConst_deg (ar0.emitConst_deg SLPArena.empty_degOK 1).1 0).1
    hinit_len har2_deg hinit_lt
  set arFin := (factors.foldl _ (ar2, initRefs)).1
  set outRefs := (factors.foldl _ (ar2, initRefs)).2
  intro P hP
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hP
  refine ⟨?_, ?_⟩
  · have hszFin : arFin.size ≤ 7 + factors.length * (m * (S + 4) + m * (2 * m + 3)) :=
      (hmFin.2.2.2.1).trans (Nat.add_le_add_right har2_sz _)
    have hto := arFin.toSLPAt_size_le h
    omega
  · exact (arFin.toSLPAt_deg_le hmFin.1 h (1 + factors.length * (D + m + 3)) hmFin.2.2.2.2).trans (by omega)

end CyclicPolyProd

end GaloisGroups.E2E.Primitive.ComplexA4Bridge

