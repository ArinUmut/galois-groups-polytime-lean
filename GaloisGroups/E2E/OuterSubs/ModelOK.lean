import GaloisGroups.E2E.OuterSubs.NormalForm

/-!
# The model data: `ψ`-conditions of `ModelOK`

Assembly of the group-theoretic conditions of `ModelOK` for the model `modelOf gS gA` of
`Model.lean`: with `S = ⟨gS⟩`, `A = ⟨gA⟩`, `A₁ = ⟨gS, z₁⟩`, `e` the order of `z₀` modulo `A₁` and
`ψ = psiFun (gS ++ [z₁]) z₀ e`, the map `ψ` is additive on `A`, vanishes on `S`, `ψ z₁ = 0`, and
every `x ∈ A` with `ψ x = 0` is `s z₁^j` with `s ∈ S`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg

variable {n : ℕ}

theorem closure_closure_union {G : Type*} [Group G] (s t : Set G) :
    Subgroup.closure (((Subgroup.closure s) : Set G) ∪ t) = Subgroup.closure (s ∪ t) := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).2 ?_
    intro x hx
    rcases hx with hx | hx
    · exact Subgroup.closure_mono (Set.subset_union_left) hx
    · exact Subgroup.subset_closure (Set.mem_union_right _ hx)
  · exact Subgroup.closure_mono (Set.union_subset
      (Set.subset_union_of_subset_left Subgroup.subset_closure t)
      (Set.subset_union_right))

theorem closure_append_singleton (gS : List (Equiv.Perm (Fin n))) (z1 : Equiv.Perm (Fin n)) :
    Subgroup.closure {g | g ∈ gS ++ [z1]} =
      Subgroup.closure (((Subgroup.closure {g | g ∈ gS}) : Set (Equiv.Perm (Fin n))) ∪ {z1}) := by
  have h1 : {g : Equiv.Perm (Fin n) | g ∈ gS ++ [z1]} = {g | g ∈ gS} ∪ {z1} := by
    ext g
    simp [or_comm]
  rw [h1, ← closure_closure_union]

/-- **The `ψ`-conditions of `ModelOK`**, from the checks of the model search. -/
theorem modelOK_psi {gS gA : List (Equiv.Perm (Fin n))} {z1 z0 : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e)
    (hSleA : ∀ s, memGenP gS s = true → memGenP gA s = true)
    (hSnorm : ((Subgroup.closure {g | g ∈ gS}).subgroupOf
      (Subgroup.closure {g | g ∈ gA})).Normal)
    (hpow : memGenP (gS ++ [z1]) (z0 ^ e) = true)
    (hlt : ∀ j : ℕ, 0 < j → j < e → memGenP (gS ++ [z1]) (z0 ^ j) = false)
    (hz1A : memGenP gA z1 = true)
    (hz0A : memGenP gA z0 = true)
    (hconj : ∀ g, memGenP (gS ++ [z1]) g = true → ∀ a, memGenP gA a = true →
      memGenP (gS ++ [z1]) (a * g * a⁻¹) = true)
    (hcoset : ∀ x, memGenP gA x = true → ∃ j < e, memGenP (gS ++ [z1]) (x * (z0 ^ j)⁻¹) = true) :
    (1 ≤ e) ∧
    (∀ x, memGenP gA x = true → ∀ y, memGenP gA y = true →
      psiFun (gS ++ [z1]) z0 e (x * y) =
        psiFun (gS ++ [z1]) z0 e x + psiFun (gS ++ [z1]) z0 e y) ∧
    (∀ s, memGenP gS s = true → psiFun (gS ++ [z1]) z0 e s = 0) ∧
    (memGenP gA z1 = true ∧ psiFun (gS ++ [z1]) z0 e z1 = 0 ∧
      ∀ x, memGenP gA x = true → psiFun (gS ++ [z1]) z0 e x = 0 →
        ∃ j : ℤ, memGenP gS (x * (z1 ^ j)⁻¹) = true) := by
  have hSA : Subgroup.closure {g | g ∈ gS} ≤ Subgroup.closure {g | g ∈ gA} :=
    (Subgroup.closure_le _).2 fun g hg => (memGenP_iff.1 (hSleA g (memGenP_of_mem hg)))
  have hz1S : memGenP (gS ++ [z1]) z1 = true :=
    memGenP_of_mem (l := gS ++ [z1]) (List.mem_append_right _ (List.mem_singleton_self z1))
  refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact psiFun_add he hpow hlt hz0A hconj (hcoset x hx) (hcoset y hy)
  · intro s hs
    exact psiFun_eq_zero_of_mem he (memGenP_of_le (l := gS) (l' := gS ++ [z1])
      (fun a ha => List.mem_append_left _ ha) hs)
  · exact hz1A
  · exact psiFun_eq_zero_of_mem he hz1S
  · intro x hx hx0
    have hmem : memGenP (gS ++ [z1]) x = true :=
      memGenP_of_psiFun_eq_zero he (hcoset x hx) hx0
    have hxcl : x ∈ Subgroup.closure
        (((Subgroup.closure {g | g ∈ gS}) : Set (Equiv.Perm (Fin n))) ∪ {z1}) := by
      rw [← closure_append_singleton]
      exact memGenP_iff.1 hmem
    obtain ⟨j, hj⟩ := normal_form hSA hSnorm (memGenP_iff.1 hz1A) x hxcl
    exact ⟨j, memGenP_iff.2 hj⟩

end GaloisGroups.E2E.OuterSubs
