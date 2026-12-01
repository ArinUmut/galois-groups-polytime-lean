import GaloisGroups.E2E.OuterSubs.ModelSearch
import GaloisGroups.E2E.OuterSubs.PolyClosure

/-!
# Assembly of the model data

The ψ-conditions of `ModelOK` for the model `modelOf gS gA`, from the search specification
(`findModel_spec`) and the order `e` of `z₀` modulo `A₁`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg

variable {n : ℕ}

/-- Every element of the polynomial candidate set lies in the generated group. -/
theorem mem_modelCandidates {gA : List (Perm (Fin n))} {x : Perm (Fin n)}
    (hx : x ∈ modelCandidates gA) : memGenP gA x = true := by
  rw [memGenP_iff]
  unfold modelCandidates at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact Subgroup.one_mem _
  · have hsub : ∀ y ∈ symmP gA, y ∈ Subgroup.closure {g | g ∈ gA} := by
      intro y hy
      rw [mem_symmP] at hy
      rcases hy with hy | hy
      · exact Subgroup.subset_closure hy
      · have := Subgroup.inv_mem _ (Subgroup.subset_closure (k := {g | g ∈ gA}) hy)
        simpa using this
    rcases List.mem_append.1 hx with hx | hx
    · exact hsub x hx
    · obtain ⟨a, ha, hx2⟩ := List.mem_flatMap.1 hx
      obtain ⟨b, hb, hxb⟩ := List.mem_map.1 hx2
      rw [← hxb]
      exact Subgroup.mul_mem _ (hsub a ha) (hsub b hb)

/-- **The ψ-conditions of `ModelOK` for the model found by `findModel`.** The group `A` is
`⟨gA⟩`, the subgroup `S = ⟨gS⟩` is normal in it, and `z` is the `z₁` of the found admissible pair. -/
theorem findModel_psi_spec {gS gA : List (Perm (Fin n))} {M : OuterModel n}
    (hM : findModel gS gA = some M)
    (hSleA : ∀ s, s ∈ gS → memGenP gA s = true)
    (hSnorm : ((Subgroup.closure {g | g ∈ gS}).subgroupOf
      (Subgroup.closure {g | g ∈ gA})).Normal) :
    (1 ≤ M.e) ∧
    (∀ x, memGenP gA x = true → ∀ y, memGenP gA y = true →
      M.psi (x * y) = M.psi x + M.psi y) ∧
    (∀ s, memGenP gS s = true → M.psi s = 0) ∧
    (∃ z : Perm (Fin n), memGenP gA z = true ∧ M.psi z = 0 ∧
      ∀ x, memGenP gA x = true → M.psi x = 0 →
        ∃ j : ℤ, memGenP gS (x * (z ^ j)⁻¹) = true) := by
  obtain ⟨z1, z0, hz1, hz0, hnorm, hgen, he, hMe⟩ := findModel_spec hM
  have hz1A : memGenP gA z1 = true := mem_modelCandidates hz1
  have hz0A : memGenP gA z0 = true := mem_modelCandidates hz0
  have hMpsi : M.psi = psiFun (gS ++ [z1]) z0 M.e := by
    rw [hMe]
  have hMe' : M.e = modOrderP (gS ++ [z1]) z0 := by rw [hMe]
  -- the subgroup `A₁ = genGroup (gS ++ [z1])` and its normality in `A = genGroup gA`
  set A := Subgroup.closure {g | g ∈ gA} with hA
  set A1 := Subgroup.closure {g | g ∈ gS ++ [z1]} with hA1
  have hA1A : A1 ≤ A := by
    rw [hA1, hA, Subgroup.closure_le]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact memGenP_iff.1 (hSleA x hx)
    · have hxz : x = z1 := by simpa using hx
      subst hxz
      exact memGenP_iff.1 hz1A
  have hA1norm : (A1.subgroupOf A).Normal := by
    rw [hA1, hA]
    exact normal_of_normCheck hSleA hz1A hnorm
  have hz0A' : z0 ∈ A := memGenP_iff.1 hz0A
  -- the exponent is positive and satisfies the power and minimality conditions
  have hpow_mem : z0 ^ modOrderP (gS ++ [z1]) z0 ∈ A1 :=
    modOrderP_pow_mem hA1A hz0A' hA1norm
  have hpow : memGenP (gS ++ [z1]) (z0 ^ modOrderP (gS ++ [z1]) z0) = true :=
    memGenP_iff.2 hpow_mem
  have hmin : ∀ j : ℕ, 0 < j → j < modOrderP (gS ++ [z1]) z0 →
      memGenP (gS ++ [z1]) (z0 ^ j) = false := by
    intro j hj hjlt
    by_contra hnot
    have htrue : memGenP (gS ++ [z1]) (z0 ^ j) = true := by
      cases h : memGenP (gS ++ [z1]) (z0 ^ j) <;> simp_all
    have hjmem : z0 ^ j ∈ A1 := memGenP_iff.1 htrue
    have hdvd : modOrderP (gS ++ [z1]) z0 ∣ j :=
      modOrderP_dvd_of_pow_mem hA1A hz0A' hA1norm hjmem
    exact Nat.not_dvd_of_pos_of_lt hj hjlt hdvd
  have hdata := modelOK_psi_data hSleA hSnorm hz1A hz0A hnorm hgen he hpow hmin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMe']
    exact hdata.1
  · rw [hMpsi, hMe']
    exact hdata.2.1
  · rw [hMpsi, hMe']
    exact hdata.2.2.1
  · rw [hMpsi, hMe']
    exact ⟨z1, hdata.2.2.2.1, hdata.2.2.2.2.1, hdata.2.2.2.2.2⟩

end GaloisGroups.E2E.OuterSubs
