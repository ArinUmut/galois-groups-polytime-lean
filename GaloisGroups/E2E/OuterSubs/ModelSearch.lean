import GaloisGroups.E2E.OuterSubs.ModelOK

/-!
# The model search: specification of `findModel`

`findModel` searches a pair `(z₁, z₀)` of elements of `A = ⟨gA⟩` with `A₁ = ⟨gS, z₁⟩` normal in `A`,
`A = ⟨A₁, z₀⟩` and `z₀` of finite order modulo `A₁`. This file proves:

* `normCheck` / `genCheck` are the Boolean forms of the corresponding pointwise conditions;
* `normal_of_normCheck`: the normality check gives `A₁ ⊴ A`;
* `findModel_exists`: an admissible pair makes the search succeed;
* `findModel_spec`: every result of the search comes from an admissible pair;
* `A_eq_closure_genCheck`: the generation check gives `A = ⟨A₁, z₀⟩`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg

variable {n : ℕ}

theorem normCheck_eq_true {gS gA : List (Equiv.Perm (Fin n))} {z1 : Equiv.Perm (Fin n)} :
    normCheck gS gA z1 = true ↔
      ∀ a, a ∈ gA → ∀ g, g ∈ gS ++ [z1] → memGenP (gS ++ [z1]) (a * g * a⁻¹) = true := by
  unfold normCheck
  rw [List.all_eq_true]
  constructor
  · intro h a ha g hg
    exact List.all_eq_true.1 (h a ha) g hg
  · intro h a ha
    exact List.all_eq_true.2 fun g hg => h a ha g hg

theorem genCheck_eq_true {gS gA : List (Equiv.Perm (Fin n))} {z1 z0 : Equiv.Perm (Fin n)} :
    genCheck gS gA z1 z0 = true ↔
      ∀ g, g ∈ gA → memGenP (gS ++ [z1, z0]) g = true := by
  unfold genCheck
  rw [List.all_eq_true]

/-- Conjugation by an element normalizing the generators normalizes the closure. -/
theorem conj_mem_closure {s : Set (Equiv.Perm (Fin n))} {a : Equiv.Perm (Fin n)}
    (h : ∀ x ∈ s, a * x * a⁻¹ ∈ Subgroup.closure s) :
    ∀ x ∈ Subgroup.closure s, a * x * a⁻¹ ∈ Subgroup.closure s := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact h y hy
  | one => simp
  | mul y z hy hz ihy ihz =>
    rw [show a * (y * z) * a⁻¹ = (a * y * a⁻¹) * (a * z * a⁻¹) by group]
    exact Subgroup.mul_mem _ ihy ihz
  | inv y hy ihy =>
    rw [show a * y⁻¹ * a⁻¹ = (a * y * a⁻¹)⁻¹ by group]
    exact Subgroup.inv_mem _ ihy

/-- The normality check gives `A₁ ⊴ A`. -/
theorem normal_of_normCheck {gS gA : List (Equiv.Perm (Fin n))} {z1 : Equiv.Perm (Fin n)}
    (hSleA : ∀ s, s ∈ gS → memGenP gA s = true)
    (hz1A : memGenP gA z1 = true) (hn : normCheck gS gA z1 = true) :
    ((Subgroup.closure {g | g ∈ gS ++ [z1]}).subgroupOf
      (Subgroup.closure {g | g ∈ gA})).Normal := by
  set A1 : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {g | g ∈ gS ++ [z1]} with hA1
  set A : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {g | g ∈ gA} with hA
  have hA1A : A1 ≤ A := by
    rw [hA1, hA, Subgroup.closure_le]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact memGenP_iff.1 (hSleA x hx)
    · have hxz : x = z1 := by simpa using hx
      subst hxz
      exact memGenP_iff.1 hz1A
  -- a generator of `A` conjugates `A₁` into itself
  have hgen : ∀ a, a ∈ gA → ∀ x ∈ A1, a * x * a⁻¹ ∈ A1 := by
    intro a ha x hx
    refine conj_mem_closure (s := {g | g ∈ gS ++ [z1]}) ?_ x ?_
    · intro y hy
      exact memGenP_iff.1 (normCheck_eq_true.1 hn a ha y hy)
    · exact hx
  have hmap : ∀ a, a ∈ gA → A1.map (MulAut.conj a).toMonoidHom = A1 := by
    intro a ha
    have hle : A1.map (MulAut.conj a).toMonoidHom ≤ A1 := by
      rintro y ⟨x, hx, rfl⟩
      simpa [MulAut.conj_apply] using hgen a ha x hx
    have hcard : Nat.card A1 ≤ Nat.card (A1.map (MulAut.conj a).toMonoidHom) := by
      rw [Subgroup.card_map_of_injective (MulAut.conj a).injective]
    exact Subgroup.eq_of_le_of_card_ge hle hcard
  have hA_le_N : A ≤ Subgroup.normalizer A1 := by
    rw [hA, Subgroup.closure_le]
    intro a ha
    change a ∈ Subgroup.normalizer A1
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      exact hgen a ha x hx
    · intro hx
      have hxa : (MulAut.conj a) x ∈ A1.map (MulAut.conj a).toMonoidHom := by
        rw [hmap a ha]
        exact hx
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hxa
      have : y = x := (MulAut.conj a).injective hyx
      rwa [this] at hy
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hA1A).2 hA_le_N

/-- An admissible pair makes `findModel` succeed. -/
theorem findModel_exists {gS gA : List (Equiv.Perm (Fin n))} {z1 z0 : Equiv.Perm (Fin n)}
    (hz1 : z1 ∈ modelCandidates gA) (hz0 : z0 ∈ modelCandidates gA)
    (hn : normCheck gS gA z1 = true) (hg : genCheck gS gA z1 z0 = true)
    (he : 0 < modOrderP (gS ++ [z1]) z0) :
    ∃ M, findModel gS gA = some M := by
  unfold findModel
  exact Option.isSome_iff_exists.1 (by
    rw [List.findSome?_isSome_iff]
    refine ⟨z1, hz1, ?_⟩
    rw [if_pos hn]
    rw [List.findSome?_isSome_iff]
    refine ⟨z0, hz0, ?_⟩
    dsimp only
    rw [if_pos]
    · exact Option.isSome_some
    · simp [he, hg])

/-- Every result of `findModel` comes from an admissible pair. -/
theorem findModel_spec {gS gA : List (Equiv.Perm (Fin n))} {M : OuterModel n}
    (h : findModel gS gA = some M) :
    ∃ z1 z0 : Equiv.Perm (Fin n),
      z1 ∈ modelCandidates gA ∧ z0 ∈ modelCandidates gA ∧ normCheck gS gA z1 = true ∧
        genCheck gS gA z1 z0 = true ∧ 0 < modOrderP (gS ++ [z1]) z0 ∧
        M = ⟨gS, modOrderP (gS ++ [z1]) z0,
          psiFun (gS ++ [z1]) z0 (modOrderP (gS ++ [z1]) z0)⟩ := by
  unfold findModel at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, z1, l₂, hlist, hz1, -⟩ := h
  have hz1mem : z1 ∈ modelCandidates gA := by
    rw [hlist]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  by_cases hn : normCheck gS gA z1 = true
  · rw [if_pos hn] at hz1
    rw [List.findSome?_eq_some_iff] at hz1
    obtain ⟨l₁', z0, l₂', hlist', hz0, -⟩ := hz1
    have hz0mem : z0 ∈ modelCandidates gA := by
      rw [hlist']
      exact List.mem_append_right _ (List.mem_cons_self ..)
    by_cases hc : (decide (0 < modOrderP (gS ++ [z1]) z0) &&
        genCheck gS gA z1 z0) = true
    · rw [if_pos hc] at hz0
      have hc' := hc
      rw [Bool.and_eq_true] at hc'
      obtain ⟨hpos, hgen⟩ := hc'
      have hpos' : 0 < modOrderP (gS ++ [z1]) z0 := by simpa using hpos
      simp only [Option.some.injEq] at hz0
      exact ⟨z1, z0, hz1mem, hz0mem, hn, hgen, hpos', hz0.symm⟩
    · rw [if_neg hc] at hz0
      simp at hz0
  · rw [if_neg hn] at hz1
    simp at hz1

/-- The generation check gives `A = ⟨A₁, z₀⟩`. -/
theorem closure_eq_of_genCheck {gS gA : List (Equiv.Perm (Fin n))} {z1 z0 : Equiv.Perm (Fin n)}
    (hSleA : ∀ s, s ∈ gS → memGenP gA s = true)
    (hz1A : memGenP gA z1 = true) (hz0A : memGenP gA z0 = true)
    (hg : genCheck gS gA z1 z0 = true) :
    Subgroup.closure {g | g ∈ gA} =
      Subgroup.closure (((Subgroup.closure {g | g ∈ gS ++ [z1]}) : Set (Equiv.Perm (Fin n))) ∪
        {z0}) := by
  set A : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {g | g ∈ gA} with hA
  set A1 : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {g | g ∈ gS ++ [z1]} with hA1
  have hB : Subgroup.closure (((A1 : Set (Equiv.Perm (Fin n))) ∪ {z0})) =
      Subgroup.closure {g | g ∈ gS ++ [z1, z0]} := by
    rw [hA1]
    have hlist : gS ++ [z1, z0] = (gS ++ [z1]) ++ [z0] := by simp
    rw [hlist]
    exact (closure_append_singleton (gS ++ [z1]) z0).symm
  have hA1A : A1 ≤ A := by
    rw [hA1, hA, Subgroup.closure_le]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact memGenP_iff.1 (hSleA x hx)
    · have hxz : x = z1 := by simpa using hx
      subst hxz
      exact memGenP_iff.1 hz1A
  have hz0A' : z0 ∈ A := memGenP_iff.1 hz0A
  apply le_antisymm
  · rw [hA, Subgroup.closure_le]
    intro g hg'
    rw [hB]
    exact memGenP_iff.1 (genCheck_eq_true.1 hg g hg')
  · refine (Subgroup.closure_le _).2 ?_
    rintro x (hx | hx)
    · exact hA1A hx
    · have hxz : x = z0 := by simpa using hx
      subst hxz
      exact hz0A'

/-- Reduce a coset exponent modulo the order `e` of `z₀` modulo `A₁`. -/
theorem coset_reduce {A1 : Subgroup (Equiv.Perm (Fin n))} {z0 : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) (hze : z0 ^ e ∈ A1) {x : Equiv.Perm (Fin n)} {k : ℤ}
    (hk : x * (z0 ^ k)⁻¹ ∈ A1) :
    ∃ j : ℕ, j < e ∧ x * (z0 ^ j)⁻¹ ∈ A1 := by
  set r : ℤ := k % (e : ℤ) with hr
  have hne : (e : ℤ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 he
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg k hne
  have hr_lt : r < (e : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast he)
  have hkdecomp : k = r + (e : ℤ) * (k / (e : ℤ)) := by
    have h := Int.emod_add_mul_ediv k (e : ℤ)
    linarith
  have hzpow : z0 ^ k = z0 ^ r * (z0 ^ e) ^ (k / (e : ℤ)) := by
    calc z0 ^ k = z0 ^ (r + (e : ℤ) * (k / (e : ℤ))) :=
        congrArg (fun t : ℤ => z0 ^ t) hkdecomp
      _ = z0 ^ r * z0 ^ ((e : ℤ) * (k / (e : ℤ))) :=
        zpow_add z0 r ((e : ℤ) * (k / (e : ℤ)))
      _ = z0 ^ r * (z0 ^ e) ^ (k / (e : ℤ)) := by rw [zpow_mul, zpow_natCast]
  have hq : (z0 ^ e) ^ (k / (e : ℤ)) ∈ A1 := A1.zpow_mem hze _
  have hxr : x * (z0 ^ r)⁻¹ = (x * (z0 ^ k)⁻¹) * (z0 ^ e) ^ (k / (e : ℤ)) := by
    rw [hzpow, mul_inv_rev]
    group
  have hrz : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  refine ⟨r.toNat, ?_, ?_⟩
  · have : (r.toNat : ℤ) < (e : ℤ) := by rwa [hrz]
    exact_mod_cast this
  · have hxr' : x * (z0 ^ r.toNat)⁻¹ = x * (z0 ^ r)⁻¹ := by
      rw [show z0 ^ r.toNat = z0 ^ r from by rw [← zpow_natCast, hrz]]
    rw [hxr', hxr]
    exact A1.mul_mem hk hq

/-- Every element of `A` is `s z₀^j` with `j < e`; the coset exponent reduction. -/
theorem exists_coset_rep {gS gA : List (Equiv.Perm (Fin n))} {z1 z0 : Equiv.Perm (Fin n)}
    {e : ℕ}
    (hSleA : ∀ s, s ∈ gS → memGenP gA s = true)
    (hz1A : memGenP gA z1 = true) (hz0A : memGenP gA z0 = true)
    (hgen : genCheck gS gA z1 z0 = true)
    (hnorm : ((Subgroup.closure {g | g ∈ gS ++ [z1]}).subgroupOf
      (Subgroup.closure {g | g ∈ gA})).Normal)
    (hpow : memGenP (gS ++ [z1]) (z0 ^ e) = true) (he : 0 < e) :
    ∀ x, memGenP gA x = true → ∃ j : ℕ, j < e ∧ memGenP (gS ++ [z1]) (x * (z0 ^ j)⁻¹) = true := by
  intro x hx
  set A1 : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {g | g ∈ gS ++ [z1]} with hA1
  set A : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {g | g ∈ gA} with hA
  have hA1A : A1 ≤ A := by
    rw [hA1, hA, Subgroup.closure_le]
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact memGenP_iff.1 (hSleA y hy)
    · have hyz : y = z1 := by simpa using hy
      subst hyz
      exact memGenP_iff.1 hz1A
  have hAeq := closure_eq_of_genCheck hSleA hz1A hz0A hgen
  have hxA : x ∈ A := memGenP_iff.1 hx
  rw [hA] at hxA
  have hxcl : x ∈ Subgroup.closure ((A1 : Set (Equiv.Perm (Fin n))) ∪ {z0}) := by
    rw [← hAeq]
    exact hxA
  obtain ⟨k, hk⟩ := normal_form hA1A hnorm (memGenP_iff.1 hz0A) x hxcl
  obtain ⟨j, hj, hjmem⟩ := coset_reduce he (memGenP_iff.1 hpow) hk
  exact ⟨j, hj, memGenP_iff.2 hjmem⟩

/-- The ψ-conditions of `ModelOK`, from the data of a model search: normality and generation checks
and the order `e` of `z₀` modulo `A₁`. The `z` of the kernel is `z₁`. -/
theorem modelOK_psi_data {gS gA : List (Equiv.Perm (Fin n))} {z1 z0 : Equiv.Perm (Fin n)}
    {e : ℕ}
    (hSleA : ∀ s, s ∈ gS → memGenP gA s = true)
    (hSnorm : ((Subgroup.closure {g | g ∈ gS}).subgroupOf
      (Subgroup.closure {g | g ∈ gA})).Normal)
    (hz1A : memGenP gA z1 = true) (hz0A : memGenP gA z0 = true)
    (hnorm : normCheck gS gA z1 = true) (hgen : genCheck gS gA z1 z0 = true)
    (he : 0 < e) (hpow : memGenP (gS ++ [z1]) (z0 ^ e) = true)
    (hmin : ∀ j : ℕ, 0 < j → j < e → memGenP (gS ++ [z1]) (z0 ^ j) = false) :
    (1 ≤ e) ∧
    (∀ x, memGenP gA x = true → ∀ y, memGenP gA y = true →
      psiFun (gS ++ [z1]) z0 e (x * y) =
        psiFun (gS ++ [z1]) z0 e x + psiFun (gS ++ [z1]) z0 e y) ∧
    (∀ s, memGenP gS s = true → psiFun (gS ++ [z1]) z0 e s = 0) ∧
    (memGenP gA z1 = true ∧ psiFun (gS ++ [z1]) z0 e z1 = 0 ∧
      ∀ x, memGenP gA x = true → psiFun (gS ++ [z1]) z0 e x = 0 →
        ∃ j : ℤ, memGenP gS (x * (z1 ^ j)⁻¹) = true) := by
  have hA1norm := normal_of_normCheck hSleA hz1A hnorm
  have hA1A : Subgroup.closure {g | g ∈ gS ++ [z1]} ≤ Subgroup.closure {g | g ∈ gA} := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact memGenP_iff.1 (hSleA x hx)
    · have hxz : x = z1 := by simpa using hx
      subst hxz
      exact memGenP_iff.1 hz1A
  haveI := hA1norm
  have hconj : ∀ g, memGenP (gS ++ [z1]) g = true → ∀ a, memGenP gA a = true →
      memGenP (gS ++ [z1]) (a * g * a⁻¹) = true := by
    intro g hg a ha
    exact memGenP_iff.2 (conj_mem_of_normal hA1A (memGenP_iff.1 ha) (memGenP_iff.1 hg))
  have hcoset := exists_coset_rep hSleA hz1A hz0A hgen hA1norm hpow he
  have hSleA' : ∀ s, memGenP gS s = true → memGenP gA s = true := by
    intro s hs
    rw [memGenP_iff] at hs ⊢
    exact (Subgroup.closure_le _).2 (fun x hx => memGenP_iff.1 (hSleA x hx)) hs
  exact modelOK_psi he hSleA' hSnorm hpow hmin hz1A hz0A hconj hcoset

end GaloisGroups.E2E.OuterSubs
