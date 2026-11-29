import GaloisGroups.JohnsonOrbital

/-!
# Lemma 3.1 (b): transitivity on pairs of `k`-sets

`Sym(α)` acts on pairs `(S, S')` of finite subsets of a finite set `α` by images.

* `exists_perm_comp_eq`: two maps `c, c' : α → β` whose fibres have the same sizes differ by a
  permutation, `c' ∘ σ = c`.
* `exists_perm_smul_pair`: if `|S| = |T|`, `|S'| = |T'|` and `|S ∩ S'| = |T ∩ T'|`, some permutation
  maps `(S, S')` to `(T, T')` (colour each point by whether it lies in `S` and in `S'`).
* `exists_alternating_smul_pair`: if moreover `S ∪ S'` misses at least two points, an even
  permutation does (with `exists_even_pair` of `JohnsonOrbital.lean`).
* `johnson_pair_alternating`: for `k`-sets with `|S ∩ S'| = |T ∩ T'| = k - 1` and `k + 3 ≤ m`, the
  alternating group maps `(S, S')` to `(T, T')`; this is the step of Lemma 3.1 (b) for `A_m`.
* `exists_perm_smul_finset`, `exists_alternating_smul_finset`: the same for single sets, i.e.
  transitivity of `S_m`, and of `A_m` when `k + 2 ≤ m`, on `k`-sets.
-/

namespace GaloisGroups

open Equiv Finset

open scoped Pointwise

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Two maps with fibres of the same sizes differ by a permutation of the source. -/
theorem exists_perm_comp_eq {β : Type*} [DecidableEq β] (c c' : α → β)
    (h : ∀ b, Fintype.card {x // c x = b} = Fintype.card {x // c' x = b}) :
    ∃ σ : Perm α, ∀ x, c' (σ x) = c x := by
  let e : ∀ b, {x // c x = b} ≃ {x // c' x = b} := fun b => Fintype.equivOfCardEq (h b)
  let σ : Perm α := ((Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight e)).trans
    (Equiv.sigmaFiberEquiv c')
  exact ⟨σ, fun x => (e (c x) ⟨x, rfl⟩).2⟩

/-- The colour of `x` for the pair `(S, S')`: whether `x ∈ S` and whether `x ∈ S'`. -/
def pairColour (S S' : Finset α) (x : α) : Bool × Bool := (decide (x ∈ S), decide (x ∈ S'))

theorem filter_pairColour (S S' : Finset α) :
    (univ.filter fun x => pairColour S S' x = (true, true)) = S ∩ S' ∧
      (univ.filter fun x => pairColour S S' x = (true, false)) = S \ S' ∧
      (univ.filter fun x => pairColour S S' x = (false, true)) = S' \ S ∧
      (univ.filter fun x => pairColour S S' x = (false, false)) = (S ∪ S')ᶜ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp [pairColour]
  · ext x
    simp [pairColour]
  · ext x
    simp [pairColour, and_comm]
  · ext x
    simp [pairColour]

omit [Fintype α] [DecidableEq α] in
private theorem perm_apply_inv'' (σ : Perm α) (y : α) : σ (σ⁻¹ y) = y :=
  Equiv.Perm.eq_inv_iff_eq.mp rfl

omit [Fintype α] in
theorem perm_smul_finset_eq {σ : Perm α} {A B : Finset α} (h : ∀ x, x ∈ A ↔ σ x ∈ B) :
    σ • A = B := by
  ext y
  rw [Finset.mem_smul_finset]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).mp hx
  · intro hy
    refine ⟨σ⁻¹ y, (h _).mpr ?_, perm_apply_inv'' σ y⟩
    rw [perm_apply_inv'']
    exact hy

/-- **`S_m` is transitive on pairs with given sizes and intersection size.** -/
theorem exists_perm_smul_pair {S S' T T' : Finset α} (hS : #S = #T) (hS' : #S' = #T')
    (hI : #(S ∩ S') = #(T ∩ T')) : ∃ σ : Perm α, σ • (S, S') = (T, T') := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq (pairColour S S') (pairColour T T') (by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    obtain ⟨h1, h2, h3, h4⟩ := filter_pairColour S S'
    obtain ⟨k1, k2, k3, k4⟩ := filter_pairColour T T'
    rcases b with ⟨_ | _, _ | _⟩
    · rw [h4, k4, Finset.card_compl, Finset.card_compl]
      have e1 := Finset.card_union_add_card_inter S S'
      have e2 := Finset.card_union_add_card_inter T T'
      omega
    · rw [h3, k3]
      have e1 := Finset.card_sdiff_add_card_inter S' S
      have e2 := Finset.card_sdiff_add_card_inter T' T
      rw [Finset.inter_comm] at e1 e2
      omega
    · rw [h2, k2]
      have e1 := Finset.card_sdiff_add_card_inter S S'
      have e2 := Finset.card_sdiff_add_card_inter T T'
      omega
    · rw [h1, k1]
      exact hI)
  have hmem : ∀ x, (x ∈ S ↔ σ x ∈ T) ∧ (x ∈ S' ↔ σ x ∈ T') := by
    intro x
    have h := hσ x
    simp only [pairColour, Prod.mk.injEq, decide_eq_decide] at h
    exact ⟨h.1.symm, h.2.symm⟩
  refine ⟨σ, ?_⟩
  rw [Prod.smul_mk, perm_smul_finset_eq fun x => (hmem x).1,
    perm_smul_finset_eq fun x => (hmem x).2]

/-- **`A_m` is transitive on pairs with given sizes and intersection size** when the union misses
at least two points. -/
theorem exists_alternating_smul_pair {S S' T T' : Finset α} (hS : #S = #T) (hS' : #S' = #T')
    (hI : #(S ∩ S') = #(T ∩ T')) (h2 : #(S ∪ S') + 2 ≤ Fintype.card α) :
    ∃ τ ∈ alternatingGroup α, τ • (S, S') = (T, T') := by
  obtain ⟨σ, hσ⟩ := exists_perm_smul_pair hS hS' hI
  exact exists_even_pair h2 hσ

/-- **Lemma 3.1 (b), the step for `A_m`.** For `k`-sets with `|S ∩ S'| = |T ∩ T'| = k - 1` and
`m ≥ k + 3`, an even permutation maps `(S, S')` to `(T, T')`. -/
theorem johnson_pair_alternating {k : ℕ} {S S' T T' : Finset α} (hS : #S = k) (hS' : #S' = k)
    (hT : #T = k) (hT' : #T' = k) (hI : #(S ∩ S') + 1 = k) (hJ : #(T ∩ T') + 1 = k)
    (hm : k + 3 ≤ Fintype.card α) : ∃ τ ∈ alternatingGroup α, τ • (S, S') = (T, T') := by
  have hU := Finset.card_union_add_card_inter S S'
  exact exists_alternating_smul_pair (by omega) (by omega) (by omega) (by omega)

/-- **`S_m` is transitive on `k`-sets.** -/
theorem exists_perm_smul_finset {S T : Finset α} (h : #S = #T) : ∃ σ : Perm α, σ • S = T := by
  obtain ⟨σ, hσ⟩ := exists_perm_smul_pair (S' := S) (T' := T) h h (by rw [inter_self, inter_self, h])
  exact ⟨σ, congrArg Prod.fst hσ⟩

/-- **`A_m` is transitive on `k`-sets** when `k + 2 ≤ m`. -/
theorem exists_alternating_smul_finset {S T : Finset α} (h : #S = #T)
    (h2 : #S + 2 ≤ Fintype.card α) : ∃ τ ∈ alternatingGroup α, τ • S = T := by
  obtain ⟨σ, hσ⟩ := exists_perm_smul_finset h
  exact exists_even_finset h2 hσ

end GaloisGroups
