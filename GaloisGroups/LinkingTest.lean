import Mathlib

/-!
# The linking test (Lemma 3.5 of the paper)

* `centralizer_alternating_trivial`: for `m ≥ 4`, a permutation commuting with every element of the
  alternating group is the identity.
* `linked_components_conj`: if a pair `(σ, σ')` normalizes the diagonal `{(t, π t π⁻¹) : t ∈ A_m}`
  of `A_m × A_m`, then `σ' = π σ π⁻¹`.
* `linked_fixes`: consequently, if `σ` fixes `x` then `σ'` fixes `π x`.

So when two coordinates of a Cameron group are linked by an inner automorphism, the stabilizer of a
point in one coordinate fixes a point in the other. The test of Lemma 3.5 detects this as a linear
factor.
-/

namespace GaloisGroups

open Equiv

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **The centralizer of `A_m` in `S_m` is trivial for `m ≥ 4`.** -/
theorem centralizer_alternating_trivial (h4 : 4 ≤ Fintype.card α) {g : Perm α}
    (hg : ∀ t ∈ alternatingGroup α, g * t = t * g) : g = 1 := by
  ext x
  simp only [Perm.coe_one, id_eq]
  by_contra hx
  have hcard : 1 < ((Finset.univ.erase x).erase (g x)).card := by
    have h2 : g x ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
    omega
  obtain ⟨z, hz, w, hw, hzw⟩ := Finset.one_lt_card.1 hcard
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz hw
  -- `c = (x w z)` is a 3-cycle, so it lies in `A_m`
  have hcA : swap x z * swap x w ∈ alternatingGroup α := by
    rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap (Ne.symm hz.2),
      Perm.sign_swap (Ne.symm hw.2)]
    decide
  have key := congrArg (fun f : Perm α => f x) (hg _ hcA)
  simp only [Perm.mul_apply] at key
  have hcx : swap x z (swap x w x) = w := by
    rw [swap_apply_left, swap_apply_of_ne_of_ne hw.2 (Ne.symm hzw)]
  have hcg : swap x z (swap x w (g x)) = g x := by
    rw [swap_apply_of_ne_of_ne hx (Ne.symm hw.1), swap_apply_of_ne_of_ne hx (Ne.symm hz.1)]
  rw [hcx, hcg] at key
  exact hw.2 (g.injective key)

/-- **Linked coordinates.** If `σ' (π t π⁻¹) σ'⁻¹ = π (σ t σ⁻¹) π⁻¹` for all `t ∈ A_m`, that is, if
`(σ, σ')` normalizes the diagonal `{(t, π t π⁻¹)}`, then `σ' = π σ π⁻¹` (`m ≥ 4`). -/
theorem linked_components_conj (h4 : 4 ≤ Fintype.card α) {π σ σ' : Perm α}
    (h : ∀ t ∈ alternatingGroup α, σ' * (π * t * π⁻¹) * σ'⁻¹ = π * (σ * t * σ⁻¹) * π⁻¹) :
    σ' = π * σ * π⁻¹ := by
  have hcen : ∀ t ∈ alternatingGroup α,
      (σ⁻¹ * π⁻¹ * σ' * π) * t = t * (σ⁻¹ * π⁻¹ * σ' * π) := by
    intro t ht
    calc (σ⁻¹ * π⁻¹ * σ' * π) * t
        = σ⁻¹ * π⁻¹ * (σ' * (π * t * π⁻¹) * σ'⁻¹) * σ' * π := by group
      _ = σ⁻¹ * π⁻¹ * (π * (σ * t * σ⁻¹) * π⁻¹) * σ' * π := by rw [h t ht]
      _ = t * (σ⁻¹ * π⁻¹ * σ' * π) := by group
  have h1 := centralizer_alternating_trivial h4 hcen
  calc σ' = π * σ * (σ⁻¹ * π⁻¹ * σ' * π) * π⁻¹ := by group
    _ = π * σ * π⁻¹ := by rw [h1]; group

/-- If `σ` fixes `x`, its linked partner `σ'` fixes `π x`. -/
theorem linked_fixes (h4 : 4 ≤ Fintype.card α) {π σ σ' : Perm α}
    (h : ∀ t ∈ alternatingGroup α, σ' * (π * t * π⁻¹) * σ'⁻¹ = π * (σ * t * σ⁻¹) * π⁻¹)
    {x : α} (hx : σ x = x) : σ' (π x) = π x := by
  rw [linked_components_conj h4 h]
  simp [Perm.mul_apply, hx]

end GaloisGroups
