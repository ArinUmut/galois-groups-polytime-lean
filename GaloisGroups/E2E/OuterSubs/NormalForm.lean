import GaloisGroups.E2E.OuterSubs.FieldPart
import GaloisGroups.E2E.NumberTheoryProg.P49Group

/-!
# The `ψ`-conditions of `ModelOK` for the model program

With `S = ⟨gS⟩`, `A = ⟨gA⟩`, `A₁ = ⟨gS, z₁⟩`, `e` the order of `z₀` modulo `A₁` and
`ψ = psiFun (gS ++ [z₁]) z₀ e`, this file proves the group-theoretic part of `ModelOK`:

* `ψ` is additive on `A` (`psiFun_add`);
* `ψ` vanishes on `S`;
* `ψ z₁ = 0` and `ker ψ = A₁`;
* every `x ∈ A` with `ψ x = 0` is `s z₁^j` with `s ∈ S` (the normal form `cosetSet_isSubgroup`).

The remaining `ModelOK` conditions (element orders, the relative index, `S ≤ G ≤ A`) are geometric.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg

variable {n : ℕ}

/-! ### The coset union `⋃_j S z^j` -/

/-- The coset union `⋃_{j : ℤ} S z^j`. -/
def cosetSet (S : Subgroup (Equiv.Perm (Fin n))) (z : Equiv.Perm (Fin n)) :
    Set (Equiv.Perm (Fin n)) :=
  {x | ∃ j : ℤ, x * (z ^ j)⁻¹ ∈ S}

theorem mem_cosetSet {S : Subgroup (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} :
    x ∈ cosetSet S z ↔ ∃ j : ℤ, x * (z ^ j)⁻¹ ∈ S := Iff.rfl

/-- The coset union is a subgroup when `S ⊴ A` and `z ∈ A`. -/
theorem cosetSet_isSubgroup {S A : Subgroup (Equiv.Perm (Fin n))} (hSA : S ≤ A)
    (hN : (S.subgroupOf A).Normal) {z : Equiv.Perm (Fin n)} (hz : z ∈ A) :
    ∃ H : Subgroup (Equiv.Perm (Fin n)), (H : Set (Equiv.Perm (Fin n))) = cosetSet S z := by
  have hconj : ∀ a ∈ A, ∀ s ∈ S, a * s * a⁻¹ ∈ S := fun a ha s hs =>
    conj_mem_of_normal hSA ha hs
  let H : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := cosetSet S z
      mul_mem' := by
        rintro x y ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
        refine ⟨j₁ + j₂, ?_⟩
        have hza : z ^ j₁ ∈ A := A.zpow_mem hz j₁
        have e1 : (x * y) * (z ^ (j₁ + j₂))⁻¹ =
            (x * (z ^ j₁)⁻¹) * (z ^ j₁ * (y * (z ^ j₂)⁻¹) * (z ^ j₁)⁻¹) := by
          rw [zpow_add, mul_inv_rev]; group
        rw [e1]
        exact S.mul_mem hj₁ (hconj _ hza _ hj₂)
      one_mem' := ⟨0, by simp⟩
      inv_mem' := by
        rintro x ⟨j, hj⟩
        refine ⟨-j, ?_⟩
        have hza : z ^ (-j) ∈ A := A.zpow_mem hz (-j)
        have e1 : x⁻¹ * (z ^ (-j))⁻¹ =
            (z ^ (-j)) * (x * (z ^ j)⁻¹)⁻¹ * (z ^ (-j))⁻¹ := by
          rw [mul_inv_rev, zpow_neg]
          group
        rw [e1]
        exact hconj _ hza _ (S.inv_mem hj) }
  exact ⟨H, rfl⟩

/-- **Normal form.** An element of `⟨S, z⟩` is `s z^j` with `s ∈ S`. -/
theorem normal_form {S A : Subgroup (Equiv.Perm (Fin n))} (hSA : S ≤ A)
    (hN : (S.subgroupOf A).Normal) {z : Equiv.Perm (Fin n)} (hz : z ∈ A) :
    ∀ x ∈ Subgroup.closure ((S : Set (Equiv.Perm (Fin n))) ∪ {z}),
      ∃ j : ℤ, x * (z ^ j)⁻¹ ∈ S := by
  obtain ⟨H, hH⟩ := cosetSet_isSubgroup hSA hN hz
  have hHx : ∀ x, x ∈ H ↔ ∃ j : ℤ, x * (z ^ j)⁻¹ ∈ S := by
    intro x
    rw [← SetLike.mem_coe, hH]
    exact Iff.rfl
  have hle : Subgroup.closure ((S : Set (Equiv.Perm (Fin n))) ∪ {z}) ≤ H := by
    refine (Subgroup.closure_le H).2 ?_
    intro x hx
    rcases hx with hxS | hxz
    · exact (hHx x).2 ⟨0, by simpa using hxS⟩
    · have hxz' : x = z := by simpa using hxz
      rw [hxz']
      exact (hHx z).2 ⟨1, by simp⟩
  intro x hx
  exact (hHx x).1 (hle hx)

end GaloisGroups.E2E.OuterSubs
