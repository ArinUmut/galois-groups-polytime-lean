import GaloisGroups.E2E.Geometry.YSound4

/-!
# Family (L): no form has a zero set invariant from the origin (step 1)

`no_form_L0`: in family (L) (`ASL ≤ ι' G ι'⁻¹`, `dim ≥ 3`) there is no nondegenerate alternating `B'`
whose zero set on pairs of vectors is invariant under the elements of `G` fixing the point `x0` with
`ι' x0 = 0`. This is `no_form_L` with the invariance used only at the origin.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {F₀ : Type} [Field F₀] {m : ℕ}
  {G : Subgroup (Perm Ω)}

theorem no_form_L0 (hSL : SLTransIndepPairs) [Finite F₀] (hm : 3 ≤ m) (ι' : Ω ≃ (Fin m → F₀))
    (hS : ASL F₀ (Fin m → F₀) ≤ tr ι' G) (B' : LinearMap.BilinForm F₀ (Fin m → F₀))
    (hBa : B'.IsAlt) (hBn : B'.Nondegenerate) (x0 : Ω) (hx0 : ι' x0 = 0)
    (hinv : ∀ g ∈ G, g x0 = x0 → ∀ y z, B' (ι' y) (ι' z) = 0 → B' (ι' (g y)) (ι' (g z)) = 0) :
    False := by
  set u : Fin m → F₀ := Pi.single ⟨0, by omega⟩ 1
  have hu : u ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [u] at this
  have hq : 2 ≤ Nat.card F₀ := Finite.one_lt_card
  obtain ⟨w, hw, hwl⟩ : ∃ w, B' u w = 0 ∧ w ∉ {w | ∃ t : F₀, w = t • u} := by
    by_contra h
    push Not at h
    have hsub : {w | B' u w = 0} ⊆ {w | ∃ t : F₀, w = t • u} := fun w hw => h w hw
    have := Set.ncard_le_ncard hsub
    rw [ncard_fiber B' hBn hu, ncard_line u hu] at this
    have h2 : Nat.card F₀ ^ 2 ≤ Nat.card F₀ ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  obtain ⟨w', hw'⟩ : ∃ w', B' u w' ≠ 0 := by
    by_contra h; push Not at h; exact hu (hBn.1 u h)
  have hind : ∀ v, B' u v ≠ 0 ∨ v ∉ {w | ∃ t : F₀, w = t • u} → LinearIndependent F₀ ![u, v] := by
    intro v hv
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hu, rfl⟩
    · exfalso
      have hv' : v = (-(t⁻¹ * s)) • u := by
        have h1 : t • v = -(s • u) := eq_neg_of_add_eq_zero_right hst
        calc v = t⁻¹ • (t • v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = (-(t⁻¹ * s)) • u := by rw [h1, smul_neg, smul_smul, neg_smul]
      rcases hv with hv | hv
      · apply hv; rw [hv', map_smul, hBa, smul_zero]
      · exact hv ⟨_, hv'⟩
  obtain ⟨g, hg, hgu, hgw⟩ := hSL F₀ m hm u w u w' (hind w (Or.inr hwl)) (hind w' (Or.inl hw'))
  have hgA : g ∈ ASL F₀ (Fin m → F₀) := mem_affineImage_of_mem _ _ hg
  obtain ⟨g', hg', hgg'⟩ := exists_of_mem_tr (hS hgA)
  have h0 : g 0 = 0 := GammaL_map_zero F₀ _ (GLV_le_GammaL F₀ _ (SLV_le_GLV F₀ _ hg))
  have hg'x0 : g' x0 = x0 := by
    apply ι'.injective
    rw [← hgg', hx0, h0]
  have := hinv g' hg' hg'x0 (ι'.symm u) (ι'.symm w) (by simpa using hw)
  rw [← hgg', ← hgg'] at this
  simp only [Equiv.apply_symm_apply, hgu, hgw] at this
  exact hw' this

end GaloisGroups.E2E.Geometry
