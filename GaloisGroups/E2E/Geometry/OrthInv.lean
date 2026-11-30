import GaloisGroups.E2E.Geometry.FormTransport

/-!
# Recovering the symplectic form (Proposition 4.8, family (Y))

`orth_eq_of_inv`: let `B', B''` be nondegenerate alternating forms on `F^m` over a finite field. If
`Sp(B'')` preserves the zero set of `B'`, then `B'` and `B''` have the same zero set, so `B' = c B''`
(`prop_of_inv`). For fixed `u ≠ 0`: if `B'(u, w₁) = 0` and `B''(u, w₁) = c ≠ 0`, Witt's theorem
(`SpTransPairs`) puts the whole fibre `B''(u, ·) = c` (`q^{m-1}` vectors) into the hyperplane
`B'(u, ·) = 0`, together with the line through `u`, which is too many; so the hyperplane of `B'` lies
in that of `B''`, and both have `q^{m-1}` elements.

This replaces the paper's "the hyperplanes `u^⊥` determine `B` up to a scalar" together with "the
normal subgroup `Sp(V)` of `G₀` preserves only multiples of `B`".
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {F : Type} [Field F] [Finite F] {m : ℕ}

theorem ncard_line (u : Fin m → F) (hu : u ≠ 0) :
    ({w | ∃ t : F, w = t • u} : Set (Fin m → F)).ncard = Nat.card F := by
  rw [← Nat.card_coe_set_eq]
  symm
  refine Nat.card_eq_of_bijective (fun t : F => ⟨t • u, t, rfl⟩) ⟨fun s t h => ?_, ?_⟩
  · exact smul_left_injective F hu (congrArg Subtype.val h)
  · rintro ⟨w, t, rfl⟩
    exact ⟨t, rfl⟩

theorem ncard_fiber (B : LinearMap.BilinForm F (Fin m → F)) (hB : B.Nondegenerate) {u : Fin m → F}
    (hu : u ≠ 0) (c : F) : ({w | B u w = c} : Set (Fin m → F)).ncard = Nat.card F ^ (m - 1) := by
  rw [← Nat.card_coe_set_eq]
  exact card_fiber_bilin B hB hu c

/-- **Forms whose zero set is `Sp(B'')`-invariant.** -/
theorem orth_eq_of_inv (hSp : SpTransPairs) {B' B'' : LinearMap.BilinForm F (Fin m → F)}
    (hB'a : B'.IsAlt) (hB'n : B'.Nondegenerate) (hB''a : B''.IsAlt) (hB''n : B''.Nondegenerate)
    (hinv : ∀ h ∈ Sp F (Fin m → F) B'', ∀ u w, B' u w = 0 → B' (h u) (h w) = 0) :
    ∀ u w, B' u w = 0 ↔ B'' u w = 0 := by
  intro u w
  by_cases hu : u = 0
  · subst hu; simp
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  -- step 1: the hyperplane of `B'` lies in that of `B''`
  have hsub : {w | B' u w = 0} ⊆ {w | B'' u w = 0} := by
    intro w₁ hw₁
    change B' u w₁ = 0 at hw₁
    show B'' u w₁ = 0
    by_contra hc
    set c := B'' u w₁
    have hind₁ : LinearIndependent F ![u, w₁] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h1 : B'' u (s • u + t • w₁) = 0 := by rw [hst, map_zero]
      rw [map_add, map_smul, map_smul, hB''a, smul_zero, zero_add, smul_eq_mul] at h1
      have ht : t = 0 := (mul_eq_zero.1 h1).resolve_right hc
      subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hu, rfl⟩
    -- the fibre `B''(u, ·) = c` and the line `F u` lie in the hyperplane of `B'`
    have hfib : {w | B'' u w = c} ⊆ {w | B' u w = 0} := by
      intro w hw
      have hind : LinearIndependent F ![u, w] := by
        rw [LinearIndependent.pair_iff]
        intro s t hst
        have h1 : B'' u (s • u + t • w) = 0 := by rw [hst, map_zero]
        rw [map_add, map_smul, map_smul, hB''a, smul_zero, zero_add, smul_eq_mul] at h1
        have hw' : B'' u w ≠ 0 := by rw [show B'' u w = c from hw]; exact hc
        have ht : t = 0 := (mul_eq_zero.1 h1).resolve_right hw'
        subst ht
        rw [zero_smul, add_zero, smul_eq_zero] at hst
        exact ⟨hst.resolve_right hu, rfl⟩
      obtain ⟨g, hg, h1, h2⟩ := hSp F m B'' hB''a hB''n u w₁ u w hind₁ hind (hw.symm)
      have := hinv g hg u w₁ hw₁
      rwa [h1, h2] at this
    have hline : {w | ∃ t : F, w = t • u} ⊆ {w | B' u w = 0} := by
      rintro _ ⟨t, rfl⟩
      simp [hB'a u]
    have hdis : Disjoint {w | B'' u w = c} {w | ∃ t : F, w = t • u} := by
      rw [Set.disjoint_left]
      rintro w hw ⟨t, rfl⟩
      apply hc
      change B'' u (t • u) = c at hw
      rw [← hw, map_smul, hB''a, smul_zero]
    have hcard := Set.ncard_le_ncard (Set.union_subset hfib hline)
    rw [Set.ncard_union_eq hdis, ncard_fiber B'' hB''n hu, ncard_line u hu,
      ncard_fiber B' hB'n hu] at hcard
    omega
  -- step 2: both hyperplanes have `q^{m-1}` elements
  have heq : {w | B' u w = 0} = {w | B'' u w = 0} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_fiber B' hB'n hu, ncard_fiber B'' hB''n hu])
  exact Set.ext_iff.1 heq w

theorem prop_of_inv (hSp : SpTransPairs) {B' B'' : LinearMap.BilinForm F (Fin m → F)}
    (hB'a : B'.IsAlt) (hB'n : B'.Nondegenerate) (hB''a : B''.IsAlt) (hB''n : B''.Nondegenerate)
    (hinv : ∀ h ∈ Sp F (Fin m → F) B'', ∀ u w, B' u w = 0 → B' (h u) (h w) = 0) :
    ∃ c : F, c ≠ 0 ∧ B' = c • B'' := by
  by_cases hm : ∃ u : Fin m → F, u ≠ 0
  · obtain ⟨u, hu⟩ := hm
    obtain ⟨c, hc⟩ := bilin_prop hB''n (orth_eq_of_inv hSp hB'a hB'n hB''a hB''n hinv)
    have he : B' = c • B'' := LinearMap.ext₂ fun u w => by rw [hc]; rfl
    refine ⟨c, fun h0 => hu (hB'n.1 u fun w => ?_), he⟩
    rw [he, h0, zero_smul]; rfl
  · push Not at hm
    exact ⟨1, one_ne_zero, LinearMap.ext₂ fun u w => by rw [hm u]; simp⟩
end GaloisGroups.E2E.Geometry
