import GaloisGroups.E2E.Geometry.Families

/-!
# Bilinear forms with the same orthogonality (Proposition 4.8, family (Y))

* `bilin_prop`: two bilinear forms on `V`, the second nondegenerate, with the same zero set
  (`B₁ u w = 0 ↔ B₂ u w = 0`) are proportional, `B₁ = c B₂`. The paper uses this as "the hyperplanes
  `u^⊥` determine `B` up to a scalar".
* `Sp_smul`, `GammaSp_smul`: `Sp(V, cB) = Sp(V, B)` and `ΓSp(V, cB) = ΓSp(V, B)` for `c ≠ 0`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two functionals with the same kernel are proportional. -/
theorem functional_prop {f g : V →ₗ[K] K} (hfg : ∀ w, f w = 0 ↔ g w = 0) {w₀ : V} (hw₀ : g w₀ ≠ 0) :
    ∀ w, f w = (f w₀ / g w₀) * g w := by
  intro w
  have h : g (w - (g w / g w₀) • w₀) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₀, sub_self]
  have h' := (hfg _).2 h
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h'
  rw [h']
  field_simp

/-- **Forms with the same orthogonality are proportional.** -/
theorem bilin_prop {B₁ B₂ : LinearMap.BilinForm K V} (h2 : B₂.Nondegenerate)
    (hz : ∀ u w, B₁ u w = 0 ↔ B₂ u w = 0) : ∃ c : K, ∀ u w, B₁ u w = c * B₂ u w := by
  classical
  -- for `u ≠ 0` choose `w_u` with `B₂ u w_u ≠ 0` and put `c_u = B₁ u w_u / B₂ u w_u`
  have hex : ∀ u : V, u ≠ 0 → ∃ w, B₂ u w ≠ 0 := by
    intro u hu
    by_contra h
    push Not at h
    exact hu (h2.1 u h)
  let c : V → K := fun u => if hu : u = 0 then 0 else
    B₁ u (hex u hu).choose / B₂ u (hex u hu).choose
  have hc : ∀ u w, B₁ u w = c u * B₂ u w := by
    intro u w
    by_cases hu : u = 0
    · subst hu; simp
    · simp only [c, dif_neg hu]
      exact functional_prop (f := B₁ u) (g := B₂ u) (hz u) (hex u hu).choose_spec w
  -- `c` is constant on nonzero vectors
  have hconst : ∀ u v : V, u ≠ 0 → v ≠ 0 → c u = c v := by
    intro u v hu hv
    by_cases hdep : ∃ t : K, v = t • u
    · obtain ⟨t, rfl⟩ := hdep
      have ht : t ≠ 0 := by rintro rfl; simp at hv
      obtain ⟨w, hw⟩ := hex _ hv
      have e1 := hc (t • u) w
      have e2 := hc u w
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, e2, map_smul, LinearMap.smul_apply,
        smul_eq_mul] at e1
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hw
      have h0 : (t * B₂ u w) * (c u - c (t • u)) = 0 := by linear_combination e1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hw)
    · push Not at hdep
      have huv : u + v ≠ 0 := by
        intro h
        apply hdep (-1)
        rw [neg_one_smul, eq_neg_of_add_eq_zero_right h]
      -- `(c(u+v) - c u) B₂ u + (c(u+v) - c v) B₂ v = 0`, and `B₂ u`, `B₂ v` are independent
      have key : ∀ w, (c (u + v) - c u) * B₂ u w + (c (u + v) - c v) * B₂ v w = 0 := by
        intro w
        have e := hc (u + v) w
        rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hc u w, hc v w] at e
        linear_combination -e
      have hind : ∀ a b : K, (∀ w, a * B₂ u w + b * B₂ v w = 0) → a = 0 ∧ b = 0 := by
        intro a b hab
        have h0 : a • u + b • v = 0 := h2.1 _ fun w => by
          rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
          exact hab w
        by_cases hb : b = 0
        · subst hb
          rw [zero_smul, add_zero, smul_eq_zero] at h0
          exact ⟨h0.resolve_right hu, rfl⟩
        · exfalso
          apply hdep (-(b⁻¹ * a))
          have : v = -(b⁻¹ * a) • u := by
            have h1 : b • v = -(a • u) := eq_neg_of_add_eq_zero_right h0
            calc v = b⁻¹ • (b • v) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
              _ = -(b⁻¹ * a) • u := by rw [h1, smul_neg, smul_smul, neg_smul]
          exact this
      obtain ⟨h1, h2'⟩ := hind _ _ key
      rw [sub_eq_zero] at h1 h2'
      rw [← h1, h2']
  by_cases hV : ∃ u : V, u ≠ 0
  · obtain ⟨u₀, hu₀⟩ := hV
    refine ⟨c u₀, fun u w => ?_⟩
    by_cases hu : u = 0
    · subst hu; simp
    · rw [hc, hconst u u₀ hu hu₀]
  · push Not at hV
    exact ⟨0, fun u w => by rw [hV u]; simp⟩

theorem Sp_smul (B : LinearMap.BilinForm K V) {c : K} (hc : c ≠ 0) :
    Sp K V (c • B) = Sp K V B := by
  ext g
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨L, fun x y => ?_, rfl⟩
    have := hL x y
    simp only [LinearMap.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hc this
  · rintro ⟨L, hL, rfl⟩
    refine ⟨L, fun x y => ?_, rfl⟩
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hL x y]

theorem GammaSp_smul (B : LinearMap.BilinForm K V) {c : K} (hc : c ≠ 0) :
    GammaSp K V (c • B) = GammaSp K V B := by
  ext g
  constructor
  · rintro ⟨σ, l, hl, ha, hs, hb⟩
    refine ⟨σ, l * σ c / c, by simp [hl, hc], ha, hs, fun x y => ?_⟩
    have := hb x y
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul] at this
    field_simp
    linear_combination this
  · rintro ⟨σ, l, hl, ha, hs, hb⟩
    refine ⟨σ, l * c / σ c, by simp [hl, hc], ha, hs, fun x y => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hb x y]
    have : σ c ≠ 0 := by simpa using hc
    field_simp

theorem ASp_smul (B : LinearMap.BilinForm K V) {c : K} (hc : c ≠ 0) :
    ASp K (c • B) = ASp K B := by
  unfold ASp
  congr 1
  exact Sp_smul B hc

theorem AGammaSp_smul (B : LinearMap.BilinForm K V) {c : K} (hc : c ≠ 0) :
    AGammaSp K (c • B) = AGammaSp K B := by
  unfold AGammaSp
  congr 1
  exact GammaSp_smul B hc

end GaloisGroups.E2E.Geometry
