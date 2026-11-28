import Mathlib

/-!
# Plane-preserving permutations of an `𝔽₂`-space are affine (core of Theorem A3)

For an `𝔽₂`-vector space `V` (any dimension):
* `x + y + z` is the fourth point of the affine plane through distinct `x, y, z`, distinct from them,
  and any three points of `{x, y, z, x+y+z}` complete to the remaining one (Steiner property).
* **Main theorem.** A permutation `σ` with `σ (x + y + z) = σ x + σ y + σ z` for all distinct
  `x, y, z` (that is, `σ` maps the plane-completion map, equivalently the Steiner system of planes,
  to itself) is affine: `σ v = L v + σ 0` for an `𝔽₂`-linear automorphism `L`.
* Conversely affine maps preserve the completion map; hence a group preserving the Steiner system
  built from the completion map is contained in `AGL(V)`, and every affine map fixing three distinct
  points fixes the fourth point of their plane.
-/

namespace GaloisGroups

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem add_self_zmod2 (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have : (2 : ZMod 2) = 0 := rfl
  rw [this, zero_smul]

theorem plane_fourth_ne {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    x + y + z ≠ x ∧ x + y + z ≠ y ∧ x + y + z ≠ z := by
  refine ⟨fun h => hyz ?_, fun h => hxz ?_, fun h => hxy ?_⟩
  · have : y + z = 0 := by
      calc y + z = (x + x) + (y + z) := by rw [add_self_zmod2, zero_add]
        _ = (x + y + z) + x := by abel
        _ = 0 := by rw [h, add_self_zmod2]
    calc y = y + (y + z) := by rw [this, add_zero]
      _ = (y + y) + z := by abel
      _ = z := by rw [add_self_zmod2, zero_add]
  · have : x + z = 0 := by
      calc x + z = (y + y) + (x + z) := by rw [add_self_zmod2, zero_add]
        _ = (x + y + z) + y := by abel
        _ = 0 := by rw [h, add_self_zmod2]
    calc x = x + (x + z) := by rw [this, add_zero]
      _ = (x + x) + z := by abel
      _ = z := by rw [add_self_zmod2, zero_add]
  · have : x + y = 0 := by
      have := congrArg (· + z) h
      rw [add_self_zmod2] at this
      calc x + y = x + y + z + z := by rw [add_assoc (x + y) z z, add_self_zmod2, add_zero]
        _ = 0 := this
    calc x = x + (x + y) := by rw [this, add_zero]
      _ = (x + x) + y := by abel
      _ = y := by rw [add_self_zmod2, zero_add]

/-- Steiner property: any three points of a plane complete to the remaining one. -/
theorem plane_completion_closed (x y z : V) : x + y + (x + y + z) = z := by
  calc x + y + (x + y + z) = (x + x) + (y + y) + z := by abel
    _ = z := by rw [add_self_zmod2, add_self_zmod2, zero_add, zero_add]

/-- **Main theorem**: a permutation preserving plane completion is affine. -/
theorem affine_of_plane_map (σ : V ≃ V)
    (h : ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z → σ (x + y + z) = σ x + σ y + σ z) :
    ∃ L : V ≃ₗ[ZMod 2] V, ∀ v, σ v = L v + σ 0 := by
  classical
  let τ : V → V := fun v => σ v + σ 0
  have hτ0 : τ 0 = 0 := add_self_zmod2 _
  have hτadd : ∀ x y, τ (x + y) = τ x + τ y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [add_self_zmod2, hτ0, add_self_zmod2]
    by_cases hx0 : x = 0
    · subst hx0; rw [zero_add, hτ0, zero_add]
    by_cases hy0 : y = 0
    · subst hy0; rw [add_zero, hτ0, add_zero]
    have h3 := h x y 0 hxy hy0 hx0
    rw [add_zero] at h3
    show σ (x + y) + σ 0 = σ x + σ 0 + (σ y + σ 0)
    rw [h3]
    calc σ x + σ y + σ 0 + σ 0 = σ x + σ y + (σ 0 + σ 0) := by abel
      _ = σ x + σ y := by rw [add_self_zmod2, add_zero]
      _ = σ x + σ y + (σ 0 + σ 0) := by rw [add_self_zmod2, add_zero]
      _ = σ x + σ 0 + (σ y + σ 0) := by abel
  let f : V →+ V := AddMonoidHom.mk' τ hτadd
  let L₀ : V →ₗ[ZMod 2] V := f.toZModLinearMap 2
  have hL₀ : ∀ v, L₀ v = σ v + σ 0 := fun v => rfl
  have hinj : Function.Injective L₀ := by
    intro a b hab
    rw [hL₀, hL₀] at hab
    exact σ.injective (add_right_cancel hab)
  have hsurj : Function.Surjective L₀ := by
    intro w
    refine ⟨σ.symm (w + σ 0), ?_⟩
    rw [hL₀, Equiv.apply_symm_apply, add_assoc, add_self_zmod2, add_zero]
  refine ⟨LinearEquiv.ofBijective L₀ ⟨hinj, hsurj⟩, fun v => ?_⟩
  show σ v = L₀ v + σ 0
  rw [hL₀, add_assoc, add_self_zmod2, add_zero]

/-- Affine maps preserve plane completion. -/
theorem affine_preserves_completion (L : V →ₗ[ZMod 2] V) (c x y z : V) :
    L (x + y + z) + c = (L x + c) + (L y + c) + (L z + c) := by
  rw [map_add, map_add]
  calc L x + L y + L z + c = L x + L y + L z + c + (c + c) := by rw [add_self_zmod2, add_zero]
    _ = (L x + c) + (L y + c) + (L z + c) := by abel

/-- The stabiliser of three distinct points in `AGL(V)` fixes the fourth point of their plane. -/
theorem affine_fixes_fourth (L : V →ₗ[ZMod 2] V) (c x y z : V)
    (hx : L x + c = x) (hy : L y + c = y) (hz : L z + c = z) :
    L (x + y + z) + c = x + y + z := by
  rw [affine_preserves_completion, hx, hy, hz]

/-- A group of permutations preserving the completion map lies in `AGL(V)`. -/
theorem group_le_AGL (G : Set (V ≃ V))
    (hG : ∀ σ ∈ G, ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z → σ (x + y + z) = σ x + σ y + σ z) :
    ∀ σ ∈ G, ∃ L : V ≃ₗ[ZMod 2] V, ∀ v, σ v = L v + σ 0 :=
  fun σ hσ => affine_of_plane_map σ (hG σ hσ)

end GaloisGroups
