import GaloisGroups.E2E.OuterSubs.CoordGoodL
import GaloisGroups.E2E.OuterSubs.YOrbit

/-!
# Family (Y): the symplectic upgrade of an affine coordinate map

On the affine branch of family (Y) the line structure gives an affine coordinate map, which the
fundamental theorem of affine geometry puts in `AΓL`. The target group is `AΓSp`, so the map must
also preserve the symplectic form up to a scalar and a field automorphism. The two ingredients are

* the zero set of the area form is an invariant of `AΓSp` (`AGammaSp_area_zero_iff`); and
* an affine permutation of `K^m` (`m ≥ 4`) preserving the zero set of a nondegenerate alternating
  form is a semilinear similitude.

The second statement is the fundamental theorem of symplectic geometry in the affine form used by
the paper (D.12: collineations preserving the polarity are semilinear similitudes).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-! ### Proportionality of bilinear forms with the same zero set -/

/-- Two linear functionals with the same zero set are proportional. -/
theorem exists_smul_eq_of_forall_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f g : V →ₗ[K] K} (h : ∀ v, f v = 0 ↔ g v = 0) : ∃ c : K, f = c • g := by
  classical
  by_cases hg : g = 0
  · refine ⟨0, ?_⟩
    ext v
    have hv : g v = 0 := by rw [hg]; rfl
    have hf : f v = 0 := (h v).2 hv
    simp [hf]
  · have hex : ∃ v, g v ≠ 0 := by
      by_contra hcon
      apply hg
      ext v
      by_contra hv
      exact hcon ⟨v, hv⟩
    obtain ⟨v₀, hv₀⟩ := hex
    refine ⟨f v₀ / g v₀, ?_⟩
    ext v
    have hker : g (v - (g v / g v₀) • v₀) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      field_simp
      ring
    have hfv : f (v - (g v / g v₀) • v₀) = 0 := (h _).2 hker
    rw [map_sub, map_smul, smul_eq_mul] at hfv
    have hv : f v = (g v / g v₀) * f v₀ := by
      linear_combination hfv
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [hv]
    field_simp

/-- **A bilinear form with the same zero set as a nondegenerate one is a scalar multiple.** -/
theorem exists_smul_eq_of_zero_set_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Free K V] [FiniteDimensional K V] {Ψ B : LinearMap.BilinForm K V}
    (hB : B.Nondegenerate) (h : ∀ u v, Ψ u v = 0 ↔ B u v = 0) : ∃ c : K, Ψ = c • B := by
  classical
  -- each `Ψ u` is proportional to `B u`
  have hex : ∀ u : V, ∃ c : K, Ψ u = c • B u := fun u =>
    exists_smul_eq_of_forall_eq_zero (f := Ψ u) (g := B u) (fun v => h u v)
  -- the endomorphism `S` with `B (S u) v = Ψ u v`
  set S : V →ₗ[K] V := ((B.toDual hB).symm).toLinearMap.comp Ψ with hSdef
  have hS : ∀ u v, B (S u) v = Ψ u v := by
    intro u v
    have h1 : (B.toDual hB) (S u) = Ψ u := by
      rw [hSdef]
      simp
    rw [← h1, LinearMap.BilinForm.toDual_def]
  -- every vector is an eigenvector of `S`
  have hdep : ∀ u, ¬ LinearIndependent K ![u, S u] := by
    intro u
    obtain ⟨c, hc⟩ := hex u
    have hSu : S u = c • u := by
      have hzero : S u - c • u = 0 := by
        apply hB.1
        intro v
        have h1 : B (S u - c • u) v = B (S u) v - c * B u v := by
          rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [h1, hS, hc]
        simp
      exact sub_eq_zero.1 hzero
    by_cases hu : u = 0
    · subst hu
      rw [LinearIndependent.pair_iff]
      simp only [not_forall]
      exact ⟨1, by simp⟩
    · rw [LinearIndependent.pair_iff' hu]
      simp only [not_forall, not_ne_iff]
      exact ⟨c, hSu.symm⟩
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hdep
  refine ⟨c, ?_⟩
  refine LinearMap.BilinForm.ext fun u v => ?_
  rw [← hS u v, hc]
  simp

set_option linter.unusedVariables false in
/-- **An affine permutation preserving the zero set of a nondegenerate alternating form is a
semilinear similitude.** -/
theorem mem_AGammaSp_of_affine_zero {K : Type} [Field K] {m : ℕ} (hm : 4 ≤ m)
    {B : LinearMap.BilinForm K (Fin m → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    {g : Perm (Fin m → K)} (hg : g ∈ AGammaL K (Fin m → K))
    (hzero : ∀ u w : Fin m → K, B (g u - g 0) (g w - g 0) = 0 ↔ B u w = 0) :
    g ∈ AGammaSp K B := by
  classical
  obtain ⟨L, hL, b, hb⟩ := hg
  obtain ⟨σ, hadd, hsmul⟩ := hL
  -- `L` fixes `0`, and `g v - g 0 = L v`
  have hL0 : L 0 = 0 := by
    have h' : L 0 = L 0 + L 0 := by simpa using hadd 0 0
    have h : L 0 + 0 = L 0 + L 0 := by rw [add_zero]; exact h'
    exact (add_left_cancel h).symm
  have hg0 : g 0 = b := by rw [hb 0, hL0, zero_add]
  have hsub : ∀ u, g u - g 0 = L u := by
    intro u
    rw [hb u, hg0]
    abel
  have hzero' : ∀ u w, B (L u) (L w) = 0 ↔ B u w = 0 := by
    intro u w
    rw [← hsub u, ← hsub w]
    exact hzero u w
  -- the `σ`-semilinear pullback of `B` along `L` is `K`-bilinear
  let Ψ : LinearMap.BilinForm K (Fin m → K) :=
    LinearMap.mk₂ K (fun u w => σ.symm (B (L u) (L w)))
      (fun u u' w => by rw [hadd, map_add, LinearMap.add_apply, map_add])
      (fun a u w => by
        rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
          RingEquiv.symm_apply_apply, smul_eq_mul])
      (fun u w w' => by rw [hadd, map_add, map_add])
      (fun a u w => by
        rw [hsmul, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply, smul_eq_mul])
  have hΨ : ∀ u w, Ψ u w = σ.symm (B (L u) (L w)) := fun _ _ => rfl
  have hσ0 : ∀ x : K, σ.symm x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      have h := congrArg σ hx
      simpa using h
    · intro hx
      rw [hx, map_zero]
  have hΨ0 : ∀ u w, Ψ u w = 0 ↔ B u w = 0 := by
    intro u w
    rw [hΨ, hσ0, hzero' u w]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_zero_set_eq hBn hΨ0
  -- `B` is nonzero, so the proportionality constant is nonzero
  have hunit : (Pi.single (⟨0, by omega⟩ : Fin m) 1 : Fin m → K) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp at h0
  have hBne : B ≠ 0 := by
    intro hB0
    apply hunit
    exact hBn.1 _ (by rw [hB0]; simp)
  have hΨne : Ψ ≠ 0 := by
    intro hΨzero
    apply hBne
    refine LinearMap.BilinForm.ext fun u w => ?_
    have h0 : Ψ u w = 0 := by rw [hΨzero]; rfl
    exact (hΨ0 u w).1 h0
  have hc0 : c ≠ 0 := by
    intro hc0'
    apply hΨne
    rw [hc, hc0', zero_smul]
  refine ⟨L, ⟨σ, σ c, ?_, hadd, hsmul, ?_⟩, b, hb⟩
  · intro h0
    exact hc0 (σ.injective (by simpa using h0))
  · intro x y
    have h1 : Ψ x y = c * B x y := by
      rw [hc]
      rfl
    rw [hΨ] at h1
    have h2 := congrArg σ h1
    simpa using h2

end GaloisGroups.E2E.OuterSubs
