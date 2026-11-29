import Mathlib
import GaloisGroups.E2E.Three.Basic

/-!
# Coordinates for groups of affine type (proof of Proposition 4.1, affine case)

Let `N ≤ G ≤ Sym(Ω)` with `N` normal in `G`, regular, abelian and of exponent dividing a prime `p`
(WP-0's `IsAffineType`). Fixing `ω₀ ∈ Ω`, the map `x ↦ x ω₀` identifies `N` with `Ω`, and `N`, written
additively, is an `𝔽_p`-space `≅ 𝔽_p^m`.

* `affine_coords`: there is `ι : Ω ≃ 𝔽_p^m` with `ι ω₀ = 0` in which the elements of `N` are exactly
  the translations and the elements of `G` fixing `ω₀` are linear (they act on `N` by conjugation).
* `map_eq_AGL_of`: if moreover every linear map arises from some `g ∈ G_{ω₀}`, then `G` is `AGL(𝔽_p^m)`
  in these coordinates.
* `not_two_trans_odd`: for `p` odd and `p^m > 3` the linear stabilizer is not `2`-transitive on the
  nonzero vectors (it preserves `w = -v`), so a `3`-transitive group of affine type has `p = 2`.
-/

namespace GaloisGroups.E2E

open Equiv MulAction

variable {Ω : Type*}

theorem conj_mem_of_normal {G N : Subgroup (Perm Ω)} (hNG : N ≤ G) (hn : (N.subgroupOf G).Normal)
    {g : Perm Ω} (hg : g ∈ G) {y : Perm Ω} (hy : y ∈ N) : g * y * g⁻¹ ∈ N := by
  have h := hn.conj_mem ⟨y, hNG hy⟩ (by simpa [Subgroup.mem_subgroupOf] using hy) ⟨g, hg⟩
  simpa [Subgroup.mem_subgroupOf] using h

theorem coords_of_module (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Module (ZMod p) A]
    [Finite A] : ∃ m : ℕ, Nonempty (A ≃+ (Fin m → ZMod p)) :=
  ⟨_, ⟨(Module.finBasis (ZMod p) A).equivFun.toAddEquiv⟩⟩

/-- A finite abelian group of exponent dividing `p` is `≅ 𝔽_p^m` as an additive group. -/
theorem coords_of_exp (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Finite A]
    (h : ∀ a : A, p • a = 0) : ∃ m : ℕ, Nonempty (A ≃+ (Fin m → ZMod p)) := by
  letI := AddCommGroup.zmodModule h
  exact coords_of_module p A

theorem coords_of_mul_exp (p : ℕ) [Fact p.Prime] (N : Type*) [CommGroup N] [Finite N]
    (h : ∀ x : N, x ^ p = 1) : ∃ m : ℕ, Nonempty (Additive N ≃+ (Fin m → ZMod p)) := by
  have : Finite (Additive N) := Finite.of_equiv _ Additive.ofMul
  refine coords_of_exp p (Additive N) fun a => ?_
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_zero]
  exact h _

/-- **Coordinates for a group of affine type.** -/theorem affine_coords [Finite Ω] (p : ℕ) [Fact p.Prime] {G N : Subgroup (Perm Ω)} (hNG : N ≤ G)
    (hn : (N.subgroupOf G).Normal) (hreg : IsRegularSubgroup N)
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (hexp : ∀ x ∈ N, x ^ p = 1) (ω₀ : Ω) :
    ∃ (m : ℕ) (ι : Ω ≃ (Fin m → ZMod p)), ι ω₀ = 0 ∧
      (∀ x ∈ N, ∃ b, ∀ v, ι (x (ι.symm v)) = v + b) ∧
      (∀ b, ∃ x ∈ N, ∀ v, ι (x (ι.symm v)) = v + b) ∧
      (∀ g ∈ G, g ω₀ = ω₀ → ∃ L : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p),
        ∀ v, ι (g (ι.symm v)) = L v) := by
  classical
  letI cg : CommGroup N :=
    { (inferInstance : Group N) with mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  let θ : N → Ω := fun x => (x : Perm Ω) ω₀
  have hθ : Function.Bijective θ := by
    refine ⟨fun x y hxy => ?_, fun ω => ?_⟩
    · have hmem : (y : Perm Ω)⁻¹ * x ∈ N := N.mul_mem (N.inv_mem y.2) x.2
      have hfix : ((y : Perm Ω)⁻¹ * x) ω₀ = ω₀ := by
        change (y : Perm Ω)⁻¹ ((x : Perm Ω) ω₀) = ω₀
        change (x : Perm Ω) ω₀ = (y : Perm Ω) ω₀ at hxy
        rw [hxy, perm_inv_apply_self]
      have h1 := hreg.2 _ hmem ω₀ hfix
      apply Subtype.ext
      rw [inv_mul_eq_one] at h1
      exact h1.symm
    · obtain ⟨g, hg, hgω⟩ := hreg.1 ω₀ ω
      exact ⟨⟨g, hg⟩, hgω⟩
  obtain ⟨m, ⟨e⟩⟩ := coords_of_mul_exp p N fun x => Subtype.ext (hexp _ x.2)
  let ι : Ω ≃ (Fin m → ZMod p) :=
    (Equiv.ofBijective θ hθ).symm.trans (Additive.ofMul.trans e.toEquiv)
  have hιθ : ∀ z : N, ι (θ z) = e (Additive.ofMul z) := by
    intro z
    simp [ι, Equiv.ofBijective_symm_apply_apply]
  have hιs : ∀ v, ι.symm v = θ (Additive.toMul (e.symm v)) := by
    intro v
    apply ι.injective
    rw [Equiv.apply_symm_apply, hιθ]
    simp
  refine ⟨m, ι, ?_, ?_, ?_, ?_⟩
  · have h1 : ω₀ = θ 1 := rfl
    rw [h1, hιθ]
    exact map_zero e
  · intro x hx
    refine ⟨e (Additive.ofMul ⟨x, hx⟩), fun v => ?_⟩
    have h1 : x (ι.symm v) = θ (⟨x, hx⟩ * Additive.toMul (e.symm v)) := by
      rw [hιs]
      rfl
    rw [h1, hιθ, ofMul_mul, map_add, add_comm]
    simp
  · intro b
    refine ⟨(Additive.toMul (e.symm b) : N), (Additive.toMul (e.symm b)).2, fun v => ?_⟩
    have h1 : ((Additive.toMul (e.symm b) : N) : Perm Ω) (ι.symm v) =
        θ (Additive.toMul (e.symm b) * Additive.toMul (e.symm v)) := by
      rw [hιs]
      rfl
    rw [h1, hιθ, ofMul_mul, map_add, add_comm]
    simp
  · intro g hg hgω
    have hgi : g⁻¹ ∈ G := G.inv_mem hg
    let c : N ≃* N :=
      { toFun := fun y => ⟨g * y * g⁻¹, conj_mem_of_normal hNG hn hg y.2⟩
        invFun := fun y => ⟨g⁻¹ * y * g, by
          have := conj_mem_of_normal hNG hn hgi y.2
          rwa [inv_inv] at this⟩
        left_inv := fun y => Subtype.ext (by simp [mul_assoc])
        right_inv := fun y => Subtype.ext (by simp [mul_assoc])
        map_mul' := fun y z => Subtype.ext (by simp [mul_assoc]) }
    let L : (Fin m → ZMod p) ≃+ (Fin m → ZMod p) := e.symm.trans (c.toAdditive.trans e)
    refine ⟨LinearEquiv.ofBijective (L.toAddMonoidHom.toZModLinearMap p) L.bijective,
      fun v => ?_⟩
    have h1 : g (ι.symm v) = θ (c (Additive.toMul (e.symm v))) := by
      rw [hιs]
      change g (((Additive.toMul (e.symm v) : N) : Perm Ω) ω₀) =
        (g * ((Additive.toMul (e.symm v) : N) : Perm Ω) * g⁻¹) ω₀
      simp only [Perm.mul_apply]
      conv_rhs => rw [show g⁻¹ ω₀ = ω₀ by rw [Perm.inv_eq_iff_eq, hgω]]
    rw [h1, hιθ]
    rfl
/-- If every linear map comes from an element of `G` fixing `ω₀`, then `G` is `AGL` in the coordinates
of `affine_coords`. -/
theorem map_eq_AGL_of {p m : ℕ} [Fact p.Prime] {G N : Subgroup (Perm Ω)} (hNG : N ≤ G)
    (hreg : IsRegularSubgroup N) {ω₀ : Ω} {ι : Ω ≃ (Fin m → ZMod p)}
    (htr : ∀ x ∈ N, ∃ b, ∀ v, ι (x (ι.symm v)) = v + b)
    (htr' : ∀ b, ∃ x ∈ N, ∀ v, ι (x (ι.symm v)) = v + b)
    (hlin : ∀ g ∈ G, g ω₀ = ω₀ → ∃ L : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p),
        ∀ v, ι (g (ι.symm v)) = L v)
    (hGL : ∀ L : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p),
        ∃ g ∈ G, ∀ v, ι (g (ι.symm v)) = L v) :
    G.map (permCongrHom ι).toMonoidHom = AGL (ZMod p) (Fin m → ZMod p) := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨x, hx, hxω⟩ := hreg.1 ω₀ (g ω₀)
    have hh : x⁻¹ * g ∈ G := G.mul_mem (G.inv_mem (hNG hx)) hg
    have hhω : (x⁻¹ * g) ω₀ = ω₀ := by
      rw [Perm.mul_apply, ← hxω, perm_inv_apply_self]
    obtain ⟨L, hL⟩ := hlin _ hh hhω
    obtain ⟨b, hb⟩ := htr x hx
    refine ⟨linearToPerm _ _ L, ⟨L, rfl⟩, b, fun v => ?_⟩
    have e1 : g = x * (x⁻¹ * g) := by group
    change ι (g (ι.symm v)) = L v + b
    have e2 : g (ι.symm v) = x (ι.symm (ι ((x⁻¹ * g) (ι.symm v)))) := by
      rw [Equiv.symm_apply_apply]
      conv_lhs => rw [e1]
      rfl
    rw [e2, hb, hL]
  · rintro π ⟨_, ⟨L, rfl⟩, b, hπ⟩
    obtain ⟨g, hg, hgL⟩ := hGL L
    obtain ⟨x, hx, hxb⟩ := htr' b
    refine ⟨x * g, G.mul_mem (hNG hx) hg, Equiv.ext fun v => ?_⟩
    change ι (x (g (ι.symm v))) = π v
    rw [hπ]
    change ι (x (g (ι.symm v))) = L v + b
    rw [← hgL]
    conv_lhs => rw [← Equiv.symm_apply_apply ι (g (ι.symm v))]
    rw [hxb]

/-- **The case `p` odd** (proof of Proposition 4.1): a group of linear maps of `𝔽_p^m`, `p` odd,
`p^m > 3`, is not `2`-transitive on the nonzero vectors, since it preserves the relation `w = -v`. -/
theorem not_two_trans_odd {p m : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hcard : 3 < Fintype.card (Fin m → ZMod p)) (H : Subgroup (Perm (Fin m → ZMod p)))
    (hlin : ∀ g ∈ H, ∀ v, g (-v) = -g v) :
    ¬ ∀ v w v' w' : Fin m → ZMod p, v ≠ 0 → w ≠ 0 → v' ≠ 0 → w' ≠ 0 → v ≠ w → v' ≠ w' →
      ∃ g ∈ H, g v = v' ∧ g w = w' := by
  classical
  intro h2
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 h
    exact hp this
  have hneg : ∀ v : Fin m → ZMod p, v ≠ 0 → -v ≠ v := by
    intro v hv hvv
    apply hv
    have h2v : (2 : ZMod p) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← hvv]; exact neg_add_cancel v
    exact (smul_eq_zero.1 h2v).resolve_left hp2
  -- a nonzero `v`
  obtain ⟨v, hv⟩ : ∃ v : Fin m → ZMod p, v ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Fintype.card (Fin m → ZMod p) ≤ 1 :=
      Fintype.card_le_one_iff.2 fun a b => by rw [hall a, hall b]
    omega
  -- a vector outside `{0, v, -v}`
  obtain ⟨w, hw⟩ : ∃ w : Fin m → ZMod p, w ∉ ({0, v, -v} : Finset (Fin m → ZMod p)) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin m → ZMod p)) ⊆ {0, v, -v} := fun a _ => hall a
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h1
    have h3 : ({0, v, -v} : Finset (Fin m → ZMod p)).card ≤ 3 := Finset.card_le_three
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨hw0, hwv, hwnv⟩ := hw
  have hnv0 : -v ≠ 0 := neg_ne_zero.2 hv
  obtain ⟨g, hg, hgv, hgw⟩ := h2 v (-v) v w hv hnv0 hv hw0 (hneg v hv).symm (Ne.symm hwv)
  apply hwnv
  rw [← hgw, hlin g hg, hgv]

end GaloisGroups.E2E
