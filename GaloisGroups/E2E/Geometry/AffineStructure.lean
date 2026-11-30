import GaloisGroups.E2E.Geometry.Families

/-!
# Groups of affine type as affine groups

The affine case of Burnside's theorem gives a regular normal elementary abelian subgroup `N`
(`IsAffineType`). Fixing a base point `o`, the map `n ↦ n o` identifies `Ω` with `N`, which is a
vector space over `𝔽_p`; in these coordinates `N` becomes the group of translations and every element
of `G` fixing `o` acts as the conjugation `n ↦ g n g⁻¹`, an additive, hence `𝔽_p`-linear, map.

* `mem_GLV_of_add`: an additive permutation of a `ZMod p`-module lies in `GL`.
* `affine_coords`: `κ : Ω ≃ 𝔽_p^m` with all translations in `κ G κ⁻¹` and its elements fixing `0`
  additive.
* `affine_coords'`: then `κ G κ⁻¹ = V ⋊ G₀` with `G₀ = stab0 (κ G κ⁻¹) ≤ GL_m(p)`.
* `stab0_transitive_of_two`: for a `2`-transitive group, `G₀` is transitive on nonzero vectors.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv MulAction GaloisGroups GaloisGroups.E2E

section ZModLinear

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- An additive permutation of a `ZMod p`-module is `ZMod p`-linear. -/
theorem mem_GLV_of_add (π : Perm V) (h : ∀ x y, π (x + y) = π x + π y) :
    π ∈ GLV (ZMod p) V := by
  have h0 : π 0 = 0 := by
    have := h 0 0
    rw [add_zero] at this
    exact add_eq_left.1 this.symm
  let f : V →+ V := { toFun := π, map_zero' := h0, map_add' := h }
  let L : V →ₗ[ZMod p] V := f.toZModLinearMap p
  have hL : Function.Bijective L := π.bijective
  refine ⟨LinearEquiv.ofBijective L hL, ?_⟩
  ext x
  rfl

/-- A finite commutative group of exponent `p` is `𝔽_p^m` for some `m`. -/
theorem exists_addEquiv_of_exponent (A : Type*) [CommGroup A] [Finite A] (h : ∀ a : A, a ^ p = 1) :
    ∃ m : ℕ, ∃ e : A ≃ (Fin m → ZMod p), ∀ a b, e (a * b) = e a + e b := by
  letI inst : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule fun x => by
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact h _
  let b := Module.Basis.ofVectorSpace (ZMod p) (Additive A)
  have hfi : Finite (Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive A)) := inferInstance
  let eι := Finite.equivFin (Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive A))
  let eA : Additive A ≃+ (Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive A) → ZMod p) :=
    b.equivFun.toAddEquiv
  refine ⟨_, Additive.ofMul.trans (eA.toEquiv.trans (Equiv.arrowCongr eι (Equiv.refl _))),
    fun a a' => ?_⟩
  ext i
  change eA (Additive.ofMul (a * a')) (eι.symm i) =
    eA (Additive.ofMul a) (eι.symm i) + eA (Additive.ofMul a') (eι.symm i)
  rw [ofMul_mul, map_add]
  rfl
end ZModLinear

section Coords

variable {Ω : Type*} [Finite Ω]

/-- **Coordinates for a group of affine type.** -/
theorem affine_coords (G : Subgroup (Perm Ω)) (hG : IsAffineType G) (o : Ω) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (m : ℕ) (κ : Ω ≃ (Fin m → ZMod p)),
      κ o = 0 ∧ (∀ b, Equiv.addRight b ∈ tr κ G) ∧
      (∀ π ∈ tr κ G, π 0 = 0 → ∀ x y, π (x + y) = π x + π y) := by
  obtain ⟨N, hNG, hNn, ⟨htrans, hfree⟩, hcomm, p, hp, hexp⟩ := hG
  haveI : Fact p.Prime := ⟨hp⟩
  have hconj : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N := by
    intro g hg n hn
    have h1 : (⟨n, hNG hn⟩ : G) ∈ N.subgroupOf G := by rw [Subgroup.mem_subgroupOf]; exact hn
    have := hNn.conj_mem _ h1 ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at this
    exact this
  letI : CommGroup N :=
    { (inferInstance : Group N) with mul_comm := fun a b => Subtype.ext (hcomm a a.2 b b.2) }
  obtain ⟨m, eV, heV⟩ := exists_addEquiv_of_exponent (p := p) N fun a => by
    apply Subtype.ext
    rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
    exact hexp _ a.2
  have heVs : ∀ x y, eV.symm (x + y) = eV.symm x * eV.symm y := by
    intro x y
    apply eV.injective
    rw [heV, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have heV1 : eV 1 = 0 := by
    have := heV 1 1
    rw [mul_one] at this
    exact (add_eq_left.1 this.symm)
  have hbij : Function.Bijective fun n : N => (n : Perm Ω) o := by
    constructor
    · intro n n' h
      have h1 : ((n'⁻¹ * n : N) : Perm Ω) o = o := by
        change (n' : Perm Ω)⁻¹ ((n : Perm Ω) o) = o
        change (n : Perm Ω) o = (n' : Perm Ω) o at h
        rw [h]
        simp
      have h2 : n'⁻¹ * n = 1 := Subtype.ext (hfree _ (n'⁻¹ * n).2 o h1)
      exact (inv_mul_eq_one.1 h2).symm
    · intro x
      obtain ⟨g, hg, hgx⟩ := htrans o x
      exact ⟨⟨g, hg⟩, hgx⟩
  let evE : N ≃ Ω := Equiv.ofBijective _ hbij
  let κ : Ω ≃ (Fin m → ZMod p) := evE.symm.trans eV
  have hκ : ∀ n : N, κ ((n : Perm Ω) o) = eV n := by
    intro n
    have : evE.symm ((n : Perm Ω) o) = n := evE.symm_apply_apply n
    simp only [κ, Equiv.trans_apply, this]
  have hκs : ∀ x, κ.symm x = ((eV.symm x : N) : Perm Ω) o := fun x => rfl
  have hκo : κ o = 0 := by
    have := hκ 1
    rw [OneMemClass.coe_one, Perm.one_apply] at this
    rw [this, heV1]
  refine ⟨p, inferInstance, m, κ, hκo, fun b => ?_, fun π hπ h0 x y => ?_⟩
  · set n : N := eV.symm b with hn
    have key : Equiv.addRight b = κ.permCongr (n : Perm Ω) := by
      ext x : 1
      rw [Equiv.permCongr_apply, hκs, ← Perm.mul_apply, ← Subgroup.coe_mul, hκ, heV,
        Equiv.coe_addRight, add_comm, hn, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [key]
    exact permCongr_mem_tr (hNG n.2)
  · set g := κ.symm.permCongr π with hgdef
    have hg : g ∈ G := mem_tr.1 hπ
    have hπz : ∀ z, π z = κ (g (κ.symm z)) := fun z => by simp [hgdef]
    have hgo : g o = o := by
      have h1 := hπz 0
      rw [h0] at h1
      have h2 : κ.symm 0 = o := by rw [← hκo, Equiv.symm_apply_apply]
      rw [h2] at h1
      apply κ.injective
      rw [← h1, hκo]
    let c : N → N := fun n => ⟨g * n * g⁻¹, hconj g hg n n.2⟩
    have hc : ∀ n n' : N, c (n * n') = c n * c n' := by
      intro n n'
      apply Subtype.ext
      simp only [c, Subgroup.coe_mul]
      group
    have hgo' : g⁻¹ o = o := by rw [Perm.inv_eq_iff_eq, hgo]
    have hform : ∀ z, π z = eV (c (eV.symm z)) := by
      intro z
      rw [hπz, hκs, ← hκ]
      congr 1
      simp only [c, Perm.mul_apply, hgo']
    rw [hform, hform, hform, heVs, hc, heV]

/-- **Groups of affine type are affine groups.** -/
theorem affine_coords' (G : Subgroup (Perm Ω)) (hG : IsAffineType G) (o : Ω) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (m : ℕ) (κ : Ω ≃ (Fin m → ZMod p)),
      κ o = 0 ∧ stab0 (tr κ G) ≤ GLV (ZMod p) (Fin m → ZMod p) ∧
      ∃ hadd : ∀ g ∈ stab0 (tr κ G), ∀ x y, g (x + y) = g x + g y,
        tr κ G = affineImage (stab0 (tr κ G)) hadd := by
  obtain ⟨p, hp, m, κ, hκo, htr, hadd⟩ := affine_coords G hG o
  have hadd' : ∀ g ∈ stab0 (tr κ G), ∀ x y, g (x + y) = g x + g y :=
    fun g hg => hadd g hg.1 hg.2
  exact ⟨p, hp, m, κ, hκo, fun g hg => mem_GLV_of_add g (hadd' g hg), hadd',
    eq_affineImage_stab0 _ htr hadd'⟩

end Coords

/-- In a `2`-transitive group of permutations of an additive group, the stabilizer of `0` is
transitive on the nonzero elements. -/
theorem stab0_transitive_of_two {V : Type*} [AddCommGroup V] {H : Subgroup (Perm V)}
    (hH : IsMultiplyPretransitive H V 2) :
    ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g ∈ stab0 H, g v = w := by
  intro v w hv hw
  obtain ⟨g, hg, h0, hvw⟩ := two_trans_apply hH (Ne.symm hv) (Ne.symm hw)
  exact ⟨g, ⟨hg, h0⟩, hvw⟩

end GaloisGroups.E2E.Geometry
