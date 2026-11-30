import Mathlib

/-!
# Inertia acts nontrivially on the roots of an Eisenstein polynomial (E.8)

Paper reference: Proposition 1.2, proof (E.7–E.8): "A root of `g^{σ_1}` generates a ramified
extension of the completion of `L_h` at `𝔔`", "the inertia group … acts on the first coordinate as
a `5`-cycle". The step used by E.9 (`alternating_base_le`) is that some inertia element moves a root
of the Eisenstein conjugate.

* `ramificationIdx_inertiaField_eq_one`: the prime below `𝔓` in the inertia field
  `E = L^{I(𝔓)}` is unramified over `K` (`e(𝔓 ∩ 𝓞 E | 𝔭) = 1`).
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.NumberTheory

section InertiaField

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- **The inertia field is unramified below `𝔓`.** -/
theorem ramificationIdx_inertiaField_eq_one (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal] :
    (𝔓.under (𝓞 (fixedField (𝔓.inertia (L ≃ₐ[K] L))))).ramificationIdx (𝓞 K) = 1 := by
  set G := L ≃ₐ[K] L
  set I := 𝔓.inertia G
  set E := fixedField I
  haveI := IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  haveI := IsGaloisGroup.of_isFractionRing (L ≃ₐ[E] L) (𝓞 E) (𝓞 L) E L
  -- `|I| = e(𝔓 | 𝔭)`
  have h1 : Nat.card I = 𝔓.ramificationIdx (𝓞 K) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := G) (𝔓.under (𝓞 K)) 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 G]
  -- the inertia group of `𝔓` in `Gal(L/E)` is everything, of order `|I|`
  have htop : 𝔓.inertia (L ≃ₐ[E] L) = ⊤ := by
    rw [eq_top_iff]
    intro σ _ x
    have hσ : (σ.restrictScalars K) ∈ I := by
      have : (σ.restrictScalars K) ∈ E.fixingSubgroup := fun y => σ.commutes y
      rwa [fixingSubgroup_fixedField] at this
    exact hσ x
  have h2 : Nat.card (𝔓.inertia (L ≃ₐ[E] L)) = Nat.card I := by
    rw [htop, Subgroup.card_top]
    have := Nat.card_congr (fixingSubgroupEquiv E).toEquiv
    rw [← this, fixingSubgroup_fixedField]
  have h3 : Nat.card (𝔓.inertia (L ≃ₐ[E] L)) = 𝔓.ramificationIdx (𝓞 E) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[E] L) (𝔓.under (𝓞 E)) 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx (𝔓.under (𝓞 E)) 𝔓 (L ≃ₐ[E] L)]
  -- the tower formula
  have htower := Ideal.ramificationIdx_tower (R := 𝓞 K) (𝔓.under (𝓞 E)) 𝔓
  have hpos : 0 < 𝔓.ramificationIdx (𝓞 K) := by
    rw [← h1]; exact Nat.card_pos
  rw [← h1, ← h2, h3] at htower
  rw [← h3, h2, h1] at htower
  exact (Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul]; exact htower.symm))

end InertiaField

section Valuation

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.IsTorsionFree R S] [FaithfulSMul R S]

/-- **Valuations under an unramified prime.** If `Q` lies over `𝔭 ≠ ⊥` with `e(Q|𝔭) = 1` and
`x ∉ 𝔭²`, `x ≠ 0`, then `x ∉ Q²`. -/
theorem algebraMap_not_mem_sq {𝔭 : Ideal R} {Q : Ideal S} [𝔭.IsPrime] [Q.IsPrime]
    (h𝔭 : 𝔭 ≠ ⊥) (hQ : Q ≠ ⊥) [Q.LiesOver 𝔭] (he : Q.ramificationIdx R = 1) {x : R}
    (hx : x ∉ 𝔭 ^ 2) (hx0 : x ≠ 0) : algebraMap R S x ∉ Q ^ 2 := by
  intro hmem
  have hspan : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hv : Irreducible 𝔭 := (Ideal.prime_of_isPrime h𝔭 inferInstance).irreducible
  have hw : Irreducible Q := (Ideal.prime_of_isPrime hQ inferInstance).irreducible
  have hmul := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul (S := S) hspan hv hw hQ
  rw [Ideal.ramificationIdx'_eq_ramificationIdx 𝔭 Q h𝔭, he, Nat.cast_one, one_mul] at hmul
  have h2 : ((2 : ℕ) : ℕ∞) ≤ emultiplicity Q ((Ideal.span {x}).map (algebraMap R S)) := by
    apply le_emultiplicity_of_pow_dvd
    rw [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact hmem
  have h1 : emultiplicity 𝔭 (Ideal.span {x}) < ((2 : ℕ) : ℕ∞) := by
    rw [emultiplicity_lt_iff_not_dvd, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hx
  rw [hmul] at h2
  exact absurd h2 (not_le.2 h1)

end Valuation

section Main

theorem multiset_prod_mem_pow {S : Type*} [CommRing S] (I : Ideal S) (s : Multiset S)
    (h : ∀ x ∈ s, x ∈ I) : s.prod ∈ I ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm]
    exact Ideal.mul_mem_mul (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- Roots of a polynomial that is Eisenstein at `𝔭` lie in every prime above `𝔭`. -/
theorem root_mem_of_isEisensteinAt (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] {g : (𝓞 K)[X]} (hg : g.Monic)
    (heis : g.IsEisensteinAt (𝔓.under (𝓞 K))) {θ : 𝓞 L} (hθ : aeval θ g = 0) : θ ∈ 𝔓 := by
  apply (‹𝔓.IsPrime›).mem_of_pow_mem g.natDegree
  have hsum := aeval_eq_sum_range (p := g) θ
  rw [Finset.sum_range_succ, hg.coeff_natDegree, one_smul, hθ] at hsum
  have hrest : ∑ i ∈ Finset.range g.natDegree, g.coeff i • θ ^ i ∈ 𝔓 := by
    apply Ideal.sum_mem
    intro i hi
    rw [Algebra.smul_def]
    exact 𝔓.mul_mem_right _ (Ideal.mem_comap.1 (heis.mem (Finset.mem_range.1 hi)))
  have : θ ^ g.natDegree = -∑ i ∈ Finset.range g.natDegree, g.coeff i • θ ^ i := by
    linear_combination (-1 : 𝓞 L) * hsum
  rw [this]
  exact 𝔓.neg_mem hrest

/-- **E.8: inertia moves a root of an Eisenstein polynomial.** Let `L/K` be a Galois extension of
number fields, `𝔓 ≠ ⊥` a prime of `𝓞 L`, and `g ∈ 𝓞 K[X]` monic of degree `≥ 2`, Eisenstein at
`𝔓 ∩ 𝓞 K`, with all its roots in `𝓞 L`. Then some element of the inertia group of `𝔓` moves a root
of `g`. -/
theorem exists_inertia_moves_root (𝔓 : Ideal (𝓞 L)) [h𝔓m : 𝔓.IsMaximal] (h𝔓 : 𝔓 ≠ ⊥)
    {g : (𝓞 K)[X]} (hg : g.Monic) (hdeg : 2 ≤ g.natDegree)
    (heis : g.IsEisensteinAt (𝔓.under (𝓞 K)))
    (hsplit : Multiset.card (g.aroots (𝓞 L)) = g.natDegree) :
    ∃ τ ∈ 𝔓.inertia (L ≃ₐ[K] L), ∃ θ ∈ g.aroots (𝓞 L), τ • θ ≠ θ := by
  classical
  by_contra hall
  push Not at hall
  set I := 𝔓.inertia (L ≃ₐ[K] L)
  set E := fixedField I
  set 𝔓E := 𝔓.under (𝓞 E)
  set 𝔭 := 𝔓.under (𝓞 K)
  set s := g.aroots (𝓞 L)
  -- the roots lie in `𝓞 E`
  have hfix : ∀ θ ∈ s, ∃ y : 𝓞 E, algebraMap (𝓞 E) (𝓞 L) y = θ := by
    intro θ hθ
    have hmemE : (θ : L) ∈ E := by
      rw [mem_fixedField_iff]
      intro τ hτ
      have := congrArg (fun z : 𝓞 L => (z : L)) (hall τ hτ θ hθ)
      exact this
    have hint : IsIntegral ℤ (⟨(θ : L), hmemE⟩ : E) := by
      have h := θ.isIntegral_coe
      exact (isIntegral_algebraMap_iff (R := ℤ) (A := E) (B := L)).1 h
    exact ⟨⟨⟨(θ : L), hmemE⟩, hint⟩, rfl⟩
  choose! Y hY using hfix
  -- every root is in `𝔓`
  have hθ𝔓 : ∀ θ ∈ s, θ ∈ 𝔓 := fun θ hθ =>
    root_mem_of_isEisensteinAt 𝔓 hg heis (mem_aroots'.1 hθ).2
  -- the constant term as a product of roots
  have hprod : g.map (algebraMap (𝓞 K) (𝓞 L)) = (s.map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hg.map _)
      (by rw [hg.natDegree_map]; exact hsplit)).symm
  have hconst : algebraMap (𝓞 K) (𝓞 L) (g.coeff 0) = (s.map fun θ => -θ).prod := by
    have h1 : (g.map (algebraMap (𝓞 K) (𝓞 L))).eval 0 = algebraMap (𝓞 K) (𝓞 L) (g.coeff 0) := by
      rw [← coeff_zero_eq_eval_zero, coeff_map]
    have h2 : ((s.map fun a => X - C a).prod).eval 0 = (s.map fun θ => -θ).prod := by
      rw [eval_multiset_prod, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
    rw [← h1, hprod, h2]
  have hE : algebraMap (𝓞 K) (𝓞 E) (g.coeff 0) = (s.map fun θ => -Y θ).prod := by
    apply FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 L)
    rw [← IsScalarTower.algebraMap_apply, hconst, map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro θ hθ
    simp [hY θ hθ]
  have hmem : (s.map fun θ => -Y θ).prod ∈ 𝔓E ^ 2 := by
    have h1 := multiset_prod_mem_pow 𝔓E (s.map fun θ => -Y θ) (by
      intro z hz
      obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hz
      rw [Ideal.mem_comap, map_neg, hY θ hθ]
      exact 𝔓.neg_mem (hθ𝔓 θ hθ))
    rw [Multiset.card_map, hsplit] at h1
    exact Ideal.pow_le_pow_right hdeg h1
  -- the inertia field is unramified below `𝔓`
  have he := ramificationIdx_inertiaField_eq_one (K := K) 𝔓
  have h𝔭 : 𝔭 ≠ ⊥ := Ideal.under_ne_bot (𝓞 K) h𝔓
  have h𝔓E : 𝔓E ≠ ⊥ := Ideal.under_ne_bot (𝓞 E) h𝔓
  haveI : 𝔓E.LiesOver 𝔭 := ⟨(Ideal.under_under 𝔓).symm⟩
  have hx0 : g.coeff 0 ≠ 0 := fun h0 => heis.notMem (by rw [h0]; exact Ideal.zero_mem _)
  exact algebraMap_not_mem_sq (S := 𝓞 E) h𝔭 h𝔓E he heis.notMem hx0 (hE ▸ hmem)

end Main

end GaloisGroups.E2E.NumberTheory