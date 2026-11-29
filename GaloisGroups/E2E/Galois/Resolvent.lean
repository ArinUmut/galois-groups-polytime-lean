import Mathlib

/-!
# Resolvents and Galois orbits (Lemma 2.5, core)

Let `L/K` be a finite Galois extension, `G` a group with a surjective homomorphism
`ρ : G →* Gal(L/K)`, `Ω` a finite `G`-set and `φ : Ω → L` an injective map with
`φ (g • T) = ρ g (φ T)`. In the proof of Lemma 2.5, `Ω` is the set of `t`-sets of roots and `G` is
the Galois group; in Lemma 2.3, `G` is a pointwise stabilizer; in Section 3.3, `Ω` is the set of
coordinates or of pairs `(c, x)`.

* `exists_map_eq_of_forall_map_eq`: a polynomial over `L` fixed by `Gal(L/K)` has coefficients in
  `K`.
* `minpoly_eq_minpoly_iff`: `minpoly K (φ T) = minpoly K (φ T')` exactly when `T` and `T'` lie in
  the same `G`-orbit.
* `minpoly_map_eq_prod_orbit`, `natDegree_minpoly_eq_card_orbit`: the minimal polynomial of `φ T`
  is `∏ (X - φ T')` over the orbit of `T`.
* `exists_resolvent`: the resolvent `∏_{T ∈ Ω} (X - φ T)` has coefficients in `K`.
* For every `R ∈ K[X]` whose image in `L[X]` is the resolvent: `resolvent_eq_prod_minpoly` (`R` is
  the product of the minimal polynomials over the orbits), `dvd_resolvent_iff` (its monic irreducible
  factors are these minimal polynomials), `orbitFactorEquiv` (a bijection between the `G`-orbits on
  `Ω` and the monic irreducible factors of `R`), and `aeval_orbitFactorEquiv_eq_zero_iff` (`T`
  lies in the orbit whose factor vanishes at `φ T`).
* `map_eq_prod_rootSet`: a monic separable polynomial that splits in `L` is `∏ (X - β)` over its
  roots in `L`.
-/

namespace GaloisGroups

open Polynomial

section Descent

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- A polynomial over `L` that is fixed by `Gal(L/K)` has its coefficients in `K`. -/
theorem exists_map_eq_of_forall_map_eq (P : L[X])
    (hP : ∀ σ : Gal(L/K), P.map (σ : L →+* L) = P) :
    ∃ Q : K[X], Q.map (algebraMap K L) = P := by
  have hmem : P ∈ lifts (algebraMap K L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    have h := congrArg (fun Q : L[X] => Q.coeff n) (hP σ)
    simpa only [coeff_map, RingHom.coe_coe] using h
  exact (mem_lifts P).1 hmem

end Descent

section Roots

/-- A monic separable polynomial that splits in `L` is the product of `X - β` over its roots
`β ∈ L`. -/
theorem map_eq_prod_rootSet {F L : Type*} [Field F] [Field L] [Algebra F L] {f : F[X]}
    (hmon : f.Monic) (hsep : f.Separable) (hspl : (f.map (algebraMap F L)).Splits) :
    f.map (algebraMap F L) = ∏ β : f.rootSet L, (X - C (β : L)) := by
  classical
  have h : ∀ x, x ∈ (f.aroots L).toFinset ↔ x ∈ f.rootSet L := fun x => by
    rw [rootSet_def, Finset.mem_coe]
  rw [← Finset.prod_subtype _ h (fun b : L => X - C b), Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, aroots_def, (nodup_roots hsep.map).dedup]
  exact hspl.eq_prod_roots_of_monic (hmon.map _)

end Roots

section Orbits

variable {G : Type*} [Group G] {Ω : Type*} [MulAction G Ω]

/-- The orbit of `T`, as a finset. -/
noncomputable def orbitFinset (G : Type*) [Group G] [MulAction G Ω] [Finite Ω] (T : Ω) :
    Finset Ω :=
  (Set.toFinite (MulAction.orbit G T)).toFinset

@[simp]
theorem mem_orbitFinset [Finite Ω] {T T' : Ω} :
    T' ∈ orbitFinset G T ↔ T' ∈ MulAction.orbit G T :=
  Set.Finite.mem_toFinset _

theorem smul_mem_orbitFinset [Finite Ω] {T T' : Ω} (g : G) (h : T' ∈ orbitFinset G T) :
    g • T' ∈ orbitFinset G T := by
  rw [mem_orbitFinset] at h ⊢
  obtain ⟨g', rfl⟩ := MulAction.mem_orbit_iff.1 h
  exact MulAction.mem_orbit_iff.2 ⟨g * g', mul_smul g g' T⟩

theorem quotient_mk_eq_iff {T : Ω} {O : MulAction.orbitRel.Quotient G Ω} :
    (Quotient.mk _ T : MulAction.orbitRel.Quotient G Ω) = O ↔ T ∈ MulAction.orbit G O.out := by
  constructor
  · intro h
    have h' : (Quotient.mk _ T : MulAction.orbitRel.Quotient G Ω) = Quotient.mk _ O.out := by
      rw [h, Quotient.out_eq]
    exact MulAction.orbitRel_apply.1 (Quotient.exact h')
  · intro h
    rw [← Quotient.out_eq O]
    exact Quotient.sound (MulAction.orbitRel_apply.2 h)

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (ρ : G →* Gal(L/K)) (φ : Ω → L)

/-- For injective equivariant `φ`, the Galois orbits of the values `φ T` are the images of the
`G`-orbits. -/
theorem mem_orbit_galois_iff (hρ : Function.Surjective ρ) (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) {T T' : Ω} :
    φ T ∈ MulAction.orbit Gal(L/K) (φ T') ↔ T ∈ MulAction.orbit G T' := by
  rw [MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨g, rfl⟩ := hρ σ
    exact ⟨g, hφ (by rw [heq, ← hσ, AlgEquiv.smul_def])⟩
  · rintro ⟨g, rfl⟩
    exact ⟨ρ g, by rw [heq, AlgEquiv.smul_def]⟩

section ResolventBasic

variable [Fintype Ω] {R : K[X]} (hR : R.map (algebraMap K L) = ∏ T, (X - C (φ T)))
include hR

theorem resolvent_monic : R.Monic :=
  monic_map_iff.1 (hR ▸ monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)

/-- The resolvent has degree `|Ω|`. -/
theorem natDegree_resolvent : R.natDegree = Fintype.card Ω := by
  rw [← natDegree_map (algebraMap K L), hR, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

/-- For injective `φ`, the resolvent is separable, in particular squarefree. -/
theorem resolvent_separable (hφ : Function.Injective φ) : R.Separable :=
  (separable_map (algebraMap K L)).1 (hR ▸ separable_prod_X_sub_C_iff.2 hφ)

theorem aeval_resolvent (T : Ω) : aeval (φ T) R = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, hR, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ T) (by simp)

theorem minpoly_dvd_resolvent (T : Ω) : minpoly K (φ T) ∣ R :=
  minpoly.dvd K _ (aeval_resolvent φ hR T)

end ResolventBasic

variable [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] in
/-- **Minimal polynomials and orbits.** `φ T` and `φ T'` have the same minimal polynomial over `K`
exactly when `T` and `T'` lie in the same `G`-orbit. -/
theorem minpoly_eq_minpoly_iff (hρ : Function.Surjective ρ) (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) {T T' : Ω} :
    minpoly K (φ T) = minpoly K (φ T') ↔ T ∈ MulAction.orbit G T' := by
  rw [Normal.minpoly_eq_iff_mem_orbit L, mem_orbit_galois_iff ρ φ hρ hφ heq]

/-- **The minimal polynomial of `φ T` is the orbit polynomial**
`∏ (X - φ T')`, `T'` in the orbit of `T`. -/
theorem minpoly_map_eq_prod_orbit [Fintype Ω] (hρ : Function.Surjective ρ)
    (hφ : Function.Injective φ) (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) (T : Ω) :
    (minpoly K (φ T)).map (algebraMap K L) = ∏ T' ∈ orbitFinset G T, (X - C (φ T')) := by
  set P : L[X] := ∏ T' ∈ orbitFinset G T, (X - C (φ T')) with hPdef
  have hPmonic : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hfix : ∀ σ : Gal(L/K), P.map (σ : L →+* L) = P := by
    intro σ
    obtain ⟨g, rfl⟩ := hρ σ
    rw [hPdef, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
    refine Finset.prod_nbij' (g • ·) (g⁻¹ • ·) (fun a ha => smul_mem_orbitFinset g ha)
      (fun a ha => smul_mem_orbitFinset g⁻¹ ha) (fun a _ => inv_smul_smul g a)
      (fun a _ => smul_inv_smul g a) (fun a _ => by rw [heq])
  obtain ⟨Q, hQ⟩ := exists_map_eq_of_forall_map_eq P hfix
  have hQmonic : Q.Monic := monic_map_iff.1 (hQ ▸ hPmonic)
  have hint : IsIntegral K (φ T) := Algebra.IsIntegral.isIntegral _
  have hTmem : T ∈ orbitFinset G T := mem_orbitFinset.2 (MulAction.mem_orbit_self T)
  have h1 : minpoly K (φ T) ∣ Q := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_eq_eval_map, hQ, hPdef, eval_prod]
    exact Finset.prod_eq_zero hTmem (by simp)
  have h2 : P ∣ (minpoly K (φ T)).map (algebraMap K L) := by
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hφ).set_pairwise _) ?_
    intro T' hT'
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (mem_orbitFinset.1 hT')
    rw [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap, heq, aeval_algHom_apply, minpoly.aeval,
      map_zero]
  have h3 : Q ∣ minpoly K (φ T) := by
    rw [← map_dvd_map (algebraMap K L) (algebraMap K L).injective hQmonic, hQ]
    exact h2
  have h4 : Q = minpoly K (φ T) :=
    eq_of_monic_of_associated hQmonic (minpoly.monic hint) (associated_of_dvd_dvd h3 h1)
  rw [← h4, hQ]

/-- The degree of the minimal polynomial of `φ T` is the size of the orbit of `T`. -/
theorem natDegree_minpoly_eq_card_orbit [Fintype Ω] (hρ : Function.Surjective ρ)
    (hφ : Function.Injective φ) (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) (T : Ω) :
    (minpoly K (φ T)).natDegree = (orbitFinset G T).card := by
  rw [← natDegree_map (algebraMap K L), minpoly_map_eq_prod_orbit ρ φ hρ hφ heq T,
    natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

/-- **The resolvent has coefficients in `K`.** -/
theorem exists_resolvent [Fintype Ω] (hρ : Function.Surjective ρ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) :
    ∃ R : K[X], R.map (algebraMap K L) = ∏ T, (X - C (φ T)) := by
  apply exists_map_eq_of_forall_map_eq
  intro σ
  obtain ⟨g, rfl⟩ := hρ σ
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe]
  exact Fintype.prod_equiv (MulAction.toPerm g) _ _ fun T => by
    rw [MulAction.toPerm_apply, heq]

omit [FiniteDimensional K L] in
/-- `φ T` is a root of the minimal polynomial of `φ T'` exactly when `T` lies in the orbit of
`T'`. -/
theorem aeval_minpoly_eq_zero_iff (hρ : Function.Surjective ρ) (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) (T T' : Ω) :
    aeval (φ T) (minpoly K (φ T')) = 0 ↔ T ∈ MulAction.orbit G T' := by
  rw [← minpoly_eq_minpoly_iff ρ φ hρ hφ heq]
  have hint : IsIntegral K (φ T') := Algebra.IsIntegral.isIntegral _
  constructor
  · intro h
    exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h
      (minpoly.monic hint)).symm
  · intro h
    rw [← h]
    exact minpoly.aeval K (φ T)

section Resolvent

variable [Fintype Ω] {R : K[X]} (hR : R.map (algebraMap K L) = ∏ T, (X - C (φ T)))
include hR

open scoped Classical in
/-- **The resolvent is the product of the orbit polynomials.** -/
theorem resolvent_eq_prod_minpoly (hρ : Function.Surjective ρ) (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) :
    R = ∏ O : MulAction.orbitRel.Quotient G Ω, minpoly K (φ O.out) := by
  apply map_injective (algebraMap K L) (algebraMap K L).injective
  rw [hR, Polynomial.map_prod]
  simp_rw [minpoly_map_eq_prod_orbit ρ φ hρ hφ heq]
  rw [← Finset.prod_fiberwise Finset.univ (fun T => (Quotient.mk _ T :
    MulAction.orbitRel.Quotient G Ω)) (fun T => X - C (φ T))]
  refine Finset.prod_congr rfl fun O _ => Finset.prod_congr ?_ fun _ _ => rfl
  ext T'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_orbitFinset]
  exact quotient_mk_eq_iff (G := G) (Ω := Ω)

/-- **The irreducible factors of the resolvent.** A monic irreducible polynomial divides `R`
exactly when it is the minimal polynomial of some `φ T`. -/
theorem dvd_resolvent_iff (hρ : Function.Surjective ρ) (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) {p : K[X]} (hmon : p.Monic)
    (hirr : Irreducible p) : p ∣ R ↔ ∃ T, p = minpoly K (φ T) := by
  classical
  constructor
  · intro hdvd
    rw [resolvent_eq_prod_minpoly ρ φ hR hρ hφ heq] at hdvd
    obtain ⟨O, -, hO⟩ :=
      ((UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr).dvd_finsetProd_iff _).1 hdvd
    have hint : IsIntegral K (φ O.out) := Algebra.IsIntegral.isIntegral _
    exact ⟨O.out, eq_of_monic_of_associated hmon (minpoly.monic hint)
      (hirr.associated_of_dvd (minpoly.irreducible hint) hO)⟩
  · rintro ⟨T, rfl⟩
    exact minpoly_dvd_resolvent φ hR T

/-- **Lemma 2.5, orbits and factors.** The `G`-orbits on `Ω` correspond bijectively to the monic
irreducible factors of the resolvent `R` over `K`; the orbit of `T` corresponds to
`minpoly K (φ T)`. -/
noncomputable def orbitFactorEquiv (hρ : Function.Surjective ρ) (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) :
    MulAction.orbitRel.Quotient G Ω ≃ {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ R} :=
  Equiv.ofBijective
    (fun O => ⟨minpoly K (φ O.out), minpoly.monic (Algebra.IsIntegral.isIntegral _),
      minpoly.irreducible (Algebra.IsIntegral.isIntegral _), minpoly_dvd_resolvent φ hR _⟩)
    ⟨fun O O' h => by
      have h' : minpoly K (φ O.out) = minpoly K (φ O'.out) := congrArg Subtype.val h
      rw [minpoly_eq_minpoly_iff ρ φ hρ hφ heq] at h'
      rw [← Quotient.out_eq O]
      exact quotient_mk_eq_iff.2 h',
     fun ⟨p, hmon, hirr, hdvd⟩ => by
      obtain ⟨T, rfl⟩ := (dvd_resolvent_iff ρ φ hR hρ hφ heq hmon hirr).1 hdvd
      refine ⟨Quotient.mk _ T, Subtype.ext ?_⟩
      exact (minpoly_eq_minpoly_iff ρ φ hρ hφ heq).2
        (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel G Ω) T))⟩

theorem orbitFactorEquiv_apply (hρ : Function.Surjective ρ) (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) (O : MulAction.orbitRel.Quotient G Ω) :
    (orbitFactorEquiv ρ φ hR hρ hφ heq O : K[X]) = minpoly K (φ O.out) :=
  rfl

theorem orbitFactorEquiv_mk (hρ : Function.Surjective ρ) (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T)) (T : Ω) :
    (orbitFactorEquiv ρ φ hR hρ hφ heq (Quotient.mk _ T) : K[X]) = minpoly K (φ T) :=
  (minpoly_eq_minpoly_iff ρ φ hρ hφ heq).2
    (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel G Ω) T))

/-- **Assigning elements to orbits.** The factor of the orbit `O` vanishes at `φ T` exactly when
`T` lies in `O`. -/
theorem aeval_orbitFactorEquiv_eq_zero_iff (hρ : Function.Surjective ρ)
    (hφ : Function.Injective φ) (heq : ∀ (g : G) (T : Ω), φ (g • T) = ρ g (φ T))
    (O : MulAction.orbitRel.Quotient G Ω) (T : Ω) :
    aeval (φ T) (orbitFactorEquiv ρ φ hR hρ hφ heq O : K[X]) = 0 ↔
      (Quotient.mk _ T : MulAction.orbitRel.Quotient G Ω) = O := by
  rw [orbitFactorEquiv_apply, aeval_minpoly_eq_zero_iff ρ φ hρ hφ heq, quotient_mk_eq_iff]

end Resolvent

end Orbits

end GaloisGroups
