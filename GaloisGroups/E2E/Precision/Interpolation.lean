import GaloisGroups.E2E.Precision.Rounding

/-!
# The interpolation of Section 3.3

Let `η ∈ ℂ` be an algebraic integer with minimal polynomial `μ ∈ ℤ[Y]` of degree `d`, and let
`e ∈ ℚ(η)` be an algebraic integer. Then `disc(μ) e = u(η)` for a unique `u ∈ ℤ[Y]` of degree
`< d` (`exists_unique_discr_mul`). Here `disc(μ)` is Mathlib's `Polynomial.discr`; it equals the
discriminant of the power basis `1, η, …, η^(d-1)` (`discr_powerBasis_eq_discr_minpoly`), and the
integrality statement is `Algebra.discr_mul_isIntegral_mem_adjoin`.

Applying an embedding `σ` of `ℚ(η)` gives `u(σ η) = disc(μ) σ(e)` (`aeval_conj_eq`). If the
conjugates of `η` are `η_{c'}`, `c' ∈ O`, with `e_{c'}` the matching conjugates of `e`, then
`u` is the Lagrange interpolant of the points `(η_{c'}, disc(μ) e_{c'})`
(`map_eq_interpolate`).
-/

namespace GaloisGroups

open Polynomial IntermediateField

/-- The generator of `ℚ⟮η⟯` is an algebraic integer when `η` is. -/
theorem isIntegral_gen {η : ℂ} (hη : IsIntegral ℤ η) : IsIntegral ℤ (AdjoinSimple.gen ℚ η) := by
  refine ⟨minpoly ℤ η, minpoly.monic hη, ?_⟩
  rw [← aeval_def]
  apply Subtype.val_injective
  rw [← IntermediateField.aeval_coe, AdjoinSimple.coe_gen]
  exact (minpoly.aeval ℤ η).trans rfl

/-- An element of `ℚ⟮η⟯` that is an algebraic integer in `ℂ` is an algebraic integer of
`ℚ⟮η⟯`. -/
theorem isIntegral_of_mem_adjoin {η e : ℂ} (he : e ∈ ℚ⟮η⟯) (heint : IsIntegral ℤ e) :
    IsIntegral ℤ (⟨e, he⟩ : ℚ⟮η⟯) := by
  refine ⟨minpoly ℤ e, minpoly.monic heint, ?_⟩
  rw [← aeval_def]
  apply Subtype.val_injective
  rw [← IntermediateField.aeval_coe (x := (⟨e, he⟩ : ℚ⟮η⟯)) (P := minpoly ℤ e)]
  exact (minpoly.aeval ℤ e).trans rfl

/-- **Section 3.3, with the discriminant of the power basis.** For an algebraic integer
`e ∈ ℚ(η)`, `D • e` with `D = discr ℚ (1, η, …, η^(d-1))` is `p(η)` for some `p ∈ ℤ[Y]`. -/
theorem exists_aeval_eq_powerBasis_discr_smul {η e : ℂ} (hη : IsIntegral ℤ η) (he : e ∈ ℚ⟮η⟯)
    (heint : IsIntegral ℤ e) :
    ∃ p : ℤ[X], aeval (AdjoinSimple.gen ℚ η) p =
      Algebra.discr ℚ (adjoin.powerBasis (hη.tower_top : IsIntegral ℚ η)).basis • (⟨e, he⟩ : ℚ⟮η⟯) := by
  have : FiniteDimensional ℚ ℚ⟮η⟯ := adjoin.finiteDimensional (hη.tower_top : IsIntegral ℚ η)
  have h := Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ) (L := ℚ⟮η⟯)
    (B := adjoin.powerBasis (hη.tower_top : IsIntegral ℚ η)) (isIntegral_gen hη) (isIntegral_of_mem_adjoin he heint)
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at h
  exact h

/-- **Discriminant as a product over the roots.** For monic `f ∈ ℤ[X]` of positive degree `n`,
with complex image `f_ℂ`, `disc(f) = (-1)^(n(n-1)/2) ∏_{f_ℂ(r) = 0} f_ℂ'(r)`. -/
theorem discr_eq_sign_mul_prod_eval_derivative {f : ℤ[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    ((f.discr : ℤ) : ℂ) = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      ((f.map (Int.castRingHom ℂ)).roots.map
        fun r => (f.map (Int.castRingHom ℂ)).derivative.eval r).prod := by
  set fC := f.map (Int.castRingHom ℂ) with hfC
  have hres := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.1 hdeg)
  rw [hf.leadingCoeff, mul_one] at hres
  have hnat : fC.natDegree = f.natDegree := hf.natDegree_map _
  have hmap := congrArg (Int.castRingHom ℂ) hres
  rw [← resultant_map_map, ← derivative_map, ← hfC, map_mul, map_pow, map_neg, map_one] at hmap
  have hprod := resultant_eq_prod_eval fC fC.derivative (f.natDegree - 1)
    (by rw [← hnat]; exact natDegree_derivative_le _) (IsAlgClosed.splits fC)
  rw [hnat, (hf.map (Int.castRingHom ℂ)).leadingCoeff, one_pow, one_mul, hmap] at hprod
  rw [← hprod, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rfl
/-- **Power-basis discriminant as a product over the roots.** For an algebraic integer `η` with
`μ = minpoly ℤ η` of degree `n` and complex image `μ_ℂ`, the discriminant of the power basis of
`ℚ⟮η⟯` is `(-1)^(n(n-1)/2) ∏_{μ_ℂ(r) = 0} μ_ℂ'(r)`. -/
theorem algebraMap_discr_powerBasis {η : ℂ} (hη : IsIntegral ℤ η) :
    algebraMap ℚ ℂ (Algebra.discr ℚ (adjoin.powerBasis (hη.tower_top : IsIntegral ℚ η)).basis) =
      (-1) ^ ((minpoly ℤ η).natDegree * ((minpoly ℤ η).natDegree - 1) / 2) *
      (((minpoly ℤ η).map (Int.castRingHom ℂ)).roots.map
        fun r => ((minpoly ℤ η).map (Int.castRingHom ℂ)).derivative.eval r).prod := by
  classical
  have hηQ : IsIntegral ℚ η := hη.tower_top
  have : FiniteDimensional ℚ ℚ⟮η⟯ := adjoin.finiteDimensional hηQ
  have hQ : minpoly ℚ η = (minpoly ℤ η).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hη
  have hfC : (minpoly ℚ η).map (algebraMap ℚ ℂ) = (minpoly ℤ η).map (Int.castRingHom ℂ) := by
    rw [hQ, Polynomial.map_map]
    congr 1
  have hfin : Module.finrank ℚ ℚ⟮η⟯ = (minpoly ℤ η).natDegree := by
    rw [adjoin.finrank hηQ, hQ, (minpoly.monic hη).natDegree_map]
  have hgen : minpoly ℚ (adjoin.powerBasis hηQ).gen = minpoly ℚ η := by
    rw [adjoin.powerBasis_gen, minpoly_gen]
  have hnodup : ((minpoly ℤ η).map (Int.castRingHom ℂ)).roots.Nodup := by
    rw [← hfC]
    exact nodup_roots (minpoly.irreducible hηQ).separable.map
  rw [Algebra.discr_powerBasis_eq_norm ℚ (adjoin.powerBasis hηQ), map_mul, map_pow, map_neg,
    map_one, hfin, Algebra.norm_eq_prod_embeddings ℚ ℂ, hgen]
  congr 1
  have hrhs : (((minpoly ℤ η).map (Int.castRingHom ℂ)).roots.map
      fun r => ((minpoly ℤ η).map (Int.castRingHom ℂ)).derivative.eval r).prod =
      ∏ r ∈ ((minpoly ℤ η).map (Int.castRingHom ℂ)).roots.toFinset,
        ((minpoly ℤ η).map (Int.castRingHom ℂ)).derivative.eval r := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnodup]
  rw [hrhs]
  have hne : (minpoly ℤ η).map (Int.castRingHom ℂ) ≠ 0 := ((minpoly.monic hη).map _).ne_zero
  have hroot : ∀ z : ℂ, z ∈ ((minpoly ℤ η).map (Int.castRingHom ℂ)).roots.toFinset ↔
      aeval z (minpoly ℚ η) = 0 := by
    intro z
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, ← hfC, eval_map_algebraMap]
  refine Finset.prod_bij (fun σ _ => σ (adjoin.powerBasis hηQ).gen) ?_ ?_ ?_ ?_
  · intro σ _
    rw [hroot, ← hgen]
    exact minpoly.aeval_algHom ℚ σ _
  · intro σ₁ _ σ₂ _ h
    exact (adjoin.powerBasis hηQ).algHom_ext h
  · intro r hr
    rw [hroot] at hr
    exact ⟨(algHomAdjoinIntegralEquiv ℚ hηQ).symm ⟨r, mem_aroots.2 ⟨minpoly.ne_zero hηQ, hr⟩⟩,
      Finset.mem_univ _, algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hηQ _⟩
  · intro σ _
    rw [← aeval_algHom_apply, ← hfC, derivative_map, eval_map_algebraMap]
/-- **The two discriminants agree.** The discriminant of the power basis `1, η, …, η^(d-1)` of
`ℚ⟮η⟯` is the polynomial discriminant of the integer minimal polynomial of `η`. -/
theorem discr_powerBasis_eq_discr_minpoly {η : ℂ} (hη : IsIntegral ℤ η) :
    Algebra.discr ℚ (adjoin.powerBasis (hη.tower_top : IsIntegral ℚ η)).basis =
      ((minpoly ℤ η).discr : ℚ) := by
  apply (algebraMap ℚ ℂ).injective
  rw [algebraMap_discr_powerBasis hη, map_intCast,
    discr_eq_sign_mul_prod_eval_derivative (minpoly.monic hη) (minpoly.natDegree_pos hη)]

/-- **Section 3.3, `disc(μ) e = u(η)`.** Let `η ∈ ℂ` be an algebraic integer with minimal
polynomial `μ ∈ ℤ[Y]`, and let `e ∈ ℚ(η)` be an algebraic integer. Then there is a unique
`u ∈ ℤ[Y]` of degree less than `deg μ` with `u(η) = disc(μ) e`. -/
theorem exists_unique_discr_mul {η e : ℂ} (hη : IsIntegral ℤ η) (he : e ∈ ℚ⟮η⟯)
    (heint : IsIntegral ℤ e) :
    ∃! u : ℤ[X], u.natDegree < (minpoly ℤ η).natDegree ∧
      aeval η u = ((minpoly ℤ η).discr : ℂ) * e := by
  classical
  obtain ⟨p, hp⟩ := exists_aeval_eq_powerBasis_discr_smul hη he heint
  rw [discr_powerBasis_eq_discr_minpoly hη] at hp
  have hmon := minpoly.monic hη
  have hval : ∀ q : ℤ[X], aeval η q = ((aeval (AdjoinSimple.gen ℚ η) q : ℚ⟮η⟯) : ℂ) := by
    intro q
    rw [← IntermediateField.aeval_coe (x := AdjoinSimple.gen ℚ η) (P := q), AdjoinSimple.coe_gen]
  have hroot : aeval (AdjoinSimple.gen ℚ η) (minpoly ℤ η) = 0 := by
    apply Subtype.val_injective
    rw [← hval]
    exact (minpoly.aeval ℤ η).trans rfl
  have hpos := minpoly.natDegree_pos hη
  have hrdeg : (p %ₘ minpoly ℤ η).natDegree < (minpoly ℤ η).natDegree := by
    by_cases h0 : p %ₘ minpoly ℤ η = 0
    · rw [h0, natDegree_zero]
      exact hpos
    · exact natDegree_lt_natDegree h0 (degree_modByMonic_lt p hmon)
  have hrval : aeval η (p %ₘ minpoly ℤ η) = ((minpoly ℤ η).discr : ℂ) * e := by
    rw [hval, aeval_modByMonic_eq_self_of_root hroot, hp]
    change (((minpoly ℤ η).discr : ℚ) • e) = _
    rw [Rat.smul_def, Rat.cast_intCast]
  refine ⟨p %ₘ minpoly ℤ η, ⟨hrdeg, hrval⟩, ?_⟩
  rintro u ⟨hdeg, hu⟩
  have hdvd : minpoly ℤ η ∣ u - p %ₘ minpoly ℤ η := by
    apply minpoly.isIntegrallyClosed_dvd hη
    rw [map_sub, hu, hrval, sub_self]
  have hlt : (u - p %ₘ minpoly ℤ η).degree < (minpoly ℤ η).degree :=
    (degree_sub_le _ _).trans_lt (max_lt (degree_lt_degree hdeg) (degree_lt_degree hrdeg))
  exact sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt hdvd hlt)
/-- **Conjugates.** If `u(η) = D e` with `D ∈ ℤ` and `e ∈ ℚ(η)`, then `u(σ η) = D σ(e)` for every
embedding `σ` of `ℚ(η)` into `ℂ`. -/
theorem aeval_conj_eq {η e : ℂ} (he : e ∈ ℚ⟮η⟯) {u : ℤ[X]} {D : ℤ}
    (hu : aeval η u = (D : ℂ) * e) (σ : ℚ⟮η⟯ →ₐ[ℚ] ℂ) :
    aeval (σ (AdjoinSimple.gen ℚ η)) u = (D : ℂ) * σ ⟨e, he⟩ := by
  have hK : aeval (AdjoinSimple.gen ℚ η) u = (D : ℚ⟮η⟯) * ⟨e, he⟩ := by
    apply Subtype.val_injective
    rw [← IntermediateField.aeval_coe (x := AdjoinSimple.gen ℚ η) (P := u), AdjoinSimple.coe_gen,
      hu]
    simp
  calc aeval (σ (AdjoinSimple.gen ℚ η)) u
      = (σ.restrictScalars ℤ) (aeval (AdjoinSimple.gen ℚ η) u) :=
        aeval_algHom_apply (σ.restrictScalars ℤ) (AdjoinSimple.gen ℚ η) u
    _ = σ ((D : ℚ⟮η⟯) * ⟨e, he⟩) := by rw [hK]; rfl
    _ = (D : ℂ) * σ ⟨e, he⟩ := by rw [map_mul, map_intCast]

/-- **Degree and orbit size.** If the complex roots of the minimal polynomial `μ` of `η` are the
values `v c`, `c ∈ O`, with `v` injective on `O`, then `deg μ = |O|`. -/
theorem natDegree_minpoly_eq_card {ι : Type*} (O : Finset ι) (v : ι → ℂ) {η : ℂ}
    (hη : IsIntegral ℤ η) (hinj : Set.InjOn v O)
    (hroots : ∀ z : ℂ, aeval z (minpoly ℤ η) = 0 ↔ ∃ c ∈ O, v c = z) :
    (minpoly ℤ η).natDegree = O.card := by
  classical
  have hηQ : IsIntegral ℚ η := hη.tower_top
  have hQ : minpoly ℚ η = (minpoly ℤ η).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hη
  have hsep : (minpoly ℚ η).Separable := (minpoly.irreducible hηQ).separable
  have hspl : ((minpoly ℚ η).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hnodup : ((minpoly ℚ η).aroots ℂ).Nodup := nodup_roots hsep.map
  have hcard : (minpoly ℚ η).natDegree = ((minpoly ℚ η).aroots ℂ).toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, aroots_def, ← hspl.natDegree_eq_card_roots,
      natDegree_map]
  have hset : ((minpoly ℚ η).aroots ℂ).toFinset = O.image v := by
    ext z
    rw [Multiset.mem_toFinset, mem_aroots, Finset.mem_image, ← hroots]
    have h1 : aeval z (minpoly ℚ η) = aeval z (minpoly ℤ η) := by rw [hQ, aeval_map_algebraMap]
    rw [h1]
    exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero hηQ, h⟩⟩
  have h2 : (minpoly ℤ η).natDegree = (minpoly ℚ η).natDegree := by
    rw [hQ, (minpoly.monic hη).natDegree_map]
  rw [h2, hcard, hset, Finset.card_image_of_injOn hinj]

/-- **Lagrange interpolation.** If `u ∈ ℤ[Y]` has degree less than `|O|` and takes the values
`r c` at the pairwise distinct points `v c`, `c ∈ O`, then `u` is the Lagrange interpolant of
these points. -/
theorem map_eq_interpolate {ι : Type*} [DecidableEq ι] (O : Finset ι) (v r : ι → ℂ)
    (hv : Set.InjOn v O) {u : ℤ[X]} (hdeg : u.natDegree < O.card)
    (hu : ∀ c ∈ O, aeval (v c) u = r c) :
    u.map (Int.castRingHom ℂ) = Lagrange.interpolate O v r := by
  have hdeg' : (u.map (Int.castRingHom ℂ)).degree < O.card :=
    calc (u.map (Int.castRingHom ℂ)).degree ≤ u.degree := degree_map_le
      _ ≤ u.natDegree := degree_le_natDegree
      _ < O.card := by exact_mod_cast hdeg
  have heval : ∀ c ∈ O, (u.map (Int.castRingHom ℂ)).eval (v c) = r c := by
    intro c hc
    rw [eval_map, ← hu c hc, aeval_def, algebraMap_int_eq]
  exact Lagrange.eq_interpolate_of_eval_eq (s := O) (v := v) (r := r) hv hdeg' heval

/-- **Section 3.3, the interpolation.** Let `η = v c` be an algebraic integer whose complex
conjugates are the pairwise distinct values `v c'`, `c' ∈ O`, and let `e = ε c ∈ ℚ(η)` be an
algebraic integer such that an embedding of `ℚ(η)` sending `η` to `v c'` sends `e` to `ε c'`.
Then there is a unique `u ∈ ℤ[Y]` with `deg u < |O|` and `u(η) = disc(μ) e`; it satisfies
`u(v c') = disc(μ) ε c'` for all `c' ∈ O` and is the Lagrange interpolant of the points
`(v c', disc(μ) ε c')`. -/
theorem interpolation_of_conjugates {ι : Type*} [DecidableEq ι] (O : Finset ι) (v ε : ι → ℂ)
    {c : ι} (hη : IsIntegral ℤ (v c)) (he : ε c ∈ ℚ⟮v c⟯) (heint : IsIntegral ℤ (ε c))
    (hinj : Set.InjOn v O)
    (hroots : ∀ z : ℂ, aeval z (minpoly ℤ (v c)) = 0 ↔ ∃ c' ∈ O, v c' = z)
    (hconj : ∀ c' ∈ O, ∃ σ : ℚ⟮v c⟯ →ₐ[ℚ] ℂ,
      σ (AdjoinSimple.gen ℚ (v c)) = v c' ∧ σ ⟨ε c, he⟩ = ε c') :
    ∃ u : ℤ[X], u.natDegree < O.card ∧
      aeval (v c) u = ((minpoly ℤ (v c)).discr : ℂ) * ε c ∧
      (∀ c' ∈ O, aeval (v c') u = ((minpoly ℤ (v c)).discr : ℂ) * ε c') ∧
      u.map (Int.castRingHom ℂ) =
        Lagrange.interpolate O v (fun c' => ((minpoly ℤ (v c)).discr : ℂ) * ε c') ∧
      ∀ u' : ℤ[X], u'.natDegree < O.card →
        aeval (v c) u' = ((minpoly ℤ (v c)).discr : ℂ) * ε c → u' = u := by
  have hcard := natDegree_minpoly_eq_card O v hη hinj hroots
  obtain ⟨u, ⟨hdeg, hu⟩, huniq⟩ := exists_unique_discr_mul hη he heint
  rw [hcard] at hdeg
  have hall : ∀ c' ∈ O, aeval (v c') u = ((minpoly ℤ (v c)).discr : ℂ) * ε c' := by
    intro c' hc'
    obtain ⟨σ, hσ1, hσ2⟩ := hconj c' hc'
    rw [← hσ1, ← hσ2]
    exact aeval_conj_eq he hu σ
  refine ⟨u, hdeg, hu, hall, map_eq_interpolate O v _ hinj hdeg hall, fun u' h1 h2 => ?_⟩
  exact huniq u' ⟨by rw [hcard]; exact h1, h2⟩

/-- **Section 3.3, rounding the interpolant.** In the situation of `map_eq_interpolate`, a complex
polynomial `p` whose coefficients lie within `1/2` of those of the Lagrange interpolant rounds to
`u`. -/
theorem roundPoly_eq_of_interpolate {ι : Type*} [DecidableEq ι] (O : Finset ι) (v r : ι → ℂ)
    (hv : Set.InjOn v O) {u : ℤ[X]} (hdeg : u.natDegree < O.card)
    (hu : ∀ c ∈ O, aeval (v c) u = r c) (p : ℂ[X])
    (hp : ∀ k, ‖p.coeff k - (Lagrange.interpolate O v r).coeff k‖ < 1 / 2) :
    roundPoly p O.card = u := by
  refine roundPoly_eq hdeg.le fun k _ => ?_
  have hc : (u.coeff k : ℂ) = (Lagrange.interpolate O v r).coeff k := by
    rw [← map_eq_interpolate O v r hv hdeg hu, coeff_map]
    simp
  rw [hc]
  exact hp k

end GaloisGroups
