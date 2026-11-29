import GaloisGroups.E2E.Galois.Resolvent

/-!
# Lemma 2.3: factors over `K_t` and the pointwise stabilizer

Let `L/F` be a finite Galois extension (in the paper `F = ℚ` and `L` the splitting field of `f`),
`f ∈ F[X]` monic and separable with all roots in `L`, and `α_1, …, α_t ∈ L`. Put
`K_t = F(α_1, …, α_t)` and let `G_{(α)} ≤ Gal(L/F)` be the pointwise stabilizer of the `α_i`.

* `fixingSubgroup_adjoin`: `Gal(L/K_t)`, as the fixing subgroup of `K_t`, is the pointwise
  stabilizer `G_{(α)}`.
* `lemma_2_3`: the monic irreducible factors of `f` over `K_t` correspond bijectively to the
  `G_{(α)}`-orbits on the roots of `f`; the orbit of `β` corresponds to `minpoly K_t β`, which is
  `∏ (X - β')` over the orbit; two roots have the same minimal polynomial over `K_t` exactly when
  an element of `G_{(α)}` maps one to the other.
* `minpoly_adjoin_self`: each `α_i` has minimal polynomial `X - α_i` over `K_t`, so the `α_i` that
  are roots of `f` form the singleton orbits counted by the linear factors; the other orbits are the
  orbits of `G_{(α)}` on the remaining roots.
-/

namespace GaloisGroups

open Polynomial IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The automorphisms fixing `F(S)` are those fixing `S` pointwise. -/
theorem fixingSubgroup_adjoin (S : Set L) :
    (adjoin F S).fixingSubgroup = _root_.fixingSubgroup Gal(L/F) S := by
  apply le_antisymm
  · intro σ hσ
    rw [_root_.mem_fixingSubgroup_iff]
    intro y hy
    exact (mem_fixingSubgroup_iff _ σ).1 hσ y (subset_adjoin F S hy)
  · have h : adjoin F S ≤ fixedField (_root_.fixingSubgroup Gal(L/F) S) := by
      rw [adjoin_le_iff]
      intro y hy
      rw [SetLike.mem_coe, mem_fixedField_iff]
      intro τ hτ
      exact (_root_.mem_fixingSubgroup_iff _).1 hτ y hy
    exact (le_fixedField_iff_le_fixingSubgroup _ _).1 h

variable (F) [FiniteDimensional F L] [IsGalois F L] {τ : Type*} (α : τ → L)

/-- The pointwise stabilizer `G_{(α)}` of the elements `α_i`. -/
abbrev pointwiseStab : Subgroup Gal(L/F) := _root_.fixingSubgroup Gal(L/F) (Set.range α)

/-- The field `K_t = F(α_1, …, α_t)`. -/
abbrev adjoinFamily : IntermediateField F L := adjoin F (Set.range α)

/-- `G_{(α)} ≃* Gal(L/K_t)`, as a homomorphism. -/
noncomputable def stabRho : pointwiseStab F α →* Gal(L/adjoinFamily F α) :=
  ((adjoinFamily F α).fixingSubgroupEquiv.toMonoidHom).comp
    (MulEquiv.subgroupCongr (fixingSubgroup_adjoin (F := F) (Set.range α)).symm).toMonoidHom

omit [FiniteDimensional F L] [IsGalois F L] in
theorem stabRho_surjective : Function.Surjective (stabRho F α) :=
  ((adjoinFamily F α).fixingSubgroupEquiv.surjective).comp
    (MulEquiv.subgroupCongr (fixingSubgroup_adjoin (F := F) (Set.range α)).symm).surjective

omit [FiniteDimensional F L] [IsGalois F L] in
theorem stabRho_apply (σ : pointwiseStab F α) (x : L) : stabRho F α σ x = (σ : Gal(L/F)) x :=
  rfl

omit [FiniteDimensional F L] [IsGalois F L] in
theorem mem_pointwiseStab_iff (σ : Gal(L/F)) : σ ∈ pointwiseStab F α ↔ ∀ i, σ (α i) = α i := by
  rw [_root_.mem_fixingSubgroup_iff, Set.forall_mem_range]
  rfl

variable (f : F[X])

omit [FiniteDimensional F L] [IsGalois F L] in
theorem rootSet_val_smul (σ : pointwiseStab F α) (β : f.rootSet L) :
    ((σ • β : f.rootSet L) : L) = stabRho F α σ (β : L) :=
  rfl

omit [FiniteDimensional F L] [IsGalois F L] in
/-- `f` over `K_t`, mapped to `L`, is the product of `X - β` over its roots. -/
theorem map_map_adjoinFamily (hmon : f.Monic) (hsep : f.Separable)
    (hspl : (f.map (algebraMap F L)).Splits) :
    (f.map (algebraMap F (adjoinFamily F α))).map (algebraMap (adjoinFamily F α) L) =
      ∏ β : f.rootSet L, (X - C (β : L)) := by
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  exact map_eq_prod_rootSet hmon hsep hspl

/-- **Lemma 2.3.** For `f ∈ F[X]` monic, separable and split in `L`, the monic irreducible factors of
`f` over `K_t = F(α_1, …, α_t)` correspond bijectively to the orbits of the pointwise stabilizer
`G_{(α)}` on the roots of `f`; the orbit of a root `β` corresponds to `minpoly K_t β`, whose roots are
the orbit of `β`; and two roots have the same minimal polynomial over `K_t` exactly when they lie in
the same `G_{(α)}`-orbit. -/
theorem lemma_2_3 (hmon : f.Monic) (hsep : f.Separable) (hspl : (f.map (algebraMap F L)).Splits) :
    Nonempty (MulAction.orbitRel.Quotient (pointwiseStab F α) (f.rootSet L) ≃
        {p : (adjoinFamily F α)[X] //
          p.Monic ∧ Irreducible p ∧ p ∣ f.map (algebraMap F (adjoinFamily F α))}) ∧
      (∀ β : f.rootSet L, (minpoly (adjoinFamily F α) (β : L)).map (algebraMap (adjoinFamily F α) L) =
        ∏ β' ∈ orbitFinset (pointwiseStab F α) β, (X - C (β' : L))) ∧
      (∀ β β' : f.rootSet L, minpoly (adjoinFamily F α) (β : L) = minpoly (adjoinFamily F α) (β' : L) ↔
        ∃ σ : Gal(L/F), (∀ i, σ (α i) = α i) ∧ σ (β' : L) = β) := by
  have hφ : Function.Injective (Subtype.val : f.rootSet L → L) := Subtype.val_injective
  have heq := rootSet_val_smul F α f
  refine ⟨⟨orbitFactorEquiv (stabRho F α) Subtype.val (map_map_adjoinFamily F α f hmon hsep hspl)
    (stabRho_surjective F α) hφ heq⟩,
    minpoly_map_eq_prod_orbit (stabRho F α) Subtype.val (stabRho_surjective F α) hφ heq, ?_⟩
  intro β β'
  rw [minpoly_eq_minpoly_iff (stabRho F α) Subtype.val (stabRho_surjective F α) hφ heq,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (mem_pointwiseStab_iff F α σ).1 σ.2, congrArg Subtype.val hσ⟩
  · rintro ⟨σ, hσα, hσβ⟩
    exact ⟨⟨σ, (mem_pointwiseStab_iff F α σ).2 hσα⟩, Subtype.ext hσβ⟩

/-- The degree of the factor of `β` over `K_t` is the size of the `G_{(α)}`-orbit of `β`. -/
theorem natDegree_minpoly_adjoinFamily (β : f.rootSet L) :
    (minpoly (adjoinFamily F α) (β : L)).natDegree = (orbitFinset (pointwiseStab F α) β).card :=
  natDegree_minpoly_eq_card_orbit (stabRho F α) Subtype.val (stabRho_surjective F α)
    Subtype.val_injective (rootSet_val_smul F α f) β

omit [FiniteDimensional F L] [IsGalois F L] in
/-- Each `α_i` has minimal polynomial `X - α_i` over `K_t`. -/
theorem minpoly_adjoin_self (i : τ) :
    minpoly (adjoinFamily F α) (α i) = X - C ⟨α i, subset_adjoin F _ (Set.mem_range_self i)⟩ :=
  minpoly.eq_X_sub_C L (⟨α i, subset_adjoin F _ (Set.mem_range_self i)⟩ : adjoinFamily F α)

omit [FiniteDimensional F L] [IsGalois F L] in
/-- The roots of `f` among the `α_i` are fixed by `G_{(α)}`, so they form singleton orbits. -/
theorem pointwiseStab_smul_eq (σ : pointwiseStab F α) (β : f.rootSet L) (i : τ) (hi : (β : L) = α i) :
    σ • β = β :=
  Subtype.ext (by rw [rootSet_val_smul, stabRho_apply, hi]; exact (mem_pointwiseStab_iff F α σ).1 σ.2 i)

end GaloisGroups
