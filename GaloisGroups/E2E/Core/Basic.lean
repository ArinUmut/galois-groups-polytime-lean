import Mathlib
import GaloisGroups.E2E.Galois.Labels
import GaloisGroups.E2E.Interface.Labels

/-!
# Labelled Galois groups through automorphisms of the field of roots

For `f ∈ F[X]` splitting in `E` and a labelling `e : ι ≃ f.rootSet E`, the labelled group
`galPermGroup f E e` is the set of permutations `π` induced by an `F`-automorphism `φ` of the
field `R = F(roots of f) ⊆ E`: `φ(e i) = e(π i)` (`mem_galPermGroup_iff_adjoin`). The statement
refers only to `R`, so two polynomials with the same field of roots, or two labellings that
differ by a map commuting with `Aut(R/F)`, can be compared directly.

* `coe_galSMul`: the action of `Gal(f)` on roots in `E` is `x ↦ ι(σ(ι⁻¹ x))` for the embedding
  `ι : SF(f) → E`.
* `fieldRange_toAlgHom`: `ι(SF(f)) = F(roots of f in E)`.
* `rootField`, `normal_rootField`, `mem_rootField`.
* `mem_galPermGroup_iff_adjoin`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField

section Field

variable {F : Type*} [Field F] (f : F[X]) (E : Type*) [Field E] [Algebra F E]
  [Fact ((f.map (algebraMap F E)).Splits)]

/-- The field `F(roots of f) ⊆ E`. -/
noncomputable abbrev rootField : IntermediateField F E := adjoin F (f.rootSet E)

/-- The embedding of the splitting field into `E` used by the action on roots. -/
noncomputable abbrev sfEmb : f.SplittingField →ₐ[F] E := IsScalarTower.toAlgHom F f.SplittingField E

theorem coe_galSMul (σ : f.Gal) (x : f.rootSet E) :
    ((σ • x : f.rootSet E) : E) = sfEmb f E (σ ((Gal.rootsEquivRootsAux f E).symm x)) := rfl

theorem sfEmb_rootsEquivRootsAux_symm (x : f.rootSet E) :
    sfEmb f E ((Gal.rootsEquivRootsAux f E).symm x : f.SplittingField) = (x : E) :=
  congrArg Subtype.val ((Gal.rootsEquivRootsAux f E).apply_symm_apply x)

omit [Fact ((f.map (algebraMap F E)).Splits)] in
theorem mem_rootField {x : E} (hx : x ∈ f.rootSet E) : x ∈ rootField f E :=
  subset_adjoin F _ hx

/-- `ι(SF(f)) = F(roots of f in E)`. -/
theorem fieldRange_sfEmb : (sfEmb f E).fieldRange = rootField f E := by
  apply toSubalgebra_injective
  rw [AlgHom.fieldRange_toSubalgebra, adjoin_toSubalgebra_of_isAlgebraic
    fun x hx => isAlgebraic_of_mem_rootSet hx]
  exact (IsSplittingField.adjoin_rootSet_eq_range f.SplittingField f (sfEmb f E)).symm

instance normal_rootField : Normal F (rootField f E) :=
  Normal.of_isSplittingField (hFEp := adjoin_rootSet_isSplittingField (Fact.out))

/-- `SF(f) ≃ F(roots of f in E)` along `ι`. -/
noncomputable def sfEquiv : f.SplittingField ≃ₐ[F] rootField f E :=
  (AlgEquiv.ofInjectiveField (sfEmb f E)).trans (equivOfEq (fieldRange_sfEmb f E))

theorem coe_sfEquiv (y : f.SplittingField) : (sfEquiv f E y : E) = sfEmb f E y := rfl

theorem coe_sfEquiv_symm (z : rootField f E) : sfEmb f E ((sfEquiv f E).symm z) = z := by
  rw [← coe_sfEquiv, AlgEquiv.apply_symm_apply]

/-- **Labelled Galois groups through `Aut(F(roots)/F)`.** -/
theorem mem_galPermGroup_iff_adjoin {ι : Type*} (e : ι ≃ f.rootSet E) (π : Equiv.Perm ι) :
    π ∈ galPermGroup f E e ↔
      ∃ φ : rootField f E ≃ₐ[F] rootField f E, ∀ i,
        (φ ⟨e i, mem_rootField f E (e i).2⟩ : E) = e (π i) := by
  rw [mem_galPermGroup_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨(sfEquiv f E).symm.trans ((σ : f.SplittingField ≃ₐ[F] f.SplittingField).trans
      (sfEquiv f E)), fun i => ?_⟩
    rw [← hσ i, coe_galSMul]
    change sfEmb f E (σ ((sfEquiv f E).symm ⟨e i, _⟩)) = _
    congr 2
    apply (sfEquiv f E).injective
    apply Subtype.val_injective
    rw [AlgEquiv.apply_symm_apply, coe_sfEquiv, sfEmb_rootsEquivRootsAux_symm]
  · rintro ⟨φ, hφ⟩
    refine ⟨((sfEquiv f E).trans (φ.trans (sfEquiv f E).symm) : f.Gal), fun i => ?_⟩
    apply Subtype.val_injective
    change sfEmb f E (((sfEquiv f E).trans (φ.trans (sfEquiv f E).symm))
      ((Gal.rootsEquivRootsAux f E).symm (e i))) = (e (π i) : E)
    rw [← hφ i, AlgEquiv.trans_apply, AlgEquiv.trans_apply, coe_sfEquiv_symm]
    congr 2
    apply Subtype.val_injective
    rw [coe_sfEquiv, sfEmb_rootsEquivRootsAux_symm]

/-- The same characterization for any intermediate field equal to `F(roots of f)`. -/
theorem mem_galPermGroup_iff_adjoin' (R : IntermediateField F E) (hR : rootField f E = R)
    {ι : Type*} (e : ι ≃ f.rootSet E) (π : Equiv.Perm ι) :
    π ∈ galPermGroup f E e ↔
      ∃ φ : R ≃ₐ[F] R, ∀ i, (φ ⟨e i, hR ▸ mem_rootField f E (e i).2⟩ : E) = e (π i) := by
  subst hR
  exact mem_galPermGroup_iff_adjoin f E e π

/-- Two polynomials with the same field of roots, and labellings that differ by a nonzero scalar
`c ∈ F` (`e_g i = c · e_f i`), give the same labelled Galois group. -/
theorem galPermGroup_eq_of_smul {g : F[X]} [Fact ((g.map (algebraMap F E)).Splits)]
    (hR : rootField g E = rootField f E) {ι : Type*} (ef : ι ≃ f.rootSet E)
    (eg : ι ≃ g.rootSet E) (c : F) (hc : c ≠ 0)
    (h : ∀ i, (eg i : E) = algebraMap F E c * ef i) :
    galPermGroup g E eg = galPermGroup f E ef := by
  have hc' : algebraMap F E c ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).2 hc
  ext π
  rw [mem_galPermGroup_iff_adjoin' g E (rootField f E) hR, mem_galPermGroup_iff_adjoin f E]
  refine exists_congr fun φ => forall_congr' fun i => ?_
  have hx : ∀ j (hj : (eg j : E) ∈ rootField f E),
      (⟨(eg j : E), hj⟩ : rootField f E) = c • ⟨(ef j : E), mem_rootField f E (ef j).2⟩ := by
    intro j hj
    apply Subtype.ext
    rw [IntermediateField.coe_smul, Algebra.smul_def, h j]
  rw [hx, Algebra.smul_def, map_mul, AlgEquiv.commutes, IntermediateField.coe_mul, h (π i)]
  change algebraMap F E c * _ = _ ↔ _
  rw [mul_right_inj' hc']

end Field

end GaloisGroups.E2E.Core
