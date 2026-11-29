import GaloisGroups.E2E.Galois.Labels

/-!
# Labelled Galois groups in the form used by the end-to-end development

* `galPermGroup_eq_map`: `galPermGroup f E e` is the image of
  `Polynomial.Gal.galActionHom f E` transported along the labelling.
* `isGalois_splittingField`: the splitting field of a separable polynomial is Galois.
* `isGalois_adjoin_rootSet`, `finiteDimensional_adjoin_rootSet`: for `f` separable and split in `E`,
  the field `L = K(roots of f in E)` (for `K = ℚ`, `IntermediateField.adjoin ℚ (f.rootSet ℂ)`) is a
  finite Galois extension of `K`, so the results of `Resolvent`, `Lemma23` and `Coordinate` apply to
  it.
-/

namespace GaloisGroups

open Polynomial

variable {K : Type*} [Field K] (f : K[X])

/-- The labelled Galois group is the image of `Gal.galActionHom` transported along the labelling. -/
theorem galPermGroup_eq_map (E : Type*) [Field E] [Algebra K E]
    [Fact ((f.map (algebraMap K E)).Splits)] {ι : Type*} (e : ι ≃ f.rootSet E) :
    galPermGroup f E e = (Gal.galActionHom f E).range.map (Equiv.permCongrHom e.symm).toMonoidHom :=
  MonoidHom.range_comp _ _

theorem isGalois_splittingField (hf : f.Separable) : IsGalois K f.SplittingField :=
  IsGalois.of_separable_splitting_field hf

theorem isGalois_adjoin_rootSet {E : Type*} [Field E] [Algebra K E] (hf : f.Separable)
    (hspl : (f.map (algebraMap K E)).Splits) :
    IsGalois K (IntermediateField.adjoin K (f.rootSet E)) := by
  have := IntermediateField.adjoin_rootSet_isSplittingField hspl
  exact IsGalois.of_separable_splitting_field hf

theorem finiteDimensional_adjoin_rootSet {E : Type*} [Field E] [Algebra K E]
    (hspl : (f.map (algebraMap K E)).Splits) :
    FiniteDimensional K (IntermediateField.adjoin K (f.rootSet E)) := by
  have := IntermediateField.adjoin_rootSet_isSplittingField hspl
  exact IsSplittingField.finiteDimensional _ f

end GaloisGroups
