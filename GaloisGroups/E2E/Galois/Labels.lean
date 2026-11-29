import Mathlib

/-!
# Galois groups as permutation groups on labelled roots (Section 2.1)

Section 2.1 of the paper labels the roots `α_1, …, α_n` of `f` by the indices `1, …, n`, so that a
permutation group on the labels is a subgroup of `Sym{α_i}`, not only a conjugacy class of subgroups
of `S_n`. Here `f` is a polynomial over a field `F` (in the paper `F = ℚ`, or a number field), and the
roots are taken in a field `E` over which `f` splits (in the paper `E = ℂ`).

* `galPerm f E e`: for a labelling `e : ι ≃ f.rootSet E`, the action of `Gal(f)` on the labels,
  characterized by `e (galPerm f E e σ i) = σ • e i` (`galPerm_apply`).
* `galPerm_injective`, `galPermGroup`, `galPermGroupEquiv`: the action is faithful, and `Gal(f)` is
  isomorphic to its image `galPermGroup f E e ≤ Sym(ι)`.
* `galPermGroup_isPretransitive`: for irreducible `f` the labelled group is transitive.
* `card_labels`, `exists_labelling`: for separable `f` there are `natDegree f` labels, and a
  labelling by `Fin (natDegree f)` exists.
* `galPerm_rootsEquivRoots`: the labelled group does not depend on the field in which the roots are
  taken.
* `splittingFieldLabel`, `splittingFieldLabel_galPerm`: the same labels as roots in the splitting
  field, where `Gal(f)` acts by field automorphisms; this is the form used for resolvents.
* `galPermGroup_isPretransitive_int`: the case of a primitive irreducible `f ∈ ℤ[x]` with complex
  labels.
-/

namespace GaloisGroups

open Polynomial

section Labels

variable {F : Type*} [Field F] (f : F[X]) (E : Type*) [Field E] [Algebra F E]
  [Fact ((f.map (algebraMap F E)).Splits)] {ι : Type*}

/-- The action of `Gal(f)` on the labels `ι` of the roots of `f` in `E`: the permutation
`e⁻¹ ∘ σ ∘ e`. -/
noncomputable def galPerm (e : ι ≃ f.rootSet E) : f.Gal →* Equiv.Perm ι :=
  (Equiv.permCongrHom e.symm).toMonoidHom.comp (Gal.galActionHom f E)

/-- The label of `σ(α_i)` is `galPerm f E e σ i`. -/
theorem galPerm_apply (e : ι ≃ f.rootSet E) (σ : f.Gal) (i : ι) :
    e (galPerm f E e σ i) = σ • e i := by
  change e (e.symm (Gal.galActionHom f E σ (e.symm.symm i))) = σ • e i
  rw [Equiv.apply_symm_apply, Equiv.symm_symm]
  rfl

theorem galPerm_eq_iff (e : ι ≃ f.rootSet E) (σ : f.Gal) (i j : ι) :
    galPerm f E e σ i = j ↔ σ • e i = e j := by
  rw [← galPerm_apply, e.apply_eq_iff_eq]

/-- `Gal(f)` acts faithfully on the labels. -/
theorem galPerm_injective (e : ι ≃ f.rootSet E) : Function.Injective (galPerm f E e) :=
  (Equiv.permCongrHom e.symm).injective.comp (Gal.galActionHom_injective f E)

/-- `Gal(f)` as a permutation group on the labels. -/
noncomputable def galPermGroup (e : ι ≃ f.rootSet E) : Subgroup (Equiv.Perm ι) :=
  (galPerm f E e).range

/-- `Gal(f)` is isomorphic to the labelled permutation group. -/
noncomputable def galPermGroupEquiv (e : ι ≃ f.rootSet E) : f.Gal ≃* galPermGroup f E e :=
  MonoidHom.ofInjective (galPerm_injective f E e)

/-- A permutation of the labels belongs to the labelled Galois group exactly when it is induced by
an element of `Gal(f)`. -/
theorem mem_galPermGroup_iff (e : ι ≃ f.rootSet E) (π : Equiv.Perm ι) :
    π ∈ galPermGroup f E e ↔ ∃ σ : f.Gal, ∀ i, σ • e i = e (π i) := by
  refine ⟨fun ⟨σ, hσ⟩ => ⟨σ, fun i => by rw [← hσ, galPerm_apply]⟩, fun ⟨σ, hσ⟩ => ⟨σ, ?_⟩⟩
  ext i
  exact (galPerm_eq_iff f E e σ i (π i)).2 (hσ i)

/-- For irreducible `f`, the labelled Galois group is transitive. -/
theorem galPermGroup_isPretransitive (hf : Irreducible f) (e : ι ≃ f.rootSet E) :
    MulAction.IsPretransitive (galPermGroup f E e) ι := by
  have := Gal.galAction_isPretransitive f E hf
  refine ⟨fun i j => ?_⟩
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq f.Gal (e i) (e j)
  exact ⟨⟨galPerm f E e σ, σ, rfl⟩, (galPerm_eq_iff f E e σ i j).2 hσ⟩

/-- For separable `f`, the number of labels is the degree. -/
theorem card_labels [Fintype ι] (hf : f.Separable) (e : ι ≃ f.rootSet E) :
    Fintype.card ι = f.natDegree := by
  rw [Fintype.card_congr e]
  exact card_rootSet_eq_natDegree hf (Fact.out)

/-- For separable `f`, the roots can be labelled by `Fin (natDegree f)`. -/
theorem exists_labelling (hf : f.Separable) : Nonempty (Fin f.natDegree ≃ f.rootSet E) :=
  ⟨(Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hf Fact.out)).symm⟩

/-- The labelled Galois group does not depend on the field in which the roots are taken: moving
the labels along the equivariant bijection `rootsEquivRoots` gives the same permutations. -/
theorem galPerm_rootsEquivRoots (E' : Type*) [Field E'] [Algebra F E']
    [Fact ((f.map (algebraMap F E')).Splits)] (e : ι ≃ f.rootSet E) :
    galPerm f E' (e.trans (Gal.rootsEquivRoots f E E')) = galPerm f E e := by
  ext σ i
  apply ((galPerm_eq_iff f E' (e.trans (Gal.rootsEquivRoots f E E')) σ i _).2)
  simp only [Equiv.trans_apply]
  rw [Gal.smul_rootsEquivRoots, ← galPerm_apply]

/-- The labelled group does not depend on the field in which the roots are taken. -/
theorem galPermGroup_rootsEquivRoots (E' : Type*) [Field E'] [Algebra F E']
    [Fact ((f.map (algebraMap F E')).Splits)] (e : ι ≃ f.rootSet E) :
    galPermGroup f E' (e.trans (Gal.rootsEquivRoots f E E')) = galPermGroup f E e := by
  rw [galPermGroup, galPermGroup, galPerm_rootsEquivRoots]

/-- The labels as roots in the splitting field. -/
noncomputable def splittingFieldLabel (e : ι ≃ f.rootSet E) : ι ≃ f.rootSet f.SplittingField :=
  e.trans (Gal.rootsEquivRootsAux f E).symm

/-- In the splitting field, `Gal(f)` acts on the labelled roots by field automorphisms:
`σ(α_i) = α_{σ i}`. -/
theorem splittingFieldLabel_galPerm (e : ι ≃ f.rootSet E) (σ : f.Gal) (i : ι) :
    ((splittingFieldLabel f E e (galPerm f E e σ i) : f.rootSet f.SplittingField) :
        f.SplittingField) = σ (splittingFieldLabel f E e i) := by
  simp only [splittingFieldLabel, Equiv.trans_apply, galPerm_apply, Gal.smul_def,
    Equiv.symm_apply_apply]
  rfl

/-- The embedding of the splitting field into `E` maps the root with label `i` to `e i`. -/
theorem algebraMap_splittingFieldLabel (e : ι ≃ f.rootSet E) (i : ι) :
    algebraMap f.SplittingField E (splittingFieldLabel f E e i) = e i := by
  have h := congrArg Subtype.val ((Gal.rootsEquivRootsAux f E).apply_symm_apply (e i))
  rw [← h]
  rfl

end Labels

section Integer

/-- **Gauss's lemma** in the form used for `f ∈ ℤ[x]`: a primitive irreducible integer polynomial
is irreducible over `ℚ`. -/
theorem irreducible_map_rat {f : ℤ[X]} (hp : f.IsPrimitive) (hf : Irreducible f) :
    Irreducible (f.map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).1 hf

instance fact_splits_complex (f : ℚ[X]) : Fact ((f.map (algebraMap ℚ ℂ)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

/-- For a primitive irreducible `f ∈ ℤ[x]` with complex roots labelled by `ι`, the Galois group over
`ℚ` is a transitive permutation group on the labels. -/
theorem galPermGroup_isPretransitive_int {f : ℤ[X]} (hp : f.IsPrimitive) (hf : Irreducible f)
    {ι : Type*} (e : ι ≃ (f.map (Int.castRingHom ℚ)).rootSet ℂ) :
    MulAction.IsPretransitive (galPermGroup (f.map (Int.castRingHom ℚ)) ℂ e) ι :=
  galPermGroup_isPretransitive _ ℂ (irreducible_map_rat hp hf) e

/-- For a primitive irreducible `f ∈ ℤ[x]`, the complex roots can be labelled by
`Fin (natDegree f)`. -/
theorem exists_labelling_int {f : ℤ[X]} (hp : f.IsPrimitive) (hf : Irreducible f) :
    Nonempty (Fin f.natDegree ≃ (f.map (Int.castRingHom ℚ)).rootSet ℂ) := by
  have h := exists_labelling (f.map (Int.castRingHom ℚ)) ℂ (irreducible_map_rat hp hf).separable
  rwa [natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ))] at h

end Integer

end GaloisGroups
