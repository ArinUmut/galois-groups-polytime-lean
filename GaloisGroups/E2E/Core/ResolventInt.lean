import Mathlib
import GaloisGroups.E2E.Core.Basic
import GaloisGroups.E2E.Galois.Resolvent
import GaloisGroups.E2E.Galois.Interface
import GaloisGroups.E2E.Interface.Contracts

/-!
# Integer polynomials of Galois-stable families of root expressions (B.8, B.17)

For monic `f ∈ ℤ[X]` with complex labels `ℓ`, and a list `E_1, …, E_M` of integral polynomial
expressions in the roots whose multiset of values `{E_j(α)}` is stable under `G = GalLab f ℓ`
(relabelling the variables by any `π ∈ G` permutes the values), the polynomial `∏_j (X - E_j(α))`
is the image of a monic `R ∈ ℤ[X]` (`exists_int_poly_of_stable`). Resolvents `R ∈ ℤ[X]` monic
(Lemma 2.5) and the polynomial of `SymPolySpec` are instances.

The proof works in `L = ℚ(roots of f) ⊆ ℂ`, a finite Galois extension of `ℚ`. Every
`φ ∈ Gal(L/ℚ)` permutes the labelled roots by a permutation `π_φ ∈ G` (`permOfAut`,
`permOfAut_mem`), hence fixes the polynomial; its coefficients are rational
(`exists_map_eq_of_forall_map_eq` of the galois package) and algebraic integers, hence integers.
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

section Aut

variable {F : Type*} [Field F] (p : F[X]) (E : Type*) [Field E] [Algebra F E]
  [Fact ((p.map (algebraMap F E)).Splits)] {ι : Type*}

theorem algEquiv_apply_mem_rootSet (φ : rootField p E ≃ₐ[F] rootField p E)
    (x : p.rootSet E) : ((φ ⟨x, mem_rootField p E x.2⟩ : rootField p E) : E) ∈ p.rootSet E := by
  have hp : p ≠ 0 := by
    intro h
    have := x.2
    simp [h] at this
  rw [mem_rootSet_of_ne hp]
  have h1 : aeval ((⟨x, mem_rootField p E x.2⟩ : rootField p E)) p = 0 := by
    apply Subtype.val_injective
    change (rootField p E).val (aeval _ p) = (0 : E)
    rw [← Polynomial.aeval_algHom_apply]
    exact (mem_rootSet_of_ne hp).1 x.2
  have h2 := Polynomial.aeval_algHom_apply (rootField p E).val
    (φ ⟨x, mem_rootField p E x.2⟩) p
  rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, h1, map_zero, map_zero] at h2
  exact h2

/-- The root map of an automorphism of the field of roots. -/
noncomputable def rootPerm (φ : rootField p E ≃ₐ[F] rootField p E) : Equiv.Perm (p.rootSet E) where
  toFun x := ⟨_, algEquiv_apply_mem_rootSet p E φ x⟩
  invFun x := ⟨_, algEquiv_apply_mem_rootSet p E φ.symm x⟩
  left_inv x := by
    apply Subtype.ext
    change ((φ.symm ⟨((φ ⟨x, _⟩ : rootField p E) : E), _⟩ : rootField p E) : E) = x
    simp
  right_inv x := by
    apply Subtype.ext
    change ((φ ⟨((φ.symm ⟨x, _⟩ : rootField p E) : E), _⟩ : rootField p E) : E) = x
    simp

/-- The permutation of the labels induced by `φ`. -/
noncomputable def permOfAut (e : ι ≃ p.rootSet E) (φ : rootField p E ≃ₐ[F] rootField p E) :
    Equiv.Perm ι :=
  e.trans ((rootPerm p E φ).trans e.symm)

theorem coe_permOfAut (e : ι ≃ p.rootSet E) (φ : rootField p E ≃ₐ[F] rootField p E) (i : ι) :
    (e (permOfAut p E e φ i) : E) = (φ ⟨e i, mem_rootField p E (e i).2⟩ : E) := by
  simp [permOfAut, rootPerm]

theorem permOfAut_mem (e : ι ≃ p.rootSet E) (φ : rootField p E ≃ₐ[F] rootField p E) :
    permOfAut p E e φ ∈ galPermGroup p E e :=
  (mem_galPermGroup_iff_adjoin p E e _).2 ⟨φ, fun i => (coe_permOfAut p E e φ i).symm⟩

end Aut

section Integer

/-- Ring homomorphisms commute with evaluation of integer expressions. -/
theorem ringHom_aeval_int {σ : Type*} {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (x : σ → A) (P : MvPolynomial σ ℤ) : ψ (MvPolynomial.aeval x P) = MvPolynomial.aeval (ψ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

variable {f : ℤ[X]}

theorem isIntegral_root (hm : f.Monic) (x : (fQ f).rootSet ℂ) : IsIntegral ℤ (x : ℂ) := by
  refine ⟨f, hm, ?_⟩
  have h := (mem_rootSet_of_ne ((hm.map (Int.castRingHom ℚ)).ne_zero)).1 x.2
  rw [← algebraMap_int_eq, aeval_map_algebraMap, aeval_def] at h
  exact h

/-- **Integrality (B.8, B.17).** For monic `f ∈ ℤ[X]` and integral expressions `E_j` whose
multiset of values is stable under `GalLab f ℓ`, `∏_j (X - E_j(α))` is the image of a monic
polynomial with integer coefficients. -/
theorem exists_int_poly_of_stable (hm : f.Monic) (hsep : (fQ f).Separable) (ℓ : Labelling f)
    (E : List (MvPolynomial (Fin f.natDegree) ℤ))
    (hstab : ∀ π ∈ GalLab f ℓ, (E.map fun Ej => exprVal ℓ (MvPolynomial.rename π Ej) : Multiset ℂ) =
      (E.map (exprVal ℓ) : Multiset ℂ)) :
    ∃ R : ℤ[X], R.Monic ∧
      R.map (Int.castRingHom ℂ) = (E.map fun Ej => X - C (exprVal ℓ Ej)).prod := by
  classical
  set L := rootField (fQ f) ℂ with hL

  haveI : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep (IsAlgClosed.splits _)
  haveI : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  let lab : Fin f.natDegree → L := fun i => ⟨ℓ i, mem_rootField _ ℂ (ℓ i).2⟩
  let v : MvPolynomial (Fin f.natDegree) ℤ → L := fun P => MvPolynomial.aeval lab P
  have hv : ∀ P, (v P : ℂ) = exprVal ℓ P := fun P =>
    ringHom_aeval_int (L.val : L →+* ℂ) lab P
  let PL : L[X] := (E.map fun Ej => X - C (v Ej)).prod
  have hPL : PL = ((E.map v : Multiset L).map fun x => X - C x).prod := by
    simp [PL, Multiset.map_coe, Multiset.prod_coe, List.map_map, Function.comp_def]
  have hfix : ∀ φ : Gal(L/ℚ), PL.map (φ : L →+* L) = PL := by
    intro φ
    set π := permOfAut (fQ f) ℂ ℓ φ
    have hπ : π ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ φ
    have hφv : ∀ P, φ (v P) = v (MvPolynomial.rename π P) := by
      intro P
      have h1 : φ (v P) = MvPolynomial.aeval ((φ : L →+* L) ∘ lab) P :=
        ringHom_aeval_int (φ : L →+* L) lab P
      have h2 : ((φ : L →+* L) ∘ lab) = lab ∘ π := by
        funext i
        apply Subtype.val_injective
        exact (coe_permOfAut (fQ f) ℂ ℓ φ i).symm
      rw [h1, h2]
      exact (MvPolynomial.aeval_rename _ _ _).symm
    have hms : (E.map (fun P => v (MvPolynomial.rename π P)) : Multiset L) = (E.map v : Multiset L) := by
      apply Multiset.map_injective Subtype.val_injective
      simp only [Multiset.map_coe, List.map_map]
      have := hstab π hπ
      simpa [Function.comp_def, hv] using this
    rw [hPL, Polynomial.map_multiset_prod, Multiset.map_map]
    have : ((fun q : L[X] => q.map (φ : L →+* L)) ∘ fun x => X - C x) =
        (fun x => X - C x) ∘ (φ : L →+* L) := by
      funext x; simp
    have h3 : ((φ : L →+* L) ∘ v) = fun P => v (MvPolynomial.rename π P) := funext hφv
    have hlist : (E.map v).map (φ : L →+* L) = E.map fun P => v (MvPolynomial.rename π P) := by
      rw [List.map_map, h3]
    rw [this, ← Multiset.map_map, Multiset.map_coe, hlist, hms]
  obtain ⟨Q, hQ⟩ := exists_map_eq_of_forall_map_eq PL hfix
  -- the coefficients of `PL` are algebraic integers
  have hlabint : ∀ i, IsIntegral ℤ (lab i) := fun i =>
    (isIntegral_algHom_iff ((L.val : L →+* ℂ).toIntAlgHom) Subtype.val_injective).1
      (isIntegral_root hm (ℓ i))
  have hvint : ∀ P, IsIntegral ℤ (v P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa [v] using isIntegral_algebraMap (R := ℤ) (A := L) (x := a)
    | add P Q hP hQ => simpa [v] using hP.add hQ
    | mul_X P i hP => simpa [v] using hP.mul (hlabint i)
  set S := integralClosure ℤ L
  have hlift : PL ∈ Polynomial.liftsRing (S.val : S →+* L) := by
    refine Subring.list_prod_mem _ fun q hq => ?_
    obtain ⟨Ej, -, rfl⟩ := List.mem_map.1 hq
    refine Subring.sub_mem _ ((lifts_iff_liftsRing _ _).1 (X_mem_lifts _)) ?_
    exact (lifts_iff_liftsRing _ _).1 (by simpa using C_mem_lifts (S.val : S →+* L) ⟨v Ej, hvint Ej⟩)
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at hlift
  have hQint : ∀ k, ∃ y : ℤ, algebraMap ℤ ℚ y = Q.coeff k := by
    intro k
    apply IsIntegrallyClosed.isIntegral_iff.1
    obtain ⟨s, hs⟩ := hlift k
    have h1 : IsIntegral ℤ (algebraMap ℚ L (Q.coeff k)) := by
      rw [← coeff_map, hQ, ← hs]
      exact s.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ L)
      (algebraMap ℚ L).injective).1 h1
  have hQl : Q ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    obtain ⟨y, hy⟩ := hQint k
    exact ⟨y, hy⟩
  have hPLm : PL.Monic := by
    rw [hPL]
    exact monic_multiset_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  have hQm : Q.Monic := monic_of_injective (algebraMap ℚ L).injective (hQ ▸ hPLm)
  obtain ⟨R, hR, -, hRm⟩ := lifts_and_degree_eq_and_monic hQl hQm
  refine ⟨R, hRm, ?_⟩
  have hring : Int.castRingHom ℂ =
      ((L.val : L →+* ℂ).comp (algebraMap ℚ L)).comp (algebraMap ℤ ℚ) := RingHom.ext_int _ _
  rw [hring, ← Polynomial.map_map, ← Polynomial.map_map, hR, hQ, Polynomial.map_list_prod,
    List.map_map]
  congr 1
  refine List.map_congr_left fun Ej _ => ?_
  simp [hv]

end Integer

end GaloisGroups.E2E.Core
