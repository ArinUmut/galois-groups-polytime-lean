import GaloisGroups.E2E.NumberTheory.Prop12Abstract
import GaloisGroups.E2E.Interface.Labels
import GaloisGroups.E2E.Galois.Resolvent

/-!
# Proposition 1.2: `Gal(f)` is primitive

Paper reference: proof of Proposition 1.2, "Its Galois group". If `f ∈ ℤ[X]` has the roots
`Φ_c(w) = Σ_i τ_c(ξ_{i,w_i})`, `w ∈ [5]^k`, and `G = Gal(L/ℚ)` acts on the `ξ_{i,j}` in product
form with the three properties of `Blocks.isPreprimitive`, then `Gal(f)` acts primitively on the
complex roots of `f` (`isPrimitiveGal_of_blocks`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups.E2E

section Final

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {k : ℕ}
  (B : Blocks (L ≃ₐ[ℚ] L) L k) (d c : ℕ)

variable {f : ℤ[X]}
  (hf : (fQ f).map (algebraMap ℚ L) = ∏ w : Fin k → Fin 5, (X - C (B.Phi d c w)))
include hf

theorem splits_fQ : ((fQ f).map (algebraMap ℚ L)).Splits := by
  rw [hf]
  exact Splits.prod fun w _ => Splits.X_sub_C _

/-- The roots `Φ w` of `f` in `L`. -/
theorem mem_rootSet_iff (x : L) : x ∈ (fQ f).rootSet L ↔ ∃ w, B.Phi d c w = x := by
  have hne : (fQ f).map (algebraMap ℚ L) ≠ 0 := by
    rw [hf]
    exact (monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _).ne_zero
  rw [mem_rootSet, aeval_def, eval₂_eq_eval_map]
  constructor
  · rintro ⟨-, h⟩
    rw [hf, eval_prod] at h
    obtain ⟨w, -, hw⟩ := Finset.prod_eq_zero_iff.1 h
    refine ⟨w, ?_⟩
    simp only [eval_sub, eval_X, eval_C] at hw
    exact (sub_eq_zero.1 hw).symm
  · rintro ⟨w, rfl⟩
    refine ⟨fun h0 => hne (by rw [h0]; simp), ?_⟩
    rw [hf, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp)



/-- **Primitivity of `Gal(f)`** (proof of Proposition 1.2, "Its Galois group"). -/
theorem isPrimitiveGal_of_blocks (hinj : Function.Injective (B.Phi d c)) (i₀ : Fin k)
    (htop : ∀ i j : Fin k, ∃ g : L ≃ₐ[ℚ] L, B.τ g i = j)
    (hcoord : ∀ a ∈ alternatingGroup (Fin 5),
      ∃ g : L ≃ₐ[ℚ] L, B.τ g i₀ = i₀ ∧ B.s g i₀ = a)
    (hinert : ∃ g : L ≃ₐ[ℚ] L, ∃ c' : Perm (Fin 5), c' ≠ 1 ∧ B.τ g = 1 ∧ B.s g i₀ = c' ∧
      ∀ l, l ≠ i₀ → B.s g l = 1) :
    IsPrimitiveGal f := by
  classical
  haveI : Fact (((fQ f).map (algebraMap ℚ L)).Splits) := ⟨splits_fQ B d c hf⟩
  haveI : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  letI := B.mulAction
  have hprim : MulAction.IsPreprimitive (L ≃ₐ[ℚ] L) (Fin k → Fin 5) :=
    B.isPreprimitive i₀ htop hcoord hinert
  -- to the roots in `L`
  let ev : (Fin k → Fin 5) →ₑ[Polynomial.Gal.restrict (fQ f) L] (fQ f).rootSet L :=
    { toFun := fun w => ⟨B.Phi d c w, (mem_rootSet_iff B d c hf _).2 ⟨w, rfl⟩⟩
      map_smul' := fun g w => by
        apply Subtype.ext
        rw [Polynomial.Gal.restrict_smul]
        change B.Phi d c (B.actFun g w) = g (B.Phi d c w)
        rw [← B.Phi_smul d c g w]
        rfl }
  have hbij : Function.Bijective ev := by
    refine ⟨fun w w' h => hinj (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨w, hw⟩ := (mem_rootSet_iff B d c hf x.1).1 x.2
    exact ⟨w, Subtype.ext hw⟩
  have hL : MulAction.IsPreprimitive (fQ f).Gal ((fQ f).rootSet L) :=
    (MulAction.isPreprimitive_congr (φ := Polynomial.Gal.restrict (fQ f) L) (f := ev)
      (Polynomial.Gal.restrict_surjective _ _) hbij).1 hprim
  -- to the complex roots
  let tr : (fQ f).rootSet L →ₑ[(id : (fQ f).Gal → (fQ f).Gal)] (fQ f).rootSet ℂ :=
    { toFun := Polynomial.Gal.rootsEquivRoots (fQ f) L ℂ
      map_smul' := fun g x => (Polynomial.Gal.smul_rootsEquivRoots (fQ f) L ℂ g x).symm }
  exact (MulAction.isPreprimitive_congr (φ := (id : (fQ f).Gal → (fQ f).Gal)) (f := tr)
    Function.surjective_id (Polynomial.Gal.rootsEquivRoots (fQ f) L ℂ).bijective).1 hL



omit hf in
/-- **E.6: the polynomial `f ∈ ℤ[X]`.** If the `ξ_{i,j}` are algebraic integers and `Φ_c` is
injective, then `f = ∏_w (X - Φ_c(w))` has integer coefficients. -/
theorem exists_f (hint : ∀ i j, IsIntegral ℤ (B.ξ i j)) (hinj : Function.Injective (B.Phi d c)) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = 5 ^ k ∧
      (fQ f).map (algebraMap ℚ L) = ∏ w : Fin k → Fin 5, (X - C (B.Phi d c w)) := by
  classical
  letI := B.mulAction
  haveI : FiniteDimensional ℚ L := inferInstance
  have heq : ∀ (g : L ≃ₐ[ℚ] L) (w : Fin k → Fin 5),
      B.Phi d c (g • w) = (MonoidHom.id (L ≃ₐ[ℚ] L)) g (B.Phi d c w) := fun g w => by
    rw [MonoidHom.id_apply]
    exact (B.Phi_smul d c g w).symm
  obtain ⟨R, hR⟩ := GaloisGroups.exists_resolvent (K := ℚ) (L := L)
    (MonoidHom.id (L ≃ₐ[ℚ] L)) (B.Phi d c) Function.surjective_id heq
  have hRprod := GaloisGroups.resolvent_eq_prod_minpoly (K := ℚ) (L := L)
    (MonoidHom.id (L ≃ₐ[ℚ] L)) (B.Phi d c) hR Function.surjective_id hinj heq
  have hPhiint : ∀ w, IsIntegral ℤ (B.Phi d c w) := fun w => by
    unfold Blocks.Phi
    have hc : IsIntegral ℤ (c : L) := by
      simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (c : ℤ))
    refine IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => ?_
    exact (hc.pow j).mul ((hint i (w i)).pow j)
  have hmin : ∀ O : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → Fin 5),
      (minpoly ℤ (B.Phi d c O.out)).map (Int.castRingHom ℚ) = minpoly ℚ (B.Phi d c O.out) :=
    fun O => by
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hPhiint O.out)]
      rfl
  have hfQ : fQ (∏ O : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → Fin 5),
      minpoly ℤ (B.Phi d c O.out)) = R := by
    rw [fQ, Polynomial.map_prod, hRprod]
    exact Finset.prod_congr rfl fun O _ => hmin O
  refine ⟨∏ O : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → Fin 5),
    minpoly ℤ (B.Phi d c O.out), monic_prod_of_monic _ _ fun O _ => minpoly.monic (hPhiint _), ?_, ?_⟩
  · have hm : (∏ O : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → Fin 5),
        minpoly ℤ (B.Phi d c O.out)).Monic :=
      monic_prod_of_monic _ _ fun O _ => minpoly.monic (hPhiint _)
    have h1 : (fQ (∏ O : MulAction.orbitRel.Quotient (L ≃ₐ[ℚ] L) (Fin k → Fin 5),
        minpoly ℤ (B.Phi d c O.out))).natDegree = _ := hm.natDegree_map (Int.castRingHom ℚ)
    rw [hfQ, GaloisGroups.natDegree_resolvent (K := ℚ) (L := L) (B.Phi d c) hR] at h1
    rw [← h1]
    simp [Fintype.card_fun]
  · rw [hfQ]; exact hR

end Final

end GaloisGroups.E2E.NumberTheory