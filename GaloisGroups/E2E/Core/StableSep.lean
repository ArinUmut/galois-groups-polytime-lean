import Mathlib
import GaloisGroups.E2E.Core.ResolventInt
import GaloisGroups.E2E.Precision.Separation

/-!
# Galois-stable families of root expressions are separated from zero

For monic separable `f ∈ ℤ[X]` with labels `ℓ` and integral expressions `F_i` in the roots whose
set of values is stable under `G = GalLab f ℓ` (relabelling by `π ∈ G` maps each value to a value
of the family), every nonzero value satisfies `|F_i(α)| ≥ (2B)^{-(N+1)²}`, `N` the number of
expressions and `B ≥ 1` a bound for their values (`stable_sep`). The proof applies the separation
lemma of Section 2.1 to the family together with `0`: the family is closed under conjugation
because every automorphism of `ℚ(roots)` permutes the labelled roots by an element of `G`
(`permOfAut`), and its elements are algebraic integers.
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

noncomputable section

variable {f : ℤ[X]}

/-- The labelled roots as elements of `ℚ(roots)`. -/
def labL (ℓ : Labelling f) (i : Fin f.natDegree) : rootField (fQ f) ℂ :=
  ⟨ℓ i, mem_rootField _ ℂ (ℓ i).2⟩

theorem coe_aeval_labL (ℓ : Labelling f) (P : MvPolynomial (Fin f.natDegree) ℤ) :
    ((MvPolynomial.aeval (labL ℓ) P : rootField (fQ f) ℂ) : ℂ) = exprVal ℓ P :=
  ringHom_aeval_int ((rootField (fQ f) ℂ).val : rootField (fQ f) ℂ →+* ℂ) (labL ℓ) P

theorem exprVal_mem_rootField (ℓ : Labelling f) (P : MvPolynomial (Fin f.natDegree) ℤ) :
    exprVal ℓ P ∈ rootField (fQ f) ℂ := by
  rw [← coe_aeval_labL]; exact SetLike.coe_mem _

theorem isIntegral_exprVal (hm : f.Monic) (ℓ : Labelling f) (P : MvPolynomial (Fin f.natDegree) ℤ) :
    IsIntegral ℤ (exprVal ℓ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [exprVal] using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := a)
  | add P Q hP hQ => simpa [exprVal] using hP.add hQ
  | mul_X P i hP => simpa [exprVal] using hP.mul (isIntegral_root hm (ℓ i))

/-- An automorphism of `ℚ(roots)` acts on expression values by relabelling. -/
theorem algEquiv_aeval_labL (ℓ : Labelling f)
    (σ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ) (P : MvPolynomial (Fin f.natDegree) ℤ) :
    σ (MvPolynomial.aeval (labL ℓ) P) =
      MvPolynomial.aeval (labL ℓ) (MvPolynomial.rename (permOfAut (fQ f) ℂ ℓ σ) P) := by
  rw [MvPolynomial.aeval_rename]
  have h1 := ringHom_aeval_int (σ : rootField (fQ f) ℂ →+* rootField (fQ f) ℂ) (labL ℓ) P
  rw [show ((σ : rootField (fQ f) ℂ →+* rootField (fQ f) ℂ) (MvPolynomial.aeval (labL ℓ) P)) =
    σ (MvPolynomial.aeval (labL ℓ) P) from rfl] at h1
  rw [h1]
  congr 2
  funext i
  apply Subtype.val_injective
  exact (coe_permOfAut (fQ f) ℂ ℓ σ i).symm

/-- **Separation from zero.** -/
theorem stable_sep (hm : f.Monic) (ℓ : Labelling f) {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin f.natDegree) ℤ)
    (hF : ∀ π ∈ GalLab f ℓ, ∀ i, ∃ j, exprVal ℓ (MvPolynomial.rename π (F i)) = exprVal ℓ (F j))
    {B : ℝ} (hB : 1 ≤ B) (hFB : ∀ i, ‖exprVal ℓ (F i)‖ ≤ B) (i : ι)
    (hi : exprVal ℓ (F i) ≠ 0) :
    ((2 * B) ^ ((Fintype.card ι + 1) ^ 2))⁻¹ ≤ ‖exprVal ℓ (F i)‖ := by
  classical
  set L := rootField (fQ f) ℂ
  set E : Finset ℂ := insert 0 (Finset.univ.image fun j => exprVal ℓ (F j))
  have hEL : ∀ e ∈ E, e ∈ L := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact zero_mem _
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
      exact exprVal_mem_rootField ℓ (F j)
  have hcc : ConjClosed E := by
    rw [conjClosed_iff_galStable L hEL]
    intro σ x hx
    rcases Finset.mem_insert.1 hx with h0 | hx
    · have : x = 0 := Subtype.ext h0
      rw [this, map_zero]
      exact Finset.mem_insert_self _ _
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx
      have hxj : x = MvPolynomial.aeval (labL ℓ) (F j) := by
        apply Subtype.ext; rw [coe_aeval_labL]; exact hj.symm
      rw [hxj, algEquiv_aeval_labL, coe_aeval_labL]
      obtain ⟨j', hj'⟩ := hF _ (permOfAut_mem (fQ f) ℂ ℓ σ) j
      rw [hj']
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j', Finset.mem_univ _, rfl⟩)
  have hint : ∀ e ∈ E, IsIntegral ℤ e := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact isIntegral_zero
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
      exact isIntegral_exprVal hm ℓ (F j)
  have hEB : ∀ e ∈ E, ‖e‖ ≤ B := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · simp only [norm_zero]; linarith
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 he
      exact hFB j
  have hcard : E.card ≤ Fintype.card ι + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (by simp)) 1)
  have h := separation_of_card_le hcc hint hB hEB hcard
    (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
    (Finset.mem_insert_self 0 _) hi
  rwa [sub_zero] at h

end

end GaloisGroups.E2E.Core
