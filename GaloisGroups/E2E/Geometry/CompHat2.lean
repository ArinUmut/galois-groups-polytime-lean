import GaloisGroups.E2E.Geometry.CompHat

/-!
# The computed closure is the abstract closure (computable layer, affine step 2)

In the affine space `K^m` (`IsLineIso (LR Lb) (AffOnLine (K := K)) ι`):

* `lineSet_eq_of_mem`: a point `r ≠ o` of the line `o d` spans the same line `o r = o d`;
* `exists_rep`: every direction has a canonical representative (`isRep`); `rep_unique`: it is unique.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n)

theorem lineSet_affine {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (x y : V) :
    lineSet (AffOnLine (K := K) (V := V)) x y = {z | ∃ t : K, z = x + t • (y - x)} := by
  ext z
  simp only [lineSet, OnJ, Set.mem_setOf_eq]
  constructor
  · rintro (rfl | rfl | ⟨-, ht⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ht
  · rintro ⟨t, ht⟩
    by_cases hxy : x = y
    · subst hxy; left; simpa using ht
    · exact Or.inr (Or.inr ⟨hxy, (show AffOnLine (K := K) x y z from ⟨t, ht⟩)⟩)

section Model

variable {K : Type} [Field K] {m : ℕ} {ι : Fin n ≃ (Fin m → K)}

theorem lineSet_eq_of_mem (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) {d r : Fin n}
    (hr : r ∈ lineSet (LR Lb) o d) (hro : r ≠ o) :
    lineSet (LR Lb) o r = lineSet (LR Lb) o d := by
  apply (Set.image_injective.2 ι.injective)
  rw [hι.image_lineSet, hι.image_lineSet, lineSet_affine (K := K), lineSet_affine (K := K)]
  have hr' : ι r ∈ lineSet (AffOnLine (K := K)) (ι o) (ι d) := by
    rw [← hι.image_lineSet]; exact ⟨r, hr, rfl⟩
  rw [lineSet_affine (K := K)] at hr'
  obtain ⟨s, hs⟩ := hr'
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hro
    apply ι.injective
    simpa using hs
  ext z
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t * s, ?_⟩
    rw [ht, hs, add_sub_cancel_left, smul_smul]
  · rintro ⟨t, ht⟩
    refine ⟨t / s, ?_⟩
    rw [ht, hs, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hs0]

end Model

/-- The canonical representative is unique. -/
theorem rep_unique {r r' : Fin n} (hr : isRep Lb o r = true) (hr' : isRep Lb o r' = true)
    (h : lineSet (LR Lb) o r = lineSet (LR Lb) o r') : r = r' := by
  simp only [isRep, decide_eq_true_eq] at hr hr'
  have h1 : r' ∈ lineSet (LR Lb) o r := by
    rw [h]; exact (OnJb_iff Lb o r' r').1 (by simp [OnJb])
  have h2 : r ∈ lineSet (LR Lb) o r' := by
    rw [← h]; exact (OnJb_iff Lb o r r).1 (by simp [OnJb])
  exact le_antisymm (hr.2 r' hr'.1 ((OnJb_iff Lb o r r').2 h1)) (hr'.2 r hr.1 ((OnJb_iff Lb o r' r).2 h2))

section Model2

variable {K : Type} [Field K] {m : ℕ} {ι : Fin n ≃ (Fin m → K)}

/-- **Every direction has a canonical representative.** -/
theorem exists_rep (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) {d : Fin n} (hd : d ≠ o) :
    ∃ r, isRep Lb o r = true ∧ lineSet (LR Lb) o r = lineSet (LR Lb) o d := by
  classical
  set T : Finset (Fin n) := (lineFin Lb o d).erase o with hT
  have hdT : d ∈ T := by
    rw [hT, Finset.mem_erase]
    exact ⟨hd, by simp [lineFin, OnJb]⟩
  set r := T.min' ⟨d, hdT⟩ with hr
  have hrT : r ∈ T := Finset.min'_mem _ _
  have hro : r ≠ o := (Finset.mem_erase.1 hrT).1
  have hrl : r ∈ lineSet (LR Lb) o d := by
    rw [← coe_lineFin]; exact Finset.mem_coe.2 (Finset.mem_erase.1 hrT).2
  have heq := lineSet_eq_of_mem Lb o hι hrl hro
  refine ⟨r, ?_, heq⟩
  simp only [isRep, decide_eq_true_eq]
  refine ⟨hro, fun z hz hzr => ?_⟩
  have hzl : z ∈ lineSet (LR Lb) o d := by
    rw [← heq]; exact (OnJb_iff Lb o r z).1 hzr
  apply Finset.min'_le
  rw [hT, Finset.mem_erase]
  refine ⟨hz, ?_⟩
  rw [← Finset.mem_coe, coe_lineFin]
  exact hzl

end Model2

end GaloisGroups.E2E.Geometry
