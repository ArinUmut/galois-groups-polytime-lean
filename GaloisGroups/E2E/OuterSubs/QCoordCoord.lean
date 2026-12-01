import GaloisGroups.E2E.OuterSubs.QCoordBil
import GaloisGroups.E2E.Geometry.QWitt

/-!
# Family (Q): ingredients of the coordinate map of the point set

* `symp_indep`: a family of differences with a symplectic (partner) pairing is linearly independent.
* `exists_orth_vect`: if `2 ^ k < n`, two labels have the same pairings with a `k`-family, so their
  difference is a nonzero vector orthogonal to the family (pigeonhole, no linear algebra).

These are two of the three ingredients of the coordinate map `cc x = M (Rv x + Rv o)`; the third is
the search that produces the symplectic family of `2d` differences.

Uncharged local work: `exists_orth_vect` is a pass over the labels, `k` pairings each.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

namespace QCoordMap

variable {n d : ℕ}

/-- The difference of a pair of labels. -/
def Vp (R : Fin n → V2 d) (p : Fin n × Fin n) : V2 d := R p.1 + R p.2

/-- **A symplectic family of differences is linearly independent.**  `τ` pairs up the indices. -/
theorem symp_indep {k : ℕ} {w : Fin k → V2 d} {τ : Fin k → Fin k}
    (hτ : ∀ i, τ (τ i) = i)
    (hsymp : ∀ i j : Fin k, stdSympF2 d (w i) (w j) = if j = τ i then 1 else 0)
    (c : Fin k → ZMod 2)
    (hzero : (∑ i, c i • w i) = 0) : c = 0 := by
  funext i
  have h1 : (BLin d) (w (τ i)) (∑ k, c k • w k) = 0 := by
    rw [hzero]; exact map_zero _
  rw [map_sum] at h1
  have h2 : ∀ k : Fin k, (BLin d) (w (τ i)) (c k • w k) = if k = i then c i else 0 := by
    intro k
    rw [map_smul, smul_eq_mul]
    by_cases hk : k = i
    · rw [hk]
      rw [if_pos rfl, BLin_apply, hsymp (τ i) i, hτ i, if_pos rfl, mul_one]
    · rw [if_neg hk, BLin_apply, hsymp (τ i) k]
      have hne : ¬ (k = τ (τ i)) := by rw [hτ]; exact hk
      rw [if_neg hne, mul_zero]
  simp only [h2] at h1
  have h3 : (∑ x : Fin k, (if x = i then c i else 0)) = c i := by
    rw [Finset.sum_ite_eq' Finset.univ i (fun _ => c i), if_pos (Finset.mem_univ i)]
  rw [h3] at h1
  exact h1

/-- **Pigeonhole: a nonzero difference orthogonal to a small family.** -/
theorem exists_orth_vect {k : ℕ} {w : Fin k → V2 d} {R : Fin n → V2 d}
    (hR : Function.Injective R) (hk : 2 ^ k < n) :
    ∃ x y : Fin n, x ≠ y ∧ R x + R y ≠ 0 ∧ ∀ i : Fin k, stdSympF2 d (w i) (R x + R y) = 0 := by
  classical
  have hnot : ¬ Function.Injective (fun x : Fin n => fun i : Fin k => stdSympF2 d (w i) (R x)) := by
    intro hinj
    have h1 : Fintype.card (Fin n) ≤ Fintype.card (Fin k → ZMod 2) :=
      Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card] at h1
    omega
  obtain ⟨x, y, hg, hxy⟩ := Function.not_injective_iff.1 hnot
  refine ⟨x, y, hxy, ?_, ?_⟩
  · intro h
    apply hxy
    apply hR
    exact eq_of_add_eq_zero_V2 h
  · intro i
    have hi := congrFun hg i
    rw [B_add_right, hi]
    exact QCoord.z2_self _

end QCoordMap

end GaloisGroups.E2E.OuterSubs
