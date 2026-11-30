import Mathlib
import GaloisGroups.E2E.Core.OrbitRes
import GaloisGroups.E2E.Core.SymPoly
import GaloisGroups.ResolventPoint

/-!
# Expressions for tuples and sets of labels

* `mvSize_sum_monomial_le`: a sum of monomials with distinct exponents has size at most
  `Σ (bitLen a + deg) + 1`.
* Injective `t`-tuples `x : Fin t ↪ Fin n` are encoded by `tupleExpr c x = Σ_i c^i X_{x_i}`
  (`exprVal_tupleExpr`, `tupleExpr_equivariant`, `mvSize_tupleExpr_le`); some
  `1 ≤ c ≤ t |Ω|² + 1` makes the values injective (`exists_tuple_injective`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {n : ℕ}

/-! ### Sizes of sums of monomials -/

theorem mvSize_sum_monomial_le {ι : Type*} (P : Finset ι) (m : ι → (Fin n →₀ ℕ))
    (hm : Set.InjOn m P) (a : ι → ℤ) :
    mvSize (∑ p ∈ P, MvPolynomial.monomial (m p) (a p)) ≤
      ∑ p ∈ P, (bitLen (a p) + ∑ i, m p i) + 1 := by
  classical
  set Q := ∑ p ∈ P, MvPolynomial.monomial (m p) (a p)
  have hcoeff : ∀ p ∈ P, Q.coeff (m p) = a p := by
    intro p hp
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hqp
      rw [MvPolynomial.coeff_monomial, if_neg]
      exact fun h => hqp (hm hq hp h)
    · intro h; exact absurd hp h
  have hsupp : Q.support ⊆ P.image m := by
    intro s hs
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
    obtain ⟨p, hp, hps⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [MvPolynomial.coeff_monomial] at hps
    split_ifs at hps with h
    · exact Finset.mem_image.2 ⟨p, hp, h⟩
    · exact absurd rfl hps
  unfold mvSize
  have h1 : ∑ s ∈ Q.support, (bitLen (Q.coeff s) + ∑ i, s i) ≤
      ∑ s ∈ P.image m, (bitLen (Q.coeff s) + ∑ i, s i) :=
    Finset.sum_le_sum_of_subset hsupp
  rw [Finset.sum_image hm] at h1
  have h2 : ∑ p ∈ P, (bitLen (Q.coeff (m p)) + ∑ i, m p i) = ∑ p ∈ P, (bitLen (a p) + ∑ i, m p i) :=
    Finset.sum_congr rfl fun p hp => by rw [hcoeff p hp]
  omega

/-! ### Tuples -/

/-- The expression `Σ_i c^i X_{x_i}` of an injective tuple. -/
def tupleExpr {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin t, MvPolynomial.monomial (Finsupp.single (x i) 1) ((c : ℤ) ^ (i : ℕ))

/-- The action of permutations on tuples. -/
def tupleAct {t : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin t ↪ Fin n) : Fin t ↪ Fin n :=
  x.trans π.toEmbedding

theorem exprVal_tupleExpr {f : ℤ[X]} (ℓ : Labelling f) {t : ℕ} (c : ℕ)
    (x : Fin t ↪ Fin f.natDegree) :
    exprVal ℓ (tupleExpr c x) = ∑ i : Fin t, (c : ℂ) ^ (i : ℕ) * (ℓ (x i) : ℂ) := by
  simp [exprVal, tupleExpr, MvPolynomial.aeval_monomial]

theorem tupleExpr_equivariant {f : ℤ[X]} (ℓ : Labelling f) (t c : ℕ) :
    Equivariant ℓ tupleAct (tupleExpr (t := t) c) := by
  intro π _ x
  simp [tupleExpr, tupleAct, exprVal, MvPolynomial.aeval_monomial, MvPolynomial.rename_monomial,
    Finsupp.mapDomain_single]

theorem mvSize_tupleExpr_le {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin n) :
    mvSize (tupleExpr c x) ≤ t * (t * bitLen c + 3) + 1 := by
  refine (mvSize_sum_monomial_le Finset.univ _ ?_ _).trans ?_
  · intro i _ j _ h
    exact x.injective (Finsupp.single_left_injective one_ne_zero h)
  · have : ∀ i : Fin t, bitLen ((c : ℤ) ^ (i : ℕ)) + ∑ k, (Finsupp.single (x i) 1 : Fin n →₀ ℕ) k ≤
        t * bitLen c + 3 := by
      intro i
      have h1 := bitLen_pow_le (c : ℤ) i
      have h2 : (i : ℕ) * bitLen (c : ℤ) ≤ t * bitLen c := Nat.mul_le_mul_right _ i.2.le
      have h3 : ∑ k, (Finsupp.single (x i) 1 : Fin n →₀ ℕ) k = 1 := by
        rw [Finset.sum_eq_single (x i)]
        · simp
        · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
        · simp
      omega
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin t))) => this i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega

/-- **A separating `c` for tuples.** -/
theorem exists_tuple_injective {f : ℤ[X]} (ℓ : Labelling f) (t : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1 ∧
      Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x) := by
  classical
  set φ : (Fin t ↪ Fin f.natDegree) → ℂ[X] := fun x => ∑ i : Fin t, C (ℓ (x i) : ℂ) * X ^ (i : ℕ)
  have hφ : ∀ x y, x ≠ y → φ x - φ y ≠ 0 ∧ (φ x - φ y).natDegree ≤ t := by
    intro x y hxy
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra h; push_neg at h; exact hxy (DFunLike.ext _ _ h)
      intro h0
      have hc := congrArg (fun p => p.coeff i) h0
      simp only [φ, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj (Fin.ext h).symm)])
        (by simp), Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj (Fin.ext h).symm)])
        (by simp), if_pos rfl, if_pos rfl, sub_eq_zero] at hc
      exact hi (ℓ.injective (Subtype.ext hc))
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      · refine (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
        exact (natDegree_C_mul_X_pow_le _ _).trans i.2.le
  obtain ⟨c, hc1, hc2, hinj⟩ := exists_injective_eval φ t hφ
  refine ⟨c, hc1, hc2, fun x y h => hinj ?_⟩
  simp only [φ, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  have h' : exprVal ℓ (tupleExpr c x) = exprVal ℓ (tupleExpr c y) := h
  rw [exprVal_tupleExpr, exprVal_tupleExpr] at h'
  simpa [mul_comm] using h'

end

end GaloisGroups.E2E.Core
