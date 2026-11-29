import GaloisGroups.E2E.Precision.Separation

/-!
# Integer polynomials whose roots form a conjugate-closed family (Section 2.1)

Let `E ⊆ ℂ` be a finite set of algebraic integers, closed under conjugation over `ℚ`. The
polynomial `∏_{e ∈ E} (X - e)` has integer coefficients (`exists_int_poly_eq_prod`): `E` is a
disjoint union of full sets of conjugates, and the product of `X - z` over the conjugates `z` of
`e` is the minimal polynomial of `e` (`prod_rootFinset_minpoly`), which lies in `ℤ[X]`.

If `|e| ≤ B` for all `e ∈ E`, every coefficient has absolute value at most `(1 + B)^|E|`
(`norm_coeff_prod_X_sub_C_le`): the coefficient of `X^k` is `± e_j`, `j = |E| - k`, a sum of
`C(|E|, j)` products of `j` elements of `E`, and `C(|E|, j) B^j ≤ (1 + B)^|E|`. The two facts
together are `exists_int_poly_coeff_le`, the statement of Section 2.1.
-/

namespace GaloisGroups

open Polynomial

/-- A product of complex numbers of absolute value at most `B` has absolute value at most
`B ^ (number of factors)`. -/
theorem norm_prod_le_pow_card {ι : Type*} (t : Finset ι) (f : ι → ℂ) {B : ℝ}
    (hf : ∀ i ∈ t, ‖f i‖ ≤ B) : ‖∏ i ∈ t, f i‖ ≤ B ^ t.card := by
  rw [norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hf

/-- One term of the binomial expansion: `C(n, j) B^j ≤ (1 + B)^n` for `B ≥ 0`, `j ≤ n`. -/
theorem choose_mul_pow_le_one_add_pow {B : ℝ} (hB : 0 ≤ B) {n j : ℕ} (hj : j ≤ n) :
    (n.choose j : ℝ) * B ^ j ≤ (1 + B) ^ n := by
  rw [add_comm, add_pow]
  have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun m => B ^ m * 1 ^ (n - m) * (n.choose m : ℝ)) (fun m _ => by positivity) hmem)
  rw [one_pow, mul_one, mul_comm]

/-- **Coefficient bound.** If `|f i| ≤ B` for `i ∈ s`, every coefficient of
`∏_{i ∈ s} (X - f i)` has absolute value at most `(1 + B)^|s|`. -/
theorem norm_coeff_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (k : ℕ) :
    ‖(∏ i ∈ s, (X - C (f i))).coeff k‖ ≤ (1 + B) ^ s.card := by
  classical
  have hprod : ∏ i ∈ s, (X - C (f i)) = ((s.val.map f).map fun t => X - C t).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hcard : Multiset.card (s.val.map f) = s.card := by simp
  rw [hprod]
  by_cases hk : k ≤ s.card
  · rw [Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, Finset.esymm_map_val,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖∑ t ∈ s.powersetCard (s.card - k), ∏ i ∈ t, f i‖
        ≤ ∑ t ∈ s.powersetCard (s.card - k), ‖∏ i ∈ t, f i‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ s.powersetCard (s.card - k), B ^ (s.card - k) := by
          apply Finset.sum_le_sum
          intro t ht
          rw [Finset.mem_powersetCard] at ht
          rw [← ht.2]
          exact norm_prod_le_pow_card t f fun i hi => hf i (ht.1 hi)
      _ = (s.card.choose (s.card - k) : ℝ) * B ^ (s.card - k) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ (1 + B) ^ s.card := choose_mul_pow_le_one_add_pow hB (Nat.sub_le _ _)
  · rw [coeff_eq_zero_of_natDegree_lt]
    · rw [norm_zero]
      positivity
    · rw [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
      omega

/-- The product of `X - z` over the complex roots `z` of the minimal polynomial of an algebraic
number `e` is that minimal polynomial. -/
theorem prod_rootFinset_minpoly {e : ℂ} (he : IsIntegral ℚ e) :
    ∏ z ∈ ((minpoly ℚ e).aroots ℂ).toFinset, (X - C z) = (minpoly ℚ e).map (algebraMap ℚ ℂ) := by
  classical
  have hsep : (minpoly ℚ e).Separable := (minpoly.irreducible he).separable
  have hnodup : ((minpoly ℚ e).aroots ℂ).Nodup := nodup_roots hsep.map
  have hspl : ((minpoly ℚ e).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hmon : ((minpoly ℚ e).map (algebraMap ℚ ℂ)).Monic := (minpoly.monic he).map _
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnodup]
  exact (hspl.eq_prod_roots_of_monic hmon).symm

/-- **Integrality (Section 2.1).** If `E ⊆ ℂ` is a finite set of algebraic integers closed under
conjugation, then `∏_{e ∈ E} (X - e)` is the image of a monic polynomial with integer
coefficients. -/
theorem exists_int_poly_eq_prod {E : Finset ℂ} (hE : ConjClosed E)
    (hint : ∀ e ∈ E, IsIntegral ℤ e) :
    ∃ P : ℤ[X], P.Monic ∧ P.map (Int.castRingHom ℂ) = ∏ e ∈ E, (X - C e) := by
  classical
  induction E using Finset.strongInduction with
  | H E ih =>
    rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact ⟨1, monic_one, by simp⟩
    obtain ⟨R, hR⟩ : ∃ R : Finset ℂ, R = ((minpoly ℚ e).aroots ℂ).toFinset := ⟨_, rfl⟩
    have heQ : IsIntegral ℚ e := (hint e he).tower_top
    have hRE : R ⊆ E := by
      intro z hz
      rw [hR, Multiset.mem_toFinset, mem_aroots] at hz
      exact hE e he z hz.2
    have heR : e ∈ R := by
      rw [hR, Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero heQ, minpoly.aeval ℚ e⟩
    have hlt : E \ R ⊂ E := Finset.sdiff_ssubset hRE ⟨e, heR⟩
    have hE' : ConjClosed (E \ R) := by
      intro z hz w hw
      rw [Finset.mem_sdiff] at hz ⊢
      refine ⟨hE z hz.1 w hw, fun hwR => hz.2 ?_⟩
      have hzQ : IsIntegral ℚ z := (hint z hz.1).tower_top
      rw [hR, Multiset.mem_toFinset, mem_aroots] at hwR ⊢
      refine ⟨minpoly.ne_zero heQ, ?_⟩
      have h1 : minpoly ℚ e = minpoly ℚ w := isConjRoot_of_aeval_eq_zero heQ hwR.2
      have h2 : minpoly ℚ z = minpoly ℚ w := isConjRoot_of_aeval_eq_zero hzQ hw
      rw [h1, ← h2]
      exact minpoly.aeval ℚ z
    obtain ⟨P', hP'm, hP'⟩ :=
      ih (E \ R) hlt hE' (fun z hz => hint z (Finset.mem_sdiff.1 hz).1)
    refine ⟨minpoly ℤ e * P', (minpoly.monic (hint e he)).mul hP'm, ?_⟩
    rw [Polynomial.map_mul, hP', ← Finset.prod_sdiff hRE, mul_comm (∏ x ∈ E \ R, (X - C x))]
    congr 1
    rw [hR, prod_rootFinset_minpoly heQ,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hint e he), Polynomial.map_map]
    congr 1

/-- **Section 2.1.** A polynomial whose roots form a conjugate-closed family `E` of algebraic
integers of absolute value at most `B` is the image of a unique monic `P ∈ ℤ[X]` of degree `|E|`,
and every coefficient of `P` has absolute value at most `(1 + B)^|E|`. -/
theorem exists_int_poly_coeff_le {E : Finset ℂ} (hE : ConjClosed E)
    (hint : ∀ e ∈ E, IsIntegral ℤ e) {B : ℝ} (hB : 0 ≤ B) (hEB : ∀ e ∈ E, ‖e‖ ≤ B) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = E.card ∧
      P.map (Int.castRingHom ℂ) = ∏ e ∈ E, (X - C e) ∧
      ∀ k, |(P.coeff k : ℝ)| ≤ (1 + B) ^ E.card := by
  classical
  obtain ⟨P, hPm, hP⟩ := exists_int_poly_eq_prod hE hint
  refine ⟨P, hPm, ?_, hP, fun k => ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int P, hP,
      Finset.prod_eq_multiset_prod, natDegree_multiset_prod_X_sub_C_eq_card]
    rfl
  · have h := norm_coeff_prod_X_sub_C_le E (fun e => e) hB hEB k
    rw [← hP, coeff_map] at h
    simpa [Complex.norm_intCast] using h

/-- The integer polynomial of `exists_int_poly_eq_prod` is unique. -/
theorem int_poly_unique {E : Finset ℂ} {P Q : ℤ[X]}
    (hP : P.map (Int.castRingHom ℂ) = ∏ e ∈ E, (X - C e))
    (hQ : Q.map (Int.castRingHom ℂ) = ∏ e ∈ E, (X - C e)) : P = Q :=
  Polynomial.map_injective _ (Int.castRingHom ℂ).injective_int (hP.trans hQ.symm)

end GaloisGroups
