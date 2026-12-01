import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Algebra.Order.AbsoluteValue.Int
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Size bounds for resolvents

A monic integer polynomial whose complex image is a product of linear factors with roots of norm at
most `B` has coefficients of norm at most `(1 + B)^M`, where `M` is the number of factors
(`norm_coeff_prod_X_sub_C_le`, `coeff_natAbs_le_of_map_prod`). Its discriminant is then bounded by
the determinant of the Sylvester matrix (`discr_natAbs_le_of_coeff_bound`).
-/

open Polynomial Finset
open scoped Nat

namespace GaloisGroups.E2E.OuterSubs

/-- **Coefficients of a product of linear factors.** If every `v i` has norm at most `B`, every
coefficient of `∏ i, (X - C (v i))` has norm at most `(1 + B)^M`, `M` the number of factors. -/
theorem norm_coeff_prod_X_sub_C_le {ι : Type*} [Fintype ι] (v : ι → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) (k : ℕ) :
    ‖(∏ i : ι, (X - C (v i))).coeff k‖ ≤ (1 + B) ^ Fintype.card ι := by
  classical
  have hmain : ∀ s : Finset ι, ∀ k : ℕ,
      ‖(∏ i ∈ s, (X - C (v i))).coeff k‖ ≤ (1 + B) ^ s.card := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro k
      by_cases hk : k = 0
      · subst hk
        simp
      · simp [coeff_one, hk]
    | insert a s ha ih =>
      intro k
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      set Q : ℂ[X] := ∏ i ∈ s, (X - C (v i)) with hQ
      have hQb : ∀ k : ℕ, ‖Q.coeff k‖ ≤ (1 + B) ^ s.card := ih
      have hva : ‖v a‖ ≤ B := hv a
      rcases k with _ | m
      · have hc : ((X - C (v a)) * Q).coeff 0 = - v a * Q.coeff 0 := by
          rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]
          ring
        rw [hc]
        simp only [neg_mul, norm_neg, norm_mul]
        calc ‖v a‖ * ‖Q.coeff 0‖ ≤ B * (1 + B) ^ s.card := by
              gcongr
              exact hQb 0
          _ ≤ (1 + B) * (1 + B) ^ s.card := by
              have hS : 0 ≤ (1 + B) ^ s.card := by positivity
              nlinarith [hB]
          _ = (1 + B) ^ (s.card + 1) := by ring
      · have hc : ((X - C (v a)) * Q).coeff (m + 1) = Q.coeff m - v a * Q.coeff (m + 1) := by
          rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul]
        rw [hc]
        calc ‖Q.coeff m - v a * Q.coeff (m + 1)‖
            ≤ ‖Q.coeff m‖ + ‖v a * Q.coeff (m + 1)‖ := norm_sub_le _ _
          _ = ‖Q.coeff m‖ + ‖v a‖ * ‖Q.coeff (m + 1)‖ := by rw [norm_mul]
          _ ≤ (1 + B) ^ s.card + B * (1 + B) ^ s.card := by
              have hS : 0 ≤ (1 + B) ^ s.card := by positivity
              gcongr
              · exact hQb m
              · exact hQb (m + 1)
          _ = (1 + B) ^ (s.card + 1) := by ring
  simpa using hmain Finset.univ k

/-- **Coefficient bound from the complex product.** If `R : ℤ[X]` maps to `∏ i, (X - C (v i))`
and every `v i` has norm at most `N`, then every coefficient of `R` has absolute value at most
`(2N)^M`, `M` the number of factors. -/
theorem coeff_natAbs_le_of_map_prod {ι : Type*} [Fintype ι] {R : ℤ[X]} (v : ι → ℂ) {N : ℕ}
    (hR : R.map (Int.castRingHom ℂ) = ∏ i : ι, (X - C (v i)))
    (hN : 1 ≤ N) (hv : ∀ i, ‖v i‖ ≤ (N : ℝ)) (k : ℕ) :
    (R.coeff k).natAbs ≤ (2 * N) ^ Fintype.card ι := by
  have h1 : ‖(R.map (Int.castRingHom ℂ)).coeff k‖ ≤ (1 + (N : ℝ)) ^ Fintype.card ι := by
    rw [hR]
    exact norm_coeff_prod_X_sub_C_le v (by positivity) hv k
  have h1' : ‖((R.coeff k : ℤ) : ℂ)‖ ≤ (1 + (N : ℝ)) ^ Fintype.card ι := by
    simpa [coeff_map] using h1
  have h2 : ((R.coeff k).natAbs : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ Fintype.card ι := by
    have hnorm : ‖((R.coeff k : ℤ) : ℂ)‖ = ((R.coeff k).natAbs : ℝ) := by
      simp
    rw [← hnorm]
    refine h1'.trans ?_
    have hN' : (1 + (N : ℝ)) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    calc (1 + (N : ℝ)) ^ Fintype.card ι ≤ (2 * (N : ℝ)) ^ Fintype.card ι :=
          pow_le_pow_left₀ (by positivity) hN' _
      _ = ((2 * N : ℕ) : ℝ) ^ Fintype.card ι := by push_cast; ring
  exact_mod_cast h2

/-- **A coefficient of the derivative is bounded by `d C`.** -/
theorem natAbs_derivative_coeff_le {p : ℤ[X]} {C d : ℕ} (hd : p.natDegree ≤ d)
    (hC : ∀ k, (p.coeff k).natAbs ≤ C) (k : ℕ) :
    (p.derivative.coeff k).natAbs ≤ d * C := by
  rw [coeff_derivative, Int.natAbs_mul]
  by_cases hk : k + 1 ≤ p.natDegree
  · have h1 : (k + 1) ≤ d := hk.trans hd
    have h2 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [h2]
    calc (p.coeff (k + 1)).natAbs * (k + 1) ≤ C * d := Nat.mul_le_mul (hC (k + 1)) h1
      _ = d * C := Nat.mul_comm _ _
  · have hzero : p.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    simp

/-- **The entries of the Sylvester matrix are bounded by `max m n * C`.** -/
theorem natAbs_sylvester_entry_le {p : ℤ[X]} {C : ℕ} (hC : ∀ k, (p.coeff k).natAbs ≤ C)
    {m n : ℕ} (hm : p.natDegree ≤ m) (hm1 : 1 ≤ m)
    (i j : Fin (m + n)) :
    (sylvester p p.derivative m n i j).natAbs ≤ max m n * C := by
  rw [sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.addCases_left]
    split_ifs with h
    · calc (p.derivative.coeff ((i : ℕ) - (j : ℕ))).natAbs ≤ m * C :=
          natAbs_derivative_coeff_le (p := p) hm hC _
        _ ≤ max m n * C := Nat.mul_le_mul_right C (le_max_left _ _)
    · simp
  | right j =>
    simp only [Fin.addCases_right]
    split_ifs with h
    · calc (p.coeff ((i : ℕ) - (j : ℕ))).natAbs ≤ C := hC _
        _ ≤ max m n * C := by
            have hpos : 0 < max m n := lt_of_lt_of_le hm1 (le_max_left _ _)
            calc C = 1 * C := (one_mul C).symm
              _ ≤ max m n * C := Nat.mul_le_mul_right C hpos
    · simp

/-- **A resultant is bounded by the determinant size of the Sylvester matrix.** -/
theorem natAbs_resultant_le {p : ℤ[X]} {C : ℕ} (hC : ∀ k, (p.coeff k).natAbs ≤ C)
    {m n : ℕ} (hm : p.natDegree ≤ m) (hm1 : 1 ≤ m) :
    (resultant p p.derivative m n).natAbs ≤
      (m + n)! * (max m n * C) ^ (m + n) := by
  rw [resultant]
  have h := Matrix.det_le (A := sylvester p p.derivative m n) (abv := AbsoluteValue.abs)
    (x := ((max m n * C : ℕ) : ℤ)) (fun i j => by
      have hle := natAbs_sylvester_entry_le hC hm hm1 i j
      have hle' : (((sylvester p p.derivative m n i j).natAbs : ℤ)) ≤
          ((max m n * C : ℕ) : ℤ) := by exact_mod_cast hle
      simpa using hle')
  have h' : (((sylvester p p.derivative m n).det.natAbs : ℤ)) ≤
      (((m + n)! * (max m n * C) ^ (m + n) : ℕ) : ℤ) := by
    simpa using h
  exact_mod_cast h'

/-- **Discriminant bound from a coefficient bound.** For monic `p : ℤ[X]` whose coefficients have
absolute value at most `C`, the discriminant is at most `(2d)! (d C)^{2d}` in absolute value. -/
theorem discr_natAbs_le_of_coeff_bound {p : ℤ[X]} (hm : p.Monic) {C : ℕ}
    (hC : ∀ k, (p.coeff k).natAbs ≤ C) :
    p.discr.natAbs ≤
      (p.natDegree + (p.natDegree - 1))! * (p.natDegree * C) ^ (p.natDegree + (p.natDegree - 1)) := by
  by_cases hd : p.natDegree = 0
  · have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hm hd
    subst hp1
    simp [discr]
  have hpos : 0 < p.degree := by
    rw [← natDegree_pos_iff_degree_pos]
    omega
  have hres := resultant_deriv (f := p) hpos
  rw [hm.leadingCoeff, mul_one] at hres
  have hs : ((-1 : ℤ) ^ (p.natDegree * (p.natDegree - 1) / 2)) *
      ((-1 : ℤ) ^ (p.natDegree * (p.natDegree - 1) / 2)) = 1 := by
    rw [← pow_add]
    have : p.natDegree * (p.natDegree - 1) / 2 + p.natDegree * (p.natDegree - 1) / 2 =
        2 * (p.natDegree * (p.natDegree - 1) / 2) := by ring
    rw [this, pow_mul]
    norm_num
  have hdiscr : p.discr =
      (-1 : ℤ) ^ (p.natDegree * (p.natDegree - 1) / 2) *
        resultant p p.derivative p.natDegree (p.natDegree - 1) := by
    rw [hres, ← mul_assoc, hs, one_mul]
  rw [hdiscr, Int.natAbs_mul]
  have hs1 : ((-1 : ℤ) ^ (p.natDegree * (p.natDegree - 1) / 2)).natAbs = 1 := by
    rw [Int.natAbs_pow]
    simp
  rw [hs1, one_mul]
  have hm1 : 1 ≤ p.natDegree := by omega
  have h := natAbs_resultant_le hC (m := p.natDegree) (n := p.natDegree - 1) le_rfl hm1
  simpa [Nat.max_eq_left (by omega : p.natDegree - 1 ≤ p.natDegree)] using h

end GaloisGroups.E2E.OuterSubs
