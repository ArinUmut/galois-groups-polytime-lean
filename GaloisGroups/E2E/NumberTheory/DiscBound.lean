import GaloisGroups.E2E.NumberTheory.Reduction
import GaloisGroups.E2E.Interface.Data

/-!
# The discriminant of an integer polynomial has polynomial bit size

Paper reference: Lemma 2.11 ("this is `poly(n_M, n, s)`", B.31), Proposition 4.9 and Theorem C2
(bounds in terms of `log |disc f|`). For monic `f ∈ ℤ[X]` of degree `n` and bit size
`s = polySize f` (WP-0 `Data`), `disc f = ± Res(f, f')` is the determinant of a
`(2n-1) × (2n-1)` matrix with entries of absolute value at most `n 2^s`, so
`|disc f| ≤ (2n)! (n 2^s)^{2n}` (`natAbs_discr_le`) and
`log |disc f| ≤ 2n log(2n) + 2n (log n + s log 2)` (`log_natAbs_discr_le`).
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups.E2E

theorem natAbs_coeff_le_two_pow_polySize (f : ℤ[X]) (i : ℕ) :
    (f.coeff i).natAbs ≤ 2 ^ polySize f := by
  by_cases hi : i ≤ f.natDegree
  · have h1 : (f.coeff i).natAbs < 2 ^ Nat.size (f.coeff i).natAbs := Nat.lt_size_self _
    have h2 : Nat.size (f.coeff i).natAbs + 1 ≤ polySize f := by
      have := Finset.single_le_sum (f := fun j => bitLen (f.coeff j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      exact this
    calc (f.coeff i).natAbs ≤ 2 ^ Nat.size (f.coeff i).natAbs := h1.le
      _ ≤ 2 ^ polySize f := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem abs_coeff_le (f : ℤ[X]) (i : ℕ) : |f.coeff i| ≤ (f.natDegree : ℤ) * 2 ^ polySize f ∨
    f.natDegree = 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · exact Or.inr h
  · left
    have := natAbs_coeff_le_two_pow_polySize f i
    have h' : |f.coeff i| ≤ 2 ^ polySize f := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    calc |f.coeff i| ≤ 2 ^ polySize f := h'
      _ ≤ (f.natDegree : ℤ) * 2 ^ polySize f :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast h)

theorem abs_coeff_derivative_le (f : ℤ[X]) (i : ℕ) :
    |f.derivative.coeff i| ≤ (f.natDegree : ℤ) * 2 ^ polySize f := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ f.natDegree
  · have h1 : |f.coeff (i + 1)| ≤ 2 ^ polySize f := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_coeff_le_two_pow_polySize f (i + 1)
    rw [abs_mul]
    have h2 : |((i : ℤ) + 1)| ≤ f.natDegree := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi
    calc |f.coeff (i + 1)| * |((i : ℤ) + 1)| ≤ 2 ^ polySize f * f.natDegree :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (f.natDegree : ℤ) * 2 ^ polySize f := mul_comm _ _
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, abs_zero]
    positivity

/-- Entries of the Sylvester matrix of `f` and `f'` are bounded by `n 2^s`. -/
theorem abs_sylvester_le (f : ℤ[X]) (i j : Fin (f.natDegree + (f.natDegree - 1))) :
    |sylvester f f.derivative f.natDegree (f.natDegree - 1) i j| ≤
      (f.natDegree : ℤ) * 2 ^ polySize f := by
  have hB : 0 ≤ (f.natDegree : ℤ) * 2 ^ polySize f := by positivity
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact abs_coeff_derivative_le f _
    · simpa using hB
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · rcases abs_coeff_le f (i - j) with h | h
      · exact h
      · exact absurd i.2 (by omega)
    · simpa using hB

/-- **Discriminant bound.** For monic `f ∈ ℤ[X]` of degree `n` and bit size `s`,
`|disc f| ≤ (2n)! (n 2^s)^{2n}`. -/
theorem natAbs_discr_le {f : ℤ[X]} (hf : f.Monic) :
    f.discr.natAbs ≤
      (2 * f.natDegree).factorial * (f.natDegree * 2 ^ polySize f) ^ (2 * f.natDegree) := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hf h0, ← C_1, discr_C]
    simp
  · have hres := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.1 hpos)
    rw [hf.leadingCoeff, mul_one] at hres
    have hdet := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => abs_sylvester_le f i j)
    rw [Fintype.card_fin] at hdet
    have habs : |f.discr| = |resultant f f.derivative f.natDegree (f.natDegree - 1)| := by
      rw [hres, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hx : (1 : ℤ) ≤ (f.natDegree : ℤ) * 2 ^ polySize f :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hpos) (one_le_pow₀ (by norm_num))
    have hle : |f.discr| ≤ ((2 * f.natDegree).factorial : ℤ) *
        ((f.natDegree : ℤ) * 2 ^ polySize f) ^ (2 * f.natDegree) := by
      rw [habs]
      refine (hdet.trans ?_)
      rw [nsmul_eq_mul]
      apply mul_le_mul _ (pow_le_pow_right₀ hx (by omega)) (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (by omega)
    rw [Int.abs_eq_natAbs] at hle
    exact_mod_cast hle

/-- `log |disc f| ≤ 2n (log (2n) + log n + s log 2)` for monic `f` of degree `n ≥ 1`. -/
theorem log_natAbs_discr_le {f : ℤ[X]} (hf : f.Monic) (hn : 1 ≤ f.natDegree) :
    Real.log f.discr.natAbs ≤
      2 * f.natDegree * (Real.log (2 * f.natDegree) + Real.log f.natDegree +
        polySize f * Real.log 2) := by
  have hn' : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast hn
  have hR : 0 ≤ 2 * (f.natDegree : ℝ) * (Real.log (2 * f.natDegree) + Real.log f.natDegree +
      polySize f * Real.log 2) := by
    have h1 : 0 ≤ Real.log (2 * (f.natDegree : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (f.natDegree : ℝ) := Real.log_nonneg hn'
    have h3 : 0 ≤ (polySize f : ℝ) * Real.log 2 := by positivity
    positivity
  rcases Nat.eq_zero_or_pos f.discr.natAbs with hz | hpos
  · rw [hz, Nat.cast_zero, Real.log_zero]; exact hR
  have hb := natAbs_discr_le hf
  have hfac : (2 * f.natDegree).factorial ≤ (2 * f.natDegree) ^ (2 * f.natDegree) :=
    Nat.factorial_le_pow _
  have hb' : (f.discr.natAbs : ℝ) ≤ ((2 * f.natDegree : ℕ) : ℝ) ^ (2 * f.natDegree) *
      ((f.natDegree : ℝ) * 2 ^ polySize f) ^ (2 * f.natDegree) := by
    have := (hb.trans (Nat.mul_le_mul_right _ hfac))
    exact_mod_cast this
  calc Real.log f.discr.natAbs
      ≤ Real.log (((2 * f.natDegree : ℕ) : ℝ) ^ (2 * f.natDegree) *
          ((f.natDegree : ℝ) * 2 ^ polySize f) ^ (2 * f.natDegree)) :=
        Real.log_le_log (by exact_mod_cast hpos) hb'
    _ = 2 * f.natDegree * (Real.log (2 * f.natDegree) + Real.log f.natDegree +
          polySize f * Real.log 2) := by
        have h2n : (0 : ℝ) < ((2 * f.natDegree : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * f.natDegree)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        ring

end GaloisGroups.E2E.NumberTheory