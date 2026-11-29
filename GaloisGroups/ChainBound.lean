import Mathlib

/-!
# The inequality in the proof of Proposition 1.3

For a maximal chain of subfields with degrees `a₀, …, a_{t-1}` (all `≥ 2`) and `k = ∏ a_j`, the proof
of Proposition 1.3 bounds `log |G| ≤ ∑_i (a₀ ⋯ a_{i-1}) log |H_i|` and then uses
`log |H_i| ≤ B a_i` with `B` depending only on `C`. The numerical part is:

* `sum_prod_range_add_two_le`: `∑_{i<t} a₀ ⋯ a_i + 2 ≤ 2 a₀ ⋯ a_{t-1}` (since `a_{i+1} ⋯ a_{t-1} ≥ 2^{t-1-i}`).
* `sum_prod_mul_le`: if `y_i ≤ B a_i` with `B ≥ 0`, then `∑_{i<t} (a₀ ⋯ a_{i-1}) y_i ≤ 2 B k`.
* `log_le_sqrt`, `log_div_sqrt_le_one`: `log a ≤ √a` for `a > 0`, i.e. `log a / √a ≤ 1`, which turns
  `log |H| = O(√a log a)` into `log |H| = O(a)`.

The bounds on `log |H|` from Maróti's theorem and the order of the iterated wreath product are not
formalized.
-/

namespace GaloisGroups

open Finset

/-- `∑_{i<t} a₀ ⋯ a_i + 2 ≤ 2 a₀ ⋯ a_{t-1}` when every `a_j ≥ 2`. -/
theorem sum_prod_range_add_two_le (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (t : ℕ) :
    ∑ i ∈ range t, ∏ j ∈ range (i + 1), a j + 2 ≤ 2 * ∏ j ∈ range t, a j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h2 : 2 * ∏ j ∈ range t, a j ≤ (∏ j ∈ range t, a j) * a t := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (ha t)
    omega

/-- **The inequality in the proof of Proposition 1.3.** If `a_j ≥ 2` for all `j` and
`y_i ≤ B a_i` with `B ≥ 0`, then `∑_{i<t} (a₀ ⋯ a_{i-1}) y_i ≤ 2 B a₀ ⋯ a_{t-1}`. -/
theorem sum_prod_mul_le (a : ℕ → ℕ) (ha : ∀ i, 2 ≤ a i) (t : ℕ) (y : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hy : ∀ i, y i ≤ B * a i) :
    ∑ i ∈ range t, (∏ j ∈ range i, (a j : ℝ)) * y i ≤ 2 * B * ∏ j ∈ range t, (a j : ℝ) := by
  have h1 : ∀ i ∈ range t,
      (∏ j ∈ range i, (a j : ℝ)) * y i ≤ B * ∏ j ∈ range (i + 1), (a j : ℝ) := by
    intro i _
    rw [Finset.prod_range_succ]
    have hP : 0 ≤ ∏ j ∈ range i, (a j : ℝ) := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
    calc (∏ j ∈ range i, (a j : ℝ)) * y i ≤ (∏ j ∈ range i, (a j : ℝ)) * (B * a i) :=
          mul_le_mul_of_nonneg_left (hy i) hP
      _ = B * ((∏ j ∈ range i, (a j : ℝ)) * a i) := by ring
  have h2 : (∑ i ∈ range t, ∏ j ∈ range (i + 1), (a j : ℝ)) + 2 ≤
      2 * ∏ j ∈ range t, (a j : ℝ) := by
    exact_mod_cast sum_prod_range_add_two_le a ha t
  calc ∑ i ∈ range t, (∏ j ∈ range i, (a j : ℝ)) * y i
      ≤ ∑ i ∈ range t, B * ∏ j ∈ range (i + 1), (a j : ℝ) := Finset.sum_le_sum h1
    _ = B * ∑ i ∈ range t, ∏ j ∈ range (i + 1), (a j : ℝ) := by rw [Finset.mul_sum]
    _ ≤ B * (2 * ∏ j ∈ range t, (a j : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hB
    _ = 2 * B * ∏ j ∈ range t, (a j : ℝ) := by ring

/-- `log a ≤ √a` for `a > 0`. -/
theorem log_le_sqrt {a : ℝ} (ha : 0 < a) : Real.log a ≤ Real.sqrt a := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : Real.log a = 2 * Real.log (Real.sqrt a) := by
    rw [Real.log_sqrt ha.le]
    ring
  have h2 : Real.log (Real.sqrt a / 2) ≤ Real.sqrt a / 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h3 : Real.log (Real.sqrt a) = Real.log 2 + Real.log (Real.sqrt a / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h4 := Real.log_two_lt_d9
  rw [h1, h3]
  linarith

/-- `log a / √a ≤ 1` for `a > 0`. -/
theorem log_div_sqrt_le_one {a : ℝ} (ha : 0 < a) : Real.log a / Real.sqrt a ≤ 1 :=
  (div_le_one (Real.sqrt_pos.mpr ha)).mpr (log_le_sqrt ha)

end GaloisGroups
