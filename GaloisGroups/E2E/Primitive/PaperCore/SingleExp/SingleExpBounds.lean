import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Explicit bounds for the single-exponential stage

`GaloisGroups.E2E.Primitive.PaperCore.SingleExp.SingleExpBounds`

This module collects the elementary numerical estimates that feed the single-exponential
running-time bound of `Thm 1.2`.  They are pure arithmetic statements, independent of the
group-theoretic development:

* `log2_cube_bound`: `(s + log₂ n)³ ≤ 9 n s³` for `n ≥ 2` and `s ≥ 1`, the absorption of the
  logarithmic factor (`eq:absorb`).
* `dominant_exponent`: the dominant-exponent inequality `B.11`,
  `30 r + 45 r / m + 6 m ≤ 52.5 r + 12` for `2 ≤ m ≤ r`.
* `margin_below_58`: the slack `30 r + 45 r / m + 6 m + 12 ≤ 58 r` below the exponent `58 r`.
  It needs `5 ≤ r`: at `(m, r) = (2, 3)` the two sides are `181.5` and `174`, which is recorded
  in `margin_below_58_false_at_two_three`.
* `Nat.size` product and power bounds: the fibre-height accounting of `Thm B.28`.  The binary
  length of a product is at most the sum of the binary lengths of the factors, hence a fibre of
  height `H` over `d` coordinates has binary length at most `d * Nat.size H ≤ d * (H + 1)`.

## Main results

* `log2_cube_bound`, `pow_log2_le_self`, `log2_pos`, `succ_cube_le_nine_mul_two_pow`.
* `dominant_exponent`, `margin_below_58`, `margin_below_58_false_at_two_three`.
* `natSize_mul_le`, `natSize_prod_le_add_one`, `natSize_prod_le_of_nonempty`,
  `natSize_pow_le`, `natSize_pow_le_add_one`, `natSize_le_add_one`, `natSize_pow_le_explicit`.

## References

* `research/paper_m8/`, `Thm 1.2`, `B.11`, `Thm B.28`, `eq:absorb`; review item `V5 M-04`.
-/

namespace GaloisGroups.E2E.Primitive.PaperCore.SingleExp

open Finset
open scoped BigOperators

/-! ## 1. Absorbing the logarithmic factor (`eq:absorb`) -/

section LogarithmicFactor

/-- `2 ^ log₂ n ≤ n` for `n ≠ 0` (`Nat.pow_log_le_self` for base `2`). -/
theorem pow_log2_le_self {n : ℕ} (hn : n ≠ 0) : 2 ^ Nat.log2 n ≤ n := by
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 hn

/-- `0 < log₂ n` for `n ≥ 2`. -/
theorem log2_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Nat.log2 n := by
  rw [Nat.log2_eq_log_two]
  exact Nat.log_pos (by norm_num) hn

/-- The cubic step `(k + 2)³ ≤ 2 (k + 1)³` for `k ≥ 3`. -/
theorem cube_step (k : ℕ) (hk : 3 ≤ k) : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have h : ((k : ℚ) + 2) ^ 3 ≤ 2 * ((k : ℚ) + 1) ^ 3 := by
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ (k : ℚ) - 3 by linarith)
      (show (0 : ℚ) ≤ (k : ℚ) ^ 2 + 3 * (k : ℚ) + 3 by positivity)]
  exact_mod_cast h

/-- `(k + 1)³ ≤ 9 · 2^k` for `k ≥ 3`, by induction from `k = 3`. -/
theorem cube_bound_aux (k : ℕ) (hk : 3 ≤ k) : (k + 1) ^ 3 ≤ 9 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      calc (k + 1 + 1) ^ 3 = (k + 2) ^ 3 := by ring
        _ ≤ 2 * (k + 1) ^ 3 := cube_step k hk
        _ ≤ 2 * (9 * 2 ^ k) := by gcongr
        _ = 9 * 2 ^ (k + 1) := by ring

/-- `(k + 1)³ ≤ 9 · 2^k` for `k ≥ 1` (the cases `k = 1, 2` are checked directly). -/
theorem succ_cube_le_nine_mul_two_pow (k : ℕ) (hk : 1 ≤ k) : (k + 1) ^ 3 ≤ 9 * 2 ^ k := by
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k <;> norm_num
  · exact cube_bound_aux k h

/-- **`eq:absorb`**: `(s + log₂ n)³ ≤ 9 n s³` for `n ≥ 2` and `s ≥ 1`. -/
theorem log2_cube_bound (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) :
    (s + Nat.log2 n) ^ 3 ≤ 9 * n * s ^ 3 := by
  have hn0 : n ≠ 0 := by omega
  have hk1 : 1 ≤ Nat.log2 n := log2_pos hn
  have h2k : 2 ^ Nat.log2 n ≤ n := pow_log2_le_self hn0
  have hstep : s + Nat.log2 n ≤ s * (Nat.log2 n + 1) := by
    nlinarith [Nat.mul_le_mul_left s hk1]
  calc (s + Nat.log2 n) ^ 3
      ≤ (s * (Nat.log2 n + 1)) ^ 3 := by
        exact Nat.pow_le_pow_left hstep 3
    _ = s ^ 3 * (Nat.log2 n + 1) ^ 3 := by ring
    _ ≤ s ^ 3 * (9 * 2 ^ Nat.log2 n) := by
        exact Nat.mul_le_mul_left _ (succ_cube_le_nine_mul_two_pow _ hk1)
    _ = 9 * 2 ^ Nat.log2 n * s ^ 3 := by ring
    _ ≤ 9 * n * s ^ 3 := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 h2k)

end LogarithmicFactor

/-! ## 2. The dominant-exponent inequality (`B.11`) -/

section DominantExponent

/-- **`B.11`**: `30 r + 45 r / m + 6 m ≤ 52.5 r + 12` for `2 ≤ m ≤ r`.

After clearing the denominator `m` the difference of the sides is
`(3/2) (m - 2) (15 r - 4 m)`, which is nonnegative because `m ≥ 2` and `r ≥ m`. -/
theorem dominant_exponent (m r : ℕ) (hm : 2 ≤ m) (hmr : m ≤ r) :
    (30 * r + 45 * r / m + 6 * m : ℚ) ≤ 52.5 * r + 12 := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hmr' : (m : ℚ) ≤ r := by exact_mod_cast hmr
  have hkey : (0 : ℚ) ≤ (m - 2) * (15 * r - 4 * m) := by
    apply mul_nonneg
    · linarith
    · nlinarith
  field_simp
  nlinarith [hkey]

/-- The margin below `58 r`: `30 r + 45 r / m + 6 m + 12 ≤ 58 r` for `2 ≤ m ≤ r` and
`r ≥ 5`, obtained from `dominant_exponent` and `5.5 r ≥ 24`. -/
theorem margin_below_58 (m r : ℕ) (hm : 2 ≤ m) (hmr : m ≤ r) (hr : 5 ≤ r) :
    (30 * r + 45 * r / m + 6 * m + 12 : ℚ) ≤ 58 * r := by
  have hdom := dominant_exponent m r hm hmr
  have hr' : (5 : ℚ) ≤ r := by exact_mod_cast hr
  have hslack : (52.5 * r + 12 + 12 : ℚ) ≤ 58 * r := by nlinarith
  linarith

/-- The margin inequality with only `3 ≤ r` is false: `(m, r) = (2, 3)` gives `181.5 > 174`. -/
theorem margin_below_58_false_at_two_three :
    ¬ ((30 * 3 + 45 * 3 / 2 + 6 * 2 + 12 : ℚ) ≤ 58 * 3) := by
  norm_num

end DominantExponent

/-! ## 3. Fibre-height accounting (`Thm B.28`) -/

section FibreHeight

/-- The binary length is submultiplicative: `Nat.size (a * b) ≤ Nat.size a + Nat.size b`.
This is `Thm B.28` for a fibre over two coordinates. -/
theorem natSize_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  calc a * b < 2 ^ Nat.size a * 2 ^ Nat.size b :=
        Nat.mul_lt_mul_of_lt_of_le ha hb.le (by positivity)
    _ = 2 ^ (Nat.size a + Nat.size b) := by rw [← Nat.pow_add]

/-- The binary length of a product is at most the sum of the binary lengths of the factors
plus one; the extra `1` is needed only for the empty product (`Nat.size 1 = 1`). -/
theorem natSize_prod_le_add_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Nat.size (s.prod f) ≤ s.sum (fun i => Nat.size (f i)) + 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (natSize_mul_le _ _).trans (Nat.add_le_add_left ih _)

/-- For a nonempty family the binary length of the product is at most the sum of the binary
lengths of the factors. -/
theorem natSize_prod_le_of_nonempty {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hs : s.Nonempty) : Nat.size (s.prod f) ≤ s.sum (fun i => Nat.size (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp at hs
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simp
      · exact (natSize_mul_le _ _).trans (Nat.add_le_add_left (ih hs') _)

/-- The binary length is at most the number plus one: `Nat.size H ≤ H + 1`. -/
theorem natSize_le_add_one (H : ℕ) : Nat.size H ≤ H + 1 := by
  rw [Nat.size_le]
  calc H < 2 ^ H := Nat.lt_two_pow_self
    _ ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ H)

/-- A fibre of height `H` over `d ≥ 1` coordinates: `Nat.size (H ^ d) ≤ d * Nat.size H`. -/
theorem natSize_pow_le (H d : ℕ) (hd : 1 ≤ d) : Nat.size (H ^ d) ≤ d * Nat.size H := by
  have hs : (Finset.range d).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  have h := natSize_prod_le_of_nonempty (Finset.range d) (fun _ => H) hs
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

/-- The unconditional form of the fibre bound, with the empty fibre accounted for:
`Nat.size (H ^ d) ≤ d * Nat.size H + 1`. -/
theorem natSize_pow_le_add_one (H d : ℕ) : Nat.size (H ^ d) ≤ d * Nat.size H + 1 := by
  have h := natSize_prod_le_add_one (Finset.range d) (fun _ => H)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

/-- The explicit form of the fibre bound: `Nat.size (H ^ d) ≤ d * (H + 1)` for `d ≥ 1`. -/
theorem natSize_pow_le_explicit (H d : ℕ) (hd : 1 ≤ d) : Nat.size (H ^ d) ≤ d * (H + 1) :=
  (natSize_pow_le H d hd).trans (Nat.mul_le_mul_left d (natSize_le_add_one H))

end FibreHeight

end GaloisGroups.E2E.Primitive.PaperCore.SingleExp
