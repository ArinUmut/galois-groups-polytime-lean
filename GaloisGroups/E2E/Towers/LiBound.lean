import Mathlib

/-!
# The logarithmic integral and the threshold of Theorem C2 (3)

* `Li x = ∫_2^x dt / log t` (the definition of the plan, §2.5), and `Li_ge`:
  `(x - 2) / log x ≤ Li x` for `x ≥ 2`.
* `li_dominates`: for `y ≥ 2`, `0 < δ ≤ 1/2`, `1/δ ≤ y`, `ℓ ≤ y`, `a ≥ 1` and a natural `K`,
  the point `X = y ^ (C/δ)`, with the explicit `C = K + 4 + 8 (⌈4a⌉ + K + 4)`, satisfies
  `a y^K X^{1-δ} (ℓ + log X) < Li X`. In the proof of Theorem C2 (3), `y = δ^{-1} p log|disc f|`,
  `ℓ = δ^{-1} log|disc f|`, and `a y^K X^{1-δ} (ℓ + log X)` bounds the error term of the prime sum.
-/

namespace GaloisGroups

open Real

/-- The logarithmic integral `Li x = ∫_2^x dt / log t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

theorem Li_ge {x : ℝ} (hx : 2 ≤ x) : (x - 2) / Real.log x ≤ Li x := by
  have hcont : ContinuousOn (fun t => 1 / Real.log t) (Set.uIcc 2 x) := by
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.div continuousOn_const (Real.continuousOn_log.mono ?_) ?_
    · intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1]
    · intro t ht
      exact (Real.log_pos (by linarith [ht.1])).ne'
  have hmono : ∫ _ in (2 : ℝ)..x, 1 / Real.log x ≤ ∫ t in (2 : ℝ)..x, 1 / Real.log t := by
    refine intervalIntegral.integral_mono_on hx intervalIntegrable_const
      hcont.intervalIntegrable fun t ht => ?_
    have ht0 : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact one_div_le_one_div_of_le ht0 (Real.log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  unfold Li
  calc (x - 2) / Real.log x = (x - 2) * (1 / Real.log x) := by ring
    _ ≤ _ := hmono

theorem eighty_one_mul_cube_lt (M : ℕ) (hM : 1 ≤ M) : 81 * M ^ 3 < 256 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    have h1 : (M + 1) ^ 3 ≤ 8 * M ^ 3 := by
      have : M + 1 ≤ 2 * M := by omega
      calc (M + 1) ^ 3 ≤ (2 * M) ^ 3 := Nat.pow_le_pow_left this 3
        _ = 8 * M ^ 3 := by ring
    calc 81 * (M + 1) ^ 3 ≤ 8 * (81 * M ^ 3) := by nlinarith
      _ < 8 * 256 ^ M := by omega
      _ ≤ 256 ^ (M + 1) := by rw [pow_succ]; omega

/-- **The threshold of Theorem C2 (3).** -/
theorem li_dominates {y δ ℓ a : ℝ} (K : ℕ) (hy : 2 ≤ y) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hδy : 1 / δ ≤ y) (hℓ : ℓ ≤ y) (ha : 1 ≤ a) :
    a * y ^ K * ((y ^ (((K + 4 + 8 * (⌈4 * a⌉₊ + K + 4) : ℕ) : ℝ) / δ)) ^ (1 - δ) *
      (ℓ + Real.log (y ^ (((K + 4 + 8 * (⌈4 * a⌉₊ + K + 4) : ℕ) : ℝ) / δ)))) <
      Li (y ^ (((K + 4 + 8 * (⌈4 * a⌉₊ + K + 4) : ℕ) : ℝ) / δ)) := by
  set A : ℕ := ⌈4 * a⌉₊ with hA
  set M : ℕ := A + K + 4 with hM
  set N : ℕ := 8 * M with hN
  set C : ℕ := K + 4 + N with hCdef
  set X : ℝ := y ^ ((C : ℝ) / δ) with hX
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hC0 : (0 : ℝ) < C := by linarith
  have hlogy0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogy : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy0]
  have hX0 : 0 < X := Real.rpow_pos_of_pos hy0 _
  -- `C / δ ≥ 2`
  have hCδ : 2 ≤ (C : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hX4 : 4 ≤ X := by
    have h1 : y ^ (2 : ℝ) ≤ X := Real.rpow_le_rpow_of_exponent_le hy1 hCδ
    have h2 : (4 : ℝ) ≤ y ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    linarith
  have hlogX : Real.log X = (C : ℝ) / δ * Real.log y := Real.log_rpow hy0 _
  have hlogX0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogXle : Real.log X ≤ C * y ^ 2 := by
    rw [hlogX]
    have h1 : (C : ℝ) / δ = C * (1 / δ) := by ring
    rw [h1, sq]
    have := mul_le_mul hδy hlogy hlogy0.le (by linarith)
    calc (C : ℝ) * (1 / δ) * Real.log y = C * ((1 / δ) * Real.log y) := by ring
      _ ≤ C * (y * y) := mul_le_mul_of_nonneg_left this hC0.le
  -- `X ^ (1 - δ) = X / y ^ C`
  have hXpow : X ^ (1 - δ) = X / y ^ C := by
    rw [hX, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast, ← Real.rpow_sub hy0]
    congr 1
    field_simp
  -- lower bound for `Li X`
  have hLi : X / (2 * (C * y ^ 2)) ≤ Li X := by
    refine le_trans ?_ (Li_ge (by linarith))
    rw [div_le_div_iff₀ (by positivity) hlogX0]
    nlinarith
  -- `4 a C² < 2 ^ N ≤ y ^ N`
  have hA4 : 4 * a ≤ A := Nat.le_ceil _
  have hnat : 81 * M ^ 3 < 256 ^ M := eighty_one_mul_cube_lt M (by omega)
  have hCM : (C : ℝ) ≤ 9 * M := by exact_mod_cast (show C ≤ 9 * M by omega)
  have hAM : (A : ℝ) ≤ M := by exact_mod_cast (show A ≤ M by omega)
  have hkey : 4 * a * (C : ℝ) ^ 2 < 2 ^ N := by
    have h256 : ((256 : ℝ)) ^ M = 2 ^ N := by
      rw [hN, pow_mul]
      norm_num
    have hcast : (81 : ℝ) * (M : ℝ) ^ 3 < 256 ^ M := by exact_mod_cast hnat
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    calc 4 * a * (C : ℝ) ^ 2 ≤ (A : ℝ) * (9 * (M : ℝ)) ^ 2 := by
          apply mul_le_mul hA4 (pow_le_pow_left₀ hC0.le hCM 2) (sq_nonneg _) (Nat.cast_nonneg _)
      _ ≤ (M : ℝ) * (9 * (M : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hAM (sq_nonneg _)
      _ = 81 * (M : ℝ) ^ 3 := by ring
      _ < 256 ^ M := hcast
      _ = 2 ^ N := h256
  have hyN : (2 : ℝ) ^ N ≤ y ^ N := pow_le_pow_left₀ (by norm_num) hy N
  have hyC : y ^ C = y ^ (K + 4) * y ^ N := by rw [hCdef, pow_add]
  -- the main comparison
  have hsum : ℓ + Real.log X ≤ 2 * C * y ^ 2 := by
    have : y ≤ C * y ^ 2 := by nlinarith
    linarith
  have hyK4 : 0 < y ^ (K + 4) := pow_pos hy0 _
  calc a * y ^ K * (X ^ (1 - δ) * (ℓ + Real.log X))
      ≤ a * y ^ K * (X / y ^ C * (2 * C * y ^ 2)) := by
        rw [hXpow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = X / (2 * (C * y ^ 2)) * (4 * a * C ^ 2 * y ^ (K + 4) / y ^ C) := by
        field_simp
        ring
    _ < X / (2 * (C * y ^ 2)) * 1 := by
        apply mul_lt_mul_of_pos_left _ (by positivity)
        rw [div_lt_one (by positivity), hyC]
        calc 4 * a * C ^ 2 * y ^ (K + 4) < 2 ^ N * y ^ (K + 4) :=
              mul_lt_mul_of_pos_right hkey hyK4
          _ ≤ y ^ N * y ^ (K + 4) := mul_le_mul_of_nonneg_right hyN hyK4.le
          _ = y ^ (K + 4) * y ^ N := by ring
    _ = X / (2 * (C * y ^ 2)) := mul_one _
    _ ≤ Li X := hLi

end GaloisGroups
