import Mathlib
import GaloisGroups.E2E.Core.Margin
import GaloisGroups.E2E.Core.CostLib

/-!
# Labelled root approximations: bounds

* `abs_le_two_pow_ratSize`, `den_le_two_pow_ratSize`, `scaleD_le`: magnitudes from bit sizes.
* `norm_root_le`: every complex root of a monic `f ∈ ℤ[X]` has norm at most `2^{size f}` (Cauchy's
  bound).
* `dist_margin`: for a rational point `a` with `|a - x| < |a - y|` (roots `x, y`), the difference
  of distances is at least `2^{-matchExp n T}`, `T ≥ size f + 1 + size a`,
  `matchExp n T = (4T + 5)(2n⁴ + 1)² + 3T + 3`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

/-! ### Magnitudes from bit sizes -/

theorem natAbs_lt_two_pow_bitLen (z : ℤ) : (z.natAbs : ℝ) < 2 ^ (bitLen z - 1) := by
  unfold bitLen
  simp only [Nat.add_sub_cancel]
  exact_mod_cast Nat.lt_size_self z.natAbs

theorem abs_int_le_two_pow_bitLen (z : ℤ) : |(z : ℝ)| ≤ 2 ^ bitLen z := by
  have h := natAbs_lt_two_pow_bitLen z
  have h2 : (2 : ℝ) ^ (bitLen z - 1) ≤ 2 ^ bitLen z :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  rw [Nat.cast_natAbs, Int.cast_abs] at h
  linarith

theorem abs_le_two_pow_ratSize (q : ℚ) : |(q : ℝ)| ≤ 2 ^ ratSize q := by
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [hq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q.den)]
  calc |(q.num : ℝ)| / q.den ≤ |(q.num : ℝ)| := div_le_self (abs_nonneg _) hden
    _ ≤ 2 ^ bitLen q.num := abs_int_le_two_pow_bitLen _
    _ ≤ 2 ^ ratSize q := pow_le_pow_right₀ (by norm_num) (by unfold ratSize; omega)

theorem den_le_two_pow_ratSize (q : ℚ) : (q.den : ℝ) ≤ 2 ^ ratSize q := by
  have h := abs_int_le_two_pow_bitLen (q.den : ℤ)
  rw [Int.cast_natCast, abs_of_nonneg (by positivity)] at h
  exact h.trans (pow_le_pow_right₀ (by norm_num) (by unfold ratSize; omega))

theorem scaleD_le (a : ℚ × ℚ) : (scaleD a : ℝ) ≤ 2 ^ (2 * approxSize a) := by
  unfold scaleD approxSize
  push_cast
  rw [mul_add, pow_add, pow_mul', pow_mul', mul_pow]
  gcongr
  · exact den_le_two_pow_ratSize _
  · exact den_le_two_pow_ratSize _

theorem norm_toC_le (a : ℚ × ℚ) : ‖toC a‖ ≤ 2 ^ (approxSize a + 1) := by
  have h : ‖toC a‖ ≤ |(a.1 : ℝ)| + |(a.2 : ℝ)| := by
    have : toC a = ((a.1 : ℝ) : ℂ) + ((a.2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [toC]
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  refine h.trans ?_
  have h1 := abs_le_two_pow_ratSize a.1
  have h2 := abs_le_two_pow_ratSize a.2
  have h3 : (2 : ℝ) ^ ratSize a.1 ≤ 2 ^ approxSize a :=
    pow_le_pow_right₀ (by norm_num) (by unfold approxSize; omega)
  have h4 : (2 : ℝ) ^ ratSize a.2 ≤ 2 ^ approxSize a :=
    pow_le_pow_right₀ (by norm_num) (by unfold approxSize; omega)
  rw [pow_succ]
  linarith

/-! ### Cauchy's bound -/

theorem bitLen_coeff_le_polySize (f : ℤ[X]) (i : ℕ) (hi : i ≤ f.natDegree) :
    bitLen (f.coeff i) ≤ polySize f := by
  unfold polySize
  exact Finset.single_le_sum (f := fun j => bitLen (f.coeff j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))

/-- **Cauchy's bound.** Every complex root of monic `f ∈ ℤ[X]` has norm at most `2^{size f}`. -/
theorem norm_root_le {f : ℤ[X]} (hm : f.Monic) {z : ℂ} (hz : z ∈ (fQ f).rootSet ℂ) :
    ‖z‖ ≤ 2 ^ polySize f := by
  set p := f.map (Int.castRingHom ℂ) with hpdef
  have hp0 : p ≠ 0 := (hm.map _).ne_zero
  have hroot : p.IsRoot z := by
    have h := (mem_rootSet_of_ne (fQ_ne_zero hm.ne_zero)).1 hz
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map] at h
    rw [IsRoot, hpdef, show Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) from
      RingHom.ext_int _ _]
    exact h
  have hpn : p.natDegree = f.natDegree := hm.natDegree_map _
  have h := IsRoot.norm_lt_cauchyBound hp0 hroot
  have hcb : cauchyBound p ≤ (2 : NNReal) ^ (polySize f - 1) + 1 := by
    unfold cauchyBound
    rw [(hm.map _).leadingCoeff, nnNorm_one, div_one]
    gcongr
    apply Finset.sup_le
    intro i hi
    rw [hpdef, coeff_map, eq_intCast, ← NNReal.coe_le_coe, coe_nnNorm, Complex.norm_intCast]
    push_cast
    have h1 := natAbs_lt_two_pow_bitLen (f.coeff i)
    rw [Nat.cast_natAbs, Int.cast_abs] at h1
    have h2 := bitLen_coeff_le_polySize f i (by have := Finset.mem_range.1 hi; omega)
    exact h1.le.trans (pow_le_pow_right₀ (by norm_num)
      (by omega : bitLen (f.coeff i) - 1 ≤ polySize f - 1))
  have hP : 1 ≤ polySize f := le_trans (by unfold bitLen; omega)
    (bitLen_coeff_le_polySize f 0 (Nat.zero_le _))
  have h3 : ‖z‖ < (2 : ℝ) ^ (polySize f - 1) + 1 := by
    have := lt_of_lt_of_le h hcb
    exact_mod_cast this
  have h4 : (2 : ℝ) ^ (polySize f - 1) + 1 ≤ 2 ^ polySize f := by
    have : (2 : ℝ) ^ polySize f = 2 ^ (polySize f - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [this]
    have : (1 : ℝ) ≤ 2 ^ (polySize f - 1) := one_le_pow₀ (by norm_num)
    linarith
  linarith

/-! ### The margin in powers of two -/

/-- The exponent of the matching margin. -/
def matchExp (n T : ℕ) : ℕ := (4 * T + 5) * (2 * n ^ 4 + 1) ^ 2 + 3 * T + 3

theorem gapBound_le (a : ℚ × ℚ) {T : ℕ} (hT : approxSize a ≤ T) {R : ℝ} (hR : 0 ≤ R)
    (hRT : R ≤ 2 ^ T) : gapBound a R ≤ 2 ^ (4 * T + 4) := by
  unfold gapBound
  have hD : (scaleD a : ℝ) ≤ 2 ^ (2 * T) :=
    (scaleD_le a).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 := abs_le_two_pow_ratSize a.1
  have h2 := abs_le_two_pow_ratSize a.2
  have h1' : |(a.1 : ℝ)| ≤ 2 ^ T :=
    h1.trans (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hT; omega))
  have h2' : |(a.2 : ℝ)| ≤ 2 ^ T :=
    h2.trans (pow_le_pow_right₀ (by norm_num) (by unfold approxSize at hT; omega))
  have hD0 : (0 : ℝ) ≤ scaleD a := by positivity
  have e1 : (2 : ℝ) ^ (4 * T + 4) = 16 * (2 ^ T) ^ 4 := by ring
  have e2 : (2 : ℝ) ^ (2 * T) = (2 ^ T) ^ 2 := by ring
  rw [e1]
  rw [e2] at hD
  set u : ℝ := 2 ^ T
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hsum : |(a.1 : ℝ)| + |(a.2 : ℝ)| ≤ 2 * u := by linarith
  have hR2 : R ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hR hRT 2
  have k1 : 2 * (scaleD a : ℝ) * R ^ 2 ≤ 2 * u ^ 2 * u ^ 2 := by
    have := mul_le_mul hD hR2 (by positivity) (by positivity)
    nlinarith
  have k2 : 4 * ((scaleD a : ℝ) * (|(a.1 : ℝ)| + |(a.2 : ℝ)|)) * R ≤ 4 * (u ^ 2 * (2 * u)) * u := by
    have h5 := mul_le_mul hD hsum (by positivity) (by positivity)
    have h6 := mul_le_mul h5 hRT hR (by positivity)
    nlinarith
  have k3 : (1 : ℝ) ≤ u ^ 4 := one_le_pow₀ hu
  nlinarith

/-- **Matching margin.** -/
theorem dist_margin {f : ℤ[X]} (hm : f.Monic) (hsep : (fQ f).Separable) (a : ℚ × ℚ) {x y : ℂ}
    (hx : x ∈ (fQ f).rootSet ℂ) (hy : y ∈ (fQ f).rootSet ℂ)
    (hlt : ‖toC a - x‖ < ‖toC a - y‖) {T : ℕ} (hT : polySize f + 1 + approxSize a ≤ T) :
    ((2 : ℝ) ^ matchExp f.natDegree T)⁻¹ ≤ ‖toC a - y‖ - ‖toC a - x‖ := by
  set M := (2 * f.natDegree ^ 4 + 1) ^ 2
  set R : ℝ := 2 ^ polySize f
  have hR0 : 0 ≤ R := by positivity
  have hRT : R ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) (by omega)
  have hg := gap_sq_ge f hm hsep a hx hy hlt hR0 fun z hz => norm_root_le hm hz
  have hB := gapBound_le a (by omega : approxSize a ≤ T) hR0 hRT
  have hB1 : 1 ≤ gapBound a R := by
    unfold gapBound
    have : 0 ≤ (scaleD a : ℝ) * (|(a.1 : ℝ)| + |(a.2 : ℝ)|) := by positivity
    nlinarith [sq_nonneg R]
  have hD := (scaleD_le a).trans (pow_le_pow_right₀ (by norm_num) (by omega) :
    (2 : ℝ) ^ (2 * approxSize a) ≤ 2 ^ (2 * T))
  set G := ‖toC a - y‖ ^ 2 - ‖toC a - x‖ ^ 2
  have hGpos : 0 < G := by
    have := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    simp only [G]; linarith
  -- `2^{-(4T+5)M} ≤ D G ≤ 2^{2T} G`
  have h1 : ((2 : ℝ) ^ ((4 * T + 5) * M))⁻¹ ≤ 2 ^ (2 * T) * G := by
    have hpow : (2 * gapBound a R) ^ M ≤ (2 : ℝ) ^ ((4 * T + 5) * M) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by linarith) (by rw [pow_succ]; linarith) M
    calc ((2 : ℝ) ^ ((4 * T + 5) * M))⁻¹ ≤ ((2 * gapBound a R) ^ M)⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) _) hpow
      _ ≤ scaleD a * G := hg
      _ ≤ 2 ^ (2 * T) * G := mul_le_mul_of_nonneg_right hD hGpos.le
  -- the sum of the distances
  have hs : ‖toC a - y‖ + ‖toC a - x‖ ≤ 2 ^ (T + 3) := by
    have ha := norm_toC_le a
    have hx' := norm_root_le hm hx
    have hy' := norm_root_le hm hy
    have e1 : ‖toC a - y‖ ≤ ‖toC a‖ + ‖y‖ := norm_sub_le _ _
    have e2 : ‖toC a - x‖ ≤ ‖toC a‖ + ‖x‖ := norm_sub_le _ _
    have e3 : (2 : ℝ) ^ (approxSize a + 1) ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) (by omega)
    have e4 : (2 : ℝ) ^ polySize f ≤ 2 ^ T := pow_le_pow_right₀ (by norm_num) (by omega)
    have e5 : (2 : ℝ) ^ (T + 3) = 8 * 2 ^ T := by ring
    linarith
  have hspos : 0 < ‖toC a - y‖ + ‖toC a - x‖ := by
    have := norm_nonneg (toC a - x); linarith
  have hdiff : ‖toC a - y‖ - ‖toC a - x‖ = G / (‖toC a - y‖ + ‖toC a - x‖) := by
    field_simp
    ring
  rw [hdiff, le_div_iff₀ hspos]
  have e6 : (2 : ℝ) ^ matchExp f.natDegree T =
      2 ^ ((4 * T + 5) * M) * 2 ^ (2 * T) * 2 ^ (T + 3) := by
    rw [← pow_add, ← pow_add]; congr 1; unfold matchExp; ring
  rw [e6, mul_inv, mul_inv]
  have hpT : (0 : ℝ) < 2 ^ (2 * T) := by positivity
  have h7 : ((2 : ℝ) ^ ((4 * T + 5) * M))⁻¹ * (2 ^ (2 * T))⁻¹ ≤ G := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpT]; linarith
  calc ((2 : ℝ) ^ ((4 * T + 5) * M))⁻¹ * (2 ^ (2 * T))⁻¹ * (2 ^ (T + 3))⁻¹ *
        (‖toC a - y‖ + ‖toC a - x‖)
      ≤ ((2 : ℝ) ^ ((4 * T + 5) * M))⁻¹ * (2 ^ (2 * T))⁻¹ * (2 ^ (T + 3))⁻¹ * 2 ^ (T + 3) := by
        gcongr
    _ = ((2 : ℝ) ^ ((4 * T + 5) * M))⁻¹ * (2 ^ (2 * T))⁻¹ := by
        rw [mul_assoc _ (2 ^ (T + 3))⁻¹, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ G := h7

end

end GaloisGroups.E2E.Core
