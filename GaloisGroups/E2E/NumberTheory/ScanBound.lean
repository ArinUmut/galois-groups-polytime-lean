import GaloisGroups.E2E.NumberTheory.ScanQuot

/-!
# An explicit scanning bound

Paper reference: D.24 ("every element of `Ḡ` is the Frobenius class of a prime `p ≤ x`, where
`x = poly(n, s)`"), B.32. `choose_x` produces, for `T ≥ 1`, a single `x ≤ K T^{K/δ}` that is above
the threshold of Theorem 2.10 (b) for any `B ≤ 18 T^4` and makes `x / log x` exceed any
`W ≤ 48 T^3`; `K` depends on `δ` and the constant `c` of [FSW26].
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups.E2E

/-- `√x / 2 < x / log x` for `x > 1`. -/
theorem sqrt_div_two_lt_div_log {x : ℝ} (hx : 1 < x) : Real.sqrt x / 2 < x / Real.log x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hlog : 0 < Real.log x := Real.log_pos hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
  have h3 : Real.log x < 2 * Real.sqrt x := by linarith
  have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  rw [div_lt_div_iff₀ (by norm_num) hlog]
  nlinarith

/-- **Choice of the scanning bound.** -/
theorem choose_x {δ : ℝ} (c : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ K : ℕ, ∀ T : ℝ, 1 ≤ T → ∀ B W : ℝ, 1 ≤ B → B ≤ 18 * T ^ 4 → W ≤ 48 * T ^ 3 →
      ∃ x : ℝ, 1 < x ∧ max c 0 * B ^ (1 / δ) * Real.log B ^ (2 / δ) ≤ x ∧
        W < x / Real.log x ∧ x ≤ K * T ^ ((K : ℝ) / δ) := by
  set A := max c 0 * (18 : ℝ) ^ (3 / δ) + 10 ^ 4 with hA
  refine ⟨⌈A⌉₊ + 12, fun T hT B W hB1 hB hW => ?_⟩
  have hc0 : 0 ≤ max c 0 := le_max_right c 0
  have hT0 : 0 < T := by linarith
  have hd1 : 0 < 1 / δ := by positivity
  set x := max (max c 0 * (18 * T ^ 4) ^ (3 / δ)) (10 ^ 4 * T ^ 6) with hxdef
  have hx6 : 10 ^ 4 * T ^ 6 ≤ x := le_max_right _ _
  have hT6 : 1 ≤ T ^ 6 := one_le_pow₀ hT
  have hx1 : 1 < x := by nlinarith
  refine ⟨x, hx1, ?_, ?_, ?_⟩
  · -- threshold
    have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB1
    have hlogB : Real.log B ≤ 18 * T ^ 4 := (Real.log_le_sub_one_of_pos (by linarith)).trans
      (by linarith)
    have h18 : 0 ≤ 18 * T ^ 4 := by positivity
    calc max c 0 * B ^ (1 / δ) * Real.log B ^ (2 / δ)
        ≤ max c 0 * (18 * T ^ 4) ^ (1 / δ) * (18 * T ^ 4) ^ (2 / δ) := by
          have h1 : B ^ (1 / δ) ≤ (18 * T ^ 4) ^ (1 / δ) := Real.rpow_le_rpow (by linarith) hB hd1.le
          have h2 : Real.log B ^ (2 / δ) ≤ (18 * T ^ 4) ^ (2 / δ) :=
            Real.rpow_le_rpow hlogB0 hlogB (by positivity)
          have h3 : 0 ≤ Real.log B ^ (2 / δ) := Real.rpow_nonneg hlogB0 _
          have h4 : 0 ≤ (18 * T ^ 4) ^ (1 / δ) := Real.rpow_nonneg h18 _
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3 h4) hc0
      _ = max c 0 * (18 * T ^ 4) ^ (3 / δ) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
          congr 2; ring
      _ ≤ x := le_max_left _ _
  · -- count
    have hsq : 100 * T ^ 3 ≤ Real.sqrt x := by
      rw [show 100 * T ^ 3 = Real.sqrt ((100 * T ^ 3) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      nlinarith
    have := sqrt_div_two_lt_div_log hx1
    have hT3 : 0 ≤ T ^ 3 := by positivity
    linarith
  · -- the bound `x ≤ K T^{K/δ}`
    have hK : A ≤ ((⌈A⌉₊ + 12 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil A]
    have hexp : (12 : ℝ) / δ ≤ ((⌈A⌉₊ + 12 : ℕ) : ℝ) / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈A⌉₊]
    have hT12 : T ^ ((12 : ℝ) / δ) ≤ T ^ (((⌈A⌉₊ + 12 : ℕ) : ℝ) / δ) :=
      Real.rpow_le_rpow_of_exponent_le hT hexp
    have h6 : T ^ 6 ≤ T ^ ((12 : ℝ) / δ) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hT
      rw [le_div_iff₀ hδ]; push_cast; linarith
    have h18 : (18 * T ^ 4) ^ (3 / δ) = (18 : ℝ) ^ (3 / δ) * T ^ ((12 : ℝ) / δ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast T 4,
        ← Real.rpow_mul hT0.le]
      congr 2; push_cast; ring
    have hTpos : 0 ≤ T ^ ((12 : ℝ) / δ) := by positivity
    have hpow18 : 0 ≤ (18 : ℝ) ^ (3 / δ) := by positivity
    have hxle : x ≤ A * T ^ ((12 : ℝ) / δ) := by
      apply max_le
      · rw [h18, hA]; nlinarith
      · rw [hA]; nlinarith [mul_nonneg (mul_nonneg hc0 hpow18) hTpos]
    calc x ≤ A * T ^ ((12 : ℝ) / δ) := hxle
      _ ≤ ((⌈A⌉₊ + 12 : ℕ) : ℝ) * T ^ (((⌈A⌉₊ + 12 : ℕ) : ℝ) / δ) := by
          apply mul_le_mul hK hT12 hTpos (by positivity)

/-- `log |disc f| ≤ 6 T²` with `T = n + s + 2` or larger. -/
theorem log_discr_le_six_sq {f : ℤ[X]} (hf : f.Monic) {T : ℝ}
    (hT : (f.natDegree : ℝ) + polySize f + 2 ≤ T) : Real.log f.discr.natAbs ≤ 6 * T ^ 2 := by
  have hs : (0 : ℝ) ≤ polySize f := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have hT2 : 0 ≤ T := by linarith
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hf h0, ← C_1, discr_C]
    simp only [Int.natAbs_one, Nat.cast_one, Real.log_one]
    positivity
  have hn1 : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast hpos
  have h := log_natAbs_discr_le hf hpos
  have hl1 : Real.log (2 * f.natDegree) ≤ 2 * f.natDegree :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hl2 : Real.log f.natDegree ≤ f.natDegree :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hl3 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl4 : (polySize f : ℝ) * Real.log 2 ≤ polySize f := by nlinarith [Real.log_two_gt_d9]
  calc Real.log f.discr.natAbs
      ≤ 2 * f.natDegree * (Real.log (2 * f.natDegree) + Real.log f.natDegree +
          polySize f * Real.log 2) := h
    _ ≤ 2 * f.natDegree * (3 * f.natDegree + polySize f) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ ≤ 2 * T * (3 * T) := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 6 * T ^ 2 := by ring

/-- **The corrected `ChebScan` (D.24, B.32), with an explicit bound.** Assume `QRH δ` with
`0 < δ ≤ 1/2` and the analytic literature (WP-0 `AnalyticLiterature`: [FSW26], [Ser81]). There is
`K` such that for every monic `f ∈ ℤ[X]` with `disc f ≠ 0`, labelling `ℓ`, normal subgroup
`N ⊴ Gal(f)` with `Δ_{L^N} ≥ 3`, and `g ∈ Gal(f)`, there is a prime `p ∤ disc f` with
`p ≤ K (m + n + s + 2)^{K/δ}`, `m = |Gal(L^N/ℚ)| = |G/N|`, and a Frobenius label at `p` congruent
modulo `N` to a conjugate of `g`. -/
theorem chebScanQuot {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) :
    ∃ K : ℕ, ∀ (f : ℤ[X]), f.Monic → f.discr ≠ 0 → ∀ (ℓ : Labelling f),
      ∀ (N : Subgroup ((fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField)) [N.Normal],
      3 ≤ absDisc (fixedField N) →
      ∀ g : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField,
        ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ f.discr ∧
          (p : ℝ) ≤ K * ((Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) + f.natDegree +
            polySize f + 2 : ℕ) : ℝ) ^ ((K : ℝ) / δ) ∧
          ∃ h σ : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField,
            σ * (h * g * h⁻¹)⁻¹ ∈ N ∧
            IsFrobLab ℓ p (galLabEquiv ℓ (σ : (fQ f).Gal) : Equiv.Perm (Fin f.natDegree)) := by
  obtain ⟨c, hc⟩ := exists_frobLab_mod_normal (hlit.fsw δ hδ hδ2)
  obtain ⟨K, hK⟩ := choose_x c hδ hδ2
  refine ⟨K, fun f hf hd ℓ N _ hΔ g => ?_⟩
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable :=
    separable_map_of_discr hf _ (by rw [eq_intCast, Int.cast_ne_zero]; exact hd)
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  set M := fixedField N
  set m := Nat.card (M ≃ₐ[ℚ] M)
  have hm : (m : ℝ) = Module.finrank ℚ M := by
    rw [← IsGalois.card_aut_eq_finrank]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.card_pos (α := M ≃ₐ[ℚ] M)
  set T : ℝ := ((m + f.natDegree + polySize f + 2 : ℕ) : ℝ) with hTdef
  have hTc : T = m + f.natDegree + polySize f + 2 := by rw [hTdef]; push_cast; ring
  have hs : (0 : ℝ) ≤ polySize f := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have hT1 : 1 ≤ T := by rw [hTc]; linarith
  have hmT : (m : ℝ) ≤ T := by rw [hTc]; linarith
  have hD := log_discr_le_six_sq hf (T := T) (by rw [hTc]; linarith)
  have hD0 : 0 ≤ Real.log f.discr.natAbs := Real.log_natCast_nonneg _
  -- the Serre bound and the threshold quantity `B`
  set B := (((Module.finrank ℚ M : ℝ) - 1) +
    (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2) *
      Real.log (f.discr.natAbs) with hBdef
  have hlogΔ : Real.log (absDisc M) ≤ B := serre_bound_log_discr hlit.serre hf hd M
  have hl3 : 1 ≤ Real.log (absDisc M) := by
    have : Real.exp 1 ≤ absDisc M := le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hΔ
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hB1 : 1 ≤ B := hl3.trans hlogΔ
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hcoef : ((Module.finrank ℚ M : ℝ) - 1) +
      (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2 ≤ 3 * T ^ 2 := by
    rw [← hm]
    have hlm : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    have h1 : (m : ℝ) * Real.log m / Real.log 2 ≤ 2 * (m * m) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  have hB : B ≤ 18 * T ^ 4 := by
    rw [hBdef]
    calc _ ≤ 3 * T ^ 2 * (6 * T ^ 2) := by
          apply mul_le_mul hcoef hD hD0 (by positivity)
      _ = 18 * T ^ 4 := by ring
  -- the count of primes dividing `disc f`
  have hω : (f.discr.natAbs.primeFactors.card : ℝ) ≤ 12 * T ^ 2 := by
    have h1 := card_primeFactors_mul_log_two_le (Int.natAbs_ne_zero.2 hd)
    nlinarith
  have hW : 4 * (f.discr.natAbs.primeFactors.card : ℝ) * m ≤ 48 * T ^ 3 := by
    have hω0 : (0 : ℝ) ≤ f.discr.natAbs.primeFactors.card := Nat.cast_nonneg _
    calc 4 * (f.discr.natAbs.primeFactors.card : ℝ) * m ≤ 4 * (12 * T ^ 2) * T := by
          apply mul_le_mul (by linarith) hmT (by linarith) (by positivity)
      _ = 48 * T ^ 3 := by ring
  obtain ⟨x, hx1, hxthr, hxcount, hxK⟩ := hK T hT1 B _ hB1 hB hW
  have hthr : c * Real.log (absDisc M) ^ (1 / δ) * Real.log (Real.log (absDisc M)) ^ (2 / δ) ≤ x :=
    (threshold_le_of_log_le hδ hΔ hlogΔ).trans hxthr
  obtain ⟨p, hp, hpd, -, hpx, h, σ, hN, hfrob⟩ :=
    hc f hf hd ℓ N (hQRH M) hΔ g x hx1 hthr hxcount
  exact ⟨p, hp, hpd, hpx.trans hxK, h, σ, hN, hfrob⟩

end GaloisGroups.E2E.NumberTheory