import GaloisGroups.E2E.OuterSubs.ChebGoodCount

/-!
# The Chebotarev scan avoiding a prescribed integer, with an explicit bound

`ScanBound.chebScanQuot` produces a prime `p ∤ disc f` with a Frobenius label congruent modulo a
normal subgroup. For the coord clause of `ModelOK` the scan must also avoid the primes dividing an
integer `D` (the resolvent discriminants). This file proves the variant: if `D ≠ 0` is divisible by
`disc f` and `T` dominates `|Gal(fixedField N)| + deg f + polySize f` and `log D`, then the prime
satisfies `p ∤ D` and `p ≤ K T^{K/δ}`.
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

set_option linter.style.haveILetI false in
/-- **The corrected ChebScan avoiding a prescribed integer.** Assume `QRH δ` with `0 < δ ≤ 1/2`
and the analytic literature. There is `K` such that for every monic `f ∈ ℤ[X]` with `disc f ≠ 0`,
labelling `ℓ`, normal subgroup `N ⊴ Gal(f)` with `Δ_{L^N} ≥ 3`, every `D ≠ 0` divisible by
`disc f`, every `T ≥ |Gal(L^N/ℚ)| + deg f + polySize f + 2` with `log D ≤ T²`, and every
`g ∈ Gal(f)`, there is a prime `p ∤ D` with `p ≤ K T^{K/δ}` and a Frobenius label at `p`
congruent to a conjugate of `g` modulo `N`. -/
theorem chebScanQuotAvoid {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) :
    ∃ K : ℕ, ∀ (f : ℤ[X]), f.Monic → f.discr ≠ 0 → ∀ (ℓ : Labelling f),
      ∀ (N : Subgroup ((fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField)) [N.Normal],
      3 ≤ absDisc (fixedField N) →
      ∀ (D T : ℕ), D ≠ 0 → f.discr.natAbs ∣ D →
        Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) + f.natDegree + polySize f + 2 ≤ T →
        Real.log (D : ℝ) ≤ (T : ℝ) ^ 2 →
        ∀ g : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField,
          ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ (D : ℤ) ∧
            (p : ℝ) ≤ K * (T : ℝ) ^ ((K : ℝ) / δ) ∧
            ∃ h σ : (fQ f).SplittingField ≃ₐ[ℚ] (fQ f).SplittingField,
              σ * (h * g * h⁻¹)⁻¹ ∈ N ∧
              IsFrobLab ℓ p (galLabEquiv ℓ (σ : (fQ f).Gal) : Equiv.Perm (Fin f.natDegree)) := by
  obtain ⟨c, hc⟩ := exists_frobLab_mod_normal_avoid (hlit.fsw δ hδ hδ2)
  obtain ⟨K, hK⟩ := choose_x c hδ hδ2
  refine ⟨K, fun f hf hd ℓ N _ hΔ D T hD hdvd hT hlogD g => ?_⟩
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable :=
    separable_map_of_discr hf _ (by rw [eq_intCast, Int.cast_ne_zero]; exact hd)
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  set M := fixedField N
  set m := Nat.card (M ≃ₐ[ℚ] M)
  have hm : (m : ℝ) = Module.finrank ℚ M := by
    rw [← IsGalois.card_aut_eq_finrank]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.card_pos (α := M ≃ₐ[ℚ] M)
  have hmT : (m : ℝ) ≤ (T : ℝ) := by
    have : m ≤ T := by omega
    exact_mod_cast this
  have hT1 : 1 ≤ T := by omega
  have hs : (0 : ℝ) ≤ polySize f := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T := by positivity
  -- `log D` dominates `log |disc f|`
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hdiscpos : 0 < (f.discr.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 hd
  have hDle : (f.discr.natAbs : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hdvd
  have hlogle : Real.log (f.discr.natAbs : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log hdiscpos hDle
  -- the Serre bound with `log D`
  set B : ℝ := (((Module.finrank ℚ M : ℝ) - 1) +
    (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2) *
      Real.log (D : ℝ) with hBdef
  have hcoef0 : (0 : ℝ) ≤ ((Module.finrank ℚ M : ℝ) - 1) +
      (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2 := by
    have h1 : (1 : ℝ) ≤ Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
    have h2 : 0 ≤ Real.log (Module.finrank ℚ M) := Real.log_nonneg h1
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2 := by
      positivity
    linarith
  have hlogΔ : Real.log (absDisc M) ≤ B := by
    refine (serre_bound_log_discr hlit.serre hf hd M).trans ?_
    rw [hBdef]
    exact mul_le_mul_of_nonneg_left hlogle hcoef0
  have hl3 : 1 ≤ Real.log (absDisc M) := by
    have : Real.exp 1 ≤ absDisc M := le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hΔ
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hB1 : 1 ≤ B := hl3.trans hlogΔ
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hcoef : ((Module.finrank ℚ M : ℝ) - 1) +
      (Module.finrank ℚ M : ℝ) * Real.log (Module.finrank ℚ M) / Real.log 2 ≤ 3 * (T : ℝ) ^ 2 := by
    rw [← hm]
    have hlm : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    have h1 : (m : ℝ) * Real.log m / Real.log 2 ≤ 2 * (m * m) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  have hB : B ≤ 18 * (T : ℝ) ^ 4 := by
    rw [hBdef]
    calc _ ≤ (3 * (T : ℝ) ^ 2) * (T : ℝ) ^ 2 :=
          mul_le_mul hcoef hlogD (by positivity) (by positivity)
      _ = 3 * (T : ℝ) ^ 4 := by ring
      _ ≤ 18 * (T : ℝ) ^ 4 := by
          have : (0 : ℝ) ≤ (T : ℝ) ^ 4 := by positivity
          nlinarith
  -- the count of primes dividing `D`
  have hω : (D.primeFactors.card : ℝ) ≤ 2 * (T : ℝ) ^ 2 := by
    have h1 := card_primeFactors_mul_log_two_le hD
    have hc0 : (0 : ℝ) ≤ D.primeFactors.card := Nat.cast_nonneg _
    nlinarith [h1, hlogD, hl2, sq_nonneg ((T : ℝ) - 1)]
  have hW : 4 * (D.primeFactors.card : ℝ) * m ≤ 48 * (T : ℝ) ^ 3 := by
    have hc0 : (0 : ℝ) ≤ D.primeFactors.card := Nat.cast_nonneg _
    have h4 : 4 * (D.primeFactors.card : ℝ) ≤ 4 * (2 * (T : ℝ) ^ 2) := by
      have : (4 : ℝ) * (D.primeFactors.card : ℝ) ≤ 4 * (2 * (T : ℝ) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hω (by norm_num)
      exact this
    calc 4 * (D.primeFactors.card : ℝ) * m = (4 * (D.primeFactors.card : ℝ)) * m := by ring
      _ ≤ (4 * (2 * (T : ℝ) ^ 2)) * (T : ℝ) := by
          apply mul_le_mul h4 hmT (by positivity) (by positivity)
      _ = 8 * (T : ℝ) ^ 3 := by ring
      _ ≤ 48 * (T : ℝ) ^ 3 := by
          have : (0 : ℝ) ≤ (T : ℝ) ^ 3 := by positivity
          nlinarith
  obtain ⟨x, hx1, hxthr, hxcount, hxK⟩ := hK (T : ℝ) (by exact_mod_cast hT1) B _ hB1 hB hW
  have hthr : c * Real.log (absDisc M) ^ (1 / δ) * Real.log (Real.log (absDisc M)) ^ (2 / δ) ≤ x :=
    (threshold_le_of_log_le hδ hΔ hlogΔ).trans hxthr
  obtain ⟨p, hp, hpd, -, hpx, h, σ, hN, hfrob⟩ :=
    hc f hf hd ℓ N (hQRH M) hΔ D hD hdvd g x hx1 hthr hxcount
  exact ⟨p, hp, hpd, hpx.trans hxK, h, σ, hN, hfrob⟩

end GaloisGroups.E2E.OuterSubs
