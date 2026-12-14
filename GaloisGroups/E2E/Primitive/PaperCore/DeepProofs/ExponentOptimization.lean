import Mathlib.Data.Finset.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents
import GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.PrimeSelect
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.LiftAlignmentAndCycleDisc

/-!
# Exponent optimization, sharp cutoffs, and upgraded `p₀`-adic transfer

`GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.ExponentOptimization`

This module formalizes the 36 algebraic, combinatorial, analytic, and exact-arithmetic theorems
supporting the optimized deterministic complexity bounds `O(n^31 s^2)` (Theorem 1.1 under CFSG),
`O(2^{4.6 r} s_V^2)` (Theorem 1.2(a) under CFSG), `O(2^{10.6 r} s_V^2)` (Theorem 1.2(b),
CFSG-free), the global cutoff lock `(b, c) = (5.1, 5)`, and the quasilinear-in-`s` `p₀`-adic transfer
pipeline across eight groups:

1. Hybrid univariate factoring dominance, Fujiwara root bound and switch (`lem:lll-cost`, with
   Case 2 Vieta lower bound as hypothesis), and discrete log-absorption on powers of `2` (`eq:absorb`).
2. Orbit-sum convexity (`∑ f_i^k ≤ (∑ f_i)^k` and real-exponent `rpow` form).
3. Elementary `|Hom(H, 𝔽_p)| ≤ p^{⌊ρ/p⌋} ≤ 3^{ρ/3}` Legendre and uniform prime-power arithmetic core.
4. Sharp `C = 16/5` and `C = 4` CFSG `GiantCoreTree` potential inequalities.
5. Cutoff `(b, c) = (5.1, 5)` census exceptions, exact `B_comp(m)` component cap (`thm:pa-small`),
   parametrized affine census core at `τ = 3.251` (`prop:rd-affine`), exceptional-Lie margins, and
   strict gap `b > c`.
6. Horner-Tower Landau `6b` margin (`b = 5.1`), padded-square `ε = δ / (4b)` dominance, and
   Table 4 uniform dominance below `31`.
7. Theorem 1.2 CFSG / CFSG-free exponent margins and `cor:subdirect-cost` integer power bounds.
8. Method B multimodular discriminant transfer, Way 1 direct complex Trager alignment without
   `m_z'` denominators, tower-basis denominator unit criteria, half-gcd halving geometric bound,
   prime-power subfield primitive-element existence, `PGL_d(q)` element-order prime-power step,
   classical `lem:order-bounds`(e) uniform `4/3` rational bounds at `c = 5, 6`,
   `lem:order-bounds`(f) elementary `thm:pa-small` element-order bound (`3^l m^15 ≤ m^{6 l}`),
   and Table 6 transfer dominance.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset
open scoped BigOperators
open GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents
open GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer

namespace GaloisGroups.E2E.Primitive.PaperCore.DeepProofs

/-! ## Group 1: Hybrid factoring dominance and sharp `eq:absorb` -/

section HybridFactoringAndAbsorb

/-- In the low-height regime `1 + h ≤ D`, the `D^6 (1 + h)^2` hybrid factoring bound is at most
`D^7 (1 + h)`. -/
theorem hybrid_factoring_low_height_dominance (D h : ℝ) (hD : 2 ≤ D) (hh : 0 ≤ h)
    (hle : 1 + h ≤ D) :
    D ^ 6 * (1 + h) ^ 2 ≤ D ^ 7 * (1 + h) := by
  have hD6 : 0 ≤ D ^ 6 := pow_nonneg (by linarith) 6
  have hh1 : 0 ≤ 1 + h := add_nonneg zero_le_one hh
  have hmul : D ^ 6 * (1 + h) * (1 + h) ≤ D ^ 6 * (1 + h) * D :=
    mul_le_mul_of_nonneg_left hle (mul_nonneg hD6 hh1)
  have h1 : D ^ 6 * (1 + h) ^ 2 = D ^ 6 * (1 + h) * (1 + h) := by ring
  have h2 : D ^ 7 * (1 + h) = D ^ 6 * (1 + h) * D := by ring
  linarith

/-- In the high-height regime `D ≤ 1 + h`, the `D^7 (1 + h)` hybrid factoring bound is at most
`D^6 (1 + h)^2`. -/
theorem hybrid_factoring_high_height_dominance (D h : ℝ) (hD : 2 ≤ D) (hh : 0 ≤ h)
    (hgt : D ≤ 1 + h) :
    D ^ 7 * (1 + h) ≤ D ^ 6 * (1 + h) ^ 2 := by
  have hD6 : 0 ≤ D ^ 6 := pow_nonneg (by linarith) 6
  have hh1 : 0 ≤ 1 + h := add_nonneg zero_le_one hh
  have hmul : D ^ 6 * (1 + h) * D ≤ D ^ 6 * (1 + h) * (1 + h) :=
    mul_le_mul_of_nonneg_left hgt (mul_nonneg hD6 hh1)
  have h1 : D ^ 6 * (1 + h) ^ 2 = D ^ 6 * (1 + h) * (1 + h) := by ring
  have h2 : D ^ 7 * (1 + h) = D ^ 6 * (1 + h) * D := by ring
  linarith

/-- Fujiwara/Vieta coefficient-sensitive hybrid switch (`lem:lll-cost`):
(1) Over any normed field `𝕜` (including `ℂ`), if `0 < R < ‖w‖` and `‖a k‖ ≤ (R / 2)^k` for
    `1 ≤ k ≤ D` (`D ≥ 1`), then `‖∑_{k=1}^D a_k w^{D - k}‖ < ‖w‖^D`, so `w^D + ∑ a_k w^{D-k} ≠ 0`
    (applying at `R = 2^D` gives `|w| ≤ 2^D` whenever `|a_{D-k}| ≤ 2^{k(D-1)}`).
(2) Case 1 (`h_min ≤ D`): `D^6 (1 + h_min)^2 ≤ 2 D^7 (1 + h_min)`.
(3) Case 2 (given the Vieta lower bound `D ≤ 3 (1 + h_min)` as hypothesis):
    `D^7 (1 + h_min) ≤ 3 D^6 (1 + h_min)^2`. -/
theorem fujiwara_vieta_hybrid_switch :
    (∀ {𝕜 : Type*} [NormedField 𝕜] (D : ℕ), 1 ≤ D → ∀ (R : ℝ), 0 < R →
      ∀ (w : 𝕜), R < ‖w‖ → ∀ (a : ℕ → 𝕜),
      (∀ k ∈ Finset.Icc 1 D, ‖a k‖ ≤ (R / 2) ^ k) →
      ‖∑ k ∈ Finset.Icc 1 D, a k * w ^ (D - k)‖ < ‖w‖ ^ D ∧
      w ^ D + ∑ k ∈ Finset.Icc 1 D, a k * w ^ (D - k) ≠ 0) ∧
    (∀ D hmin : ℝ, 2 ≤ D → 0 ≤ hmin → hmin ≤ D →
      D ^ 6 * (1 + hmin) ^ 2 ≤ 2 * (D ^ 7 * (1 + hmin))) ∧
    (∀ D hmin : ℝ, 2 ≤ D → 0 ≤ hmin → D ≤ 3 * (1 + hmin) →
      D ^ 7 * (1 + hmin) ≤ 3 * (D ^ 6 * (1 + hmin) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro 𝕜 _ D _ R hR w hw a ha
    have hwpos : 0 < ‖w‖ := lt_trans hR hw
    have hwpow : 0 < ‖w‖ ^ D := pow_pos hwpos D
    have hterm : ∀ k ∈ Finset.Icc 1 D,
        ‖a k * w ^ (D - k)‖ ≤ ‖w‖ ^ D * (1 / 2 : ℝ) ^ k := by
      intro k hk
      have hkD : k ≤ D := (Finset.mem_Icc.mp hk).2
      have hak : ‖a k‖ ≤ (R / 2) ^ k := ha k hk
      have hR2 : R / 2 ≤ ‖w‖ / 2 := by linarith
      have hpow_le : (R / 2) ^ k ≤ (‖w‖ / 2) ^ k :=
        pow_le_pow_left₀ (by positivity) hR2 k
      have hak' : ‖a k‖ ≤ (‖w‖ / 2) ^ k := le_trans hak hpow_le
      calc ‖a k * w ^ (D - k)‖
          = ‖a k‖ * ‖w‖ ^ (D - k) := by rw [norm_mul, norm_pow]
        _ ≤ (‖w‖ / 2) ^ k * ‖w‖ ^ (D - k) :=
              mul_le_mul_of_nonneg_right hak' (pow_nonneg hwpos.le _)
        _ = (‖w‖ ^ k * ‖w‖ ^ (D - k)) * (1 / 2 : ℝ) ^ k := by
              rw [div_eq_mul_inv, mul_pow]
              ring
        _ = ‖w‖ ^ D * (1 / 2 : ℝ) ^ k := by
              rw [← pow_add, Nat.add_sub_of_le hkD]
    have hgeom : ∑ k ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ k < 1 := by
      have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
            simp only [Finset.mem_Icc]
            omega
          rw [hIcc, Finset.sum_insert hnotmem, ih, pow_succ]
          ring
      rw [hsum_eq D]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ D := pow_pos (by norm_num) D
      linarith
    have hlt : ‖∑ k ∈ Finset.Icc 1 D, a k * w ^ (D - k)‖ < ‖w‖ ^ D := by
      calc ‖∑ k ∈ Finset.Icc 1 D, a k * w ^ (D - k)‖
          ≤ ∑ k ∈ Finset.Icc 1 D, ‖a k * w ^ (D - k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 D, ‖w‖ ^ D * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hterm
        _ = ‖w‖ ^ D * ∑ k ∈ Finset.Icc 1 D, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ < ‖w‖ ^ D * 1 := mul_lt_mul_of_pos_left hgeom hwpow
        _ = ‖w‖ ^ D := mul_one _
    refine ⟨hlt, ?_⟩
    intro hzero
    have hneg : ∑ k ∈ Finset.Icc 1 D, a k * w ^ (D - k) = -(w ^ D) := eq_neg_of_add_eq_zero_right hzero
    rw [hneg, norm_neg, norm_pow] at hlt
    exact lt_irrefl _ hlt
  · intro D hmin hD hh hle
    have hD6 : 0 ≤ D ^ 6 := pow_nonneg (by linarith) 6
    have hh1 : 0 ≤ 1 + hmin := by linarith
    have h2D : 1 + hmin ≤ 2 * D := by linarith
    have hmul : D ^ 6 * (1 + hmin) * (1 + hmin) ≤ D ^ 6 * (1 + hmin) * (2 * D) :=
      mul_le_mul_of_nonneg_left h2D (mul_nonneg hD6 hh1)
    linarith
  · intro D hmin hD hh hle
    have hD6 : 0 ≤ D ^ 6 := pow_nonneg (by linarith) 6
    have hh1 : 0 ≤ 1 + hmin := by linarith
    have hmul : D ^ 6 * (1 + hmin) * D ≤ D ^ 6 * (1 + hmin) * (3 * (1 + hmin)) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg hD6 hh1)
    linarith

/-- Sharp discrete square-root absorption bound: `((1 + k)^2)^2 ≤ 49 · 2^k` for all `k ≥ 1`,
verifying `(1 + log₂ n)^2 ≤ 7 √n` on powers of `2` (`n = 2^k`). -/
theorem eq_absorb_sqrt_discrete (k : ℕ) (hk : 1 ≤ k) :
    ((1 + k : ℚ) ^ 2) ^ 2 ≤ 49 * (2 ^ k : ℚ) := by
  by_cases h5 : k < 5
  · interval_cases k <;> norm_num
  · have hge : 5 ≤ k := by omega
    induction k, hge using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hnQ : (5 : ℚ) ≤ n := by exact_mod_cast hn
      set d : ℚ := (n : ℚ) - 5 with hd_def
      have hd0 : 0 ≤ d := sub_nonneg.mpr hnQ
      have hstep : ((1 + ((n + 1 : ℕ) : ℚ)) ^ 2) ^ 2 ≤ 2 * ((1 + (n : ℚ)) ^ 2) ^ 2 := by
        have hdiff :
            2 * ((1 + (n : ℚ)) ^ 2) ^ 2 - ((1 + ((n + 1 : ℕ) : ℚ)) ^ 2) ^ 2 =
              d ^ 4 + 20 * d ^ 3 + 138 * d ^ 2 + 356 * d + 191 := by
          push_cast
          rw [hd_def]
          ring
        have hpos : 0 ≤ d ^ 4 + 20 * d ^ 3 + 138 * d ^ 2 + 356 * d + 191 := by positivity
        linarith
      have hih : ((1 + (n : ℚ)) ^ 2) ^ 2 ≤ 49 * (2 ^ n : ℚ) := ih (by omega) (by omega)
      calc ((1 + ((n + 1 : ℕ) : ℚ)) ^ 2) ^ 2
          ≤ 2 * ((1 + (n : ℚ)) ^ 2) ^ 2 := hstep
        _ ≤ 2 * (49 * (2 ^ n : ℚ)) := by linarith
        _ = 49 * (2 ^ (n + 1) : ℚ) := by rw [pow_succ]; ring

/-- Sharp discrete linear absorption bound: `(1 + k)^2 ≤ 3 · 2^k` for all `k ≥ 1`,
verifying `(1 + log₂ n)^2 ≤ 3 n` on powers of `2` (`n = 2^k`). -/
theorem eq_absorb_linear_discrete (k : ℕ) (hk : 1 ≤ k) :
    (1 + k : ℚ) ^ 2 ≤ 3 * (2 ^ k : ℚ) := by
  by_cases h3 : k < 3
  · interval_cases k <;> norm_num
  · have hge : 3 ≤ k := by omega
    induction k, hge using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hnQ : (3 : ℚ) ≤ n := by exact_mod_cast hn
      have hstep : (1 + ((n + 1 : ℕ) : ℚ)) ^ 2 ≤ 2 * (1 + (n : ℚ)) ^ 2 := by
        push_cast
        nlinarith
      have hih : (1 + (n : ℚ)) ^ 2 ≤ 3 * (2 ^ n : ℚ) := ih (by omega) (by omega)
      calc (1 + ((n + 1 : ℕ) : ℚ)) ^ 2
          ≤ 2 * (1 + (n : ℚ)) ^ 2 := hstep
        _ ≤ 2 * (3 * (2 ^ n : ℚ)) := by linarith
        _ = 3 * (2 ^ (n + 1) : ℚ) := by rw [pow_succ]; ring

end HybridFactoringAndAbsorb

/-! ## Group 2: Orbit-sum convexity -/

section OrbitSumConvexity

/-- Superadditivity of integer powers `k ≥ 1` over finite sums in `ℕ`. -/
theorem orbit_sum_pow_le_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ s, f i ^ k ≤ (∑ i ∈ s, f i) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set S : ℕ := ∑ i ∈ s, f i
  calc ∑ i ∈ s, f i ^ (m + 1)
      = ∑ i ∈ s, f i * f i ^ m := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ']
    _ ≤ ∑ i ∈ s, f i * S ^ m := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : f i ≤ S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          exact Nat.mul_le_mul_left (f i) (Nat.pow_le_pow_left hle m)
    _ = S * S ^ m := by rw [← Finset.sum_mul]
    _ = S ^ (m + 1) := by rw [← pow_succ']

/-- Superadditivity of real powers `α ≥ 1` over finite nonnegative sums in `ℝ`. -/
theorem orbit_sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (α : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hα : 1 ≤ α) :
    ∑ i ∈ s, f i ^ α ≤ (∑ i ∈ s, f i) ^ α := by
  set S : ℝ := ∑ i ∈ s, f i
  have hS0 : 0 ≤ S := Finset.sum_nonneg hf
  have hα0 : α ≠ 0 := by linarith
  have hα1 : 0 ≤ α - 1 := by linarith
  have hterm : ∀ i ∈ s, f i ^ α ≤ f i * S ^ (α - 1) := by
    intro i hi
    rcases eq_or_lt_of_le (hf i hi) with hfi | hfi
    · rw [← hfi, Real.zero_rpow hα0, zero_mul]
    · have hle : f i ≤ S := Finset.single_le_sum hf hi
      have hpow : f i ^ (α - 1) ≤ S ^ (α - 1) := Real.rpow_le_rpow (hf i hi) hle hα1
      calc f i ^ α
          = f i ^ ((1 : ℝ) + (α - 1)) := by ring_nf
        _ = f i ^ (1 : ℝ) * f i ^ (α - 1) := Real.rpow_add hfi 1 (α - 1)
        _ = f i * f i ^ (α - 1) := by rw [Real.rpow_one]
        _ ≤ f i * S ^ (α - 1) := mul_le_mul_of_nonneg_left hpow (hf i hi)
  have hsum : ∑ i ∈ s, f i ^ α ≤ S * S ^ (α - 1) := by
    calc ∑ i ∈ s, f i ^ α
        ≤ ∑ i ∈ s, f i * S ^ (α - 1) := Finset.sum_le_sum hterm
      _ = S * S ^ (α - 1) := by rw [← Finset.sum_mul]
  have hS_eq : S * S ^ (α - 1) = S ^ α := by
    rcases eq_or_lt_of_le hS0 with hSz | hSp
    · rw [← hSz, zero_mul, Real.zero_rpow hα0]
    · calc S * S ^ (α - 1)
          = S ^ (1 : ℝ) * S ^ (α - 1) := by rw [Real.rpow_one]
        _ = S ^ ((1 : ℝ) + (α - 1)) := (Real.rpow_add hSp 1 (α - 1)).symm
        _ = S ^ α := by ring_nf
  linarith

end OrbitSumConvexity

/-! ## Group 3: Elementary `|Hom(H, 𝔽_p)| ≤ p^{⌊ρ/p⌋}` arithmetic core -/

section HomFpCore

/-- Arithmetic contradiction closing the Legendre valuation step in `|Hom(H, 𝔽_p)| ≤ p^{⌊ρ/p⌋}`:
for all `p ≥ 2` and `b ≥ 1`, `p (b - 1) < 2 b (p - 1)`. -/
theorem hom_fp_legendre_contradiction (p b : ℕ) (hp : 2 ≤ p) (hb : 1 ≤ b) :
    p * (b - 1) < 2 * b * (p - 1) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  have hp1 : 2 + p' - 1 = 1 + p' := by omega
  have hb1 : 1 + b' - 1 = b' := by omega
  rw [hp1, hb1]
  nlinarith

/-- Superadditivity of natural-number floor division: `a / p + b / p ≤ (a + b) / p` for `p > 0`. -/
theorem floor_div_superadd (a b p : ℕ) (hp : 0 < p) :
    a / p + b / p ≤ (a + b) / p := by
  refine (Nat.le_div_iff_mul_le hp).mpr ?_
  have ha : a / p * p ≤ a := Nat.div_mul_le_self a p
  have hb : b / p * p ≤ b := Nat.div_mul_le_self b p
  rw [add_mul]
  omega

/-- Uniform sharp prime-power bound replacing the false `2^{⌊ρ/2⌋}` bound (`lem:fe-hom`):
for all `p ≥ 2` and `ρ : ℕ`, `(p ^ (ρ / p)) ^ 3 ≤ 3 ^ ρ` (i.e. `p^{⌊ρ/p⌋} ≤ 3^{ρ/3}`),
together with the explicit `p = 3, ρ = 6` witness `2^{⌊6/2⌋} = 8 < 9 = 3^{⌊6/3⌋}`. -/
theorem hom_fp_uniform_three_pow (p ρ : ℕ) (hp : 2 ≤ p) :
    (p ^ (ρ / p)) ^ 3 ≤ 3 ^ ρ ∧ 2 ^ (6 / 2) < 3 ^ (6 / 3) := by
  refine ⟨?_, by norm_num⟩
  have hp3 : p ^ 3 ≤ 3 ^ p := by
    by_cases h4 : p < 4
    · interval_cases p <;> norm_num
    · have hge : 4 ≤ p := by omega
      have haux : ∀ n : ℕ, 4 ≤ n → n ^ 3 ≤ 3 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hstep : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
            have hexp : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
            have h2 : 4 * m ^ 2 ≤ m ^ 3 := by
              calc 4 * m ^ 2 = 4 * (m * m) := by ring
                _ ≤ m * (m * m) := Nat.mul_le_mul_right (m * m) hm
                _ = m ^ 3 := by ring
            have h3 : 4 * m ≤ m ^ 2 := by nlinarith
            omega
          calc (m + 1) ^ 3
              ≤ 3 * m ^ 3 := hstep
            _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
            _ = 3 ^ (m + 1) := by rw [pow_succ']
      exact haux p hge
  calc (p ^ (ρ / p)) ^ 3
      = (p ^ 3) ^ (ρ / p) := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (3 ^ p) ^ (ρ / p) := Nat.pow_le_pow_left hp3 (ρ / p)
    _ = 3 ^ (p * (ρ / p)) := (pow_mul 3 p (ρ / p)).symm
    _ ≤ 3 ^ ρ := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le ρ p)

end HomFpCore

/-! ## Group 4: Sharp `C = 16/5` and `C = 4` CFSG `GiantCoreTree` potentials -/

section GiantCoreTreePotentials

/-- Base-case bounds `2 ≤ (16/5)^1`, `6 ≤ (16/5)^2`, `24 ≤ (16/5)^3`, and asymptotic bound
`2^{d - 1} ≤ (2/5) (16/5)^{d - 1}` for all `d ≥ 25`. -/
theorem gct_potential_c165_base_and_asymptotic :
    (2 : ℚ) ≤ (16 / 5 : ℚ) ^ 1 ∧
    (6 : ℚ) ≤ (16 / 5 : ℚ) ^ 2 ∧
    (24 : ℚ) ≤ (16 / 5 : ℚ) ^ 3 ∧
    ∀ d : ℕ, 25 ≤ d → (2 : ℚ) ^ (d - 1) ≤ (2 / 5 : ℚ) * (16 / 5 : ℚ) ^ (d - 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have haux : ∀ m : ℕ, 2 ≤ m → (2 : ℚ) ^ m ≤ (2 / 5 : ℚ) * (16 / 5 : ℚ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n _ ih =>
      have hpos : 0 ≤ (2 / 5 : ℚ) * (16 / 5 : ℚ) ^ n := by positivity
      calc (2 : ℚ) ^ (n + 1)
          = 2 * (2 : ℚ) ^ n := by rw [pow_succ']
        _ ≤ 2 * ((2 / 5 : ℚ) * (16 / 5 : ℚ) ^ n) := by linarith
        _ ≤ (16 / 5 : ℚ) * ((2 / 5 : ℚ) * (16 / 5 : ℚ) ^ n) := by nlinarith
        _ = (2 / 5 : ℚ) * (16 / 5 : ℚ) ^ (n + 1) := by rw [pow_succ']; ring
  intro d hd
  exact haux (d - 1) (by omega)

/-- Single-potential `C = 4` half-drop inequality: `2^{d - 1} ≤ (1/4) · 4^{d - 1}` for `d ≥ 5`,
and `(1/2)^k · 4^{bk - k} · ((1/2) · 4^{k - 1}) ≤ (1/2) · ((1/4) · 4^{bk - 1})` for `b, k ≥ 2`
(covering every child block including `S_b` and `b ∈ {2, 3, 4}`). -/
theorem gct_potential_c4_half_drop :
    (∀ d : ℕ, 5 ≤ d → (2 : ℚ) ^ (d - 1) ≤ (1 / 4 : ℚ) * (4 : ℚ) ^ (d - 1)) ∧
    (∀ b k : ℕ, 2 ≤ b → 2 ≤ k →
      (1 / 2 : ℚ) ^ k * (4 : ℚ) ^ (b * k - k) * ((1 / 2 : ℚ) * (4 : ℚ) ^ (k - 1)) ≤
        (1 / 2 : ℚ) * ((1 / 4 : ℚ) * (4 : ℚ) ^ (b * k - 1))) := by
  constructor
  · have haux : ∀ m : ℕ, 2 ≤ m → (2 : ℚ) ^ m ≤ (1 / 4 : ℚ) * (4 : ℚ) ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ n _ ih =>
        have hpos : 0 ≤ (1 / 4 : ℚ) * (4 : ℚ) ^ n := by positivity
        calc (2 : ℚ) ^ (n + 1)
            = 2 * (2 : ℚ) ^ n := by rw [pow_succ']
          _ ≤ 2 * ((1 / 4 : ℚ) * (4 : ℚ) ^ n) := by linarith
          _ ≤ 4 * ((1 / 4 : ℚ) * (4 : ℚ) ^ n) := by nlinarith
          _ = (1 / 4 : ℚ) * (4 : ℚ) ^ (n + 1) := by rw [pow_succ']; ring
    intro d hd
    exact haux (d - 1) (by omega)
  · intro b k hb hk
    have hkle : k ≤ b * k := by nlinarith
    have hexp : (b * k - k) + (k - 1) = b * k - 1 := by omega
    have hpow : (4 : ℚ) ^ (b * k - k) * (4 : ℚ) ^ (k - 1) = (4 : ℚ) ^ (b * k - 1) := by
      rw [← pow_add, hexp]
    have hq : (1 / 2 : ℚ) ^ k ≤ (1 / 2 : ℚ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hq' : (1 / 2 : ℚ) ^ k ≤ (1 / 4 : ℚ) := by linarith [hq]
    have hfac : 0 ≤ (1 / 2 : ℚ) * (4 : ℚ) ^ (b * k - 1) := by positivity
    calc (1 / 2 : ℚ) ^ k * (4 : ℚ) ^ (b * k - k) * ((1 / 2 : ℚ) * (4 : ℚ) ^ (k - 1))
        = (1 / 2 : ℚ) ^ k * ((1 / 2 : ℚ) * ((4 : ℚ) ^ (b * k - k) * (4 : ℚ) ^ (k - 1))) := by ring
      _ = (1 / 2 : ℚ) ^ k * ((1 / 2 : ℚ) * (4 : ℚ) ^ (b * k - 1)) := by rw [hpow]
      _ ≤ (1 / 4 : ℚ) * ((1 / 2 : ℚ) * (4 : ℚ) ^ (b * k - 1)) :=
            mul_le_mul_of_nonneg_right hq' hfac
      _ = (1 / 2 : ℚ) * ((1 / 4 : ℚ) * (4 : ℚ) ^ (b * k - 1)) := by ring

end GiantCoreTreePotentials

/-! ## Group 5: Cutoff `(b, c) = (5.1, 5)` census bounds and strict gap -/

section CensusCutoffs51_5

/-- At cutoff `c = 5`, `M₂₄` and `M₂₃` exceed `m^5`, whereas `Aut(M₁₂)` (`m = 12`) and
`Aut(PSL₅(2))` (`m = 31`) lie strictly below `m^5`. -/
theorem census_c5_sporadic_sole_exceptions :
    24 ^ 5 < 244823040 ∧ 23 ^ 5 < 10200960 ∧ 2 * 95040 < 12 ^ 5 ∧ 2 * 9999360 < 31 ^ 5 := by
  norm_num

/-- Exceptional Lie and triality maximum ratios `log_P |Aut|` (`E₇(32)`, `E₆(16)`, `PΩ₈⁺(8)`),
rounded up to valid rational upper bounds strictly below `c = 5`. -/
theorem census_c5_exceptional_margins :
    (4941439 / 1000000 : ℚ) < 5 ∧ (4914636 / 1000000 : ℚ) < 5 ∧
    (4844517 / 1000000 : ℚ) < 5 := by
  norm_num

/-- Strict-gap arithmetic step of `lem:wr-arith` for `(b, c) = (5.1, 5)`:
`m^{51 l} < m^{50 l} l^{10 l}` with `m ≥ 3` and `l ≥ 2` forces `m < l^{10}`. -/
theorem census_wr_arith_strict_gap (m l : ℕ) (hm : 3 ≤ m) (hl : 2 ≤ l)
    (h : m ^ (51 * l) < m ^ (50 * l) * l ^ (10 * l)) :
    m < l ^ 10 := by
  have hm0 : 0 < m := by omega
  have hl0 : l ≠ 0 := by omega
  have hsplit : m ^ (51 * l) = m ^ (50 * l) * m ^ l := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit] at h
  have hml : m ^ l < l ^ (10 * l) := Nat.lt_of_mul_lt_mul_left h
  have hrhs : l ^ (10 * l) = (l ^ 10) ^ l := by rw [pow_mul]
  rw [hrhs] at hml
  have _ : 0 < m ^ (50 * l) := pow_pos hm0 _
  exact (Nat.pow_lt_pow_iff_left hl0).mp hml

/-- Trap A threshold for `alg:wr-classical`: `PSL₆(2)` at `m = 63 > 60` satisfies
`63^5 < |PSL₆(2)| = 20,158,709,760`. -/
theorem census_trapA_psl6_2_exceeds_60 :
    60 < 63 ∧ 63 ^ 5 < 20158709760 := by
  norm_num

/-- Exact component order cap `B_comp(m)` of `thm:pa-small` and `alg:wr-small` Step 3. -/
def bComp (m : ℕ) : ℕ :=
  if m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 then Nat.factorial m
  else if m = 23 then 10200960
  else if m = 24 then 244823040
  else m ^ 5

/-- Exact contract bounds for `B_comp(m)`: `m^5 ≤ B_comp(m)` for every `m`,
`B_comp(m) ≤ |M_24|` for every `m ≤ 24`, and `B_comp(12) < |A_12| < |M_24|` (verifying that
`A_12` is rejected by `alg:wr-small` and routed to `thm:pa-alt`). -/
theorem pa_small_bcomp_exact_bounds :
    (∀ m : ℕ, m ^ 5 ≤ bComp m) ∧
    (∀ m : ℕ, m ≤ 24 → bComp m ≤ 244823040) ∧
    (bComp 12 < Nat.factorial 12 / 2 ∧ Nat.factorial 12 / 2 < 244823040) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    unfold bComp
    split_ifs with h1 h23 h24
    · rcases h1 with rfl | rfl | rfl | rfl <;> norm_num [Nat.factorial]
    · subst h23; norm_num
    · subst h24; norm_num
    · exact le_rfl
  · intro m hm
    unfold bComp
    split_ifs with h1 h23 h24
    · rcases h1 with rfl | rfl | rfl | rfl <;> norm_num [Nat.factorial]
    · subst h23; norm_num
    · subst h24; norm_num
    · calc m ^ 5 ≤ 24 ^ 5 := Nat.pow_le_pow_left hm 5
        _ ≤ 244823040 := by norm_num
  · unfold bComp
    norm_num [Nat.factorial]

/-- Parametrized affine census algebraic core at `τ = 3.251` (`prop:rd-affine`):
(1) `b = 1, a' ≥ 4` gives `3 a' < 3.251 a' - 1` (preserving `|H_A| > Q^{3 a'}`);
(2) `b ≥ 2, b ≤ a' ≤ 2.8 b` gives `a'^2 - 3.251 a' b + b^2 + 1 < 0` (forcing `a' > 2.8 b`);
(3) `b ≥ 2, a' > 2.8 b` gives `3 a' < 3.251 a' b - b^2` (preserving `|H_A| > Q^{3 a'}`);
(4) Aschbacher `C_4` tensor exclusion: for `w ≥ 1, v ≥ 2, u ≥ v, 2.8 w ≤ u v, u ≤ 2.25 v w`,
    `u^2 + v^2 + w^2 + 1 < 3.251 u v w` (forcing `u > 2.25 v w`). -/
theorem affine_census_tau_3251_core :
    (∀ a : ℚ, 4 ≤ a → 3 * a < (3251 / 1000 : ℚ) * a - 1) ∧
    (∀ a b : ℚ, 2 ≤ b → b ≤ a → a ≤ (14 / 5 : ℚ) * b →
      a ^ 2 - (3251 / 1000 : ℚ) * a * b + b ^ 2 + 1 < 0) ∧
    (∀ a b : ℚ, 2 ≤ b → (14 / 5 : ℚ) * b < a →
      3 * a < (3251 / 1000 : ℚ) * a * b - b ^ 2) ∧
    (∀ u v w : ℚ, 1 ≤ w → 2 ≤ v → v ≤ u → (14 / 5 : ℚ) * w ≤ u * v →
      u ≤ (9 / 4 : ℚ) * v * w →
      u ^ 2 + v ^ 2 + w ^ 2 + 1 < (3251 / 1000 : ℚ) * u * v * w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    linarith
  · intro a b hb hlo hhi
    have hprod : (a - b) * (a - (14 / 5 : ℚ) * b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  · intro a b hb ha
    nlinarith
  · intro u v w hw hv hvu huv hu_hi
    have hv0 : 0 < v := by linarith
    have hw0 : 0 < w := by linarith
    by_cases hsplit : (14 / 5 : ℚ) * w ≤ v ^ 2
    · have hprod : (u - v) * (u - (9 / 4 : ℚ) * v * w) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hv2 : 4 ≤ v ^ 2 := by nlinarith
      have hvw : 4 ≤ v ^ 2 * w := by nlinarith
      have hw2 : w ^ 2 ≤ (5 / 14 : ℚ) * v ^ 2 * w := by nlinarith
      nlinarith
    · have hsplit' : v ^ 2 < (14 / 5 : ℚ) * w := not_le.mp hsplit
      have hulo : (14 / 5 : ℚ) * w / v ≤ u := (div_le_iff₀ hv0).mpr (by linarith)
      have hprod : (u - (14 / 5 : ℚ) * w / v) * (u - (9 / 4 : ℚ) * v * w) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hmul : (v * u - (14 / 5 : ℚ) * w) * (u - (9 / 4 : ℚ) * v * w) ≤ 0 := by
        have heq : (v * u - (14 / 5 : ℚ) * w) * (u - (9 / 4 : ℚ) * v * w) =
            v * ((u - (14 / 5 : ℚ) * w / v) * (u - (9 / 4 : ℚ) * v * w)) := by
          field_simp
        rw [heq]
        exact mul_nonpos_of_nonneg_of_nonpos hv0.le hprod
      have hv2 : 4 ≤ v ^ 2 := by nlinarith
      have hw_gt : (10 / 7 : ℚ) < w := by nlinarith
      have hvw2 : 4 * w ^ 2 ≤ v ^ 2 * w ^ 2 := by nlinarith
      have hu2_bnd : v ^ 2 * u ^ 2 - (14 / 5 : ℚ) * w * (v * u) -
          (9 / 4 : ℚ) * v ^ 2 * w * (v * u) + (63 / 10 : ℚ) * v ^ 2 * w ^ 2 ≤ 0 := by
        nlinarith
      have hkey :
          v ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2 + 1 - (3251 / 1000 : ℚ) * u * v * w) =
          (v ^ 2 * u ^ 2 - (14 / 5 : ℚ) * w * (v * u) -
            (9 / 4 : ℚ) * v ^ 2 * w * (v * u) + (63 / 10 : ℚ) * v ^ 2 * w ^ 2) +
          ((14 / 5 : ℚ) * w * v * u +
            (9 / 4 - 3251 / 1000 : ℚ) * v ^ 3 * u * w - (63 / 10 : ℚ) * v ^ 2 * w ^ 2 +
            v ^ 4 + v ^ 2 * w ^ 2 + v ^ 2) := by
        ring
      have hrem : (14 / 5 : ℚ) * w * v * u +
          (9 / 4 - 3251 / 1000 : ℚ) * v ^ 3 * u * w - (63 / 10 : ℚ) * v ^ 2 * w ^ 2 +
          v ^ 4 + v ^ 2 * w ^ 2 + v ^ 2 < 0 := by
        have h1 : (14 / 5 : ℚ) * w * (v * u) ≤ (14 / 5 : ℚ) * w * ((9 / 4 : ℚ) * v ^ 2 * w) := by
          have : v * u ≤ (9 / 4 : ℚ) * v ^ 2 * w := by nlinarith
          nlinarith
        have h2 : (14 / 5 : ℚ) * w * v ^ 2 ≤ v ^ 3 * u := by
          have : (14 / 5 : ℚ) * w ≤ v * u := by linarith
          nlinarith
        have h3 : v ^ 4 < (14 / 5 : ℚ) * v ^ 2 * w := by nlinarith
        have h4 : v ^ 2 ≤ v ^ 2 * w ^ 2 := by nlinarith
        nlinarith
      have hneg : v ^ 2 * (u ^ 2 + v ^ 2 + w ^ 2 + 1 - (3251 / 1000 : ℚ) * u * v * w) < 0 := by
        linarith
      have hv2pos : 0 < v ^ 2 := by positivity
      nlinarith

end CensusCutoffs51_5

/-! ## Group 6: Headline `thm:landau`, `thm:pa-small`, and Table 4 uniform dominance -/

section HeadlineLandauAndTable4

/-- At `b = 51/10 = 5.1`, `6 b = 30.6 < 31` and the `s`-exponent `1 + 1/b = 61/51 < 6/5 < 2`. -/
theorem landau_horner_6b_margin_b51 :
    6 * (51 / 10 : ℚ) < 31 ∧ 1 + (10 / 51 : ℚ) < 6 / 5 ∧ (6 / 5 : ℚ) < 2 := by
  norm_num

/-- Padded-square `NSV11` precision parameter `ε = δ / (4 b)` satisfies `ε < 1/b` and
`5 b + 1 + (2 b + 1) ε < 6 b + δ` for all `b ≥ 2` and `δ ∈ (0, 1]`. -/
theorem landau_f3_nsv11_eps_dominance (b δ : ℚ) (hb : 2 ≤ b) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let ε := δ / (4 * b)
    ε < 1 / b ∧ 5 * b + 1 + (2 * b + 1) * ε < 6 * b + δ := by
  dsimp only
  have hb0 : 0 < b := by linarith
  have h4b : 0 < 4 * b := by linarith
  constructor
  · rw [div_lt_div_iff₀ h4b hb0]
    nlinarith
  · have hmul : (5 * b + 1) * (4 * b) + (2 * b + 1) * δ < (6 * b + δ) * (4 * b) := by
      nlinarith
    have heq : (5 * b + 1 + (2 * b + 1) * (δ / (4 * b))) * (4 * b) =
        (5 * b + 1) * (4 * b) + (2 * b + 1) * δ := by
      field_simp
    nlinarith

/-- Table 4 exact rational ceilings: Tier 2a `thm:pa-small` (`19.915 < 20`, with `e_0 = 3.251` and
uniform `3^{l/3}` twist bound), `e_0 = 4` non-descent fallback (`24.69 < 25` for both
`C ∈ {16/5, 8}`), `thm:pa-affine` (`16.76 < 17`), `prop:wr-outer` (`7 + 25/6 < 12`,
`7 + 17/6 < 12`), front-end/Route II/Route I ceilings (`12 < 13`, `18 < 19`, `22 < 23`),
and the headline `thm:landau` ceiling (`30.6 < 31`). -/
theorem table4_uniform_dominance_le_31 :
    (19915 / 1000 : ℚ) < 20 ∧ (2469 / 100 : ℚ) < 25 ∧ (1676 / 100 : ℚ) < 17 ∧
    (7 + 25 / 6 : ℚ) < 12 ∧ (7 + 17 / 6 : ℚ) < 12 ∧ (12 : ℚ) < 13 ∧
    (18 : ℚ) < 19 ∧ (22 : ℚ) < 23 ∧ (306 / 10 : ℚ) < 31 := by
  norm_num

end HeadlineLandauAndTable4

/-! ## Group 7: Theorem 1.2 margins and `cor:subdirect-cost` -/

section Theorem12AndSubdirectCost

/-- Exact rational margins for Theorem 1.2(a) (CFSG: `4.5904 < 4.6`, abelian non-factorization
`3.5260 < 4.6`, companion `C = 4` and `C = 8` tiers `4.7515 < 4.8`, `5.5 < 5.6`, and transfer
`2.589 < 4.6`; plus conservative intermediate `4.6016 < 4.65`) and Theorem 1.2(b) (CFSG-free:
giant pre-test `8.2781 < 10.6` and `5.5533 < 10.6`, `fe:sec-2b` DCTN `9.0067 < 10.6`, Option 2
factoring `10.59403 < 10.6`, Option 2 DRE `7.0567 < 10.6`, Pan `4.0512 < 10.6`, transfer
`7 < 7.5 < 8.5 < 10.6`). -/
theorem thm12_cfsg_and_cfsgfree_margins :
    (45904 / 10000 : ℚ) < 46 / 10 ∧ (35260 / 10000 : ℚ) < 46 / 10 ∧
    (46016 / 10000 : ℚ) < 465 / 100 ∧ (47515 / 10000 : ℚ) < 48 / 10 ∧
    (55 / 10 : ℚ) < 56 / 10 ∧ (2589 / 1000 : ℚ) < 46 / 10 ∧
    (82781 / 10000 : ℚ) < 106 / 10 ∧ (55533 / 10000 : ℚ) < 106 / 10 ∧
    (90067 / 10000 : ℚ) < 106 / 10 ∧ (1059403 / 100000 : ℚ) < 106 / 10 ∧
    (70567 / 10000 : ℚ) < 106 / 10 ∧ (40512 / 10000 : ℚ) < 106 / 10 ∧
    (7 : ℚ) < 75 / 10 ∧ (75 / 10 : ℚ) < 85 / 10 ∧ (85 / 10 : ℚ) < 106 / 10 := by
  norm_num

/-- Exact integer-power verification of `cor:subdirect-cost` (`4.6 / log₂ x + 4 < 7, 6, 5, 5, 5, 5`
at `x = 3, 12, 27, 32, 60, 128`). -/
theorem cor_subdirect_cost_margins :
    (2 ^ 46 : ℕ) < 3 ^ 30 ∧ (2 ^ 46 : ℕ) < 12 ^ 13 ∧ (2 ^ 46 : ℕ) < 27 ^ 10 ∧
    (2 ^ 46 : ℕ) < 32 ^ 10 ∧ (2 ^ 46 : ℕ) < 60 ^ 8 ∧ (2 ^ 46 : ℕ) < 128 ^ 7 := by
  norm_num

end Theorem12AndSubdirectCost

/-! ## Group 8: Upgraded `p₀`-adic transfer (Method B, Way 1, tower-basis, half-gcd, orders) -/

section TransferUpgrades

/-- Exact factorization `F = X^e * Fstar` with `Fstar(0) ≠ 0` for any nonzero polynomial over an
integral domain. -/
theorem exists_strip_X_pow {R : Type*} [CommRing R] [IsDomain R]
    (F : Polynomial R) (hF : F ≠ 0) :
    ∃ (e : ℕ) (Fstar : Polynomial R),
      F = Polynomial.X ^ e * Fstar ∧ Fstar.eval 0 ≠ 0 := by
  induction hn : F.natDegree using Nat.strong_induction_on generalizing F with
  | ind d ih =>
    by_cases h0 : F.eval 0 = 0
    · have hcoeff0 : F.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        exact h0
      have hdvd : Polynomial.X ∣ F := Polynomial.X_dvd_iff.mpr hcoeff0
      rcases hdvd with ⟨G, rfl⟩
      have hG0 : G ≠ 0 := right_ne_zero_of_mul hF
      have hX0 : (Polynomial.X : Polynomial R) ≠ 0 := Polynomial.X_ne_zero
      have hdeg : G.natDegree < d := by
        rw [← hn, Polynomial.natDegree_mul hX0 hG0, Polynomial.natDegree_X]
        omega
      obtain ⟨e, Fstar, hGeq, hFstar0⟩ := ih G.natDegree hdeg G hG0 rfl
      refine ⟨e + 1, Fstar, ?_, hFstar0⟩
      rw [hGeq, pow_succ', mul_assoc]
    · exact ⟨0, F, by simp, h0⟩

/-- Sharp Method B bit-length bound: `d (d - 1) (H + 1) + d H < d^2 (H + 1)` for `d ≥ 2`. -/
theorem methodB_disc_const_bitlen_bound (d H : ℕ) (hd : 2 ≤ d) :
    d * (d - 1) * (H + 1) + d * H < d ^ 2 * (H + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hsub : 2 + m - 1 = 1 + m := by omega
  rw [hsub]
  nlinarith

/-- Local CRT prime product over `(d, primeBound d B]` exceeds `2^B`, and every CRT prime in this
range satisfies `p ∤ d`, preventing leading-coefficient degree drop in `(F*)' mod p`. -/
theorem methodB_crt_primes_gt_deg (hRS : RosserSchoenfeld) (d B : ℕ) (hd : 2 ≤ d) (hB : 1 ≤ B) :
    let Y := primeBound d B
    (2 : ℝ) ^ B < ∏ p ∈ (Finset.Ioc d Y).filter Nat.Prime, (p : ℝ) ∧
    ∀ p ∈ (Finset.Ioc d Y).filter Nat.Prime, ¬ (p ∣ d) := by
  dsimp only
  constructor
  · have hgap : (B : ℝ) * Real.log 2 <
        Chebyshev.theta (primeBound d B : ℝ) - Chebyshev.theta (d : ℝ) := by
      simpa [primeBound] using theta_gap_ceil (y := d) (Λ := B) hRS (by omega)
    have hdY : d ≤ primeBound d B := le_primeBound d B
    have hprod := two_pow_lt_prod_primes hdY hgap
    have hset : Finset.Ioc d (primeBound d B) = Finset.Ico (d + 1) (primeBound d B + 1) := by
      ext p
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hset]
    exact hprod
  · intro p hp hdvd
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hle : p ≤ d := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Relative discriminant divisibility: when `w = η + c θ` separates roots, every fibre difference
`η i u - η i v` occurs among differences of shifted roots `η i u + c θ i`, so the product of
fibre discriminants divides the shifted norm discriminant. -/
theorem rel_disc_dvd_shifted_norm_disc {R : Type*} [CommRing R] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (θ : ι → R) (η : ι → κ → R) (c : R) :
    (∏ i : ι, ∏ p ∈ Finset.univ.offDiag, (η i p.1 - η i p.2)) ∣
      (∏ q ∈ (Finset.univ : Finset (ι × κ)).offDiag,
        ((η q.1.1 q.1.2 + c * θ q.1.1) - (η q.2.1 q.2.2 + c * θ q.2.1))) := by
  let S : Finset ((ι × κ) × (ι × κ)) :=
    (Finset.univ : Finset (ι × κ)).offDiag.filter (fun q => q.1.1 = q.2.1)
  have hsplit :
      (∏ q ∈ S, ((η q.1.1 q.1.2 + c * θ q.1.1) - (η q.2.1 q.2.2 + c * θ q.2.1))) ∣
        (∏ q ∈ (Finset.univ : Finset (ι × κ)).offDiag,
          ((η q.1.1 q.1.2 + c * θ q.1.1) - (η q.2.1 q.2.2 + c * θ q.2.1))) := by
    refine ⟨(∏ q ∈ (Finset.univ : Finset (ι × κ)).offDiag.filter (fun q => ¬ q.1.1 = q.2.1),
      ((η q.1.1 q.1.2 + c * θ q.1.1) - (η q.2.1 q.2.2 + c * θ q.2.1))), ?_⟩
    exact (Finset.prod_filter_mul_prod_filter_not
      (Finset.univ : Finset (ι × κ)).offDiag
      (fun q => q.1.1 = q.2.1)
      (fun q => (η q.1.1 q.1.2 + c * θ q.1.1) - (η q.2.1 q.2.2 + c * θ q.2.1))).symm
  have heq :
      (∏ i : ι, ∏ p ∈ (Finset.univ : Finset κ).offDiag, (η i p.1 - η i p.2)) =
        ∏ q ∈ S, ((η q.1.1 q.1.2 + c * θ q.1.1) - (η q.2.1 q.2.2 + c * θ q.2.1)) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij
      (fun (x : Σ _ : ι, κ × κ) _ => ((x.1, x.2.1), (x.1, x.2.2))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag, true_and] at hx
      simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, ne_eq,
        Prod.mk.injEq]
      exact ⟨hx, trivial⟩
    · intro x₁ _ x₂ _ h
      rcases x₁ with ⟨i₁, ⟨u₁, v₁⟩⟩
      rcases x₂ with ⟨i₂, ⟨u₂, v₂⟩⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩⟩
      rfl
    · intro q hq
      rcases q with ⟨⟨i₁, u₁⟩, ⟨i₂, u₂⟩⟩
      simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and, ne_eq,
        Prod.mk.injEq] at hq
      rcases hq with ⟨hne, rfl⟩
      refine ⟨⟨i₁, (u₁, u₂)⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_offDiag, true_and]
      intro hu
      exact hne ⟨rfl, hu⟩
    · intro x _
      ring
  rw [heq]
  exact hsplit

/-- Way 1 direct factor alignment: given a monic norm splitting into distinct roots
`{c z_σ + ζ^a ξ_σ}` on which `red : O_L' →+* k` is injective, evaluating the reduced factor
`g₁.map red` at `red c * red (z σ₀) + (red ζ)^t * y''` for `y'' = red (ζ^{δ - m₁} ξ_{σ₀})`
vanishes if and only if `t = m₁ - δ` in `ZMod p`. -/
theorem way1_direct_trager_shift_unique {O_L' k : Type*} [CommRing O_L'] [DecidableEq O_L']
    [CommRing k] [IsDomain k] {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (red : O_L' →+* k) (c ζ : O_L') (hζ : ζ ^ p = 1)
    (z ξ : ι → O_L')
    (E : Finset O_L')
    (hE_mem : ∀ (σ : ι) (a : ZMod p), c * z σ + ζ ^ a.val * ξ σ ∈ E)
    (hinj_red : ∀ x ∈ E, ∀ y ∈ E, red x = red y → x = y)
    (hsep : Function.Injective (fun (q : ι × ZMod p) => c * z q.1 + ζ ^ q.2.val * ξ q.1))
    (σ₀ : ι) (δ m₁ : ZMod p) :
    let g₁ : Polynomial O_L' := ∏ σ : ι, (Polynomial.X - Polynomial.C (c * z σ + ξ σ))
    let y'' : k := red (ζ ^ (δ - m₁).val * ξ σ₀)
    ∀ t : ZMod p,
      Polynomial.eval (red c * red (z σ₀) + (red ζ) ^ t.val * y'') (g₁.map red) = 0 ↔
        t = m₁ - δ := by
  intro g₁ y'' t
  set a : ZMod p := t + (δ - m₁) with ha_def
  have hx_eq :
      red c * red (z σ₀) + (red ζ) ^ t.val * y'' =
        red (c * z σ₀ + ζ ^ a.val * ξ σ₀) := by
    simp only [y'', ha_def, pow_zmod_add hζ, map_add, map_mul, map_pow, mul_assoc]
  have hmap :
      g₁.map red = ∏ σ : ι, (Polynomial.X - Polynomial.C (red (c * z σ + ξ σ))) := by
    simp only [g₁, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [hx_eq, hmap, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨σ, -, hzero⟩
    have hred_eq : red (c * z σ₀ + ζ ^ a.val * ξ σ₀) = red (c * z σ + ξ σ) :=
      sub_eq_zero.mp hzero
    have hzero_val : c * z σ + ξ σ = c * z σ + ζ ^ (0 : ZMod p).val * ξ σ := by
      simp
    rw [hzero_val] at hred_eq
    have hlift :
        c * z σ₀ + ζ ^ a.val * ξ σ₀ = c * z σ + ζ ^ (0 : ZMod p).val * ξ σ :=
      hinj_red _ (hE_mem σ₀ a) _ (hE_mem σ 0) hred_eq
    have hpair : (σ₀, a) = (σ, (0 : ZMod p)) := hsep hlift
    have ha0 : a = 0 := (Prod.mk.inj hpair).2
    have hsum0 : t + (δ - m₁) = 0 := ha0
    calc t = t + (δ - m₁) + (m₁ - δ) := by abel
      _ = 0 + (m₁ - δ) := by rw [hsum0]
      _ = m₁ - δ := zero_add _
  · intro ht
    refine ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
    have ha0 : a = 0 := by
      rw [ha_def, ht]
      abel
    rw [ha0]
    simp

/-- Product-rule derivative evaluation at a root of a factor: if `f = g * q` and `g(α) = 0`, then
`f'(α) = g'(α) * q(α)`. -/
theorem derivative_eq_mul_of_dvd {R : Type*} [CommRing R] (f g q : Polynomial R)
    (h : f = g * q) (α : R) (hα : g.eval α = 0) :
    f.derivative.eval α = g.derivative.eval α * q.eval α := by
  rw [h, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, hα, zero_mul, add_zero]

/-- Tower-basis denominator unit criterion modulo `p₀`: if the Vandermonde discriminant
`∏_{u ≠ v} (α u - α v)` has nonzero image under `red : R →+* k`, then every product of
derivative-factor denominators `∏_r ∏_{u ≠ idx r} (α (idx r) - α u)` has nonzero image. -/
theorem tower_denom_unit_mod_p0 {R k : Type*} [CommRing R] [CommRing k] [IsDomain k]
    {n t : ℕ} (red : R →+* k) (α : Fin n → R) (idx : Fin t → Fin n)
    (hdisc : red (∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (α p.1 - α p.2)) ≠ 0) :
    red (∏ r : Fin t, ∏ u ∈ Finset.univ.erase (idx r), (α (idx r) - α u)) ≠ 0 := by
  rw [map_prod] at hdisc
  have hpair : ∀ i j : Fin n, i ≠ j → red (α i - α j) ≠ 0 := by
    intro i j hij
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n)).offDiag := by
      simp [Finset.mem_offDiag, hij]
    exact (Finset.prod_ne_zero_iff.mp hdisc) (i, j) hmem
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro r _
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro u hu
  have hne : idx r ≠ u := (Finset.ne_of_mem_erase hu).symm
  exact hpair (idx r) u hne

/-- Half-gcd halving geometric sum: if `2 * d (j + 1) ≤ d j` for all `j`, then
`∑_{j < k} d j ≤ 2 * d 0`. -/
theorem halving_sum_le_two_mul (d : ℕ → ℕ) (hstep : ∀ j, 2 * d (j + 1) ≤ d j) (k : ℕ) :
    ∑ j ∈ Finset.range k, d j ≤ 2 * d 0 := by
  suffices h : ∀ m, (∑ j ∈ Finset.range m, d j) + 2 * d m ≤ 2 * d 0 by
    have hk := h k
    omega
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hs := hstep m
    omega

/-- Any spanning family of a vector space over a field contains an element outside any proper
subspace `W ≠ ⊤`. -/
theorem exists_not_mem_proper_subspace_of_span {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} (v : ι → V) (hspan : Submodule.span K (Set.range v) = ⊤)
    (W : Submodule K V) (hW : W ≠ ⊤) :
    ∃ i : ι, v i ∉ W := by
  by_contra hall
  have hle : Submodule.span K (Set.range v) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_contra hni
    exact hall ⟨i, hni⟩
  rw [hspan] at hle
  exact hW (top_le_iff.mp hle)

/-- Prime-power Jordan-block exponent step for `max ord(PGL_d(q)) = [d]_q`:
if `p ≥ 2`, `e ≥ 2`, `a ≥ 1`, and `p^{a - 1} < e ≤ p^a`, then `p^a ≤ p^{e - 1}`. -/
theorem pgl_max_order_prime_power_step (p e a : ℕ) (hp : 2 ≤ p) (he : 2 ≤ e) (ha : 1 ≤ a)
    (hlo : p ^ (a - 1) < e) (hhi : e ≤ p ^ a) :
    p ^ a ≤ p ^ (e - 1) := by
  have _ : e ≤ p ^ a := hhi
  have hexp : a ≤ e - 1 := by
    by_cases ha1 : a = 1
    · omega
    · have ha2 : 2 ≤ a := by omega
      have hpow : ∀ m : ℕ, 2 ≤ m → m ≤ p ^ (m - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simpa using hp
        | succ n hn ih =>
          have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
          rw [hsub, pow_succ']
          have h2 : 2 * n ≤ p * p ^ (n - 1) := Nat.mul_le_mul hp ih
          omega
      have hle := hpow a ha2
      omega
  exact Nat.pow_le_pow_right (by omega) hexp

/-- Classical element-order uniform `4/3` exponent bounds (`lem:order-bounds`(e)) for `c = 5`
and `c = 6`:
* `PSp_{2k≥8}`, `PΩ_{2k+1≥9}`, `PΩ^±_{2k≥10}`: `d / (d - 2) ≤ 4 / 3` for all `d ≥ 8` (with
  sharpenings `≤ 9 / 7` for `d ≥ 9` and `≤ 5 / 4` for `d ≥ 10`);
* `PSU_{d≥9}`: `d + 6 ≤ 2 d - 3` (giving `ord(x) < m`) and `(2 d + 1) / (2 d - 3) ≤ 4 / 3`
  for `d ≥ 9` (`≤ 5 / 4` for `d ≥ 11`);
* `PSL_{d≥4}`: `(2 f)^3 < [d]_q` via `8 < 31`, `64 < 85`, and `8 f^3 < 8^f` for all `f ≥ 3`;
* `c = 6` sharpening: `(d + 1) / (d - 2) ≤ 4 / 3` for `d ≥ 11`. -/
theorem order_bounds_classical_c6_c5 :
    (∀ d : ℕ, 8 ≤ d → (d : ℚ) / (d - 2 : ℚ) ≤ 4 / 3) ∧
    (∀ d : ℕ, 9 ≤ d → (d + 6 : ℚ) ≤ 2 * d - 3) ∧
    (8 < 31 ∧ 64 < 85 ∧ ∀ f : ℕ, 3 ≤ f → 8 * f ^ 3 < 8 ^ f) ∧
    (∀ d : ℕ, 9 ≤ d → (d : ℚ) / (d - 2 : ℚ) ≤ 9 / 7) ∧
    (∀ d : ℕ, 10 ≤ d → (d : ℚ) / (d - 2 : ℚ) ≤ 5 / 4) ∧
    (∀ d : ℕ, 9 ≤ d → (2 * d + 1 : ℚ) / (2 * d - 3 : ℚ) ≤ 4 / 3) ∧
    (∀ d : ℕ, 11 ≤ d → (2 * d + 1 : ℚ) / (2 * d - 3 : ℚ) ≤ 5 / 4) ∧
    (∀ d : ℕ, 11 ≤ d → (d + 1 : ℚ) / (d - 2 : ℚ) ≤ 4 / 3) := by
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hd' : (8 : ℚ) ≤ d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · intro d hd
    have hd' : (9 : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  · intro f hf
    induction f, hf using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hle : n + 1 ≤ 2 * n := by omega
      have hcube : (n + 1) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left hle 3
      calc 8 * (n + 1) ^ 3
          ≤ 8 * (2 * n) ^ 3 := Nat.mul_le_mul_left 8 hcube
        _ = 8 * (8 * n ^ 3) := by ring
        _ < 8 * 8 ^ n := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 8 ^ (n + 1) := by rw [pow_succ']
  · intro d hd
    have hd' : (9 : ℚ) ≤ d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · intro d hd
    have hd' : (10 : ℚ) ≤ d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · intro d hd
    have hd' : (9 : ℚ) ≤ d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · intro d hd
    have hd' : (11 : ℚ) ≤ d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · intro d hd
    have hd' : (11 : ℚ) ≤ d := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

/-- Elementary element-order bound (`lem:order-bounds`(f)) for `thm:pa-small` when `l ≥ 3`:
`3^l * m^15 ≤ m^(6 * l)` (equivalently `3^(l/3) * m^5 ≤ (m^l)^2 = n^2`) for all `m ≥ 3` and
`l ≥ 3`, with exact equality at `m = 3, l = 3`. -/
theorem pa_small_elem_order_l_ge_3 (m l : ℕ) (hm : 3 ≤ m) (hl : 3 ≤ l) :
    3 ^ l * m ^ 15 ≤ m ^ (6 * l) := by
  have h3m : 3 ^ l ≤ m ^ l := Nat.pow_le_pow_left hm l
  calc 3 ^ l * m ^ 15
      ≤ m ^ l * m ^ 15 := Nat.mul_le_mul_right (m ^ 15) h3m
    _ = m ^ (l + 15) := (pow_add m l 15).symm
    _ ≤ m ^ (6 * l) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Table 6, Case 3, Route II Core, and Theorem 1.2 transfer dominance inequalities at
`(b, c) = (5.1, 5)`, including `thm:pa-small` transfer at `D_inv ≤ 2 n^{5/2}`
(`10.17 < 11 < 19.915`, `7.5 < 10.17`, `8.251 < 10.17`, and without perfect-complement descent
at `e_0 = 4`: `12.41 < 13 < 24.69`). -/
theorem exponent_optimization_transfer_dominance :
    (∀ b : ℚ, 5 ≤ b → 3 * b < 6 * b) ∧
    ((153 / 10 : ℚ) < 306 / 10 ∧
      (1017 / 100 : ℚ) < 11 ∧ (11 : ℚ) < 19915 / 1000 ∧
      (15 / 2 : ℚ) < 1017 / 100 ∧ (8251 / 1000 : ℚ) < 1017 / 100 ∧
      (1241 / 100 : ℚ) < 13 ∧ (13 : ℚ) < 2469 / 100) ∧
    ((1195 / 100 : ℚ) < 1652 / 100 ∧ (917 / 100 : ℚ) < 12 ∧ (6 : ℚ) < 19 / 3 ∧ (7 : ℚ) < 9) ∧
    (Nat.factorial 7 < 7 ^ 5 ∧ 8 ^ 5 < Nat.factorial 8) ∧
    ((2589 / 1000 : ℚ) < 46 / 10 ∧ (7 : ℚ) < 75 / 10 ∧
      (75 / 10 : ℚ) < 85 / 10 ∧ (85 / 10 : ℚ) < 106 / 10) := by
  refine ⟨fun b hb => by linarith, by norm_num, by norm_num, ?_, by norm_num⟩
  norm_num [Nat.factorial]

end TransferUpgrades

end GaloisGroups.E2E.Primitive.PaperCore.DeepProofs
