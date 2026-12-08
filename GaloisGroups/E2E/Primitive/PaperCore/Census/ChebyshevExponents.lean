import Mathlib.Tactic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chebyshev's theta bound and the exponents of the branch costs

This file formalizes the numerical content that `sec_prelim.tex` (`lem:prime-select`)
and `sec_reduction.tex` (`thm:uniform`, `lem:rd-dominating-params`,
`lem:rd-dominating-cost`, `lem:rd-landau-cost`) extract from the Chebyshev
function `θ` and from the LLL cost `D^12 + D^9 H^3`.

## Contents

* `theta_eq_theta_add_log_prod_Ico`: the interval decomposition
  `θ X = θ y + log ∏_{y < p ≤ X} p`, built from Mathlib's `primorial_add`.
* `RosserSchoenfeld`: the classical estimate `0.84 x < θ x` for `x ≥ 101` and
  `θ x < 1.01624 x` for `x > 0`, as an explicit hypothesis.  The estimate is a
  deep analytic theorem and is not available in Mathlib; the two numerical
  constants that the paper's proof uses are proved here (`0.84 * 1.21 = 1.0164`
  and `log 2 < 0.84`).
* `theta_gap_of_RS`: from the estimate, `θ x - θ y > Λ log 2` whenever
  `x ≥ 101 + 1.21 y + Λ` and `y ≥ 0`.
* `exists_prime_not_dvd`: if `Q < 2^Λ` then some prime in `(y, X]` does not
  divide `Q`, which is the counting step of `lem:prime-select`.
* `CostBound`: the big-O bookkeeping for costs of the shape `n^A s^3`, with
  monotonicity, sums and the LLL exponent `9 d + 3 h`.
* `dominatingExp`: `e = 8 + log 8 / log 12`, with `e < 8.83683`, the LLL exponent
  `15 e + 3 < 135.5525`, and `15 e + 3 + 8 < 143.5525 < 144`.
* The Route I/II, Landau and uniform exponent comparisons (`34`, `43`, `10`,
  `19`, `25`, `121`, `144`).
-/

namespace GaloisGroups.E2E.Primitive.PaperCore.Census

namespace ChebyshevExponents

/-! ## 1. The Chebyshev function `θ` -/

/-- `θ` at a natural number is the logarithm of the primorial. -/
theorem theta_natCast_eq_log_primorial (n : ℕ) :
    Chebyshev.theta (n : ℝ) = Real.log (primorial n) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]

/-- `θ` is monotone on the natural numbers. -/
theorem theta_nat_mono : Monotone fun n : ℕ => Chebyshev.theta (n : ℝ) :=
  fun _ _ h => Chebyshev.theta_mono (by exact_mod_cast h)

/-- The interval decomposition of `θ`:
`θ X = θ y + log ∏_{y < p ≤ X} p` for `y ≤ X`. -/
theorem theta_eq_theta_add_log_prod_Ico {y X : ℕ} (hy : y ≤ X) :
    Chebyshev.theta (X : ℝ) =
      Chebyshev.theta (y : ℝ) +
        Real.log (∏ p ∈ Finset.Ico (y + 1) (X + 1) with Nat.Prime p, (p : ℝ)) := by
  rw [theta_natCast_eq_log_primorial, theta_natCast_eq_log_primorial, ← Nat.cast_prod]
  have hX : y + (X - y) = X := Nat.add_sub_cancel' hy
  have h := primorial_add y (X - y)
  rw [hX] at h
  rw [h, Nat.cast_mul, Real.log_mul]
  · exact_mod_cast primorial_ne_zero y
  · refine Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    exact (Finset.mem_filter.mp hp).2.ne_zero

/-- `exp (θ X - θ y)` is the product of the primes in `(y, X]`. -/
theorem exp_theta_sub_theta {y X : ℕ} (hy : y ≤ X) :
    Real.exp (Chebyshev.theta (X : ℝ) - Chebyshev.theta (y : ℝ)) =
      ∏ p ∈ Finset.Ico (y + 1) (X + 1) with Nat.Prime p, (p : ℝ) := by
  rw [theta_eq_theta_add_log_prod_Ico hy, add_sub_cancel_left, Real.exp_log]
  exact Finset.prod_pos fun p hp => by
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos

/-- If the logarithmic gap exceeds `Λ log 2`, the prime product exceeds `2^Λ`. -/
theorem two_pow_lt_prod_primes {y X Λ : ℕ} (hy : y ≤ X)
    (hgap : (Λ : ℝ) * Real.log 2 <
      Chebyshev.theta (X : ℝ) - Chebyshev.theta (y : ℝ)) :
    (2 : ℝ) ^ Λ < ∏ p ∈ Finset.Ico (y + 1) (X + 1) with Nat.Prime p, (p : ℝ) := by
  rw [← exp_theta_sub_theta hy]
  have h := Real.exp_lt_exp.mpr hgap
  rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h

/-! ## 2. The Rosser--Schoenfeld estimates

The classical estimate of Rosser and Schoenfeld is a deep theorem of analytic
number theory.  It enters the paper as an external input, so it is recorded here
as an explicit hypothesis; everything that the paper derives from it is proved
below. -/

/-- The Rosser--Schoenfeld bounds for the Chebyshev function:
`0.84 x < θ x` for `x ≥ 101` and `θ x < 1.01624 x` for `x > 0`. -/
def RosserSchoenfeld : Prop :=
  (∀ x : ℝ, 101 ≤ x → 0.84 * x < Chebyshev.theta x) ∧
    (∀ x : ℝ, 0 < x → Chebyshev.theta x < 1.01624 * x)

/-- The two constants of the estimate satisfy `1.01624 < 0.84 * 1.21`. -/
theorem slope_lt : (1.01624 : ℝ) < 0.84 * 1.21 := by norm_num

/-- `log 2 < 0.84`. -/
theorem log_two_lt : Real.log 2 < 0.84 :=
  Real.log_two_lt_d9.trans (by norm_num)

/-- The upper estimate at a natural number (including `0`, where `θ 0 = 0`). -/
theorem theta_le_of_RS (hRS : RosserSchoenfeld) (y : ℕ) :
    Chebyshev.theta (y : ℝ) ≤ 1.01624 * y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · exact (hRS.2 (y : ℝ) (by exact_mod_cast hy)).le

/-- The logarithmic gap of `lem:prime-select`: if `x ≥ 101 + 1.21 y + Λ`,
`y ≥ 0` and `Λ > 0`, then `θ x - θ y > Λ log 2`. -/
theorem theta_gap_of_RS (hRS : RosserSchoenfeld) {x y Λ : ℝ}
    (hx : 101 + 1.21 * y + Λ ≤ x) (hy : 0 ≤ y) (hΛ : 0 < Λ) :
    Λ * Real.log 2 < Chebyshev.theta x - Chebyshev.theta y := by
  have hx101 : 101 ≤ x := by linarith
  have hlow : 0.84 * x < Chebyshev.theta x := hRS.1 x hx101
  have hup : Chebyshev.theta y ≤ 1.01624 * y := by
    rcases eq_or_lt_of_le hy with h | h
    · rw [← h]; simp
    · exact (hRS.2 y h).le
  have hlog2 : Real.log 2 < 0.84 := log_two_lt
  have h84 : 0 < (0.84 : ℝ) := by norm_num
  nlinarith [slope_lt, hlow, hup, hlog2, hΛ, hx]

/-- The gap with the explicit upper end point
`X = 101 + ⌈1.21 y⌉ + Λ` of `lem:prime-select`. -/
theorem theta_gap_ceil (hRS : RosserSchoenfeld) {y Λ : ℕ} (hΛ : 0 < Λ) :
    (Λ : ℝ) * Real.log 2 <
      Chebyshev.theta ((101 + ⌈(1.21 : ℝ) * y⌉₊ + Λ : ℕ) : ℝ) -
        Chebyshev.theta (y : ℝ) := by
  apply theta_gap_of_RS hRS _ (by positivity) (by exact_mod_cast hΛ)
  have hc : (1.21 : ℝ) * y ≤ (⌈(1.21 : ℝ) * y⌉₊ : ℕ) := Nat.le_ceil _
  push_cast
  linarith

/-! ## 3. The counting step of `lem:prime-select` -/

/-- A product of pairwise coprime divisors of `Q` divides `Q`. -/
theorem prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) {Q : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ Q) : (∏ i ∈ s, f i) ∣ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a r ha ih =>
      rw [Finset.prod_insert ha]
      have hcop' : ∀ i ∈ r, ∀ j ∈ r, i ≠ j → Nat.Coprime (f i) (f j) :=
        fun i hi j hj hij =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have hdiv : (∏ i ∈ r, f i) ∣ Q :=
        ih hcop' fun i hi => hdvd i (Finset.mem_insert_of_mem hi)
      have hca : Nat.Coprime (f a) (∏ i ∈ r, f i) :=
        Nat.Coprime.prod_right fun i hi =>
          hcop a (Finset.mem_insert_self a r) i (Finset.mem_insert_of_mem hi)
            (fun hai => ha (hai ▸ hi))
      exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a r)) hdiv

/-- Distinct primes are coprime. -/
theorem prime_coprime_of_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : p ≠ q) : Nat.Coprime p q := by
  rw [hp.coprime_iff_not_dvd]
  intro hpq
  exact h ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)

/-- Counting step of `lem:prime-select`: if `0 < Q < 2^Λ` and the logarithmic
gap exceeds `Λ log 2`, then some prime in `(y, X]` does not divide `Q`. -/
theorem exists_prime_not_dvd {Q : ℕ} (hQ : 0 < Q) {y X Λ : ℕ} (hy : y ≤ X)
    (hQlt : (Q : ℝ) < (2 : ℝ) ^ Λ)
    (hgap : (Λ : ℝ) * Real.log 2 <
      Chebyshev.theta (X : ℝ) - Chebyshev.theta (y : ℝ)) :
    ∃ p : ℕ, Nat.Prime p ∧ y < p ∧ p ≤ X ∧ ¬ p ∣ Q := by
  by_contra h
  rw [not_exists] at h
  set s : Finset ℕ := (Finset.Ico (y + 1) (X + 1)).filter Nat.Prime with hs
  set P : ℕ := ∏ p ∈ s, p with hP
  have hdvd : ∀ p ∈ s, p ∣ Q := by
    intro p hp
    rw [hs, Finset.mem_filter, Finset.mem_Ico] at hp
    by_contra hpq
    exact h p ⟨hp.2, by omega, by omega, hpq⟩
  have hcop : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime p q := by
    intro p hp q hq hpq
    rw [hs, Finset.mem_filter] at hp hq
    exact prime_coprime_of_ne hp.2 hq.2 hpq
  have hP_dvd : P ∣ Q := prod_dvd_of_pairwise_coprime s id hcop hdvd
  have hP_le : P ≤ Q := Nat.le_of_dvd hQ hP_dvd
  have hP_lt : (2 : ℝ) ^ Λ < (P : ℝ) := by
    have h := two_pow_lt_prod_primes hy hgap
    rw [hP, hs, Nat.cast_prod]
    exact h
  have hP_le_Q : (P : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hP_le
  linarith

/-! ## 4. Big-O bookkeeping for branch costs -/

/-- A cost function `f n s` is bounded by `C n^A s^3`. -/
def CostBound (A : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n s : ℕ, 1 ≤ n → 1 ≤ s → f n s ≤ C * (n : ℝ) ^ A * (s : ℝ) ^ 3

/-- A cost function with an explicit polylogarithmic factor
`C n^A (log n)^c (s + log n)^3`. -/
def CostBoundLog (A c : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n s : ℕ, 1 ≤ n → 1 ≤ s →
    f n s ≤ C * (n : ℝ) ^ A * Real.log n ^ c * ((s : ℝ) + Real.log n) ^ 3

/-- Increasing the exponent preserves a cost bound. -/
theorem costBound_mono {a A : ℕ} {f : ℕ → ℕ → ℝ} (h : CostBound a f) (ha : a ≤ A) :
    CostBound A f := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C, hC, fun n s hn hs => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hna : (n : ℝ) ^ a ≤ (n : ℝ) ^ A := pow_le_pow_right₀ hn1 ha
  have hs3 : (0 : ℝ) ≤ (s : ℝ) ^ 3 := by positivity
  calc f n s ≤ C * (n : ℝ) ^ a * (s : ℝ) ^ 3 := hf n s hn hs
    _ ≤ C * (n : ℝ) ^ A * (s : ℝ) ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ hs3
        exact mul_le_mul_of_nonneg_left hna hC

/-- A sum of two cost bounds is bounded by the larger exponent. -/
theorem costBound_add {a b : ℕ} {f g : ℕ → ℕ → ℝ}
    (hf : CostBound a f) (hg : CostBound b g) :
    CostBound (max a b) (fun n s => f n s + g n s) := by
  obtain ⟨Cf, hCf, hf⟩ := hf
  obtain ⟨Cg, hCg, hg⟩ := hg
  refine ⟨Cf + Cg, by positivity, fun n s hn hs => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs3 : (0 : ℝ) ≤ (s : ℝ) ^ 3 := by positivity
  have hfa : (n : ℝ) ^ a ≤ (n : ℝ) ^ (max a b) :=
    pow_le_pow_right₀ hn1 (le_max_left _ _)
  have hgb : (n : ℝ) ^ b ≤ (n : ℝ) ^ (max a b) :=
    pow_le_pow_right₀ hn1 (le_max_right _ _)
  have h1 : f n s ≤ Cf * (n : ℝ) ^ (max a b) * (s : ℝ) ^ 3 :=
    (hf n s hn hs).trans <| by
      apply mul_le_mul_of_nonneg_right _ hs3
      exact mul_le_mul_of_nonneg_left hfa hCf
  have h2 : g n s ≤ Cg * (n : ℝ) ^ (max a b) * (s : ℝ) ^ 3 :=
    (hg n s hn hs).trans <| by
      apply mul_le_mul_of_nonneg_right _ hs3
      exact mul_le_mul_of_nonneg_left hgb hCg
  calc f n s + g n s
      ≤ Cf * (n : ℝ) ^ (max a b) * (s : ℝ) ^ 3 +
          Cg * (n : ℝ) ^ (max a b) * (s : ℝ) ^ 3 := add_le_add h1 h2
    _ = (Cf + Cg) * (n : ℝ) ^ (max a b) * (s : ℝ) ^ 3 := by ring

/-- A cost function with a polylogarithmic factor is bounded by
`n^(A + c + 3) s^3`, since `log n ≤ n`. -/
theorem costBound_of_log {A c : ℕ} {f : ℕ → ℕ → ℝ} (h : CostBoundLog A c f) :
    CostBound (A + c + 3) f := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨8 * C, by positivity, fun n s hn hs => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogn : Real.log n ≤ (n : ℝ) := Real.log_le_self hn0
  have hlogc : Real.log n ^ c ≤ (n : ℝ) ^ c := pow_le_pow_left₀ hlogn0 hlogn c
  have hsum : (s : ℝ) + Real.log n ≤ 2 * (n : ℝ) * (s : ℝ) := by nlinarith
  have hsum0 : 0 ≤ (s : ℝ) + Real.log n := by positivity
  have hsum3 : ((s : ℝ) + Real.log n) ^ 3 ≤ (2 * (n : ℝ) * (s : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hsum0 hsum 3
  have hnA : (0 : ℝ) ≤ (n : ℝ) ^ A := by positivity
  have hmain : Real.log n ^ c * ((s : ℝ) + Real.log n) ^ 3 ≤
      8 * (n : ℝ) ^ (c + 3) * (s : ℝ) ^ 3 := by
    have hcube : (2 * (n : ℝ) * (s : ℝ)) ^ 3 = 8 * (n : ℝ) ^ 3 * (s : ℝ) ^ 3 := by ring
    calc Real.log n ^ c * ((s : ℝ) + Real.log n) ^ 3
        ≤ (n : ℝ) ^ c * (2 * (n : ℝ) * (s : ℝ)) ^ 3 :=
          mul_le_mul hlogc hsum3 (by positivity) (by positivity)
      _ = (n : ℝ) ^ c * (8 * (n : ℝ) ^ 3 * (s : ℝ) ^ 3) := by rw [hcube]
      _ = 8 * ((n : ℝ) ^ c * (n : ℝ) ^ 3) * (s : ℝ) ^ 3 := by ring
      _ = 8 * (n : ℝ) ^ (c + 3) * (s : ℝ) ^ 3 := by rw [← pow_add]
  calc f n s ≤ C * (n : ℝ) ^ A * Real.log n ^ c * ((s : ℝ) + Real.log n) ^ 3 :=
        hf n s hn hs
    _ = C * ((n : ℝ) ^ A * (Real.log n ^ c * ((s : ℝ) + Real.log n) ^ 3)) := by ring
    _ ≤ C * ((n : ℝ) ^ A * (8 * (n : ℝ) ^ (c + 3) * (s : ℝ) ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul_of_nonneg_left hmain hnA
    _ = 8 * C * ((n : ℝ) ^ A * (n : ℝ) ^ (c + 3)) * (s : ℝ) ^ 3 := by ring
    _ = (8 * C) * (n : ℝ) ^ (A + (c + 3)) * (s : ℝ) ^ 3 := by rw [← pow_add]
    _ = (8 * C) * (n : ℝ) ^ (A + c + 3) * (s : ℝ) ^ 3 := by rw [Nat.add_assoc]

/-- The LLL cost `D^9 H^3` with `D ≤ n^d` and `H ≤ n^h s` has exponent
`9 d + 3 h`. -/
theorem costBound_lll (d h : ℕ) :
    CostBound (9 * d + 3 * h)
      (fun n s => ((n : ℝ) ^ d) ^ 9 * (((n : ℝ) ^ h) * (s : ℝ)) ^ 3) := by
  refine ⟨1, zero_le_one, fun n s _ _ => ?_⟩
  dsimp only
  have h1 : ((n : ℝ) ^ d) ^ 9 = (n : ℝ) ^ (9 * d) := by
    rw [← pow_mul, Nat.mul_comm]
  have h2 : (((n : ℝ) ^ h) * (s : ℝ)) ^ 3 = (n : ℝ) ^ (3 * h) * (s : ℝ) ^ 3 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm h 3]
  rw [h1, h2, ← mul_assoc, ← pow_add, one_mul]

/-! ## 5. The dominating exponent `e = 8 + log 8 / log 12` -/

/-- The exponent `e = 8 + log₁₂ 8` of `lem:rd-dominating-params`. -/
noncomputable def dominatingExp : ℝ := 8 + Real.log 8 / Real.log 12

theorem log_eight : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num

theorem log_twelve : Real.log 12 = Real.log 3 + 2 * Real.log 2 := by
  rw [show (12 : ℝ) = 3 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- `e > 8`. -/
theorem dominatingExp_gt_eight : 8 < dominatingExp := by
  have h : 0 < Real.log 8 / Real.log 12 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  simp only [dominatingExp]
  linarith

/-- `e < 8.83683`. -/
theorem dominatingExp_lt : dominatingExp < 8.83683 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2' : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h3 : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
  have hden : 0 < Real.log 3 + 2 * Real.log 2 := by nlinarith
  rw [dominatingExp, log_eight, log_twelve]
  have h8 : (8.83683 : ℝ) = 8 + 0.83683 := by norm_num
  rw [h8, add_lt_add_iff_left, div_lt_iff₀ hden]
  nlinarith

/-- `12 e + 3 (e + 1) = 15 e + 3`. -/
theorem dominating_lll_eq :
    12 * dominatingExp + 3 * (dominatingExp + 1) = 15 * dominatingExp + 3 := by
  ring

/-- The LLL exponent of the dominating branch, `15 e + 3 < 135.5525`. -/
theorem dominating_lll_lt :
    12 * dominatingExp + 3 * (dominatingExp + 1) < 135.5525 := by
  rw [dominating_lll_eq]
  nlinarith [dominatingExp_lt]

/-- Adding the `n^8` orbits, `15 e + 3 + 8 < 143.5525`. -/
theorem dominating_orbit_lt :
    12 * dominatingExp + 3 * (dominatingExp + 1) + 8 < 143.5525 := by
  rw [dominating_lll_eq]
  nlinarith [dominatingExp_lt]

/-- The dominating branch fits the uniform exponent: `15 e + 3 + 8 < 144`. -/
theorem dominating_uniform_lt :
    12 * dominatingExp + 3 * (dominatingExp + 1) + 8 < 144 := by
  rw [dominating_lll_eq]
  nlinarith [dominatingExp_lt]

/-! ## 6. The exponents of the branch costs -/

/-- Route I, `AS`: `D_V < 3 n² log n` and `H(R_V) = O(n⁵ log n (s + log n))`
give `9·2 + 3·5 = 33`, and the polylogarithmic factor is absorbed into one
further power of `n`: `O(n³⁴ s³)`. -/
theorem route1_as_exp : 9 * 2 + 3 * 5 + 1 ≤ 34 := by norm_num

/-- Route I, `PA`: `D_V < n³` and `H(R_{V₁^l}) = O(n⁵ (s + log n))` give
`9·3 + 3·5 = 42`, and the `(s + log n)³` factor is absorbed into one further
power of `n`: `O(n⁴³ s³)`. -/
theorem route1_pa_exp : 9 * 3 + 3 * 5 + 1 ≤ 43 := by norm_num

/-- Route II, core stage, `AS`: the resolvent degree is `[A:S] < 3 log₂ n` and
the height is `O(n³ log n (s + log n))`, giving `O(n⁹ (log n)¹² (s + log n)³)
= O(n¹⁰ s³)`. -/
theorem route2_core_as_exp : 9 + 1 ≤ 10 := by norm_num

/-- Route II, core stage, `PA`: `D_M < n` and height `O(n³ (s + log n))` give
`O(n¹⁸ (s + log n)³) = O(n¹⁹ s³)`. -/
theorem route2_core_pa_exp : 18 + 1 ≤ 19 := by norm_num

/-- Route II end to end: the shared front end costs `O(n²⁴ (s + log n)³)
= O(n²⁵ s³)`, so `O(n²⁵ s³)` covers the core stages in both families. -/
theorem route2_e2e_exp : 24 + 1 ≤ 25 := by norm_num

/-- Route II saves `24` powers of `n` over Route I in `AS`: `34 - 10 = 24`. -/
theorem route2_speedup_as : 34 - 10 = 24 := by norm_num

/-- Route II saves `24` powers of `n` over Route I in `PA`: `43 - 19 = 24`. -/
theorem route2_speedup_pa : 43 - 19 = 24 := by norm_num

/-- The Landau branch `|G| ≤ n⁹`: `D_N = n D_j ≤ n¹⁰`, LLL contributes
`12·10 = 120` and the `log n` tower steps one more power: `O(n¹²¹ s³)`. -/
theorem landau_exp : 12 * 10 + 1 ≤ 121 := by norm_num

/-- The uniform exponent dominates the Landau branch. -/
theorem landau_le_uniform : 121 ≤ 144 := by norm_num

/-- The uniform exponent dominates every remaining branch (largest `75`). -/
theorem branches_le_uniform : 75 ≤ 144 := by norm_num

/-- The dominating branch exponent `143.5525` is below the uniform `144`. -/
theorem dominating_exp_le_uniform : (143.5525 : ℝ) < 144 := by norm_num

/-- The pipeline cost: a front end `25`, the Landau branch `121` and the
branches bounded by `144` sum to `O(n¹⁴⁴ s³)`. -/
theorem pipeline_cost {front landau branches : ℕ → ℕ → ℝ}
    (h1 : CostBound 25 front) (h2 : CostBound 121 landau) (h3 : CostBound 144 branches) :
    CostBound 144 (fun n s => front n s + landau n s + branches n s) := by
  have h12 : CostBound 121 (fun n s => front n s + landau n s) := by
    simpa using costBound_add h1 h2
  have h123 := costBound_add h12 h3
  simpa using h123

/-- Route II end to end: front end `25` together with a core stage bounded by
`10` (or `19`) stays within `O(n²⁵ s³)`. -/
theorem route2_cost {front core : ℕ → ℕ → ℝ}
    (h1 : CostBound 25 front) (h2 : CostBound 10 core) :
    CostBound 25 (fun n s => front n s + core n s) := by
  have h := costBound_add h1 h2
  simpa using h

end ChebyshevExponents

end GaloisGroups.E2E.Primitive.PaperCore.Census
