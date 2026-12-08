import GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Deterministic prime selection

`GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.PrimeSelect`

This module formalizes `sec_prelim.tex` `lem:prime-select`: for an integer
`Q ≠ 0` of bit length `Λ` and an integer `y ≥ 1`, the smallest prime `p₀ > y`
with `p₀ ∤ Q` satisfies `p₀ ≤ X = 101 + ⌈1.21 y⌉ + Λ`.  The proof is
Chebotarev-free and factorization-free: it only uses that `|Q| < 2^Λ` and the
Rosser--Schoenfeld bounds `0.84 x < θ x` (`x ≥ 101`) and `θ x < 1.01624 x`
(`x > 0`) for the Chebyshev function `θ(x) = ∑_{p ≤ x} log p`, together with
`0.84 · 1.21 > 1.01624` and `log 2 < 0.84`.

The analytic input and the counting step are established in `cn04`
(`Census.ChebyshevExponents`): `theta_gap_ceil` gives
`Λ log 2 < θ X - θ y` and `exists_prime_not_dvd` turns a product of all primes
in `(y, X]` dividing `Q` into the contradiction `2^Λ < ∏ p ≤ Q`.  This file
builds on those two results:

* `primeBound` is the explicit `X`, `le_primeBound` and
  `primeBound_le_two_mul_add` record `y ≤ X` and `X ≤ 2y + Λ + 101`.
* `exists_prime_not_dvd_le`: some prime in `(y, X]` does not divide `Q`.
* `leastPrimeNotDvd`: the least prime `> y` not dividing `Q`, built with
  `Nat.find`; `leastPrimeNotDvd_spec`, `leastPrimeNotDvd_min`,
  `leastPrimeNotDvd_le` and `leastPrimeNotDvd_minimal` are its specification,
  its bound `≤ X`, and its minimality (every smaller prime `> y` divides `Q`).
  `leastPrimeNotDvd_eq_of_spec` shows that these properties determine it
  uniquely, i.e. the search is deterministic.
* `leastPrimeNotDvd_odd`: for `y ≥ 2` the selected prime is odd.
* `exists_least_prime_not_dvd_int_le`: the integer version (`Q : ℤ`,
  `Q.natAbs < 2^Λ`).  `primeSelect_discriminant` applies it to
  `Q = 2 a D`: the selected prime is odd and divides neither `a` nor `D`, so it
  is unramified for a field whose discriminant divides `D`.
* `primeBound_le_poly`: with `y ≤ n^9` and `Λ ≤ C (n+1) (s+1)` the bound is
  `≤ 2 n^9 + C (n+1) (s+1) + 101`, an explicit polynomial in the input size.
* `primeSelectWork` is the bit-operation model of the scan (sieve up to `X`
  plus one reduction of a `Λ`-bit integer per candidate prime);
  `primeSelectWork_le` bounds it by `X (log₂ X + 1)² + X Λ (log₂ X + 1)` and
  `primeSelectWork_poly` by `X³ + X² Λ`, matching
  `O(X Λ log X + X log² X)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer

open GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents

/-! ## 1. The explicit bound `X = 101 + ⌈1.21 y⌉ + Λ` -/

/-- The explicit upper bound `X` of `lem:prime-select`. -/
noncomputable def primeBound (y Λ : ℕ) : ℕ := 101 + ⌈(1.21 : ℝ) * y⌉₊ + Λ

/-- `⌈1.21 y⌉ ≤ 2 y` for every `y ≥ 0`. -/
theorem ceil_121_mul_le (y : ℕ) : ⌈(1.21 : ℝ) * y⌉₊ ≤ 2 * y := by
  rw [Nat.ceil_le]
  have h : (1.21 : ℝ) * y ≤ 2 * y := by
    have hy : (0 : ℝ) ≤ y := by positivity
    nlinarith
  push_cast
  exact h

/-- `y` lies below the bound: `y ≤ X`. -/
theorem le_primeBound (y Λ : ℕ) : y ≤ primeBound y Λ := by
  have h1 : (y : ℝ) ≤ (1.21 : ℝ) * y := by
    have hy : (0 : ℝ) ≤ y := by positivity
    nlinarith
  have h2 : (1.21 : ℝ) * y ≤ (⌈(1.21 : ℝ) * y⌉₊ : ℕ) := Nat.le_ceil _
  have h3 : (y : ℝ) ≤ (⌈(1.21 : ℝ) * y⌉₊ : ℕ) := h1.trans h2
  have h4 : y ≤ ⌈(1.21 : ℝ) * y⌉₊ := by exact_mod_cast h3
  unfold primeBound
  omega

/-- The bound is at least `101`, the range where `0.84 x < θ x` is available. -/
theorem primeBound_ge_101 (y Λ : ℕ) : 101 ≤ primeBound y Λ := by
  unfold primeBound
  omega

/-- The explicit linear form `X ≤ 2 y + Λ + 101`. -/
theorem primeBound_le_two_mul_add (y Λ : ℕ) : primeBound y Λ ≤ 2 * y + Λ + 101 := by
  have h := ceil_121_mul_le y
  unfold primeBound
  omega

/-- `X` is monotone in `y`. -/
theorem primeBound_mono_left {y y' Λ : ℕ} (h : y ≤ y') : primeBound y Λ ≤ primeBound y' Λ := by
  have hc : ⌈(1.21 : ℝ) * y⌉₊ ≤ ⌈(1.21 : ℝ) * y'⌉₊ := by
    apply Nat.ceil_mono
    have : (0 : ℝ) ≤ 1.21 := by norm_num
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) this
  unfold primeBound
  omega

/-- `X` is monotone in `Λ`. -/
theorem primeBound_mono_right (y : ℕ) {Λ Λ' : ℕ} (h : Λ ≤ Λ') : primeBound y Λ ≤ primeBound y Λ' := by
  unfold primeBound
  omega

/-! ## 2. Existence of a prime in `(y, X]` not dividing `Q` -/

/-- `lem:prime-select`, existence form: if `0 < Q < 2^Λ` and `y ≥ 1`, then some
prime in `(y, X]` does not divide `Q`.  No factorization of `Q` is used, only
its bit length `Λ`. -/
theorem exists_prime_not_dvd_le {Q : ℕ} (hQ : 0 < Q) {y Λ : ℕ} (_hy : 1 ≤ y)
    (hQΛ : Q < 2 ^ Λ) (hRS : RosserSchoenfeld) :
    ∃ p, Nat.Prime p ∧ y < p ∧ p ≤ primeBound y Λ ∧ ¬ p ∣ Q := by
  have hΛ : 0 < Λ := by
    rcases Nat.eq_zero_or_pos Λ with h | h
    · rw [h, pow_zero] at hQΛ
      omega
    · exact h
  have hyX : y ≤ primeBound y Λ := le_primeBound y Λ
  have hQlt : (Q : ℝ) < (2 : ℝ) ^ Λ := by exact_mod_cast hQΛ
  have hgap : (Λ : ℝ) * Real.log 2 <
      Chebyshev.theta (primeBound y Λ : ℝ) - Chebyshev.theta (y : ℝ) := by
    simpa [primeBound] using theta_gap_ceil (y := y) (Λ := Λ) hRS hΛ
  exact exists_prime_not_dvd hQ hyX hQlt hgap

/-! ## 3. The least prime `> y` not dividing `Q` -/

/-- `p` is a prime `> y` that does not divide `Q`. -/
def PrimeNotDvd (Q y p : ℕ) : Prop := Nat.Prime p ∧ y < p ∧ ¬ p ∣ Q

instance (Q y : ℕ) : DecidablePred (PrimeNotDvd Q y) := fun p => by
  unfold PrimeNotDvd
  infer_instance

/-- The set of primes `> y` not dividing `Q` is nonempty once `0 < Q < 2^Λ`. -/
theorem exists_primeNotDvd {Q : ℕ} (hQ : 0 < Q) {y Λ : ℕ} (hy : 1 ≤ y)
    (hQΛ : Q < 2 ^ Λ) (hRS : RosserSchoenfeld) :
    ∃ p, PrimeNotDvd Q y p := by
  obtain ⟨p, hp, hgt, _hle, hnd⟩ := exists_prime_not_dvd_le hQ hy hQΛ hRS
  exact ⟨p, hp, hgt, hnd⟩

/-- The least prime `p > y` with `p ∤ Q`, as the least witness of
`PrimeNotDvd Q y`.  The predicate is decidable, so the search is deterministic. -/
noncomputable def leastPrimeNotDvd (Q y : ℕ) (h : ∃ p, PrimeNotDvd Q y p) : ℕ :=
  Nat.find h

/-- Specification of `leastPrimeNotDvd`. -/
theorem leastPrimeNotDvd_spec {Q y : ℕ} (h : ∃ p, PrimeNotDvd Q y p) :
    PrimeNotDvd Q y (leastPrimeNotDvd Q y h) :=
  Nat.find_spec h

/-- No smaller prime `> y` can avoid dividing `Q`. -/
theorem leastPrimeNotDvd_minimal {Q y : ℕ} (h : ∃ p, PrimeNotDvd Q y p) {q : ℕ}
    (hq : Nat.Prime q) (hqy : y < q) (hqlt : q < leastPrimeNotDvd Q y h) : q ∣ Q := by
  by_contra hqnd
  exact Nat.find_min h (show q < Nat.find h from hqlt) ⟨hq, hqy, hqnd⟩

/-- `leastPrimeNotDvd` is below every prime `> y` not dividing `Q`. -/
theorem leastPrimeNotDvd_min {Q y : ℕ} (h : ∃ p, PrimeNotDvd Q y p) {q : ℕ}
    (hq : PrimeNotDvd Q y q) : leastPrimeNotDvd Q y h ≤ q :=
  Nat.find_min' h hq

/-- The bound `p₀ ≤ X` for the least prime not dividing `Q`. -/
theorem leastPrimeNotDvd_le {Q : ℕ} (hQ : 0 < Q) {y Λ : ℕ} (hy : 1 ≤ y)
    (hQΛ : Q < 2 ^ Λ) (hRS : RosserSchoenfeld) (h : ∃ p, PrimeNotDvd Q y p) :
    Nat.Prime (leastPrimeNotDvd Q y h) ∧ y < leastPrimeNotDvd Q y h ∧
      leastPrimeNotDvd Q y h ≤ primeBound y Λ ∧ ¬ leastPrimeNotDvd Q y h ∣ Q := by
  obtain ⟨p1, hp1p, hp1gt, hp1le, hp1nd⟩ := exists_prime_not_dvd_le hQ hy hQΛ hRS
  have hspec := leastPrimeNotDvd_spec h
  have hle := leastPrimeNotDvd_min h ⟨hp1p, hp1gt, hp1nd⟩
  exact ⟨hspec.1, hspec.2.1, hle.trans hp1le, hspec.2.2⟩

/-- The specification and minimality determine the selected prime uniquely:
the search is deterministic. -/
theorem leastPrimeNotDvd_eq_of_spec {Q y : ℕ} (h : ∃ p, PrimeNotDvd Q y p) {p : ℕ}
    (hp : PrimeNotDvd Q y p) (hmin : ∀ q, PrimeNotDvd Q y q → p ≤ q) :
    leastPrimeNotDvd Q y h = p := by
  apply le_antisymm
  · exact leastPrimeNotDvd_min h hp
  · exact hmin _ (leastPrimeNotDvd_spec h)

/-- For `y ≥ 2` the selected prime is odd. -/
theorem leastPrimeNotDvd_odd {Q y : ℕ} (h : ∃ p, PrimeNotDvd Q y p) (hy : 2 ≤ y) :
    Odd (leastPrimeNotDvd Q y h) := by
  have hspec := leastPrimeNotDvd_spec h
  exact hspec.1.odd_of_ne_two (by have := hspec.2.1; omega)

/-- Bundled form of `lem:prime-select`: the least prime `p₀ > y` with `p₀ ∤ Q`
satisfies `p₀ ≤ X`, and every smaller prime `> y` divides `Q`. -/
theorem exists_least_prime_not_dvd_le {Q : ℕ} (hQ : 0 < Q) {y Λ : ℕ} (hy : 1 ≤ y)
    (hQΛ : Q < 2 ^ Λ) (hRS : RosserSchoenfeld) :
    ∃ p0, Nat.Prime p0 ∧ y < p0 ∧ p0 ≤ primeBound y Λ ∧ ¬ p0 ∣ Q ∧
      ∀ q, Nat.Prime q → y < q → q < p0 → q ∣ Q := by
  have hex := exists_primeNotDvd hQ hy hQΛ hRS
  have hspec := leastPrimeNotDvd_spec hex
  obtain ⟨p1, hp1p, hp1gt, hp1le, hp1nd⟩ := exists_prime_not_dvd_le hQ hy hQΛ hRS
  have hle := leastPrimeNotDvd_min hex ⟨hp1p, hp1gt, hp1nd⟩
  refine ⟨leastPrimeNotDvd Q y hex, hspec.1, hspec.2.1, hle.trans hp1le, hspec.2.2, ?_⟩
  intro q hq hqy hqlt
  exact leastPrimeNotDvd_minimal hex hq hqy hqlt

/-! ## 4. Bit length and polynomial form -/

/-- If `Q < 2^Λ` then `Λ` is an upper bound for the bit length of `Q`. -/
theorem natSize_le_of_lt_two_pow {Q Λ : ℕ} (h : Q < 2 ^ Λ) : Nat.size Q ≤ Λ :=
  Nat.size_le.mpr h

/-- The explicit polynomial bound: for `y ≤ n^9` and `Λ ≤ C (n+1) (s+1)`,
`X ≤ 2 n^9 + C (n+1) (s+1) + 101`. -/
theorem primeBound_le_poly {y Λ n s C : ℕ} (hy : y ≤ n ^ 9)
    (hΛ : Λ ≤ C * (n + 1) * (s + 1)) :
    primeBound y Λ ≤ 2 * n ^ 9 + C * (n + 1) * (s + 1) + 101 := by
  have h := primeBound_le_two_mul_add y Λ
  omega

/-- The selected prime satisfies the same explicit polynomial bound. -/
theorem leastPrimeNotDvd_le_poly {Q y Λ n s C : ℕ} (hQ : 0 < Q) {hy : 1 ≤ y}
    (hQΛ : Q < 2 ^ Λ) (hRS : RosserSchoenfeld) (h : ∃ p, PrimeNotDvd Q y p)
    (hyn : y ≤ n ^ 9) (hΛ : Λ ≤ C * (n + 1) * (s + 1)) :
    leastPrimeNotDvd Q y h ≤ 2 * n ^ 9 + C * (n + 1) * (s + 1) + 101 := by
  have hle := (leastPrimeNotDvd_le hQ hy hQΛ hRS h).2.2.1
  exact hle.trans (primeBound_le_poly hyn hΛ)

/-! ## 5. Integer form and the discriminant application -/

/-- Integer form of `lem:prime-select`: for `Q : ℤ`, `Q ≠ 0` with
`Q.natAbs < 2^Λ`, some prime in `(y, X]` does not divide `Q`. -/
theorem exists_least_prime_not_dvd_int_le {Q : ℤ} (hQ : Q ≠ 0) {y Λ : ℕ} (hy : 1 ≤ y)
    (hQΛ : Q.natAbs < 2 ^ Λ) (hRS : RosserSchoenfeld) :
    ∃ p, Nat.Prime p ∧ y < p ∧ p ≤ primeBound y Λ ∧ ¬ (p : ℤ) ∣ Q := by
  have hpos : 0 < Q.natAbs := Int.natAbs_pos.mpr hQ
  obtain ⟨p, hp, hgt, hle, hnd⟩ := exists_prime_not_dvd_le hpos hy hQΛ hRS
  refine ⟨p, hp, hgt, hle, ?_⟩
  intro hdvd
  exact hnd (Int.natCast_dvd.mp hdvd)

/-- Application to a discriminant: for `Q = 2 a D` the selected prime is odd
and divides neither `a` nor `D`, hence is unramified for a number field whose
discriminant divides `D` (and does not divide `a`). -/
theorem primeSelect_discriminant {a D : ℤ} (ha : a ≠ 0) (hD : D ≠ 0)
    {y Λ : ℕ} (hy : 2 ≤ y) (hQΛ : (2 * a * D).natAbs < 2 ^ Λ)
    (hRS : RosserSchoenfeld) :
    ∃ p, Nat.Prime p ∧ Odd p ∧ p ≤ primeBound y Λ ∧
      ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ D := by
  have hQ : 2 * a * D ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hD
  obtain ⟨p, hp, hgt, hle, hnd⟩ :=
    exists_least_prime_not_dvd_int_le (y := y) (Λ := Λ) hQ (by omega) hQΛ hRS
  refine ⟨p, hp, hp.odd_of_ne_two (by omega), hle, ?_, ?_⟩
  · intro hd
    exact hnd (by
      have h : (p : ℤ) ∣ a * (2 * D) := dvd_mul_of_dvd_left hd (2 * D)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h)
  · intro hd
    exact hnd (by
      have h : (p : ℤ) ∣ 2 * a * D := dvd_mul_of_dvd_right hd (2 * a)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h)

/-! ## 6. Bit-operation model of the deterministic scan -/

/-- Bit-operation model of the scan: sieve the primes up to `X`
(`X (log₂ X + 1)²` operations) and reduce the `Λ`-bit integer `Q` modulo each
candidate prime in `(y, X]` (`Λ (log₂ X + 1)` operations per prime). -/
def primeSelectWork (y X Λ : ℕ) : ℕ :=
  X * (Nat.log 2 X + 1) ^ 2 +
    ((Finset.Ico (y + 1) (X + 1)).filter Nat.Prime).card * (Λ * (Nat.log 2 X + 1))

/-- The number of candidate primes in `(y, X]` is at most `X`, so the work is
at most `X (log₂ X + 1)² + X Λ (log₂ X + 1)`, the shape
`O(X Λ log X + X log² X)` of `lem:prime-select`. -/
theorem primeSelectWork_le (y X Λ : ℕ) :
    primeSelectWork y X Λ ≤
      X * (Nat.log 2 X + 1) ^ 2 + X * (Λ * (Nat.log 2 X + 1)) := by
  unfold primeSelectWork
  have hcard : ((Finset.Ico (y + 1) (X + 1)).filter Nat.Prime).card ≤ X := by
    calc ((Finset.Ico (y + 1) (X + 1)).filter Nat.Prime).card
        ≤ (Finset.Ico (y + 1) (X + 1)).card := Finset.card_filter_le _ _
      _ = (X + 1) - (y + 1) := Nat.card_Ico _ _
      _ ≤ X := by omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _

/-- For `X ≥ 1` the work is at most `X³ + X² Λ`, since `log₂ X + 1 ≤ X`. -/
theorem primeSelectWork_poly {X : ℕ} (hX : 1 ≤ X) (y Λ : ℕ) :
    primeSelectWork y X Λ ≤ X ^ 3 + X ^ 2 * Λ := by
  refine (primeSelectWork_le y X Λ).trans ?_
  have hlog : Nat.log 2 X + 1 ≤ X := by
    have h := Nat.log_lt_self 2 (by omega : X ≠ 0)
    omega
  have hsq : (Nat.log 2 X + 1) ^ 2 ≤ X ^ 2 := by
    calc (Nat.log 2 X + 1) ^ 2 ≤ X * X := by
          rw [pow_two]
          exact Nat.mul_le_mul hlog hlog
      _ = X ^ 2 := by ring
  have h1 : X * (Nat.log 2 X + 1) ^ 2 ≤ X * X ^ 2 := Nat.mul_le_mul_left X hsq
  have h2 : X * (Λ * (Nat.log 2 X + 1)) ≤ X * (Λ * X) :=
    Nat.mul_le_mul_left X (Nat.mul_le_mul_left Λ hlog)
  calc X * (Nat.log 2 X + 1) ^ 2 + X * (Λ * (Nat.log 2 X + 1))
      ≤ X * X ^ 2 + X * (Λ * X) := Nat.add_le_add h1 h2
    _ = X ^ 3 + X ^ 2 * Λ := by ring

end GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer
