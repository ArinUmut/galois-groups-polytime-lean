import Mathlib
import GaloisGroups.E2E.Core.Match

/-!
# Complex rational arithmetic with size control

Exact arithmetic on `ℚ(i)` (pairs of rationals) by primitive operations, and a size invariant for
the values arising when integral expressions are evaluated at approximations.

* `Small D k m q`: `q D^k ∈ ℤ` and `|q| ≤ 2^m`; then `ratSize q ≤ m + 2 k d + 4` when `D ≤ 2^d`
  (`ratSize_le_of_small`). Closed under sums, differences and products with the expected change
  of `k, m` (`Small.add`, `Small.sub`, `Small.mul`, `Small.mono`, `small_intCast`).
* `CSmall`: both components `Small`.
* `caddP`, `csubP`, `cmulP`: complex addition, subtraction and multiplication as programs, with
  `toC` of the result equal to the exact value, query counts and query sizes.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

/-! ### The size invariant -/

/-- `q · D^k` is an integer and `|q| ≤ 2^m`. -/
def Small (D k m : ℕ) (q : ℚ) : Prop := (∃ z : ℤ, q * (D : ℚ) ^ k = z) ∧ |q| ≤ 2 ^ m

theorem Small.mono {D k m k' m' : ℕ} {q : ℚ} (h : Small D k m q) (hk : k ≤ k') (hm : m ≤ m') :
    Small D k' m' q := by
  obtain ⟨⟨z, hz⟩, hq⟩ := h
  refine ⟨⟨z * (D : ℤ) ^ (k' - k), ?_⟩, hq.trans (pow_le_pow_right₀ (by norm_num) hm)⟩
  push_cast
  rw [← hz, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]

theorem Small.add {D k m : ℕ} {a b : ℚ} (ha : Small D k m a) (hb : Small D k m b) :
    Small D k (m + 1) (a + b) := by
  obtain ⟨⟨z, hz⟩, h1⟩ := ha
  obtain ⟨⟨w, hw⟩, h2⟩ := hb
  refine ⟨⟨z + w, by push_cast; rw [← hz, ← hw]; ring⟩, (abs_add_le a b).trans ?_⟩
  rw [pow_succ]; linarith

theorem Small.neg {D k m : ℕ} {a : ℚ} (ha : Small D k m a) : Small D k m (-a) := by
  obtain ⟨⟨z, hz⟩, h1⟩ := ha
  exact ⟨⟨-z, by push_cast; rw [← hz]; ring⟩, by rwa [abs_neg]⟩

theorem Small.sub {D k m : ℕ} {a b : ℚ} (ha : Small D k m a) (hb : Small D k m b) :
    Small D k (m + 1) (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem Small.mul {D k₁ m₁ k₂ m₂ : ℕ} {a b : ℚ} (ha : Small D k₁ m₁ a) (hb : Small D k₂ m₂ b) :
    Small D (k₁ + k₂) (m₁ + m₂) (a * b) := by
  obtain ⟨⟨z, hz⟩, h1⟩ := ha
  obtain ⟨⟨w, hw⟩, h2⟩ := hb
  refine ⟨⟨z * w, by push_cast; rw [← hz, ← hw]; ring⟩, ?_⟩
  rw [abs_mul, pow_add]
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

theorem small_intCast (D : ℕ) (z : ℤ) : Small D 0 (bitLen z) (z : ℚ) := by
  refine ⟨⟨z, by simp⟩, ?_⟩
  have h := abs_int_le_two_pow_bitLen z
  exact_mod_cast h

theorem small_zero (D k m : ℕ) : Small D k m 0 :=
  ⟨⟨0, by simp⟩, by simp⟩

/-- The size bound from the invariant. -/
theorem ratSize_le_of_small {D k m d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d) {q : ℚ}
    (h : Small D k m q) : ratSize q ≤ m + 2 * (k * d) + 4 := by
  obtain ⟨⟨z, hz⟩, hq⟩ := h
  have hDk : (0 : ℚ) < (D : ℚ) ^ k := by positivity
  have hq' : q = z / ((D ^ k : ℕ) : ℤ) := by
    rw [eq_div_iff (by push_cast; positivity)]; push_cast; exact hz
  have hden : (q.den : ℤ) ∣ ((D ^ k : ℕ) : ℤ) := by
    have := Rat.den_dvd z ((D ^ k : ℕ) : ℤ)
    rwa [Rat.divInt_eq_div, ← hq'] at this
  have hdenle : q.den ≤ D ^ k := by
    have := Int.le_of_dvd (by push_cast; positivity) hden
    exact_mod_cast this
  have hDk2 : D ^ k ≤ 2 ^ (k * d) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left hDd k
  have hnum : (q.num.natAbs : ℚ) ≤ 2 ^ (m + k * d) := by
    have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    rw [Nat.cast_natAbs, Int.cast_abs, h1, abs_mul, pow_add]
    gcongr
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hdenle.trans hDk2
  have hnum' : q.num.natAbs ≤ 2 ^ (m + k * d) := by exact_mod_cast hnum
  unfold ratSize
  have h1 := bitLen_le_of_natAbs_le hnum'
  have h2 := bitLen_le_of_natAbs_le (z := (q.den : ℤ)) (m := k * d)
    (by rw [Int.natAbs_natCast]; exact hdenle.trans hDk2)
  omega

/-- Both components are `Small`. -/
def CSmall (D k m : ℕ) (z : ℚ × ℚ) : Prop := Small D k m z.1 ∧ Small D k m z.2

theorem CSmall.mono {D k m k' m' : ℕ} {z : ℚ × ℚ} (h : CSmall D k m z) (hk : k ≤ k')
    (hm : m ≤ m') : CSmall D k' m' z := ⟨h.1.mono hk hm, h.2.mono hk hm⟩

/-! ### Complex arithmetic -/

/-- Complex addition.

Uncharged local steps: constant-size bookkeeping only. -/
def caddP (z w : ℚ × ℚ) : GProg (ℚ × ℚ) := do
  let a ← qaddP z.1 w.1
  let b ← qaddP z.2 w.2
  pure (a, b)

/-- Complex subtraction.

Uncharged local steps: constant-size bookkeeping only. -/
def csubP (z w : ℚ × ℚ) : GProg (ℚ × ℚ) := do
  let a ← qsubP z.1 w.1
  let b ← qsubP z.2 w.2
  pure (a, b)

/-- Complex multiplication.

Uncharged local steps: constant-size bookkeeping only. -/
def cmulP (z w : ℚ × ℚ) : GProg (ℚ × ℚ) := do
  let p₁ ← qmulP z.1 w.1
  let p₂ ← qmulP z.2 w.2
  let p₃ ← qmulP z.1 w.2
  let p₄ ← qmulP z.2 w.1
  let a ← qsubP p₁ p₂
  let b ← qaddP p₃ p₄
  pure (a, b)

/-- The exact sum, difference and product of complex rationals. -/
def cadd (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 + w.1, z.2 + w.2)
def csub (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 - w.1, z.2 - w.2)
def cmul (z w : ℚ × ℚ) : ℚ × ℚ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

theorem toC_cadd (z w : ℚ × ℚ) : toC (cadd z w) = toC z + toC w := by
  apply Complex.ext <;> simp [toC, cadd]

theorem toC_csub (z w : ℚ × ℚ) : toC (csub z w) = toC z - toC w := by
  apply Complex.ext <;> simp [toC, csub]

theorem toC_cmul (z w : ℚ × ℚ) : toC (cmul z w) = toC z * toC w := by
  apply Complex.ext <;> simp [toC, cmul]

variable {O : GOracle}

@[simp] theorem run_caddP (hO : Level0Spec O) (z w : ℚ × ℚ) : (caddP z w).run O = cadd z w := by
  simp [caddP, hO, cadd]

@[simp] theorem run_csubP (hO : Level0Spec O) (z w : ℚ × ℚ) : (csubP z w).run O = csub z w := by
  simp [csubP, hO, csub]

@[simp] theorem run_cmulP (hO : Level0Spec O) (z w : ℚ × ℚ) : (cmulP z w).run O = cmul z w := by
  simp [cmulP, hO, cmul]

@[simp] theorem queries_caddP (z w : ℚ × ℚ) : (caddP z w).queries O = 2 := by simp [caddP]
@[simp] theorem queries_csubP (z w : ℚ × ℚ) : (csubP z w).queries O = 2 := by simp [csubP]
@[simp] theorem queries_cmulP (z w : ℚ × ℚ) : (cmulP z w).queries O = 6 := by simp [cmulP]

theorem CSmall.cadd {D k m : ℕ} {z w : ℚ × ℚ} (hz : CSmall D k m z) (hw : CSmall D k m w) :
    CSmall D k (m + 1) (cadd z w) := ⟨hz.1.add hw.1, hz.2.add hw.2⟩

theorem CSmall.csub {D k m : ℕ} {z w : ℚ × ℚ} (hz : CSmall D k m z) (hw : CSmall D k m w) :
    CSmall D k (m + 1) (csub z w) := ⟨hz.1.sub hw.1, hz.2.sub hw.2⟩

theorem CSmall.cmul {D k₁ m₁ k₂ m₂ : ℕ} {z w : ℚ × ℚ} (hz : CSmall D k₁ m₁ z)
    (hw : CSmall D k₂ m₂ w) : CSmall D (k₁ + k₂) (m₁ + m₂ + 1) (cmul z w) :=
  ⟨(hz.1.mul hw.1).sub (hz.2.mul hw.2), (hz.1.mul hw.2).add (hz.2.mul hw.1)⟩

/-- Query sizes of complex arithmetic on `CSmall` arguments, with `D ≤ 2^d`. -/
theorem allQ_caddP (hO : Level0Spec O) {D k m d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {z w : ℚ × ℚ} (hz : CSmall D k m z) (hw : CSmall D k m w) :
    (caddP z w).AllQ O fun q => q.size ≤ 2 * (m + 2 * (k * d) + 4) := by
  have := ratSize_le_of_small hD hDd hz.1
  have := ratSize_le_of_small hD hDd hz.2
  have := ratSize_le_of_small hD hDd hw.1
  have := ratSize_le_of_small hD hDd hw.2
  simp only [caddP, allQ_bind, allQ_qaddP, allQ_pure, run_qaddP hO, Query.size, PrimOp.size,
    and_true]
  exact ⟨by omega, by omega⟩

theorem allQ_csubP (hO : Level0Spec O) {D k m d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {z w : ℚ × ℚ} (hz : CSmall D k m z) (hw : CSmall D k m w) :
    (csubP z w).AllQ O fun q => q.size ≤ 2 * (m + 2 * (k * d) + 4) := by
  have := ratSize_le_of_small hD hDd hz.1
  have := ratSize_le_of_small hD hDd hz.2
  have := ratSize_le_of_small hD hDd hw.1
  have := ratSize_le_of_small hD hDd hw.2
  simp only [csubP, allQ_bind, allQ_qsubP, allQ_pure, run_qsubP hO, Query.size, PrimOp.size,
    and_true]
  exact ⟨by omega, by omega⟩

theorem allQ_cmulP (hO : Level0Spec O) {D k₁ m₁ k₂ m₂ d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {z w : ℚ × ℚ} (hz : CSmall D k₁ m₁ z) (hw : CSmall D k₂ m₂ w) :
    (cmulP z w).AllQ O fun q => q.size ≤ 2 * (m₁ + m₂ + 2 * ((k₁ + k₂) * d) + 4) := by
  have e1 := ratSize_le_of_small hD hDd hz.1
  have e2 := ratSize_le_of_small hD hDd hz.2
  have e3 := ratSize_le_of_small hD hDd hw.1
  have e4 := ratSize_le_of_small hD hDd hw.2
  have f1 := ratSize_le_of_small hD hDd (hz.1.mul hw.1)
  have f2 := ratSize_le_of_small hD hDd (hz.2.mul hw.2)
  have f3 := ratSize_le_of_small hD hDd (hz.1.mul hw.2)
  have f4 := ratSize_le_of_small hD hDd (hz.2.mul hw.1)
  have g1 : k₁ * d ≤ (k₁ + k₂) * d := Nat.mul_le_mul_right _ (by omega)
  have g2 : k₂ * d ≤ (k₁ + k₂) * d := Nat.mul_le_mul_right _ (by omega)
  simp only [cmulP, allQ_bind, allQ_qmulP, allQ_qsubP, allQ_qaddP, allQ_pure, run_qmulP hO,
    Query.size, PrimOp.size, and_true]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end

end GaloisGroups.E2E.Core
