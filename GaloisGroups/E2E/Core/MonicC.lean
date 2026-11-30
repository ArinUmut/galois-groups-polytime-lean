import Mathlib
import GaloisGroups.E2E.Core.Monic
import GaloisGroups.E2E.Core.PolyProd

/-!
# A computable form of the monic reduction (B.1)

`monicReduce f` is Mathlib's `integralNormalization f`, which has no code. `monicReduceC f` builds
the same polynomial from its coefficient list `c_i a^(n-1-i)` (`i < n`) and `1` (`i = n`), where
`a` is the leading coefficient and `n` the degree; `monicReduceC_eq` identifies the two for `f ≠ 0`,
so every lemma of `Monic` applies to `monicReduceC`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial

/-- The monic reduction `a^(n-1) f(x/a)` from its coefficient list (computable). -/
def monicReduceC (f : ℤ[X]) : ℤ[X] :=
  intPoly ((List.range (f.natDegree + 1)).map fun i =>
    if i = f.natDegree then 1 else f.coeff i * f.leadingCoeff ^ (f.natDegree - 1 - i))

theorem coeff_monicReduceC (f : ℤ[X]) (k : ℕ) :
    (monicReduceC f).coeff k = if k ≤ f.natDegree then
      (if k = f.natDegree then 1 else f.coeff k * f.leadingCoeff ^ (f.natDegree - 1 - k))
    else 0 := by
  rw [monicReduceC, coeff_intPoly, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k ≤ f.natDegree
  · rw [List.getElem?_range (by omega), if_pos hk]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), if_neg hk]
    rfl

/-- **`monicReduceC` computes `monicReduce`.** -/
theorem monicReduceC_eq {f : ℤ[X]} (hf : f ≠ 0) : monicReduceC f = monicReduce f := by
  ext k
  rw [coeff_monicReduceC, monicReduce]
  by_cases hk : k = f.natDegree
  · subst hk
    rw [if_pos le_rfl, if_pos rfl, integralNormalization_coeff_natDegree hf]
  · rw [integralNormalization_coeff_ne_natDegree hk, if_neg hk]
    split_ifs with hle
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

end GaloisGroups.E2E.Core
