import GaloisGroups.E2E.OuterSubs.ChebGoodScan

/-!
# The bad integer of the Chebotarev scan

The scan must avoid the primes dividing `disc f` and finitely many further primes, given as a
`Finset ℕ` `S`. The bad integer is `|disc f| · ∏_{s ∈ S, 2 ≤ s} s`: every prime `p ∤ badInt`
satisfies `p ∤ disc f` and `p ∉ S`, and `log (badInt)` is bounded by `7 T²` for
`T = 2 deg f + polySize f + ∑_{s ∈ S} log₂(s+1) + 2`.
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

/-- The size bound of the scan: `2 deg f + polySize f + ∑ log₂(s+1) + 2`. -/
def chebSize (f : ℤ[X]) (S : Finset ℕ) : ℕ :=
  2 * f.natDegree + polySize f + (S.sum fun s => Nat.log 2 (s + 1)) + 2

/-- The product of the elements `≥ 2` of `S`. -/
def badFactor (S : Finset ℕ) : ℕ := ∏ s ∈ S.filter (fun s => 2 ≤ s), s

/-- The integer whose prime divisors the scan avoids. -/
noncomputable def badInt (f : ℤ[X]) (S : Finset ℕ) : ℕ := f.discr.natAbs * badFactor S

theorem badFactor_dvd {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hp2 : 2 ≤ p) : p ∣ badFactor S :=
  Finset.dvd_prod_of_mem (fun s => s) (Finset.mem_filter.2 ⟨hp, hp2⟩)

theorem badFactor_ne_zero (S : Finset ℕ) : badFactor S ≠ 0 := by
  rw [badFactor]
  exact Finset.prod_ne_zero_iff.2 (fun s hs => by
    obtain ⟨-, hs2⟩ := Finset.mem_filter.1 hs
    omega)

theorem discr_natAbs_dvd_badInt (f : ℤ[X]) (S : Finset ℕ) : f.discr.natAbs ∣ badInt f S :=
  dvd_mul_right _ _

theorem badInt_ne_zero {f : ℤ[X]} (hd : f.discr ≠ 0) (S : Finset ℕ) : badInt f S ≠ 0 := by
  rw [badInt]
  exact mul_ne_zero (Int.natAbs_ne_zero.2 hd) (badFactor_ne_zero S)

/-- A prime `p ∤ badInt f S` does not belong to `S`. -/
theorem not_mem_of_not_dvd_badInt {f : ℤ[X]} {S : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (h : ¬ (p : ℤ) ∣ (badInt f S : ℤ)) : p ∉ S := by
  intro hpS
  apply h
  have hdvd : p ∣ badInt f S :=
    dvd_mul_of_dvd_right (badFactor_dvd hpS hp.two_le) _
  exact Int.natCast_dvd_natCast.2 hdvd

/-- `log s ≤ 2 log₂(s+1)` for `s ≥ 2`. -/
theorem log_le_two_natLog {s : ℕ} (hs : 2 ≤ s) :
    Real.log (s : ℝ) ≤ 2 * (Nat.log 2 (s + 1) : ℝ) := by
  have hlt : (s : ℝ) < (2 : ℝ) ^ (Nat.log 2 (s + 1) + 1) := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (s + 1)
    have h1 : ((s + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 (s + 1) + 1) := by exact_mod_cast h
    have h2 : (s : ℝ) < ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hlog : Real.log (s : ℝ) ≤ ((Nat.log 2 (s + 1) + 1 : ℕ) : ℝ) * Real.log 2 := by
    calc Real.log (s : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 (s + 1) + 1)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < s)) hlt.le
      _ = ((Nat.log 2 (s + 1) + 1 : ℕ) : ℝ) * Real.log 2 := by
          rw [Real.log_pow]
  have hpos : 1 ≤ Nat.log 2 (s + 1) := Nat.log_pos (b := 2) (by norm_num) (by omega)
  have hpos' : (1 : ℝ) ≤ (Nat.log 2 (s + 1) : ℝ) := by exact_mod_cast hpos
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hstep : ((Nat.log 2 (s + 1) + 1 : ℕ) : ℝ) * Real.log 2 ≤
      2 * (Nat.log 2 (s + 1) : ℝ) := by
    push_cast
    nlinarith
  exact hlog.trans hstep

/-- `log (∏_{s ∈ S, 2 ≤ s} s) ≤ 2 ∑_{s ∈ S} log₂(s+1)`. -/
theorem log_badFactor_le (S : Finset ℕ) :
    Real.log ((badFactor S : ℕ) : ℝ) ≤ 2 * ((S.sum fun s => Nat.log 2 (s + 1) : ℕ) : ℝ) := by
  classical
  rw [badFactor, Nat.cast_prod]
  rw [Real.log_prod (fun s hs => by
    obtain ⟨-, hs2⟩ := Finset.mem_filter.1 hs
    have hpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < s)
    exact ne_of_gt hpos)]
  calc ∑ s ∈ S.filter (fun s => 2 ≤ s), Real.log (s : ℝ)
      ≤ ∑ s ∈ S.filter (fun s => 2 ≤ s), 2 * (Nat.log 2 (s + 1) : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        exact log_le_two_natLog (Finset.mem_filter.1 hs).2
    _ ≤ ∑ s ∈ S, 2 * (Nat.log 2 (s + 1) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro s hs hns
          positivity
    _ = 2 * ((S.sum fun s => Nat.log 2 (s + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]

theorem chebSize_pos (f : ℤ[X]) (S : Finset ℕ) : 2 ≤ chebSize f S := by
  rw [chebSize]; omega

/-- **The logarithmic size of the bad integer.** For monic `f`, `log (badInt f S)` is at most
`7 T²` with `T = chebSize f S`. -/
theorem log_badInt_le {f : ℤ[X]} (hf : f.Monic) (S : Finset ℕ) :
    Real.log ((badInt f S : ℕ) : ℝ) ≤ 7 * ((chebSize f S : ℕ) : ℝ) ^ 2 := by
  classical
  set T := chebSize f S with hTdef
  have hT2 : (2 : ℝ) ≤ (T : ℝ) := by
    have : 2 ≤ T := chebSize_pos f S
    exact_mod_cast this
  rcases eq_or_ne f.discr 0 with h0 | hd
  · have hzero : badInt f S = 0 := by rw [badInt, h0]; simp
    rw [hzero]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have hDne : (f.discr.natAbs : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.2 hd
    have hFne : (badFactor S : ℝ) ≠ 0 := by
      exact_mod_cast badFactor_ne_zero S
    have hlog : Real.log ((badInt f S : ℕ) : ℝ) =
        Real.log (f.discr.natAbs : ℝ) + Real.log ((badFactor S : ℕ) : ℝ) := by
      rw [badInt, Nat.cast_mul, Real.log_mul hDne hFne]
    have h1 : Real.log (f.discr.natAbs : ℝ) ≤ 6 * (T : ℝ) ^ 2 := by
      refine log_discr_le_six_sq hf (T := (T : ℝ)) ?_
      have : f.natDegree + polySize f + 2 ≤ T := by rw [hTdef, chebSize]; omega
      exact_mod_cast this
    have h2 : Real.log ((badFactor S : ℕ) : ℝ) ≤ 2 * ((S.sum fun s => Nat.log 2 (s + 1) : ℕ) : ℝ) :=
      log_badFactor_le S
    have h3 : ((S.sum fun s => Nat.log 2 (s + 1) : ℕ) : ℝ) ≤ (T : ℝ) := by
      have : S.sum (fun s => Nat.log 2 (s + 1)) ≤ T := by rw [hTdef, chebSize]; omega
      exact_mod_cast this
    have h4 : (0 : ℝ) ≤ ((S.sum fun s => Nat.log 2 (s + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h5 : 2 * ((S.sum fun s => Nat.log 2 (s + 1) : ℕ) : ℝ) ≤ (T : ℝ) ^ 2 := by
      nlinarith
    rw [hlog]
    nlinarith

end GaloisGroups.E2E.OuterSubs
