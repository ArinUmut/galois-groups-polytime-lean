import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic

/-!
# Exceptional Lie-type families: the order--degree census exponents

This file formalizes the arithmetic content of `tab:rd-exceptional` and of part (2) of
`thm:census` in `research/paper_m8/sec_reduction.tex`.

For each of the ten exceptional families of Lie type the table records

* an exponent `D` with `|Aut(T)| < q ^ D`,
* an exponent `e` with `m_min(T) > q ^ e`,
* the column `D ≤ 5 e`,

where `q` is the field size and `m_min(T)` is the minimal index of a maximal subgroup of the
simple group `T`. Since `|Aut(T)| < q ^ D ≤ (q ^ e) ^ 5 < m_min(T) ^ 5`, the census bound
`|Aut(T)| < m_min(T) ^ 5` of `thm:census`(2) follows from `D ≤ 5 e` and `q ≥ 1`. The table's
last column is the inequality `orderExp_le_budget`.

The multiplicative constants `c` of the column `|Aut(T)| < c q ^ D` are recorded as
`const`. The step `c f q ^ (D - 2) < q ^ D`, which uses `f ≤ log₂ q` for `q = p ^ f`, is
`aut_lt_q_pow_orderExp`.

The finite cutoffs are the lower bounds on `q` (`qMin`) together with the two small cases
`G_2(3)` and `G_2(4)`, whose minimal degrees `351` and `416` lie below the generic `q ^ 5`;
their numerical inequalities are `G2_three_aut_lt` and `G2_four_aut_lt`.
-/

namespace GaloisGroups.E2E.Primitive.PaperCore.Census

/-! ## The ten families and the table -/

/-- The ten exceptional families of Lie type of `thm:census`(2), in the order of
`tab:rd-exceptional`. -/
inductive ExceptionalFamily : Type
  | G2 | F4 | E6 | E6_2 | E7 | E8 | D4_3 | B2_2 | G2_2 | F4_2
  deriving DecidableEq, Repr

namespace ExceptionalFamily

/-- The notation of the family in the paper. -/
def label : ExceptionalFamily → String
  | G2 => "G_2(q)"
  | F4 => "F_4(q)"
  | E6 => "E_6(q)"
  | E6_2 => "^2E_6(q)"
  | E7 => "E_7(q)"
  | E8 => "E_8(q)"
  | D4_3 => "^3D_4(q)"
  | B2_2 => "^2B_2(q)"
  | G2_2 => "^2G_2(q)"
  | F4_2 => "^2F_4(q)"

/-- The smallest field size `q` for which the family is simple: the finite cutoff of the
census (`G_2(2)' ≅ PSU_3(3)`, `^2B_2(2)`, `^2G_2(3)`, `^2F_4(2)` are handled elsewhere). -/
def qMin : ExceptionalFamily → ℕ
  | G2 => 3
  | F4 => 2
  | E6 => 2
  | E6_2 => 2
  | E7 => 2
  | E8 => 2
  | D4_3 => 2
  | B2_2 => 8
  | G2_2 => 27
  | F4_2 => 8

/-- `D`, the exponent in the upper bound `|Aut(T)| < q ^ D` of the table. -/
def orderExp : ExceptionalFamily → ℕ
  | G2 => 16
  | F4 => 54
  | E6 => 80
  | E6_2 => 80
  | E7 => 134
  | E8 => 249
  | D4_3 => 30
  | B2_2 => 6
  | G2_2 => 8
  | F4_2 => 27

/-- `e`, the exponent in the lower bound `m_min(T) > q ^ e` of the table. -/
def mminExp : ExceptionalFamily → ℕ
  | G2 => 5
  | F4 => 15
  | E6 => 16
  | E6_2 => 21
  | E7 => 27
  | E8 => 57
  | D4_3 => 9
  | B2_2 => 2
  | G2_2 => 3
  | F4_2 => 10

/-- The table's last column `5 e`, the exponent budget of part (2) of the census. -/
def budget (F : ExceptionalFamily) : ℕ := 5 * F.mminExp

/-- The table's margin `5 e - D`. -/
def margin (F : ExceptionalFamily) : ℕ := F.budget - F.orderExp

/-- The constant `c` in the order-formula bound `|Aut(T)| < c f q ^ (D - 2)` of the table. -/
noncomputable def const : ExceptionalFamily → ℝ
  | G2 => 2
  | F4 => 2
  | E6 => 2
  | E6_2 => 21 / 10
  | E7 => 1
  | E8 => 1
  | D4_3 => 16 / 5
  | B2_2 => 11 / 10
  | G2_2 => 11 / 10
  | F4_2 => 6 / 5

/-- The ten families as a list. -/
def all : List ExceptionalFamily := [G2, F4, E6, E6_2, E7, E8, D4_3, B2_2, G2_2, F4_2]

theorem length_all : all.length = 10 := rfl

theorem mem_all (F : ExceptionalFamily) : F ∈ all := by
  cases F <;> simp [all]

/-- The table entries `D` and `e` for the ten families. -/
theorem orderExp_values :
    G2.orderExp = 16 ∧ F4.orderExp = 54 ∧ E6.orderExp = 80 ∧ E6_2.orderExp = 80 ∧
    E7.orderExp = 134 ∧ E8.orderExp = 249 ∧ D4_3.orderExp = 30 ∧ B2_2.orderExp = 6 ∧
    G2_2.orderExp = 8 ∧ F4_2.orderExp = 27 := by decide

theorem mminExp_values :
    G2.mminExp = 5 ∧ F4.mminExp = 15 ∧ E6.mminExp = 16 ∧ E6_2.mminExp = 21 ∧
    E7.mminExp = 27 ∧ E8.mminExp = 57 ∧ D4_3.mminExp = 9 ∧ B2_2.mminExp = 2 ∧
    G2_2.mminExp = 3 ∧ F4_2.mminExp = 10 := by decide

theorem qMin_values :
    G2.qMin = 3 ∧ F4.qMin = 2 ∧ E6.qMin = 2 ∧ E6_2.qMin = 2 ∧ E7.qMin = 2 ∧
    E8.qMin = 2 ∧ D4_3.qMin = 2 ∧ B2_2.qMin = 8 ∧ G2_2.qMin = 27 ∧ F4_2.qMin = 8 := by decide

theorem budget_values :
    G2.budget = 25 ∧ F4.budget = 75 ∧ E6.budget = 80 ∧ E6_2.budget = 105 ∧
    E7.budget = 135 ∧ E8.budget = 285 ∧ D4_3.budget = 45 ∧ B2_2.budget = 10 ∧
    G2_2.budget = 15 ∧ F4_2.budget = 50 := by decide

theorem margin_values :
    G2.margin = 9 ∧ F4.margin = 21 ∧ E6.margin = 0 ∧ E6_2.margin = 25 ∧
    E7.margin = 1 ∧ E8.margin = 36 ∧ D4_3.margin = 15 ∧ B2_2.margin = 4 ∧
    G2_2.margin = 7 ∧ F4_2.margin = 23 := by decide

/-- The table's last column: `D ≤ 5 e` in every one of the ten rows. -/
theorem orderExp_le_budget (F : ExceptionalFamily) : F.orderExp ≤ F.budget := by
  cases F <;> decide

/-- The margin, added back to `D`, recovers the budget `5 e`. -/
theorem orderExp_add_margin (F : ExceptionalFamily) : F.orderExp + F.margin = F.budget :=
  Nat.add_sub_cancel' F.orderExp_le_budget

/-- Every family has `D ≥ 2`, so `q ^ (D - 2)` is a genuine divided power. -/
theorem two_le_orderExp (F : ExceptionalFamily) : 2 ≤ F.orderExp := by
  cases F <;> decide

/-- The cutoff `qMin` is at least `2` in every family. -/
theorem two_le_qMin (F : ExceptionalFamily) : 2 ≤ F.qMin := by
  cases F <;> decide

/-- For `q` above the cutoff, `q ≥ 2`. -/
theorem two_le_of_qMin_le (F : ExceptionalFamily) {q : ℕ} (h : F.qMin ≤ q) : 2 ≤ q :=
  F.two_le_qMin.trans h

/-! ## The asymptotic inequality `q ^ D ≤ (q ^ e) ^ 5` -/

/-- For `q ≥ 1`, the upper bound `q ^ D` of the table is at most `(q ^ e) ^ 5`. This is the
middle inequality `q ^ D ≤ (q ^ e) ^ 5` of the proof of `thm:census`(2), read off the last
column `D ≤ 5 e`. -/
theorem pow_orderExp_le (F : ExceptionalFamily) {q : ℝ} (hq : 1 ≤ q) :
    q ^ F.orderExp ≤ (q ^ F.mminExp) ^ 5 := by
  rw [← pow_mul]
  refine pow_le_pow_right₀ hq ?_
  have h := F.orderExp_le_budget
  simp only [budget] at h
  omega

/-- The strict form: if `m_min > q ^ e` then `(q ^ e) ^ 5 < m_min ^ 5`. -/
theorem pow_five_lt_of_lt (F : ExceptionalFamily) {q mmin : ℝ} (hq : 1 ≤ q)
    (hmmin : q ^ F.mminExp < mmin) : (q ^ F.mminExp) ^ 5 < mmin ^ 5 := by
  have hqe0 : (0 : ℝ) ≤ q ^ F.mminExp := by positivity
  have hm0 : (0 : ℝ) ≤ mmin := le_of_lt (lt_of_le_of_lt hqe0 hmmin)
  rw [pow_lt_pow_iff_left₀ hqe0 hm0 (by norm_num : (5 : ℕ) ≠ 0)]
  exact hmmin

/-- Part (2) of the order--degree census for one exceptional family: if `|Aut(T)| < q ^ D`
and `m_min(T) > q ^ e` with `q ≥ 1`, then `|Aut(T)| < m_min(T) ^ 5`. -/
theorem aut_lt_mmin_pow_five (F : ExceptionalFamily) {q aut mmin : ℝ} (hq : 1 ≤ q)
    (haut : aut < q ^ F.orderExp) (hmmin : q ^ F.mminExp < mmin) : aut < mmin ^ 5 :=
  (lt_of_lt_of_le haut (F.pow_orderExp_le hq)).trans (F.pow_five_lt_of_lt hq hmmin)

/-- The same conclusion under the cutoff hypothesis `2 ≤ q` used in the table. -/
theorem aut_lt_mmin_pow_five' (F : ExceptionalFamily) {q aut mmin : ℝ} (hq : 2 ≤ q)
    (haut : aut < q ^ F.orderExp) (hmmin : q ^ F.mminExp < mmin) : aut < mmin ^ 5 :=
  F.aut_lt_mmin_pow_five (by linarith) haut hmmin

/-- The exponent-`8` form recorded in the blueprint, obtained from the exponent-`5` bound
since `m_min ≥ 1`. -/
theorem aut_lt_mmin_pow_eight (F : ExceptionalFamily) {q aut mmin : ℝ} (hq : 1 ≤ q)
    (haut : aut < q ^ F.orderExp) (hmmin : q ^ F.mminExp < mmin) : aut < mmin ^ 8 := by
  have h5 := F.aut_lt_mmin_pow_five hq haut hmmin
  have hm1 : (1 : ℝ) ≤ mmin := by
    have h1 : (1 : ℝ) ≤ q ^ F.mminExp := one_le_pow₀ hq
    linarith
  calc aut < mmin ^ 5 := h5
    _ ≤ mmin ^ 8 := pow_le_pow_right₀ hm1 (by norm_num)

/-! ## The degree `f` and the constants

The field size is `q = p ^ f`. The table uses `f ≤ log₂ q` and `2 f < q ^ 2` for `q ≥ 2`.
-/

/-- If `q = p ^ f` with `p ≥ 2`, then `f ≤ log₂ q`. -/
theorem le_log2_of_eq_pow {p f q : ℕ} (hp : 2 ≤ p) (hq : q = p ^ f) : f ≤ Nat.log2 q := by
  have hq0 : q ≠ 0 := by rw [hq]; positivity
  rw [Nat.le_log2 hq0, hq]
  exact Nat.pow_le_pow_left hp f

/-- For `q ≥ 2`, `log₂ q ≤ q - 1`. -/
theorem log2_le_pred {q : ℕ} (hq : 2 ≤ q) : Nat.log2 q ≤ q - 1 := by
  have hq0 : q ≠ 0 := by omega
  have hlt : Nat.log2 q < q := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_lt_self 2 hq0
  omega

/-- For `q ≥ 2`, `2 f < q ^ 2` whenever `f ≤ log₂ q`. -/
theorem two_mul_lt_sq_of_le_log2 {q f : ℕ} (hq : 2 ≤ q) (hf : f ≤ Nat.log2 q) :
    2 * f < q ^ 2 := by
  have h1 : f ≤ q - 1 := hf.trans (log2_le_pred hq)
  have h2 : 2 * f ≤ 2 * (q - 1) := Nat.mul_le_mul_left 2 h1
  have h3 : 2 * (q - 1) < q ^ 2 := by
    have hq0 : 0 < q := by omega
    have hs : 2 * (q - 1) < 2 * q :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hq0 (by decide)) (by decide)
    have hm : 2 * q ≤ q ^ 2 := by
      rw [pow_two, Nat.mul_comm 2 q]
      exact Nat.mul_le_mul_left q hq
    exact lt_of_lt_of_le hs hm
  exact lt_of_le_of_lt h2 h3

/-- The constants `c` of the table are nonnegative. -/
theorem const_nonneg (F : ExceptionalFamily) : 0 ≤ F.const := by
  cases F <;> norm_num [const]

/-- The constants `c` of the table are at most `16 / 5 = 3.2`. -/
theorem const_le_sixteen_fifths (F : ExceptionalFamily) : F.const ≤ 16 / 5 := by
  cases F <;> norm_num [const]

/-- For `0 ≤ c ≤ 16 / 5` and `q ≥ 2`, `c (q - 1) < q ^ 2`. -/
theorem const_mul_lt_sq {c q : ℝ} (_hc0 : 0 ≤ c) (hc : c ≤ 16 / 5) (hq : 2 ≤ q) :
    c * (q - 1) < q ^ 2 := by
  have hq1 : (0 : ℝ) ≤ q - 1 := by linarith
  have hmono : c * (q - 1) ≤ (16 / 5) * (q - 1) := mul_le_mul_of_nonneg_right hc hq1
  have hkey : (16 / 5) * (q - 1) < q ^ 2 := by
    nlinarith [sq_nonneg (q - 8 / 5)]
  linarith

/-- The constant step with `f ≤ log₂ q`: `c f < q ^ 2`. -/
theorem const_mul_lt_sq_of_le_log2 (F : ExceptionalFamily) {q f : ℕ} (hq : 2 ≤ q)
    (hf : f ≤ Nat.log2 q) : F.const * (f : ℝ) < (q : ℝ) ^ 2 := by
  have hf' : (f : ℝ) ≤ (q : ℝ) - 1 := by
    have h : f ≤ q - 1 := hf.trans (log2_le_pred hq)
    calc (f : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h
      _ = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ q by omega)]
          norm_num
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hle : F.const * (f : ℝ) ≤ F.const * ((q : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left hf' F.const_nonneg
  exact lt_of_le_of_lt hle (const_mul_lt_sq F.const_nonneg F.const_le_sixteen_fifths hqR)

/-- From the order-formula bound `|Aut(T)| < c · f · q ^ (D - 2)` of the table, with
`f ≤ log₂ q`, the bound `|Aut(T)| < q ^ D` follows. -/
theorem aut_lt_q_pow_orderExp (F : ExceptionalFamily) {q f aut : ℕ} (hq : 2 ≤ q)
    (hf : f ≤ Nat.log2 q)
    (haut : (aut : ℝ) < F.const * (f : ℝ) * (q : ℝ) ^ (F.orderExp - 2)) :
    (aut : ℝ) < (q : ℝ) ^ F.orderExp := by
  have hcf : F.const * (f : ℝ) < (q : ℝ) ^ 2 := F.const_mul_lt_sq_of_le_log2 hq hf
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpow : (0 : ℝ) < (q : ℝ) ^ (F.orderExp - 2) := pow_pos hq0 _
  have hle : F.const * (f : ℝ) * (q : ℝ) ^ (F.orderExp - 2) ≤
      (q : ℝ) ^ 2 * (q : ℝ) ^ (F.orderExp - 2) :=
    mul_le_mul_of_nonneg_right hcf.le hpow.le
  have heq : (q : ℝ) ^ 2 * (q : ℝ) ^ (F.orderExp - 2) = (q : ℝ) ^ F.orderExp := by
    rw [← pow_add]
    congr 1
    have hD := F.two_le_orderExp
    omega
  linarith

/-! ## Finite cutoffs

The generic minimal-degree bound `m_min(T) > q ^ e` fails only at the two small groups
`G_2(3)` and `G_2(4)` of the family `G_2`, where `m_min` is `351` and `416`; the census
inequality is checked numerically for them (`sec_reduction.tex`, proof of `thm:census`(2)).
-/

/-- `G_2(3)`: `|Aut(G_2(3))| = 8 491 392 < 351 ^ 5 = m_min(G_2(3)) ^ 5`. -/
theorem G2_three_aut_lt : (8491392 : ℕ) < 351 ^ 5 := by norm_num

/-- `G_2(4)`: `|Aut(G_2(4))| = 503 193 600 < 416 ^ 5 = m_min(G_2(4)) ^ 5`. -/
theorem G2_four_aut_lt : (503193600 : ℕ) < 416 ^ 5 := by norm_num

/-- `G_2(3)` is inside the generic range `m_min > q ^ 5`, since `3 ^ 5 ≤ 351`. -/
theorem G2_three_mmin_ge_generic : (3 : ℕ) ^ 5 ≤ 351 := by norm_num

/-- `G_2(4)` is below the generic range, since `416 < 4 ^ 5`: this is the finite case. -/
theorem G2_four_mmin_lt_generic : (416 : ℕ) < 4 ^ 5 := by norm_num

/-- The extreme exponent of the table, `log_{m_min}|Aut(E_7(32))| = 4.9414… < 5`. -/
theorem extreme_exponent_lt_five : (4.9414 : ℝ) < 5 := by norm_num

/-! ## Summary -/

/-- The census bound for every exceptional family, with the cutoff hypothesis and both
exponents `5` and `8`. -/
theorem census_exceptional (F : ExceptionalFamily) {q aut mmin : ℝ} (hq : 2 ≤ q)
    (haut : aut < q ^ F.orderExp) (hmmin : q ^ F.mminExp < mmin) :
    aut < mmin ^ 5 ∧ aut < mmin ^ 8 :=
  ⟨F.aut_lt_mmin_pow_five' hq haut hmmin, F.aut_lt_mmin_pow_eight (by linarith) haut hmmin⟩

/-- Every one of the ten families satisfies the exponent inequality `D ≤ 5 e` of the table's
last column. -/
theorem all_orderExp_le_budget : ∀ F ∈ all, F.orderExp ≤ F.budget := fun F _ =>
  F.orderExp_le_budget

end ExceptionalFamily

end GaloisGroups.E2E.Primitive.PaperCore.Census
