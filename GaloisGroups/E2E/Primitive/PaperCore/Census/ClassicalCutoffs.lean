import Mathlib.Tactic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Classical cutoffs of the order--degree census

This file formalizes the numerical content of `sec_reduction.tex` around
`lem:rd-small-types`, `tab:rd-classical` (including the `PΩ₈⁺(q)` triality and
`PSp₄(q)` rows) and the parameter inequalities of `prop:rd-affine`.

The group-theoretic inputs of the paper -- orders of the classical groups,
lower bounds for minimal degrees and Kohl's bound for outer automorphism
groups -- enter as explicit hypotheses.  What is proved here is the arithmetic
that turns those inputs into the inequalities `|Aut(T)| < m_min(T)^8`,
`|G| < n^3` and `|H_1| > m^8`.

## Contents

* `lem:rd-small-types`: `|G| ≤ 2|T|²|Out(T)|`, `|Out(T)| < 2 log₂ |T|` and
  `|T| ≥ 60` give `|G| < |T|³`.
* `tab:rd-classical`: the margins `8e - D` of every row.
* The transfer `c f q^D` bound with `c f < q^{8e-D}` gives `|Aut(T)| < m_min^8`.
* `PΩ₈⁺(q)` triality (`D = 28`, `e = 6`, margin `20`) and `PSp₄(q)`.
* `prop:rd-affine`: the product-action order bound and the step from
  `|G| > n^9` to `|H_1| > m^8`.
-/

namespace GaloisGroups.E2E.Primitive.PaperCore.Census

namespace ClassicalCutoffs

/-! ## 1. Small O'Nan--Scott types (`lem:rd-small-types`) -/

/-- For `k ≥ 5` one has `4 (k + 1) < 2 ^ k`.  This is the numerical form of
the estimate `4 log₂ |T| < |T|` used for `|T| ≥ 60`. -/
theorem four_mul_succ_lt_two_pow {k : ℕ} (hk : 5 ≤ k) : 4 * (k + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
      have hpow : 4 ≤ 2 ^ k := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]
      omega

/-- With `k = log₂ t` and `t ≥ 60`: `4 (k + 1) < t`. -/
theorem four_mul_succ_log_lt {t : ℕ} (ht : 60 ≤ t) : 4 * (Nat.log 2 t + 1) < t := by
  have ht0 : t ≠ 0 := by omega
  have hk : 5 ≤ Nat.log 2 t := by
    rw [Nat.le_log_iff_pow_le (by norm_num) ht0]
    have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
    rw [h32]
    omega
  exact lt_of_lt_of_le (four_mul_succ_lt_two_pow hk) (Nat.pow_log_le_self 2 ht0)

/-- Kohl's bound `|Out(T)| < 2 log₂ |T|` combined with `|T| ≥ 60` gives
`2 |Out(T)| < |T|`. -/
theorem two_mul_out_lt_card {t out : ℕ} (ht : 60 ≤ t)
    (hout : out < 2 * Nat.log 2 t) : 2 * out < t := by
  have h4 : 4 * (Nat.log 2 t + 1) < t := four_mul_succ_log_lt ht
  omega

/-- `lem:rd-small-types`: if `n = |T|`, `|G| ≤ 2 n² |Out(T)|` and
`2 |Out(T)| < n`, then `|G| < n³`. -/
theorem small_types_order_bound {n out G : ℕ} (hn : 0 < n)
    (hG : G ≤ 2 * n ^ 2 * out) (hout : 2 * out < n) : G < n ^ 3 := by
  calc G ≤ 2 * n ^ 2 * out := hG
    _ = n ^ 2 * (2 * out) := by ring
    _ < n ^ 2 * n := Nat.mul_lt_mul_of_pos_left hout (pow_pos hn 2)
    _ = n ^ 3 := by ring

/-- `lem:rd-small-types` with the outer automorphism bound discharged from
`|T| ≥ 60` instead of assumed. -/
theorem small_types_order_bound' {T out G : ℕ} (hT : 60 ≤ T)
    (hG : G ≤ 2 * T ^ 2 * out) (hout : out < 2 * Nat.log 2 T) : G < T ^ 3 :=
  small_types_order_bound (by omega) hG (two_mul_out_lt_card hT hout)

/-! ## 2. Margins of `tab:rd-classical`

For a row `|Aut(T)| < c f q^D` and `m_min(T) > q^e` the relevant margin is
`8 e - D`: it is the exponent left after `q^D` is paid for out of `q^{8e}`. -/

/-- The margin `8 e - D` of a row of `tab:rd-classical`. -/
def margin (D e : ℕ) : ℕ := 8 * e - D

theorem margin_PSL2 : margin 3 1 = 5 := by decide

theorem margin_PSL (d : ℕ) (h3 : 3 ≤ d) (h6 : d ≤ 6) :
    5 ≤ margin (d ^ 2 - 1) (d - 1) := by
  interval_cases d <;> decide

theorem margin_PSU (d : ℕ) (h3 : 3 ≤ d) (h14 : d ≤ 14) :
    5 ≤ margin (d ^ 2 - 1) (2 * d - 3) := by
  interval_cases d <;> decide

theorem margin_PSU4 : margin 15 4 = 17 := by decide

theorem margin_PSp (k : ℕ) (h2 : 2 ≤ k) (h6 : k ≤ 6) :
    10 ≤ margin (2 * k ^ 2 + k) (2 * k - 1) := by
  interval_cases k <;> decide

theorem margin_PSp_two (k : ℕ) (h3 : 3 ≤ k) (h6 : k ≤ 6) :
    2 ≤ margin (2 * k ^ 2 + k) (2 * k - 2) := by
  interval_cases k <;> decide

theorem margin_POmega_odd (k : ℕ) (h3 : 3 ≤ k) (h6 : k ≤ 6) :
    10 ≤ margin (2 * k ^ 2 + k) (2 * k - 1) := by
  interval_cases k <;> decide

theorem margin_POmega_even (k : ℕ) (h5 : 5 ≤ k) (h7 : k ≤ 7) :
    5 ≤ margin (2 * k ^ 2 - k) (2 * k - 2) := by
  interval_cases k <;> decide

/-- `PΩ₈⁺(q)`: `D = 28`, `e = 6`, margin `20`. -/
theorem margin_PSOmega8 : margin 28 6 = 20 := by decide

/-- `PSp₄(q)`: `D = 10`, `e = 3`, margin `14`. -/
theorem margin_PSp4 : margin 10 3 = 14 := by decide

/-! ## 3. From `c f q^D` to `|Aut(T)| < m_min^8` -/

/-- If `q ≥ 2` and `5 ≤ 8 e - D` then `q^5 ≤ q^{8e-D}`. -/
theorem pow_five_le_pow_margin {q : ℝ} (hq : 2 ≤ q) {D e : ℕ}
    (hm : 5 ≤ 8 * e - D) : q ^ 5 ≤ q ^ (8 * e - D) :=
  pow_le_pow_right₀ (by linarith) hm

/-- The transfer of `tab:rd-classical`: from `|Aut| < c f q^D`,
`c f < q^M` with `M ≤ 8 e - D`, and `q^e < m_min` conclude `|Aut| < m_min^8`. -/
theorem cutoff {q c f mmin Aut : ℝ} {D e M : ℕ}
    (hq : 2 ≤ q) (_hc : 0 < c) (_hf : 0 < f)
    (hcf : c * f < q ^ M) (hM0 : 0 < M) (hM : M ≤ 8 * e - D)
    (hAut : Aut < c * f * q ^ D) (hmmin : q ^ e < mmin) :
    Aut < mmin ^ 8 := by
  have hq0 : 0 < q := by linarith
  have hD : D ≤ 8 * e := by omega
  have hcf' : c * f < q ^ (8 * e - D) :=
    lt_of_lt_of_le hcf (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ q) hM)
  have hstep : c * f * q ^ D < q ^ (8 * e - D) * q ^ D :=
    mul_lt_mul_of_pos_right hcf' (pow_pos hq0 D)
  have hexp : q ^ (8 * e - D) * q ^ D = q ^ (8 * e) := by
    rw [← pow_add, Nat.sub_add_cancel hD]
  have hsq : q ^ (8 * e) = (q ^ e) ^ 8 := by
    rw [show 8 * e = e * 8 by omega, pow_mul]
  have hfin : (q ^ e) ^ 8 < mmin ^ 8 :=
    pow_lt_pow_left₀ hmmin (pow_nonneg (le_of_lt hq0) e) (by norm_num)
  calc Aut < c * f * q ^ D := hAut
    _ < q ^ (8 * e - D) * q ^ D := hstep
    _ = q ^ (8 * e) := hexp
    _ = (q ^ e) ^ 8 := hsq
    _ < mmin ^ 8 := hfin

/-- `c f < q^5` for `c ≤ 3.3`, `q ≥ 2` and `f < q`.  The hypothesis `f < q`
is the trivial consequence `f = log_p q ≤ q` of `q = p^f`. -/
theorem coeff_mul_f_lt_pow_five {q f c : ℝ} (hq : 2 ≤ q) (hf : 0 < f)
    (hfq : f < q) (hc : c ≤ 3.3) : c * f < q ^ 5 := by
  have hq0 : 0 < q := by linarith
  have hcf : c * f ≤ 3.3 * f := mul_le_mul_of_nonneg_right hc (le_of_lt hf)
  have hfq' : 3.3 * f < 3.3 * q := by nlinarith
  have hq4 : (16 : ℝ) ≤ q ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq 4
    norm_num at h
    exact h
  have hq5 : 3.3 * q < q ^ 5 := by nlinarith
  linarith

/-- A row of `tab:rd-classical` with coefficient `c ≤ 3.3`. -/
theorem table_classical_cutoff {q f c mmin Aut : ℝ} {D e : ℕ}
    (hq : 2 ≤ q) (hc0 : 0 < c) (hc : c ≤ 3.3) (hf : 0 < f) (hfq : f < q)
    (hAut : Aut < c * f * q ^ D) (hm : 5 ≤ 8 * e - D) (hmmin : q ^ e < mmin) :
    Aut < mmin ^ 8 :=
  cutoff hq hc0 hf (coeff_mul_f_lt_pow_five hq hf hfq hc) (by norm_num) hm hAut hmmin

/-! ### The rows of `tab:rd-classical`, instantiated -/

theorem PSL2_cutoff {q f mmin Aut : ℝ} (hq : 4 ≤ q) (hf : 0 < f) (hfq : f < q)
    (hAut : Aut < f * q ^ 3) (hmmin : q ^ 1 < mmin) : Aut < mmin ^ 8 :=
  table_classical_cutoff (by linarith) one_pos (by norm_num) hf hfq
    (by simpa using hAut) (by have h := margin_PSL2; omega) hmmin

theorem PSL_cutoff {q f mmin Aut : ℝ} {d : ℕ} (hq : 2 ≤ q) (hf : 0 < f) (hfq : f < q)
    (hd : 3 ≤ d) (hd6 : d ≤ 6)
    (hAut : Aut < 2 * f * q ^ (d ^ 2 - 1)) (hmmin : q ^ (d - 1) < mmin) :
    Aut < mmin ^ 8 :=
  table_classical_cutoff hq (by norm_num) (by norm_num) hf hfq hAut
    (margin_PSL d hd hd6) hmmin

theorem PSU_cutoff {q f mmin Aut : ℝ} {d : ℕ} (hq : 2 ≤ q) (hf : 0 < f) (hfq : f < q)
    (hd : 3 ≤ d) (hd14 : d ≤ 14)
    (hAut : Aut < 3.3 * f * q ^ (d ^ 2 - 1)) (hmmin : q ^ (2 * d - 3) < mmin) :
    Aut < mmin ^ 8 :=
  table_classical_cutoff hq (by norm_num) (by norm_num) hf hfq hAut
    (margin_PSU d hd hd14) hmmin

theorem PSU4_cutoff {q f mmin Aut : ℝ} (hq : 2 ≤ q) (hf : 0 < f) (hfq : f < q)
    (hAut : Aut < 3.3 * f * q ^ 15) (hmmin : q ^ 4 < mmin) : Aut < mmin ^ 8 :=
  table_classical_cutoff hq (by norm_num) (by norm_num) hf hfq hAut
    (by have h := margin_PSU4; omega) hmmin

theorem PSp_cutoff {q f mmin Aut : ℝ} {k : ℕ} (hq : 3 ≤ q) (hf : 0 < f) (hfq : f < q)
    (hk : 2 ≤ k) (hk6 : k ≤ 6)
    (hAut : Aut < 2 * f * q ^ (2 * k ^ 2 + k)) (hmmin : q ^ (2 * k - 1) < mmin) :
    Aut < mmin ^ 8 :=
  table_classical_cutoff (by linarith) (by norm_num) (by norm_num) hf hfq hAut
    (by have h := margin_PSp k hk hk6; simp only [margin] at h; omega) hmmin

theorem PSp_two_cutoff {q f mmin Aut : ℝ} {k : ℕ} (hq : 2 ≤ q) (hf : 0 < f) (hfq : f < q)
    (hk : 3 ≤ k) (hk6 : k ≤ 6)
    (hAut : Aut < f * q ^ (2 * k ^ 2 + k)) (hmmin : q ^ (2 * k - 2) < mmin) :
    Aut < mmin ^ 8 := by
  have hcf : (1 : ℝ) * f < q ^ 2 := by
    have h1 : (1 : ℝ) * f < q ^ 1 := by simpa using hfq
    exact lt_of_lt_of_le h1 (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ q) (by norm_num : 1 ≤ 2))
  exact cutoff hq one_pos hf hcf (by norm_num) (margin_PSp_two k hk hk6) (by simpa using hAut) hmmin

theorem POmega_odd_cutoff {q f mmin Aut : ℝ} {k : ℕ} (hq : 2 ≤ q) (hf : 0 < f) (hfq : f < q)
    (hk : 3 ≤ k) (hk6 : k ≤ 6)
    (hAut : Aut < f * q ^ (2 * k ^ 2 + k)) (hmmin : q ^ (2 * k - 1) < mmin) :
    Aut < mmin ^ 8 :=
  table_classical_cutoff hq one_pos (by norm_num) hf hfq (by simpa using hAut)
    (by have h := margin_POmega_odd k hk hk6; simp only [margin] at h; omega) hmmin

theorem POmega_even_cutoff {q f mmin Aut : ℝ} {k : ℕ} (hq : 2 ≤ q) (hf : 0 < f) (hfq : f < q)
    (hk : 5 ≤ k) (hk7 : k ≤ 7)
    (hAut : Aut < 2.2 * f * q ^ (2 * k ^ 2 - k)) (hmmin : q ^ (2 * k - 2) < mmin) :
    Aut < mmin ^ 8 :=
  table_classical_cutoff hq (by norm_num) (by norm_num) hf hfq hAut
    (margin_POmega_even k hk hk7) hmmin

/-! ### `PΩ₈⁺(q)` with triality -/

/-- Triality row `D = 28`, `e = 6`: `6 f < q²` gives `|Aut| < q^30 < m_min^8`. -/
theorem triality_cutoff {q f mmin Aut : ℝ} (hq : 4 ≤ q) (_hf : 0 < f)
    (h6f : 6 * f < q ^ 2)
    (hAut : Aut < 6.6 * f * q ^ 28) (hmmin : q ^ 6 < mmin) : Aut < mmin ^ 8 := by
  have hq0 : 0 < q := by linarith
  have hq18 : (1.1 : ℝ) ≤ q ^ 18 := by
    have h : (1.1 : ℝ) ≤ 4 ^ 18 := by norm_num
    exact le_trans h (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hq 18)
  have hq2' : (1.1 : ℝ) * q ^ 2 ≤ q ^ 20 := by
    calc (1.1 : ℝ) * q ^ 2 ≤ q ^ 18 * q ^ 2 := by gcongr
      _ = q ^ 20 := by ring
  have h66 : 6.6 * f < q ^ 20 := by
    have h : 6.6 * f < 1.1 * q ^ 2 := by nlinarith
    linarith
  have hstep : 6.6 * f * q ^ 28 < q ^ 20 * q ^ 28 :=
    mul_lt_mul_of_pos_right h66 (pow_pos hq0 28)
  have hexp : q ^ 20 * q ^ 28 = q ^ 48 := by rw [← pow_add]
  have hsq : q ^ 48 = (q ^ 6) ^ 8 := by
    rw [show (48 : ℕ) = 6 * 8 by norm_num, pow_mul]
  have hfin : (q ^ 6) ^ 8 < mmin ^ 8 :=
    pow_lt_pow_left₀ hmmin (pow_nonneg (le_of_lt hq0) 6) (by norm_num)
  calc Aut < 6.6 * f * q ^ 28 := hAut
    _ < q ^ 20 * q ^ 28 := hstep
    _ = q ^ 48 := hexp
    _ = (q ^ 6) ^ 8 := hsq
    _ < mmin ^ 8 := hfin

/-! ### Finite cutoffs

The values at `q = 2, 3` for `PΩ₈⁺` and at `q = 3` for `PSp₄`, and the seven
groups whose minimal degree is below the tabulated `q^e`. -/

theorem triality_q_two : (1045094400 : ℕ) < 120 ^ 5 := by norm_num

theorem triality_q_three : (118852315545600 : ℕ) < 1080 ^ 5 := by norm_num

theorem psp4_q_three : (51840 : ℕ) < 27 ^ 4 := by norm_num

theorem triality_q_two_eight : (1045094400 : ℕ) < 120 ^ 8 := by norm_num

theorem triality_q_three_eight : (118852315545600 : ℕ) < 1080 ^ 8 := by norm_num

theorem psp4_q_three_eight : (51840 : ℕ) < 27 ^ 8 := by norm_num

/-- The seven groups with `m_min ≤ q^e`: `(m_min, |Aut(T)|)` is one of
`(5,120)`, `(7,336)`, `(6,1440)`, `(11,1320)`, `(8,40320)`, `(50,756000)`,
`(27,51840)`, and `|Aut(T)| < m_min^8` holds for each. -/
theorem seven_small_classical_pairs :
    (120 : ℕ) < 5 ^ 8 ∧ (336 : ℕ) < 7 ^ 8 ∧ (1440 : ℕ) < 6 ^ 8 ∧
    (1320 : ℕ) < 11 ^ 8 ∧ (40320 : ℕ) < 8 ^ 8 ∧ (756000 : ℕ) < 50 ^ 8 ∧
    (51840 : ℕ) < 27 ^ 8 := by
  norm_num

/-! ## 4. Parameter inequalities of `prop:rd-affine` -/

/-- Product-action order bound `eq:rd-prod-order`: `|G| ≤ |H_1|^l l!`. -/
theorem product_action_order {H G : ℝ} {l : ℕ}
    (hG : G ≤ H ^ l * (l.factorial : ℝ)) : G ≤ H ^ l * (l.factorial : ℝ) := hG

/-- If the component satisfies `|H_1| ≤ m^8` then the product group satisfies
`|G| ≤ n^8 l!` with `n = m^l`. -/
theorem product_action_order_le {H G m : ℝ} {l : ℕ} (hH0 : 0 ≤ H)
    (hH : H ≤ m ^ 8) (hG : G ≤ H ^ l * (l.factorial : ℝ)) :
    G ≤ (m ^ l) ^ 8 * (l.factorial : ℝ) := by
  calc G ≤ H ^ l * (l.factorial : ℝ) := hG
    _ ≤ (m ^ 8) ^ l * (l.factorial : ℝ) := by gcongr
    _ = (m ^ l) ^ 8 * (l.factorial : ℝ) := by
      have h1 : (m ^ 8) ^ l = m ^ (8 * l) := (pow_mul m 8 l).symm
      have h2 : (m ^ l) ^ 8 = m ^ (l * 8) := (pow_mul m l 8).symm
      rw [h1, h2, show 8 * l = l * 8 by omega]

/-- `prop:rd-affine`, parameter step: if `|G| > n^9 = m^{9l}`, `|G| ≤ |H_1|^l l!`
and `l ≤ m ≥ 2`, then `|H_1| > m^8`.  This is the hypothesis under which the
proposition lists the classes (A)--(C). -/
theorem component_order_gt_eight {G H m : ℝ} {l : ℕ}
    (hm : 2 ≤ m) (hl : 0 < l) (hlm : (l : ℝ) ≤ m) (hH : 0 < H)
    (hG : G ≤ H ^ l * (l.factorial : ℝ)) (hG9 : m ^ (9 * l) < G) :
    m ^ 8 < H := by
  have hm0 : 0 < m := by linarith
  have hfac : (l.factorial : ℝ) ≤ (l : ℝ) ^ l := by
    exact_mod_cast Nat.factorial_le_pow l
  have h1 : m ^ (9 * l) < H ^ l * (l : ℝ) ^ l := by
    have h := lt_of_lt_of_le hG9 hG
    exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hfac (pow_nonneg (le_of_lt hH) l))
  have h2 : m ^ (9 * l) = (m ^ 9) ^ l := pow_mul m 9 l
  have h3 : H ^ l * (l : ℝ) ^ l = (H * l) ^ l := (mul_pow H (l : ℝ) l).symm
  have hl0 : l ≠ 0 := by omega
  have hpow : (m ^ 9) ^ l < (H * l) ^ l := by
    rwa [h2, h3] at h1
  have h4 : m ^ 9 < H * l := by
    by_contra hnot
    have hle : H * l ≤ m ^ 9 := le_of_not_gt hnot
    have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ H * l) hle l
    linarith [hpow]
  have h5 : H * l ≤ H * m := mul_le_mul_of_nonneg_left hlm (le_of_lt hH)
  have h7 : m ^ 8 * m < H * m := by
    calc m ^ 8 * m = m ^ 9 := by ring
      _ < H * m := lt_of_lt_of_le h4 h5
  have h8 : m ^ 8 < H := by
    by_contra hnot
    have hle : H ≤ m ^ 8 := le_of_not_gt hnot
    have : H * m ≤ m ^ 8 * m := mul_le_mul_of_nonneg_right hle (le_of_lt hm0)
    linarith
  exact h8

end ClassicalCutoffs

end GaloisGroups.E2E.Primitive.PaperCore.Census
