import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.NormAlt
import GaloisGroups.E2E.Primitive.Spec

set_option autoImplicit false

/-!
# `F3.alt` Algebraic Certification (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVAlg`)

Computable parameter guard `acvParamsOk`, arithmetic bounds, imprimitive index obstruction
(`imprimitive_small_exp_contra` and `card_dvd_wreath_of_not_preprimitive`), and the unified
group-theoretic certification theorem `certify_Ac_and_V` proving `A_c × 1 ≤ G₀` and `V ≤ G` for
all primes `p ≥ 2` and all `b ≥ 1`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction Finset BigOperators
open scoped Pointwise
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable parameter guard -/

/-- Computable parameter check certifying `p + 3 < c`, `p ^ b < c`, `p ^ (b^2) < c!/2`,
`2 * p ^ (b^2) < p ^ (altDim p c * b)`, and `4 ^ c ≤ 16 * n^2`. -/
def acvParamsOk (p c b : ℕ) : Bool :=
  (decide (b = 1) && decide (p + 3 < c)) ||
  (decide (2 ≤ b) && decide (2 * b < altDim p c) && decide (p ^ (2 * b) < c))

section CertAcVAlgComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.acvParamsOk
end CertAcVAlgComputable

/-! ### Section 2: Arithmetic bounds and imprimitive index obstruction -/

noncomputable section CertAcVAlgProofs

lemma four_mul_lt_two_pow_two_mul : ∀ b : ℕ, 2 ≤ b → 4 * b < 2 ^ (2 * b)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | b + 3, _ => by
    have ih := four_mul_lt_two_pow_two_mul (b + 2) (by omega)
    have hpow : 2 ^ (2 * (b + 3)) = 4 * 2 ^ (2 * (b + 2)) := by
      rw [show 2 * (b + 3) = 2 * (b + 2) + 2 by omega, pow_add]; ring
    omega

lemma acvParamsOk_bounds {p c b n : ℕ} (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : n = p ^ (altDim p c * b)) (hok : acvParamsOk p c b = true) :
    p + 3 < c ∧ p ^ b < c ∧ p ^ (b ^ 2) < Nat.factorial c / 2 ∧
      2 * p ^ (b ^ 2) < n ∧ 4 ^ c ≤ 16 * n ^ 2 ∧ c ≤ n := by
  have ha_ge : c - 2 ≤ altDim p c := by unfold altDim; split_ifs <;> omega
  have h2c_le : 2 ^ (c - 2) ≤ n := by
    rw [hn]
    calc 2 ^ (c - 2) ≤ 2 ^ (altDim p c * b) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ ≤ p ^ (altDim p c * b) := Nat.pow_le_pow_left hp _
  have h4c : 4 ^ c ≤ 16 * n ^ 2 := by
    have h4 : 4 ^ c = 16 * (2 ^ (c - 2)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, show (16 : ℕ) = 2 ^ 4 by rfl,
        ← pow_add]
      congr 1; omega
    rw [h4]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h2c_le 2)
  have hcn : c ≤ n := by
    have hlin : ∀ k : ℕ, 10 ≤ k → k ≤ 2 ^ (k - 2) := fun k hk => by
      induction k with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (by omega : 10 ≤ m + 1) with heq | hlt
        · have hm : m = 9 := by omega
          subst hm; decide
        · have := ih (by omega)
          rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]; omega
    exact (hlin c hc).trans h2c_le
  have hfac_ge_c : c < Nat.factorial c / 2 := by
    have h3 : 3 ≤ c - 1 := by omega
    have hfac3 : 6 ≤ Nat.factorial (c - 1) :=
      Nat.le_trans (by decide : 6 ≤ Nat.factorial 3) (Nat.factorial_le h3)
    have hfc : Nat.factorial c = c * Nat.factorial (c - 1) := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega]
      rw [Nat.factorial_succ]; congr 1; omega
    have : 2 * c + 2 ≤ Nat.factorial c := by rw [hfc]; nlinarith
    omega
  simp only [acvParamsOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨rfl, hpc⟩ | ⟨⟨hb2, h2ba⟩, hp2b⟩
  · refine ⟨hpc, by simpa using lt_trans (by omega : p < p + 3) hpc, ?_, ?_, h4c, hcn⟩
    · simp only [one_pow, pow_one]; omega
    · simp only [one_pow, pow_one]
      have h2p : 2 * p < 2 * c := by omega
      have h2c_lt : 2 * c < 2 ^ (c - 2) := by
        have hlin : ∀ k : ℕ, 10 ≤ k → 2 * k < 2 ^ (k - 2) := fun k hk => by
          induction k with
          | zero => omega
          | succ m ih =>
            rcases eq_or_lt_of_le (by omega : 10 ≤ m + 1) with heq | hlt
            · have hm : m = 9 := by omega
              subst hm; decide
            · have := ih (by omega)
              rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]; omega
        exact hlin c hc
      omega
  · have h4b_lt : 4 * b < c :=
      lt_of_lt_of_le (four_mul_lt_two_pow_two_mul b hb2)
        ((Nat.pow_le_pow_left hp _).trans hp2b.le)
    have hpc : p + 3 < c := by
      have hp4 : p + 3 < p ^ 4 := by
        have h1 : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp 3
        have h2 : p ^ 4 = p * p ^ 3 := by ring
        nlinarith
      exact lt_of_lt_of_le hp4 ((Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 2 * b)).trans hp2b.le)
    have hpb : p ^ b < c :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : b ≤ 2 * b)) hp2b
    have h2pb2 : 2 * p ^ (b ^ 2) < n := by
      rw [hn]
      have hexp : b ^ 2 + 1 < altDim p c * b := by nlinarith
      calc 2 * p ^ (b ^ 2) ≤ p * p ^ (b ^ 2) := Nat.mul_le_mul_right _ hp
        _ = p ^ (b ^ 2 + 1) := (pow_succ' p (b ^ 2)).symm
        _ < p ^ (altDim p c * b) := Nat.pow_lt_pow_right (by omega) hexp
    have hpb2_fac : p ^ (b ^ 2) < Nat.factorial c / 2 := by
      have h1 : p ^ (b ^ 2) < c ^ b :=
        lt_of_le_of_lt (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by nlinarith))
          (Nat.pow_lt_pow_left hp2b (by omega))
      have h2 : c ^ b ≤ (c / 2) ^ (2 * b) := by
        rw [pow_mul]
        have hc2 : 5 ≤ c / 2 := by omega
        have hdiv : c ≤ 2 * (c / 2) + 1 := by omega
        exact Nat.pow_le_pow_left (by nlinarith : c ≤ (c / 2) ^ 2) b
      have h3 : 2 * (c / 2) ^ (2 * b) ≤ Nat.factorial c := by
        have hstep : ∀ k : ℕ, k ≤ 2 * b →
            Nat.factorial (c - 2 * b) * (c / 2) ^ k ≤ Nat.factorial (c - 2 * b + k) := fun k hk => by
          induction k with
          | zero => simp
          | succ m ih =>
            have ihm := ih (by omega)
            rw [show c - 2 * b + (m + 1) = (c - 2 * b + m) + 1 by omega, Nat.factorial_succ,
              pow_succ, ← mul_assoc]
            calc Nat.factorial (c - 2 * b) * (c / 2) ^ m * (c / 2)
                ≤ Nat.factorial (c - 2 * b + m) * (c / 2) := Nat.mul_le_mul_right _ ihm
              _ ≤ (c - 2 * b + m + 1) * Nat.factorial (c - 2 * b + m) := by
                  rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        have h2b := hstep (2 * b) le_rfl
        rw [show c - 2 * b + 2 * b = c by omega] at h2b
        have h2f : 2 ≤ Nat.factorial (c - 2 * b) :=
          Nat.le_trans (by decide : 2 ≤ Nat.factorial 2) (Nat.factorial_le (by omega))
        exact (Nat.mul_le_mul_right _ h2f).trans h2b
      omega
    exact ⟨hpc, hpb, hpb2_fac, h2pb2, h4c, hcn⟩

/-- Elementary factorial-index bound for the imprimitive case with small exponent `e ≤ 2`. -/
lemma imprimitive_small_exp_contra {p e c k d : ℕ} (hp : 2 ≤ p) (hc : 10 ≤ c) (hpc : p + 3 < c)
    (he : e ≤ 2) (hk : 2 ≤ k) (hd : 2 ≤ d) (hkd : k * d = c)
    (hdiv_fac : Nat.factorial c ∣ (Nat.factorial k ^ d * Nat.factorial d) * (2 * p ^ e)) :
    False := by
  have hp_pos : 0 < p := by omega
  have hle_tot : Nat.factorial c ≤ (Nat.factorial k ^ d * Nat.factorial d) * (2 * p ^ e) :=
    Nat.le_of_dvd (by positivity) hdiv_fac
  have h2pe : 2 * p ^ e ≤ 2 * (c - 4) ^ 2 := by
    have hp_le : p ≤ c - 4 := by omega
    have hc4 : 6 ≤ c - 4 := by omega
    have hpe : p ^ e ≤ (c - 4) ^ 2 := by
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl
      · simp; nlinarith
      · simp; nlinarith
      · exact Nat.pow_le_pow_left hp_le 2
    omega
  have hstrict : (Nat.factorial k ^ d * Nat.factorial d) * (2 * (c - 4) ^ 2) < Nat.factorial c := by
    have hchoose_mul : ∀ a b : ℕ,
        Nat.factorial a * Nat.factorial b * Nat.choose (a + b) a = Nat.factorial (a + b) := fun a b => by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at h; linarith
    have hstep_fac : ∀ r : ℕ, 1 ≤ r →
        Nat.factorial (r * k) =
          r * Nat.factorial k * Nat.factorial ((r - 1) * k) * Nat.choose (r * k - 1) (k - 1) := by
      intro r hr
      have hrk : 1 ≤ r * k := Nat.mul_pos hr (by omega)
      have h1 : Nat.factorial (r * k) = r * k * Nat.factorial (r * k - 1) := by
        conv_lhs => rw [show r * k = (r * k - 1) + 1 by omega]
        rw [Nat.factorial_succ]; congr 1; omega
      have h2 : r * k - 1 = (k - 1) + (r - 1) * k := by
        have : r * k = k + (r - 1) * k := by
          conv_lhs => rw [show r = 1 + (r - 1) by omega]
          rw [add_mul, one_mul]
        omega
      have h3 := hchoose_mul (k - 1) ((r - 1) * k)
      rw [← h2] at h3
      have hk_fac : Nat.factorial k = k * Nat.factorial (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Nat.factorial_succ]; congr 1; omega
      rw [h1, ← h3, hk_fac]; ring
    have hprod_id : ∀ t : ℕ, 1 ≤ t →
        Nat.factorial (t * k) =
          Nat.factorial k ^ t * Nat.factorial t *
            ∏ r ∈ Finset.Ico 1 t, Nat.choose ((r + 1) * k - 1) (k - 1) := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (by omega : 1 ≤ m + 1) with heq | hlt
        · have hm : m = 0 := by omega
          subst hm; simp
        · have hm1 : 1 ≤ m := by omega
          rw [hstep_fac (m + 1) (by omega), show m + 1 - 1 = m by omega, ih hm1,
            Finset.prod_Ico_succ_top hm1, pow_succ, Nat.factorial_succ]; ring
    have hkd' : d * k = c := by rw [mul_comm, hkd]
    conv_rhs => rw [← hkd', hprod_id d (by omega)]
    have hlt_prod : 2 * (c - 4) ^ 2 < ∏ r ∈ Finset.Ico 1 d, Nat.choose ((r + 1) * k - 1) (k - 1) := by
      by_cases hd2 : d = 2
      · subst hd2
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ 1), Finset.Ico_self, Finset.prod_empty, one_mul]
        have hk5 : 5 ≤ k := by omega
        have hbin : ∀ m : ℕ, 5 ≤ m → 2 * (2 * m - 4) ^ 2 < Nat.choose (2 * m - 1) (m - 1) := by
          intro m hm
          induction m with
          | zero => omega
          | succ j ih =>
            rcases eq_or_lt_of_le (by omega : 5 ≤ j + 1) with heq | hlt
            · have hj : j = 4 := by omega
              subst hj; decide
            · have hj5 : 5 ≤ j := by omega
              have ihj := ih hj5
              have hstep : 3 * Nat.choose (2 * j - 1) (j - 1) ≤ Nat.choose (2 * (j + 1) - 1) j := by
                have h1 : Nat.choose (2 * j + 1) j = Nat.choose (2 * j) (j - 1) + Nat.choose (2 * j) j := by
                  rw [show j = (j - 1) + 1 by omega, Nat.choose_succ_succ]; congr 1
                have h2 : Nat.choose (2 * j) j = Nat.choose (2 * j - 1) (j - 1) + Nat.choose (2 * j - 1) j := by
                  have h := Nat.choose_succ_succ (2 * j - 1) (j - 1)
                  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,
                    show (2 * j - 1) + 1 = 2 * j by omega, show (j - 1) + 1 = j by omega] at h
                  exact h
                have hsym : Nat.choose (2 * j - 1) j = Nat.choose (2 * j - 1) (j - 1) := by
                  rw [← Nat.choose_symm (by omega : j ≤ 2 * j - 1)]; congr 1; omega
                have h3 : Nat.choose (2 * j - 1) (j - 1) ≤ Nat.choose (2 * j) (j - 1) :=
                  Nat.choose_le_choose _ (by omega)
                rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, h1, h2, hsym]; omega
              have hquad : 2 * (2 * (j + 1) - 4) ^ 2 ≤ 3 * (2 * (2 * j - 4) ^ 2) := by
                have hsub1 : 2 * (j + 1) - 4 = (2 * j - 4) + 2 := by omega
                rw [hsub1]
                have h6 : 6 ≤ 2 * j - 4 := by omega
                nlinarith
              rw [show j + 1 - 1 = j by omega]
              omega
        have := hbin k hk5
        rw [show c = 2 * k by omega]; exact this
      · have hd3 : 3 ≤ d := by omega
        by_cases hk2 : k = 2
        · subst hk2
          have hd5 : 5 ≤ d := by omega
          have hodd : ∀ t : ℕ, 5 ≤ t → 2 * (2 * t - 4) ^ 2 < ∏ r ∈ Finset.Ico 1 t, (2 * r + 1) := by
            intro t ht
            induction t with
            | zero => omega
            | succ j ih =>
              rcases eq_or_lt_of_le (by omega : 5 ≤ j + 1) with heq | hlt
              · have hj : j = 4 := by omega
                subst hj; decide
              · have hj5 : 5 ≤ j := by omega
                have ihj := ih hj5
                rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ j)]
                have hmul : 2 * (2 * (j + 1) - 4) ^ 2 ≤ 3 * (2 * (2 * j - 4) ^ 2) := by
                  rw [show 2 * (j + 1) - 4 = (2 * j - 4) + 2 by omega]
                  have h6 : 6 ≤ 2 * j - 4 := by omega
                  nlinarith
                have h3j : 3 ≤ 2 * j + 1 := by omega
                nlinarith
          have hprod_eq : ∏ r ∈ Finset.Ico 1 d, Nat.choose ((r + 1) * 2 - 1) (2 - 1) =
              ∏ r ∈ Finset.Ico 1 d, (2 * r + 1) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            rw [show (r + 1) * 2 - 1 = 2 * r + 1 by omega, show 2 - 1 = 1 by rfl, Nat.choose_one_right]
          rw [hprod_eq, show c = 2 * d by omega]
          exact hodd d hd5
        · have hk3 : 3 ≤ k := by omega
          have hmem1 : d - 1 ∈ Finset.Ico 1 d := Finset.mem_Ico.2 ⟨by omega, by omega⟩
          have hmem2 : d - 2 ∈ Finset.Ico 1 d := Finset.mem_Ico.2 ⟨by omega, by omega⟩
          have hne12 : d - 1 ≠ d - 2 := by omega
          have hsub : ({d - 2, d - 1} : Finset ℕ) ⊆ Finset.Ico 1 d := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hpos : ∀ r ∈ Finset.Ico 1 d, 1 ≤ Nat.choose ((r + 1) * k - 1) (k - 1) := fun r hr => by
            have hr1 : 1 ≤ r := (Finset.mem_Ico.1 hr).1
            have hk_le : k ≤ (r + 1) * k := Nat.le_mul_of_pos_left k (by omega)
            exact Nat.choose_pos (by omega)
          have hge_pair : Nat.choose ((d - 1) * k - 1) (k - 1) * Nat.choose (d * k - 1) (k - 1) ≤
              ∏ r ∈ Finset.Ico 1 d, Nat.choose ((r + 1) * k - 1) (k - 1) := by
            have h1 := Finset.prod_le_prod_of_subset_of_one_le' hsub (fun r hr _ => hpos r hr)
            rw [Finset.prod_pair hne12.symm, show d - 2 + 1 = d - 1 by omega,
              show d - 1 + 1 = d by omega] at h1
            exact h1
          have hch_ge_c2 : ∀ m : ℕ, 2 * k - 1 ≤ m → m * (m - 1) / 2 ≤ Nat.choose m (k - 1) := by
            intro m hm
            have hstep_ch : ∀ j : ℕ, 2 ≤ j → 2 * j ≤ m → Nat.choose m 2 ≤ Nat.choose m j := by
              intro j hj h2j
              induction j with
              | zero => omega
              | succ t ih =>
                rcases eq_or_lt_of_le (by omega : 2 ≤ t + 1) with heq | hlt
                · have ht : t = 1 := by omega
                  subst ht; exact le_rfl
                · have iht := ih (by omega) (by omega)
                  have hinc : Nat.choose m t ≤ Nat.choose m (t + 1) := by
                    have hmul := Nat.choose_succ_right_eq m t
                    have hle : t + 1 ≤ m - t := by omega
                    have h1 : (t + 1) * Nat.choose m t ≤ (m - t) * Nat.choose m t := Nat.mul_le_mul_right _ hle
                    have h2 : (t + 1) * Nat.choose m t ≤ (t + 1) * Nat.choose m (t + 1) := by
                      calc (t + 1) * Nat.choose m t ≤ (m - t) * Nat.choose m t := h1
                        _ = Nat.choose m t * (m - t) := mul_comm _ _
                        _ = Nat.choose m (t + 1) * (t + 1) := hmul.symm
                        _ = (t + 1) * Nat.choose m (t + 1) := mul_comm _ _
                    exact Nat.le_of_mul_le_mul_left h2 (by omega)
                  exact iht.trans hinc
            have h2k : 2 * (k - 1) ≤ m := by omega
            have h2c : Nat.choose m 2 = m * (m - 1) / 2 := Nat.choose_two_right m
            rw [← h2c]
            exact hstep_ch (k - 1) (by omega) h2k
          have h2k_d1 : 2 * k ≤ (d - 1) * k := Nat.mul_le_mul_right k (by omega)
          have h2k_d : 2 * k ≤ d * k := Nat.mul_le_mul_right k (by omega)
          have hf1 := hch_ge_c2 ((d - 1) * k - 1) (by omega)
          have hf2 := hch_ge_c2 (d * k - 1) (by omega)
          set M := (d - 1) * k - 1
          have hM : 5 ≤ M := by omega
          have hlb1 : 10 ≤ M * (M - 1) / 2 := by
            have h20 : 20 ≤ M * (M - 1) := Nat.mul_le_mul hM (by omega : 4 ≤ M - 1)
            omega
          have hlb2 : (c - 1) * (c - 2) / 2 ≤ Nat.choose (d * k - 1) (k - 1) := by
            rw [← hkd']
            simpa [show d * k - 1 - 1 = d * k - 2 by omega] using hf2
          have hquad : 2 * (c - 4) ^ 2 < 10 * ((c - 1) * (c - 2) / 2) := by
            set a := c - 1
            have ha : 9 ≤ a := by omega
            have h1 : c - 4 = a - 3 := by omega
            have h2 : c - 2 = a - 1 := by omega
            rw [h1, h2]
            have hdiv : a * (a - 1) ≤ 2 * (a * (a - 1) / 2) + 1 := by omega
            have ha3 : a - 3 + 3 = a := by omega
            have ha1 : a - 1 + 1 = a := by omega
            nlinarith
          have hmul_le : 10 * ((c - 1) * (c - 2) / 2) ≤
              Nat.choose ((d - 1) * k - 1) (k - 1) * Nat.choose (d * k - 1) (k - 1) :=
            Nat.mul_le_mul (hlb1.trans (by dsimp only [M]; exact hf1)) hlb2
          exact lt_of_lt_of_le (hquad.trans_le hmul_le) hge_pair
    have hpos_kd : 0 < Nat.factorial k ^ d * Nat.factorial d := by positivity
    exact Nat.mul_lt_mul_of_pos_left hlt_prod hpos_kd
  have hle2 : (Nat.factorial k ^ d * Nat.factorial d) * (2 * p ^ e) ≤
      (Nat.factorial k ^ d * Nat.factorial d) * (2 * (c - 4) ^ 2) :=
    Nat.mul_le_mul_left _ h2pe
  omega

/-! ### Section 3: Abstract `certify_Ac_and_V` theorem (uniform for all `p ≥ 2`, `b ≥ 1`) -/

/-- Image index divides subgroup index. -/
lemma index_map_dvd_index {α β : Type*} [Group α] [Group β] [Finite α] [Finite β]
    (φ : α →* β) {G₀ G : Subgroup α} (hle : G₀ ≤ G) :
    ((G₀.map φ).subgroupOf (G.map φ)).index ∣ (G₀.subgroupOf G).index := by
  classical
  let φG : G →* β := φ.comp G.subtype
  let φG₀ : G₀ →* β := φ.comp G₀.subtype
  let K : Subgroup G := φG.ker
  have h1 : Nat.card (G.map φ) * Nat.card K = Nat.card G := by
    have he := (QuotientGroup.quotientKerEquivRange φG).toEquiv
    have hr : φG.range = G.map φ := by
      ext y; simp [φG, MonoidHom.mem_range, Subgroup.mem_map]
    rw [← hr, ← Nat.card_congr he]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup K).symm
  let K₀ : Subgroup G₀ := φG₀.ker
  have h2 : Nat.card (G₀.map φ) * Nat.card K₀ = Nat.card G₀ := by
    have he := (QuotientGroup.quotientKerEquivRange φG₀).toEquiv
    have hr : φG₀.range = G₀.map φ := by
      ext y; simp [φG₀, MonoidHom.mem_range, Subgroup.mem_map]
    rw [← hr, ← Nat.card_congr he]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup K₀).symm
  have hK_dvd : Nat.card K₀ ∣ Nat.card K := by
    let incl : G₀ →* G := Subgroup.inclusion hle
    have hK0_eq : K₀.map incl ≤ K := by
      rintro ⟨x, hx⟩ ⟨⟨y, hy⟩, hyK, heq⟩
      have hxy : y = x := congrArg Subtype.val heq
      subst hxy; exact hyK
    have hc_eq : Nat.card K₀ = Nat.card (K₀.map incl) :=
      Nat.card_congr (Equiv.ofBijective (fun x : K₀ => (⟨incl x.1, Subgroup.mem_map_of_mem incl x.2⟩ : K₀.map incl))
        ⟨fun a b h => Subtype.ext (Subgroup.inclusion_injective hle (congrArg Subtype.val h)),
         fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
    rw [hc_eq]
    exact Subgroup.card_dvd_of_le hK0_eq
  obtain ⟨r, hr⟩ := hK_dvd
  have hG_idx : Nat.card G = (G₀.subgroupOf G).index * Nat.card G₀ := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (G₀.subgroupOf G)
    have hsub : Nat.card (G₀.subgroupOf G) = Nat.card G₀ :=
      Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← hsub]; exact h
  have hM_idx : Nat.card (G.map φ) = ((G₀.map φ).subgroupOf (G.map φ)).index * Nat.card (G₀.map φ) := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup ((G₀.map φ).subgroupOf (G.map φ))
    have hsub : Nat.card ((G₀.map φ).subgroupOf (G.map φ)) = Nat.card (G₀.map φ) :=
      Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, Subgroup.map_mono hle x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← hsub]; exact h
  refine ⟨r, ?_⟩
  have hpos : 0 < Nat.card (G₀.map φ) * Nat.card K₀ := Nat.mul_pos Nat.card_pos Nat.card_pos
  have heq : ((G₀.map φ).subgroupOf (G.map φ)).index * r * (Nat.card (G₀.map φ) * Nat.card K₀) =
      (G₀.subgroupOf G).index * (Nat.card (G₀.map φ) * Nat.card K₀) := by
    calc ((G₀.map φ).subgroupOf (G.map φ)).index * r * (Nat.card (G₀.map φ) * Nat.card K₀)
        = (((G₀.map φ).subgroupOf (G.map φ)).index * Nat.card (G₀.map φ)) * (Nat.card K₀ * r) := by ring
      _ = Nat.card (G.map φ) * Nat.card K := by rw [← hM_idx, ← hr]
      _ = Nat.card G := h1
      _ = (G₀.subgroupOf G).index * Nat.card G₀ := hG_idx
      _ = (G₀.subgroupOf G).index * (Nat.card (G₀.map φ) * Nat.card K₀) := by rw [h2]
  exact (Nat.mul_right_cancel hpos heq).symm

/-- Every imprimitive transitive subgroup `H ≤ Perm (Fin c)` has order dividing `k! ^ d * d!` for
some proper factorization `k * d = c` (`2 ≤ k, d`). -/
lemma card_dvd_wreath_of_not_preprimitive {c : ℕ} {H : Subgroup (Perm (Fin c))}
    (htr : MulAction.IsPretransitive H (Fin c)) (hnp : ¬ MulAction.IsPreprimitive H (Fin c)) :
    ∃ k d : ℕ, 2 ≤ k ∧ 2 ≤ d ∧ k * d = c ∧
      Nat.card H ∣ Nat.factorial k ^ d * Nat.factorial d := by
  classical
  have ⟨B, hB_blk, hB_sub, hB_top⟩ :
      ∃ B : Set (Fin c), MulAction.IsBlock H B ∧ ¬ B.Subsingleton ∧ B ≠ Set.univ := by
    by_contra h
    push_neg at h
    exact hnp ⟨fun {B} hB => by
      by_cases hs : B.Subsingleton
      · exact Or.inl hs
      · exact Or.inr (h B hB (Set.not_subsingleton_iff.1 hs))⟩
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h; subst h; exact hB_sub Set.subsingleton_empty
  obtain ⟨x₀, hx₀⟩ := hB_ne
  let Bf : Finset (Fin c) := B.toFinset
  let k := Bf.card
  have hk2 : 2 ≤ k := by
    by_contra hk1
    have hle1 : Bf.card ≤ 1 := by omega
    apply hB_sub
    intro a ha b hb
    exact Finset.card_le_one.1 hle1 a (Set.mem_toFinset.2 ha) b (Set.mem_toFinset.2 hb)
  let orb : Finset (Finset (Fin c)) :=
    Finset.univ.image fun g : H => Bf.map g.1.toEmbedding
  let d := orb.card
  have hdisj : ∀ S₁ ∈ orb, ∀ S₂ ∈ orb, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
    intro S₁ h1 S₂ h2 hne
    obtain ⟨g₁, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨g₂, -, rfl⟩ := Finset.mem_image.1 h2
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hm1 : y ∈ (g₁ : H) • B := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Set.mem_toFinset, Bf] at hy1
      obtain ⟨a, ha, rfl⟩ := hy1; exact ⟨a, ha, rfl⟩
    have hm2 : y ∈ (g₂ : H) • B := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Set.mem_toFinset, Bf] at hy2
      obtain ⟨a, ha, rfl⟩ := hy2; exact ⟨a, ha, rfl⟩
    have hsm : (g₁⁻¹ * g₂) • B = B := by
      have hne_i : (((g₁⁻¹ * g₂) • B) ∩ B).Nonempty := by
        refine ⟨g₁⁻¹ • y, ?_, ?_⟩
        · rw [mul_smul]; exact Set.smul_mem_smul_set hm2
        · simpa [inv_smul_smul] using Set.smul_mem_smul_set (a := g₁⁻¹) hm1
      exact MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB_blk hne_i
    apply hne; ext z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Set.mem_toFinset, Bf]
    have hiff : ∀ g : H, (∃ a ∈ B, g.1 a = z) ↔ z ∈ g • B := fun _ => Iff.rfl
    rw [hiff g₁, hiff g₂]
    have heq_set : g₂ • B = g₁ • B := by
      calc g₂ • B = g₁ • ((g₁⁻¹ * g₂) • B) := by rw [← mul_smul, mul_inv_cancel_left]
        _ = g₁ • B := by rw [hsm]
    rw [heq_set]
  have hcov : orb.biUnion (fun S => S) = Finset.univ := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H x₀ z
    refine ⟨Bf.map g.1.toEmbedding, Finset.mem_image_of_mem _ (Finset.mem_univ g), ?_⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Set.mem_toFinset, Bf]
    exact ⟨x₀, hx₀, hg⟩
  have hcard_each : ∀ S ∈ orb, S.card = k := by
    intro S hS; obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hS; exact Finset.card_map _
  have hkd : k * d = c := by
    have h1 := congrArg Finset.card hcov
    rw [Finset.card_biUnion (fun S₁ h1 S₂ h2 hne => hdisj S₁ h1 S₂ h2 hne),
      Finset.sum_congr rfl (fun S hS => hcard_each S hS), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at h1
    rw [mul_comm, h1]
  have hd2 : 2 ≤ d := by
    by_contra hd1
    have hd_pos : 1 ≤ d := Finset.card_pos.2 ⟨Bf.map (1 : H).1.toEmbedding,
      Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
    have hd_eq : d = 1 := by omega
    have hk_eq : k = c := by nlinarith
    apply hB_top
    have hBf_u : Bf = Finset.univ := Finset.eq_univ_of_card Bf (by rw [Fintype.card_fin]; exact hk_eq)
    ext x; simp only [Set.mem_univ, iff_true]
    have hx : x ∈ Bf := by rw [hBf_u]; exact Finset.mem_univ x
    exact Set.mem_toFinset.1 hx
  have hact_mem : ∀ (g : H) (S : orb), S.1.map g.1.toEmbedding ∈ orb := fun g ⟨S, hS⟩ => by
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.1 hS
    refine Finset.mem_image.2 ⟨g * g₀, Finset.mem_univ _, ?_⟩
    ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨g₀.1 a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  let actOrb : H →* Perm orb :=
    { toFun := fun g =>
        { toFun := fun S => ⟨S.1.map g.1.toEmbedding, hact_mem g S⟩
          invFun := fun S => ⟨S.1.map g⁻¹.1.toEmbedding, hact_mem g⁻¹ S⟩
          left_inv := fun S => Subtype.ext (by
            ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
              have hinv : g⁻¹.1 (g.1 a) = a := g.1.symm_apply_apply a
              rwa [hinv]
            · intro hz; exact ⟨g.1 z, ⟨z, hz, rfl⟩, g.1.symm_apply_apply z⟩)
          right_inv := fun S => Subtype.ext (by
            ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
              have hinv : g.1 (g⁻¹.1 a) = a := g.1.apply_symm_apply a
              rwa [hinv]
            · intro hz; exact ⟨g⁻¹.1 z, ⟨z, hz, rfl⟩, g.1.apply_symm_apply z⟩) }
      map_one' := by
        apply Equiv.ext; rintro ⟨S, _⟩; apply Subtype.ext; ext z
        change z ∈ S.map (1 : H).1.toEmbedding ↔ z ∈ S
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hz => ⟨z, hz, rfl⟩⟩
      map_mul' := fun g₁ g₂ => by
        apply Equiv.ext; rintro ⟨S, _⟩; apply Subtype.ext; ext z
        change z ∈ S.map (g₁ * g₂).1.toEmbedding ↔ z ∈ (S.map g₂.1.toEmbedding).map g₁.1.toEmbedding
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨g₂.1 a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩ }
  let K : Subgroup H := actOrb.ker
  have hcard_H : Nat.card H = Nat.card actOrb.range * Nat.card K := by
    have he := (QuotientGroup.quotientKerEquivRange actOrb).toEquiv
    rw [← Nat.card_congr he]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hrange_dvd : Nat.card actOrb.range ∣ Nat.factorial d := by
    have hdvd := Subgroup.card_subgroup_dvd_card actOrb.range
    have hcard_p : Nat.card (Perm orb) = Nat.factorial d := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_coe]
    rwa [hcard_p] at hdvd
  let toProd : K →* (∀ S : orb, Perm S.1) :=
    { toFun := fun g S =>
        have hfix : ∀ x : S.1, g.1.1 x.1 ∈ S.1 := fun x => by
          have hgS : S.1.map g.1.1.toEmbedding = S.1 := congrArg Subtype.val (congrFun (congrArg DFunLike.coe g.2) S)
          have hmem : g.1.1 x.1 ∈ S.1.map g.1.1.toEmbedding := Finset.mem_map.2 ⟨x.1, x.2, rfl⟩
          rwa [hgS] at hmem
        have hfix' : ∀ x : S.1, g.1⁻¹.1 x.1 ∈ S.1 := fun x => by
          have hgS : S.1.map g.1.1.toEmbedding = S.1 := congrArg Subtype.val (congrFun (congrArg DFunLike.coe g.2) S)
          have hmem : x.1 ∈ S.1.map g.1.1.toEmbedding := by rw [hgS]; exact x.2
          obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 hmem
          have : g.1⁻¹.1 x.1 = y := by change g.1.1.symm x.1 = y; rw [← hyx]; exact g.1.1.symm_apply_apply y
          rw [this]; exact hy
        { toFun := fun x => ⟨g.1.1 x.1, hfix x⟩
          invFun := fun x => ⟨g.1⁻¹.1 x.1, hfix' x⟩
          left_inv := fun x => Subtype.ext (g.1.1.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (g.1.1.apply_symm_apply x.1) }
      map_one' := by ext S x; rfl
      map_mul' := fun g₁ g₂ => by ext S x; rfl }
  have htoProd_inj : Function.Injective toProd := by
    intro g₁ g₂ h12
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
    have hx : x ∈ orb.biUnion (fun S => S) := by rw [hcov]; exact Finset.mem_univ x
    obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.1 hx
    have hpt := congrFun (congrArg DFunLike.coe (congrFun h12 ⟨S, hS⟩)) ⟨x, hxS⟩
    exact congrArg Subtype.val hpt
  have hK_dvd : Nat.card K ∣ Nat.factorial k ^ d := by
    have he : Nat.card K = Nat.card toProd.range :=
      Nat.card_congr (MonoidHom.ofInjective htoProd_inj).toEquiv
    rw [he]
    have hdvd := Subgroup.card_subgroup_dvd_card toProd.range
    have hprod_card : Nat.card (∀ S : orb, Perm S.1) = Nat.factorial k ^ d := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      have : ∀ S : orb, Fintype.card (Perm S.1) = Nat.factorial k := fun S => by
        rw [Fintype.card_perm, Fintype.card_coe, hcard_each S.1 S.2]
      rw [Finset.prod_congr rfl (fun S _ => this S), Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rwa [hprod_card] at hdvd
  refine ⟨k, d, hk2, hd2, hkd, ?_⟩
  rw [hcard_H, mul_comm]
  exact mul_dvd_mul hK_dvd hrange_dvd

/-- **Unified algebraic certification (`A_c × 1 ≤ G₀` and `V ≤ G`)** for all `p ≥ 2`, `b ≥ 1`. -/
theorem certify_Ac_and_V {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hpc : p + 3 < c) (hpb2_fac : p ^ (b ^ 2) < Nat.factorial c / 2)
    (h2pb2_n : 2 * p ^ (b ^ 2) < p ^ (altDim p c * b))
    (hPrimLit : PrimitiveLiterature)
    {G : Subgroup (Perm (Fin (p ^ (altDim p c * b))))}
    (hPrim : MulAction.IsPreprimitive G (Fin (p ^ (altDim p c * b))))
    (hlin : ∀ g ∈ G, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) :
    let m := altDim p c * b
    let e := zvecEquivFin p m hp
    let G₀ : Subgroup (Perm (Fin (p ^ m))) := G ⊓ MulAction.stabilizer (Perm (Fin (p ^ m))) (e 0)
    ∀ (πA : G →* Perm (Fin c)),
      (∀ (g : G) (v₀ : Fin m → ZMod p) (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T Tinv) = true →
        isIdMatZMod p b (matMulZMod p b Tinv T) = true →
        g.1 = modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv →
        πA g = σ) →
      IsGiant πA.range →
      MulAction.IsPretransitive ((G₀.subgroupOf G).map πA) (Fin c) →
      4 ^ c < Nat.card ((G₀.subgroupOf G).map πA) →
      (∀ σ ∈ alternatingGroup (Fin c),
        modelLinPerm p c b (p ^ m) hp rfl σ
          (fun i j => if i = j then 1 else 0) (fun i j => if i = j then 1 else 0) ∈ G₀) ∧
      (∀ v : Fin m → ZMod p, modelTransPerm p m (p ^ m) hp rfl v ∈ G) := by
  classical
  intro m e G₀ πA hπA_eq hGiant hTr0 hGt4c
  have hp_prime : p.Prime := Fact.out
  haveI : Nontrivial (Fin c) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hAc_card_eq : 2 * Nat.card (alternatingGroup (Fin c)) = Nat.factorial c := by
    rw [two_mul_nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  let idB : Fin b → Fin b → ZMod p := fun i j => if i = j then 1 else 0
  have hidB_ok : isIdMatZMod p b (matMulZMod p b idB idB) = true := by
    simp only [isIdMatZMod, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq,
      matMulZMod, idB]
    intro i j; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hid_r : ∀ A : Fin b → Fin b → ZMod p, matMulZMod p b A idB = A := fun A => funext fun i => funext fun j => by
    simp only [matMulZMod, idB]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hid_l : ∀ A : Fin b → Fin b → ZMod p, matMulZMod p b idB A = A := fun A => funext fun i => funext fun j => by
    simp only [matMulZMod, idB]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hassoc : ∀ A B C : Fin b → Fin b → ZMod p,
      matMulZMod p b (matMulZMod p b A B) C = matMulZMod p b A (matMulZMod p b B C) := fun A B C =>
    funext fun i => funext fun j => by
      simp only [matMulZMod, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  -- Step 1: Index `[G : G₀] = p ^ m`.
  have hG_tr : MulAction.IsPretransitive G (Fin (p ^ m)) := hPrim.toIsPretransitive
  have hidx_G : (G₀.subgroupOf G).index = p ^ m := by
    let stabG : Subgroup G := MulAction.stabilizer G (e 0)
    have hstab_eq : G₀.subgroupOf G = stabG := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, G₀, stabG, MulAction.mem_stabilizer_iff]
      exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
    rw [hstab_eq]
    have heq := MulAction.orbitEquivQuotientStabilizer G (e 0)
    have horb : MulAction.orbit G (e 0) = Set.univ := MulAction.orbit_eq_univ G (e 0)
    have hcard_o : Nat.card (MulAction.orbit G (e 0)) = p ^ m := by
      rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcard_q : Nat.card (G ⧸ stabG) = stabG.index := rfl
    rw [← hcard_q, ← Nat.card_congr heq, hcard_o]
  -- Step 2: Prove `A_c ≤ πA(G₀)`.
  set H0 : Subgroup (Perm (Fin c)) := (G₀.subgroupOf G).map πA
  have hAc_le_H0 : alternatingGroup (Fin c) ≤ H0 := by
    by_cases hH0_prim : MulAction.IsPreprimitive H0 (Fin c)
    · by_contra hnot_ac
      have hlt := hPrimLit.praegerSaxl (Fin c) H0 (by rw [Fintype.card_fin]; omega) hH0_prim hnot_ac
      rw [Fintype.card_fin] at hlt; omega
    · exfalso
      obtain ⟨k, d, hk2, hd2, hkd, hH0_dvd⟩ := card_dvd_wreath_of_not_preprimitive hTr0 hH0_prim
      have hidx_map_eq : (((G₀.subgroupOf G).map πA).subgroupOf ((⊤ : Subgroup G).map πA)).index ∣
          ((G₀.subgroupOf G).subgroupOf (⊤ : Subgroup G)).index :=
        index_map_dvd_index πA le_top
      have htop_map : (⊤ : Subgroup G).map πA = πA.range := by
        ext y; simp [Subgroup.mem_map, MonoidHom.mem_range]
      have htop_idx : ((G₀.subgroupOf G).subgroupOf (⊤ : Subgroup G)).index = p ^ m := by
        have hcard1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (G₀.subgroupOf G)
        have hcard2 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((G₀.subgroupOf G).subgroupOf (⊤ : Subgroup G))
        have hc1 : Nat.card (⊤ : Subgroup G) = Nat.card G :=
          Nat.card_congr ⟨fun x => x.1, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
        have hc2 : Nat.card ((G₀.subgroupOf G).subgroupOf (⊤ : Subgroup G)) = Nat.card (G₀.subgroupOf G) :=
          Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, trivial⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
        change Nat.card G = (G₀.subgroupOf G).index * Nat.card (G₀.subgroupOf G) at hcard1
        change Nat.card (⊤ : Subgroup G) =
          ((G₀.subgroupOf G).subgroupOf (⊤ : Subgroup G)).index *
            Nat.card ((G₀.subgroupOf G).subgroupOf (⊤ : Subgroup G)) at hcard2
        rw [hc1, hc2] at hcard2
        exact (Nat.mul_right_cancel Nat.card_pos (hcard2.symm.trans hcard1)).trans hidx_G
      rw [htop_map, htop_idx] at hidx_map_eq
      obtain ⟨e_exp, _, he_eq⟩ := (Nat.dvd_prime_pow hp_prime).1 hidx_map_eq
      have hcard_range : Nat.card πA.range = p ^ e_exp * Nat.card H0 := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (H0.subgroupOf πA.range)
        have hsub : Nat.card (H0.subgroupOf πA.range) = Nat.card H0 :=
          Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, by
            obtain ⟨y, _, hy⟩ := x.2; exact ⟨y, hy⟩⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
        rw [hsub] at h
        change Nat.card πA.range = (H0.subgroupOf πA.range).index * Nat.card H0 at h
        rw [he_eq] at h; exact h
      have hrange_dvd_fac : Nat.card πA.range ∣ Nat.factorial c := by
        have hdvd := Subgroup.card_subgroup_dvd_card πA.range
        have hcard_p : Nat.card (Perm (Fin c)) = Nat.factorial c := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        rwa [hcard_p] at hdvd
      have hpe_dvd : p ^ e_exp ∣ Nat.factorial c :=
        dvd_trans (dvd_mul_right _ _) (hcard_range ▸ hrange_dvd_fac)
      have hAc_dvd_range : Nat.card (alternatingGroup (Fin c)) ∣ Nat.card πA.range :=
        Subgroup.card_dvd_of_le hGiant
      have hdiv_fac : Nat.factorial c ∣ (Nat.factorial k ^ d * Nat.factorial d) * (2 * p ^ e_exp) := by
        rw [← hAc_card_eq]
        have h1 : 2 * Nat.card (alternatingGroup (Fin c)) ∣ 2 * Nat.card πA.range :=
          mul_dvd_mul_left 2 hAc_dvd_range
        have h2 : 2 * Nat.card πA.range ∣ (Nat.factorial k ^ d * Nat.factorial d) * (2 * p ^ e_exp) := by
          rw [hcard_range, show 2 * (p ^ e_exp * Nat.card H0) = Nat.card H0 * (2 * p ^ e_exp) by ring]
          exact mul_dvd_mul_right hH0_dvd _
        exact dvd_trans h1 h2
      by_cases he3 : 3 ≤ e_exp
      · exact bertrand_imprimitive_dvd_prime hp_prime he3 hc hk2 hd2 hkd hpe_dvd hdiv_fac
      · exact imprimitive_small_exp_contra hp hc hpc (by omega) hk2 hd2 hkd hdiv_fac
  -- Step 3: Lift `A_c` to `A_c × 1 ≤ G₀`.
  have hG0_lin : ∀ g ∈ G₀, ∃ (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = modelLinPerm p c b (p ^ m) hp rfl σ T Tinv := by
    intro g hg
    obtain ⟨v₀, σ, T, Tinv, h1, h2, hgeq⟩ := hlin g hg.1
    have hg0 : g (e 0) = e 0 := hg.2
    have hlin0 : modelLinPerm p c b (p ^ m) hp rfl σ T Tinv (e 0) = e 0 := by
      have h := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv h1 h2 0
      have h0 : tensorActVec p c b σ T 0 = 0 := by
        have hta := tensorActVec_add (by omega) σ T 0 0
        rw [add_zero] at hta
        exact add_left_cancel (a := tensorActVec p c b σ T 0) (b := tensorActVec p c b σ T 0) (c := 0)
          (by rw [add_zero]; exact hta.symm)
      simpa [e, h0] using h
    have hv0 : v₀ = 0 := by
      have htr0 := modelTransPerm_apply p m (p ^ m) hp rfl v₀ 0
      rw [hgeq, Equiv.Perm.mul_apply, hlin0] at hg0
      have : e v₀ = e 0 := by simpa [e, add_zero] using htr0.symm.trans hg0
      exact e.injective this
    subst hv0
    rw [modelTransPerm_zero, one_mul] at hgeq
    exact ⟨σ, T, Tinv, h1, h2, hgeq⟩
  have hG0_uniq : ∀ (σ₁ σ₂ : Perm (Fin c)) (T₁ T₁' T₂ T₂' : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T₁ T₁') = true → isIdMatZMod p b (matMulZMod p b T₁' T₁) = true →
      isIdMatZMod p b (matMulZMod p b T₂ T₂') = true → isIdMatZMod p b (matMulZMod p b T₂' T₂) = true →
      modelLinPerm p c b (p ^ m) hp rfl σ₁ T₁ T₁' = modelLinPerm p c b (p ^ m) hp rfl σ₂ T₂ T₂' →
      σ₁ = σ₂ ∧ T₁ = T₂ := by
    intro σ₁ σ₂ T₁ T₁' T₂ T₂' h11 h12 h21 h22 heq
    have hact : ∀ v : Fin m → ZMod p, tensorActVec p c b σ₁ T₁ v = tensorActVec p c b σ₂ T₂ v := fun v => by
      have h := congrArg (fun π : Perm (Fin (p ^ m)) => π (e v)) heq
      have ha1 := modelLinPerm_apply_vec (by omega) hb hp rfl σ₁ T₁ T₁' h11 h12 v
      have ha2 := modelLinPerm_apply_vec (by omega) hb hp rfl σ₂ T₂ T₂' h21 h22 v
      simp only [finCongr_refl, Equiv.refl_apply] at ha1 ha2
      exact e.injective (ha1.symm.trans (h.trans ha2))
    have hT_col_ne : ∀ (T T' : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T T') = true → isIdMatZMod p b (matMulZMod p b T' T) = true →
        ∀ k : Fin b, (fun j => T j k) ≠ 0 := fun T T' _ hm2 k h0 => by
      have hid := List.all_eq_true.1 (List.all_eq_true.1 hm2 k (List.mem_finRange k)) k (List.mem_finRange k)
      simp only [decide_eq_true_eq, matMulZMod, ↓reduceIte] at hid
      have hsum0 : ∑ l : Fin b, T' k l * T l k = 0 := Finset.sum_eq_zero fun l _ => by
        have hl : T l k = 0 := congrFun h0 l
        rw [hl, mul_zero]
      rw [hsum0] at hid; exact zero_ne_one hid
    have hroot : ∀ (i j : Fin c), i ≠ j → ∀ k : Fin b,
        tensorVec p (altDim p c) b (rootVecA p c (σ₁ i) (σ₁ j)) (fun r => T₁ r k) =
        tensorVec p (altDim p c) b (rootVecA p c (σ₂ i) (σ₂ j)) (fun r => T₂ r k) := fun i j hij k => by
      have h := hact (tensorVec p (altDim p c) b (rootVecA p c i j) (Pi.single k 1))
      rw [tensorActVec_tensorVec (by omega) hb, tensorActVec_tensorVec (by omega) hb,
        permActA_rootVecA (by omega), permActA_rootVecA (by omega)] at h
      have hcol : ∀ (T : Fin b → Fin b → ZMod p),
          (fun r => ∑ l : Fin b, T r l * (Pi.single k (1 : ZMod p) : Fin b → ZMod p) l) = fun r => T r k := fun T =>
        funext fun r => by
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [Pi.single_apply, hlk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hcol T₁, hcol T₂] at h; exact h
    have hσ_eq : σ₁ = σ₂ := by
      apply Equiv.ext; intro i
      let k0 : Fin b := ⟨0, hb⟩
      let j1 : Fin c := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let j2 : Fin c := if i.1 = 0 then ⟨2, by omega⟩ else if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hj1 : i ≠ j1 := by
        intro he; dsimp only [j1] at he; split_ifs at he <;>
          (have := congrArg Fin.val he; simp at this; omega)
      have hj2 : i ≠ j2 := by
        intro he; dsimp only [j2] at he; split_ifs at he <;>
          (have := congrArg Fin.val he; simp at this; omega)
      have hj12 : j1 ≠ j2 := by
        by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [j1, j2, h0, h1, Fin.ext_iff]
      have hc1 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hj1) (σ₂.injective.ne hj1)
        (hT_col_ne T₁ T₁' h11 h12 k0) (hT_col_ne T₂ T₂' h21 h22 k0)).1 (hroot i j1 hj1 k0)
      have hc2 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hj2) (σ₂.injective.ne hj2)
        (hT_col_ne T₁ T₁' h11 h12 k0) (hT_col_ne T₂ T₂' h21 h22 k0)).1 (hroot i j2 hj2 k0)
      rcases hc1 with ⟨hA, _, _⟩ | ⟨hA, _, _⟩
      · exact hA
      · rcases hc2 with ⟨hC, _, _⟩ | ⟨hC, _, _⟩
        · exact hC
        · exact absurd (σ₂.injective (hA.symm.trans hC)) hj12
    subst hσ_eq
    refine ⟨rfl, funext fun r => funext fun k => ?_⟩
    have h01 : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hc0 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne h01) (σ₁.injective.ne h01)
      (hT_col_ne T₁ T₁' h11 h12 k) (hT_col_ne T₂ T₂' h21 h22 k)).1 (hroot ⟨0, by omega⟩ ⟨1, by omega⟩ h01 k)
    rcases hc0 with ⟨_, _, hT⟩ | ⟨habs, _, _⟩
    · exact congrFun hT r
    · exact absurd (σ₁.injective habs) h01
  let toMat (g : G₀) : Fin b → Fin b → ZMod p := (hG0_lin g.1 g.2).choose_spec.choose
  have htoMat_spec : ∀ g : G₀, ∃ (σ : Perm (Fin c)) (Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b (toMat g) Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv (toMat g)) = true ∧
      g.1 = modelLinPerm p c b (p ^ m) hp rfl σ (toMat g) Tinv := fun g => by
    have hs := (hG0_lin g.1 g.2).choose_spec.choose_spec
    exact ⟨(hG0_lin g.1 g.2).choose, hs.choose, hs.choose_spec⟩
  have htoMat_mul : ∀ g₁ g₂ : G₀, toMat (g₁ * g₂) = matMulZMod p b (toMat g₁) (toMat g₂) := by
    intro g₁ g₂
    obtain ⟨σ₁, T₁', h11, h12, heq1⟩ := htoMat_spec g₁
    obtain ⟨σ₂, T₂', h21, h22, heq2⟩ := htoMat_spec g₂
    obtain ⟨σ₃, T₃', h31, h32, heq3⟩ := htoMat_spec (g₁ * g₂)
    have ha1 : matMulZMod p b (toMat g₁) T₁' = idB := funext fun i => funext fun j => by
      simpa [idB] using List.all_eq_true.1 (List.all_eq_true.1 h11 i (List.mem_finRange i)) j (List.mem_finRange j)
    have ha2 : matMulZMod p b (toMat g₂) T₂' = idB := funext fun i => funext fun j => by
      simpa [idB] using List.all_eq_true.1 (List.all_eq_true.1 h21 i (List.mem_finRange i)) j (List.mem_finRange j)
    have hb1 : matMulZMod p b T₁' (toMat g₁) = idB := funext fun i => funext fun j => by
      simpa [idB] using List.all_eq_true.1 (List.all_eq_true.1 h12 i (List.mem_finRange i)) j (List.mem_finRange j)
    have hb2 : matMulZMod p b T₂' (toMat g₂) = idB := funext fun i => funext fun j => by
      simpa [idB] using List.all_eq_true.1 (List.all_eq_true.1 h22 i (List.mem_finRange i)) j (List.mem_finRange j)
    have hm_1 : isIdMatZMod p b (matMulZMod p b (matMulZMod p b (toMat g₁) (toMat g₂)) (matMulZMod p b T₂' T₁')) = true := by
      have heq_id : matMulZMod p b (matMulZMod p b (toMat g₁) (toMat g₂)) (matMulZMod p b T₂' T₁') = idB := by
        calc matMulZMod p b (matMulZMod p b (toMat g₁) (toMat g₂)) (matMulZMod p b T₂' T₁')
            = matMulZMod p b (toMat g₁) (matMulZMod p b (toMat g₂) (matMulZMod p b T₂' T₁')) := hassoc _ _ _
          _ = matMulZMod p b (toMat g₁) (matMulZMod p b (matMulZMod p b (toMat g₂) T₂') T₁') :=
              congrArg (matMulZMod p b (toMat g₁)) (hassoc (toMat g₂) T₂' T₁').symm
          _ = matMulZMod p b (toMat g₁) T₁' := by rw [ha2, hid_l]
          _ = idB := ha1
      rw [heq_id]
      simp [isIdMatZMod, idB]
    have hm_2 : isIdMatZMod p b (matMulZMod p b (matMulZMod p b T₂' T₁') (matMulZMod p b (toMat g₁) (toMat g₂))) = true := by
      have heq_id : matMulZMod p b (matMulZMod p b T₂' T₁') (matMulZMod p b (toMat g₁) (toMat g₂)) = idB := by
        calc matMulZMod p b (matMulZMod p b T₂' T₁') (matMulZMod p b (toMat g₁) (toMat g₂))
            = matMulZMod p b T₂' (matMulZMod p b T₁' (matMulZMod p b (toMat g₁) (toMat g₂))) := hassoc _ _ _
          _ = matMulZMod p b T₂' (matMulZMod p b (matMulZMod p b T₁' (toMat g₁)) (toMat g₂)) :=
              congrArg (matMulZMod p b T₂') (hassoc T₁' (toMat g₁) (toMat g₂)).symm
          _ = matMulZMod p b T₂' (toMat g₂) := by rw [hb1, hid_l]
          _ = idB := hb2
      rw [heq_id]
      simp [isIdMatZMod, idB]
    have hprod_eq : (g₁ * g₂).1 = modelLinPerm p c b (p ^ m) hp rfl (σ₁ * σ₂)
        (matMulZMod p b (toMat g₁) (toMat g₂)) (matMulZMod p b T₂' T₁') := by
      apply Equiv.ext; intro x; obtain ⟨v, rfl⟩ := e.surjective x
      change g₁.1 (g₂.1 (e v)) = _
      rw [heq1, heq2]
      have ha2' := modelLinPerm_apply_vec (by omega) hb hp rfl σ₂ (toMat g₂) T₂' h21 h22 v
      have ha1' := modelLinPerm_apply_vec (by omega) hb hp rfl σ₁ (toMat g₁) T₁' h11 h12 (tensorActVec p c b σ₂ (toMat g₂) v)
      have ha3' := modelLinPerm_apply_vec (by omega) hb hp rfl (σ₁ * σ₂) (matMulZMod p b (toMat g₁) (toMat g₂))
        (matMulZMod p b T₂' T₁') hm_1 hm_2 v
      simp only [finCongr_refl, Equiv.refl_apply] at ha1' ha2' ha3'
      rw [ha2', ha1', ha3', tensorActVec_mul (by omega) hb]
    exact (hG0_uniq σ₃ (σ₁ * σ₂) (toMat (g₁ * g₂)) T₃' _ _ h31 h32 hm_1 hm_2 (heq3.symm.trans hprod_eq)).2
  have htoMat_one : toMat 1 = idB := by
    obtain ⟨σ, T', h1, h2, heq⟩ := htoMat_spec 1
    have hid_perm : (1 : Perm (Fin (p ^ m))) = modelLinPerm p c b (p ^ m) hp rfl 1 idB idB := by
      apply Equiv.ext; intro x; obtain ⟨v, rfl⟩ := e.surjective x
      have ha := modelLinPerm_apply_vec (by omega) hb hp rfl 1 idB idB hidB_ok hidB_ok v
      simp only [finCongr_refl, Equiv.refl_apply] at ha
      rw [ha, tensorActVec_one (by omega) hb]; rfl
    exact (hG0_uniq σ 1 (toMat 1) T' idB idB h1 h2 hidB_ok hidB_ok (heq.symm.trans hid_perm)).2
  let πA₀ : G₀ →* Perm (Fin c) := πA.comp (Subgroup.inclusion (inf_le_left : G₀ ≤ G))
  have hπA0_range : πA₀.range = H0 := by
    ext σ; simp only [MonoidHom.mem_range, Subgroup.mem_map, H0, πA₀, MonoidHom.comp_apply]
    exact ⟨fun ⟨g, hg⟩ => ⟨⟨g.1, g.2.1⟩, g.2, hg⟩, fun ⟨⟨g, hg⟩, hg0, hσ⟩ => ⟨⟨g, hg0⟩, hσ⟩⟩
  let H_A : Subgroup G₀ := (alternatingGroup (Fin c)).comap πA₀
  have hsum_id : ∀ (w : Fin b → ZMod p) (i : Fin b), ∑ l : Fin b, idB i l * w l = w i := fun w i => by
    simp only [idB]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [Ne.symm hli]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let πB : G₀ →* Perm (Fin b → ZMod p) :=
    { toFun := fun g =>
        let T := toMat g
        let T' := (htoMat_spec g).choose_spec.choose
        have h1 : matMulZMod p b T T' = idB := funext fun i => funext fun j => by
          simpa [idB] using List.all_eq_true.1 (List.all_eq_true.1 (htoMat_spec g).choose_spec.choose_spec.1
            i (List.mem_finRange i)) j (List.mem_finRange j)
        have h2 : matMulZMod p b T' T = idB := funext fun i => funext fun j => by
          simpa [idB] using List.all_eq_true.1 (List.all_eq_true.1 (htoMat_spec g).choose_spec.choose_spec.2.1
            i (List.mem_finRange i)) j (List.mem_finRange j)
        { toFun := fun w i => ∑ k : Fin b, T i k * w k
          invFun := fun w i => ∑ k : Fin b, T' i k * w k
          left_inv := fun w => funext fun i => by
            simp only [Finset.mul_sum]; rw [Finset.sum_comm]
            have : ∀ l : Fin b, ∑ k : Fin b, T' i k * (T k l * w l) = matMulZMod p b T' T i l * w l := fun l => by
              simp only [matMulZMod, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
            simp only [this, h2]; exact hsum_id w i
          right_inv := fun w => funext fun i => by
            simp only [Finset.mul_sum]; rw [Finset.sum_comm]
            have : ∀ l : Fin b, ∑ k : Fin b, T i k * (T' k l * w l) = matMulZMod p b T T' i l * w l := fun l => by
              simp only [matMulZMod, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
            simp only [this, h1]; exact hsum_id w i }
      map_one' := by
        apply Equiv.ext; intro w; funext i; change ∑ k : Fin b, toMat 1 i k * w k = w i
        rw [htoMat_one]; exact hsum_id w i
      map_mul' := fun g₁ g₂ => by
        apply Equiv.ext; intro w; funext i
        change ∑ k : Fin b, toMat (g₁ * g₂) i k * w k = ∑ k : Fin b, toMat g₁ i k * ∑ l : Fin b, toMat g₂ k l * w l
        rw [htoMat_mul]; simp only [matMulZMod, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring }
  have hπB_ker_iff : ∀ g : G₀, g ∈ πB.ker ↔ toMat g = idB := fun g => by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h; funext i j
      have hpt := congrFun (congrArg (fun τ : Perm (Fin b → ZMod p) => τ (Pi.single j (1 : ZMod p))) h) i
      change ∑ k : Fin b, toMat g i k * (Pi.single j (1 : ZMod p) : Fin b → ZMod p) k =
          (Pi.single j (1 : ZMod p) : Fin b → ZMod p) i at hpt
      rw [Finset.sum_eq_single j] at hpt
      · simpa [Pi.single_apply, idB] using hpt
      · intro k _ hkj; simp [Pi.single_apply, hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro h; apply Equiv.ext; intro w; funext i
      change ∑ k : Fin b, toMat g i k * w k = w i
      rw [h]; exact hsum_id w i
  have hπB_range_card : Nat.card πB.range ≤ p ^ (b ^ 2) := by
    let emb : πB.range → (Fin b → Fin b → ZMod p) := fun τ i j => τ.1 (Pi.single j 1) i
    have hinj : Function.Injective emb := by
      rintro ⟨τ₁, ⟨g₁, rfl⟩⟩ ⟨τ₂, ⟨g₂, rfl⟩⟩ heq
      apply Subtype.ext
      have hT : toMat g₁ = toMat g₂ := funext fun i => funext fun j => by
        have hpt := congrFun (congrFun heq i) j
        change (∑ k : Fin b, toMat g₁ i k * (Pi.single j (1 : ZMod p) : Fin b → ZMod p) k) =
            ∑ k : Fin b, toMat g₂ i k * (Pi.single j (1 : ZMod p) : Fin b → ZMod p) k at hpt
        rw [Finset.sum_eq_single j, Finset.sum_eq_single j] at hpt
        · simpa using hpt
        · intro k _ hkj; simp [Pi.single_apply, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hkj; simp [Pi.single_apply, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      apply Equiv.ext; intro w; funext i
      change ∑ k, toMat g₁ i k * w k = ∑ k, toMat g₂ i k * w k; rw [hT]
    have hle := Fintype.card_le_of_injective emb hinj
    rw [← Nat.card_eq_fintype_card] at hle
    simpa [Fintype.card_fun, ZMod.card, pow_two, pow_mul] using hle
  have hHA_map : H_A.map πA₀ = alternatingGroup (Fin c) := by
    ext σ; simp only [Subgroup.mem_map, H_A, Subgroup.mem_comap]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hσ
      have hmem : σ ∈ πA₀.range := by rw [hπA0_range]; exact hAc_le_H0 hσ
      obtain ⟨g, rfl⟩ := hmem; exact ⟨g, hσ, rfl⟩
  let N_Ac : Subgroup (alternatingGroup (Fin c)) :=
    ((πB.ker ⊓ H_A).map πA₀).subgroupOf (alternatingGroup (Fin c))
  haveI hN_norm : N_Ac.Normal := by
    constructor; intro n hn a
    obtain ⟨g, ⟨hgB, hgA⟩, hgn⟩ := hn
    have ha_mem : a.1 ∈ H_A.map πA₀ := by rw [hHA_map]; exact a.2
    obtain ⟨ga, hga, hga_eq⟩ := ha_mem
    refine ⟨ga * g * ga⁻¹, ⟨?_, ?_⟩, ?_⟩
    · exact (MonoidHom.normal_ker πB).conj_mem _ hgB ga
    · exact H_A.mul_mem (H_A.mul_mem hga hgA) (H_A.inv_mem hga)
    · simp only [map_mul, map_inv, hgn, hga_eq]; rfl
  have hN_ne_bot : N_Ac ≠ ⊥ := by
    intro hbot
    let πA_HA : H_A →* alternatingGroup (Fin c) :=
      { toFun := fun g => ⟨πA₀ g.1, g.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1) }
    let πB_HA : H_A →* Perm (Fin b → ZMod p) := πB.comp H_A.subtype
    have hsurj : Function.Surjective πA_HA := by
      intro ⟨σ, hσ⟩
      have : σ ∈ H_A.map πA₀ := by rw [hHA_map]; exact hσ
      obtain ⟨g, hg, rfl⟩ := this; exact ⟨⟨g, hg⟩, rfl⟩
    have hker_le : πB_HA.ker ≤ πA_HA.ker := by
      intro ⟨g, hgA⟩ hgB
      have hmem : (⟨πA₀ g, hgA⟩ : alternatingGroup (Fin c)) ∈ N_Ac := ⟨g, ⟨hgB, hgA⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hmem
    have h1 : Nat.card (alternatingGroup (Fin c)) * Nat.card πA_HA.ker = Nat.card H_A := by
      have he := (QuotientGroup.quotientKerEquivOfSurjective πA_HA hsurj).toEquiv
      rw [← Nat.card_congr he]
      exact (Subgroup.card_eq_card_quotient_mul_card_subgroup πA_HA.ker).symm
    have h2 : Nat.card πB_HA.range * Nat.card πB_HA.ker = Nat.card H_A := by
      have he := (QuotientGroup.quotientKerEquivRange πB_HA).toEquiv
      rw [← Nat.card_congr he]
      exact (Subgroup.card_eq_card_quotient_mul_card_subgroup πB_HA.ker).symm
    have hle_ker : Nat.card πB_HA.ker ≤ Nat.card πA_HA.ker :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hker_le)
    have hle_rng : Nat.card πB_HA.range ≤ p ^ (b ^ 2) :=
      (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (by
        rintro y ⟨x, rfl⟩; exact ⟨x.1, rfl⟩))).trans hπB_range_card
    have hAc_le : Nat.card (alternatingGroup (Fin c)) ≤ p ^ (b ^ 2) := by
      have hpos : 0 < Nat.card πB_HA.ker := Nat.card_pos
      have hmul : Nat.card (alternatingGroup (Fin c)) * Nat.card πB_HA.ker ≤
          Nat.card πB_HA.range * Nat.card πB_HA.ker := by
        rw [h2, ← h1]; exact Nat.mul_le_mul_left _ hle_ker
      exact (Nat.le_of_mul_le_mul_right hmul hpos).trans hle_rng
    omega
  have hN_top : N_Ac = ⊤ :=
    (alternatingGroup_normal_eq_bot_or_top (by omega : 5 ≤ c) N_Ac).resolve_left hN_ne_bot
  have hAc_in_G0 : ∀ σ ∈ alternatingGroup (Fin c),
      modelLinPerm p c b (p ^ m) hp rfl σ idB idB ∈ G₀ := by
    intro σ hσ
    have hmem : (⟨σ, hσ⟩ : alternatingGroup (Fin c)) ∈ N_Ac := hN_top ▸ trivial
    obtain ⟨g, ⟨hgB, _⟩, hgσ⟩ := hmem
    obtain ⟨σg, Tg', h1, h2, hgeq⟩ := htoMat_spec g
    have hTg_id : toMat g = idB := (hπB_ker_iff g).1 hgB
    have hσg_eq : σg = σ := by
      have h1' := hπA_eq ⟨g.1, g.2.1⟩ 0 σg (toMat g) Tg' h1 h2 (by rw [modelTransPerm_zero, one_mul]; exact hgeq)
      exact h1'.symm.trans hgσ
    have hTg'_id : Tg' = idB := funext fun i => funext fun j => by
      have h := List.all_eq_true.1 (List.all_eq_true.1 h1 i (List.mem_finRange i)) j (List.mem_finRange j)
      simp only [decide_eq_true_eq, matMulZMod, hTg_id, idB] at h
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hσg_eq, hTg_id, hTg'_id] at hgeq
    exact hgeq ▸ g.2
  -- Step 4: Prove `V ≤ G` via primitivity of `G` and `2 * p ^ (b^2) < p ^ m`.
  let Vsub : Subgroup (Perm (Fin (p ^ m))) :=
    { carrier := { π | ∃ v : Fin m → ZMod p, π = modelTransPerm p m (p ^ m) hp rfl v }
      mul_mem' := by rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩; exact ⟨v₁ + v₂, (modelTransPerm_add p m hp v₁ v₂).symm⟩
      one_mem' := ⟨0, (modelTransPerm_zero p m hp).symm⟩
      inv_mem' := by
        rintro _ ⟨v, rfl⟩
        refine ⟨-v, ?_⟩
        apply inv_eq_iff_mul_eq_one.2
        rw [← modelTransPerm_add, add_neg_cancel, modelTransPerm_zero] }
  let KV : Subgroup G := Vsub.comap G.subtype
  haveI hKV_norm : KV.Normal := by
    constructor
    rintro ⟨t, htG⟩ ⟨v, htv⟩ ⟨g, hgG⟩
    obtain ⟨v₀, σ, T, Tinv, h1, h2, hgeq⟩ := hlin g hgG
    change ∃ w, g * t * g⁻¹ = modelTransPerm p m (p ^ m) hp rfl w
    refine ⟨tensorActVec p c b σ T v, ?_⟩
    change t = modelTransPerm p m (p ^ m) hp rfl v at htv
    rw [htv, hgeq]
    have hconj := modelTransPerm_conj_modelLinPerm (by omega) hb hp rfl σ T Tinv h1 h2 v
    have hcomm : ∀ a b' : Fin m → ZMod p,
        modelTransPerm p m (p ^ m) hp rfl a * modelTransPerm p m (p ^ m) hp rfl b' =
        modelTransPerm p m (p ^ m) hp rfl b' * modelTransPerm p m (p ^ m) hp rfl a := fun a b' => by
      rw [← modelTransPerm_add, ← modelTransPerm_add, add_comm]
    calc modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv *
          modelTransPerm p m (p ^ m) hp rfl v *
          (modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv)⁻¹
        = modelTransPerm p m (p ^ m) hp rfl v₀ *
          (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv * modelTransPerm p m (p ^ m) hp rfl v *
            (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv)⁻¹) *
          (modelTransPerm p m (p ^ m) hp rfl v₀)⁻¹ := by group
      _ = modelTransPerm p m (p ^ m) hp rfl v₀ *
          modelTransPerm p m (p ^ m) hp rfl (tensorActVec p c b σ T v) *
          (modelTransPerm p m (p ^ m) hp rfl v₀)⁻¹ := by rw [hconj]
      _ = modelTransPerm p m (p ^ m) hp rfl (tensorActVec p c b σ T v) *
          (modelTransPerm p m (p ^ m) hp rfl v₀ * (modelTransPerm p m (p ^ m) hp rfl v₀)⁻¹) := by
            rw [hcomm, mul_assoc]
      _ = modelTransPerm p m (p ^ m) hp rfl (tensorActVec p c b σ T v) := by rw [mul_inv_cancel, mul_one]
  have hKV_ne_bot : KV ≠ ⊥ := by
    intro hbot
    let projLin : G → Perm (Fin c) × (Fin b → Fin b → ZMod p) := fun g =>
      let h := hlin g.1 g.2
      (h.choose_spec.choose, h.choose_spec.choose_spec.choose)
    have hproj_inj : Function.Injective projLin := by
      intro g₁ g₂ heq
      obtain ⟨v₁, T₁', h11, h12, hg1⟩ : ∃ v₁ T₁',
          isIdMatZMod p b (matMulZMod p b (projLin g₁).2 T₁') = true ∧
          isIdMatZMod p b (matMulZMod p b T₁' (projLin g₁).2) = true ∧
          g₁.1 = modelTransPerm p m (p ^ m) hp rfl v₁ *
            modelLinPerm p c b (p ^ m) hp rfl (projLin g₁).1 (projLin g₁).2 T₁' := by
        have h := hlin g₁.1 g₁.2
        exact ⟨h.choose, h.choose_spec.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose_spec⟩
      obtain ⟨v₂, T₂', h21, h22, hg2⟩ : ∃ v₂ T₂',
          isIdMatZMod p b (matMulZMod p b (projLin g₂).2 T₂') = true ∧
          isIdMatZMod p b (matMulZMod p b T₂' (projLin g₂).2) = true ∧
          g₂.1 = modelTransPerm p m (p ^ m) hp rfl v₂ *
            modelLinPerm p c b (p ^ m) hp rfl (projLin g₂).1 (projLin g₂).2 T₂' := by
        have h := hlin g₂.1 g₂.2
        exact ⟨h.choose, h.choose_spec.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose_spec⟩
      have hlin_eq : modelLinPerm p c b (p ^ m) hp rfl (projLin g₁).1 (projLin g₁).2 T₁' =
          modelLinPerm p c b (p ^ m) hp rfl (projLin g₂).1 (projLin g₂).2 T₂' := by
        apply Equiv.ext; intro x; obtain ⟨v, rfl⟩ := e.surjective x
        have ha1 := modelLinPerm_apply_vec (by omega) hb hp rfl (projLin g₁).1 (projLin g₁).2 T₁' h11 h12 v
        have ha2 := modelLinPerm_apply_vec (by omega) hb hp rfl (projLin g₂).1 (projLin g₂).2 T₂' h21 h22 v
        simp only [finCongr_refl, Equiv.refl_apply] at ha1 ha2
        rw [ha1, ha2, heq]
      have hmem_KV : g₁ * g₂⁻¹ ∈ KV := by
        change ∃ w, g₁.1 * g₂.1⁻¹ = modelTransPerm p m (p ^ m) hp rfl w
        refine ⟨v₁ - v₂, ?_⟩
        rw [hg1, hg2, hlin_eq, mul_inv_rev, ← mul_assoc, mul_assoc (modelTransPerm _ _ _ _ _ v₁),
          mul_inv_cancel, mul_one]
        have hinv : (modelTransPerm p m (p ^ m) hp rfl v₂)⁻¹ = modelTransPerm p m (p ^ m) hp rfl (-v₂) := by
          apply inv_eq_iff_mul_eq_one.2
          rw [← modelTransPerm_add, add_neg_cancel, modelTransPerm_zero]
        rw [hinv, ← modelTransPerm_add, sub_eq_add_neg]
      rw [hbot, Subgroup.mem_bot] at hmem_KV
      exact mul_inv_eq_one.1 hmem_KV
    have hcard_G_le : Nat.card G ≤ Nat.factorial c * p ^ (b ^ 2) := by
      have hle := Fintype.card_le_of_injective projLin hproj_inj
      rw [← Nat.card_eq_fintype_card] at hle
      simpa [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, ZMod.card,
        pow_two, pow_mul] using hle
    have hcard_G_ge : p ^ m * Nat.card (alternatingGroup (Fin c)) ≤ Nat.card G := by
      have hG_eq : Nat.card G = p ^ m * Nat.card G₀ := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (G₀.subgroupOf G)
        have hsub : Nat.card (G₀.subgroupOf G) = Nat.card G₀ :=
          Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
        change Nat.card G = (G₀.subgroupOf G).index * Nat.card (G₀.subgroupOf G) at h
        rw [hidx_G, hsub] at h; exact h
      have hAc_le_G0 : Nat.card (alternatingGroup (Fin c)) ≤ Nat.card G₀ := by
        let emb : alternatingGroup (Fin c) → G₀ := fun σ =>
          ⟨modelLinPerm p c b (p ^ m) hp rfl σ.1 idB idB, hAc_in_G0 σ.1 σ.2⟩
        have hinj : Function.Injective emb := fun σ₁ σ₂ h =>
          Subtype.ext (hG0_uniq σ₁.1 σ₂.1 idB idB idB idB hidB_ok hidB_ok hidB_ok hidB_ok
            (congrArg Subtype.val h)).1
        have := Fintype.card_le_of_injective emb hinj
        rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at this
      rw [hG_eq]; exact Nat.mul_le_mul_left _ hAc_le_G0
    have hpos_Ac : 0 < Nat.card (alternatingGroup (Fin c)) := Nat.card_pos
    nlinarith
  haveI : MulAction.IsPreprimitive G (Fin (p ^ m)) := hPrim
  have hKV_tr : MulAction.IsPretransitive KV (Fin (p ^ m)) := by
    refine MulAction.IsQuasiPreprimitive.isPretransitive_of_normal (G := G) (X := Fin (p ^ m)) (N := KV) ?_
    intro huniv
    apply hKV_ne_bot; rw [Subgroup.eq_bot_iff_forall]
    intro ⟨t, htG⟩ htKV
    apply Subtype.ext; apply Equiv.ext; intro x
    have hx := (Set.eq_univ_iff_forall.1 huniv x) ⟨⟨t, htG⟩, htKV⟩
    exact hx
  refine ⟨hAc_in_G0, fun v => ?_⟩
  obtain ⟨⟨⟨t, htG⟩, ⟨w, htw⟩⟩, hsm⟩ := MulAction.exists_smul_eq KV (e 0) (e v)
  change t = modelTransPerm p m (p ^ m) hp rfl w at htw
  have hweq : w = v := by
    have ht0 : t (e 0) = e v := hsm
    rw [htw] at ht0
    have htr0 := modelTransPerm_apply p m (p ^ m) hp rfl w 0
    simp only [finCongr_refl, Equiv.refl_apply, add_zero] at htr0
    exact e.injective (htr0.symm.trans ht0)
  rw [← hweq, ← htw]; exact htG

end CertAcVAlgProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA
