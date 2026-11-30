import GaloisGroups.E2E.Classical.QuadFormsAction

/-!
# Counting in the model of family (Q)

`V = 𝔽₂^d × 𝔽₂^d` with `B = stdSympF2 d` and `Q₀(x) = Σ x₁ᵢ x₂ᵢ` (WP-5's `V2`, `Q0`). The forms of
`Ω^ε` are `Q₀ + λ_r` with `Q₀(r) = c` (`c = 0` for `ε = 1`, `c = 1` for `ε = -1`), WP-5's
`omegaPlusEquiv`, `omegaMinusEquiv`.

Character sums with `χ(a) = (-1)^a`: `Σ_a χ(B(v, a)) = 0` for `v ≠ 0` (`sum_chi_B`), and
`Σ_a χ(Q₀(a) + B(v, a)) = χ(Q₀(v)) 2^d` (`sum_chi_Q0_B`). From them, the sets
`{a : Q₀(a) = c, B(v, a) = κ}` are nonempty for `v ≠ 0`, `d ≥ 2` (`exists_one`), and
`{a : Q₀(a) = c, B(v, a) = κ₁, B(w, a) = κ₂}` for `v, w, v + w ≠ 0`, `d ≥ 3` (`exists_two`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d : ℕ}

theorem B_comm (x y : V2 d) : stdSympF2 d x y = stdSympF2 d y x := by
  simp only [stdSympF2]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem B_zero_left (x : V2 d) : stdSympF2 d 0 x = 0 := by simp [stdSympF2]

theorem B_zero_right (x : V2 d) : stdSympF2 d x 0 = 0 := by simp [stdSympF2]

theorem Q0_zero : Q0 d 0 = 0 := by simp [Q0]

theorem add_self_V2 (x : V2 d) : x + x = 0 := by
  ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply] <;> exact CharTwo.add_self_eq_zero _

theorem neg_V2 (x : V2 d) : -x = x := neg_eq_of_add_eq_zero_left (add_self_V2 x)

theorem sub_V2 (x y : V2 d) : x - y = x + y := by rw [sub_eq_add_neg, neg_V2]

theorem eq_of_add_eq_zero_V2 {x y : V2 d} (h : x + y = 0) : x = y := by
  rw [← sub_eq_zero, sub_V2]; exact h

theorem chi_one_add (a : ZMod 2) : chi (a + 1) = - chi a := by
  fin_cases a <;> rfl

theorem chi_ge (a : ZMod 2) : -1 ≤ chi a := by
  fin_cases a <;> decide

/-- `1_{a = b} · 2 = 1 + χ(a + b)`. -/
theorem two_ind (a b : ZMod 2) : (if a = b then (2 : ℤ) else 0) = 1 + chi (a + b) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem exists_B_one {v : V2 d} (hv : v ≠ 0) : ∃ t, stdSympF2 d v t = 1 := by
  by_contra h
  push Not at h
  apply hv
  apply B_nondeg
  intro x
  rw [B_zero_left]
  rcases zmod2_cases (stdSympF2 d v x) with h' | h'
  · exact h'
  · exact absurd h' (h x)

/-- `Σ_a χ(B(v, a)) = 0` for `v ≠ 0`. -/
theorem sum_chi_B {v : V2 d} (hv : v ≠ 0) : ∑ a : V2 d, chi (stdSympF2 d v a) = 0 := by
  obtain ⟨t, ht⟩ := exists_B_one hv
  have h := Equiv.sum_comp (Equiv.addRight t) (fun a => chi (stdSympF2 d v a))
  simp only [Equiv.coe_addRight, B_add_right, ht, chi_one_add, Finset.sum_neg_distrib] at h
  linarith

/-- `Σ_a χ(Q₀(a) + B(v, a)) = χ(Q₀(v)) · 2^d`. -/
theorem sum_chi_Q0_B (v : V2 d) :
    ∑ a : V2 d, chi (Q0 d a + stdSympF2 d v a) = chi (Q0 d v) * 2 ^ d := by
  have key : ∀ a, Q0 d a + stdSympF2 d v a = Q0 d (a + v) + Q0 d v := fun a => by
    rw [Q0_polar, B_comm a v]
    generalize Q0 d a = x
    generalize Q0 d v = y
    generalize stdSympF2 d v a = z
    revert x y z
    decide
  simp only [key, chi_add]
  rw [← Finset.sum_mul]
  have hs := Equiv.sum_comp (Equiv.addRight v) (fun a => chi (Q0 d a))
  simp only [Equiv.coe_addRight] at hs
  rw [hs, sum_chi_Q0, mul_comm]

theorem sum_chi_const (f : V2 d → ZMod 2) (c : ZMod 2) :
    ∑ a : V2 d, chi (f a + c) = chi c * ∑ a : V2 d, chi (f a) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [chi_add, mul_comm]

theorem card_V2_int : (∑ _a : V2 d, (1 : ℤ)) = 4 ^ d := by
  rw [Finset.sum_const, Finset.card_univ, card_V2]; simp

/-- `{a : Q₀(a) = c, B(v, a) = κ}` is nonempty (`v ≠ 0`, `d ≥ 2`). -/
theorem exists_one (hd : 2 ≤ d) {v : V2 d} (hv : v ≠ 0) (c κ : ZMod 2) :
    ∃ a, Q0 d a = c ∧ stdSympF2 d v a = κ := by
  by_contra h
  push Not at h
  have h0 : ∑ a : V2 d, (if Q0 d a = c then (2 : ℤ) else 0) *
      (if stdSympF2 d v a = κ then (2 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      by_cases ha : Q0 d a = c
      · rw [if_neg (h a ha), mul_zero]
      · rw [if_neg ha, zero_mul]
  simp only [two_ind] at h0
  have e : ∀ a : V2 d, (1 + chi (Q0 d a + c)) * (1 + chi (stdSympF2 d v a + κ)) =
      1 + chi (Q0 d a + c) + chi (stdSympF2 d v a + κ) +
        chi (c + κ) * chi (Q0 d a + stdSympF2 d v a) := fun a => by
    have x1 : chi (Q0 d a + c) * chi (stdSympF2 d v a + κ) =
        chi (c + κ) * chi (Q0 d a + stdSympF2 d v a) := by
      rw [← chi_add, ← chi_add]; congr 1; ring
    linear_combination x1
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
  rw [card_V2_int, sum_chi_const, sum_chi_const, sum_chi_Q0, sum_chi_B hv, sum_chi_Q0_B] at h0
  have h1 := chi_ge c
  have h2 := chi_ge (c + κ)
  have h3 := chi_ge (Q0 d v)
  have hc1 : chi c ≤ 1 := by fin_cases c <;> decide
  have hc2 : chi (c + κ) * chi (Q0 d v) ≥ -1 := by
    generalize c + κ = x; generalize Q0 d v = y; fin_cases x <;> fin_cases y <;> decide
  have h4 : (4 : ℤ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have h5 : (4 : ℤ) ≤ 2 ^ d := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  nlinarith

/-- `{a : Q₀(a) = c, B(v, a) = κ₁, B(w, a) = κ₂}` is nonempty (`v, w, v + w ≠ 0`, `d ≥ 3`). -/
theorem exists_two (hd : 3 ≤ d) {v w : V2 d} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v + w ≠ 0)
    (c κ₁ κ₂ : ZMod 2) :
    ∃ a, Q0 d a = c ∧ stdSympF2 d v a = κ₁ ∧ stdSympF2 d w a = κ₂ := by
  by_contra h
  push Not at h
  have h0 : ∑ a : V2 d, (if Q0 d a = c then (2 : ℤ) else 0) *
      (if stdSympF2 d v a = κ₁ then (2 : ℤ) else 0) *
      (if stdSympF2 d w a = κ₂ then (2 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      by_cases ha : Q0 d a = c
      · by_cases hb : stdSympF2 d v a = κ₁
        · rw [if_neg (h a ha hb), mul_zero]
        · rw [if_neg hb, mul_zero, zero_mul]
      · rw [if_neg ha, zero_mul, zero_mul]
  simp only [two_ind] at h0
  have hBvw : ∀ a, stdSympF2 d v a + stdSympF2 d w a = stdSympF2 d (v + w) a := fun a =>
    (B_add_left v w a).symm
  have e : ∀ a : V2 d, (1 + chi (Q0 d a + c)) * (1 + chi (stdSympF2 d v a + κ₁)) *
      (1 + chi (stdSympF2 d w a + κ₂)) =
      1 + chi (Q0 d a + c) + chi (stdSympF2 d v a + κ₁) + chi (stdSympF2 d w a + κ₂) +
        chi (c + κ₁) * chi (Q0 d a + stdSympF2 d v a) +
        chi (c + κ₂) * chi (Q0 d a + stdSympF2 d w a) +
        chi (κ₁ + κ₂) * chi (stdSympF2 d (v + w) a) +
        chi (c + κ₁ + κ₂) * chi (Q0 d a + stdSympF2 d (v + w) a) := fun a => by
    have x1 : chi (Q0 d a + c) * chi (stdSympF2 d v a + κ₁) =
        chi (c + κ₁) * chi (Q0 d a + stdSympF2 d v a) := by
      rw [← chi_add, ← chi_add]; congr 1; ring
    have x2 : chi (Q0 d a + c) * chi (stdSympF2 d w a + κ₂) =
        chi (c + κ₂) * chi (Q0 d a + stdSympF2 d w a) := by
      rw [← chi_add, ← chi_add]; congr 1; ring
    have x3 : chi (stdSympF2 d v a + κ₁) * chi (stdSympF2 d w a + κ₂) =
        chi (κ₁ + κ₂) * chi (stdSympF2 d (v + w) a) := by
      rw [← chi_add, ← chi_add, ← hBvw]; congr 1; ring
    have x4 : chi (Q0 d a + c) * chi (stdSympF2 d v a + κ₁) * chi (stdSympF2 d w a + κ₂) =
        chi (c + κ₁ + κ₂) * chi (Q0 d a + stdSympF2 d (v + w) a) := by
      rw [← chi_add, ← chi_add, ← chi_add, ← hBvw]; congr 1; ring
    linear_combination x1 + x2 + x3 + x4
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
  rw [card_V2_int, sum_chi_const, sum_chi_const, sum_chi_const, sum_chi_Q0, sum_chi_B hv,
    sum_chi_B hw, sum_chi_B hvw, sum_chi_Q0_B, sum_chi_Q0_B, sum_chi_Q0_B] at h0
  have hb : ∀ x y : ZMod 2, chi x * chi y ≥ -1 := by decide
  have hc1 : chi c ≥ -1 := chi_ge c
  have g1 := hb (c + κ₁) (Q0 d v)
  have g2 := hb (c + κ₂) (Q0 d w)
  have g3 := hb (c + κ₁ + κ₂) (Q0 d (v + w))
  have h4 : (4 : ℤ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have h5 : (8 : ℤ) ≤ 2 ^ d := by
    calc (8 : ℤ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  nlinarith

end GaloisGroups.E2E.Geometry
