import GaloisGroups.E2E.Geometry.QModel

/-!
# Family (Q): three linear conditions and a quadric (character sums)

`exists_three`: for `v₁, v₂, v₃` with all nonzero `𝔽₂`-combinations nonzero and `d ≥ 4`, the set
`{a : Q₀(a) = c, B(v_i, a) = κ_i}` is nonempty. The expansion is the one of `exists_two`, with
the sixteen terms of `(1 + χ(Q₀ a + c)) ∏ (1 + χ(B(v_i, a) + κ_i))`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d : ℕ}

theorem exists_three (hd : 4 ≤ d) {v₁ v₂ v₃ : V2 d} (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0) (h3 : v₃ ≠ 0)
    (h12 : v₁ + v₂ ≠ 0) (h13 : v₁ + v₃ ≠ 0) (h23 : v₂ + v₃ ≠ 0) (h123 : v₁ + v₂ + v₃ ≠ 0)
    (c κ₁ κ₂ κ₃ : ZMod 2) :
    ∃ a, Q0 d a = c ∧ stdSympF2 d v₁ a = κ₁ ∧ stdSympF2 d v₂ a = κ₂ ∧ stdSympF2 d v₃ a = κ₃ := by
  by_contra h
  push Not at h
  have h0 : ∑ a : V2 d, (if Q0 d a = c then (2 : ℤ) else 0) *
      (if stdSympF2 d v₁ a = κ₁ then (2 : ℤ) else 0) *
      (if stdSympF2 d v₂ a = κ₂ then (2 : ℤ) else 0) *
      (if stdSympF2 d v₃ a = κ₃ then (2 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      by_cases ha : Q0 d a = c
      · by_cases hb : stdSympF2 d v₁ a = κ₁
        · by_cases hc : stdSympF2 d v₂ a = κ₂
          · have := h a ha hb hc
            simp [this]
          · simp [hc]
        · simp [hb]
      · simp [ha]
  simp only [two_ind] at h0
  have hB12 : ∀ a, stdSympF2 d v₁ a + stdSympF2 d v₂ a = stdSympF2 d (v₁ + v₂) a := fun a =>
    (B_add_left v₁ v₂ a).symm
  have hB13 : ∀ a, stdSympF2 d v₁ a + stdSympF2 d v₃ a = stdSympF2 d (v₁ + v₃) a := fun a =>
    (B_add_left v₁ v₃ a).symm
  have hB23 : ∀ a, stdSympF2 d v₂ a + stdSympF2 d v₃ a = stdSympF2 d (v₂ + v₃) a := fun a =>
    (B_add_left v₂ v₃ a).symm
  have hB123 : ∀ a, stdSympF2 d v₁ a + stdSympF2 d v₂ a + stdSympF2 d v₃ a =
      stdSympF2 d (v₁ + v₂ + v₃) a := fun a => by
    rw [B_add_left, B_add_left]
  have e : ∀ a : V2 d, (1 + chi (Q0 d a + c)) * (1 + chi (stdSympF2 d v₁ a + κ₁)) *
      (1 + chi (stdSympF2 d v₂ a + κ₂)) * (1 + chi (stdSympF2 d v₃ a + κ₃)) =
      1 + chi (Q0 d a + c) + chi (stdSympF2 d v₁ a + κ₁) + chi (stdSympF2 d v₂ a + κ₂) +
        chi (stdSympF2 d v₃ a + κ₃) +
        chi (c + κ₁) * chi (Q0 d a + stdSympF2 d v₁ a) +
        chi (c + κ₂) * chi (Q0 d a + stdSympF2 d v₂ a) +
        chi (c + κ₃) * chi (Q0 d a + stdSympF2 d v₃ a) +
        chi (κ₁ + κ₂) * chi (stdSympF2 d (v₁ + v₂) a) +
        chi (κ₁ + κ₃) * chi (stdSympF2 d (v₁ + v₃) a) +
        chi (κ₂ + κ₃) * chi (stdSympF2 d (v₂ + v₃) a) +
        chi (c + κ₁ + κ₂) * chi (Q0 d a + stdSympF2 d (v₁ + v₂) a) +
        chi (c + κ₁ + κ₃) * chi (Q0 d a + stdSympF2 d (v₁ + v₃) a) +
        chi (c + κ₂ + κ₃) * chi (Q0 d a + stdSympF2 d (v₂ + v₃) a) +
        chi (κ₁ + κ₂ + κ₃) * chi (stdSympF2 d (v₁ + v₂ + v₃) a) +
        chi (c + κ₁ + κ₂ + κ₃) * chi (Q0 d a + stdSympF2 d (v₁ + v₂ + v₃) a) := fun a => by
    have x1 : chi (Q0 d a + c) * chi (stdSympF2 d v₁ a + κ₁) =
        chi (c + κ₁) * chi (Q0 d a + stdSympF2 d v₁ a) := by
      rw [← chi_add, ← chi_add]; congr 1; ring
    have x2 : chi (Q0 d a + c) * chi (stdSympF2 d v₂ a + κ₂) =
        chi (c + κ₂) * chi (Q0 d a + stdSympF2 d v₂ a) := by
      rw [← chi_add, ← chi_add]; congr 1; ring
    have x3 : chi (Q0 d a + c) * chi (stdSympF2 d v₃ a + κ₃) =
        chi (c + κ₃) * chi (Q0 d a + stdSympF2 d v₃ a) := by
      rw [← chi_add, ← chi_add]; congr 1; ring
    have y12 : chi (stdSympF2 d v₁ a + κ₁) * chi (stdSympF2 d v₂ a + κ₂) =
        chi (κ₁ + κ₂) * chi (stdSympF2 d (v₁ + v₂) a) := by
      rw [← chi_add, ← chi_add, ← hB12]; congr 1; ring
    have y13 : chi (stdSympF2 d v₁ a + κ₁) * chi (stdSympF2 d v₃ a + κ₃) =
        chi (κ₁ + κ₃) * chi (stdSympF2 d (v₁ + v₃) a) := by
      rw [← chi_add, ← chi_add, ← hB13]; congr 1; ring
    have y23 : chi (stdSympF2 d v₂ a + κ₂) * chi (stdSympF2 d v₃ a + κ₃) =
        chi (κ₂ + κ₃) * chi (stdSympF2 d (v₂ + v₃) a) := by
      rw [← chi_add, ← chi_add, ← hB23]; congr 1; ring
    have z12 : chi (Q0 d a + c) * chi (stdSympF2 d v₁ a + κ₁) * chi (stdSympF2 d v₂ a + κ₂) =
        chi (c + κ₁ + κ₂) * chi (Q0 d a + stdSympF2 d (v₁ + v₂) a) := by
      rw [← chi_add, ← chi_add, ← chi_add, ← hB12]; congr 1; ring
    have z13 : chi (Q0 d a + c) * chi (stdSympF2 d v₁ a + κ₁) * chi (stdSympF2 d v₃ a + κ₃) =
        chi (c + κ₁ + κ₃) * chi (Q0 d a + stdSympF2 d (v₁ + v₃) a) := by
      rw [← chi_add, ← chi_add, ← chi_add, ← hB13]; congr 1; ring
    have z23 : chi (Q0 d a + c) * chi (stdSympF2 d v₂ a + κ₂) * chi (stdSympF2 d v₃ a + κ₃) =
        chi (c + κ₂ + κ₃) * chi (Q0 d a + stdSympF2 d (v₂ + v₃) a) := by
      rw [← chi_add, ← chi_add, ← chi_add, ← hB23]; congr 1; ring
    have w : chi (stdSympF2 d v₁ a + κ₁) * chi (stdSympF2 d v₂ a + κ₂) *
        chi (stdSympF2 d v₃ a + κ₃) = chi (κ₁ + κ₂ + κ₃) * chi (stdSympF2 d (v₁ + v₂ + v₃) a) := by
      rw [← chi_add, ← chi_add, ← chi_add, ← hB123]; congr 1; ring
    have u : chi (Q0 d a + c) * chi (stdSympF2 d v₁ a + κ₁) * chi (stdSympF2 d v₂ a + κ₂) *
        chi (stdSympF2 d v₃ a + κ₃) =
        chi (c + κ₁ + κ₂ + κ₃) * chi (Q0 d a + stdSympF2 d (v₁ + v₂ + v₃) a) := by
      rw [← chi_add, ← chi_add, ← chi_add, ← chi_add, ← hB123]; congr 1; ring
    linear_combination x1 + x2 + x3 + y12 + y13 + y23 + z12 + z13 + z23 + w + u
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum] at h0
  rw [card_V2_int, sum_chi_const, sum_chi_const, sum_chi_const, sum_chi_const, sum_chi_Q0,
    sum_chi_B h1, sum_chi_B h2, sum_chi_B h3, sum_chi_B h12, sum_chi_B h13, sum_chi_B h23,
    sum_chi_B h123, sum_chi_Q0_B, sum_chi_Q0_B, sum_chi_Q0_B, sum_chi_Q0_B, sum_chi_Q0_B,
    sum_chi_Q0_B, sum_chi_Q0_B] at h0
  have hb : ∀ x y : ZMod 2, chi x * chi y ≥ -1 := by decide
  have hc1 : chi c ≥ -1 := chi_ge c
  have g1 := hb (c + κ₁) (Q0 d v₁)
  have g2 := hb (c + κ₂) (Q0 d v₂)
  have g3 := hb (c + κ₃) (Q0 d v₃)
  have g12 := hb (c + κ₁ + κ₂) (Q0 d (v₁ + v₂))
  have g13 := hb (c + κ₁ + κ₃) (Q0 d (v₁ + v₃))
  have g23 := hb (c + κ₂ + κ₃) (Q0 d (v₂ + v₃))
  have g123 := hb (c + κ₁ + κ₂ + κ₃) (Q0 d (v₁ + v₂ + v₃))
  have h4 : (4 : ℤ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have h5 : (16 : ℤ) ≤ 2 ^ d := by
    calc (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  nlinarith

end GaloisGroups.E2E.Geometry