import Mathlib

/-!
# Arithmetic of the cost bounds

A program that first prepares its input (cost and output size `≤ K₁ (X + 2)^K₁` in the input size
`X`) and then runs a subroutine of cost `≤ K₂ (Y + 2)^E` in the prepared size `Y` costs at most a
polynomial in `X` with exponent `O(K₁ E)`.

* `add_two_le_two_pow`, `add_two_le_pow_of_le`: `Y + 2 ≤ (X + 2)^(2K₁+1)` for `Y ≤ K₁ (X + 2)^K₁`.
* `pow_comp_le`: `(Y + 2)^E ≤ (X + 2)^((2K₁+2) E)`.
* `poly_add_le`: `K₁ (X+2)^E₁ + K₂ (X+2)^E₂ ≤ (K₁ + K₂) (X+2)^(E₁+E₂)`.
-/

namespace GaloisGroups.E2E

theorem add_two_le_two_pow (K : ℕ) : K + 2 ≤ 2 ^ (K + 1) := by
  induction K with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

theorem one_le_pow_add_two' (X E : ℕ) : 1 ≤ (X + 2) ^ E := Nat.one_le_pow _ _ (by omega)

theorem pow_add_two_mono (X : ℕ) {E E' : ℕ} (h : E ≤ E') : (X + 2) ^ E ≤ (X + 2) ^ E' :=
  Nat.pow_le_pow_right (by omega) h

/-- `Y ≤ K₁ (X + 2)^K₁` gives `Y + 2 ≤ (X + 2)^(2K₁+1)`. -/
theorem add_two_le_pow_of_le {X Y K₁ : ℕ} (hY : Y ≤ K₁ * (X + 2) ^ K₁) :
    Y + 2 ≤ (X + 2) ^ (2 * K₁ + 1) := by
  have h1 : 1 ≤ (X + 2) ^ K₁ := one_le_pow_add_two' X K₁
  have h2 : K₁ + 2 ≤ (X + 2) ^ (K₁ + 1) :=
    (add_two_le_two_pow K₁).trans (Nat.pow_le_pow_left (by omega) _)
  calc Y + 2 ≤ (K₁ + 2) * (X + 2) ^ K₁ := by nlinarith
    _ ≤ (X + 2) ^ (K₁ + 1) * (X + 2) ^ K₁ := Nat.mul_le_mul_right _ h2
    _ = (X + 2) ^ (2 * K₁ + 1) := by rw [← pow_add]; ring_nf

/-- `(Y + 2)^E ≤ (X + 2)^((2K₁+2) E)` for `Y ≤ K₁ (X + 2)^K₁`. -/
theorem pow_comp_le {X Y K₁ : ℕ} (E : ℕ) (hY : Y ≤ K₁ * (X + 2) ^ K₁) :
    (Y + 2) ^ E ≤ (X + 2) ^ ((2 * K₁ + 2) * E) := by
  calc (Y + 2) ^ E ≤ ((X + 2) ^ (2 * K₁ + 1)) ^ E := Nat.pow_le_pow_left (add_two_le_pow_of_le hY) E
    _ = (X + 2) ^ ((2 * K₁ + 1) * E) := by rw [← pow_mul]
    _ ≤ (X + 2) ^ ((2 * K₁ + 2) * E) := pow_add_two_mono X (Nat.mul_le_mul_right _ (by omega))

theorem poly_add_le (X K₁ K₂ E₁ E₂ : ℕ) :
    K₁ * (X + 2) ^ E₁ + K₂ * (X + 2) ^ E₂ ≤ (K₁ + K₂) * (X + 2) ^ (E₁ + E₂) := by
  have h1 := pow_add_two_mono X (Nat.le_add_right E₁ E₂)
  have h2 := pow_add_two_mono X (Nat.le_add_left E₂ E₁)
  nlinarith

end GaloisGroups.E2E
