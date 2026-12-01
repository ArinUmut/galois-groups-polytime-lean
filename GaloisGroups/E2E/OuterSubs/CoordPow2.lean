import GaloisGroups.E2E.OuterSubs.RecognitionExactY

/-!
# The power-of-two test in the `(Y2)` and `(Q)` branches

The dispatcher distinguishes `(Y2)` (`n = 2^m`) from `(Q)` (`n = 2^{d-1}(2^d ± 1)`) by
`isPow2 n`. These two lemmas extract the test from the family data.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- **`(Y2)` has `n` a power of two.** -/
theorem isPow2_of_y2 {n m : ℕ} [NeZero n] {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = 2) (ι : Fin n ≃ (Fin m → K)) (hm : 1 ≤ m) :
    isPow2 n = true := by
  have hn : n = 2 ^ m := by
    rw [← Nat.card_fin n, Nat.card_congr ι, Nat.card_fun, hK]
    simp
  unfold isPow2
  rw [hn, Nat.log_pow (by norm_num)]
  simp

/-- **`(Q)` has `n` not a power of two.** -/
theorem isPow2_Q {n d : ℕ} [NeZero n] {ε : ℤ}
    (hQF : QuadFormFacts) (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε) : isPow2 n = false := by
  have hcardn : n = Nat.card (OmegaEps (stdSympF2 d) d ε) := by
    rw [← Nat.card_congr ι]
    simp
  unfold isPow2
  simp only [decide_eq_false_iff_not]
  intro hp
  obtain ⟨hp1, hp2, -⟩ := hQF d (by omega)
  have h2d : 8 ≤ 2 ^ d := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ d)
  have hev : 2 ^ d % 2 = 0 := by
    have : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    omega
  rcases hε with rfl | rfl
  · rw [hp1] at hcardn
    exact not_pow2_of_odd_factor (a := 2 ^ (d - 1)) (b := 2 ^ d + 1) (j := Nat.log 2 n)
      (by positivity) (by omega) (by omega) (by rw [hp, hcardn])
  · rw [hp2] at hcardn
    exact not_pow2_of_odd_factor (a := 2 ^ (d - 1)) (b := 2 ^ d - 1) (j := Nat.log 2 n)
      (by positivity) (by omega) (by omega) (by rw [hp, hcardn])

end GaloisGroups.E2E.OuterSubs
