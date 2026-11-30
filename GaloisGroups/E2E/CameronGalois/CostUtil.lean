import Mathlib
import GaloisGroups.E2E.CameronGalois.SLPCost
import GaloisGroups.E2E.Cameron.Branch

/-!
# Arithmetic for the cost of Algorithm 3.7

* `IsPolyB Φ`: `Φ T ≤ K T^K` for `T ≥ 1`, with a uniform `K`; closed under constants, the identity,
  sums, products, powers and `x ↦ K (x + 2)^K` (`IsPolyB.add`, …, `IsPolyB.rf`), and under pointwise
  domination (`IsPolyB.of_le`).
* `polySize_ge`: `n + 1 ≤ polySize f`.
* `card_eq_choose_pow`, `m_le_card`, `two_pow_le_card`, `r_le_card`: a product structure on
  `n` points has `n = C(m, k)^r`, so `m, 2^r, r ≤ n` (for `1 ≤ k`, `2k < m`, `m ≥ 5`, `r ≥ 1`).
* `two_pow_mul_factorial_le`: `2^r ≤ n` gives `2^r r! ≤ n^{log₂ log₂ n + 2}`.
-/

namespace GaloisGroups

open Polynomial E2E

/-- `Φ` is bounded by `K T^K` for `T ≥ 1`. -/
def IsPolyB (Φ : ℕ → ℕ) : Prop := ∃ K, ∀ T, 1 ≤ T → Φ T ≤ K * T ^ K

namespace IsPolyB

theorem const (c : ℕ) : IsPolyB fun _ => c :=
  ⟨c, fun T hT => by
    have := Nat.one_le_pow c T hT
    nlinarith⟩

theorem id : IsPolyB fun T => T :=
  ⟨1, fun T _ => by simp⟩

theorem add {Φ Ψ : ℕ → ℕ} (h₁ : IsPolyB Φ) (h₂ : IsPolyB Ψ) : IsPolyB fun T => Φ T + Ψ T := by
  obtain ⟨K₁, h₁⟩ := h₁
  obtain ⟨K₂, h₂⟩ := h₂
  refine ⟨K₁ + K₂, fun T hT => ?_⟩
  have a := h₁ T hT
  have b := h₂ T hT
  have c₁ : T ^ K₁ ≤ T ^ (K₁ + K₂) := Nat.pow_le_pow_right hT (by omega)
  have c₂ : T ^ K₂ ≤ T ^ (K₁ + K₂) := Nat.pow_le_pow_right hT (by omega)
  have d₁ := Nat.mul_le_mul_left K₁ c₁
  have d₂ := Nat.mul_le_mul_left K₂ c₂
  dsimp only
  rw [Nat.add_mul]
  omega

theorem mul {Φ Ψ : ℕ → ℕ} (h₁ : IsPolyB Φ) (h₂ : IsPolyB Ψ) : IsPolyB fun T => Φ T * Ψ T := by
  obtain ⟨K₁, h₁⟩ := h₁
  obtain ⟨K₂, h₂⟩ := h₂
  refine ⟨K₁ * K₂ + K₁ + K₂, fun T hT => ?_⟩
  calc Φ T * Ψ T ≤ (K₁ * T ^ K₁) * (K₂ * T ^ K₂) := Nat.mul_le_mul (h₁ T hT) (h₂ T hT)
    _ = (K₁ * K₂) * T ^ (K₁ + K₂) := by ring
    _ ≤ (K₁ * K₂ + K₁ + K₂) * T ^ (K₁ * K₂ + K₁ + K₂) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hT (by omega))

theorem pow {Φ : ℕ → ℕ} (h : IsPolyB Φ) (k : ℕ) : IsPolyB fun T => Φ T ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa [pow_succ] using ih.mul h

theorem of_le {Φ Ψ : ℕ → ℕ} (h : IsPolyB Ψ) (hle : ∀ T, 1 ≤ T → Φ T ≤ Ψ T) : IsPolyB Φ := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, fun T hT => (hle T hT).trans (hK T hT)⟩

/-- Composition with a contract bound `x ↦ K (x + 2)^K`. -/
theorem rf {Φ : ℕ → ℕ} (h : IsPolyB Φ) (K : ℕ) : IsPolyB fun T => K * (Φ T + 2) ^ K :=
  (const K).mul ((h.add (const 2)).pow K)

theorem mono {K : ℕ} {T T' : ℕ} (hT : 1 ≤ T) (h : T ≤ T') : K * T ^ K ≤ K * T' ^ K :=
  Nat.mul_le_mul_left K (Nat.pow_le_pow_left h K)

end IsPolyB

/-- The contract bound `K (x + 2)^K`. -/
def cbd (K x : ℕ) : ℕ := K * (x + 2) ^ K

theorem cbd_mono (K : ℕ) {x y : ℕ} (h : x ≤ y) : cbd K x ≤ cbd K y :=
  Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) K)

theorem cbd_le_cbd {K K' x : ℕ} (h : K ≤ K') : cbd K x ≤ cbd K' x :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (by omega) h)

theorem IsPolyB.cbd {Φ : ℕ → ℕ} (h : IsPolyB Φ) (K : ℕ) : IsPolyB fun T => GaloisGroups.cbd K (Φ T) :=
  h.rf K

/-! ### Sizes -/

theorem polySize_ge (f : ℤ[X]) : f.natDegree + 1 ≤ polySize f := by
  unfold polySize
  have := Finset.card_nsmul_le_sum (Finset.range (f.natDegree + 1))
    (fun i => bitLen (f.coeff i)) 1 (fun i _ => by unfold bitLen; omega)
  simpa using this

theorem inSize_ge (f : ℤ[X]) (a : List (ℚ × ℚ)) : f.natDegree + 2 ≤ inSize f a := by
  unfold inSize approxListSize
  have := polySize_ge f
  omega

/-! ### The parameters of a product structure -/

section

variable {N : ℕ} {Γ : SimpleGraph (Fin N)} (S : ProductStructure Γ)

theorem card_eq_choose_pow : N = (S.m.choose S.k) ^ S.r := by
  have := Fintype.card_congr S.ι.toEquiv
  simpa [Fintype.card_fun, Fintype.card_finset_len] using this

variable {S} (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r)
include hk hm h5 hr

theorem m_le_card : S.m ≤ N :=
  ((choose_ge_self hk hm).trans (Nat.le_self_pow (by omega) _)).trans (card_eq_choose_pow S).symm.le

theorem two_pow_le_card : 2 ^ S.r ≤ N :=
  ((Nat.pow_le_pow_left (by norm_num) _).trans (five_pow_le h5 hk hm)).trans
    (card_eq_choose_pow S).symm.le

theorem r_le_card : S.r ≤ N :=
  (Nat.lt_two_pow_self).le.trans (two_pow_le_card hk hm h5 hr)

end

/-- `2^r ≤ n` gives `2^r r! ≤ n^{log₂ log₂ n + 2}`. -/
theorem two_pow_mul_factorial_le {r n : ℕ} (h : 2 ^ r ≤ n) :
    2 ^ r * r.factorial ≤ n ^ (Nat.log 2 (Nat.log 2 n) + 2) := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := r); omega
  set L := Nat.log 2 n with hL
  have hrL : r ≤ L := Nat.le_log_of_pow_le (by norm_num) h
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn
  have hfac : r.factorial ≤ L ^ L := by
    rcases Nat.eq_zero_or_pos L with h0 | hpos
    · have : r = 0 := by omega
      subst this
      simp [h0]
    · calc r.factorial ≤ r ^ r := Nat.factorial_le_pow r
        _ ≤ L ^ r := Nat.pow_le_pow_left hrL r
        _ ≤ L ^ L := Nat.pow_le_pow_right hpos hrL
  have hLL : L ^ L ≤ n ^ (Nat.log 2 L + 1) := by
    calc L ^ L ≤ (2 ^ (Nat.log 2 L + 1)) ^ L :=
          Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) L).le L
      _ = (2 ^ L) ^ (Nat.log 2 L + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ n ^ (Nat.log 2 L + 1) := Nat.pow_le_pow_left h2L _
  calc 2 ^ r * r.factorial ≤ n * n ^ (Nat.log 2 L + 1) := Nat.mul_le_mul h (hfac.trans hLL)
    _ = n ^ (Nat.log 2 L + 2) := by ring

end GaloisGroups
