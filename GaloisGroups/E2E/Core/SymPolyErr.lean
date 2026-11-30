import Mathlib
import GaloisGroups.E2E.Core.PolyProd
import GaloisGroups.E2E.Precision.ErrorProp

/-!
# Error analysis for the integer polynomial of a family of expressions (B.6–B.8)

For `E ∈ ℤ[X_1, …, X_n]` with `Δ = mvSize E`, roots bounded by `R ≥ 1` and approximations within
`δ ≤ 1`:

* `norm_aeval_le`: `|E(x)| ≤ 4^Δ R^Δ`;
* `norm_aeval_sub_le`: `|E(y) - E(x)| ≤ δ Δ² 2^Δ (R + 1)^Δ`;
* `rounding_condition`: with `R = 2^s`, values bounded by `B = 2^{Δ(s+2)}` and errors at most
  `δ = 2^{-P} 2^{Δ(s+4)}` for `P = symExp M Δ s`, the product `∏_{j<M} (X - e'_j)` rounds to the
  integer polynomial: `(1 + (B + δ))^M - (1 + B)^M < 1/2`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {n : ℕ}

/-- `E` with complex coefficients. -/
abbrev mvC (E : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin n) ℂ := E.map (Int.castRingHom ℂ)

theorem aeval_eq_eval_mvC (E : MvPolynomial (Fin n) ℤ) (x : Fin n → ℂ) :
    MvPolynomial.aeval x E = MvPolynomial.eval x (mvC E) := by
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  congr 1

theorem support_mvC (E : MvPolynomial (Fin n) ℤ) : (mvC E).support = E.support :=
  MvPolynomial.support_map_of_injective _ (Int.castRingHom ℂ).injective_int

theorem norm_coeff_mvC (E : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) :
    ‖(mvC E).coeff d‖ ≤ 2 ^ bitLen (E.coeff d) := by
  rw [MvPolynomial.coeff_map, eq_intCast, Complex.norm_intCast]
  exact abs_int_le_two_pow_bitLen _

theorem deg_le_mvSize (E : MvPolynomial (Fin n) ℤ) {d : Fin n →₀ ℕ} (hd : d ∈ E.support) :
    (d.sum fun _ k => k) ≤ mvSize E := by
  have := sum_le_mvSize E hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  omega

theorem bitLen_le_mvSize (E : MvPolynomial (Fin n) ℤ) {d : Fin n →₀ ℕ} (hd : d ∈ E.support) :
    bitLen (E.coeff d) ≤ mvSize E := by
  have := sum_le_mvSize E hd; omega

theorem norm_prod_pow_le {x : Fin n → ℂ} {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R)
    (d : Fin n →₀ ℕ) : ‖d.prod fun i k => x i ^ k‖ ≤ R ^ (d.sum fun _ k => k) := by
  rw [Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine (Finset.norm_prod_le _ _).trans ?_
  gcongr with i hi
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

/-- `|E(x)| ≤ 4^Δ R^Δ`. -/
theorem norm_aeval_le (E : MvPolynomial (Fin n) ℤ) {x : Fin n → ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) : ‖MvPolynomial.aeval x E‖ ≤ 4 ^ mvSize E * R ^ mvSize E := by
  rw [aeval_eq_eval_mvC, MvPolynomial.eval_eq, support_mvC]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ d ∈ E.support, ‖(mvC E).coeff d * d.prod (fun i k => x i ^ k)‖ ≤
      2 ^ mvSize E * R ^ mvSize E := by
    intro d hd
    rw [norm_mul]
    refine mul_le_mul ((norm_coeff_mvC E d).trans (pow_le_pow_right₀ (by norm_num)
      (bitLen_le_mvSize E hd))) ((norm_prod_pow_le (by linarith) hx d).trans
      (pow_le_pow_right₀ hR (deg_le_mvSize E hd))) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (E.support.card : ℝ) ≤ 2 ^ mvSize E := by
    have := card_support_le_mvSize E
    have h2 : (mvSize E : ℝ) < 2 ^ mvSize E := by exact_mod_cast Nat.lt_two_pow_self
    have : (E.support.card : ℝ) ≤ mvSize E := by exact_mod_cast this
    linarith
  have e : (4 : ℝ) ^ mvSize E = 2 ^ mvSize E * 2 ^ mvSize E := by
    rw [← mul_pow]; norm_num
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem pow_sub_pow_le' {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    (R + δ) ^ k - R ^ k ≤ k * δ * (R + 1) ^ k := by
  rcases k with _ | k
  · simp
  · have h := pow_succ_sub_pow_succ_le (x := R + δ) (y := R) hR (by linarith) k
    have h2 : (R + δ) ^ k ≤ (R + 1) ^ (k + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    calc (R + δ) ^ (k + 1) - R ^ (k + 1) ≤ (k + 1) * (R + δ - R) * (R + δ) ^ k := h
      _ ≤ ((k + 1 : ℕ) : ℝ) * δ * (R + 1) ^ (k + 1) := by
        push_cast
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `|E(y) - E(x)| ≤ δ Δ² 2^Δ (R + 1)^Δ`. -/
theorem norm_aeval_sub_le (E : MvPolynomial (Fin n) ℤ) {x y : Fin n → ℂ} {R δ : ℝ}
    (hR : 1 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hx : ∀ i, ‖x i‖ ≤ R)
    (hxy : ∀ i, ‖y i - x i‖ ≤ δ) :
    ‖MvPolynomial.aeval y E - MvPolynomial.aeval x E‖ ≤
      δ * (mvSize E ^ 2 * 2 ^ mvSize E * (R + 1) ^ mvSize E) := by
  rw [aeval_eq_eval_mvC, aeval_eq_eval_mvC]
  refine (norm_eval_sub_eval_le (mvC E) x y (by linarith) hδ hx hxy).trans ?_
  unfold majorant
  rw [support_mvC, ← Finset.sum_sub_distrib]
  set Δ := mvSize E
  have hterm : ∀ d ∈ E.support, ‖(mvC E).coeff d‖ * (R + δ) ^ (d.sum fun _ k => k) -
      ‖(mvC E).coeff d‖ * R ^ (d.sum fun _ k => k) ≤ δ * (Δ * 2 ^ Δ * (R + 1) ^ Δ) := by
    intro d hd
    rw [← mul_sub]
    have h1 := pow_sub_pow_le' (R := R) (by linarith) hδ hδ1 (d.sum fun _ k => k)
    have h2 : ((d.sum fun _ k => k : ℕ) : ℝ) ≤ Δ := by exact_mod_cast deg_le_mvSize E hd
    have h3 : (R + 1) ^ (d.sum fun _ k => k) ≤ (R + 1) ^ Δ :=
      pow_le_pow_right₀ (by linarith) (deg_le_mvSize E hd)
    have h4 : ‖(mvC E).coeff d‖ ≤ 2 ^ Δ := (norm_coeff_mvC E d).trans
      (pow_le_pow_right₀ (by norm_num) (bitLen_le_mvSize E hd))
    have h5 : (R + δ) ^ (d.sum fun _ k => k) - R ^ (d.sum fun _ k => k) ≤ Δ * δ * (R + 1) ^ Δ :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 hδ) h3 (by positivity) (by positivity))
    have h6 : 0 ≤ (R + δ) ^ (d.sum fun _ k => k) - R ^ (d.sum fun _ k => k) :=
      sub_nonneg.2 (pow_le_pow_left₀ (by linarith) (by linarith) _)
    calc ‖(mvC E).coeff d‖ * ((R + δ) ^ (d.sum fun _ k => k) - R ^ (d.sum fun _ k => k))
        ≤ 2 ^ Δ * (Δ * δ * (R + 1) ^ Δ) := mul_le_mul h4 h5 h6 (by positivity)
      _ = δ * (Δ * 2 ^ Δ * (R + 1) ^ Δ) := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (E.support.card : ℝ) ≤ Δ := by exact_mod_cast card_support_le_mvSize E
  calc (E.support.card : ℝ) * (δ * (Δ * 2 ^ Δ * (R + 1) ^ Δ))
      ≤ Δ * (δ * (Δ * 2 ^ Δ * (R + 1) ^ Δ)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = δ * (Δ ^ 2 * 2 ^ Δ * (R + 1) ^ Δ) := by ring

/-! ### The rounding condition -/

/-- The precision exponent for `M` expressions of total size `Δ` and input size `s`. -/
def symExp (M Δ s : ℕ) : ℕ := (M + 1) * (Δ * (s + 2) + 3) + Δ * (s + 4) + 2

theorem sq_two_pow_le (Δ : ℕ) : ((Δ : ℝ) ^ 2) ≤ 2 ^ (2 * Δ) := by
  have h : (Δ : ℝ) ≤ 2 ^ Δ := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (Δ : ℝ) ^ 2 ≤ (2 ^ Δ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 2 ^ (2 * Δ) := by rw [← pow_mul, mul_comm]

/-- With `R = 2^s` and `δ ≤ 2^{-P}`, `P ≥ symExp M Δ s`: the error bound of `norm_aeval_sub_le` is
at most `2^{-P} 2^{Δ(s+4)}`. -/
theorem err_le (Δ s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ * ((Δ : ℝ) ^ 2 * 2 ^ Δ * (2 ^ s + 1) ^ Δ) ≤ δ * 2 ^ (Δ * (s + 4)) := by
  apply mul_le_mul_of_nonneg_left _ hδ
  have h1 := sq_two_pow_le Δ
  have h2 : ((2 : ℝ) ^ s + 1) ^ Δ ≤ (2 ^ (s + 1)) ^ Δ := by
    apply pow_le_pow_left₀ (by positivity)
    rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num); linarith
  calc (Δ : ℝ) ^ 2 * 2 ^ Δ * (2 ^ s + 1) ^ Δ ≤ 2 ^ (2 * Δ) * 2 ^ Δ * (2 ^ (s + 1)) ^ Δ := by
        gcongr
    _ = 2 ^ (Δ * (s + 4)) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring

/-- **The rounding condition.** -/
theorem rounding_condition (M Δ s P : ℕ) (hP : symExp M Δ s ≤ P) :
    (1 + ((2 : ℝ) ^ (Δ * (s + 2)) + ((2 : ℝ) ^ P)⁻¹ * 2 ^ (Δ * (s + 4)))) ^ M -
      (1 + (2 : ℝ) ^ (Δ * (s + 2))) ^ M < 1 / 2 := by
  set B : ℝ := 2 ^ (Δ * (s + 2))
  set δ : ℝ := ((2 : ℝ) ^ P)⁻¹ * 2 ^ (Δ * (s + 4))
  have hB : 0 ≤ B := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  -- `δ = 2^{-(P - Δ(s+4))}`
  have hP1 : Δ * (s + 4) ≤ P := le_trans (by unfold symExp; omega) hP
  have hδeq : δ = ((2 : ℝ) ^ (P - Δ * (s + 4)))⁻¹ := by
    have : (2 : ℝ) ^ P = 2 ^ (P - Δ * (s + 4)) * 2 ^ (Δ * (s + 4)) := by
      rw [← pow_add, Nat.sub_add_cancel hP1]
    simp only [δ]; rw [this, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hδ1 : δ ≤ 1 := by rw [hδeq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine lt_of_le_of_lt (one_add_pow_sub_le hB hδ0 hδ1 M) ?_
  -- `M δ (2 + B)^{M-1} ≤ 2^M δ 2^{(Δ(s+2)+2) M}`
  have h2B : 2 + B ≤ 2 ^ (Δ * (s + 2) + 2) := by
    have : (1 : ℝ) ≤ B := one_le_pow₀ (by norm_num)
    rw [pow_add]; simp only [B]; nlinarith
  have hM : (M : ℝ) ≤ 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
  have hpow : (2 + B) ^ (M - 1) ≤ (2 : ℝ) ^ ((Δ * (s + 2) + 2) * M) := by
    calc (2 + B) ^ (M - 1) ≤ (2 ^ (Δ * (s + 2) + 2)) ^ (M - 1) :=
          pow_le_pow_left₀ (by positivity) h2B _
      _ ≤ (2 ^ (Δ * (s + 2) + 2)) ^ M :=
          pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le _ _)
      _ = _ := by rw [← pow_mul]
  obtain ⟨k, hk⟩ : ∃ k, P - Δ * (s + 4) = k + 2 := ⟨P - Δ * (s + 4) - 2, by unfold symExp at hP; omega⟩
  rw [hk] at hδeq
  have hE : M + (Δ * (s + 2) + 2) * M ≤ k := by
    unfold symExp at hP
    have : (Δ * (s + 2) + 2) * M + M ≤ (M + 1) * (Δ * (s + 2) + 3) := by nlinarith
    omega
  calc (M : ℝ) * δ * (2 + B) ^ (M - 1) ≤ 2 ^ M * δ * 2 ^ ((Δ * (s + 2) + 2) * M) := by
        gcongr
    _ = 2 ^ (M + (Δ * (s + 2) + 2) * M) * ((2 : ℝ) ^ (k + 2))⁻¹ := by
        rw [hδeq, pow_add]; ring
    _ ≤ 2 ^ k * ((2 : ℝ) ^ (k + 2))⁻¹ := by
        gcongr
        · norm_num
    _ = 1 / 4 := by
        rw [pow_add]
        field_simp
        norm_num
    _ < 1 / 2 := by norm_num
end

end GaloisGroups.E2E.Core
