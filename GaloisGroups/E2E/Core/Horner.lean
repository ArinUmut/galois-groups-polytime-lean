import Mathlib
import GaloisGroups.E2E.Core.Landau
import GaloisGroups.E2E.Interface.SLP

/-!
# Rounded Horner evaluation of rational polynomials at approximate points

`hornerR p c z` evaluates `listToPoly c = Σ_k c_k X^k` at `z ∈ ℚ × ℚ` by Horner's rule, rounding
every intermediate value to the grid `2^{-p}(ℤ + ℤi)` (`GaloisGroups.E2E.roundC`), so that the bit size
of the intermediate values stays bounded.

* `norm_aeval_listToPoly_le`: `|Σ c_k w^k| ≤ (Σ |c_k|) R^{len c}` for `|w| ≤ R`, `R ≥ 1`;
* `hornerR_err`: if `|z|, |w| ≤ R`, `R ≥ 1` and `|z - w| ≤ δ`, then
  `|hornerR p c z - Σ c_k w^k| ≤ len c · R^{len c} · (2^{-p} + δ Σ |c_k|)`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups.E2E

/-- Rounded Horner evaluation. -/
def hornerR (p : ℕ) (c : List ℚ) (z : ℚ × ℚ) : ℚ × ℚ :=
  c.foldr (fun q acc => GaloisGroups.E2E.roundC p (caddQ ((q : ℚ), 0) (cmulQ z acc))) (0, 0)

/-- `Σ |c_k|`. -/
noncomputable def absSum (c : List ℚ) : ℝ := (c.map fun q => |(q : ℝ)|).sum

theorem absSum_nonneg (c : List ℚ) : 0 ≤ absSum c :=
  List.sum_nonneg fun x hx => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg _

theorem absSum_cons (q : ℚ) (c : List ℚ) : absSum (q :: c) = |(q : ℝ)| + absSum c := by
  simp [absSum]

theorem aeval_listToPoly_cons (w : ℂ) (q : ℚ) (c : List ℚ) :
    aeval w (listToPoly (q :: c)) = (q : ℂ) + w * aeval w (listToPoly c) := by
  simp [listToPoly]

theorem norm_ratCast_le (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem norm_aeval_listToPoly_le (c : List ℚ) (w : ℂ) {R : ℝ} (hR : 1 ≤ R) (hw : ‖w‖ ≤ R) :
    ‖aeval w (listToPoly c)‖ ≤ absSum c * R ^ c.length := by
  induction c with
  | nil => simp [listToPoly, absSum]
  | cons q c ih =>
    rw [aeval_listToPoly_cons, absSum_cons, List.length_cons]
    have hS := absSum_nonneg c
    have hRL : (1 : ℝ) ≤ R ^ c.length := one_le_pow₀ hR
    calc ‖(q : ℂ) + w * aeval w (listToPoly c)‖ ≤ ‖(q : ℂ)‖ + ‖w‖ * ‖aeval w (listToPoly c)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ |(q : ℝ)| + R * (absSum c * R ^ c.length) := by
          rw [norm_ratCast_le]; gcongr
      _ ≤ (|(q : ℝ)| + absSum c) * R ^ (c.length + 1) := by
          rw [pow_succ]
          have hq := abs_nonneg (q : ℝ)
          have : |(q : ℝ)| ≤ |(q : ℝ)| * (R ^ c.length * R) := by
            have : (1 : ℝ) ≤ R ^ c.length * R := one_le_mul_of_one_le_of_one_le hRL hR
            nlinarith
          nlinarith

theorem toC_hornerR_cons (p : ℕ) (q : ℚ) (c : List ℚ) (z : ℚ × ℚ) :
    hornerR p (q :: c) z =
      GaloisGroups.E2E.roundC p (caddQ ((q : ℚ), 0) (cmulQ z (hornerR p c z))) := rfl

/-- **Error of rounded Horner evaluation.** -/
theorem hornerR_err (p : ℕ) (c : List ℚ) (z : ℚ × ℚ) (w : ℂ) {R δ : ℝ} (hR : 1 ≤ R)
    (hw : ‖w‖ ≤ R) (hz : ‖toC z‖ ≤ R) (hzw : ‖toC z - w‖ ≤ δ) (hδ : 0 ≤ δ) :
    ‖toC (hornerR p c z) - aeval w (listToPoly c)‖ ≤
      c.length * R ^ c.length * ((2 : ℝ) ^ (-(p : ℤ)) + δ * absSum c) := by
  set r : ℝ := (2 : ℝ) ^ (-(p : ℤ))
  have hr : 0 ≤ r := by positivity
  induction c with
  | nil => simp [hornerR, listToPoly, toC_zero]
  | cons q c ih =>
    rw [toC_hornerR_cons, aeval_listToPoly_cons, absSum_cons, List.length_cons]
    set A := hornerR p c z
    set H := aeval w (listToPoly c)
    set L := c.length
    set S := absSum c
    have hS : 0 ≤ S := absSum_nonneg c
    have hH : ‖H‖ ≤ S * R ^ L := norm_aeval_listToPoly_le c w hR hw
    have hRL : (1 : ℝ) ≤ R ^ L := one_le_pow₀ hR
    have hq := abs_nonneg (q : ℝ)
    have hround := norm_toC_roundC_sub p (caddQ ((q : ℚ), 0) (cmulQ z A))
    have hval : toC (caddQ ((q : ℚ), 0) (cmulQ z A)) = (q : ℂ) + toC z * toC A := by
      rw [toC_caddQ, toC_cmulQ]
      congr 1
    have hmid : ‖toC (caddQ ((q : ℚ), 0) (cmulQ z A)) - ((q : ℂ) + w * H)‖ ≤
        R * ‖toC A - H‖ + δ * ‖H‖ := by
      rw [hval]
      have : (q : ℂ) + toC z * toC A - ((q : ℂ) + w * H) = toC z * (toC A - H) + (toC z - w) * H := by
        ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
    have htot : ‖toC (GaloisGroups.E2E.roundC p (caddQ ((q : ℚ), 0) (cmulQ z A))) - ((q : ℂ) + w * H)‖ ≤
        r + (R * ‖toC A - H‖ + δ * ‖H‖) := by
      calc _ = ‖(toC (GaloisGroups.E2E.roundC p (caddQ ((q : ℚ), 0) (cmulQ z A))) -
              toC (caddQ ((q : ℚ), 0) (cmulQ z A))) +
            (toC (caddQ ((q : ℚ), 0) (cmulQ z A)) - ((q : ℂ) + w * H))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ r + (R * ‖toC A - H‖ + δ * ‖H‖) := add_le_add hround hmid
    refine htot.trans ?_
    have e1 : R * ‖toC A - H‖ ≤ L * R ^ (L + 1) * (r + δ * (|(q : ℝ)| + S)) := by
      have h1 : R * ‖toC A - H‖ ≤ R * (L * R ^ L * (r + δ * S)) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 : R * (L * R ^ L * (r + δ * S)) = L * R ^ (L + 1) * (r + δ * S) := by
        rw [pow_succ]; ring
      have h3 : (L : ℝ) * R ^ (L + 1) * (r + δ * S) ≤ L * R ^ (L + 1) * (r + δ * (|(q : ℝ)| + S)) := by
        have : 0 ≤ (L : ℝ) * R ^ (L + 1) := by positivity
        have : r + δ * S ≤ r + δ * (|(q : ℝ)| + S) := by nlinarith
        gcongr
      linarith
    have e2 : r + δ * ‖H‖ ≤ R ^ (L + 1) * (r + δ * (|(q : ℝ)| + S)) := by
      have hR1 : (1 : ℝ) ≤ R ^ (L + 1) := one_le_pow₀ hR
      have h4 : δ * ‖H‖ ≤ δ * (S * R ^ L) := mul_le_mul_of_nonneg_left hH hδ
      have h5 : δ * (S * R ^ L) ≤ R ^ (L + 1) * (δ * (|(q : ℝ)| + S)) := by
        have : S * R ^ L ≤ (|(q : ℝ)| + S) * R ^ (L + 1) := by
          rw [pow_succ]
          have : S * R ^ L ≤ S * (R ^ L * R) := by
            apply mul_le_mul_of_nonneg_left _ hS; nlinarith
          have h7 : 0 ≤ |(q : ℝ)| * (R ^ L * R) := by positivity
          have h8 : (|(q : ℝ)| + S) * (R ^ L * R) = |(q : ℝ)| * (R ^ L * R) + S * (R ^ L * R) := by
            ring
          linarith
        nlinarith
      have h6 : r ≤ R ^ (L + 1) * r := le_mul_of_one_le_left hr hR1
      nlinarith
    push_cast
    nlinarith

end GaloisGroups.E2E.Core
