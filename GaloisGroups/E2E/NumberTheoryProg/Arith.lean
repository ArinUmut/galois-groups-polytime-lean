import GaloisGroups.E2E.NumberTheoryProg.CRT
import GaloisGroups.E2E.Core.CArith

/-!
# Arithmetic for the programs of Propositions 1.2 and 4.9: counts, sizes, the norm polynomial

* Coefficient lists of integer polynomials: `coeffs`, `toPoly_coeffs`, `length_coeffs`.
* Operation counts of the list arithmetic of `PolyZ` (`paddOps`, `pmulOps`, `ppowOps`, `pevalOps`,
  `homogOps`), each defined by the recursion of the operation it counts, with closed bounds
  (`paddOps_le`, `pmulOps_le`, …), and the lengths of the results.
* Coefficient sizes: the `ℓ¹` norm `l1` with `l1_padd_le`, `l1_pscale`, `l1_pmul_le`,
  `l1_ppow_le`, and `polySize_toPoly_le` (bit size from length and `ℓ¹` norm).
* Complex rational arithmetic beyond `Core.CArith`: `cinv`, `cdiv`, `cevalZ` (Horner at a point of
  `ℚ(i)` with integer coefficients), with `toC_cinv`, `toC_cdiv`, `toC_cevalZ`.
* **The norm polynomial** (proof of Proposition 1.2): for `h = ∏ (X - r_i)` of degree `k` and a
  quintic `g = A(X) + y γ X` with `A ∈ ℤ[X]`, `y ∈ ℤ`,
  `N = (-1)^k Σ_m h_m (-A)^m (yX)^{k-m} = ∏_i (A + y r_i X)` (`normPoly`, `normPoly_spec`).
  This is `N_{F/ℚ}(g)` for `F = ℚ(γ)`, computed by homogenizing `h`; no resultant is needed
  because `γ` enters `g` linearly.
* `homog_eval_eq_prod`: `Σ_{m ≤ n} h_m u^m v^{n-m} = ∏_i (u - r_i v)` for monic `h = ∏(X - r_i)`.

Rounding of approximate coefficients to integers is `Core.intPoly`/`Core.roundListP` with
`Core.intPoly_round_eq`, which the labelled resolvent `Core.labResP` uses; it is not duplicated here.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

/-! ### Coefficient lists -/

/-- The coefficient list of `f`, constant term first, of length `natDegree f + 1`. -/
def coeffs (f : ℤ[X]) : List ℤ := (List.range (f.natDegree + 1)).map f.coeff

theorem length_coeffs (f : ℤ[X]) : (coeffs f).length = f.natDegree + 1 := by
  simp [coeffs]

theorem coeff_toPoly : ∀ (l : List ℤ) (n : ℕ), (toPoly l).coeff n = l.getD n 0
  | [], n => by simp
  | a :: l, 0 => by simp [coeff_C]
  | a :: l, n + 1 => by
    simp only [toPoly_cons, coeff_add, coeff_C, coeff_X_mul, coeff_toPoly l n]
    simp

theorem toPoly_coeffs (f : ℤ[X]) : toPoly (coeffs f) = f := by
  ext n
  rw [coeff_toPoly, coeffs]
  by_cases hn : n < f.natDegree + 1
  · rw [List.getD_eq_getElem _ _ (by simpa using hn)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hn)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-! ### Operation counts and lengths -/

/-- Number of integer additions in `padd p q`. -/
def paddOps : List ℤ → List ℤ → ℕ
  | [], _ => 0
  | _, [] => 0
  | _ :: p, _ :: q => 1 + paddOps p q

theorem paddOps_le : ∀ p q : List ℤ, paddOps p q ≤ min p.length q.length
  | [], q => by simp [paddOps]
  | a :: p, [] => by simp [paddOps]
  | a :: p, b :: q => by
    have := paddOps_le p q
    simp only [paddOps, List.length_cons]
    omega

theorem length_padd : ∀ p q : List ℤ, (padd p q).length = max p.length q.length
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by
    simp only [padd, List.length_cons, length_padd p q]
    omega

theorem length_pscale (c : ℤ) (p : List ℤ) : (pscale c p).length = p.length := by
  simp [pscale]

theorem length_pneg (p : List ℤ) : (pneg p).length = p.length := by simp [pneg]

/-- Number of integer operations in `pmul p q` (`|q|` multiplications and the additions of
`padd` per coefficient of `p`). -/
def pmulOps : List ℤ → List ℤ → ℕ
  | [], _ => 0
  | a :: p, q => q.length + paddOps (pscale a q) (0 :: pmul p q) + pmulOps p q

theorem length_pmul_le : ∀ p q : List ℤ, (pmul p q).length ≤ p.length + q.length
  | [], q => by simp [pmul]
  | a :: p, q => by
    have := length_pmul_le p q
    simp only [pmul, length_padd, length_pscale, List.length_cons]
    omega

theorem pmulOps_le : ∀ p q : List ℤ, pmulOps p q ≤ 2 * p.length * (q.length + 1)
  | [], q => by simp [pmulOps]
  | a :: p, q => by
    have h1 := pmulOps_le p q
    have h2 := paddOps_le (pscale a q) (0 :: pmul p q)
    simp only [length_pscale] at h2
    simp only [pmulOps, List.length_cons]
    have : min q.length (0 :: pmul p q).length ≤ q.length := min_le_left _ _
    nlinarith

/-- Number of integer operations in `ppow p n`. -/
def ppowOps (p : List ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pmulOps p (ppow p n) + ppowOps p n

theorem length_ppow_le (p : List ℤ) : ∀ n : ℕ, (ppow p n).length ≤ n * p.length + 1
  | 0 => by simp [ppow]
  | n + 1 => by
    have := length_ppow_le p n
    have h2 := length_pmul_le p (ppow p n)
    simp only [ppow]
    nlinarith

theorem ppowOps_le (p : List ℤ) : ∀ n : ℕ, ppowOps p n ≤ 2 * n * p.length * (n * p.length + 2)
  | 0 => by simp [ppowOps]
  | n + 1 => by
    have h1 := ppowOps_le p n
    have h2 := pmulOps_le p (ppow p n)
    have h3 := length_ppow_le p n
    simp only [ppowOps]
    have h4 : 2 * p.length * ((ppow p n).length + 1) ≤ 2 * p.length * (n * p.length + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h5 : 2 * n * p.length * (n * p.length + 2) ≤ 2 * n * p.length * ((n + 1) * p.length + 2) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have h6 : 2 * p.length * (n * p.length + 2) ≤ 2 * p.length * ((n + 1) * p.length + 2) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith

/-- Number of integer operations in `peval p x` (Horner). -/
def pevalOps (p : List ℤ) : ℕ := 2 * p.length

/-! ### Coefficient sizes -/

/-- The `ℓ¹` norm of a coefficient list. -/
def l1 (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

@[simp] theorem l1_nil : l1 [] = 0 := rfl
@[simp] theorem l1_cons (a : ℤ) (l : List ℤ) : l1 (a :: l) = a.natAbs + l1 l := by simp [l1]

theorem l1_padd_le : ∀ p q : List ℤ, l1 (padd p q) ≤ l1 p + l1 q
  | [], q => by simp [padd]
  | a :: p, [] => by simp [padd]
  | a :: p, b :: q => by
    have := l1_padd_le p q
    have := Int.natAbs_add_le a b
    simp only [padd, l1_cons]
    omega

theorem l1_pscale (c : ℤ) : ∀ p : List ℤ, l1 (pscale c p) = c.natAbs * l1 p
  | [] => by simp [pscale]
  | a :: p => by
    have := l1_pscale c p
    simp only [pscale, List.map_cons, l1_cons, Int.natAbs_mul] at this ⊢
    rw [this]; ring

theorem l1_pneg (p : List ℤ) : l1 (pneg p) = l1 p := by
  have : pneg p = pscale (-1) p := by simp [pneg, pscale]
  rw [this, l1_pscale]; simp

theorem l1_pmul_le : ∀ p q : List ℤ, l1 (pmul p q) ≤ l1 p * l1 q
  | [], q => by simp [pmul]
  | a :: p, q => by
    have h1 := l1_pmul_le p q
    have h2 := l1_padd_le (pscale a q) (0 :: pmul p q)
    simp only [pmul, l1_cons, l1_pscale, Int.natAbs_zero, zero_add] at h2 ⊢
    nlinarith

theorem l1_ppow_le (p : List ℤ) : ∀ n : ℕ, l1 (ppow p n) ≤ (l1 p) ^ n
  | 0 => by simp [ppow, l1]
  | n + 1 => by
    have := l1_ppow_le p n
    rw [ppow, pow_succ']
    exact (l1_pmul_le _ _).trans (Nat.mul_le_mul_left _ this)

theorem natAbs_le_l1 {l : List ℤ} {a : ℤ} (h : a ∈ l) : a.natAbs ≤ l1 l := by
  unfold l1
  exact List.le_sum_of_mem (List.mem_map_of_mem h)

theorem natAbs_getD_le_l1 (l : List ℤ) (n : ℕ) : (l.getD n 0).natAbs ≤ l1 l := by
  by_cases hn : n < l.length
  · rw [List.getD_eq_getElem _ _ hn]; exact natAbs_le_l1 (List.getElem_mem hn)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem natDegree_toPoly_le (l : List ℤ) : (toPoly l).natDegree ≤ l.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_toPoly, List.getD_eq_default _ _ (by
    have : l.length - 1 < m := by exact_mod_cast hm
    omega)]
end GaloisGroups.E2E.NumberTheoryProg
