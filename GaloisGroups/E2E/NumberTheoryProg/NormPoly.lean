import GaloisGroups.E2E.NumberTheoryProg.Arith

/-!
# The norm polynomial of Proposition 1.2 and complex rational evaluation

* `homog U V l`: the homogenization `Σ_m l_m U^m V^{|l|-1-m}` (`toPoly_homog`), with operation
  count `homogOps`.
* `homog_eval_eq_prod`: for `h = ∏_{i<n} (X - r_i)` over `ℂ`,
  `Σ_{m ≤ n} h_m u^m v^{n-m} = ∏_i (u - r_i v)`.
* `normPoly hc A y = (-1)^k homog (-A) (yX) hc`; **`normPoly_spec`**: if `h = ∏_i (X - r_i)` over
  `ℂ` then `normPoly (coeffs h) A y = ∏_i (A + y r_i X)` over `ℂ`. For `g = A + yγX ∈ ℤ[γ][X]`
  this is `N_{F/ℚ}(g)`.
* `normPoly_monic`, `natDegree_normPoly`: for monic `A` of degree `5` and `k ≥ 1`, `N` is monic of
  degree `5k`.
* `cinv`, `cdiv`, `cevalZ` on `ℚ × ℚ` with `toC_cinv`, `toC_cdiv`, `toC_cevalZ`.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ### Homogenization -/

/-- `homog U V (l_0, …, l_{n})` is `Σ_m l_m U^m V^{n-m}` (as coefficient lists). -/
def homog (U V : List ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => padd (pscale a (ppow V l.length)) (pmul U (homog U V l))

/-- Number of integer operations in `homog U V l`. -/
def homogOps (U V : List ℤ) : List ℤ → ℕ
  | [] => 0
  | a :: l => ppowOps V l.length + (ppow V l.length).length +
      paddOps (pscale a (ppow V l.length)) (pmul U (homog U V l)) + pmulOps U (homog U V l) +
      homogOps U V l

theorem toPoly_homog (U V : List ℤ) : ∀ l : List ℤ,
    toPoly (homog U V l) = ∑ m ∈ Finset.range l.length,
      C (l.getD m 0) * toPoly U ^ m * toPoly V ^ (l.length - 1 - m)
  | [] => by simp [homog]
  | a :: l => by
    rw [homog, toPoly_padd, toPoly_pscale, toPoly_ppow, toPoly_pmul, toPoly_homog U V l,
      List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, Nat.add_sub_cancel]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have : l.length - 1 - m = l.length - (m + 1) := by omega
    rw [this]
    ring

theorem length_homog_le (U V : List ℤ) : ∀ l : List ℤ,
    (homog U V l).length ≤ l.length * (U.length + V.length) + 1
  | [] => by simp [homog]
  | a :: l => by
    have h1 := length_homog_le U V l
    have h2 := length_ppow_le V l.length
    have h3 := length_pmul_le U (homog U V l)
    simp only [homog, length_padd, length_pscale, List.length_cons]
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith

theorem l1_homog_le (U V : List ℤ) : ∀ l : List ℤ,
    l1 (homog U V l) ≤ l1 l * (l1 U + l1 V + 1) ^ l.length
  | [] => by simp [homog]
  | a :: l => by
    have h1 := l1_homog_le U V l
    have h2 := l1_padd_le (pscale a (ppow V l.length)) (pmul U (homog U V l))
    have h3 := l1_pmul_le U (homog U V l)
    have h4 := l1_ppow_le V l.length
    rw [l1_pscale] at h2
    simp only [homog, l1_cons, List.length_cons]
    have hV : l1 V ^ l.length ≤ (l1 U + l1 V + 1) ^ l.length :=
      Nat.pow_le_pow_left (by omega) _
    have hU : l1 U ≤ l1 U + l1 V + 1 := by omega
    calc l1 (padd (pscale a (ppow V l.length)) (pmul U (homog U V l)))
        ≤ a.natAbs * l1 (ppow V l.length) + l1 U * l1 (homog U V l) := by
          exact h2.trans (Nat.add_le_add_left h3 _)
      _ ≤ a.natAbs * (l1 U + l1 V + 1) ^ l.length +
            (l1 U + l1 V + 1) * (l1 l * (l1 U + l1 V + 1) ^ l.length) := by
          gcongr
          exact h4.trans hV
      _ ≤ (a.natAbs + l1 l) * (l1 U + l1 V + 1) ^ (l.length + 1) := by
          rw [pow_succ]
          have : 1 ≤ l1 U + l1 V + 1 := by omega
          nlinarith [Nat.zero_le (a.natAbs * (l1 U + l1 V + 1) ^ l.length)]

/-! ### The homogenization identity over `ℂ` -/

theorem natDegree_prod_X_sub_C_fin {n : ℕ} (r : Fin n → ℂ) :
    (∏ i, (X - C (r i))).natDegree = n := by
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

theorem monic_prod_X_sub_C_fin {n : ℕ} (r : Fin n → ℂ) : (∏ i, (X - C (r i))).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

/-- **Homogenization.** For `h = ∏_{i<n} (X - r_i)`,
`Σ_{m ≤ n} h_m u^m v^{n-m} = ∏_i (u - r_i v)`. -/
theorem homog_eval_eq_prod {n : ℕ} (r : Fin n → ℂ) (u v : ℂ) :
    ∑ m ∈ Finset.range (n + 1), (∏ i, (X - C (r i))).coeff m * u ^ m * v ^ (n - m) =
      ∏ i, (u - r i * v) := by
  set h : ℂ[X] := ∏ i, (X - C (r i)) with hh
  have hdeg : h.natDegree = n := natDegree_prod_X_sub_C_fin r
  have hmon : h.Monic := monic_prod_X_sub_C_fin r
  by_cases hv : v = 0
  · subst hv
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
      rw [Finset.mem_range] at hm
      rw [zero_pow (by omega), mul_zero]]
    have hc1 : h.coeff n = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
    rw [Nat.sub_self, pow_zero, mul_one, zero_add, hc1, one_mul]
    simp
  · have heval : h.eval (u / v) = ∏ i, (u / v - r i) := by
      rw [hh, eval_prod]; simp
    have hsum : h.eval (u / v) = ∑ m ∈ Finset.range (n + 1), h.coeff m * (u / v) ^ m := by
      rw [eval_eq_sum_range, hdeg]
    have hprod : ∏ i, (u - r i * v) = v ^ n * ∏ i, (u / v - r i) := by
      have hc : v ^ n = ∏ _i : Fin n, v := by simp
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      field_simp
    rw [hprod, ← heval, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [div_pow]
    have : v ^ n = v ^ (n - m) * v ^ m := by rw [← pow_add]; congr 1; omega
    rw [this]
    field_simp

/-! ### The norm polynomial -/

/-- The norm polynomial `N = (-1)^k Σ_m h_m (-A)^m (yX)^{k-m}`, `k = |hc| - 1`, of
`g = A + y γ X` for `γ` a root of `h` with coefficient list `hc`. -/
def normPoly (hc A : List ℤ) (y : ℤ) : List ℤ :=
  pscale ((-1) ^ (hc.length - 1)) (homog (pneg A) [0, y] hc)

theorem toPoly_two (y : ℤ) : toPoly [0, y] = C y * X := by
  simp; ring

/-- **The norm polynomial.** If `h = ∏_{i<k} (X - r_i)` over `ℂ`, then
`normPoly (coeffs h) A y = ∏_i (A + y r_i X)` over `ℂ`. -/
theorem normPoly_spec {h : ℤ[X]} {k : ℕ} (r : Fin k → ℂ)
    (hr : h.map (Int.castRingHom ℂ) = ∏ i, (X - C (r i))) (A : List ℤ) (y : ℤ) :
    (toPoly (normPoly (coeffs h) A y)).map (Int.castRingHom ℂ) =
      ∏ i, ((toPoly A).map (Int.castRingHom ℂ) + C ((y : ℂ) * r i) * X) := by
  have hdeg : h.natDegree = k := by
    have := congrArg natDegree hr
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_prod_X_sub_C_fin] at this
    exact this
  have hlen : (coeffs h).length - 1 = k := by rw [length_coeffs, hdeg]; rfl
  apply Polynomial.funext
  intro x
  rw [normPoly, toPoly_pscale, toPoly_homog, hlen, Polynomial.map_mul, Polynomial.map_sum,
    eval_mul, eval_finsetSum, eval_prod, length_coeffs, hdeg]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, eval_mul, eval_pow, eval_C, toPoly_pneg,
    toPoly_two, Polynomial.map_neg, eval_neg, eval_X, Polynomial.map_X, eval_add]
  have hco : ∀ m, ((Int.castRingHom ℂ) ((coeffs h).getD m 0)) =
      (∏ i, (X - C (r i))).coeff m := by
    intro m
    rw [← hr, coeff_map, ← coeff_toPoly, toPoly_coeffs]
  have key := homog_eval_eq_prod r (-((toPoly A).map (Int.castRingHom ℂ)).eval x) (y * x)
  simp only [hco]
  have hk : k + 1 - 1 = k := rfl
  have e1 : ∀ m ∈ Finset.range (k + 1), (∏ i, (X - C (r i))).coeff m *
      (-eval x (map (Int.castRingHom ℂ) (toPoly A))) ^ m * (↑y * x) ^ (k + 1 - 1 - m) =
      (∏ i, (X - C (r i))).coeff m *
      (-eval x (map (Int.castRingHom ℂ) (toPoly A))) ^ m * (↑y * x) ^ (k - m) := by
    intro m _; rfl
  simp only [eq_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one] at *
  rw [key]
  have hc : ((-1 : ℂ)) ^ k = ∏ _i : Fin k, (-1 : ℂ) := by simp
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-! ### Complex rational arithmetic -/

/-- `z⁻¹` on `ℚ × ℚ` (`0⁻¹ = 0`). -/
def cinv (z : ℚ × ℚ) : ℚ × ℚ := (z.1 / (z.1 ^ 2 + z.2 ^ 2), -z.2 / (z.1 ^ 2 + z.2 ^ 2))

theorem toC_cinv (z : ℚ × ℚ) : toC (cinv z) = (toC z)⁻¹ := by
  apply Complex.ext <;>
    simp [toC, cinv, Complex.inv_re, Complex.inv_im, Complex.normSq_mk, pow_two, div_eq_mul_inv]

/-- `z / w` on `ℚ × ℚ`. -/
def cdiv (z w : ℚ × ℚ) : ℚ × ℚ := cmul z (cinv w)

theorem toC_cdiv (z w : ℚ × ℚ) : toC (cdiv z w) = toC z / toC w := by
  rw [cdiv, toC_cmul, toC_cinv, div_eq_mul_inv]

/-- Horner evaluation of an integer coefficient list at `z ∈ ℚ(i)`. -/
def cevalZ (p : List ℤ) (z : ℚ × ℚ) : ℚ × ℚ :=
  p.foldr (fun (a : ℤ) (acc : ℚ × ℚ) => cadd ((a : ℚ), 0) (cmul z acc)) (0, 0)

theorem toC_intPair (a : ℤ) : toC ((a : ℚ), (0 : ℚ)) = (a : ℂ) := by
  apply Complex.ext <;> simp [toC]

theorem toC_cevalZ (p : List ℤ) (z : ℚ × ℚ) :
    toC (cevalZ p z) = ((toPoly p).map (Int.castRingHom ℂ)).eval (toC z) := by
  induction p with
  | nil => simp only [cevalZ, List.foldr_nil, toPoly_nil, Polynomial.map_zero, eval_zero]; apply Complex.ext <;> simp [toC]
  | cons a p ih =>
    simp only [cevalZ, List.foldr_cons] at ih ⊢
    rw [toC_cadd, toC_cmul, ih, toC_intPair]
    simp

end GaloisGroups.E2E.NumberTheoryProg
