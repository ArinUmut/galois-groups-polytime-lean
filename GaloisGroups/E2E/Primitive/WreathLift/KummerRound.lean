import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas

/-!
# Certified rounding to `μ_p` and the Kummer cocycle exponent (`KummerRound`)

Blueprint module 6 (`blueprint_wreathlift.md` §3.2). For a prime `p ≥ 2` put
`ζ = kummerZeta p = exp (2πi / p)`; the points of `μ_p ⊂ ℂ` are the powers `ζ ^ j`.

* `four_div_le_norm_kummerZeta_pow_sub_one`, `four_div_le_norm_sub_kummerZeta_pow`: distinct
  points of `μ_p` are at distance at least `4 / p`.
* `kummerRound p z : ZMod p`: the exponent `j` with `‖z - ζ ^ j‖ < 1 / (4p)`, when one exists.
* `kummerRound_eq_of_dist`, `kummerRound_zeta_pow`: rounding recovers the exponent.
* `kummerRound_of_slpProd_eval`: certified rounding of a product of SLP values at labelled roots.
* `norm_div_approx_sub_div_le`, `kummerRound_of_div_approx`: certified rounding of a quotient.
* `kummer_twisted_exponent`: the exponents in `twisted_kummer_cocycle_ratio` when the roots of
  unity are powers of `ζ`.
* `kummer_bk_of_approx`: `b_k = (m_2 - a(g) m_1) mod p` from approximations of `r_1`, `r_2`
  within `1 / (4p)`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Finset BigOperators Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Roots of unity and their separation -/

section KummerRoots

/-- The primitive `p`-th root of unity `exp (2πi / p)`; the points of `μ_p ⊂ ℂ` are its powers. -/
def kummerZeta (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

theorem kummerZeta_isPrimitiveRoot {p : ℕ} (hp : p ≠ 0) : IsPrimitiveRoot (kummerZeta p) p :=
  Complex.isPrimitiveRoot_exp p hp

theorem norm_kummerZeta {p : ℕ} (hp : p ≠ 0) : ‖kummerZeta p‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (kummerZeta_isPrimitiveRoot hp).pow_eq_one hp

/-- Chord bound: `sin (π r / p) ≥ 2 / p` for `1 ≤ r < p`, via Jordan's inequality on `[0, π/2]`
applied to `π r / p` or to its supplement `π (p - r) / p`. -/
theorem two_div_le_sin_pi_mul_div {p r : ℕ} (hp : 2 ≤ p) (hr1 : 1 ≤ r) (hrp : r < p) :
    2 / (p : ℝ) ≤ Real.sin (Real.pi * r / p) := by
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hR1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hRq : (r : ℝ) + 1 ≤ p := by exact_mod_cast hrp
  have hqpos : (0 : ℝ) < p := by linarith
  have hq0 : (p : ℝ) ≠ 0 := hqpos.ne'
  have hpi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases le_total (Real.pi * r / p) (Real.pi / 2) with h | h
  · have hm := Real.mul_le_sin (show (0 : ℝ) ≤ Real.pi * r / p by positivity) h
    have e : 2 / Real.pi * (Real.pi * r / p) = 2 * r / p := by field_simp
    rw [e] at hm
    refine le_trans ?_ hm
    gcongr
    linarith
  · have hsym : Real.sin (Real.pi * r / p) = Real.sin (Real.pi * (p - r) / p) := by
      rw [← Real.sin_pi_sub (Real.pi * r / p)]
      congr 1
      field_simp
    rw [hsym]
    have hq2 : (p : ℝ) ≤ 2 * r := by
      rw [le_div_iff₀ hqpos] at h
      have h2 : Real.pi * p ≤ Real.pi * (2 * r) := by nlinarith
      exact le_of_mul_le_mul_left h2 hpi
    have hnn : (0 : ℝ) ≤ Real.pi * (p - r) / p :=
      div_nonneg (mul_nonneg hpi.le (by linarith)) hqpos.le
    have hle : Real.pi * (p - r) / p ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hqpos]
      nlinarith
    have hm := Real.mul_le_sin hnn hle
    have e : 2 / Real.pi * (Real.pi * (p - r) / p) = 2 * (p - r) / p := by field_simp
    rw [e] at hm
    refine le_trans ?_ hm
    gcongr
    linarith

/-- Distance from `1` of a nontrivial `p`-th root of unity: `4 / p ≤ ‖ζ ^ m - 1‖` when `p ∤ m`. -/
theorem four_div_le_norm_kummerZeta_pow_sub_one {p m : ℕ} (hp : 2 ≤ p) (hm : ¬ p ∣ m) :
    4 / (p : ℝ) ≤ ‖kummerZeta p ^ m - 1‖ := by
  have hpos : 0 < p := by omega
  have hζ := kummerZeta_isPrimitiveRoot hpos.ne'
  have hr0 : m % p ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
  have hr1 : 1 ≤ m % p := Nat.one_le_iff_ne_zero.mpr hr0
  have hrp : m % p < p := Nat.mod_lt _ hpos
  set r := m % p with hr
  have hpow : kummerZeta p ^ m = kummerZeta p ^ r := pow_eq_pow_mod m hζ.pow_eq_one
  have hexp : kummerZeta p ^ r =
      Complex.exp (Complex.I * ((2 * Real.pi * (r : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
    rw [kummerZeta, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have harg : 2 * Real.pi * (r : ℝ) / (p : ℝ) / 2 = Real.pi * (r : ℝ) / (p : ℝ) := by ring
  have hnorm : ‖kummerZeta p ^ m - 1‖ = ‖2 * Real.sin (Real.pi * (r : ℝ) / (p : ℝ))‖ := by
    rw [hpow, hexp, Complex.norm_exp_I_mul_ofReal_sub_one, harg]
  have hsin := two_div_le_sin_pi_mul_div hp hr1 hrp
  have hpos' : (0 : ℝ) < 2 / (p : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast hpos
    positivity
  have h4 : (4 : ℝ) / (p : ℝ) = 2 * (2 / (p : ℝ)) := by ring
  have hnn : 0 ≤ 2 * Real.sin (Real.pi * (r : ℝ) / (p : ℝ)) := by linarith
  rw [hnorm, Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith

/-- Distinct `p`-th roots of unity are at distance at least `4 / p`:
`(j : ZMod p) ≠ (k : ZMod p)` forces `4 / p ≤ ‖ζ ^ j - ζ ^ k‖`. -/
theorem four_div_le_norm_sub_kummerZeta_pow {p j k : ℕ} (hp : 2 ≤ p)
    (hjk : (j : ZMod p) ≠ (k : ZMod p)) :
    4 / (p : ℝ) ≤ ‖kummerZeta p ^ j - kummerZeta p ^ k‖ := by
  have hpos : 0 < p := by omega
  have hζ := kummerZeta_isPrimitiveRoot hpos.ne'
  have hkp : k % p < p := Nat.mod_lt _ hpos
  -- `ζ ^ k * ζ ^ (p - k % p) = 1`, since `k + (p - k % p) = p * (k / p + 1)`.
  have hsum : k + (p - k % p) = p * (k / p + 1) := by
    have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
    rw [mul_add, mul_one]
    generalize p * (k / p) = q at hdiv ⊢
    generalize k % p = s at hdiv hkp ⊢
    omega
  have hkc : kummerZeta p ^ k * kummerZeta p ^ (p - k % p) = 1 := by
    rw [← pow_add, hsum, pow_mul, hζ.pow_eq_one, one_pow]
  have hnd : ¬ p ∣ j + (p - k % p) := by
    intro hdvd
    have h0 : ((j + (p - k % p) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_add, Nat.cast_sub hkp.le, ZMod.natCast_self, ZMod.natCast_mod] at h0
    apply hjk
    linear_combination h0
  have hnorm : ‖kummerZeta p ^ (p - k % p)‖ = 1 := by
    rw [norm_pow, norm_kummerZeta hpos.ne', one_pow]
  have hprod : (kummerZeta p ^ j - kummerZeta p ^ k) * kummerZeta p ^ (p - k % p) =
      kummerZeta p ^ (j + (p - k % p)) - 1 := by
    rw [sub_mul, pow_add, hkc]
  calc (4 : ℝ) / p ≤ ‖kummerZeta p ^ (j + (p - k % p)) - 1‖ :=
        four_div_le_norm_kummerZeta_pow_sub_one hp hnd
    _ = ‖(kummerZeta p ^ j - kummerZeta p ^ k) * kummerZeta p ^ (p - k % p)‖ := by rw [hprod]
    _ = ‖kummerZeta p ^ j - kummerZeta p ^ k‖ := by rw [norm_mul, hnorm, mul_one]

end KummerRoots

/-! ## 2. Certified rounding to `μ_p` -/

section KummerRound

/-- The exponent `j ∈ ZMod p` with `‖z - ζ ^ j‖ < 1 / (4p)`, if some `j : ℕ` satisfies this;
`0` otherwise. For `p ≥ 2` the exponent is unique when it exists. -/
def kummerRound (p : ℕ) (z : ℂ) : ZMod p := by
  classical
  exact if h : ∃ j : ℕ, ‖z - kummerZeta p ^ j‖ < 1 / (4 * (p : ℝ)) then
    ((Classical.choose h : ℕ) : ZMod p)
  else 0

/-- A point within `1 / (4p)` of `ζ ^ j` rounds to `j`. -/
theorem kummerRound_eq_of_dist {p j : ℕ} {z : ℂ} (hp : 2 ≤ p)
    (hj : ‖z - kummerZeta p ^ j‖ < 1 / (4 * (p : ℝ))) :
    kummerRound p z = (j : ZMod p) := by
  have hex : ∃ i : ℕ, ‖z - kummerZeta p ^ i‖ < 1 / (4 * (p : ℝ)) := ⟨j, hj⟩
  have hc := Classical.choose_spec hex
  rw [kummerRound, dite_eq_left hex]
  by_contra hne
  have hsep := four_div_le_norm_sub_kummerZeta_pow (j := Classical.choose hex) (k := j) hp hne
  have hpos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hinv : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  have e1 : 1 / (4 * (p : ℝ)) + 1 / (4 * (p : ℝ)) = (1 / 2) * (1 / (p : ℝ)) := by ring
  have e2 : (4 : ℝ) / (p : ℝ) = 4 * (1 / (p : ℝ)) := by ring
  have htri := norm_sub_le (z - kummerZeta p ^ j) (z - kummerZeta p ^ Classical.choose hex)
  have e3 : (z - kummerZeta p ^ j) - (z - kummerZeta p ^ Classical.choose hex) =
      kummerZeta p ^ Classical.choose hex - kummerZeta p ^ j := by ring
  rw [e3] at htri
  linarith

/-- `kummerRound` recovers the exponent of an exact power of `ζ`. -/
theorem kummerRound_zeta_pow {p j : ℕ} (hp : 2 ≤ p) :
    kummerRound p (kummerZeta p ^ j) = (j : ZMod p) := by
  apply kummerRound_eq_of_dist hp
  have hpos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [sub_self, norm_zero]
  exact div_pos one_pos (by linarith)

end KummerRound

/-! ## 3. Precision bookkeeping -/

section KummerPrecision

/-- Certified rounding of a product of SLP values at labelled roots. The approximate product is
`∏ toC ((T j).evalApprox P y)` with `y` the output of `labApproxP f a P`; if the exact product
is `ζ ^ k` and the error bound of `slpProd_eval_sub_norm_le` is below `1 / (4p)`, then
`kummerRound p` returns `k`. -/
theorem kummerRound_of_slpProd_eval {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (T : ι → SLP f.natDegree) (P p : ℕ)
    (hp : 2 ≤ p) {M : ℝ} (hM : 1 ≤ M)
    (hM_deg : ∀ j ∈ s, (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg + 1 ≤ M)
    (hsmall : ∀ j ∈ s,
      (4 * (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg) ^ (T j).depth *
        ((2 : ℝ) ^ (-(P : ℤ)) + (2 : ℝ) ^ (-(P : ℤ))) ≤ 1)
    {k : ℕ} (hk : ∏ j ∈ s, slpVal ℓ (T j) = kummerZeta p ^ k)
    (hcert : (s.card : ℝ) * M ^ (s.card - 1) *
        (((s.sup fun j => (4 * (2 ^ ((T j).size + 1) * 2 ^ polySize f) ^ (T j).deg) ^
            (T j).depth : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P : ℤ)))) < 1 / (4 * (p : ℝ))) :
    kummerRound p (∏ j ∈ s, toC ((T j).evalApprox P
        (fun i => ((labApproxP f a P).run O).getD i (0, 0)))) = (k : ZMod p) := by
  have hmain := slpProd_eval_sub_norm_le hO hg s T P hM hM_deg hsmall
  dsimp only at hmain
  apply kummerRound_eq_of_dist hp
  rw [← hk]
  exact lt_of_le_of_lt hmain hcert

/-- Error of a quotient of approximations. If `β ≤ ‖B‖`, `‖B' - B‖ ≤ ε_B ≤ β / 2`, `‖A‖ ≤ M`
and `‖A' - A‖ ≤ ε_A`, then `‖A' / B' - A / B‖ ≤ 2 ε_A / β + 2 M ε_B / β ^ 2`. -/
theorem norm_div_approx_sub_div_le {A A' B B' : ℂ} {β M εA εB : ℝ} (hβ : 0 < β)
    (hB : β ≤ ‖B‖) (hεB : εB ≤ β / 2) (hBB : ‖B' - B‖ ≤ εB) (hA : ‖A‖ ≤ M)
    (hAA : ‖A' - A‖ ≤ εA) :
    ‖A' / B' - A / B‖ ≤ 2 * εA / β + 2 * M * εB / β ^ 2 := by
  have hεB0 : 0 ≤ εB := le_trans (norm_nonneg _) hBB
  have hεA0 : 0 ≤ εA := le_trans (norm_nonneg _) hAA
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hA
  have hB' : β / 2 ≤ ‖B'‖ := by
    have h1 : ‖B‖ - ‖B'‖ ≤ ‖B' - B‖ := by
      have := norm_sub_norm_le B B'
      rwa [norm_sub_rev] at this
    linarith
  have hB'0 : B' ≠ 0 := by
    intro h
    rw [h, norm_zero] at hB'
    linarith
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, norm_zero] at hB
    linarith
  have hu0 : 0 < ‖B'‖ := by linarith
  have hv0 : 0 < ‖B‖ := by linarith
  have hid : A' / B' - A / B = ((A' - A) * B - A * (B' - B)) / (B' * B) := by
    rw [div_sub_div _ _ hB'0 hB0]
    congr 1
    ring
  have hnum : ‖(A' - A) * B - A * (B' - B)‖ ≤ εA * ‖B‖ + M * εB := by
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖A' - A‖ * ‖B‖ ≤ εA * ‖B‖ := mul_le_mul_of_nonneg_right hAA (norm_nonneg _)
    have h2 : ‖A‖ * ‖B' - B‖ ≤ M * εB := mul_le_mul hA hBB (norm_nonneg _) hM0
    linarith
  have s1 : εA / ‖B'‖ ≤ 2 * εA / β := by
    rw [div_le_div_iff₀ hu0 hβ]
    nlinarith [mul_le_mul_of_nonneg_left hB' hεA0]
  have hsq : β ^ 2 ≤ 2 * (‖B'‖ * ‖B‖) := by nlinarith
  have s2 : M * εB / (‖B'‖ * ‖B‖) ≤ 2 * M * εB / β ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hu0 hv0) (pow_pos hβ 2)]
    nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hM0 hεB0)]
  calc ‖A' / B' - A / B‖ = ‖(A' - A) * B - A * (B' - B)‖ / (‖B'‖ * ‖B‖) := by
        rw [hid, norm_div, norm_mul]
    _ ≤ (εA * ‖B‖ + M * εB) / (‖B'‖ * ‖B‖) := by
        gcongr
    _ = εA / ‖B'‖ + M * εB / (‖B'‖ * ‖B‖) := by
        rw [add_div, mul_div_mul_right _ _ hv0.ne']
    _ ≤ 2 * εA / β + 2 * M * εB / β ^ 2 := by linarith

/-- Certified rounding of a quotient: if `A / B = ζ ^ k` exactly and the quotient error bound of
`norm_div_approx_sub_div_le` is below `1 / (4p)`, then `kummerRound p (A' / B') = k`. -/
theorem kummerRound_of_div_approx {p k : ℕ} (hp : 2 ≤ p) {A A' B B' : ℂ}
    {β M εA εB : ℝ} (hβ : 0 < β) (hB : β ≤ ‖B‖) (hεB : εB ≤ β / 2) (hBB : ‖B' - B‖ ≤ εB)
    (hA : ‖A‖ ≤ M) (hAA : ‖A' - A‖ ≤ εA) (hk : A / B = kummerZeta p ^ k)
    (hsmall : 2 * εA / β + 2 * M * εB / β ^ 2 < 1 / (4 * (p : ℝ))) :
    kummerRound p (A' / B') = (k : ZMod p) := by
  apply kummerRound_eq_of_dist hp
  rw [← hk]
  exact lt_of_le_of_lt (norm_div_approx_sub_div_le hβ hB hεB hBB hA hAA) hsmall

end KummerPrecision

/-! ## 4. Cocycle exponents and the `b_k` values -/

section KummerCocycle

/-- Exponents of the twisted Kummer cocycle. With `ζ₀ = ζ ^ e₀`, `ζ_w = ζ ^ e_w`, `ζ_g = ζ ^ e_g`
and the Galois actions as in `twisted_kummer_cocycle_ratio`, the first ratio is `ζ ^ x` with
`x = a_w e₀ + e_w`, and the second is `r_1 ^ a_g ζ_g`. -/
theorem kummer_twisted_exponent {p : ℕ} (hp : 2 ≤ p)
    (φ_w φ_g : ℂ →+* ℂ) (ξ Y_v Y_w Y_w' U_w U_g : ℂ) (e₀ e_w e_g a_w a_g : ℕ)
    (hYw : Y_w ≠ 0) (hYw' : Y_w' ≠ 0) (hUw : U_w ≠ 0) (hUg : U_g ≠ 0)
    (hξ : ξ = kummerZeta p ^ e₀ * Y_v)
    (hYw_eq : φ_w Y_v = kummerZeta p ^ e_w * U_w * Y_w)
    (hYg_eq : φ_g Y_w = kummerZeta p ^ e_g * U_g * Y_w')
    (hζ₀w : φ_w (kummerZeta p ^ e₀) = (kummerZeta p ^ e₀) ^ a_w)
    (hζ₀g : φ_g (kummerZeta p ^ e₀) = (kummerZeta p ^ e₀) ^ a_g)
    (hζwg : φ_g (kummerZeta p ^ e_w) = (kummerZeta p ^ e_w) ^ a_g) :
    ∃ x : ℕ, φ_w ξ / (U_w * Y_w) = kummerZeta p ^ x ∧
      φ_g (φ_w ξ) / (φ_g U_w * U_g * Y_w') =
        (φ_w ξ / (U_w * Y_w)) ^ a_g * kummerZeta p ^ e_g := by
  have hz : kummerZeta p ≠ 0 := by
    intro h
    have h1 := norm_kummerZeta (show p ≠ 0 by omega)
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hζ0 : kummerZeta p ^ e₀ ≠ 0 := pow_ne_zero _ hz
  have hζw : kummerZeta p ^ e_w ≠ 0 := pow_ne_zero _ hz
  obtain ⟨h1, h2, -⟩ := twisted_kummer_cocycle_ratio φ_w φ_g ξ Y_v Y_w Y_w' U_w U_g
    (kummerZeta p ^ e₀) (kummerZeta p ^ e_w) (kummerZeta p ^ e_g) a_w a_g hYw hYw' hUw hUg
    hζ0 hζw hξ hYw_eq hYg_eq hζ₀w hζ₀g hζwg
  have hr1 : φ_w ξ / (U_w * Y_w) = kummerZeta p ^ (a_w * e₀ + e_w) := by
    rw [h1, ← pow_mul, ← pow_add, mul_comm e₀ a_w]
  exact ⟨a_w * e₀ + e_w, hr1, h2⟩

/-- The value `b_k = (m_2 - a(g) m_1) mod p` from approximations: if `r_1 = ζ ^ x` and
`r_2 = r_1 ^ a_g ζ ^ e_g` exactly, and `w_1`, `w_2` lie within `1 / (4p)` of `r_1`, `r_2`, then
`kummerRound p w_2 - a_g * kummerRound p w_1 = e_g` in `ZMod p`. -/
theorem kummer_bk_of_approx {p x e_g a_g : ℕ} (hp : 2 ≤ p) {r₁ r₂ w₁ w₂ : ℂ}
    (hr₁ : r₁ = kummerZeta p ^ x) (hr₂ : r₂ = r₁ ^ a_g * kummerZeta p ^ e_g)
    (hw₁ : ‖w₁ - r₁‖ < 1 / (4 * (p : ℝ))) (hw₂ : ‖w₂ - r₂‖ < 1 / (4 * (p : ℝ))) :
    kummerRound p w₂ - (a_g : ZMod p) * kummerRound p w₁ = (e_g : ZMod p) := by
  have hw₁' : kummerRound p w₁ = (x : ZMod p) := by
    apply kummerRound_eq_of_dist hp
    rw [← hr₁]
    exact hw₁
  have hr₂' : r₂ = kummerZeta p ^ (x * a_g + e_g) := by
    rw [hr₂, hr₁, ← pow_mul, ← pow_add]
  have hw₂' : kummerRound p w₂ = ((x * a_g + e_g : ℕ) : ZMod p) := by
    apply kummerRound_eq_of_dist hp
    rw [← hr₂']
    exact hw₂
  rw [hw₂', hw₁']
  push_cast
  ring

end KummerCocycle

end GaloisGroups.E2E.Primitive
