import GaloisGroups.E2E.NumberTheoryProg.P12Main
import GaloisGroups.E2E.Core.MatchLabel

/-!
# Proposition 1.2: numerics of the coordinate map

The program assigns to each approximation `x` of a root `ξ` of `N` the coordinate of `ξ`, the
label `i` with `ξ` a root of `g_i`, by matching `Γ(x) = -A(x)/(yx)` against the labelled roots of
`h` (`Core.matchLabelP`). This file bounds the error:

* `evalC l z = Σ l_k z^k`; `norm_evalC_le`: `‖evalC l z‖ ≤ ℓ¹(l) R^{|l|}`;
  `norm_evalC_sub_le`: `‖evalC l x - evalC l ξ‖ ≤ ‖x - ξ‖ |l| ℓ¹(l) R^{|l|}` for `‖x‖, ‖ξ‖ ≤ R`,
  `R ≥ 1`;
* `norm_root_ge`: a root of a monic `N ∈ ℤ[X]` with `N(0) ≠ 0` and `n` labelled distinct roots has
  `‖ξ‖ ≥ 2^{-(n-1) s}`, `s = size N`;
* `gammaQ`, `toC_gammaQ`: `Γ` on `ℚ(i)`;
* **`norm_gamma_sub_le`**: `‖Γ(x) - Γ(ξ)‖ ≤ 4 R ε |A| ℓ¹(A) R^{|A|} / ρ²` for `‖x - ξ‖ ≤ ε ≤ ρ/2`,
  `‖ξ‖ ≥ ρ`.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

/-- `Σ l_k z^k` over `ℂ`. -/
noncomputable def evalC (l : List ℤ) (z : ℂ) : ℂ := ((toPoly l).map (Int.castRingHom ℂ)).eval z

@[simp] theorem evalC_nil (z : ℂ) : evalC [] z = 0 := by simp [evalC]

theorem evalC_cons (a : ℤ) (l : List ℤ) (z : ℂ) : evalC (a :: l) z = a + z * evalC l z := by
  simp [evalC]

theorem norm_evalC_le (l : List ℤ) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖evalC l z‖ ≤ l1 l * R ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [evalC_cons, l1_cons, List.length_cons, pow_succ]
    have h1 : ‖(a : ℂ)‖ = (a.natAbs : ℝ) := by
      rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    have hRpow : (1 : ℝ) ≤ R ^ l.length := one_le_pow₀ hR
    calc ‖(a : ℂ) + z * evalC l z‖ ≤ ‖(a : ℂ)‖ + ‖z‖ * ‖evalC l z‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ a.natAbs * (R ^ l.length * R) + R * (l1 l * R ^ l.length) := by
          rw [h1]
          have hRR : (1 : ℝ) ≤ R ^ l.length * R := one_le_mul_of_one_le_of_one_le hRpow hR
          gcongr
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) hRR
      _ = ((a.natAbs + l1 l : ℕ) : ℝ) * (R ^ l.length * R) := by push_cast; ring

theorem norm_evalC_sub_le (l : List ℤ) {R : ℝ} (hR : 1 ≤ R) {x ξ : ℂ} (hx : ‖x‖ ≤ R)
    (hξ : ‖ξ‖ ≤ R) :
    ‖evalC l x - evalC l ξ‖ ≤ ‖x - ξ‖ * (l.length * l1 l * R ^ l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [evalC_cons, evalC_cons, l1_cons, List.length_cons]
    have e : (a : ℂ) + x * evalC l x - (a + ξ * evalC l ξ) =
        (x - ξ) * evalC l x + ξ * (evalC l x - evalC l ξ) := by ring
    rw [e]
    have hb := norm_evalC_le l hR hx
    have hRpow : (1 : ℝ) ≤ R ^ l.length := one_le_pow₀ hR
    have hε : 0 ≤ ‖x - ξ‖ := norm_nonneg _
    have hl1 : (l1 l : ℝ) ≤ (a.natAbs + l1 l : ℕ) := by push_cast; linarith [(Nat.cast_nonneg a.natAbs : (0:ℝ) ≤ _)]
    calc ‖(x - ξ) * evalC l x + ξ * (evalC l x - evalC l ξ)‖
        ≤ ‖x - ξ‖ * ‖evalC l x‖ + ‖ξ‖ * ‖evalC l x - evalC l ξ‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖x - ξ‖ * (l1 l * R ^ l.length) + R * (‖x - ξ‖ * (l.length * l1 l * R ^ l.length)) := by
          gcongr
      _ ≤ ‖x - ξ‖ * (((l.length + 1 : ℕ) : ℝ) * (l1 l : ℝ) * R ^ (l.length + 1)) := by
          have h0 : (0 : ℝ) ≤ l1 l := Nat.cast_nonneg _
          have hP : 0 ≤ ‖x - ξ‖ * l1 l * R ^ l.length * (R - 1) :=
            mul_nonneg (mul_nonneg (mul_nonneg hε h0) (pow_nonneg (by linarith) _)) (sub_nonneg.2 hR)
          rw [pow_succ]
          push_cast
          nlinarith [hP]
      _ ≤ ‖x - ξ‖ * (((l.length + 1 : ℕ) : ℝ) * ((a.natAbs + l1 l : ℕ) : ℝ) * R ^ (l.length + 1)) := by
          gcongr

/-! ### Roots of `N` are not too small -/

theorem norm_root_ge {N : ℤ[X]} (hm : N.Monic) (hsep : (fQ N).Separable) (ℓN : Labelling N)
    (h0 : N.coeff 0 ≠ 0) (t : Fin N.natDegree) :
    ((2 : ℝ) ^ ((N.natDegree - 1) * polySize N))⁻¹ ≤ ‖(ℓN t : ℂ)‖ := by
  classical
  have hprod := map_eq_prod_labels hm hsep ℓN
  have hL : (N.map (Int.castRingHom ℂ)).eval 0 = ((N.coeff 0 : ℤ) : ℂ) := by
    rw [← coeff_zero_eq_eval_zero, coeff_map]; rfl
  have hR : (∏ s, (X - C ((ℓN s : ℂ)))).eval 0 = ∏ s, (-(ℓN s : ℂ)) := by
    rw [eval_prod]; simp
  rw [hprod, hR] at hL
  have hnorm : (1 : ℝ) ≤ ∏ s, ‖(ℓN s : ℂ)‖ := by
    have h1 : ‖((N.coeff 0 : ℤ) : ℂ)‖ = ∏ s, ‖(ℓN s : ℂ)‖ := by
      rw [← hL, norm_prod]; simp
    rw [← h1, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h0
  have hle : ∀ s, ‖(ℓN s : ℂ)‖ ≤ 2 ^ polySize N := fun s => norm_root_le hm (ℓN s).2
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)] at hnorm
  have hrest : ∏ s ∈ Finset.univ.erase t, ‖(ℓN s : ℂ)‖ ≤ (2 ^ polySize N) ^ (N.natDegree - 1) := by
    calc ∏ s ∈ Finset.univ.erase t, ‖(ℓN s : ℂ)‖ ≤ ∏ s ∈ Finset.univ.erase t, (2 : ℝ) ^ polySize N :=
          by gcongr with s hs; exact hle s
      _ = (2 ^ polySize N) ^ (N.natDegree - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((N.natDegree - 1) * polySize N) := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos]
  calc (1 : ℝ) ≤ ‖(ℓN t : ℂ)‖ * ∏ s ∈ Finset.univ.erase t, ‖(ℓN s : ℂ)‖ := hnorm
    _ ≤ ‖(ℓN t : ℂ)‖ * (2 : ℝ) ^ ((N.natDegree - 1) * polySize N) :=
        mul_le_mul_of_nonneg_left (by rw [mul_comm, pow_mul]; exact hrest) (norm_nonneg _)

/-! ### The coordinate map `Γ` -/

/-- `Γ(x) = -A(x)/(yx)` on `ℚ(i)`. -/
def gammaQ (Al : List ℤ) (y : ℤ) (x : ℚ × ℚ) : ℚ × ℚ :=
  cdiv (csub (0, 0) (cevalZ Al x)) (cmul ((y : ℚ), 0) x)

theorem toC_gammaQ (Al : List ℤ) (y : ℤ) (x : ℚ × ℚ) :
    toC (gammaQ Al y x) = -evalC Al (toC x) / ((y : ℂ) * toC x) := by
  rw [gammaQ, toC_cdiv, toC_csub, toC_cmul, toC_cevalZ, toC_intPair]
  have : toC ((0 : ℚ), (0 : ℚ)) = 0 := by apply Complex.ext <;> simp [toC]
  rw [this, zero_sub]; rfl

/-- **The error of `Γ`.** -/
theorem norm_gamma_sub_le (Al : List ℤ) {y : ℤ} (hy : y ≠ 0) {R ρ : ℝ} (hR : 1 ≤ R) (hρ : 0 < ρ)
    {x ξ : ℂ} (hx : ‖x‖ ≤ R) (hξ : ‖ξ‖ ≤ R) (hξρ : ρ ≤ ‖ξ‖) (hxξ : ‖x - ξ‖ ≤ ρ / 2) :
    ‖-evalC Al x / ((y : ℂ) * x) - -evalC Al ξ / ((y : ℂ) * ξ)‖ ≤
      4 * R * ‖x - ξ‖ * ((Al.length + 1) * l1 Al * R ^ Al.length) / ρ ^ 2 := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ ‖(y : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hy
  have hxρ : ρ / 2 ≤ ‖x‖ := by
    have := norm_sub_norm_le ξ x
    rw [norm_sub_rev] at this
    linarith
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxρ; linarith
  have hξ0 : ξ ≠ 0 := fun h => by rw [h, norm_zero] at hξρ; linarith
  have e : -evalC Al x / ((y : ℂ) * x) - -evalC Al ξ / ((y : ℂ) * ξ) =
      (-(ξ * (evalC Al x - evalC Al ξ)) + evalC Al ξ * (x - ξ)) / ((y : ℂ) * x * ξ) := by
    field_simp; ring
  rw [e, norm_div, norm_mul, norm_mul]
  set ε := ‖x - ξ‖
  have hε : 0 ≤ ε := norm_nonneg _
  have hM0 : (0 : ℝ) ≤ l1 Al * R ^ Al.length := by positivity
  have hnum : ‖-(ξ * (evalC Al x - evalC Al ξ)) + evalC Al ξ * (x - ξ)‖ ≤
      2 * R * ε * ((Al.length + 1) * l1 Al * R ^ Al.length) := by
    have h1 := norm_evalC_sub_le Al hR hx hξ
    have h2 := norm_evalC_le Al hR hξ
    calc ‖-(ξ * (evalC Al x - evalC Al ξ)) + evalC Al ξ * (x - ξ)‖
        ≤ ‖ξ‖ * ‖evalC Al x - evalC Al ξ‖ + ‖evalC Al ξ‖ * ε := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg, norm_mul, norm_mul]
      _ ≤ R * (ε * (Al.length * l1 Al * R ^ Al.length)) + (l1 Al * R ^ Al.length) * ε := by
          gcongr
      _ ≤ 2 * R * ε * ((Al.length + 1) * l1 Al * R ^ Al.length) := by
          have hlen : (0 : ℝ) ≤ Al.length := Nat.cast_nonneg _
          nlinarith [mul_nonneg hε hM0, mul_nonneg (mul_nonneg hε hM0) hlen,
            mul_le_mul_of_nonneg_right hR (mul_nonneg hε hM0)]
  have hden : ρ ^ 2 / 2 ≤ ‖(y : ℂ)‖ * ‖x‖ * ‖ξ‖ := by
    have : ρ / 2 * ρ ≤ ‖x‖ * ‖ξ‖ := mul_le_mul hxρ hξρ hρ.le (norm_nonneg _)
    nlinarith [norm_nonneg x, norm_nonneg ξ, mul_nonneg (norm_nonneg x) (norm_nonneg ξ)]
  have hdpos : 0 < ρ ^ 2 / 2 := by positivity
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  calc ‖-(ξ * (evalC Al x - evalC Al ξ)) + evalC Al ξ * (x - ξ)‖ * ρ ^ 2
      ≤ 2 * R * ε * ((Al.length + 1) * l1 Al * R ^ Al.length) * ρ ^ 2 := by gcongr
    _ = 4 * R * ε * ((Al.length + 1) * l1 Al * R ^ Al.length) * (ρ ^ 2 / 2) := by ring
    _ ≤ 4 * R * ε * ((Al.length + 1) * l1 Al * R ^ Al.length) * (‖(y : ℂ)‖ * ‖x‖ * ‖ξ‖) := by
        gcongr
/-! ### The precision of the program -/

/-- The exponent of the coordinate matching. -/
def gammaExp (N h : ℤ[X]) (Al : List ℤ) : ℕ :=
  8 + Nat.size (l1 Al) + 7 * (polySize N + 1) + 2 * N.natDegree * polySize N +
    (polySize h + 1) * h.natDegree ^ 2

/-- The precision of the root approximations of `N`: labelling (`rootSep`) and matching. -/
def coordPrec (N h : ℤ[X]) (Al : List ℤ) : ℕ :=
  (polySize N + 1) * N.natDegree ^ 2 + 2 + gammaExp N h Al

theorem two_zpow_neg (P : ℕ) : (2 : ℝ) ^ (-(P : ℤ)) = ((2 : ℝ) ^ P)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

theorem two_pow_le_two_pow {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  pow_le_pow_right₀ (by norm_num) h

/-- **The coordinate is matched.** If `ξ` is a root of `N` and of `g_i`, i.e.
`A(ξ) + y r_i ξ = 0`, and `x` approximates `ξ` to `coordPrec` bits, then `Γ(x)` is three times closer
to `r_i` than the separation of the roots of `h`. -/
theorem coord_match {N h : ℤ[X]} (hNm : N.Monic) (hNsep : (fQ N).Separable) (ℓN : Labelling N)
    (hN0 : N.coeff 0 ≠ 0) (hhm : h.Monic) (hhsep : (fQ h).Separable) (ℓh : Labelling h)
    (Al : List ℤ) (hAl : Al.length = 6) {y : ℤ} (hy : y ≠ 0) (t : Fin N.natDegree)
    (i : Fin h.natDegree) (hrel : evalC Al (ℓN t) + y * ℓh i * ℓN t = 0) (x : ℚ × ℚ)
    (hx : ‖toC x - ℓN t‖ < (2 : ℝ) ^ (-(coordPrec N h Al : ℤ))) :
    6 * ‖toC (gammaQ Al y x) - ℓh i‖ < ((2 : ℝ) ^ ((polySize h + 1) * h.natDegree ^ 2))⁻¹ := by
  set ξ : ℂ := (ℓN t : ℂ)
  set E := (polySize h + 1) * h.natDegree ^ 2
  set P := coordPrec N h Al
  set R : ℝ := 2 ^ (polySize N + 1)
  set ρ : ℝ := ((2 : ℝ) ^ ((N.natDegree - 1) * polySize N))⁻¹
  have hR1 : (1 : ℝ) ≤ R := one_le_pow₀ (by norm_num)
  have hρ : 0 < ρ := by positivity
  have hξs : ‖ξ‖ ≤ 2 ^ polySize N := norm_root_le hNm (ℓN t).2
  have hξR : ‖ξ‖ ≤ R := hξs.trans (two_pow_le_two_pow (by omega))
  have hξρ : ρ ≤ ‖ξ‖ := norm_root_ge hNm hNsep ℓN hN0 t
  set ε := ‖toC x - ξ‖
  have hε2 : ε < ((2 : ℝ) ^ P)⁻¹ := by rw [← two_zpow_neg]; exact hx
  have hPge : (N.natDegree - 1) * polySize N + 1 ≤ P := by
    have h1 : (N.natDegree - 1) * polySize N ≤ 2 * N.natDegree * polySize N := by
      calc (N.natDegree - 1) * polySize N ≤ N.natDegree * polySize N :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ 2 * N.natDegree * polySize N := by nlinarith
    have hPdef : P = (polySize N + 1) * N.natDegree ^ 2 + 2 + (8 + Nat.size (l1 Al) +
        7 * (polySize N + 1) + 2 * N.natDegree * polySize N + E) := rfl
    omega
  have hερ : ε ≤ ρ / 2 := by
    have h1 : ((2 : ℝ) ^ P)⁻¹ ≤ ((2 : ℝ) ^ ((N.natDegree - 1) * polySize N + 1))⁻¹ :=
      inv_anti₀ (by positivity) (two_pow_le_two_pow hPge)
    have h2 : ((2 : ℝ) ^ ((N.natDegree - 1) * polySize N + 1))⁻¹ = ρ / 2 := by rw [pow_succ, mul_inv]; ring
    linarith
  have hxR : ‖toC x‖ ≤ R := by
    have h1 : ‖toC x‖ ≤ ‖ξ‖ + ε := by
      have := norm_sub_norm_le (toC x) ξ; linarith
    have hε1 : ε ≤ 1 := by
      have : ((2 : ℝ) ^ P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    have : (2 : ℝ) ^ polySize N + 1 ≤ R := by
      simp only [R, pow_succ]; have := one_le_pow₀ (M₀ := ℝ) (n := polySize N) (by norm_num : (1:ℝ) ≤ 2)
      linarith
    linarith
  -- `Γ(ξ) = r_i`
  have hξ0 : ξ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hξρ; linarith
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hΓξ : -evalC Al ξ / ((y : ℂ) * ξ) = ℓh i := by
    rw [div_eq_iff (mul_ne_zero hyC hξ0)]
    linear_combination (-1 : ℂ) * hrel
  have hΓ := norm_gamma_sub_le Al hy hR1 hρ hxR hξR hξρ hερ
  rw [hΓξ, ← toC_gammaQ, hAl] at hΓ
  -- the arithmetic of the exponents
  have hl1 : (l1 Al : ℝ) < 2 ^ Nat.size (l1 Al) := by exact_mod_cast Nat.lt_size_self _
  have hKey : 6 * (4 * R * ε * ((6 + 1) * l1 Al * R ^ 6) / ρ ^ 2) < ((2 : ℝ) ^ E)⁻¹ := by
    have hρ2 : ρ ^ 2 = ((2 : ℝ) ^ (2 * ((N.natDegree - 1) * polySize N)))⁻¹ := by
      simp only [ρ]; rw [inv_pow, ← pow_mul, mul_comm]
    rw [hρ2, div_inv_eq_mul]
    have hpow : (168 : ℝ) * (2 : ℝ) ^ Nat.size (l1 Al) * R ^ 7 * 2 ^ (2 * ((N.natDegree - 1) * polySize N)) * 2 ^ E ≤
        2 ^ P := by
      have h84 : (168 : ℝ) ≤ 2 ^ 8 := by norm_num
      have hR7 : R ^ 7 = 2 ^ (7 * (polySize N + 1)) := by simp only [R]; rw [← pow_mul, mul_comm]
      rw [hR7]
      calc (168 : ℝ) * 2 ^ Nat.size (l1 Al) * 2 ^ (7 * (polySize N + 1)) * 2 ^ (2 * ((N.natDegree - 1) * polySize N)) * 2 ^ E
          ≤ 2 ^ 8 * 2 ^ Nat.size (l1 Al) * 2 ^ (7 * (polySize N + 1)) * 2 ^ (2 * ((N.natDegree - 1) * polySize N)) * 2 ^ E := by
            gcongr
        _ = 2 ^ (8 + Nat.size (l1 Al) + 7 * (polySize N + 1) + 2 * ((N.natDegree - 1) * polySize N) + E) := by
            simp only [pow_add]
        _ ≤ 2 ^ P := two_pow_le_two_pow (by
            have h1 : 2 * ((N.natDegree - 1) * polySize N) ≤ 2 * N.natDegree * polySize N := by
              have : (N.natDegree - 1) * polySize N ≤ N.natDegree * polySize N :=
                Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              nlinarith
            have hPdef : P = (polySize N + 1) * N.natDegree ^ 2 + 2 + (8 + Nat.size (l1 Al) +
                7 * (polySize N + 1) + 2 * N.natDegree * polySize N + E) := rfl
            omega)
    have hεpos : 0 ≤ ε := norm_nonneg _
    have hR0 : (0 : ℝ) ≤ R := by positivity
    have hE0 : (0 : ℝ) < 2 ^ E := by positivity
    have hP0 : (0 : ℝ) < 2 ^ P := by positivity
    have hD0 : (0 : ℝ) ≤ 2 ^ (2 * ((N.natDegree - 1) * polySize N)) := by positivity
    -- `3 · 4 · R · ε · 7 · l1 · R^6 · D < 2^{-E}`
    have hlhs : 6 * (4 * R * ε * ((6 + 1) * l1 Al * R ^ 6) * 2 ^ (2 * ((N.natDegree - 1) * polySize N))) =
        168 * (l1 Al : ℝ) * R ^ 7 * 2 ^ (2 * ((N.natDegree - 1) * polySize N)) * ε := by ring
    rw [hlhs, inv_eq_one_div, lt_div_iff₀ hE0]
    calc 168 * (l1 Al : ℝ) * R ^ 7 * 2 ^ (2 * ((N.natDegree - 1) * polySize N)) * ε * 2 ^ E
        ≤ (168 * (2 : ℝ) ^ Nat.size (l1 Al) * R ^ 7 * 2 ^ (2 * ((N.natDegree - 1) * polySize N)) * 2 ^ E) * ε := by
          have : 168 * (l1 Al : ℝ) * R ^ 7 * 2 ^ (2 * ((N.natDegree - 1) * polySize N)) * ε * 2 ^ E =
              (168 * (l1 Al : ℝ) * R ^ 7 * 2 ^ (2 * ((N.natDegree - 1) * polySize N)) * 2 ^ E) * ε := by ring
          rw [this]
          gcongr
      _ ≤ 2 ^ P * ε := by gcongr
      _ < 2 ^ P * ((2 : ℝ) ^ P)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hP0.ne'
  calc 6 * ‖toC (gammaQ Al y x) - ℓh i‖ ≤ 6 * (4 * R * ε * ((6 + 1) * l1 Al * R ^ 6) / ρ ^ 2) := by
        gcongr
        exact_mod_cast hΓ
    _ < ((2 : ℝ) ^ E)⁻¹ := hKey
/-- Points outside the box `|re|, |im| ≤ 2^T` are replaced by `0` (bounded input size). -/
def clampC (T : ℕ) (z : ℚ × ℚ) : ℚ × ℚ :=
  if |z.1| ≤ (2 : ℚ) ^ T ∧ |z.2| ≤ (2 : ℚ) ^ T then z else (0, 0)

/-- The point matched against the roots of `h`: `Γ(x)`, clamped and rounded to `2^{-(E+3)}`,
`E = (size h + 1) k²`. -/
def coordPt (h : ℤ[X]) (Al : List ℤ) (y : ℤ) (x : ℚ × ℚ) : ℚ × ℚ :=
  roundC ((polySize h + 1) * h.natDegree ^ 2 + 3) (clampC (polySize h + 1) (gammaQ Al y x))

/-- **The matched point labels the right root of `h`.** -/
theorem coordPt_match {N h : ℤ[X]} (hNm : N.Monic) (hNsep : (fQ N).Separable) (ℓN : Labelling N)
    (hN0 : N.coeff 0 ≠ 0) (hhm : h.Monic) (hhsep : (fQ h).Separable) (ℓh : Labelling h)
    (Al : List ℤ) (hAl : Al.length = 6) {y : ℤ} (hy : y ≠ 0) (t : Fin N.natDegree)
    (i : Fin h.natDegree) (hrel : evalC Al (ℓN t) + y * ℓh i * ℓN t = 0) (x : ℚ × ℚ)
    (hx : ‖toC x - ℓN t‖ < (2 : ℝ) ^ (-(coordPrec N h Al : ℤ))) :
    ∀ j, j ≠ i → 3 * ‖toC (coordPt h Al y x) - ℓh i‖ < ‖(ℓh i : ℂ) - ℓh j‖ := by
  intro j hji
  set E := (polySize h + 1) * h.natDegree ^ 2
  set z := gammaQ Al y x
  have h6 := coord_match hNm hNsep ℓN hN0 hhm hhsep ℓh Al hAl hy t i hrel x hx
  have hE1 : ((2 : ℝ) ^ E)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hzr : ‖toC z - ℓh i‖ < 1 := by linarith [norm_nonneg (toC z - ℓh i)]
  have hri : ‖(ℓh i : ℂ)‖ ≤ 2 ^ polySize h := norm_root_le hhm (ℓh i).2
  have hzn : ‖toC z‖ ≤ 2 ^ (polySize h + 1) := by
    have := norm_sub_norm_le (toC z) (ℓh i)
    rw [pow_succ]
    have : (1 : ℝ) ≤ 2 ^ polySize h := one_le_pow₀ (by norm_num)
    linarith
  have hclamp : clampC (polySize h + 1) z = z := by
    unfold clampC
    rw [if_pos]
    constructor
    · have : |((z.1 : ℚ) : ℝ)| ≤ 2 ^ (polySize h + 1) := by
        have h1 := Complex.abs_re_le_norm (toC z)
        have hre : (toC z).re = ((z.1 : ℚ) : ℝ) := rfl
        rw [hre] at h1
        linarith
      exact_mod_cast this
    · have : |((z.2 : ℚ) : ℝ)| ≤ 2 ^ (polySize h + 1) := by
        have h1 := Complex.abs_im_le_norm (toC z)
        have him : (toC z).im = ((z.2 : ℚ) : ℝ) := rfl
        rw [him] at h1
        linarith
      exact_mod_cast this
  have hround := norm_toC_roundC_sub (E + 3) z
  rw [two_zpow_neg] at hround
  have hsep := rootSep hhm hhsep (ℓh i).2 (ℓh j).2
    (fun h0 => hji (ℓh.injective (Subtype.ext h0)).symm)
  have hpow : ((2 : ℝ) ^ (E + 3))⁻¹ = ((2 : ℝ) ^ E)⁻¹ / 8 := by
    rw [pow_add]; norm_num; ring
  have htri : ‖toC (coordPt h Al y x) - ℓh i‖ ≤ ‖toC (roundC (E + 3) z) - toC z‖ + ‖toC z - ℓh i‖ := by
    rw [coordPt, hclamp]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ E)⁻¹ := by positivity
  calc 3 * ‖toC (coordPt h Al y x) - ℓh i‖ < ((2 : ℝ) ^ E)⁻¹ := by
        rw [hpow] at hround; linarith
    _ ≤ ‖(ℓh i : ℂ) - ℓh j‖ := hsep
end GaloisGroups.E2E.NumberTheoryProg
