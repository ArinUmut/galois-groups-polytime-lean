import GaloisGroups.E2E.Precision.CoeffBound

/-!
# Rounding and identification from approximations (Section 2.1)

Numerical approximation is modelled by explicit error bounds.

* Rounding: a real or complex number within `1/2` of an integer `n` rounds to `n`
  (`round_eq_of_abs_sub_lt`, `roundC_eq_of_norm_sub_lt`), and a complex polynomial whose
  coefficients lie within `1/2` of those of `P ∈ ℤ[X]` rounds to `P` (`roundPoly_eq`).
* Identification: if distinct elements of `E` are at distance at least `s`, an approximation
  within `s/2` of an element of `E` identifies it (`existsUnique_near`), and approximations within
  `s/4` decide equalities (`eq_iff_norm_approx_lt`). With the separation `s = (2B)^(-M²)` of
  `separation`, this is `eq_iff_norm_approx_lt_of_conjClosed`; approximations to
  `P ≥ (b + 1) M² + 2` bits suffice when `B ≤ 2^b` (`two_zpow_neg_le_sep_div_four`).
* Computing a polynomial by rounding: if `|e i| ≤ B` and `|ẽ i - e i| ≤ δ`, the coefficients of
  `∏ (X - ẽ i)` and `∏ (X - e i)` differ by at most `(1 + B + δ)^M - (1 + B)^M`
  (`norm_coeff_prod_X_sub_C_sub_le`), which is at most `M δ (1 + B + δ)^(M-1)`
  (`pow_succ_sub_pow_succ_le`). When this is less than `1/2`, rounding the coefficients of
  `∏ (X - ẽ i)` returns the integer polynomial (`roundPoly_prod_eq`,
  `exists_int_poly_roundPoly_eq`).
-/

namespace GaloisGroups

open Polynomial

/-! ### Rounding to integers -/

/-- A real number within `1/2` of an integer `n` rounds to `n`. -/
theorem round_eq_of_abs_sub_lt {x : ℝ} {n : ℤ} (h : |x - n| < 1 / 2) : round x = n := by
  rw [round_eq_iff, Set.mem_Ico]
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

/-- Rounding a complex number to the nearest integer of its real part. -/
noncomputable def roundC (z : ℂ) : ℤ := round z.re

/-- A complex number within `1/2` of an integer `n` rounds to `n`. -/
theorem roundC_eq_of_norm_sub_lt {z : ℂ} {n : ℤ} (h : ‖z - n‖ < 1 / 2) : roundC z = n := by
  apply round_eq_of_abs_sub_lt
  calc |z.re - n| = |(z - n).re| := by simp
    _ ≤ ‖z - n‖ := Complex.abs_re_le_norm _
    _ < 1 / 2 := h

/-- Rounding the coefficients of degree at most `N` of a complex polynomial. -/
noncomputable def roundPoly (p : ℂ[X]) (N : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (N + 1), C (roundC (p.coeff k)) * X ^ k

theorem coeff_roundPoly (p : ℂ[X]) (N k : ℕ) :
    (roundPoly p N).coeff k = if k ≤ N then roundC (p.coeff k) else 0 := by
  classical
  simp only [roundPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- **Exact rounding.** If `P ∈ ℤ[X]` has degree at most `N` and every coefficient of degree at
most `N` of `p ∈ ℂ[X]` lies within `1/2` of the corresponding coefficient of `P`, then rounding
the coefficients of `p` returns `P`. -/
theorem roundPoly_eq {p : ℂ[X]} {P : ℤ[X]} {N : ℕ} (hN : P.natDegree ≤ N)
    (h : ∀ k ≤ N, ‖p.coeff k - (P.coeff k : ℂ)‖ < 1 / 2) : roundPoly p N = P := by
  ext k
  rw [coeff_roundPoly]
  split_ifs with hk
  · exact roundC_eq_of_norm_sub_lt (h k hk)
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-! ### Identification of approximate values -/

/-- **Identification.** If distinct elements of `E` are at distance at least `s`, then at most
one element of `E` lies within `s/2` of a given `z`. -/
theorem eq_of_norm_sub_lt_half {E : Finset ℂ} {s : ℝ}
    (hsep : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → s ≤ ‖a - b‖) {z a b : ℂ} (ha : a ∈ E) (hb : b ∈ E)
    (hza : ‖z - a‖ < s / 2) (hzb : ‖z - b‖ < s / 2) : a = b := by
  by_contra hab
  have h1 := hsep a ha b hb hab
  have h2 : ‖a - b‖ ≤ ‖z - b‖ + ‖z - a‖ := by
    calc ‖a - b‖ = ‖(z - b) - (z - a)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ ‖z - b‖ + ‖z - a‖ := norm_sub_le _ _
  linarith

/-- An approximation within `s/2` of an element `a` of `E` identifies `a`: it is the unique
element of `E` within `s/2` of the approximation. -/
theorem existsUnique_near {E : Finset ℂ} {s : ℝ}
    (hsep : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → s ≤ ‖a - b‖) {z a : ℂ} (ha : a ∈ E)
    (hza : ‖z - a‖ < s / 2) : ∃! b, b ∈ E ∧ ‖z - b‖ < s / 2 :=
  ⟨a, ⟨ha, hza⟩, fun _ hb => (eq_of_norm_sub_lt_half hsep ha hb.1 hza hb.2).symm⟩

/-- **Deciding equality.** Approximations `a'`, `b'` within `s/4` of elements `a`, `b` of `E`
decide whether `a = b`: this holds if and only if `|a' - b'| < s/2`. -/
theorem eq_iff_norm_approx_lt {E : Finset ℂ} {s : ℝ}
    (hsep : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → s ≤ ‖a - b‖) {a b a' b' : ℂ} (ha : a ∈ E) (hb : b ∈ E)
    (ha' : ‖a' - a‖ < s / 4) (hb' : ‖b' - b‖ < s / 4) : a = b ↔ ‖a' - b'‖ < s / 2 := by
  constructor
  · rintro rfl
    calc ‖a' - b'‖ = ‖(a' - a) - (b' - a)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖a' - a‖ + ‖b' - a‖ := norm_sub_le _ _
      _ < s / 4 + s / 4 := add_lt_add ha' hb'
      _ = s / 2 := by ring
  · intro h
    by_contra hab
    have h1 := hsep a ha b hb hab
    have h2 : ‖a - b‖ ≤ ‖a' - a‖ + ‖a' - b'‖ + ‖b' - b‖ := by
      calc ‖a - b‖ = ‖(a' - b') - (a' - a) + (b' - b)‖ := by congr 1; ring
        _ ≤ ‖(a' - b') - (a' - a)‖ + ‖b' - b‖ := norm_add_le _ _
        _ ≤ ‖a' - b'‖ + ‖a' - a‖ + ‖b' - b‖ := by
            gcongr
            exact norm_sub_le _ _
        _ = ‖a' - a‖ + ‖a' - b'‖ + ‖b' - b‖ := by ring
    linarith

/-- **Section 2.1, deciding equalities in `E`.** For a conjugate-closed family `E` of `M`
algebraic integers of absolute value at most `B ≥ 1`, approximations within `(2B)^(-M²)/4` of
`a, b ∈ E` decide whether `a = b`. -/
theorem eq_iff_norm_approx_lt_of_conjClosed {E : Finset ℂ} (hE : ConjClosed E)
    (hint : ∀ e ∈ E, IsIntegral ℤ e) {B : ℝ} (hB : 1 ≤ B) (hEB : ∀ e ∈ E, ‖e‖ ≤ B)
    {a b a' b' : ℂ} (ha : a ∈ E) (hb : b ∈ E)
    (ha' : ‖a' - a‖ < ((2 * B) ^ (E.card ^ 2))⁻¹ / 4)
    (hb' : ‖b' - b‖ < ((2 * B) ^ (E.card ^ 2))⁻¹ / 4) :
    a = b ↔ ‖a' - b'‖ < ((2 * B) ^ (E.card ^ 2))⁻¹ / 2 :=
  eq_iff_norm_approx_lt (fun _ hx _ hy hxy => separation hE hint hB hEB hx hy hxy) ha hb ha' hb'

/-- **Section 2.1, identifying an approximate value.** For `E` as above, an approximation within
`(2B)^(-M²)/2` of an element of `E` determines it. -/
theorem existsUnique_near_of_conjClosed {E : Finset ℂ} (hE : ConjClosed E)
    (hint : ∀ e ∈ E, IsIntegral ℤ e) {B : ℝ} (hB : 1 ≤ B) (hEB : ∀ e ∈ E, ‖e‖ ≤ B) {z a : ℂ}
    (ha : a ∈ E) (hza : ‖z - a‖ < ((2 * B) ^ (E.card ^ 2))⁻¹ / 2) :
    ∃! b, b ∈ E ∧ ‖z - b‖ < ((2 * B) ^ (E.card ^ 2))⁻¹ / 2 :=
  existsUnique_near (fun _ hx _ hy hxy => separation hE hint hB hEB hx hy hxy) ha hza

/-- **Precision in bits.** If `1 ≤ B ≤ 2^b` and `P ≥ (b + 1) M² + 2`, then
`2^(-P) ≤ (2B)^(-M²)/4`; so approximations to `P = O(M² log B)` bits satisfy the hypotheses of
`eq_iff_norm_approx_lt_of_conjClosed`. -/
theorem two_zpow_neg_le_sep_div_four {B : ℝ} {b M P : ℕ} (hB1 : 1 ≤ B) (hB : B ≤ 2 ^ b)
    (hP : (b + 1) * M ^ 2 + 2 ≤ P) : (2 : ℝ) ^ (-(P : ℤ)) ≤ ((2 * B) ^ (M ^ 2))⁻¹ / 4 := by
  have h2B : 2 * B ≤ 2 ^ (b + 1) := by rw [pow_succ]; linarith
  have hpos : 0 < (2 * B) ^ (M ^ 2) * 4 := by positivity
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv, ← mul_inv]
  apply inv_anti₀ hpos
  calc (2 * B) ^ (M ^ 2) * 4 ≤ (2 ^ (b + 1)) ^ (M ^ 2) * 4 := by
        gcongr
    _ = 2 ^ ((b + 1) * M ^ 2 + 2) := by rw [← pow_mul, pow_add]; norm_num
    _ ≤ 2 ^ P := pow_le_pow_right₀ (by norm_num) hP

/-! ### Perturbation of products and of the coefficients of `∏ (X - e i)` -/

/-- **Perturbation of a product.** If `|f i| ≤ B` and `|g i - f i| ≤ δ` on `t`, then
`|∏ g - ∏ f| ≤ (B + δ)^|t| - B^|t|`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (t : Finset ι) (f g : ι → ℂ) {B δ : ℝ} (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hf : ∀ i ∈ t, ‖f i‖ ≤ B) (hfg : ∀ i ∈ t, ‖g i - f i‖ ≤ δ) :
    ‖∏ i ∈ t, g i - ∏ i ∈ t, f i‖ ≤ (B + δ) ^ t.card - B ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hprod := norm_prod_le_pow_card t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hga : ‖g a‖ ≤ B + δ := by
      calc ‖g a‖ = ‖f a + (g a - f a)‖ := by rw [add_sub_cancel]
        _ ≤ ‖f a‖ + ‖g a - f a‖ := norm_add_le _ _
        _ ≤ B + δ := add_le_add hfa hfga
    have key : g a * ∏ i ∈ t, g i - f a * ∏ i ∈ t, f i =
        g a * (∏ i ∈ t, g i - ∏ i ∈ t, f i) + (g a - f a) * ∏ i ∈ t, f i := by ring
    rw [key]
    calc ‖g a * (∏ i ∈ t, g i - ∏ i ∈ t, f i) + (g a - f a) * ∏ i ∈ t, f i‖
        ≤ ‖g a‖ * ‖∏ i ∈ t, g i - ∏ i ∈ t, f i‖ + ‖g a - f a‖ * ‖∏ i ∈ t, f i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (B + δ) * ((B + δ) ^ t.card - B ^ t.card) + δ * B ^ t.card :=
          add_le_add (mul_le_mul hga ih' (norm_nonneg _) (by linarith))
            (mul_le_mul hfga hprod (norm_nonneg _) hδ)
      _ = (B + δ) ^ (t.card + 1) - B ^ (t.card + 1) := by ring

/-- One term of the difference of two binomial expansions:
`C(n, j) ((B + δ)^j - B^j) ≤ (1 + (B + δ))^n - (1 + B)^n` for `B, δ ≥ 0`, `j ≤ n`. -/
theorem choose_mul_pow_sub_le {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) {n j : ℕ} (hj : j ≤ n) :
    (n.choose j : ℝ) * ((B + δ) ^ j - B ^ j) ≤ (1 + (B + δ)) ^ n - (1 + B) ^ n := by
  rw [add_comm 1 (B + δ), add_comm 1 B, add_pow (B + δ) 1 n, add_pow B 1 n, ← Finset.sum_sub_distrib]
  have hmem : j ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun m => (B + δ) ^ m * 1 ^ (n - m) * (n.choose m : ℝ) -
      B ^ m * 1 ^ (n - m) * (n.choose m : ℝ)) (fun m _ => ?_) hmem)
  · simp only [one_pow, mul_one]
    ring
  · simp only [one_pow, mul_one]
    have : B ^ m ≤ (B + δ) ^ m := pow_le_pow_left₀ hB (by linarith) m
    exact sub_nonneg.2 (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))

/-- **Perturbation of coefficients.** If `|f i| ≤ B` and `|g i - f i| ≤ δ` on `s`, the
coefficients of `∏ (X - g i)` and `∏ (X - f i)` differ by at most
`(1 + (B + δ))^|s| - (1 + B)^|s|`. -/
theorem norm_coeff_prod_X_sub_C_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (hfg : ∀ i ∈ s, ‖g i - f i‖ ≤ δ)
    (k : ℕ) :
    ‖(∏ i ∈ s, (X - C (g i))).coeff k - (∏ i ∈ s, (X - C (f i))).coeff k‖ ≤
      (1 + (B + δ)) ^ s.card - (1 + B) ^ s.card := by
  classical
  have hprod : ∀ h : ι → ℂ, ∏ i ∈ s, (X - C (h i)) = ((s.val.map h).map fun t => X - C t).prod := by
    intro h
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hcard : ∀ h : ι → ℂ, Multiset.card (s.val.map h) = s.card := by simp
  rw [hprod g, hprod f]
  by_cases hk : k ≤ s.card
  · rw [Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk),
      Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, hcard,
      Finset.esymm_map_val, Finset.esymm_map_val, ← mul_sub, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, ← Finset.sum_sub_distrib]
    calc ‖∑ t ∈ s.powersetCard (s.card - k), (∏ i ∈ t, g i - ∏ i ∈ t, f i)‖
        ≤ ∑ t ∈ s.powersetCard (s.card - k), ‖∏ i ∈ t, g i - ∏ i ∈ t, f i‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ s.powersetCard (s.card - k), ((B + δ) ^ (s.card - k) - B ^ (s.card - k)) := by
          apply Finset.sum_le_sum
          intro t ht
          rw [Finset.mem_powersetCard] at ht
          rw [← ht.2]
          exact norm_prod_sub_prod_le t f g hB hδ (fun i hi => hf i (ht.1 hi))
            (fun i hi => hfg i (ht.1 hi))
      _ = (s.card.choose (s.card - k) : ℝ) * ((B + δ) ^ (s.card - k) - B ^ (s.card - k)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      _ ≤ (1 + (B + δ)) ^ s.card - (1 + B) ^ s.card :=
          choose_mul_pow_sub_le hB hδ (Nat.sub_le _ _)
  · have hdeg : ∀ h : ι → ℂ, ((s.val.map h).map fun t => X - C t).prod.natDegree < k := by
      intro h
      rw [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
      omega
    rw [coeff_eq_zero_of_natDegree_lt (hdeg g), coeff_eq_zero_of_natDegree_lt (hdeg f), sub_zero,
      norm_zero, sub_nonneg]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _

/-- **Mean value bound.** For `0 ≤ y ≤ x`, `x^(n+1) - y^(n+1) ≤ (n + 1) (x - y) x^n`. -/
theorem pow_succ_sub_pow_succ_le {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (n : ℕ) :
    x ^ (n + 1) - y ^ (n + 1) ≤ (n + 1) * (x - y) * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : 0 ≤ x := hy.trans hxy
    have hyx : y ^ (n + 1) ≤ x ^ (n + 1) := pow_le_pow_left₀ hy hxy _
    calc x ^ (n + 1 + 1) - y ^ (n + 1 + 1)
        = x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by ring
      _ ≤ x * ((n + 1) * (x - y) * x ^ n) + (x - y) * x ^ (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hx)
            (mul_le_mul_of_nonneg_left hyx (sub_nonneg.2 hxy))
      _ = ((n + 1 : ℕ) + 1 : ℝ) * (x - y) * x ^ (n + 1) := by push_cast; ring

/-- **Computing a polynomial by rounding.** Let `P ∈ ℤ[X]` map to `∏_{i ∈ s} (X - e i)`, with
`|e i| ≤ B`, and let `|ẽ i - e i| ≤ δ`. If `(1 + (B + δ))^|s| - (1 + B)^|s| < 1/2`, rounding the
coefficients of `∏_{i ∈ s} (X - ẽ i)` returns `P`. -/
theorem roundPoly_prod_eq {ι : Type*} (s : Finset ι) (e e' : ι → ℂ) {P : ℤ[X]}
    (hP : P.map (Int.castRingHom ℂ) = ∏ i ∈ s, (X - C (e i))) {B δ : ℝ} (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (he : ∀ i ∈ s, ‖e i‖ ≤ B) (he' : ∀ i ∈ s, ‖e' i - e i‖ ≤ δ)
    (hsmall : (1 + (B + δ)) ^ s.card - (1 + B) ^ s.card < 1 / 2) :
    roundPoly (∏ i ∈ s, (X - C (e' i))) s.card = P := by
  classical
  have hdeg : P.natDegree = s.card := by
    rw [← natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int P, hP,
      natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (e i))]
    simp
  refine roundPoly_eq hdeg.le fun k _ => ?_
  have hc : (P.coeff k : ℂ) = (∏ i ∈ s, (X - C (e i))).coeff k := by
    rw [← hP, coeff_map]
    simp
  rw [hc]
  exact (norm_coeff_prod_X_sub_C_sub_le s e e' hB hδ he he' k).trans_lt hsmall

/-- **Section 2.1, the polynomial of a family computed by rounding.** Let `E` be a
conjugate-closed family of algebraic integers with `|e| ≤ B`, and let `e' e` approximate each
`e ∈ E` within `δ`, where `(1 + (B + δ))^|E| - (1 + B)^|E| < 1/2`. Then rounding the coefficients
of `∏_{e ∈ E} (X - e' e)` gives the monic integer polynomial `P` with `P ↦ ∏_{e ∈ E} (X - e)`,
whose coefficients are bounded by `(1 + B)^|E|`. -/
theorem exists_int_poly_roundPoly_eq {E : Finset ℂ} (hE : ConjClosed E)
    (hint : ∀ e ∈ E, IsIntegral ℤ e) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hEB : ∀ e ∈ E, ‖e‖ ≤ B) (e' : ℂ → ℂ) (he' : ∀ e ∈ E, ‖e' e - e‖ ≤ δ)
    (hsmall : (1 + (B + δ)) ^ E.card - (1 + B) ^ E.card < 1 / 2) :
    ∃ P : ℤ[X], P.Monic ∧ P.map (Int.castRingHom ℂ) = ∏ e ∈ E, (X - C e) ∧
      (∀ k, |(P.coeff k : ℝ)| ≤ (1 + B) ^ E.card) ∧
      roundPoly (∏ e ∈ E, (X - C (e' e))) E.card = P := by
  obtain ⟨P, hPm, -, hP, hcoeff⟩ := exists_int_poly_coeff_le hE hint hB hEB
  exact ⟨P, hPm, hP, hcoeff, roundPoly_prod_eq E (fun e => e) e' hP hB hδ hEB he' hsmall⟩

/-- A sufficient condition for `hsmall` in `exists_int_poly_roundPoly_eq`: for `0 ≤ δ ≤ 1`,
`(1 + (B + δ))^M - (1 + B)^M ≤ M δ (2 + B)^(M - 1)`. -/
theorem one_add_pow_sub_le {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (M : ℕ) :
    (1 + (B + δ)) ^ M - (1 + B) ^ M ≤ M * δ * (2 + B) ^ (M - 1) := by
  rcases M with _ | M
  · simp
  · have h := pow_succ_sub_pow_succ_le (x := 1 + (B + δ)) (y := 1 + B) (by linarith)
      (by linarith) M
    have h2 : (1 + (B + δ)) ^ M ≤ (2 + B) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) M
    calc (1 + (B + δ)) ^ (M + 1) - (1 + B) ^ (M + 1)
        ≤ (M + 1) * (1 + (B + δ) - (1 + B)) * (1 + (B + δ)) ^ M := h
      _ = (M + 1) * δ * (1 + (B + δ)) ^ M := by ring
      _ ≤ (M + 1) * δ * (2 + B) ^ M :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((M + 1 : ℕ) : ℝ) * δ * (2 + B) ^ (M + 1 - 1) := by push_cast; ring_nf

end GaloisGroups
