import Mathlib
import GaloisGroups.E2E.Core.SymPolyErr
import GaloisGroups.E2E.Precision.Interpolation

/-!
# Numerical error of the Lagrange interpolant (Section 3.3)

`roundPoly_eq_of_interpolate` (`Precision/Interpolation.lean`) needs a polynomial whose coefficients
lie within `1/2` of those of `Lagrange.interpolate O v r`. Here the interpolant of approximate nodes
`ṽ` and values `r̃` is that polynomial: with `|ṽ_c - v_c|, |r̃_c - r_c| ≤ ε`, nodes `δ`-separated,
`|v_c|, |r_c| ≤ B` and `4ε ≤ δ`,
`|coeff_k (interpolate O ṽ r̃) - coeff_k (interpolate O v r)| ≤ ε · interpErr N B δ`, `N = |O|`
(`norm_coeff_interpolate_sub_le`).

The tool is the `ℓ¹` norm of the coefficients, `cnorm p = Σ_k |p_k|`, which is subadditive and
submultiplicative (`cnorm_add_le`, `cnorm_mul_le`) and bounds every coefficient (`norm_coeff_le_cnorm`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial

noncomputable section

/-- The `ℓ¹` norm of the coefficients. -/
def cnorm (p : ℂ[X]) : ℝ := p.sum fun _ a => ‖a‖

theorem cnorm_eq_sum_of_subset (p : ℂ[X]) {S : Finset ℕ} (hS : p.support ⊆ S) :
    cnorm p = ∑ k ∈ S, ‖p.coeff k‖ := by
  unfold cnorm Polynomial.sum
  refine Finset.sum_subset hS fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk]
  simp

theorem cnorm_nonneg (p : ℂ[X]) : 0 ≤ cnorm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_coeff_le_cnorm (p : ℂ[X]) (k : ℕ) : ‖p.coeff k‖ ≤ cnorm p := by
  by_cases hk : k ∈ p.support
  · unfold cnorm Polynomial.sum
    exact Finset.single_le_sum (f := fun k => ‖p.coeff k‖) (fun _ _ => norm_nonneg _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, norm_zero]; exact cnorm_nonneg p

theorem cnorm_add_le (p q : ℂ[X]) : cnorm (p + q) ≤ cnorm p + cnorm q := by
  classical
  set S := p.support ∪ q.support
  rw [cnorm_eq_sum_of_subset (p + q) (support_add.trans (le_refl _)),
    cnorm_eq_sum_of_subset p Finset.subset_union_left,
    cnorm_eq_sum_of_subset q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [coeff_add]; exact norm_add_le _ _

theorem cnorm_neg (p : ℂ[X]) : cnorm (-p) = cnorm p := by
  rw [cnorm_eq_sum_of_subset (-p) (by rw [support_neg]), cnorm_eq_sum_of_subset p le_rfl]
  simp

theorem cnorm_sub_le (p q : ℂ[X]) : cnorm (p - q) ≤ cnorm p + cnorm q := by
  rw [sub_eq_add_neg]; exact (cnorm_add_le _ _).trans (by rw [cnorm_neg])

theorem cnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    cnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cnorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cnorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (cnorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem cnorm_monomial (k : ℕ) (a : ℂ) : cnorm (monomial k a) = ‖a‖ := by
  unfold cnorm
  rw [Polynomial.sum_monomial_index]
  simp

theorem cnorm_C (a : ℂ) : cnorm (C a) = ‖a‖ := by
  rw [← monomial_zero_left, cnorm_monomial]

theorem cnorm_mul_le (p q : ℂ[X]) : cnorm (p * q) ≤ cnorm p * cnorm q := by
  classical
  have h : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
    mul_eq_sum_sum
  rw [h]
  refine (cnorm_sum_le _ _).trans ?_
  calc ∑ i ∈ p.support, cnorm (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, ‖p.coeff i‖ * ‖q.coeff j‖ := by
        refine Finset.sum_le_sum fun i _ => (cnorm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [cnorm_monomial, norm_mul]
    _ = cnorm p * cnorm q := by
        unfold cnorm Polynomial.sum
        rw [Finset.sum_mul_sum]

theorem cnorm_C_mul_le (a : ℂ) (p : ℂ[X]) : cnorm (C a * p) ≤ ‖a‖ * cnorm p :=
  (cnorm_mul_le _ _).trans (by rw [cnorm_C])

theorem cnorm_X_sub_C (y : ℂ) : cnorm (X - C y) ≤ 1 + ‖y‖ := by
  refine (cnorm_sub_le _ _).trans ?_
  rw [cnorm_C, ← monomial_one_one_eq_X, cnorm_monomial, norm_one]

theorem cnorm_one : cnorm (1 : ℂ[X]) = 1 := by rw [← C_1, cnorm_C, norm_one]

theorem cnorm_prod_le {ι : Type*} (s : Finset ι) (F : ι → ℂ[X]) {R : ℝ} (hR : 0 ≤ R)
    (hF : ∀ i ∈ s, cnorm (F i) ≤ R) : cnorm (∏ i ∈ s, F i) ≤ R ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cnorm_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, mul_comm (R ^ s.card)]
    exact (cnorm_mul_le _ _).trans (mul_le_mul (hF i (Finset.mem_insert_self _ _))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj)) (cnorm_nonneg _) hR)

/-- Products: `|∏ G - ∏ F|₁ ≤ (R + e)^N - R^N` for `|F_i|₁ ≤ R`, `|G_i - F_i|₁ ≤ e`. -/
theorem cnorm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (F G : ι → ℂ[X]) {R e : ℝ}
    (hR : 0 ≤ R) (he : 0 ≤ e) (hF : ∀ i ∈ s, cnorm (F i) ≤ R)
    (hFG : ∀ i ∈ s, cnorm (G i - F i) ≤ e) :
    cnorm (∏ i ∈ s, G i - ∏ i ∈ s, F i) ≤ (R + e) ^ s.card - R ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cnorm]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ,
      pow_succ]
    have hF' := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hFG' := fun j hj => hFG j (Finset.mem_insert_of_mem hj)
    have ih' := ih hF' hFG'
    have hG : ∀ j ∈ s, cnorm (G j) ≤ R + e := fun j hj => by
      have : G j = (G j - F j) + F j := by ring
      rw [this]
      exact (cnorm_add_le _ _).trans (by linarith [hFG' j hj, hF' j hj])
    have hPG := cnorm_prod_le s G (by linarith) hG
    have hFi := hF i (Finset.mem_insert_self _ _)
    have hGi := hFG i (Finset.mem_insert_self _ _)
    have hsplit : G i * ∏ j ∈ s, G j - F i * ∏ j ∈ s, F j =
        (G i - F i) * ∏ j ∈ s, G j + F i * (∏ j ∈ s, G j - ∏ j ∈ s, F j) := by ring
    rw [hsplit]
    refine (cnorm_add_le _ _).trans ?_
    have h1 := (cnorm_mul_le (G i - F i) (∏ j ∈ s, G j)).trans
      (mul_le_mul hGi hPG (cnorm_nonneg _) he)
    have h2 := (cnorm_mul_le (F i) (∏ j ∈ s, G j - ∏ j ∈ s, F j)).trans
      (mul_le_mul hFi ih' (cnorm_nonneg _) hR)
    have : (R + e) ^ s.card * (R + e) - R ^ s.card * R =
        e * (R + e) ^ s.card + R * ((R + e) ^ s.card - R ^ s.card) := by ring
    rw [this]
    linarith

/-! ### Lagrange interpolation -/

theorem cnorm_basisDivisor_le {x y : ℂ} {δ B : ℝ} (hδ : 0 < δ) (hxy : δ ≤ ‖x - y‖)
    (hy : ‖y‖ ≤ B) : cnorm (Lagrange.basisDivisor x y) ≤ (1 + B) / δ := by
  unfold Lagrange.basisDivisor
  refine (cnorm_C_mul_le _ _).trans ?_
  have h1 : ‖(x - y)⁻¹‖ ≤ 1 / δ := by
    rw [norm_inv]; exact inv_anti₀ hδ hxy |>.trans (by rw [one_div])
  have h2 := cnorm_X_sub_C y
  calc ‖(x - y)⁻¹‖ * cnorm (X - C y) ≤ 1 / δ * (1 + B) :=
        mul_le_mul h1 (h2.trans (by linarith)) (cnorm_nonneg _) (by positivity)
    _ = (1 + B) / δ := by ring

theorem cnorm_basisDivisor_sub_le {x y x' y' : ℂ} {δ ε B : ℝ} (hδ : 0 < δ) (hxy : δ ≤ ‖x - y‖)
    (hx : ‖x' - x‖ ≤ ε) (hy : ‖y' - y‖ ≤ ε) (hεδ : 4 * ε ≤ δ) (hε1 : ε ≤ 1) (hyB : ‖y‖ ≤ B) :
    cnorm (Lagrange.basisDivisor x' y' - Lagrange.basisDivisor x y) ≤
      ε * (4 * (B + 2) / δ ^ 2 + 1 / δ) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hx
  have hd' : δ / 2 ≤ ‖x' - y'‖ := by
    have : x - y = (x' - y') - (x' - x) + (y' - y) := by ring
    have h := norm_add_le ((x' - y') - (x' - x)) (y' - y)
    have h2 := norm_sub_le (x' - y') (x' - x)
    rw [← this] at h
    linarith
  have hne : x - y ≠ 0 := fun h => by rw [h, norm_zero] at hxy; linarith
  have hne' : x' - y' ≠ 0 := fun h => by rw [h, norm_zero] at hd'; linarith
  set a := (x - y)⁻¹
  set a' := (x' - y')⁻¹
  have ha : ‖a‖ ≤ 1 / δ := by
    rw [norm_inv]; exact inv_anti₀ hδ hxy |>.trans (by rw [one_div])
  have haa : ‖a' - a‖ ≤ 4 * ε / δ ^ 2 := by
    have : a' - a = ((x - y) - (x' - y')) * (a * a') := by
      simp only [a, a']; field_simp; try ring
    rw [this, norm_mul, norm_mul, norm_inv, norm_inv]
    have h1 : ‖(x - y) - (x' - y')‖ ≤ 2 * ε := by
      have : (x - y) - (x' - y') = (y' - y) - (x' - x) := by ring
      rw [this]; linarith [norm_sub_le (y' - y) (x' - x)]
    have h2 : ‖x - y‖⁻¹ ≤ 1 / δ := inv_anti₀ hδ hxy |>.trans (by rw [one_div])
    have h3 : ‖x' - y'‖⁻¹ ≤ 2 / δ := (inv_anti₀ (by positivity) hd').trans (by
      rw [inv_div])
    calc ‖(x - y) - (x' - y')‖ * (‖x - y‖⁻¹ * ‖x' - y'‖⁻¹) ≤ 2 * ε * (1 / δ * (2 / δ)) :=
          mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity)
            (by positivity)
      _ = 4 * ε / δ ^ 2 := by ring
  have hsplit : Lagrange.basisDivisor x' y' - Lagrange.basisDivisor x y =
      C (a' - a) * (X - C y') + C a * (C y - C y') := by
    simp only [Lagrange.basisDivisor, a, a', map_sub]; ring
  rw [hsplit]
  refine (cnorm_add_le _ _).trans ?_
  have hy' : ‖y'‖ ≤ B + 1 := by
    have := norm_le_norm_add_norm_sub' y' y
    linarith [norm_sub_rev y y']
  have e1 : cnorm (C (a' - a) * (X - C y')) ≤ 4 * ε / δ ^ 2 * (B + 2) :=
    (cnorm_C_mul_le _ _).trans (mul_le_mul haa ((cnorm_X_sub_C y').trans (by linarith))
      (cnorm_nonneg _) (by positivity))
  have e2 : cnorm (C a * (C y - C y')) ≤ 1 / δ * ε := by
    refine (cnorm_C_mul_le _ _).trans (mul_le_mul ha ?_ (cnorm_nonneg _) (by positivity))
    rw [← map_sub, cnorm_C, norm_sub_rev]; exact hy
  calc _ ≤ 4 * ε / δ ^ 2 * (B + 2) + 1 / δ * ε := add_le_add e1 e2
    _ = ε * (4 * (B + 2) / δ ^ 2 + 1 / δ) := by ring

/-- The error factor of the interpolant. -/
def interpErr (N : ℕ) (B δ : ℝ) : ℝ :=
  N * ((1 + B) / δ + 1) ^ N * (1 + B * N * (4 * (B + 2) / δ ^ 2 + 1 / δ))

/-- **Error of the Lagrange interpolant of approximate data.** -/
theorem norm_coeff_interpolate_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v v' r r' : ι → ℂ) {ε δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεδ : 4 * ε ≤ δ) (he1 : ε * (4 * (B + 2) / δ ^ 2 + 1 / δ) ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖v i - v j‖) (hv : ∀ i ∈ s, ‖v i‖ ≤ B)
    (hr : ∀ i ∈ s, ‖r i‖ ≤ B) (hv' : ∀ i ∈ s, ‖v' i - v i‖ ≤ ε)
    (hr' : ∀ i ∈ s, ‖r' i - r i‖ ≤ ε) (k : ℕ) :
    ‖(Lagrange.interpolate s v' r').coeff k - (Lagrange.interpolate s v r).coeff k‖ ≤
      ε * interpErr s.card B δ := by
  set N := s.card
  set R := (1 + B) / δ
  set e₁ := ε * (4 * (B + 2) / δ ^ 2 + 1 / δ)
  have hR : 0 ≤ R := by positivity
  set c₁ := 4 * (B + 2) / δ ^ 2 + 1 / δ
  have hc₁ : 0 ≤ c₁ := by positivity
  have he0 : 0 ≤ e₁ := by positivity
  -- the basis polynomials
  have hbas : ∀ i ∈ s, cnorm (Lagrange.basis s v' i) ≤ (R + e₁) ^ (N - 1) ∧
      cnorm (Lagrange.basis s v' i - Lagrange.basis s v i) ≤ (R + e₁) ^ (N - 1) - R ^ (N - 1) := by
    intro i hi
    have hcard : (s.erase i).card = N - 1 := Finset.card_erase_of_mem hi
    have hF : ∀ j ∈ s.erase i, cnorm (Lagrange.basisDivisor (v i) (v j)) ≤ R := fun j hj => by
      obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
      exact cnorm_basisDivisor_le hδ (hsep i hi j hj (Ne.symm hji)) (hv j hj)
    have hFG : ∀ j ∈ s.erase i, cnorm (Lagrange.basisDivisor (v' i) (v' j) -
        Lagrange.basisDivisor (v i) (v j)) ≤ e₁ := fun j hj => by
      obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
      exact cnorm_basisDivisor_sub_le hδ (hsep i hi j hj (Ne.symm hji)) (hv' i hi) (hv' j hj)
        hεδ hε1 (hv j hj)
    have hG : ∀ j ∈ s.erase i, cnorm (Lagrange.basisDivisor (v' i) (v' j)) ≤ R + e₁ := fun j hj => by
      have : Lagrange.basisDivisor (v' i) (v' j) = (Lagrange.basisDivisor (v' i) (v' j) -
          Lagrange.basisDivisor (v i) (v j)) + Lagrange.basisDivisor (v i) (v j) := by ring
      rw [this]
      exact (cnorm_add_le _ _).trans (by linarith [hFG j hj, hF j hj])
    refine ⟨?_, ?_⟩
    · have := cnorm_prod_le (s.erase i) _ (by linarith) hG
      rwa [hcard] at this
    · have := cnorm_prod_sub_prod_le (s.erase i) _ _ hR he0 hF hFG
      rwa [hcard] at this
  -- the interpolants
  have hdiff : Lagrange.interpolate s v' r' - Lagrange.interpolate s v r =
      ∑ i ∈ s, (C (r' i - r i) * Lagrange.basis s v' i +
        C (r i) * (Lagrange.basis s v' i - Lagrange.basis s v i)) := by
    change ∑ i ∈ s, C (r' i) * Lagrange.basis s v' i - ∑ i ∈ s, C (r i) * Lagrange.basis s v i = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub]; ring
  have hterm : ∀ i ∈ s, cnorm (C (r' i - r i) * Lagrange.basis s v' i +
      C (r i) * (Lagrange.basis s v' i - Lagrange.basis s v i)) ≤
        ε * (R + e₁) ^ (N - 1) + B * ((R + e₁) ^ (N - 1) - R ^ (N - 1)) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hbas i hi
    refine (cnorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (cnorm_C_mul_le _ _).trans (mul_le_mul (hr' i hi) h1 (cnorm_nonneg _) hε0)
    · exact (cnorm_C_mul_le _ _).trans (mul_le_mul (hr i hi) h2 (cnorm_nonneg _) hB)
  have htot : cnorm (Lagrange.interpolate s v' r' - Lagrange.interpolate s v r) ≤
      N * (ε * (R + e₁) ^ (N - 1) + B * ((R + e₁) ^ (N - 1) - R ^ (N - 1))) := by
    rw [hdiff]
    refine (cnorm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, nsmul_eq_mul] at this
  have hpow1 : (R + e₁) ^ (N - 1) ≤ (R + 1) ^ N :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
  have hpow2 : (R + e₁) ^ (N - 1) - R ^ (N - 1) ≤ N * e₁ * (R + 1) ^ N := by
    refine (pow_sub_pow_le' hR he0 he1 (N - 1)).trans ?_
    have hN : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
    have hp : (R + 1) ^ (N - 1) ≤ (R + 1) ^ N := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hN he0) hp (by positivity) (by positivity)
  rw [← coeff_sub]
  refine (norm_coeff_le_cnorm _ k).trans (htot.trans ?_)
  have hN0 : (0 : ℝ) ≤ N := by positivity
  calc (N : ℝ) * (ε * (R + e₁) ^ (N - 1) + B * ((R + e₁) ^ (N - 1) - R ^ (N - 1)))
      ≤ N * (ε * (R + 1) ^ N + B * (N * e₁ * (R + 1) ^ N)) := by gcongr
    _ = ε * interpErr N B δ := by simp only [interpErr, e₁, R, c₁]; ring

/-- **Rounding the interpolant of approximate data** (the hypothesis of
`roundPoly_eq_of_interpolate`): if `ε · interpErr |O| B δ < 1/2`, rounding the interpolant of the
approximations `(ṽ, r̃)` returns `u`. -/
theorem roundPoly_interpolate_approx {ι : Type*} [DecidableEq ι] (O : Finset ι)
    (v v' r r' : ι → ℂ) {u : ℤ[X]} (hdeg : u.natDegree < O.card)
    (hu : ∀ c ∈ O, aeval (v c) u = r c) {ε δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hεδ : 4 * ε ≤ δ) (he1 : ε * (4 * (B + 2) / δ ^ 2 + 1 / δ) ≤ 1)
    (hsep : ∀ i ∈ O, ∀ j ∈ O, i ≠ j → δ ≤ ‖v i - v j‖) (hv : ∀ i ∈ O, ‖v i‖ ≤ B)
    (hr : ∀ i ∈ O, ‖r i‖ ≤ B) (hv' : ∀ i ∈ O, ‖v' i - v i‖ ≤ ε)
    (hr' : ∀ i ∈ O, ‖r' i - r i‖ ≤ ε) (hsmall : ε * interpErr O.card B δ < 1 / 2) :
    GaloisGroups.roundPoly (Lagrange.interpolate O v' r') O.card = u := by
  have hinj : Set.InjOn v O := fun i hi j hj h => by
    by_contra hne
    have := hsep i hi j hj hne
    rw [h, sub_self, norm_zero] at this
    linarith
  refine GaloisGroups.roundPoly_eq_of_interpolate O v r hinj hdeg hu _ fun k => ?_
  exact (norm_coeff_interpolate_sub_le O v v' r r' hδ hB hε0 hε1 hεδ he1 hsep hv hr hv' hr'
    k).trans_lt hsmall

end

end GaloisGroups.E2E.Core