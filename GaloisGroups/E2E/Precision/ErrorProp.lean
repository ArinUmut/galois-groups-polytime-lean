import GaloisGroups.E2E.Precision.Rounding

/-!
# Polynomial expressions in approximate roots (Section 2.1)

The elements compared in Section 2.1 are values `F(α_1, …, α_n)` of polynomial expressions in
the roots. If `|α_i| ≤ R` and `|α̃_i - α_i| ≤ δ`, then `|F(α̃) - F(α)| ≤ F̂(R + δ) - F̂(R)`, where
`F̂(t) = Σ_d |c_d| t^|d|` is the majorant of `F` (`norm_eval_sub_eval_le`).

The root approximations come from Pan's algorithm, which enters as the hypothesis
`PanRootApproximation`. Combined with the separation lemma, approximations of the roots decide
equalities between such values (`pan_eval_eq_iff`).
-/

namespace GaloisGroups

/-- **Perturbation of a monomial.** If `|f i| ≤ R` and `|g i - f i| ≤ δ` on `t`, then
`|∏ g_i^(m_i) - ∏ f_i^(m_i)| ≤ (R + δ)^(Σ m_i) - R^(Σ m_i)`. -/
theorem norm_prod_pow_sub_prod_pow_le {ι : Type*} (t : Finset ι) (m : ι → ℕ) (f g : ι → ℂ)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hf : ∀ i ∈ t, ‖f i‖ ≤ R)
    (hfg : ∀ i ∈ t, ‖g i - f i‖ ≤ δ) :
    ‖∏ i ∈ t, g i ^ m i - ∏ i ∈ t, f i ^ m i‖ ≤
      (R + δ) ^ (∑ i ∈ t, m i) - R ^ (∑ i ∈ t, m i) := by
  have hpow : ∀ h : ι → ℂ,
      ∏ i ∈ t, h i ^ m i = ∏ x ∈ t.sigma (fun i => Finset.range (m i)), h x.1 := by
    intro h
    rw [Finset.prod_sigma]
    simp [Finset.prod_const, Finset.card_range]
  have hcard : (t.sigma fun i => Finset.range (m i)).card = ∑ i ∈ t, m i := by
    simp [Finset.card_sigma]
  have key := norm_prod_sub_prod_le (t.sigma fun i => Finset.range (m i))
    (fun x : (_ : ι) × ℕ => f x.1) (fun x => g x.1) hR hδ
    (fun x hx => hf x.1 (Finset.mem_sigma.1 hx).1) (fun x hx => hfg x.1 (Finset.mem_sigma.1 hx).1)
  rw [hcard] at key
  rw [hpow g, hpow f]
  exact key

/-- The majorant `F̂(t) = Σ_d |c_d| t^|d|` of a polynomial `F` in several variables. -/
noncomputable def majorant {σ : Type*} (F : MvPolynomial σ ℂ) (t : ℝ) : ℝ :=
  ∑ d ∈ F.support, ‖F.coeff d‖ * t ^ (d.sum fun _ k => k)

/-- **Error propagation (Section 2.1).** If `|x_i| ≤ R` and `|y_i - x_i| ≤ δ` for all `i`, then
`|F(y) - F(x)| ≤ F̂(R + δ) - F̂(R)`. -/
theorem norm_eval_sub_eval_le {σ : Type*} (F : MvPolynomial σ ℂ) (x y : σ → ℂ) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ R) (hxy : ∀ i, ‖y i - x i‖ ≤ δ) :
    ‖MvPolynomial.eval y F - MvPolynomial.eval x F‖ ≤ majorant F (R + δ) - majorant F R := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_sub_distrib, majorant, majorant,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [← mul_sub, norm_mul, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (norm_prod_pow_sub_prod_pow_le d.support d x y hR hδ
    (fun i _ => hx i) (fun i _ => hxy i)) (norm_nonneg _)

open Polynomial in
/-- **Root approximation (Pan).** V. Y. Pan, *Univariate polynomials: nearly optimal algorithms for
numerical factorization and root-finding*, J. Symbolic Comput. 33 (2002), 701–733 [Pan02]. Used
in Section 2.1 in the form: for a monic `f ∈ ℤ[X]` of degree `n` with distinct roots and any `P`,
one computes approximations `α̃_1, …, α̃_n` with `|α̃_i - α_i| < 2^(-P)` for a labelling
`α_1, …, α_n` of the roots, in time `poly(n, s, P)`. Pan's theorem bounds the error relative to
the largest absolute value of a root, which is at most `2^s`; the absolute form follows with
`P + s` bits. The proposition states the correctness of the output of `approxRoots`; the running
time is outside this formalization. -/
def PanRootApproximation (approxRoots : (f : ℤ[X]) → ℕ → Fin f.natDegree → ℂ) : Prop :=
  ∀ f : ℤ[X], f.Monic → (f.map (Int.castRingHom ℚ)).Separable → ∀ P : ℕ,
    ∃ α : Fin f.natDegree ≃ f.rootSet ℂ,
      ∀ i, ‖approxRoots f P i - (α i : ℂ)‖ < (2 : ℝ) ^ (-(P : ℤ))

open Polynomial in
/-- **Section 2.1, deciding equalities from root approximations.** Assume `PanRootApproximation`.
For a monic `f ∈ ℤ[X]` with distinct roots and a precision `P`, let `α` be the labelling of the
roots that comes with the approximations `α̃ = approxRoots f P`. Let `E` be a conjugate-closed
family of algebraic integers of absolute value at most `B ≥ 1`, let `|α_i| ≤ R`, and let `F, G`
be polynomial expressions with `F(α), G(α) ∈ E` whose majorant error
`F̂(R + 2^(-P)) - F̂(R)` is below `(2B)^(-|E|²)/4`. Then `F(α) = G(α)` if and only if
`|F(α̃) - G(α̃)| < (2B)^(-|E|²)/2`. -/
theorem pan_eval_eq_iff (approxRoots : (f : ℤ[X]) → ℕ → Fin f.natDegree → ℂ)
    (hPan : PanRootApproximation approxRoots) {f : ℤ[X]} (hf : f.Monic)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (P : ℕ) :
    ∃ α : Fin f.natDegree ≃ f.rootSet ℂ,
      ∀ {E : Finset ℂ}, ConjClosed E → (∀ e ∈ E, IsIntegral ℤ e) → ∀ {B R : ℝ}, 1 ≤ B →
      0 ≤ R → (∀ e ∈ E, ‖e‖ ≤ B) → (∀ i, ‖(α i : ℂ)‖ ≤ R) →
      ∀ F G : MvPolynomial (Fin f.natDegree) ℂ,
        MvPolynomial.eval (fun i => (α i : ℂ)) F ∈ E →
        MvPolynomial.eval (fun i => (α i : ℂ)) G ∈ E →
        majorant F (R + (2 : ℝ) ^ (-(P : ℤ))) - majorant F R < ((2 * B) ^ (E.card ^ 2))⁻¹ / 4 →
        majorant G (R + (2 : ℝ) ^ (-(P : ℤ))) - majorant G R < ((2 * B) ^ (E.card ^ 2))⁻¹ / 4 →
        (MvPolynomial.eval (fun i => (α i : ℂ)) F = MvPolynomial.eval (fun i => (α i : ℂ)) G ↔
          ‖MvPolynomial.eval (approxRoots f P) F - MvPolynomial.eval (approxRoots f P) G‖ <
            ((2 * B) ^ (E.card ^ 2))⁻¹ / 2) := by
  obtain ⟨α, hα⟩ := hPan f hf hsep P
  refine ⟨α, fun {E} hE hint {B R} hB hR hEB hαR F G hF hG hFe hGe => ?_⟩
  have hδ : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P : ℤ)) := by positivity
  have herr : ∀ i, ‖approxRoots f P i - (α i : ℂ)‖ ≤ (2 : ℝ) ^ (-(P : ℤ)) := fun i => (hα i).le
  exact eq_iff_norm_approx_lt_of_conjClosed hE hint hB hEB hF hG
    ((norm_eval_sub_eval_le F _ _ hR hδ hαR herr).trans_lt hFe)
    ((norm_eval_sub_eval_le G _ _ hR hδ hαR herr).trans_lt hGe)

end GaloisGroups