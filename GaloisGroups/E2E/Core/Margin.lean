import Mathlib
import GaloisGroups.E2E.Core.ResolventInt
import GaloisGroups.E2E.Core.Monic
import GaloisGroups.E2E.Precision.Separation

/-!
# The margin of a labelling approximation

Labels are given by approximations `a_i ∈ ℚ(i)` with `a_i` strictly closer to `α_i` than to any
other root (`LabelledBy`). Matching fresh approximations of the roots with these labels needs a
lower bound for the gap `|a - y|² - |a - x|²` between the distances from a rational point `a` to
two roots `x, y`. With `D = (den a₁ · den a₂)²`, the number `γ = D (|a - y|² - |a - x|²)` is an
algebraic integer (`gapExpr_eq`): it is

`D (y ȳ - x x̄) - D ā (y - x) - D a (ȳ - x̄)`,

a polynomial in roots of `f` (`x̄, ȳ` are roots as `f` is real) and in the Gaussian integers
`D a, D ā`. All its conjugates lie in the finite family `gapFamily` of such expressions, which is
closed under conjugation (`gapFamily_conjClosed`), consists of algebraic integers
(`gapFamily_integral`), has at most `2n⁴ + 1` elements and is bounded by `gapBound a R`. The
separation lemma of Section 2.1 then gives `γ ≥ (2B)^{-(2n⁴+1)²}` when `γ ≠ 0` (`gap_sq_ge`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E Complex ComplexConjugate

noncomputable section

/-- `D = (den a₁ · den a₂)²`. -/
def scaleD (a : ℚ × ℚ) : ℕ := (a.1.den * a.2.den) ^ 2

theorem scaleD_pos (a : ℚ × ℚ) : 0 < scaleD a := by
  unfold scaleD; positivity

theorem scaleD_mul_eq_int (q r : ℚ) : ∃ m : ℤ, (((q.den * r.den) ^ 2 : ℕ) : ℚ) * q = m := by
  refine ⟨q.num * q.den * r.den ^ 2, ?_⟩
  have h := Rat.mul_den_eq_num q
  push_cast
  rw [← h]
  ring

/-- The Gaussian integer `D ā` (`b = true`) or `D a` (`b = false`). -/
def cB (a : ℚ × ℚ) (b : Bool) : ℂ :=
  if b then (scaleD a : ℂ) * ((a.1 : ℂ) - (a.2 : ℂ) * I) else (scaleD a : ℂ) * ((a.1 : ℂ) + (a.2 : ℂ) * I)

theorem cB_eq (a : ℚ × ℚ) : ∃ m₁ m₂ : ℤ, ∀ b, cB a b = (m₁ : ℂ) - (if b then (m₂ : ℂ) else -(m₂ : ℂ)) * I := by
  obtain ⟨m₁, h₁⟩ := scaleD_mul_eq_int a.1 a.2
  obtain ⟨m₂, h₂⟩ : ∃ m : ℤ, (scaleD a : ℚ) * a.2 = m := by
    obtain ⟨m, hm⟩ := scaleD_mul_eq_int a.2 a.1
    refine ⟨m, ?_⟩
    rw [← hm, scaleD, mul_comm a.1.den a.2.den]
  have h₁' : (scaleD a : ℂ) * (a.1 : ℂ) = m₁ := by exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) h₁
  have h₂' : (scaleD a : ℂ) * (a.2 : ℂ) = m₂ := by exact_mod_cast congrArg (fun q : ℚ => (q : ℂ)) h₂
  refine ⟨m₁, m₂, fun b => ?_⟩
  cases b
  · simp only [cB, Bool.false_eq_true, ↓reduceIte]
    rw [mul_add, h₁', ← mul_assoc, h₂']; ring
  · simp only [cB, ↓reduceIte]
    rw [mul_sub, h₁', ← mul_assoc, h₂']

/-- The expression `D (u₃ u₄ - u₁ u₂) - c_b (u₃ - u₁) - c_{¬b} (u₄ - u₂)`. -/
def gapExpr (a : ℚ × ℚ) (u₁ u₂ u₃ u₄ : ℂ) (b : Bool) : ℂ :=
  (scaleD a : ℂ) * (u₃ * u₄ - u₁ * u₂) - cB a b * (u₃ - u₁) - cB a (!b) * (u₄ - u₂)

theorem gapExpr_eq (a : ℚ × ℚ) (x y : ℂ) :
    gapExpr a x (conj x) y (conj y) true =
      ((scaleD a * (‖toC a - y‖ ^ 2 - ‖toC a - x‖ ^ 2) : ℝ) : ℂ) := by
  have hn : ∀ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ 2 = z * conj z := fun z => by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  push_cast
  rw [hn, hn]
  simp only [gapExpr, cB, toC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have : conj (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) = (a.1 : ℂ) - (a.2 : ℂ) * I := by
    apply Complex.ext <;> simp
  have h2 : (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) = (a.1 : ℂ) + (a.2 : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [map_sub, map_sub, this, h2]
  ring

variable (f : ℤ[X])

/-- The family of gap expressions over all roots and both signs, with `0`. -/
def gapFamily (a : ℚ × ℚ) : Finset ℂ :=
  insert 0 ((Finset.univ : Finset (((fQ f).rootSet ℂ × (fQ f).rootSet ℂ) ×
    ((fQ f).rootSet ℂ × (fQ f).rootSet ℂ) × Bool)).image
    fun p => gapExpr a p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)

theorem card_gapFamily_le (hsep : (fQ f).Separable) (a : ℚ × ℚ) :
    (gapFamily f a).card ≤ 2 * f.natDegree ^ 4 + 1 := by
  classical
  unfold gapFamily
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans ?_) 1)
  have hX : Fintype.card ((fQ f).rootSet ℂ) = f.natDegree := by
    rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
    exact natDegree_map_eq_of_injective (RingHom.injective_int _) f
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, hX]
  ring_nf
  omega

theorem conj_mem_rootSet {x : ℂ} (hx : x ∈ (fQ f).rootSet ℂ) : conj x ∈ (fQ f).rootSet ℂ := by
  have h0 : fQ f ≠ 0 := by
    intro h; rw [h] at hx; simp at hx
  rw [mem_rootSet_of_ne h0] at hx ⊢
  have h := congrArg (starRingEnd ℂ) hx
  rw [map_zero, aeval_def, hom_eval₂] at h
  rw [aeval_def]
  convert h using 2
  exact RingHom.ext_rat _ _

theorem gap_mem_gapFamily (a : ℚ × ℚ) {x y : ℂ} (hx : x ∈ (fQ f).rootSet ℂ)
    (hy : y ∈ (fQ f).rootSet ℂ) :
    ((scaleD a * (‖toC a - y‖ ^ 2 - ‖toC a - x‖ ^ 2) : ℝ) : ℂ) ∈ gapFamily f a := by
  rw [← gapExpr_eq]
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨((⟨x, hx⟩, ⟨_, conj_mem_rootSet f hx⟩),
    (⟨y, hy⟩, ⟨_, conj_mem_rootSet f hy⟩), true), Finset.mem_univ _, rfl⟩)

/-! ### The family is conjugation-closed, integral and bounded -/

theorem algEquiv_root {L : IntermediateField ℚ ℂ} (σ : L ≃ₐ[ℚ] L) {p : ℚ[X]} (y : L)
    (hy : aeval (y : ℂ) p = 0) : aeval ((σ y : L) : ℂ) p = 0 := by
  have h1 : aeval y p = 0 := by
    apply Subtype.val_injective
    change L.val (aeval y p) = (0 : ℂ)
    rw [← Polynomial.aeval_algHom_apply]
    exact hy
  change aeval (L.val (σ y)) p = 0
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algEquiv, AlgHom.comp_apply, h1, map_zero,
    map_zero]

theorem gapFamily_conjClosed (hm : f.Monic) (a : ℚ × ℚ) : ConjClosed (gapFamily f a) := by
  classical
  obtain ⟨m₁, m₂, hcB⟩ := cB_eq a
  have hf0 : fQ f ≠ 0 := fQ_ne_zero hm.ne_zero
  have hq0 : (X ^ 2 + 1 : ℚ[X]) ≠ 0 := (monic_X_pow_add_C (1 : ℚ) two_ne_zero).ne_zero
  have hp0 : fQ f * (X ^ 2 + 1) ≠ 0 := mul_ne_zero hf0 hq0
  set L := rootField (fQ f * (X ^ 2 + 1)) ℂ with hLdef
  have hroot : ∀ u ∈ (fQ f).rootSet ℂ, u ∈ L := fun u hu =>
    mem_rootField _ ℂ ((mem_rootSet_of_ne hp0).2 (by
      rw [aeval_mul, (mem_rootSet_of_ne hf0).1 hu, zero_mul]))
  have hI : I ∈ L := mem_rootField _ ℂ ((mem_rootSet_of_ne hp0).2 (by simp))
  have hsgn : ∀ c : Bool, (if c then (m₂ : ℂ) else -(m₂ : ℂ)) ∈ L := fun c => by
    split_ifs
    · exact intCast_mem _ _
    · exact neg_mem (intCast_mem _ _)
  have hcBL : ∀ c, cB a c ∈ L := fun c => by
    rw [hcB]; exact sub_mem (intCast_mem _ _) (mul_mem (hsgn c) hI)
  have hgapL : ∀ (u₁ u₂ u₃ u₄ : (fQ f).rootSet ℂ) (c : Bool),
      gapExpr a u₁ u₂ u₃ u₄ c ∈ L := fun u₁ u₂ u₃ u₄ c => by
    unfold gapExpr
    have h := fun u : (fQ f).rootSet ℂ => hroot u u.2
    exact sub_mem (sub_mem (mul_mem (IntermediateField.natCast_mem _ _) (sub_mem (mul_mem (h u₃) (h u₄))
      (mul_mem (h u₁) (h u₂)))) (mul_mem (hcBL c) (sub_mem (h u₃) (h u₁))))
      (mul_mem (hcBL (!c)) (sub_mem (h u₄) (h u₂)))
  have hEL : ∀ e ∈ gapFamily f a, e ∈ L := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact zero_mem _
    · obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩, c⟩, -, rfl⟩ := Finset.mem_image.1 he
      exact hgapL u₁ u₂ u₃ u₄ c
  rw [conjClosed_iff_galStable L hEL]
  intro σ x hx
  rcases Finset.mem_insert.1 hx with h0 | hx
  · have : x = 0 := Subtype.ext h0
    rw [this, map_zero]
    exact Finset.mem_insert_self _ _
  obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩, c⟩, -, hxe⟩ := Finset.mem_image.1 hx
  -- `σ` on the roots
  let U : (fQ f).rootSet ℂ → L := fun u => ⟨u, hroot u u.2⟩
  let τ : (fQ f).rootSet ℂ → (fQ f).rootSet ℂ := fun u =>
    ⟨((σ (U u) : L) : ℂ), (mem_rootSet_of_ne hf0).2
      (algEquiv_root σ (U u) ((mem_rootSet_of_ne hf0).1 u.2))⟩
  -- `σ` on `i`
  let iL : L := ⟨I, hI⟩
  have hσI : σ iL = iL ∨ σ iL = -iL := by
    have h1 : (σ iL) ^ 2 = iL ^ 2 := by
      have hi2 : iL ^ 2 = -1 := Subtype.ext (by simp [iL])
      rw [← map_pow, hi2, map_neg, map_one]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h1
  -- `σ` on the Gaussian integers `c_b`
  let CB : Bool → L := fun c => ⟨cB a c, hcBL c⟩
  have hCB : ∀ c, CB c = (m₁ : L) - (if c then (m₂ : L) else -(m₂ : L)) * iL := fun c => by
    apply Subtype.ext
    rw [show ((CB c : L) : ℂ) = cB a c from rfl, hcB c]
    split_ifs <;> simp [iL]
  obtain ⟨c', hc'⟩ : ∃ c' : Bool, σ (CB c) = CB c' ∧ σ (CB (!c)) = CB (!c') := by
    rcases hσI with h | h
    · refine ⟨c, ?_, ?_⟩ <;>
      · cases c <;> simp [hCB, h] <;> ring
    · refine ⟨!c, ?_, ?_⟩ <;>
      · cases c <;> simp [hCB, h] <;> ring
  have hxL : x = (scaleD a : L) * (U u₃ * U u₄ - U u₁ * U u₂) - CB c * (U u₃ - U u₁) -
      CB (!c) * (U u₄ - U u₂) := by
    apply Subtype.ext
    rw [← hxe]
    simp [gapExpr, U, CB]
  have key : ((σ x : L) : ℂ) = gapExpr a (τ u₁) (τ u₂) (τ u₃) (τ u₄) c' := by
    rw [hxL]
    simp only [map_sub, map_mul, map_natCast, hc'.1, hc'.2]
    simp [gapExpr, τ, U, CB]
  rw [key]
  exact Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨((τ u₁, τ u₂), (τ u₃, τ u₄), c'), Finset.mem_univ _, rfl⟩)

theorem gapFamily_integral (hm : f.Monic) (a : ℚ × ℚ) :
    ∀ e ∈ gapFamily f a, IsIntegral ℤ e := by
  classical
  obtain ⟨m₁, m₂, hcB⟩ := cB_eq a
  have hZ : ∀ z : ℤ, IsIntegral ℤ (z : ℂ) := fun z => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := z)
  have hI : IsIntegral ℤ I := ⟨X ^ 2 + 1, monic_X_pow_add_C _ two_ne_zero, by simp⟩
  have hc : ∀ c, IsIntegral ℤ (cB a c) := fun c => by
    rw [hcB]
    refine (hZ m₁).sub (IsIntegral.mul ?_ hI)
    split_ifs
    · exact hZ m₂
    · exact (hZ m₂).neg
  have hD : IsIntegral ℤ (scaleD a : ℂ) := by simpa using hZ (scaleD a)
  intro e he
  rcases Finset.mem_insert.1 he with rfl | he
  · exact isIntegral_zero
  · obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩, c⟩, -, rfl⟩ := Finset.mem_image.1 he
    have h := fun u : (fQ f).rootSet ℂ => isIntegral_root hm u
    exact ((hD.mul (((h u₃).mul (h u₄)).sub ((h u₁).mul (h u₂)))).sub
      ((hc c).mul ((h u₃).sub (h u₁)))).sub ((hc (!c)).mul ((h u₄).sub (h u₂)))

theorem norm_ratCast_eq (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem norm_cB_le (a : ℚ × ℚ) (c : Bool) :
    ‖cB a c‖ ≤ scaleD a * (|(a.1 : ℝ)| + |(a.2 : ℝ)|) := by
  have h : ∀ s : ℂ, ‖s‖ = 1 → ‖(a.1 : ℂ) + (a.2 : ℂ) * s‖ ≤ |(a.1 : ℝ)| + |(a.2 : ℝ)| := by
    intro s hs
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hs, mul_one, norm_ratCast_eq, norm_ratCast_eq]
  cases c
  · simp only [cB, Bool.false_eq_true, ↓reduceIte, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (h I (by simp)) (by positivity)
  · simp only [cB, ↓reduceIte, norm_mul, Complex.norm_natCast]
    have : (a.1 : ℂ) - (a.2 : ℂ) * I = (a.1 : ℂ) + (a.2 : ℂ) * (-I) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (h (-I) (by simp)) (by positivity)

/-- The bound `2 D R² + 4 D (|a₁| + |a₂|) R + 1` for the gap family. -/
def gapBound (a : ℚ × ℚ) (R : ℝ) : ℝ :=
  2 * scaleD a * R ^ 2 + 4 * (scaleD a * (|(a.1 : ℝ)| + |(a.2 : ℝ)|)) * R + 1

theorem norm_gapExpr_le (a : ℚ × ℚ) {R : ℝ} (hR : 0 ≤ R) {u₁ u₂ u₃ u₄ : ℂ}
    (h₁ : ‖u₁‖ ≤ R) (h₂ : ‖u₂‖ ≤ R) (h₃ : ‖u₃‖ ≤ R) (h₄ : ‖u₄‖ ≤ R) (c : Bool) :
    ‖gapExpr a u₁ u₂ u₃ u₄ c‖ ≤ gapBound a R := by
  set C := scaleD a * (|(a.1 : ℝ)| + |(a.2 : ℝ)|)
  have hc := norm_cB_le a c
  have hc' := norm_cB_le a (!c)
  have hC : 0 ≤ C := by positivity
  have hprod : ∀ u v : ℂ, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖u * v‖ ≤ R ^ 2 := fun u v hu hv => by
    rw [norm_mul, sq]; exact mul_le_mul hu hv (norm_nonneg _) hR
  have hsub : ∀ u v : ℂ, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖u - v‖ ≤ 2 * R := fun u v hu hv =>
    (norm_sub_le _ _).trans (by linarith)
  have t1 : ‖(scaleD a : ℂ) * (u₃ * u₄ - u₁ * u₂)‖ ≤ scaleD a * (2 * R ^ 2) := by
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    linarith [hprod u₃ u₄ h₃ h₄, hprod u₁ u₂ h₁ h₂]
  have t2 : ‖cB a c * (u₃ - u₁)‖ ≤ C * (2 * R) := by
    rw [norm_mul]; exact mul_le_mul hc (hsub _ _ h₃ h₁) (norm_nonneg _) hC
  have t3 : ‖cB a (!c) * (u₄ - u₂)‖ ≤ C * (2 * R) := by
    rw [norm_mul]; exact mul_le_mul hc' (hsub _ _ h₄ h₂) (norm_nonneg _) hC
  unfold gapExpr gapBound
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
  nlinarith

/-- **The gap lower bound.** For roots `x, y` of monic separable `f ∈ ℤ[X]`, all of norm at most
`R`, and a rational point `a` with `|a - x| < |a - y|`:
`D (|a - y|² - |a - x|²) ≥ (2B)^{-(2n⁴+1)²}`, `B = gapBound a R`. -/
theorem gap_sq_ge (hm : f.Monic) (hsep : (fQ f).Separable) (a : ℚ × ℚ) {x y : ℂ}
    (hx : x ∈ (fQ f).rootSet ℂ) (hy : y ∈ (fQ f).rootSet ℂ)
    (hlt : ‖toC a - x‖ < ‖toC a - y‖) {R : ℝ} (hR : 0 ≤ R)
    (hRb : ∀ z ∈ (fQ f).rootSet ℂ, ‖z‖ ≤ R) :
    ((2 * gapBound a R) ^ ((2 * f.natDegree ^ 4 + 1) ^ 2))⁻¹ ≤
      scaleD a * (‖toC a - y‖ ^ 2 - ‖toC a - x‖ ^ 2) := by
  have hpos : 0 < scaleD a * (‖toC a - y‖ ^ 2 - ‖toC a - x‖ ^ 2) := by
    have := scaleD_pos a
    have h2 : ‖toC a - x‖ ^ 2 < ‖toC a - y‖ ^ 2 := by
      exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    positivity
  have hB1 : 1 ≤ gapBound a R := by
    unfold gapBound
    have := scaleD_pos a
    have : 0 ≤ (scaleD a : ℝ) * (|(a.1 : ℝ)| + |(a.2 : ℝ)|) := by positivity
    nlinarith
  have hEB : ∀ e ∈ gapFamily f a, ‖e‖ ≤ gapBound a R := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · simp only [norm_zero]; linarith
    · obtain ⟨⟨⟨u₁, u₂⟩, ⟨u₃, u₄⟩, c⟩, -, rfl⟩ := Finset.mem_image.1 he
      exact norm_gapExpr_le a hR (hRb _ u₁.2) (hRb _ u₂.2) (hRb _ u₃.2) (hRb _ u₄.2) c
  have hsepr := separation_of_card_le (gapFamily_conjClosed f hm a) (gapFamily_integral f hm a)
    hB1 hEB (card_gapFamily_le f hsep a) (gap_mem_gapFamily f a hx hy)
    (Finset.mem_insert_self _ _) (by exact_mod_cast hpos.ne')
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hsepr
  exact hsepr

end

end GaloisGroups.E2E.Core
