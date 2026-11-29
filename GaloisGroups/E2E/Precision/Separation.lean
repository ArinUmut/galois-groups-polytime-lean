import Mathlib

/-!
# Separation of conjugate-closed families of algebraic integers (Section 2.1)

Let `E` be a finite set of complex algebraic integers that is closed under conjugation over `ℚ`:
with every element it contains all complex roots of its minimal polynomial (`ConjClosed`). For
`E` inside a normal extension `L ⊆ ℂ` of `ℚ`, such as the splitting field of `f`, this is
stability under `Gal(L/ℚ)` (`conjClosed_iff_galStable`), which is the `G`-stability of
Section 2.1.

If `|e| ≤ B` for all `e ∈ E`, where `B ≥ 1`, and `M = |E|`, then distinct `a, b ∈ E` satisfy
`|a - b| ≥ (2B)^(-M²)` (`separation`). The proof follows the paper. The conjugates of `a - b`
are differences `a' - b'` of distinct elements of `E` (`exists_conj_sub_eq`), so the degree of
`a - b` is less than `M²` (`natDegree_minpoly_sub_lt`). The norm of `a - b`, the product of its
conjugates, is a nonzero integer, and all conjugates have absolute value at most `2B`, so
`1 ≤ |N(a - b)| ≤ |a - b| (2B)^(M²)` (`one_le_norm_sub_mul`).
-/

namespace GaloisGroups

open Polynomial

/-- A finite set `E ⊆ ℂ` is closed under conjugation over `ℚ` if, with every element `e`, it
contains every complex root of the minimal polynomial of `e` over `ℚ`. -/
def ConjClosed (E : Finset ℂ) : Prop :=
  ∀ e ∈ E, ∀ z : ℂ, aeval z (minpoly ℚ e) = 0 → z ∈ E

/-- **Conjugates of a difference.** Every conjugate `y` of `a - b` over `ℚ` is `a' - b'`, where
`a'` is a conjugate of `a` and `b'` a conjugate of `b`, both images under one embedding of
`ℚ(a, b)` into `ℂ`; in particular `a' ≠ b'` when `a ≠ b`. -/
theorem exists_conj_sub_eq {a b y : ℂ} (ha : IsIntegral ℚ a) (hb : IsIntegral ℚ b)
    (hy : aeval y (minpoly ℚ (a - b)) = 0) :
    ∃ a' b' : ℂ, aeval a' (minpoly ℚ a) = 0 ∧ aeval b' (minpoly ℚ b) = 0 ∧
      (a ≠ b → a' ≠ b') ∧ y = a' - b' := by
  classical
  have hS : ∀ s ∈ ({a, b} : Set ℂ),
      IsIntegral ℚ s ∧ ((minpoly ℚ s).map (algebraMap ℚ ℂ)).Splits := by
    intro s hs
    refine ⟨?_, IsAlgClosed.splits _⟩
    rcases hs with rfl | hs
    · exact ha
    · rw [Set.mem_singleton_iff] at hs
      exact hs ▸ hb
  have haS : a ∈ IntermediateField.adjoin ℚ ({a, b} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert a {b})
  have hbS : b ∈ IntermediateField.adjoin ℚ ({a, b} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem a rfl)
  obtain ⟨φ, hφ⟩ :=
    IntermediateField.exists_algHom_adjoin_of_splits_of_aeval hS (sub_mem haS hbS) hy
  refine ⟨φ ⟨a, haS⟩, φ ⟨b, hbS⟩, ?_, ?_, ?_, ?_⟩
  · have h := minpoly.aeval_algHom ℚ φ ⟨a, haS⟩
    rwa [IntermediateField.minpoly_eq] at h
  · have h := minpoly.aeval_algHom ℚ φ ⟨b, hbS⟩
    rwa [IntermediateField.minpoly_eq] at h
  · intro hab h
    exact hab (congrArg Subtype.val (φ.injective h))
  · rw [← hφ, ← map_sub]
    rfl

/-- The conjugates of a difference of two elements of a conjugate-closed set `E` are
differences of two distinct elements of `E`. -/
theorem conj_sub_mem_image {E : Finset ℂ} (hE : ConjClosed E) (hint : ∀ e ∈ E, IsIntegral ℚ e)
    {a b y : ℂ} (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) (hy : aeval y (minpoly ℚ (a - b)) = 0) :
    y ∈ E.offDiag.image fun q : ℂ × ℂ => q.1 - q.2 := by
  classical
  obtain ⟨a', b', ha', hb', hne, rfl⟩ := exists_conj_sub_eq (hint a ha) (hint b hb) hy
  exact Finset.mem_image.2
    ⟨(a', b'), Finset.mem_offDiag.2 ⟨hE a ha a' ha', hE b hb b' hb', hne hab⟩, rfl⟩

/-- **Degree of a difference.** For distinct `a, b` in a conjugate-closed set `E` of algebraic
numbers, the degree of `a - b` over `ℚ` is at most `|E| (|E| - 1)`. -/
theorem natDegree_minpoly_sub_le {E : Finset ℂ} (hE : ConjClosed E)
    (hint : ∀ e ∈ E, IsIntegral ℚ e) {a b : ℂ} (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) :
    (minpoly ℚ (a - b)).natDegree ≤ E.card * E.card - E.card := by
  classical
  have hx : IsIntegral ℚ (a - b) := (hint a ha).sub (hint b hb)
  have hsep : (minpoly ℚ (a - b)).Separable := (minpoly.irreducible hx).separable
  have hspl : ((minpoly ℚ (a - b)).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hnodup : ((minpoly ℚ (a - b)).aroots ℂ).Nodup := nodup_roots hsep.map
  have hcard : (minpoly ℚ (a - b)).natDegree = ((minpoly ℚ (a - b)).aroots ℂ).toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnodup, aroots_def, ← hspl.natDegree_eq_card_roots,
      natDegree_map]
  rw [hcard, ← Finset.offDiag_card]
  calc ((minpoly ℚ (a - b)).aroots ℂ).toFinset.card
      ≤ (E.offDiag.image fun q : ℂ × ℂ => q.1 - q.2).card := by
        apply Finset.card_le_card
        intro y hy
        rw [Multiset.mem_toFinset, mem_aroots] at hy
        exact conj_sub_mem_image hE hint ha hb hab hy.2
    _ ≤ E.offDiag.card := Finset.card_image_le

/-- The degree of `a - b` is less than `|E|²` (Section 2.1). -/
theorem natDegree_minpoly_sub_lt {E : Finset ℂ} (hE : ConjClosed E)
    (hint : ∀ e ∈ E, IsIntegral ℚ e) {a b : ℂ} (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) :
    (minpoly ℚ (a - b)).natDegree < E.card ^ 2 := by
  have h := natDegree_minpoly_sub_le hE hint ha hb hab
  have hpos : 0 < E.card := Finset.card_pos.2 ⟨a, ha⟩
  have : E.card * E.card - E.card < E.card * E.card := Nat.sub_lt (Nat.mul_pos hpos hpos) hpos
  rw [sq]
  omega

/-- A product of complex numbers of absolute value at most `C` has absolute value at most
`C ^ (number of factors)`. -/
theorem norm_multiset_prod_le_pow {m : Multiset ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y ∈ m, ‖y‖ ≤ C) : ‖m.prod‖ ≤ C ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
    exact mul_le_mul (h y (Multiset.mem_cons_self y m))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (norm_nonneg _) hC

/-- **Norm inequality (Section 2.1).** Let `E` be a finite set of algebraic integers, closed
under conjugation, with `|e| ≤ B` for all `e ∈ E`, where `B ≥ 1`. For distinct `a, b ∈ E`,
`1 ≤ |N(a - b)| ≤ |a - b| (2B)^(|E|²)`: the norm is the product of the conjugates of `a - b`,
a nonzero integer, and each conjugate other than `a - b` has absolute value at most `2B`. -/
theorem one_le_norm_sub_mul {E : Finset ℂ} (hE : ConjClosed E) (hint : ∀ e ∈ E, IsIntegral ℤ e)
    {B : ℝ} (hB : 1 ≤ B) (hEB : ∀ e ∈ E, ‖e‖ ≤ B) {a b : ℂ} (ha : a ∈ E) (hb : b ∈ E)
    (hab : a ≠ b) : 1 ≤ ‖a - b‖ * (2 * B) ^ (E.card ^ 2) := by
  classical
  have hintQ : ∀ e ∈ E, IsIntegral ℚ e := fun e he => (hint e he).tower_top
  have hx0 : a - b ≠ 0 := sub_ne_zero.2 hab
  have hxZ : IsIntegral ℤ (a - b) := (hint a ha).sub (hint b hb)
  have hxQ : IsIntegral ℚ (a - b) := hxZ.tower_top
  -- the minimal polynomial over `ℚ` has integer coefficients
  have hpZ : minpoly ℚ (a - b) = (minpoly ℤ (a - b)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hxZ
  -- its constant coefficient, the norm up to sign, is a nonzero integer
  have hc0 : (minpoly ℤ (a - b)).coeff 0 ≠ 0 := by
    intro h
    apply minpoly.coeff_zero_ne_zero hxQ hx0
    rw [hpZ, coeff_map, h, map_zero]
  set q := (minpoly ℚ (a - b)).map (algebraMap ℚ ℂ) with hq
  have hspl : q.Splits := IsAlgClosed.splits _
  have hmon : q.Monic := (minpoly.monic hxQ).map _
  have hq0 : q.coeff 0 = (((minpoly ℤ (a - b)).coeff 0 : ℤ) : ℂ) := by
    rw [hq, coeff_map, hpZ, coeff_map]
    simp
  have hroot : ∀ y, y ∈ q.roots ↔ aeval y (minpoly ℚ (a - b)) = 0 := by
    intro y
    rw [mem_roots hmon.ne_zero, IsRoot.def, hq, eval_map_algebraMap]
  have hxroot : a - b ∈ q.roots := (hroot _).2 (minpoly.aeval ℚ _)
  -- `1 ≤ |N(a - b)|`
  have hnorm : (1 : ℝ) ≤ ‖q.roots.prod‖ := by
    have h1 : ‖q.coeff 0‖ = ‖q.roots.prod‖ := by
      rw [hspl.coeff_zero_eq_prod_roots_of_monic hmon, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
    rw [← h1, hq0, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hc0
  -- every conjugate has absolute value at most `2B`
  have hconj : ∀ y ∈ q.roots, ‖y‖ ≤ 2 * B := by
    intro y hy
    obtain ⟨a', b', ha', hb', -, rfl⟩ := exists_conj_sub_eq (hintQ a ha) (hintQ b hb) ((hroot y).1 hy)
    calc ‖a' - b'‖ ≤ ‖a'‖ + ‖b'‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hEB a' (hE a ha a' ha')) (hEB b' (hE b hb b' hb'))
      _ = 2 * B := by ring
  -- there are fewer than `|E|²` conjugates
  have hdeg : Multiset.card (q.roots.erase (a - b)) ≤ E.card ^ 2 := by
    have h1 : Multiset.card (q.roots.erase (a - b)) ≤ Multiset.card q.roots :=
      Multiset.card_erase_le
    have h2 : Multiset.card q.roots = (minpoly ℚ (a - b)).natDegree := by
      rw [← hspl.natDegree_eq_card_roots, hq, natDegree_map]
    have h3 := natDegree_minpoly_sub_lt hE hintQ ha hb hab
    omega
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  calc (1 : ℝ) ≤ ‖q.roots.prod‖ := hnorm
    _ = ‖a - b‖ * ‖(q.roots.erase (a - b)).prod‖ := by
        rw [← Multiset.prod_erase hxroot, norm_mul]
    _ ≤ ‖a - b‖ * (2 * B) ^ Multiset.card (q.roots.erase (a - b)) :=
        mul_le_mul_of_nonneg_left (norm_multiset_prod_le_pow (by linarith)
          fun y hy => hconj y (Multiset.mem_of_mem_erase hy)) (norm_nonneg _)
    _ ≤ ‖a - b‖ * (2 * B) ^ (E.card ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2B hdeg) (norm_nonneg _)

/-- **Separation lemma (Section 2.1).** Let `E` be a finite set of `M` algebraic integers, closed
under conjugation over `ℚ`, all of absolute value at most `B ≥ 1`. Distinct `a, b ∈ E` satisfy
`|a - b| ≥ (2B)^(-M²)`. -/
theorem separation {E : Finset ℂ} (hE : ConjClosed E) (hint : ∀ e ∈ E, IsIntegral ℤ e)
    {B : ℝ} (hB : 1 ≤ B) (hEB : ∀ e ∈ E, ‖e‖ ≤ B) {a b : ℂ} (ha : a ∈ E) (hb : b ∈ E)
    (hab : a ≠ b) : ((2 * B) ^ (E.card ^ 2))⁻¹ ≤ ‖a - b‖ := by
  have h := one_le_norm_sub_mul hE hint hB hEB ha hb hab
  have hpos : 0 < (2 * B) ^ (E.card ^ 2) := pow_pos (by linarith) _
  rw [inv_le_iff_one_le_mul₀ hpos]
  exact h

/-- The separation lemma with any upper bound `M ≥ |E|` in place of `|E|`. -/
theorem separation_of_card_le {E : Finset ℂ} (hE : ConjClosed E)
    (hint : ∀ e ∈ E, IsIntegral ℤ e) {B : ℝ} (hB : 1 ≤ B) (hEB : ∀ e ∈ E, ‖e‖ ≤ B) {M : ℕ}
    (hM : E.card ≤ M) {a b : ℂ} (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) :
    ((2 * B) ^ (M ^ 2))⁻¹ ≤ ‖a - b‖ := by
  refine le_trans ?_ (separation hE hint hB hEB ha hb hab)
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  exact inv_anti₀ (pow_pos (by linarith) _)
    (pow_le_pow_right₀ h2B (Nat.pow_le_pow_left hM 2))

/-- **`G`-stability (Section 2.1).** Let `L ⊆ ℂ` be a normal extension of `ℚ`, for instance the
splitting field of `f`, and let `E ⊆ L` be finite. Then `E` is closed under conjugation if and
only if it is stable under `Gal(L/ℚ)`. -/
theorem conjClosed_iff_galStable (L : IntermediateField ℚ ℂ) [Normal ℚ L] {E : Finset ℂ}
    (hEL : ∀ e ∈ E, e ∈ L) :
    ConjClosed E ↔ ∀ σ : L ≃ₐ[ℚ] L, ∀ x : L, (x : ℂ) ∈ E → ((σ x : L) : ℂ) ∈ E := by
  constructor
  · intro hE σ x hx
    apply hE _ hx
    rw [← IntermediateField.minpoly_eq x, ← minpoly.algEquiv_eq σ x,
      IntermediateField.minpoly_eq (σ x)]
    exact minpoly.aeval ℚ _
  · intro hσ e he z hz
    have hn : Normal ℚ L := inferInstance
    let x : L := ⟨e, hEL e he⟩
    have hxint : IsIntegral ℚ x := hn.isIntegral x
    have hmx : minpoly ℚ x = minpoly ℚ e := IntermediateField.minpoly_eq x
    have hzL : z ∈ L := by
      have hz' : z ∈ (minpoly ℚ x).rootSet ℂ := by
        rw [mem_rootSet]
        exact ⟨minpoly.ne_zero hxint, by rw [hmx]; exact hz⟩
      rw [← (hn.splits x).image_rootSet_of_map_ne_zero (IntermediateField.val L)
        (map_ne_zero (minpoly.ne_zero hxint))] at hz'
      obtain ⟨w, -, hw⟩ := hz'
      rw [← hw]
      exact w.2
    let w : L := ⟨z, hzL⟩
    have hw' : aeval w (minpoly ℚ x) = 0 := by
      apply Subtype.val_injective
      rw [← IntermediateField.aeval_coe, hmx]
      exact hz
    obtain ⟨σ, hσw⟩ := (isConjRoot_of_aeval_eq_zero hxint hw').symm.exists_algEquiv
    have h := hσ σ x he
    rw [hσw] at h
    exact h

end GaloisGroups
