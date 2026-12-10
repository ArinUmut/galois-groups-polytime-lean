import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# PIT, greedy separation, stabilizer chains and Vandermonde discriminants

`GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec.PitAndGreedySep`

This module collects the combinatorial and algebraic core of four arguments used in the
primitive-group pipeline.

## Main results

* `exists_dotProduct_ne_zero`: greedy avoidance of linear forms. Over a field with at least
  `R + 1` elements, for at most `R` nonzero linear forms on `F^m` there is a vector `v` that is
  non-orthogonal to all of them. This is the polynomial-identity-testing step `V3 M-03`.
* `prod_one_add_inv_sq_le`, `prod_sqrt_one_add_inv_sq_lt_two`: the Lagrange-basis bound
  `∏ j ∈ [1, E], √(1 + 1/j²) < 2` (`V4 C-02`).
* `sum_abs_lagrange_le`: `∑_t |L_t(i)| ≤ 2^(E+1)` from `|L_t(i)| ≤ binom(E, t) · 2`.
* `stabilizerChain`, `stabilizerChain_antitone`, `stabilizerChain_index_monotone`: the Route II
  intermediate stabilizer chain `K^(j) = ⋂_{i<j} K_i` (`V5 C-02`).
* `splitPoly`, `splitDiscr`, `splitDiscr_ne_zero_iff`: Galois-stable Vandermonde discriminant
  separation for the resolvent `R_S(T) = ∏_{x ∈ S} (T - f x)` (`V5 M-03`, `V3 m-02`).
* `one_le_natAbs_of_ne_zero`: a nonzero integer has absolute value at least one.

## References

* `research/paper_m8/` (the PIT and Route II sections), `ADVERSARIAL_REVIEW_V3_SYSTEMIC.md`,
  `ADVERSARIAL_REVIEW_V4_EXTERNAL.md`, `ADVERSARIAL_REVIEW_V5_EXTERNAL.md`.
-/

noncomputable section

open Finset

namespace GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec

/-! ## 1. Greedy avoidance of linear forms (`V3 M-03`) -/

section Greedy

variable {F : Type*} [Field F]

/-- The linear form `∑ j, ℓ j * X j` as a multivariate polynomial. -/
private def linearForm {m : ℕ} (ℓ : Fin m → F) : MvPolynomial (Fin m) F :=
  ∑ j, MvPolynomial.C (ℓ j) * MvPolynomial.X j

private lemma linearForm_isHomogeneous {m : ℕ} (ℓ : Fin m → F) :
    (linearForm ℓ).IsHomogeneous 1 := by
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h := (MvPolynomial.isHomogeneous_C (σ := Fin m) (ℓ j)).mul
    (MvPolynomial.isHomogeneous_X F j)
  simpa [linearForm] using h

private lemma linearForm_eval {m : ℕ} (ℓ : Fin m → F) (v : Fin m → F) :
    MvPolynomial.eval v (linearForm ℓ) = ∑ j, ℓ j * v j := by
  simp [linearForm]

private lemma linearForm_ne_zero {m : ℕ} {ℓ : Fin m → F} (hℓ : ℓ ≠ 0) : linearForm ℓ ≠ 0 := by
  intro h
  apply hℓ
  funext j
  have h1 : (∑ i, ℓ i * (Pi.single j (1 : F) : Fin m → F) i) = ℓ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have h2 := linearForm_eval ℓ (Pi.single j (1 : F) : Fin m → F)
  rw [h, map_zero] at h2
  exact (h2.trans h1).symm

private lemma prod_linearForm_isHomogeneous {m : ℕ} (forms : List (Fin m → F)) :
    ((forms.map linearForm).prod).IsHomogeneous forms.length := by
  induction forms with
  | nil => simpa using (MvPolynomial.isHomogeneous_one (σ := Fin m) (R := F))
  | cons ℓ rest ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    simpa [Nat.add_comm] using (linearForm_isHomogeneous ℓ).mul ih

/-- **Greedy avoidance of linear forms.** Over a field with at least `R + 1` elements, given at
most `R` nonzero linear forms `ℓ : Fin m → F`, some `v : Fin m → F` satisfies
`∑ j, ℓ j * v j ≠ 0` for every one of them. -/
theorem exists_dotProduct_ne_zero {m R : ℕ} [Fintype F] (hF : R + 1 ≤ Fintype.card F)
    (forms : List (Fin m → F)) (hlen : forms.length ≤ R)
    (hne : ∀ ℓ ∈ forms, ℓ ≠ 0) :
    ∃ v : Fin m → F, ∀ ℓ ∈ forms, (∑ j, ℓ j * v j) ≠ 0 := by
  let P : MvPolynomial (Fin m) F := (forms.map linearForm).prod
  have hPne : P ≠ 0 := by
    intro hzero
    rw [List.prod_eq_zero_iff] at hzero
    obtain ⟨ℓ, hℓ, hℓ0⟩ := List.mem_map.mp hzero
    exact linearForm_ne_zero (hne ℓ hℓ) hℓ0
  have hPhom : P.IsHomogeneous forms.length := prod_linearForm_isHomogeneous forms
  have hcard : (forms.length : Cardinal) ≤ Cardinal.mk F := by
    rw [Cardinal.mk_fintype]
    exact Nat.cast_le.mpr (hlen.trans (by omega))
  have hex : ∃ v : Fin m → F, MvPolynomial.eval v P ≠ 0 := by
    by_contra! h
    exact hPne (hPhom.eq_zero_of_forall_eval_eq_zero_of_le_card h hcard)
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, fun ℓ hℓ => ?_⟩
  have heval : MvPolynomial.eval v P = (forms.map fun ℓ => ∑ j, ℓ j * v j).prod := by
    show MvPolynomial.eval v (forms.map linearForm).prod = _
    rw [map_list_prod]
    simp [List.map_map, linearForm_eval, Function.comp_def]
  rw [heval] at hv
  intro h0
  exact hv (List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨ℓ, hℓ, h0⟩))

end Greedy

/-! ## 2. The Lagrange-basis bound (`V4 C-02`) -/

section Lagrange

/-- The telescoping invariant `∏_{j=1}^{E} (1 + 1/j²) ≤ 4 - 4/(E+1)` for `1 ≤ E`. -/
theorem prod_one_add_inv_sq_le (E : ℕ) (hE : 1 ≤ E) :
    ∏ j ∈ Finset.Icc 1 E, (1 + ((j : ℝ))⁻¹ ^ 2) ≤ 4 - 4 / ((E : ℝ) + 1) := by
  induction E, hE using Nat.le_induction with
  | base => norm_num
  | succ E hE ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ E + 1)]
    push_cast
    have hstep : (4 - 4 / ((E : ℝ) + 1)) * (1 + (((E : ℝ) + 1))⁻¹ ^ 2) ≤
        4 - 4 / ((E : ℝ) + 1 + 1) := by
      have h1 : (0 : ℝ) < (E : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (E : ℝ) + 1 + 1 := by positivity
      field_simp
      ring_nf
      nlinarith [sq_nonneg ((E : ℝ) + 1)]
    calc (∏ j ∈ Finset.Icc 1 E, (1 + ((j : ℝ))⁻¹ ^ 2)) * (1 + (((E : ℝ) + 1))⁻¹ ^ 2)
        ≤ (4 - 4 / ((E : ℝ) + 1)) * (1 + (((E : ℝ) + 1))⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ 4 - 4 / ((E : ℝ) + 1 + 1) := hstep

/-- **Lagrange-basis bound**: `∏_{j=1}^{E} √(1 + 1/j²) < 2` for every `E`. -/
theorem prod_sqrt_one_add_inv_sq_lt_two (E : ℕ) :
    ∏ j ∈ Finset.Icc 1 E, Real.sqrt (1 + ((j : ℝ))⁻¹ ^ 2) < 2 := by
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · simp
  rw [← Real.sqrt_prod (Finset.Icc 1 E) (fun j _ => by positivity)]
  have h1 : ∏ j ∈ Finset.Icc 1 E, (1 + ((j : ℝ))⁻¹ ^ 2) ≤ 4 - 4 / ((E : ℝ) + 1) :=
    prod_one_add_inv_sq_le E hE
  have h2 : 4 - 4 / ((E : ℝ) + 1) < 4 := by
    have : 0 < 4 / ((E : ℝ) + 1) := by positivity
    linarith
  have hpos : (0 : ℝ) ≤ 4 - 4 / ((E : ℝ) + 1) := by
    have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
    have hle : 4 / ((E : ℝ) + 1) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  calc Real.sqrt (∏ j ∈ Finset.Icc 1 E, (1 + ((j : ℝ))⁻¹ ^ 2))
      ≤ Real.sqrt (4 - 4 / ((E : ℝ) + 1)) := Real.sqrt_le_sqrt h1
    _ < Real.sqrt 4 := Real.sqrt_lt_sqrt hpos h2
    _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Lagrange-basis `L1` bound**: if every basis element is bounded by
`|L_t(i)| ≤ binom(E, t) · 2`, then `∑_t |L_t(i)| ≤ 2^(E+1)`. -/
theorem sum_abs_lagrange_le {E : ℕ} (L : ℕ → ℝ)
    (hL : ∀ t ∈ Finset.range (E + 1), |L t| ≤ (E.choose t : ℝ) * 2) :
    ∑ t ∈ Finset.range (E + 1), |L t| ≤ 2 ^ (E + 1) := by
  calc ∑ t ∈ Finset.range (E + 1), |L t|
      ≤ ∑ t ∈ Finset.range (E + 1), (E.choose t : ℝ) * 2 := Finset.sum_le_sum hL
    _ = 2 * ∑ t ∈ Finset.range (E + 1), (E.choose t : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = 2 * 2 ^ E := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        norm_num
    _ = 2 ^ (E + 1) := by rw [pow_succ]; ring

end Lagrange


/-! ## 3. The Route II intermediate stabilizer chain (`V5 C-02`) -/

section Chain

variable {G : Type*} [Group G]

/-- The Route II intermediate stabilizer chain `K^(j) = ⋂_{i<j} K_i`. -/
def stabilizerChain (K : ℕ → Subgroup G) (j : ℕ) : Subgroup G :=
  ⨅ i ∈ Finset.range j, K i

/-- `K^(0)` is the whole group: the intersection over no indices. -/
theorem stabilizerChain_zero (K : ℕ → Subgroup G) : stabilizerChain K 0 = ⊤ := by
  simp [stabilizerChain]

/-- One step of the chain: `K^(j+1) = K^(j) ⊓ K_j`. -/
theorem stabilizerChain_succ (K : ℕ → Subgroup G) (j : ℕ) :
    stabilizerChain K (j + 1) = stabilizerChain K j ⊓ K j := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · refine le_iInf fun i => le_iInf fun hi => ?_
      exact iInf_le_of_le i
        (iInf_le_of_le (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self j)))
          le_rfl)
    · exact iInf_le_of_le j (iInf_le_of_le (Finset.mem_range.mpr (Nat.lt_succ_self j)) le_rfl)
  · refine le_iInf fun i => le_iInf fun hi => ?_
    rw [Finset.mem_range] at hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact inf_le_left.trans (iInf_le_of_le i (iInf_le_of_le (Finset.mem_range.mpr hlt) le_rfl))
    · exact inf_le_right

/-- The chain is antitone: `K^(j+1) ≤ K^(j)`. -/
theorem stabilizerChain_succ_le (K : ℕ → Subgroup G) (j : ℕ) :
    stabilizerChain K (j + 1) ≤ stabilizerChain K j :=
  (stabilizerChain_succ K j).le.trans inf_le_left

/-- The chain is antitone as a function of the index. -/
theorem stabilizerChain_antitone (K : ℕ → Subgroup G) : Antitone (stabilizerChain K) := by
  intro j t hjt
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact iInf_le_of_le i
    (iInf_le_of_le (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hjt)) le_rfl)

/-- If the chain reaches `S` at time `t`, then `S` is contained in every earlier member. -/
theorem le_stabilizerChain_of_le {K : ℕ → Subgroup G} {S : Subgroup G} {t : ℕ}
    (hS : stabilizerChain K t = S) {j : ℕ} (hj : j ≤ t) : S ≤ stabilizerChain K j := by
  rw [← hS]
  exact stabilizerChain_antitone K hj

/-- The subgroup indices `[G : K^(j)]` are monotone along the chain. -/
theorem stabilizerChain_index_monotone (K : ℕ → Subgroup G) [Finite G] :
    Monotone fun j => (stabilizerChain K j).index := by
  intro j t hjt
  exact Subgroup.index_antitone (stabilizerChain_antitone K hjt)

end Chain

/-! ## 4. Vandermonde discriminant separation (`V5 M-03`, `V3 m-02`) -/

section Vandermonde

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]

/-- The split polynomial `∏ x ∈ s, (X - f x)`, whose roots are the values of `f` on `s`. -/
def splitPoly (s : Finset ι) (f : ι → K) : Polynomial K :=
  ∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))

/-- The discriminant of `∏ x ∈ s, (X - f x)`: the product of the pairwise differences
`f y - f x` of the roots. It vanishes exactly when two roots coincide. -/
def splitDiscr (s : Finset ι) (f : ι → K) : K :=
  ∏ x ∈ s, ∏ y ∈ s.erase x, (f y - f x)

/-- **Vandermonde discriminant separation**: the discriminant of the resolvent
`R_S(T) = ∏ x ∈ S, (T - f x)` is nonzero exactly when `f` is injective on `S`, i.e. when all
roots are distinct. -/
theorem splitDiscr_ne_zero_iff [DecidableEq K] (s : Finset ι) (f : ι → K) :
    splitDiscr s f ≠ 0 ↔ (s.image f).card = s.card := by
  constructor
  · intro h
    by_contra hc
    have hlt : (s.image f).card < s.card := lt_of_le_of_ne Finset.card_image_le hc
    obtain ⟨x, hx, y, hy, hxy, hfy⟩ := Finset.exists_ne_map_eq_of_card_image_lt hlt
    refine h (Finset.prod_eq_zero hx (Finset.prod_eq_zero (i := y) ?_ ?_))
    · rw [Finset.mem_erase]
      exact ⟨hxy.symm, hy⟩
    · exact sub_eq_zero.mpr hfy.symm
  · intro h
    rw [splitDiscr, Finset.prod_ne_zero_iff]
    intro x hx
    rw [Finset.prod_ne_zero_iff]
    intro y hy
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    have hy' : y ∈ s := Finset.mem_of_mem_erase hy
    have hinj : Set.InjOn f (↑s : Set ι) := Finset.card_image_iff.mp h
    exact sub_ne_zero.mpr fun heq => hyx (hinj hy' hx heq)

omit [DecidableEq ι] in
/-- The roots of the resolvent are the values `f x` for `x ∈ s`, with multiplicity. -/
theorem splitPoly_roots (s : Finset ι) (f : ι → K) :
    (splitPoly s f).roots = s.val.map f := by
  rw [splitPoly, Polynomial.roots_prod (fun x => Polynomial.X - Polynomial.C (f x)) s ?_]
  · simp [Polynomial.roots_X_sub_C]
  · exact Finset.prod_ne_zero_iff.mpr fun x _ => Polynomial.X_sub_C_ne_zero (f x)

omit [DecidableEq ι] in
/-- The resolvent has distinct roots exactly when the roots are pairwise distinct. -/
theorem splitPoly_roots_nodup_iff [DecidableEq K] (s : Finset ι) (f : ι → K) :
    (splitPoly s f).roots.Nodup ↔ (s.image f).card = s.card := by
  rw [splitPoly_roots, Multiset.nodup_map_iff_inj_on s.nodup, Finset.card_image_iff]
  exact Iff.rfl

/-- A nonzero integer has absolute value at least one. In particular the discriminant of a
monic integer polynomial with nonzero discriminant has `natAbs` at least one. -/
theorem one_le_natAbs_of_ne_zero {d : ℤ} (h : d ≠ 0) : 1 ≤ d.natAbs :=
  Int.natAbs_pos.mpr h

end Vandermonde

end GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec

