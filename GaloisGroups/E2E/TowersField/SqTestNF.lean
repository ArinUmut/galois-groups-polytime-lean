import Mathlib
import GaloisGroups.E2E.Interface.Oracles
import GaloisGroups.E2E.Interface.Computable

/-!
# Square tests in a number field by factoring `X² − x` (Theorems 6.2 (c), B (b))

`squareTestNF K x` asks the level-0 oracle `factorNF` [Len83, Lan85] for the irreducible factors of
`X² − x` over the number field `K` (`x` a coefficient vector in the power basis of the generator) and
answers `true` iff there is more than one factor, i.e. iff `x` is a square in `K`
(`squareTestNF_correct`). One query, of size `K.size + size(X² − x)`.
-/

namespace GaloisGroups.E2E.TowersField

open Polynomial GaloisGroups GaloisGroups.E2E

/-- The coefficient vector of `−x`. -/
def negList (x : List ℚ) : List ℚ := x.map fun a => -a

/-- `X² − x` as a polynomial over a number field. -/
def sqPoly (x : List ℚ) : NFPoly := [negList x, [], [1]]

/-- **Square test in a number field.**

Uncharged local steps:
* forming `X² − x` (negating the coefficient vector `x`: `|x|` rational negations);
* comparing the length of the answer with `1`: constant. -/
def squareTestNF (K : NFData) (x : List ℚ) : GProg Bool := do
  let fs ← ask (.factorNF K (sqPoly x))
  pure (decide (fs.length ≠ 1))

theorem listToPoly_neg (x : List ℚ) : listToPoly (negList x) = -listToPoly x := by
  induction x with
  | nil => simp [negList, listToPoly]
  | cons a x ih =>
    simp only [negList, List.map_cons, listToPoly] at ih ⊢
    rw [ih, map_neg]; ring

theorem eltVal_neg (K : NFData) (x : List ℚ) : eltVal K (negList x) = -eltVal K x := by
  rw [eltVal, eltVal, listToPoly_neg, map_neg]

theorem toK_sqPoly (K : NFData) (x : List ℚ) :
    (sqPoly x).toK K = X ^ 2 - C (⟨eltVal K x, eltVal_mem K x⟩ : K.field) := by
  have h1 : (⟨eltVal K [1], eltVal_mem K [1]⟩ : K.field) = 1 := by
    apply Subtype.ext; simp [eltVal, listToPoly]
  have h0 : (⟨eltVal K [], eltVal_mem K []⟩ : K.field) = 0 := by
    apply Subtype.ext; simp [eltVal, listToPoly]
  have hn : (⟨eltVal K (negList x), eltVal_mem K (negList x)⟩ : K.field) =
      -⟨eltVal K x, eltVal_mem K x⟩ := Subtype.ext (eltVal_neg K x)
  simp only [sqPoly, NFPoly.toK, h1, h0, hn, map_neg, map_one, map_zero]
  ring

/-- Monic irreducible factors whose product is irreducible: exactly one factor. -/
theorem length_eq_one_of_prod_irreducible {R : Type*} [Field R] {l : List R[X]}
    (hl : ∀ h ∈ l, h.Monic ∧ Irreducible h) (hp : Irreducible l.prod) : l.length = 1 := by
  match l, hl, hp with
  | [], _, hp => exact (hp.not_isUnit (by simp)).elim
  | [_], _, _ => rfl
  | a :: b :: t, hl, hp =>
    exfalso
    rw [List.prod_cons] at hp
    rcases hp.isUnit_or_isUnit rfl with h | h
    · exact (hl a (by simp)).2.not_isUnit h
    · rw [List.prod_cons] at h
      exact (hl b (by simp)).2.not_isUnit (isUnit_of_mul_isUnit_left h)

/-- **Correctness of the square test.** -/
theorem squareTestNF_correct {O : GOracle} (hO : Level0Spec O) {K : NFData} (hK : K.Valid)
    (x : List ℚ) :
    (squareTestNF K x).run O = true ↔ ∃ y : K.field, y ^ 2 = ⟨eltVal K x, eltVal_mem K x⟩ := by
  set x' : K.field := ⟨eltVal K x, eltVal_mem K x⟩
  set p : K.field[X] := X ^ 2 - C x'
  have hpK : (sqPoly x).toK K = p := toK_sqPoly K x
  have hmon : p.Monic := monic_X_pow_sub_C _ two_ne_zero
  have hdeg : p.natDegree = 2 := natDegree_X_pow_sub_C _
  obtain ⟨hfac, hprod⟩ := hO.nfFactor K (sqPoly x) hK (by rw [hpK]; exact hmon)
  rw [hpK] at hprod
  simp only [squareTestNF, Prog.run_bind, Prog.run_ask, Prog.run_pure']
  change decide ((ansFactorNF O K (sqPoly x)).length ≠ 1) = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · intro hlen
    have hred : ¬ Irreducible p := by
      intro hirr
      apply hlen
      have := length_eq_one_of_prod_irreducible
        (l := (ansFactorNF O K (sqPoly x)).map (NFPoly.toK K))
        (by simpa using fun h hh => hfac h hh) (by rw [hprod]; exact hirr)
      simpa using this
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)] at hred
    obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hred
    refine ⟨y, ?_⟩
    have := (mem_roots hmon.ne_zero).1 hy
    simp only [p, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
    exact this
  · rintro ⟨y, hy⟩ hlen
    have hirr : Irreducible p := by
      obtain ⟨h, hh⟩ := List.length_eq_one_iff.1 hlen
      have := hprod
      rw [hh] at this hfac
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      rw [← this]
      exact (hfac h (by simp)).2
    have hroot : p.IsRoot y := by simp [p, hy]
    exact (Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot |> fun h => by
      rw [degree_eq_natDegree hmon.ne_zero, hdeg] at h; norm_num at h)

end GaloisGroups.E2E.TowersField
