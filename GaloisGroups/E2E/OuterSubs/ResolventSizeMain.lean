import GaloisGroups.E2E.OuterSubs.ResolventSize
import GaloisGroups.E2E.OuterSubs.ResidueOrbit
import GaloisGroups.E2E.Core.Approx
import GaloisGroups.E2E.Core.TupleExpr

/-!
# The size of the tuple resolvent

The tuple values `Σ c^i α_i` are bounded by `N = (t + 1) (c + 1)^t 2^{t(s+1)}`, where
`s = polySize f` and the roots have norm at most `2^s`. The resolvent is a product of `M` linear
factors with `M = |{tuples}|`, so its coefficients are bounded by `(2N)^M` and its discriminant by
the Sylvester determinant bound of `ResolventSize`.
-/

open Polynomial Finset
open scoped Nat

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core

variable {f : ℤ[X]} {ℓ : Labelling f}

/-- **The tuple values are bounded.** -/
theorem norm_tupleValC_le (hm : f.Monic) {t : ℕ} (ht1 : 1 ≤ t) (c : ℕ)
    (x : Fin t ↪ Fin f.natDegree) :
    ‖tupleValC t ℓ c x‖ ≤
      ((t + 1) * (c + 1) ^ t * 2 ^ (t * (polySize f + 1)) : ℕ) := by
  rw [tupleValC, exprVal_tupleExpr]
  have hroot : ∀ i : Fin t, ‖(((ℓ (x i) : (fQ f).rootSet ℂ)) : ℂ)‖ ≤
      ((2 ^ polySize f : ℕ) : ℝ) := by
    intro i
    simpa using norm_root_le hm (ℓ (x i)).2
  have hterm : ∀ i : Fin t, ‖(c : ℂ) ^ (i : ℕ) * ((ℓ (x i) : (fQ f).rootSet ℂ) : ℂ)‖ ≤
      ((c + 1 : ℕ) : ℝ) ^ t * ((2 ^ polySize f : ℕ) : ℝ) := by
    intro i
    rw [norm_mul, norm_pow]
    have hc : ‖(c : ℂ)‖ ≤ ((c + 1 : ℕ) : ℝ) := by
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.le_succ c
    have hi : (i : ℕ) ≤ t := Nat.le_of_lt i.2
    have h1 : ‖(c : ℂ)‖ ^ (i : ℕ) ≤ ((c + 1 : ℕ) : ℝ) ^ (i : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) hc _
    have h2 : ((c + 1 : ℕ) : ℝ) ^ (i : ℕ) ≤ ((c + 1 : ℕ) : ℝ) ^ t := by
      gcongr
      push_cast
      linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ (c : ℝ))]
    have hr : (0 : ℝ) ≤ ((2 ^ polySize f : ℕ) : ℝ) := by positivity
    have hc0 : (0 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) ^ (i : ℕ) := by positivity
    calc ‖(c : ℂ)‖ ^ (i : ℕ) * ‖((ℓ (x i) : (fQ f).rootSet ℂ) : ℂ)‖
        ≤ ((c + 1 : ℕ) : ℝ) ^ (i : ℕ) * ((2 ^ polySize f : ℕ) : ℝ) := by
          exact mul_le_mul h1 (hroot i) (norm_nonneg _) (by positivity)
      _ ≤ ((c + 1 : ℕ) : ℝ) ^ t * ((2 ^ polySize f : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_right h2 hr
  calc ‖∑ i : Fin t, (c : ℂ) ^ (i : ℕ) * ((ℓ (x i) : (fQ f).rootSet ℂ) : ℂ)‖
      ≤ ∑ i : Fin t, ‖(c : ℂ) ^ (i : ℕ) * ((ℓ (x i) : (fQ f).rootSet ℂ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin t, (((c + 1 : ℕ) : ℝ) ^ t * ((2 ^ polySize f : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (t : ℝ) * (((c + 1 : ℕ) : ℝ) ^ t * ((2 ^ polySize f : ℕ) : ℝ)) := by simp
    _ ≤ ((t + 1 : ℕ) : ℝ) *
          (((c + 1 : ℕ) : ℝ) ^ t * ((2 : ℝ) ^ (t * (polySize f + 1)))) := by
        gcongr
        · norm_num
        · have hle : polySize f ≤ t * (polySize f + 1) := by nlinarith
          rw [Nat.cast_pow]
          norm_num
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    _ = (((t + 1) * (c + 1) ^ t * 2 ^ (t * (polySize f + 1)) : ℕ) : ℝ) := by
        push_cast
        ring

/-- The natural bound on the tuple values: `(t + 1) (c + 1)^t 2^{t(s+1)}`. -/
def tupleValBound (t s c : ℕ) : ℕ := (t + 1) * (c + 1) ^ t * 2 ^ (t * (s + 1))

/-- **The resolvent coefficients are bounded.** -/
theorem resolvent_coeff_natAbs_le {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ) {t : ℕ} (ht1 : 1 ≤ t) {c : ℕ} {Rc : ℤ[X]}
    (hRc : (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc) (k : ℕ) :
    (Rc.coeff k).natAbs ≤
      (2 * tupleValBound t (polySize f) c) ^ Fintype.card (Fin t ↪ Fin f.natDegree) := by
  obtain ⟨-, hRsplit⟩ := resolvent_spec (t := t) hO hg c hRc
  have hN : 1 ≤ tupleValBound t (polySize f) c := by
    rw [Nat.one_le_iff_ne_zero]
    unfold tupleValBound
    positivity
  exact coeff_natAbs_le_of_map_prod (v := fun x => tupleValC t ℓ c x)
    (N := tupleValBound t (polySize f) c) hRsplit hN
    (fun x => norm_tupleValC_le hg.1 ht1 c x) k

/-- **The resolvent discriminant is bounded.** -/
theorem resolvent_discr_natAbs_le {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hO : Level0Spec O) (hg : GoodInput f a ℓ) {t : ℕ} (ht1 : 1 ≤ t)
    {c : ℕ} {Rc : ℤ[X]}
    (hRc : (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc) :
    Rc.discr.natAbs ≤
      (Rc.natDegree + (Rc.natDegree - 1))! *
        (Rc.natDegree * (2 * tupleValBound t (polySize f) c) ^
          Fintype.card (Fin t ↪ Fin f.natDegree)) ^ (Rc.natDegree + (Rc.natDegree - 1)) := by
  obtain ⟨hRm, -⟩ := resolvent_spec (t := t) hO hg c hRc
  exact discr_natAbs_le_of_coeff_bound hRm fun k => resolvent_coeff_natAbs_le hO hg ht1 hRc k

end GaloisGroups.E2E.OuterSubs
