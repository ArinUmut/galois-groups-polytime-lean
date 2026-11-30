import Mathlib
import GaloisGroups.E2E.Core.Values

/-!
# Pairwise distinctness of approximate values; factor lists of length one

* `pairOK θ v`: all distinct indices `i ≠ j` of the list `v` have `|v_i - v_j|² > θ`;
  `pairCheckP` computes it (`run_pairCheckP`), with query count and sizes.
* `powQ`, `powQP`: `q^K` by `K` multiplications.
* `lengthOne`, `lengthOne_iff_irreducible`: a factor list of a monic `R` (monic irreducible
  factors with product `R`) has one element iff `R` is irreducible.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {O : GOracle}

/-- The pairs of indices below `N`. -/
def idxPairs (N : ℕ) : List (ℕ × ℕ) := (List.range N).flatMap fun i => (List.range N).map (i, ·)

theorem mem_idxPairs {N : ℕ} {p : ℕ × ℕ} : p ∈ idxPairs N ↔ p.1 < N ∧ p.2 < N := by
  simp [idxPairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨hi, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, rfl⟩

theorem length_idxPairs (N : ℕ) : (idxPairs N).length = N * N := by
  simp [idxPairs, List.length_flatMap, List.map_const', List.sum_replicate]

/-- The pure test. -/
def pairStep (θ : ℚ) (v : List (ℚ × ℚ)) (ok : Bool) (p : ℕ × ℕ) : Bool :=
  if p.1 = p.2 then ok else ok && !decide (distSq (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0)) ≤ θ)

/-- All distinct pairs are farther apart than `θ` (in squared distance). -/
def pairOK (θ : ℚ) (v : List (ℚ × ℚ)) : Prop :=
  ∀ i j, i < v.length → j < v.length → i ≠ j →
    θ < distSq (v.getD i (0, 0)) (v.getD j (0, 0))

/-- The test as a program.

Uncharged local steps: the list `idxPairs N` of `N²` index pairs and the `N` diagonal pairs, which ask no query: `O(N²)` list cells; every off-diagonal pair is charged by its queries. -/
def pairCheckP (θ : ℚ) (v : List (ℚ × ℚ)) : GProg Bool :=
  (idxPairs v.length).foldlM (fun ok p =>
    if p.1 = p.2 then pure ok else do
      let d ← distSqP (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0))
      let b ← qleP d θ
      pure (ok && !b)) true

theorem foldl_pairStep (θ : ℚ) (v : List (ℚ × ℚ)) (l : List (ℕ × ℕ)) (b : Bool) :
    l.foldl (pairStep θ v) b = true ↔
      b = true ∧ ∀ p ∈ l, p.1 ≠ p.2 → θ < distSq (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0)) := by
  induction l generalizing b with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih]
    simp only [pairStep, List.mem_cons, forall_eq_or_imp]
    by_cases hp : p.1 = p.2
    · simp [hp]
    · simp only [hp, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, not_le, ne_eq, not_false_eq_true, forall_const]
      tauto

theorem run_pairCheckP (hO : Level0Spec O) (θ : ℚ) (v : List (ℚ × ℚ)) :
    (pairCheckP θ v).run O = true ↔ pairOK θ v := by
  have : (pairCheckP θ v).run O = (idxPairs v.length).foldl (pairStep θ v) true := by
    rw [pairCheckP, run_foldlM]
    congr 1
    funext ok p
    by_cases h : p.1 = p.2
    · simp [h, pairStep]
    · simp [h, pairStep, run_distSqP hO, run_qleP hO]
  rw [this, foldl_pairStep]
  simp only [true_and]
  constructor
  · intro h i j hi hj hij
    exact h (i, j) (mem_idxPairs.2 ⟨hi, hj⟩) hij
  · intro h p hp hne
    exact h p.1 p.2 (mem_idxPairs.1 hp).1 (mem_idxPairs.1 hp).2 hne

theorem queries_pairCheckP (θ : ℚ) (v : List (ℚ × ℚ)) :
    (pairCheckP θ v).queries O ≤ v.length * v.length * 6 := by
  rw [pairCheckP, ← length_idxPairs]
  refine queries_foldlM_le O _ _ _ fun ok p _ => ?_
  by_cases h : p.1 = p.2
  · simp [h]
  · simp [h, queries_distSqP]

theorem allQ_pairCheckP (hO : Level0Spec O) (θ : ℚ) (v : List (ℚ × ℚ)) {W : ℕ}
    (hv : ∀ k, approxSize (v.getD k (0, 0)) ≤ W) :
    (pairCheckP θ v).AllQ O fun q => q.size ≤ 16 * W + ratSize θ := by
  rw [pairCheckP]
  refine allQ_foldlM O _ _ _ fun ok p _ => ?_
  by_cases h : p.1 = p.2
  · simp [h]
  · simp only [h, ↓reduceIte, allQ_bind, allQ_qleP, allQ_pure, and_true, run_distSqP hO]
    refine ⟨allQ_mono O (fun q hq => ?_) _ (allQ_distSqP hO _ _), ?_⟩
    · have := hv p.1; have := hv p.2; omega
    · simp only [Query.size, PrimOp.size]
      have := ratSize_distSq_le (v.getD p.1 (0, 0)) (v.getD p.2 (0, 0))
      have := hv p.1; have := hv p.2; omega

/-! ### Powers -/

/-- `q^K` by `K` multiplications.

Uncharged local steps: none beyond the `K` queries. -/
def powQP (q : ℚ) : ℕ → GProg ℚ
  | 0 => pure 1
  | K + 1 => do
    let r ← powQP q K
    qmulP r q

theorem run_powQP (hO : Level0Spec O) (q : ℚ) : ∀ K, (powQP q K).run O = q ^ K
  | 0 => by simp [powQP]
  | K + 1 => by simp [powQP, run_powQP hO q K, run_qmulP hO, pow_succ]

theorem queries_powQP (q : ℚ) : ∀ K, (powQP q K).queries O = K
  | 0 => rfl
  | K + 1 => by simp [powQP, queries_powQP q K] <;> omega

theorem allQ_powQP (hO : Level0Spec O) (q : ℚ) :
    ∀ K, (powQP q K).AllQ O fun r => r.size ≤ (K + 1) * ratSize q + ratSize 1
  | 0 => trivial
  | K + 1 => by
    simp only [powQP, allQ_bind, allQ_qmulP, run_powQP hO]
    refine ⟨allQ_mono O (fun r hr => by nlinarith) _ (allQ_powQP hO q K), ?_⟩
    simp only [Query.size, PrimOp.size]
    have h : ∀ k : ℕ, ratSize (q ^ k) ≤ k * ratSize q + ratSize 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have := ratSize_mul_le (q ^ k) q
        nlinarith
    have := h K
    nlinarith

/-! ### Factor lists of length one -/

theorem monic_list_prod' {l : List ℤ[X]} (h : ∀ q ∈ l, q.Monic) : l.prod.Monic := by
  induction l with
  | nil => exact monic_one
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun q hq => h q (List.mem_cons_of_mem a hq))

/-- The list has exactly one element. -/
def lengthOne {α : Type*} : List α → Bool
  | [_] => true
  | _ => false

theorem lengthOne_iff_irreducible {R : ℤ[X]} {F : List ℤ[X]}
    (hF : ∀ g ∈ F, g.Monic ∧ Irreducible g) (hprod : F.prod = R) :
    lengthOne F = true ↔ Irreducible R := by
  match F, hF, hprod with
  | [], _, h => simp only [lengthOne, List.prod_nil] at h ⊢; rw [← h]; simp
  | [g], hF, h =>
    simp only [lengthOne, List.prod_cons, List.prod_nil, mul_one] at h ⊢
    rw [← h]; simpa using (hF g List.mem_cons_self).2
  | g :: h :: rest, hF, hp =>
    simp only [lengthOne, Bool.false_eq_true, false_iff]
    intro hirr
    rw [← hp, List.prod_cons] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · exact (hF g List.mem_cons_self).2.not_isUnit hu
    · have hmon : (h :: rest).prod.Monic := monic_list_prod' fun q hq =>
        (hF q (List.mem_cons_of_mem g hq)).1
      have h1 := Polynomial.Monic.isUnit_iff hmon |>.1 hu
      rw [List.prod_cons] at h1
      exact (hF h (List.mem_cons_of_mem _ List.mem_cons_self)).2.not_isUnit
        (isUnit_iff_exists_inv.2 ⟨_, h1⟩)

end

end GaloisGroups.E2E.Core
