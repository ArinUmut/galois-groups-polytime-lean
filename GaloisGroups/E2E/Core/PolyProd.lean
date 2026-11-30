import Mathlib
import GaloisGroups.E2E.Core.MvEval
import GaloisGroups.E2E.Precision.Rounding

/-!
# The product `∏ (X - e_j)` over `ℚ(i)` and rounding to `ℤ[X]`

* `cpoly l`: the complex polynomial with coefficient list `l` (constant term first).
* `mulLin p e`, `mulLinP`: coefficients of `p · (X - e)` (`cpoly_mulLin`).
* `prodLin es`, `prodLinP`: coefficients of `∏_j (X - e_j)` (`cpoly_prodLin`), with query counts
  and the size invariant of the coefficients.
* `roundListP`, `intPoly`: rounding the real parts of the coefficients; `intPoly_round_eq` relates
  the result to the precision package's `roundPoly`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

/-- The polynomial `Σ_k l_k X^k`. -/
def cpoly : List (ℚ × ℚ) → ℂ[X]
  | [] => 0
  | a :: l => C (toC a) + X * cpoly l

/-- Coefficients of `(prev + X·q) · (X - e)`, recursively. -/
def mulLinAux (e : ℚ × ℚ) : ℚ × ℚ → List (ℚ × ℚ) → List (ℚ × ℚ)
  | prev, [] => [prev]
  | prev, q :: qs => csub prev (cmul e q) :: mulLinAux e q qs

/-- Coefficients of `p · (X - e)`. -/
def mulLin (p : List (ℚ × ℚ)) (e : ℚ × ℚ) : List (ℚ × ℚ) := mulLinAux e (0, 0) p

theorem toC_zero' : toC ((0, 0) : ℚ × ℚ) = 0 := by apply Complex.ext <;> simp [toC]

theorem cpoly_mulLinAux (e prev : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    cpoly (mulLinAux e prev l) = C (toC prev) + (X - C (toC e)) * cpoly l := by
  induction l generalizing prev with
  | nil => simp [mulLinAux, cpoly]
  | cons q qs ih =>
    rw [mulLinAux, cpoly, ih, cpoly, toC_csub, toC_cmul, C_sub, C_mul]
    ring

theorem cpoly_mulLin (p : List (ℚ × ℚ)) (e : ℚ × ℚ) :
    cpoly (mulLin p e) = (X - C (toC e)) * cpoly p := by
  rw [mulLin, cpoly_mulLinAux, toC_zero', C_0, zero_add]

theorem length_mulLinAux (e prev : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    (mulLinAux e prev l).length = l.length + 1 := by
  induction l generalizing prev with
  | nil => rfl
  | cons q qs ih => simp [mulLinAux, ih]

/-- Coefficients of `∏_j (X - e_j)`. -/
def prodLin (es : List (ℚ × ℚ)) : List (ℚ × ℚ) := es.foldl mulLin [(1, 0)]

theorem cpoly_foldl_mulLin (es : List (ℚ × ℚ)) (p : List (ℚ × ℚ)) :
    cpoly (es.foldl mulLin p) = (es.map fun e => X - C (toC e)).prod * cpoly p := by
  induction es generalizing p with
  | nil => simp
  | cons e es ih => rw [List.foldl_cons, ih, cpoly_mulLin, List.map_cons, List.prod_cons]; ring

theorem cpoly_prodLin (es : List (ℚ × ℚ)) :
    cpoly (prodLin es) = (es.map fun e => X - C (toC e)).prod := by
  rw [prodLin, cpoly_foldl_mulLin]
  have : cpoly [((1 : ℚ), (0 : ℚ))] = 1 := by
    simp only [cpoly, mul_zero, add_zero]
    have : toC ((1 : ℚ), (0 : ℚ)) = 1 := by apply Complex.ext <;> simp [toC]
    rw [this, C_1]
  rw [this, mul_one]

theorem length_foldl_mulLin (es p : List (ℚ × ℚ)) :
    (es.foldl mulLin p).length = p.length + es.length := by
  induction es generalizing p with
  | nil => simp
  | cons e es ih => rw [List.foldl_cons, ih, mulLin, length_mulLinAux]; simp; omega

theorem length_prodLin (es : List (ℚ × ℚ)) : (prodLin es).length = es.length + 1 := by
  rw [prodLin, length_foldl_mulLin]; simp; omega

/-! ### Programs -/

/-- `mulLinAux` as a program.

Uncharged local steps: constant-size bookkeeping only. -/
def mulLinAuxP (e : ℚ × ℚ) : ℚ × ℚ → List (ℚ × ℚ) → GProg (List (ℚ × ℚ))
  | prev, [] => pure [prev]
  | prev, q :: qs => do
    let m ← cmulP e q
    let r ← csubP prev m
    let rest ← mulLinAuxP e q qs
    pure (r :: rest)

/-- `prodLin` as a program.

Uncharged local steps: constant-size bookkeeping only. -/
def prodLinP (es : List (ℚ × ℚ)) : GProg (List (ℚ × ℚ)) :=
  es.foldlM (fun p e => mulLinAuxP e (0, 0) p) [(1, 0)]

variable {O : GOracle}

theorem run_mulLinAuxP (hO : Level0Spec O) (e : ℚ × ℚ) :
    ∀ prev l, (mulLinAuxP e prev l).run O = mulLinAux e prev l
  | prev, [] => rfl
  | prev, q :: qs => by
    simp only [mulLinAuxP, Prog.run_bind, run_cmulP hO, run_csubP hO, Prog.run_pure', mulLinAux]
    rw [run_mulLinAuxP hO e q qs]

theorem run_prodLinP (hO : Level0Spec O) (es : List (ℚ × ℚ)) :
    (prodLinP es).run O = prodLin es := by
  rw [prodLinP, run_foldlM, prodLin]
  congr 1
  funext p e
  exact run_mulLinAuxP hO e _ _

theorem queries_mulLinAuxP (e : ℚ × ℚ) :
    ∀ prev l, (mulLinAuxP e prev l).queries O = 8 * l.length
  | prev, [] => rfl
  | prev, q :: qs => by
    simp only [mulLinAuxP, Prog.queries_bind, queries_cmulP, queries_csubP, queries_pure',
      List.length_cons]
    rw [queries_mulLinAuxP e q qs]; ring

theorem length_run_mulLinAuxP (e : ℚ × ℚ) :
    ∀ prev l, ((mulLinAuxP e prev l).run O).length = l.length + 1
  | prev, [] => rfl
  | prev, q :: qs => by
    simp only [mulLinAuxP, Prog.run_bind, Prog.run_pure', List.length_cons]
    rw [length_run_mulLinAuxP e q qs]

theorem queries_prodLinP (es : List (ℚ × ℚ)) :
    (prodLinP es).queries O ≤ es.length * (8 * (es.length + 1)) := by
  have key : ∀ (l : List (ℚ × ℚ)) (p : List (ℚ × ℚ)), p.length + l.length ≤ es.length + 1 →
      (l.foldlM (fun p e => mulLinAuxP e (0, 0) p) p).queries O ≤
        l.length * (8 * (es.length + 1)) := by
    intro l
    induction l with
    | nil => intros; simp
    | cons e l ih =>
      intro p hp
      simp only [List.length_cons] at hp
      rw [List.foldlM_cons, Prog.queries_bind, queries_mulLinAuxP]
      have h := ih ((mulLinAuxP e (0, 0) p).run O) (by rw [length_run_mulLinAuxP]; omega)
      simp only [List.length_cons]
      have : 8 * p.length ≤ 8 * (es.length + 1) := by omega
      nlinarith
  exact key es _ (by simp; omega)
/-! ### Sizes in the product -/

theorem allQ_mulLinAuxP (hO : Level0Spec O) {D d Kd Me kp mp : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {e : ℚ × ℚ} (he : CSmall D Kd Me e) :
    ∀ prev l, CSmall D kp mp prev → (∀ q ∈ l, CSmall D kp mp q) →
      (mulLinAuxP e prev l).AllQ O
          (fun q => q.size ≤ 2 * (mp + Me + 1 + 2 * ((kp + Kd) * d) + 4)) ∧
        ∀ r ∈ (mulLinAuxP e prev l).run O, CSmall D (kp + Kd) (mp + Me + 2) r
  | prev, [], hprev, _ => by
    refine ⟨trivial, fun r hr => ?_⟩
    simp only [mulLinAuxP, Prog.run_pure', List.mem_singleton] at hr
    subst hr
    exact hprev.mono (by omega) (by omega)
  | prev, q :: qs, hprev, hl => by
    have hq := hl q List.mem_cons_self
    have hm := he.cmul hq
    obtain ⟨h1, h2⟩ := allQ_mulLinAuxP hO hD hDd he q qs hq (fun r hr => hl r (List.mem_cons_of_mem q hr))
    simp only [mulLinAuxP, allQ_bind, run_cmulP hO, run_csubP hO, allQ_pure, and_true,
      Prog.run_bind, Prog.run_pure', List.mem_cons]
    refine ⟨⟨allQ_mono O (fun q hq => ?_) _ (allQ_cmulP hO hD hDd he hq), allQ_mono O
      (fun q hq => ?_) _ (allQ_csubP hO hD hDd (hprev.mono (Nat.le_add_right kp Kd)
        (by omega : mp ≤ mp + Me + 1)) (hm.mono (by omega) (by omega))), h1⟩, ?_⟩
    · have : (Kd + kp) * d = (kp + Kd) * d := by ring
      omega
    · omega
    · rintro r (rfl | hr)
      · exact (hprev.mono (Nat.le_add_right kp Kd) (by omega : mp ≤ mp + Me + 1)).csub
          (hm.mono (by omega) (by omega))
      · exact h2 r hr

/-- The query-size bound of the product of `M` factors. -/
def prodSize (M Kd Me d : ℕ) : ℕ := 2 * (1 + M * (Me + 2) + Me + 1 + 2 * ((M + 1) * Kd * d) + 4)

theorem allQ_prodLinP (hO : Level0Spec O) {D d Kd Me : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    (es : List (ℚ × ℚ)) (hes : ∀ e ∈ es, CSmall D Kd Me e) :
    (prodLinP es).AllQ O fun q => q.size ≤ prodSize es.length Kd Me d := by
  have key : ∀ (l : List (ℚ × ℚ)) (p : List (ℚ × ℚ)) (j : ℕ), (∀ e ∈ l, CSmall D Kd Me e) →
      j + l.length ≤ es.length → (∀ q ∈ p, CSmall D (j * Kd) (1 + j * (Me + 2)) q) →
      (l.foldlM (fun p e => mulLinAuxP e (0, 0) p) p).AllQ O
        fun q => q.size ≤ prodSize es.length Kd Me d := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons e l ih =>
      intro p j hl hj hp
      have he := hl e List.mem_cons_self
      obtain ⟨h1, h2⟩ := allQ_mulLinAuxP hO hD hDd he (kp := j * Kd) (mp := 1 + j * (Me + 2))
        (0, 0) p ⟨small_zero _ _ _, small_zero _ _ _⟩ hp
      rw [List.foldlM_cons, allQ_bind]
      simp only [List.length_cons] at hj
      refine ⟨allQ_mono O (fun q hq => ?_) _ h1, ih _ (j + 1)
        (fun e he => hl e (List.mem_cons_of_mem _ he)) (by omega) fun r hr => ?_⟩
      · unfold prodSize
        have e1 : (j * Kd + Kd) * d ≤ (es.length + 1) * Kd * d := by
          have : j * Kd + Kd ≤ (es.length + 1) * Kd := by nlinarith
          nlinarith
        have e2 : 1 + j * (Me + 2) + Me + 1 ≤ 1 + es.length * (Me + 2) + Me + 1 := by nlinarith
        omega
      · exact (h2 r hr).mono (by ring_nf; omega) (by ring_nf; omega)
  refine key es _ 0 hes (by omega) fun q hq => ?_
  simp only [List.mem_singleton] at hq
  subst hq
  refine ⟨⟨⟨1, by simp⟩, by simp⟩, small_zero _ _ _⟩

/-! ### Rounding -/

/-- Rounding a rational.

Uncharged local steps: none (one query). -/
def qroundP (a : ℚ) : GProg ℤ := primP (.qround a)

@[simp] theorem run_qroundP (hO : Level0Spec O) (a : ℚ) : (qroundP a).run O = round a :=
  run_primP hO _

/-- Rounding the real parts of a coefficient list.

Uncharged local steps: none beyond one query per entry. -/
def roundListP (l : List (ℚ × ℚ)) : GProg (List ℤ) := l.mapM fun z => qroundP z.1

theorem run_roundListP (hO : Level0Spec O) (l : List (ℚ × ℚ)) :
    (roundListP l).run O = l.map fun z => round z.1 := by
  rw [roundListP, Prog.run_mapM]
  congr 1
  funext z
  exact run_qroundP hO z.1

theorem queries_roundListP (l : List (ℚ × ℚ)) : (roundListP l).queries O = l.length := by
  rw [roundListP, queries_mapM]
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    have : (qroundP z.1).queries O = 1 := queries_primP O _
    omega

/-- The integer polynomial with coefficient list `l`, built from its support and coefficient
function (computable, unlike `Polynomial.C`, `Polynomial.X` and ring operations on `ℤ[X]`). -/
def intPoly (l : List ℤ) : ℤ[X] :=
  Polynomial.ofFinsupp
    ⟨((List.range l.length).filter fun k => decide (l.getD k 0 ≠ 0)).toFinset,
      fun k => l.getD k 0, fun k => by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          by_contra hk
          exact h (List.getD_eq_default _ _ (by omega))⟩

theorem coeff_cpoly (l : List (ℚ × ℚ)) (k : ℕ) : (cpoly l).coeff k = toC (l.getD k (0, 0)) := by
  induction l generalizing k with
  | nil => simp [cpoly, toC_zero']
  | cons a l ih =>
    cases k with
    | zero => simp [cpoly]
    | succ k => simp [cpoly, ih]

theorem coeff_intPoly (l : List ℤ) (k : ℕ) : (intPoly l).coeff k = l.getD k 0 := rfl

/-- Rounding the coefficient list is `roundPoly` of the complex polynomial. -/
theorem intPoly_round_eq (l : List (ℚ × ℚ)) :
    intPoly (l.map fun z => round z.1) = roundPoly (cpoly l) (l.length - 1) := by
  ext k
  rw [coeff_intPoly, coeff_roundPoly, coeff_cpoly]
  by_cases hk : k < l.length
  · rw [if_pos (by omega), List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getD_eq_getElem _ _ hk]
    simp [GaloisGroups.roundC, toC]
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    split_ifs with h
    · rw [List.getD_eq_default _ _ (by omega), toC_zero']; simp [GaloisGroups.roundC]
    · rfl

end

end GaloisGroups.E2E.Core
