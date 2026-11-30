import Mathlib
import GaloisGroups.E2E.Core.CArith

/-!
# Evaluating integral expressions at complex rational points

`evalMvP x E` evaluates `E ∈ ℤ[X_1, …, X_n]` at `x ∈ ℚ(i)^n`, monomial by monomial, by complex
multiplications and additions. Its value is `E(x)` (`toC_run_evalMvP`); with `x_i` of size
invariant `CSmall D 1 W`, every query has size at most `evalSize Δ W d` for `Δ = mvSize E`,
`D ≤ 2^d` (`allQ_evalMvP`), and there are at most `Δ (6Δ + 2)` queries (`queries_evalMvP_le`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {n : ℕ}

/-! ### Powers -/

/-- `acc · w^k`. -/
def cmulIter (w : ℚ × ℚ) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, acc => acc
  | k + 1, acc => cmulIter w k (cmul acc w)

/-- `acc · w^k` by `k` complex multiplications.

Uncharged local steps: constant-size bookkeeping only. -/
def powMulP (w : ℚ × ℚ) : ℕ → ℚ × ℚ → GProg (ℚ × ℚ)
  | 0, acc => pure acc
  | k + 1, acc => do
    let acc' ← cmulP acc w
    powMulP w k acc'

variable {O : GOracle}

theorem run_powMulP (hO : Level0Spec O) (w : ℚ × ℚ) :
    ∀ k acc, (powMulP w k acc).run O = cmulIter w k acc
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [powMulP, Prog.run_bind, run_cmulP hO, cmulIter]
    exact run_powMulP hO w k _

theorem toC_cmulIter (w : ℚ × ℚ) : ∀ k acc, toC (cmulIter w k acc) = toC acc * toC w ^ k
  | 0, acc => by simp [cmulIter]
  | k + 1, acc => by rw [cmulIter, toC_cmulIter w k, toC_cmul, pow_succ']; ring

theorem queries_powMulP (w : ℚ × ℚ) : ∀ k acc, (powMulP w k acc).queries O = 6 * k
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [powMulP, Prog.queries_bind, queries_cmulP]
    rw [queries_powMulP w k]; ring

theorem cSmall_cmulIter {D W : ℕ} {w : ℚ × ℚ} (hw : CSmall D 1 W w) :
    ∀ k acc t m, CSmall D t m acc → CSmall D (t + k) (m + k * (W + 2)) (cmulIter w k acc)
  | 0, acc, t, m, h => by simpa [cmulIter] using h
  | k + 1, acc, t, m, h => by
    have h1 := h.cmul hw
    have h2 := cSmall_cmulIter hw k _ _ _ h1
    simp only [cmulIter]
    refine h2.mono (by omega) (by ring_nf; omega)

theorem allQ_powMulP (hO : Level0Spec O) {D W d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d) {w : ℚ × ℚ}
    (hw : CSmall D 1 W w) {S : ℕ} :
    ∀ k acc t m, CSmall D t m acc →
      (∀ j, j < k → 2 * (m + j * (W + 2) + W + 2 * ((t + j + 1) * d) + 4) ≤ S) →
      (powMulP w k acc).AllQ O fun q => q.size ≤ S
  | 0, _, _, _, _, _ => trivial
  | k + 1, acc, t, m, h, hS => by
    simp only [powMulP, allQ_bind, run_cmulP hO]
    refine ⟨allQ_mono O (fun q hq => ?_) _ (allQ_cmulP hO hD hDd h hw), ?_⟩
    · have := hS 0 (by omega); simp at this; omega
    · refine allQ_powMulP hO hD hDd hw k _ (t + 1) (m + W + 1) (h.cmul hw) fun j hj => ?_
      have := hS (j + 1) (by omega)
      have e : (t + 1 + j + 1) * d = (t + (j + 1) + 1) * d := by ring_nf
      nlinarith

/-! ### Monomials -/

/-- The monomial value `a ∏_i x_i^{s_i}`. -/
def monoVal (x : Fin n → ℚ × ℚ) (s : Fin n →₀ ℕ) (a : ℤ) : ℚ × ℚ :=
  (List.finRange n).foldl (fun acc i => cmulIter (x i) (s i) acc) ((a : ℚ), 0)

/-- The monomial as a program.

Uncharged local steps: reading the exponents of `s`; `n` lookups. -/
def monoP (x : Fin n → ℚ × ℚ) (s : Fin n →₀ ℕ) (a : ℤ) : GProg (ℚ × ℚ) :=
  (List.finRange n).foldlM (fun acc i => powMulP (x i) (s i) acc) ((a : ℚ), 0)

theorem run_monoP (hO : Level0Spec O) (x : Fin n → ℚ × ℚ) (s : Fin n →₀ ℕ) (a : ℤ) :
    (monoP x s a).run O = monoVal x s a := by
  simp only [monoP, monoVal, run_foldlM]
  congr 1
  funext acc i
  exact run_powMulP hO _ _ _

theorem toC_foldl_cmulIter (x : Fin n → ℚ × ℚ) (s : Fin n →₀ ℕ) (l : List (Fin n))
    (acc : ℚ × ℚ) : toC (l.foldl (fun acc i => cmulIter (x i) (s i) acc) acc) =
      toC acc * (l.map fun i => toC (x i) ^ s i).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih => rw [List.foldl_cons, ih, toC_cmulIter, List.map_cons, List.prod_cons]; ring

theorem toC_monoVal (x : Fin n → ℚ × ℚ) (s : Fin n →₀ ℕ) (a : ℤ) :
    toC (monoVal x s a) = (a : ℂ) * ∏ i, toC (x i) ^ s i := by
  rw [monoVal, toC_foldl_cmulIter, Fin.prod_univ_def]
  congr 1

/-- The query-size bound of evaluation. -/
def evalSize (Δ W d : ℕ) : ℕ := 2 * (Δ * (W + 3) + W + 2 * ((Δ + 1) * d) + 4)

theorem cSmall_foldl_cmulIter {D W : ℕ} {x : Fin n → ℚ × ℚ} (hx : ∀ i, CSmall D 1 W (x i))
    (s : Fin n →₀ ℕ) (l : List (Fin n)) (acc : ℚ × ℚ) (t m : ℕ) (h : CSmall D t m acc) :
    CSmall D (t + (l.map s).sum) (m + (l.map s).sum * (W + 2))
      (l.foldl (fun acc i => cmulIter (x i) (s i) acc) acc) := by
  induction l generalizing acc t m with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.foldl_cons]
    have h1 := cSmall_cmulIter (hx i) (s i) acc t m h
    refine (ih _ _ _ h1).mono (by simp; omega) (by simp; ring_nf; omega)

theorem allQ_monoFold (hO : Level0Spec O) {D W d Δ : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {x : Fin n → ℚ × ℚ} (hx : ∀ i, CSmall D 1 W (x i)) (s : Fin n →₀ ℕ) (l : List (Fin n))
    (acc : ℚ × ℚ) (t m : ℕ) (h : CSmall D t m acc) (ht : t + (l.map s).sum ≤ Δ)
    (hm : m + (l.map s).sum * (W + 2) ≤ Δ * (W + 2)) :
    (l.foldlM (fun acc i => powMulP (x i) (s i) acc) acc).AllQ O
      fun q => q.size ≤ evalSize Δ W d := by
  induction l generalizing acc t m with
  | nil => trivial
  | cons i l ih =>
    rw [List.foldlM_cons, allQ_bind]
    simp only [List.map_cons, List.sum_cons] at ht hm
    refine ⟨allQ_powMulP hO hD hDd (hx i) (s i) acc t m h fun j hj => ?_, ?_⟩
    · have e1 : (t + j + 1) * d ≤ (Δ + 1) * d := Nat.mul_le_mul_right _ (by omega)
      have e2 : m + j * (W + 2) ≤ Δ * (W + 2) := by
        have : j * (W + 2) ≤ (s i + (l.map s).sum) * (W + 2) := Nat.mul_le_mul_right _ (by omega)
        omega
      unfold evalSize; nlinarith
    · rw [run_powMulP hO]
      exact ih _ (t + s i) (m + s i * (W + 2)) (cSmall_cmulIter (hx i) (s i) acc t m h)
        (by omega) (by rw [add_mul] at hm; omega)

theorem queries_monoP (x : Fin n → ℚ × ℚ) (s : Fin n →₀ ℕ) (a : ℤ) :
    (monoP x s a).queries O = 6 * ∑ i, s i := by
  have key : ∀ (l : List (Fin n)) acc,
      (l.foldlM (fun acc i => powMulP (x i) (s i) acc) acc).queries O = 6 * (l.map s).sum := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons i l ih =>
      intro acc
      rw [List.foldlM_cons, Prog.queries_bind, queries_powMulP, ih]
      simp; ring
  rw [monoP, key, ← Fin.sum_univ_def]

/-! ### Polynomials -/

/-- Evaluation of `E` at `x`, monomial by monomial.

Uncharged local steps: listing the support of `E`; `Finset.toList` has no code, so this program is used in proofs about `MvPolynomial` expressions (`SymPolySpec`); the computable programs evaluate straight-line programs (`valsS`, `symPolySLPP`). -/
def evalMvP (x : Fin n → ℚ × ℚ) (E : MvPolynomial (Fin n) ℤ) : GProg (ℚ × ℚ) :=
  E.support.toList.foldlM (fun acc s => do
    let m ← monoP x s (E.coeff s)
    caddP acc m) (0, 0)

theorem toC_foldl_cadd {ι : Type*} (g : ι → ℚ × ℚ) (l : List ι) (acc : ℚ × ℚ) :
    toC (l.foldl (fun acc s => cadd acc (g s)) acc) = toC acc + (l.map fun s => toC (g s)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons s l ih => rw [List.foldl_cons, ih, toC_cadd, List.map_cons, List.sum_cons]; ring

/-- **Value of the evaluation.** -/
theorem toC_run_evalMvP (hO : Level0Spec O) (x : Fin n → ℚ × ℚ) (E : MvPolynomial (Fin n) ℤ) :
    toC ((evalMvP x E).run O) = MvPolynomial.aeval (fun i => toC (x i)) E := by
  have hrun : (evalMvP x E).run O =
      E.support.toList.foldl (fun acc s => cadd acc (monoVal x s (E.coeff s))) (0, 0) := by
    rw [evalMvP, run_foldlM]
    congr 1
    funext acc s
    simp only [Prog.run_bind, run_monoP hO, run_caddP hO]
  rw [hrun, toC_foldl_cadd, Finset.sum_map_toList]
  simp only [toC_monoVal]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have : toC (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
  rw [this, zero_add]
  rfl

theorem sum_le_mvSize (E : MvPolynomial (Fin n) ℤ) {s : Fin n →₀ ℕ} (hs : s ∈ E.support) :
    bitLen (E.coeff s) + ∑ i, s i ≤ mvSize E := by
  unfold mvSize
  have := Finset.single_le_sum (f := fun s => bitLen (E.coeff s) + ∑ i, s i)
    (fun _ _ => Nat.zero_le _) hs
  omega

theorem card_support_le_mvSize (E : MvPolynomial (Fin n) ℤ) : E.support.card ≤ mvSize E := by
  unfold mvSize
  have : ∀ s ∈ E.support, 1 ≤ bitLen (E.coeff s) + ∑ i, s i := fun s _ => by unfold bitLen; omega
  have := Finset.card_nsmul_le_sum _ _ 1 this
  simp at this
  omega

theorem queries_evalMvP_le (x : Fin n → ℚ × ℚ) (E : MvPolynomial (Fin n) ℤ) :
    (evalMvP x E).queries O ≤ mvSize E * (6 * mvSize E + 2) := by
  rw [evalMvP]
  have h := queries_foldlM_le O (fun acc s => do
      let m ← monoP x s (E.coeff s)
      caddP acc m) E.support.toList (0, 0) (c := 6 * mvSize E + 2) fun acc s hs => by
    simp only [Prog.queries_bind, queries_monoP, queries_caddP]
    have := sum_le_mvSize E (Finset.mem_toList.1 hs)
    omega
  rw [Finset.length_toList] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_support_le_mvSize E))

theorem cSmall_monoVal {D W : ℕ} {x : Fin n → ℚ × ℚ} (hx : ∀ i, CSmall D 1 W (x i))
    (E : MvPolynomial (Fin n) ℤ) {s : Fin n →₀ ℕ} (hs : s ∈ E.support) :
    CSmall D (mvSize E) (mvSize E * (W + 2)) (monoVal x s (E.coeff s)) := by
  have h0 : CSmall D 0 (bitLen (E.coeff s)) (((E.coeff s : ℤ) : ℚ), 0) :=
    ⟨small_intCast D _, small_zero _ _ _⟩
  have h1 := cSmall_foldl_cmulIter hx s (List.finRange n) _ 0 _ h0
  rw [← Fin.sum_univ_def] at h1
  have := sum_le_mvSize E hs
  refine h1.mono (by omega) ?_
  have : bitLen (E.coeff s) + (∑ i, s i) * (W + 2) ≤ (bitLen (E.coeff s) + ∑ i, s i) * (W + 2) := by
    nlinarith
  nlinarith

/-- **Query sizes of the evaluation.** -/
theorem allQ_evalMvP (hO : Level0Spec O) {D W d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {x : Fin n → ℚ × ℚ} (hx : ∀ i, CSmall D 1 W (x i)) (E : MvPolynomial (Fin n) ℤ) :
    (evalMvP x E).AllQ O fun q => q.size ≤ evalSize (mvSize E) W d := by
  set Δ := mvSize E with hΔ
  have key : ∀ (l : List (Fin n →₀ ℕ)) (acc : ℚ × ℚ) (j : ℕ), (∀ s ∈ l, s ∈ E.support) →
      j + l.length ≤ Δ → CSmall D Δ (Δ * (W + 2) + j) acc →
      (l.foldlM (fun acc s => do
        let m ← monoP x s (E.coeff s)
        caddP acc m) acc).AllQ O fun q => q.size ≤ evalSize Δ W d := by
    intro l
    induction l with
    | nil => intros; trivial
    | cons s l ih =>
      intro acc j hl hj hacc
      have hs := hl s List.mem_cons_self
      rw [List.foldlM_cons, allQ_bind, allQ_bind]
      have hmono := cSmall_monoVal hx E hs
      have hsum := sum_le_mvSize E hs
      rw [← hΔ] at hmono hsum
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine allQ_monoFold hO hD hDd hx s (List.finRange n) _ 0 _
          ⟨small_intCast D _, small_zero _ _ _⟩ ?_ ?_
        · rw [← Fin.sum_univ_def]; omega
        · rw [← Fin.sum_univ_def]; nlinarith
      · rw [run_monoP hO]
        refine allQ_mono O (fun q hq => ?_) _ (allQ_caddP hO hD hDd hacc
          (hmono.mono le_rfl (by omega)))
        unfold evalSize
        simp only [List.length_cons] at hj
        nlinarith
      · simp only [Prog.run_bind, run_monoP hO, run_caddP hO]
        exact ih _ (j + 1) (fun s hs => hl s (List.mem_cons_of_mem _ hs))
          (by simp only [List.length_cons] at hj; omega)
          (hacc.cadd (hmono.mono le_rfl (by omega : Δ * (W + 2) ≤ Δ * (W + 2) + j)))
  exact key _ _ 0 (fun s hs => Finset.mem_toList.1 hs)
    (by rw [Finset.length_toList, zero_add]; exact card_support_le_mvSize E)
    ⟨small_zero _ _ _, small_zero _ _ _⟩

end

end GaloisGroups.E2E.Core
