import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.RelNF

/-!
# Cyclotomic Ring SLPs and Generalized `K₀`-Anchored Affine Outer Engine

This module provides two shared foundational toolkits for `PhaseC_HA` (`F3ClB1Outer`,
`F3ClBGe2Outer`) and affine linking (`AffineLinking`), using only `Spec`, `PolyTools`,
`SymPolyNF`, and `RelNF`:

1. **Part A — Cyclotomic Polynomial `Φ_m(T)` & Rationalized `F_θ(u)` Coordinate SLPs**:
   * Computable integer polynomial arithmetic (`ipTrim`, `ipAdd`, `ipSub`, `ipScale`, `ipMul`,
     `ipMonicDiv`) and `cyclotomicIntPoly (m : ℕ) : List ℤ`, verified against
     `Polynomial.cyclotomic m ℤ` with coefficient bit-length bound `≤ m + 2`.
   * Computable ring-SLP multiplication over `ℤ[T] / (Φ_m(T))` (`cycSLPMul`, `cycSLPProd`)
     using `O(φ(m)^2)` gates per ring multiplication in a shared DAG `SLPState`.
   * Computable `fThetaCycSLPP`: builds the `r = φ(m)` integer-coefficient SLPs
     `F_0, ..., F_{r-1} : SLP n` satisfying
     `∑_{j < r} F_j(x) ζ^j = ∏_{P ∈ lines} (∑_{k=0}^{m-1} ζ^k ∑_{e=0}^{n-1} u^e x_{P[k]}^e)`,
     together with `fThetaCycSLPP_eval`, `fThetaCycSLPP_scaling_hom`,
     `fThetaCycSLPP_exists_nonzero_u`, `fThetaCycSLPP_measure_le`, and `fThetaCycSLPP_cost`.

2. **Part B — Generalized `K₀`-Anchored Affine Outer Quotient Engine**:
   * `mkK0AtP` anchoring `K₀ = ℚ(ℓ orig)` for arbitrary `orig : Fin f.natDegree`.
   * `approxSLPsAtP` and `sepTestSLPsP` for precision-verified SLP separation testing.
   * `solveAffineOuterK0P` with unconditional `solveAffineOuterK0P_sound`,
     `solveAffineOuterK0P_complete`, and `solveAffineOuterK0P_cost`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped BigOperators
open Polynomial IntermediateField Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Part A.1: Computable Integer Polynomial Arithmetic and `cyclotomicIntPoly` -/

section IntPolyArith

/-- Trim trailing zero coefficients from an integer coefficient list. -/
def ipTrim (p : List ℤ) : List ℤ :=
  (p.reverse.dropWhile (· == 0)).reverse

/-- Addition of integer coefficient lists. -/
def ipAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: ipAdd p q

/-- Subtraction of integer coefficient lists. -/
def ipSub : List ℤ → List ℤ → List ℤ
  | [], q => q.map (- ·)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: ipSub p q

/-- Scalar multiplication of an integer coefficient list. -/
def ipScale (c : ℤ) (p : List ℤ) : List ℤ :=
  p.map (c * ·)

/-- Multiplication of integer coefficient lists. -/
def ipMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => ipAdd (ipScale a q) (0 :: ipMul p q)

/-- Subtract `q * X ^ shift * b` from `a` as integer coefficient lists. -/
def ipSubAt (a b : List ℤ) (shift : ℕ) (q : ℤ) : List ℤ :=
  (List.range (max a.length (b.length + shift))).map fun i =>
    a.getD i 0 - (if shift ≤ i then q * b.getD (i - shift) 0 else 0)

/-- Add `c * X ^ shift` to an integer coefficient list `q`. -/
def ipAddAt (q : List ℤ) (shift : ℕ) (c : ℤ) : List ℤ :=
  (List.range (max q.length (shift + 1))).map fun i =>
    q.getD i 0 + (if i = shift then c else 0)

/-- Fuelled Euclidean division by a trimmed monic integer polynomial `d` (`d.length ≥ 2`). -/
def ipMonicDivRemGo (d : List ℤ) : ℕ → List ℤ → List ℤ × List ℤ
  | 0, cur => ([], ipTrim cur)
  | fuel + 1, cur =>
    let c := ipTrim cur
    if c.length < d.length then ([], c)
    else
      let shift := c.length - d.length
      let lead := c.getLastD 0
      let next := ipTrim (ipSubAt c d shift lead)
      let (qRest, r) := ipMonicDivRemGo d fuel next
      (ipTrim (ipAddAt qRest shift lead), r)

/-- Exact quotient of `p` divided by a monic integer polynomial `d`. -/
def ipMonicDiv (p d : List ℤ) : List ℤ :=
  let d' := ipTrim d
  if d'.length ≤ 1 then ipTrim p
  else (ipMonicDivRemGo d' (p.length + 1) (ipTrim p)).1

/-- Compute `Φ_k(X)` given the table `[Φ_0, ..., Φ_{k-1}]`. -/
def cyclotomicStep (tbl : List (List ℤ)) (k : ℕ) : List ℤ :=
  if k = 0 then [1]
  else
    let xkSub1 : List ℤ := [-1] ++ List.replicate (k - 1) 0 ++ [1]
    let divs := (List.range k).filter (fun d => 0 < d && k % d == 0)
    let prod := divs.foldl (fun acc d => ipMul acc (tbl.getD d [1])) [1]
    ipMonicDiv xkSub1 prod

/-- Table `[Φ_0, ..., Φ_m]` of cyclotomic polynomial coefficient lists. -/
def cyclotomicTable (m : ℕ) : List (List ℤ) :=
  (List.range (m + 1)).foldl (fun tbl k => tbl ++ [cyclotomicStep tbl k]) []

/-- Computable coefficient list of `Polynomial.cyclotomic m ℤ`, constant term first. -/
def cyclotomicIntPoly (m : ℕ) : List ℤ :=
  (cyclotomicTable m).getD m [1]

#assert_computable ipTrim ipAdd ipSub ipScale ipMul ipSubAt ipAddAt ipMonicDivRemGo ipMonicDiv
  cyclotomicStep cyclotomicTable cyclotomicIntPoly

section IntPolyProofs

theorem intPoly_nil : intPoly [] = 0 := by
  ext k; simp [coeff_intPoly]

theorem intPoly_cons (a : ℤ) (p : List ℤ) :
    intPoly (a :: p) = C a + X * intPoly p := by
  ext k
  cases k with
  | zero => simp [coeff_intPoly]
  | succ k => rw [coeff_intPoly, coeff_add, coeff_C, coeff_X_mul]; simp [coeff_intPoly]

theorem intPoly_ipTrim (p : List ℤ) : intPoly (ipTrim p) = intPoly p := by
  have hrev : ∀ l : List ℤ, intPoly (l.dropWhile (· == 0)).reverse = intPoly l.reverse := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a == 0
      · have ha0 : a = 0 := beq_iff_eq.1 ha
        subst ha0
        rw [List.dropWhile_cons]
        simp only [ha, ↓reduceIte, ih, List.reverse_cons]
        ext k
        rw [coeff_intPoly, coeff_intPoly]
        by_cases hk : k < l.reverse.length
        · rw [List.getD_append _ _ _ _ hk]
        · rw [List.getD_append_right _ _ _ _ (by omega)]
          have hdef : l.reverse.getD k 0 = 0 := List.getD_eq_default _ _ (by omega)
          rw [hdef]
          rcases Nat.eq_or_lt_of_le (not_lt.1 hk) with heq | hgt
          · rw [← heq, Nat.sub_self]; simp
          · rw [List.getD_eq_default _ _ (by simp only [List.length_singleton]; omega)]
      · rw [List.dropWhile_cons]
        have haf : (a == 0) = false := Bool.eq_false_iff.2 ha
        rw [haf]
        rfl
  unfold ipTrim
  simpa using hrev p.reverse

theorem intPoly_ipAdd (p q : List ℤ) : intPoly (ipAdd p q) = intPoly p + intPoly q := by
  induction p generalizing q with
  | nil => simp [ipAdd, intPoly_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [ipAdd, intPoly_nil]
    | cons b q =>
      simp only [ipAdd, intPoly_cons, ih, map_add]
      ring

theorem intPoly_ipSub (p q : List ℤ) : intPoly (ipSub p q) = intPoly p - intPoly q := by
  induction p generalizing q with
  | nil =>
    simp only [ipSub, intPoly_nil, zero_sub]
    induction q with
    | nil => simp [intPoly_nil]
    | cons b q ihq =>
      simp only [List.map_cons, intPoly_cons, ihq, map_neg]
      ring
  | cons a p ih =>
    cases q with
    | nil => simp [ipSub, intPoly_nil]
    | cons b q =>
      simp only [ipSub, intPoly_cons, ih, map_sub]
      ring

theorem intPoly_ipScale (c : ℤ) (p : List ℤ) : intPoly (ipScale c p) = C c * intPoly p := by
  induction p with
  | nil => simp [ipScale, intPoly_nil]
  | cons a p ih =>
    simp only [ipScale, List.map_cons, intPoly_cons] at ih ⊢
    rw [ih, map_mul]
    ring

theorem intPoly_ipMul (p q : List ℤ) : intPoly (ipMul p q) = intPoly p * intPoly q := by
  induction p with
  | nil => simp [ipMul, intPoly_nil]
  | cons a p ih =>
    simp only [ipMul, intPoly_ipAdd, intPoly_ipScale, intPoly_cons, ih, C_0]
    ring

theorem intPoly_ipSubAt (a b : List ℤ) (shift : ℕ) (q : ℤ) :
    intPoly (ipSubAt a b shift q) = intPoly a - C q * X ^ shift * intPoly b := by
  ext k
  rw [coeff_intPoly, coeff_sub, coeff_intPoly, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  unfold ipSubAt
  by_cases hk : k < max a.length (b.length + shift)
  · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
    split_ifs with hs
    · simp [coeff_intPoly]
    · simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    have ha : a.getD k 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [ha]
    split_ifs with hs
    · have hb : (intPoly b).coeff (k - shift) = 0 := by
        rw [coeff_intPoly]
        exact List.getD_eq_default _ _ (by omega)
      simp [hb]
    · simp

theorem intPoly_ipAddAt (q : List ℤ) (shift : ℕ) (c : ℤ) :
    intPoly (ipAddAt q shift c) = intPoly q + C c * X ^ shift := by
  ext k
  rw [coeff_intPoly, coeff_add, coeff_intPoly, coeff_C_mul_X_pow]
  unfold ipAddAt
  by_cases hk : k < max q.length (shift + 1)
  · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    have hq : q.getD k 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [hq]
    by_cases hs : k = shift
    · omega
    · simp [hs]

theorem ipTrim_getLastD_ne_zero {p : List ℤ} (h : ipTrim p ≠ []) :
    (ipTrim p).getLastD 0 ≠ 0 := by
  have hrev : ∀ l : List ℤ, l.dropWhile (· == 0) ≠ [] →
      (l.dropWhile (· == 0)).headD 0 ≠ 0 := by
    intro l hl
    induction l with
    | nil => exact absurd rfl hl
    | cons a l ih =>
      by_cases ha : a == 0
      · rw [List.dropWhile_cons] at hl ⊢
        simp only [ha, ↓reduceIte] at hl ⊢
        exact ih hl
      · rw [List.dropWhile_cons]
        have haf : (a == 0) = false := Bool.eq_false_iff.2 ha
        rw [haf]
        simpa [beq_iff_eq] using ha
  have hne : p.reverse.dropWhile (· == 0) ≠ [] := by
    intro heq
    apply h
    simp [ipTrim, heq]
  have hhead := hrev p.reverse hne
  have hlast : (ipTrim p).getLastD 0 = (p.reverse.dropWhile (· == 0)).headD 0 := by
    unfold ipTrim
    rcases hp : (p.reverse.dropWhile (· == 0)) with _ | ⟨a, l⟩
    · exact absurd hp hne
    · simp
  rw [hlast]
  exact hhead

theorem length_ipTrim_le (p : List ℤ) : (ipTrim p).length ≤ p.length := by
  unfold ipTrim
  rw [List.length_reverse]
  conv_rhs => rw [← List.length_reverse (as := p)]
  exact List.IsSuffix.length_le (List.dropWhile_suffix _)

theorem length_ipTrim_le_of_forall_zero (l : List ℤ) (N : ℕ) (h : ∀ i, N ≤ i → l.getD i 0 = 0) :
    (ipTrim l).length ≤ N := by
  by_cases he : ipTrim l = []
  · simp [he]
  · have hne := ipTrim_getLastD_ne_zero he
    set k := (ipTrim l).length - 1
    have hk_ne : (ipTrim l).getD k 0 ≠ 0 := by
      rw [← getLastD_eq_getD]
      exact hne
    have hl_ne : l.getD k 0 ≠ 0 := by
      rw [← coeff_intPoly, ← intPoly_ipTrim, coeff_intPoly]
      exact hk_ne
    have hk_lt : k < N := by
      by_contra hge
      exact hl_ne (h k (not_lt.1 hge))
    have hpos : 0 < (ipTrim l).length := List.length_pos_iff.2 he
    omega

theorem natDegree_intPoly_le (p : List ℤ) : (intPoly p).natDegree ≤ p.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_intPoly]
  exact List.getD_eq_default _ _ (by omega)

theorem natDegree_intPoly_ipTrim {p : List ℤ} (hp : ipTrim p ≠ []) :
    (intPoly (ipTrim p)).natDegree = (ipTrim p).length - 1 ∧
    (intPoly (ipTrim p)).leadingCoeff = (ipTrim p).getLastD 0 := by
  set t := ipTrim p
  have hpos : 0 < t.length := List.length_pos_iff.2 hp
  have hne : (intPoly t).coeff (t.length - 1) ≠ 0 := by
    rw [coeff_intPoly, ← getLastD_eq_getD]
    exact ipTrim_getLastD_ne_zero hp
  have hle := natDegree_intPoly_le t
  have hge : t.length - 1 ≤ (intPoly t).natDegree := Polynomial.le_natDegree_of_ne_zero hne
  have hdeg : (intPoly t).natDegree = t.length - 1 := by omega
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, coeff_intPoly, ← getLastD_eq_getD]

theorem ipTrim_monic_spec {d : List ℤ} (hm : (intPoly d).Monic) :
    (ipTrim d).length = (intPoly d).natDegree + 1 ∧
    (ipTrim d).getLastD 0 = 1 ∧
    (ipTrim d) ≠ [] := by
  have hne0 : intPoly (ipTrim d) ≠ 0 := by rw [intPoly_ipTrim]; exact hm.ne_zero
  have hne : ipTrim d ≠ [] := by
    intro h
    rw [h, intPoly_nil] at hne0
    exact hne0 rfl
  obtain ⟨hdeg, hlead⟩ := natDegree_intPoly_ipTrim hne
  rw [intPoly_ipTrim] at hdeg hlead
  have hpos : 0 < (ipTrim d).length := List.length_pos_iff.2 hne
  refine ⟨by omega, ?_, hne⟩
  rw [← hlead]
  exact hm.leadingCoeff

theorem ipMonicDivRemGo_spec (d : List ℤ) (_hd_ne : d ≠ []) (hd_len : 2 ≤ d.length)
    (hd_lead : d.getLastD 0 = 1) :
    ∀ (fuel : ℕ) (cur : List ℤ), (ipTrim cur).length ≤ fuel →
      let (q, r) := ipMonicDivRemGo d fuel cur
      intPoly cur = intPoly q * intPoly d + intPoly r ∧ r.length < d.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur hle
    have h0 : ipTrim cur = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [ipMonicDivRemGo, h0, intPoly_nil, List.length_nil]
    refine ⟨?_, by omega⟩
    rw [← intPoly_ipTrim cur, h0, intPoly_nil]
    ring
  | succ fuel ih =>
    intro cur hle
    simp only [ipMonicDivRemGo]
    set c := ipTrim cur
    by_cases hlt : c.length < d.length
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, trivial⟩
      rw [← intPoly_ipTrim cur, show ipTrim cur = c from rfl, intPoly_nil]
      ring
    · simp only [hlt, ↓reduceIte]
      set shift := c.length - d.length
      set lead := c.getLastD 0
      set next := ipTrim (ipSubAt c d shift lead)
      have hnext_len : next.length ≤ c.length - 1 := by
        apply length_ipTrim_le_of_forall_zero
        intro i hi
        unfold ipSubAt
        by_cases hrange : i < max c.length (d.length + shift)
        · have hmax : max c.length (d.length + shift) = c.length := by omega
          have hi_lt : i < c.length := by omega
          have hi_eq : i = c.length - 1 := by omega
          rw [List.getD_eq_getElem _ _ (by simp [hrange]), List.getElem_map, List.getElem_range]
          have hs : shift ≤ i := by omega
          simp only [hs, ↓reduceIte]
          rw [show i - shift = d.length - 1 by omega, ← getLastD_eq_getD, hd_lead,
            hi_eq, ← getLastD_eq_getD]
          change lead - lead * 1 = 0
          ring
        · exact List.getD_eq_default _ _ (by simp; omega)
      have hc_pos : 0 < c.length := by omega
      have htrim_next : (ipTrim next).length ≤ next.length := length_ipTrim_le next
      have hrec := ih next (by omega)
      rcases hqr : ipMonicDivRemGo d fuel next with ⟨qRest, r⟩
      rw [hqr] at hrec
      dsimp only
      refine ⟨?_, hrec.2⟩
      rw [intPoly_ipTrim, intPoly_ipAddAt]
      have h1 : intPoly next = intPoly c - C lead * X ^ shift * intPoly d := by
        rw [intPoly_ipTrim, intPoly_ipSubAt]
      calc intPoly cur = intPoly c := (intPoly_ipTrim cur).symm
        _ = intPoly next + C lead * X ^ shift * intPoly d := by linear_combination -h1
        _ = (intPoly qRest * intPoly d + intPoly r) + C lead * X ^ shift * intPoly d := by rw [hrec.1]
        _ = (intPoly qRest + C lead * X ^ shift) * intPoly d + intPoly r := by ring

theorem intPoly_ipMonicDiv_of_dvd {p d Q : List ℤ} (hm : (intPoly d).Monic)
    (hdvd : intPoly p = intPoly Q * intPoly d) :
    intPoly (ipMonicDiv p d) = intPoly Q := by
  unfold ipMonicDiv
  obtain ⟨hd_deg, hd_lead, hd_ne⟩ := ipTrim_monic_spec hm
  by_cases hlen : (ipTrim d).length ≤ 1
  · simp only [hlen, ↓reduceIte, intPoly_ipTrim]
    have hdeg0 : (intPoly d).natDegree = 0 := by omega
    have hd1 : intPoly d = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm hdeg0
    rw [hd1, mul_one] at hdvd
    exact hdvd
  · simp only [hlen, ↓reduceIte]
    have hfuel : (ipTrim (ipTrim p)).length ≤ p.length + 1 :=
      (length_ipTrim_le _).trans ((length_ipTrim_le _).trans (Nat.le_succ _))
    have hspec := ipMonicDivRemGo_spec (ipTrim d) hd_ne (by omega) hd_lead (p.length + 1)
      (ipTrim p) hfuel
    rcases hqr : ipMonicDivRemGo (ipTrim d) (p.length + 1) (ipTrim p) with ⟨q, r⟩
    rw [hqr] at hspec
    dsimp only
    rw [intPoly_ipTrim, intPoly_ipTrim] at hspec
    have hspec1 : intPoly p = intPoly q * intPoly d + intPoly r := hspec.1
    have hspec2 : r.length < (ipTrim d).length := hspec.2
    have hr_deg : (intPoly r).natDegree ≤ r.length - 1 := natDegree_intPoly_le r
    have hdiff : (intPoly Q - intPoly q) * intPoly d = intPoly r := by
      linear_combination -hdvd + hspec1
    by_cases h0 : intPoly Q - intPoly q = 0
    · exact (sub_eq_zero.1 h0).symm
    · exfalso
      generalize intPoly Q - intPoly q = D at hdiff h0
      generalize intPoly d = pd at hm hd_deg hdiff
      generalize intPoly r = pr at hr_deg hdiff
      have hne_pd : pd ≠ 0 := hm.ne_zero
      have hdeg_mul : (D * pd).natDegree = D.natDegree + pd.natDegree :=
        Polynomial.natDegree_mul h0 hne_pd
      rw [hdiff] at hdeg_mul
      omega

theorem intPoly_xkSub1 (k : ℕ) (hk : 1 ≤ k) :
    intPoly ([-1] ++ List.replicate (k - 1) 0 ++ [1]) = X ^ k - 1 := by
  ext j
  rw [coeff_intPoly, coeff_sub, coeff_X_pow, coeff_one]
  set l := [-1] ++ List.replicate (k - 1) 0 ++ [1]
  have hlen : l.length = k + 1 := by simp [l]; omega
  by_cases hj : j < k + 1
  · rcases eq_or_ne j 0 with rfl | hj0
    · have : l.getD 0 0 = -1 := by simp [l]
      rw [this]
      have hk0 : (0 : ℕ) ≠ k := by omega
      simp [hk0]
    · by_cases hjk : j = k
      · subst hjk
        have : l.getD j 0 = 1 := by
          have hl : l = ([-1] ++ List.replicate (j - 1) 0) ++ [1] := rfl
          have hlen1 : ([-1] ++ List.replicate (j - 1) 0).length = j := by simp; omega
          rw [hl, List.getD_append_right _ _ _ _ (by omega), hlen1, Nat.sub_self]
          rfl
        rw [this]
        simp [hj0]
      · have hjl : j < ([-1] ++ List.replicate (k - 1) 0).length := by simp; omega
        have : l.getD j 0 = 0 := by
          have hl : l = ([-1] ++ List.replicate (k - 1) 0) ++ [1] := rfl
          rw [hl, List.getD_append _ _ _ _ hjl]
          have h1 : ([-1] : List ℤ).length ≤ j := by simp; omega
          rw [List.getD_append_right _ _ _ _ h1]
          simp [show j - 1 < k - 1 by omega]
        rw [this]
        simp [hj0, hjk]
  · rw [List.getD_eq_default _ _ (by omega)]
    have hjk : j ≠ k := by omega
    have hj0 : j ≠ 0 := by omega
    simp [hjk, hj0]

theorem intPoly_cyclotomicTable :
    ∀ (m k : ℕ), k ≤ m →
      (cyclotomicTable m).length = m + 1 ∧
      intPoly ((cyclotomicTable m).getD k [1]) = Polynomial.cyclotomic k ℤ := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [cyclotomicTable, cyclotomicStep, intPoly_cons, intPoly_nil]
  | succ m ih =>
    intro k hk
    have htbl : cyclotomicTable (m + 1) =
        cyclotomicTable m ++ [cyclotomicStep (cyclotomicTable m) (m + 1)] := by
      unfold cyclotomicTable
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen_m : (cyclotomicTable m).length = m + 1 := (ih 0 (Nat.zero_le m)).1
    have hlen_succ : (cyclotomicTable (m + 1)).length = m + 2 := by
      rw [htbl, List.length_append, hlen_m]; simp
    refine ⟨hlen_succ, ?_⟩
    rw [htbl]
    by_cases hkm : k ≤ m
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact (ih k hkm).2
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      rw [List.getD_append_right _ _ _ _ (by omega), show m + 1 - (cyclotomicTable m).length = 0 by omega]
      simp only [List.getD_cons_zero]
      unfold cyclotomicStep
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      set divs := (List.range (m + 1)).filter (fun d => 0 < d && (m + 1) % d == 0)
      set prod := divs.foldl (fun acc d => ipMul acc ((cyclotomicTable m).getD d [1])) [1]
      have hprod_eq : intPoly prod =
          (divs.map fun d => Polynomial.cyclotomic d ℤ).prod := by
        have hfold : ∀ (ds : List ℕ) (acc : List ℤ),
            (∀ d ∈ ds, d ≤ m) →
            intPoly (ds.foldl (fun a d => ipMul a ((cyclotomicTable m).getD d [1])) acc) =
              intPoly acc * (ds.map fun d => Polynomial.cyclotomic d ℤ).prod := by
          intro ds
          induction ds with
          | nil => intro acc _; simp
          | cons d ds ihds =>
            intro acc hds
            simp only [List.foldl_cons, List.map_cons, List.prod_cons]
            rw [ihds _ fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'), intPoly_ipMul,
              (ih d (hds d List.mem_cons_self)).2]
            ring
        rw [hfold divs [1] fun d hd => by
          simp only [divs, List.mem_filter, List.mem_range] at hd
          omega]
        simp [intPoly_cons, intPoly_nil]
      have hdivs_nodup : divs.Nodup := (List.nodup_range).filter _
      have hdivs_toFinset : divs.toFinset = (m + 1).divisors.erase (m + 1) := by
        ext d
        simp only [divs, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq, Finset.mem_erase, Nat.mem_divisors, Nat.dvd_iff_mod_eq_zero]
        constructor
        · rintro ⟨hd_lt, hd_pos, hd_mod⟩
          exact ⟨by omega, hd_mod, by omega⟩
        · rintro ⟨hd_ne, hd_dvd, _⟩
          have hd_dvd' : d ∣ m + 1 := Nat.dvd_of_mod_eq_zero hd_dvd
          have hd_le : d ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hd_dvd'
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd' (Nat.succ_pos m)
          exact ⟨by omega, hd_pos, hd_dvd⟩
      have hprod_fin : intPoly prod = ∏ d ∈ (m + 1).divisors.erase (m + 1), Polynomial.cyclotomic d ℤ := by
        rw [hprod_eq, ← List.prod_toFinset _ hdivs_nodup, hdivs_toFinset]
      have hmon_prod : (intPoly prod).Monic := by
        rw [hprod_fin]
        exact Polynomial.monic_prod_of_monic _ _ fun d _ => Polynomial.cyclotomic.monic d ℤ
      have hcyc_mul : Polynomial.cyclotomic (m + 1) ℤ * intPoly prod = X ^ (m + 1) - 1 := by
        rw [hprod_fin]
        have hmem : m + 1 ∈ (m + 1).divisors := Nat.mem_divisors_self _ (Nat.succ_ne_zero m)
        rw [Finset.mul_prod_erase (m + 1).divisors (fun d => Polynomial.cyclotomic d ℤ) hmem]
        exact Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos m) ℤ
      have hQ_exists : ∃ Q : List ℤ, intPoly Q = Polynomial.cyclotomic (m + 1) ℤ := by
        set P := Polynomial.cyclotomic (m + 1) ℤ
        refine ⟨(List.range (P.natDegree + 1)).map P.coeff, ?_⟩
        ext j
        rw [coeff_intPoly]
        by_cases hj : j < P.natDegree + 1
        · simp [hj]
        · rw [List.getD_eq_default _ _ (by simp; omega)]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      obtain ⟨Q, hQ⟩ := hQ_exists
      rw [← hQ]
      apply intPoly_ipMonicDiv_of_dvd hmon_prod
      rw [intPoly_xkSub1 (m + 1) (by omega), hQ, hcyc_mul]

theorem intPoly_cyclotomicIntPoly (m : ℕ) :
    intPoly (cyclotomicIntPoly m) = Polynomial.cyclotomic m ℤ :=
  (intPoly_cyclotomicTable m m le_rfl).2

theorem ipTrim_idem (p : List ℤ) : ipTrim (ipTrim p) = ipTrim p := by
  by_cases hp : ipTrim p = []
  · rw [hp]; rfl
  · have hne := ipTrim_getLastD_ne_zero hp
    unfold ipTrim
    set t := (p.reverse.dropWhile (· == 0)).reverse
    have hhead_ne : (t.reverse).headD 0 ≠ 0 := by
      rcases h : t.reverse with _ | ⟨a, l⟩
      · exfalso; apply hp
        have : t = [] := by rw [← List.reverse_reverse t, h]; rfl
        exact this
      · have htl : t = l.reverse ++ [a] := by
          rw [← List.reverse_reverse t, h, List.reverse_cons]
        have : t.getLastD 0 = a := by simp [htl]
        rw [← this]
        exact hne
    have hdrop : (t.reverse).dropWhile (· == 0) = t.reverse := by
      rcases h : t.reverse with _ | ⟨a, l⟩
      · rfl
      · rw [h] at hhead_ne
        have ha : (a == 0) = false := beq_false_of_ne hhead_ne
        rw [List.dropWhile_cons, ite_eq_right (fun h0 => by simp [ha] at h0)]
    rw [hdrop, List.reverse_reverse]

theorem ipMonicDivRemGo_trimmed (d : List ℤ) :
    ∀ (fuel : ℕ) (cur : List ℤ),
      ipTrim (ipMonicDivRemGo d fuel cur).1 = (ipMonicDivRemGo d fuel cur).1
  | 0, cur => by simp [ipMonicDivRemGo, ipTrim]
  | fuel + 1, cur => by
    simp only [ipMonicDivRemGo]
    split_ifs
    · simp [ipTrim]
    · simp only [ipTrim_idem]

theorem ipMonicDiv_trimmed (p d : List ℤ) : ipTrim (ipMonicDiv p d) = ipMonicDiv p d := by
  unfold ipMonicDiv
  dsimp only
  split_ifs
  · exact ipTrim_idem p
  · exact ipMonicDivRemGo_trimmed (ipTrim d) (p.length + 1) (ipTrim p)

theorem cyclotomicIntPoly_trimmed (m : ℕ) :
    ipTrim (cyclotomicIntPoly m) = cyclotomicIntPoly m := by
  by_cases hm : m = 0
  · subst hm
    simp [cyclotomicIntPoly, cyclotomicTable, cyclotomicStep, ipTrim]
  · have htbl : cyclotomicTable m =
        cyclotomicTable (m - 1) ++ [cyclotomicStep (cyclotomicTable (m - 1)) m] := by
      rcases m with _ | m
      · exact absurd rfl hm
      · unfold cyclotomicTable
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
    have hlen : (cyclotomicTable (m - 1)).length = m := by
      have h := (intPoly_cyclotomicTable (m - 1) 0 (Nat.zero_le _)).1
      omega
    have heq : cyclotomicIntPoly m = cyclotomicStep (cyclotomicTable (m - 1)) m := by
      unfold cyclotomicIntPoly
      rw [htbl, List.getD_append_right _ _ _ _ (by omega), show m - (cyclotomicTable (m - 1)).length = 0 by omega]
      rfl
    rw [heq]
    unfold cyclotomicStep
    rw [ite_eq_right (fun h => absurd h hm)]
    exact ipMonicDiv_trimmed _ _

theorem cyclotomicIntPoly_spec (m : ℕ) :
    (cyclotomicIntPoly m).length = Nat.totient m + 1 ∧
    (cyclotomicIntPoly m).getLastD 0 = 1 := by
  have hm : (intPoly (cyclotomicIntPoly m)).Monic := by
    rw [intPoly_cyclotomicIntPoly]
    exact Polynomial.cyclotomic.monic m ℤ
  have hspec := ipTrim_monic_spec hm
  rw [cyclotomicIntPoly_trimmed, intPoly_cyclotomicIntPoly, Polynomial.natDegree_cyclotomic] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

private theorem l1Norm_prod_linear_le {α : Type*} (l : List α) (z : α → ℂ)
    (hz : ∀ a ∈ l, ‖z a‖ ≤ 1) :
    ∀ k : ℕ, ‖((l.map fun a => X - C (z a)).prod : ℂ[X]).coeff k‖ ≤ 2 ^ l.length := by
  suffices hsum : ∀ (l : List α), (∀ a ∈ l, ‖z a‖ ≤ 1) →
      ∀ N : ℕ, (∑ k ∈ Finset.range N, ‖((l.map fun a => X - C (z a)).prod : ℂ[X]).coeff k‖) ≤
        2 ^ l.length by
    intro k
    have hk : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
    exact (Finset.single_le_sum (fun j _ => norm_nonneg _) hk).trans (hsum l hz (k + 1))
  intro l
  induction l with
  | nil =>
    intro _ N
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    rcases N with _ | N
    · simp
    · rw [Finset.sum_range_succ']
      simp [coeff_one]
  | cons a l ih =>
    intro hl N
    have ha : ‖z a‖ ≤ 1 := hl a List.mem_cons_self
    have hl' : ∀ b ∈ l, ‖z b‖ ≤ 1 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    set P : ℂ[X] := (l.map fun b => X - C (z b)).prod
    have hprod : ((a :: l).map fun b => X - C (z b)).prod = P * (X - C (z a)) := by
      simp [P, mul_comm]
    rw [hprod, List.length_cons, pow_succ]
    have hcoeff : ∀ k : ℕ, ‖(P * (X - C (z a))).coeff k‖ ≤
        (if k = 0 then 0 else ‖P.coeff (k - 1)‖) + ‖P.coeff k‖ := by
      intro k
      rw [mul_sub, coeff_sub, coeff_mul_C]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · cases k with
        | zero => simp
        | succ k => simp [coeff_mul_X]
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) ha
    calc (∑ k ∈ Finset.range N, ‖(P * (X - C (z a))).coeff k‖)
        ≤ ∑ k ∈ Finset.range N, ((if k = 0 then 0 else ‖P.coeff (k - 1)‖) + ‖P.coeff k‖) :=
          Finset.sum_le_sum fun k _ => hcoeff k
      _ = (∑ k ∈ Finset.range N, if k = 0 then (0 : ℝ) else ‖P.coeff (k - 1)‖) +
            ∑ k ∈ Finset.range N, ‖P.coeff k‖ := Finset.sum_add_distrib
      _ ≤ 2 ^ l.length + 2 ^ l.length := by
          refine add_le_add ?_ (ih hl' N)
          rcases N with _ | N
          · simp
          · rw [Finset.sum_range_succ']
            simp only [↓reduceIte, Nat.add_sub_cancel, add_zero]
            have : (∑ k ∈ Finset.range N, if k + 1 = 0 then (0 : ℝ) else ‖P.coeff k‖) =
                ∑ k ∈ Finset.range N, ‖P.coeff k‖ :=
              Finset.sum_congr rfl fun k _ => by simp
            rw [this]
            exact ih hl' N
      _ = 2 ^ l.length * 2 := by ring

theorem bitLen_coeff_cyclotomicIntPoly_le (m j : ℕ) :
    bitLen ((cyclotomicIntPoly m).getD j 0) ≤ m + 2 := by
  by_cases hm : m = 0
  · subst hm
    have hc : (cyclotomicIntPoly 0).getD j 0 = if j = 0 then 1 else 0 := by
      rw [← coeff_intPoly, intPoly_cyclotomicIntPoly, Polynomial.cyclotomic_zero, coeff_one]
    rw [hc]
    split_ifs <;> simp [bitLen]
  · have hcyc : map (Int.castRingHom ℂ) (Polynomial.cyclotomic m ℤ) =
        ∏ z ∈ primitiveRoots m ℂ, (X - C z) := by
      rw [(Polynomial.int_cyclotomic_spec m).1, Polynomial.cyclotomic']
    set L := (primitiveRoots m ℂ).toList
    have hprod_list : ∏ z ∈ primitiveRoots m ℂ, (X - C z) =
        (L.map fun z => X - C z).prod := by
      have hfs : L.toFinset = primitiveRoots m ℂ := Finset.toList_toFinset _
      rw [← hfs, List.prod_toFinset _ (Finset.nodup_toList _)]
    have hz1 : ∀ z ∈ L, ‖z‖ ≤ 1 := by
      intro z hz
      rw [Finset.mem_toList, mem_primitiveRoots (Nat.pos_of_ne_zero hm)] at hz
      exact (hz.norm'_eq_one hm).le
    have hcoeff_norm : ∀ k, ‖((L.map fun z => X - C z).prod : ℂ[X]).coeff k‖ ≤ 2 ^ L.length :=
      l1Norm_prod_linear_le L id hz1
    have hLlen : L.length = Nat.totient m := by
      have hcard : (primitiveRoots m ℂ).card = Nat.totient m :=
        IsPrimitiveRoot.card_primitiveRoots (Complex.isPrimitiveRoot_exp m hm)
      simpa [L] using hcard
    have hle_tot : (Nat.totient m : ℕ) ≤ m := Nat.totient_le m
    have hint_abs : |((cyclotomicIntPoly m).getD j 0)| ≤ (2 : ℤ) ^ m := by
      have h1 : (((cyclotomicIntPoly m).getD j 0 : ℤ) : ℂ) =
          (map (Int.castRingHom ℂ) (Polynomial.cyclotomic m ℤ)).coeff j := by
        rw [← intPoly_cyclotomicIntPoly, coeff_map, coeff_intPoly]
        rfl
      have hnorm : (|((cyclotomicIntPoly m).getD j 0)| : ℝ) ≤ (2 : ℝ) ^ m := by
        have ha : (|((cyclotomicIntPoly m).getD j 0)| : ℝ) =
            ‖(((cyclotomicIntPoly m).getD j 0 : ℤ) : ℂ)‖ := by
          rw [Complex.norm_intCast]
        rw [ha, h1, hcyc, hprod_list]
        exact (hcoeff_norm j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact_mod_cast hnorm
    have habs_nat : ((cyclotomicIntPoly m).getD j 0).natAbs ≤ 2 ^ m := by
      have hcast : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by push_cast; rfl
      have hle : (((cyclotomicIntPoly m).getD j 0).natAbs : ℤ) ≤ ((2 ^ m : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs, hcast]
        exact hint_abs
      exact_mod_cast hle
    unfold bitLen
    have hsz : Nat.size ((cyclotomicIntPoly m).getD j 0).natAbs ≤ Nat.size (2 ^ m) :=
      Nat.size_le_size habs_nat
    have hsz2 : Nat.size (2 ^ m) = m + 1 := Nat.size_pow
    omega

end IntPolyProofs

end IntPolyArith

/-! ### Part A.2: Ring-SLP Multiplication over `ℤ[T] / (Φ_m(T))` -/

section CycSLPRing

/-- State of a shared-DAG straight-line program builder over `n` variables. -/
structure SLPState (n : ℕ) : Type where
  gates : List (SLPGate n)
  deriving DecidableEq, Repr

/-- Emit a single gate, returning its index and the updated state. -/
def emitGate {n : ℕ} (g : SLPGate n) (st : SLPState n) : ℕ × SLPState n :=
  (st.gates.length, ⟨st.gates ++ [g]⟩)

/-- Emit a constant gate. -/
def emitConst {n : ℕ} (c : ℤ) (st : SLPState n) : ℕ × SLPState n :=
  emitGate (.const c) st

/-- Emit a variable gate. -/
def emitVar {n : ℕ} (i : Fin n) (st : SLPState n) : ℕ × SLPState n :=
  emitGate (.var i) st

/-- Emit an addition gate. -/
def emitAdd {n : ℕ} (j k : ℕ) (st : SLPState n) : ℕ × SLPState n :=
  emitGate (.add j k) st

/-- Emit a subtraction gate. -/
def emitSub {n : ℕ} (j k : ℕ) (st : SLPState n) : ℕ × SLPState n :=
  emitGate (.sub j k) st

/-- Emit a multiplication gate. -/
def emitMul {n : ℕ} (j k : ℕ) (st : SLPState n) : ℕ × SLPState n :=
  emitGate (.mul j k) st

/-- Emit the sum of gate indices `idxs`. -/
def emitSum {n : ℕ} (idxs : List ℕ) (st : SLPState n) : ℕ × SLPState n :=
  match idxs with
  | [] => emitConst 0 st
  | i :: rest =>
    rest.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2) (i, st)

/-- Extract the standalone `SLP n` computing gate `idx` (`idx < st.gates.length`). -/
def extractSLP {n : ℕ} (idx : ℕ) (st : SLPState n) : SLP n :=
  ⟨st.gates.take (idx + 1)⟩

/-- One reduction step modulo a monic degree-`r` polynomial `φ` (`φ[r] = 1`):
reduces a length-`d + 1` tuple `cur` (`d ≥ r`) to length `d`. -/
def reduceModStep {n : ℕ} (φ : List ℤ) (r : ℕ) (cur : List ℕ) (st : SLPState n) :
    List ℕ × SLPState n :=
  if cur.length ≤ r then (cur, st)
  else
    let top := cur.getLastD 0
    let rest := cur.dropLast
    let shift := rest.length - r
    (List.range rest.length).foldl
      (fun (acc : List ℕ × SLPState n) idx =>
        if idx < shift then
          (acc.1 ++ [rest.getD idx 0], acc.2)
        else
          let (c, s1) := emitConst (φ.getD (idx - shift) 0) acc.2
          let (p, s2) := emitMul c top s1
          let (d, s3) := emitSub (rest.getD idx 0) p s2
          (acc.1 ++ [d], s3))
      ([], st)

/-- Fuelled reduction of a polynomial gate-index list modulo `φ` down to length `≤ r`. -/
def reduceModPoly {n : ℕ} (φ : List ℤ) (r : ℕ) : ℕ → List ℕ → SLPState n → List ℕ × SLPState n
  | 0, cur, st => (cur, st)
  | fuel + 1, cur, st =>
    if cur.length ≤ r then (cur, st)
    else
      let (cur', st') := reduceModStep φ r cur st
      reduceModPoly φ r fuel cur' st'

/-- Multiply two length-`r` tuples of gate indices modulo `Φ_m(T)` (`φ`) using `O(r^2)` gates. -/
def cycSLPMul {n : ℕ} (r : ℕ) (φ : List ℤ) (a b : List ℕ) (st : SLPState n) :
    List ℕ × SLPState n :=
  if r = 0 then ([], st)
  else
    let (z, st0) := emitConst 0 st
    let (conv, st1) := (List.range (2 * r - 1)).foldl
      (fun (acc : List ℕ × SLPState n) k =>
        let (terms, sTerms) := (List.range r).foldl
          (fun (tAcc : List ℕ × SLPState n) i =>
            if i ≤ k ∧ k - i < r then
              let (p, s') := emitMul (a.getD i z) (b.getD (k - i) z) tAcc.2
              (tAcc.1 ++ [p], s')
            else tAcc)
          ([], acc.2)
        let (sumIdx, sSum) := emitSum terms sTerms
        (acc.1 ++ [sumIdx], sSum))
      ([], st0)
    reduceModPoly φ r (r - 1) conv st1

/-- Multiply a list of length-`r` tuples of gate indices modulo `Φ_m(T)` (`φ`). -/
def cycSLPProd {n : ℕ} (r : ℕ) (φ : List ℤ) (factors : List (List ℕ)) (st : SLPState n) :
    List ℕ × SLPState n :=
  if r = 0 then ([], st)
  else
    let (c1, s1) := emitConst 1 st
    let (c0, s2) := emitConst 0 s1
    let one := c1 :: List.replicate (r - 1) c0
    factors.foldl (fun (acc : List ℕ × SLPState n) f => cycSLPMul r φ acc.1 f acc.2) (one, s2)

#assert_computable emitGate emitConst emitVar emitAdd emitSub emitMul emitSum extractSLP
  reduceModStep reduceModPoly cycSLPMul cycSLPProd

section CycSLPSemantics

/-- Gate `idx` is in bounds and evaluates to `v` at `x : Fin n → R`. -/
def GateVal {n : ℕ} {R : Type*} [CommRing R] (st : SLPState n) (x : Fin n → R)
    (idx : ℕ) (v : R) : Prop :=
  idx < st.gates.length ∧ (slpScan (fun vs g => g.eval x vs) st.gates []).getD idx 0 = v

/-- Every gate in `st.gates` has `constBits ≤ B` and degree bound `≤ D`. -/
def StateBounds {n : ℕ} (st : SLPState n) (B D : ℕ) : Prop :=
  (∀ g ∈ st.gates, g.constBits ≤ B) ∧
  (∀ d ∈ slpScan (fun es g => g.deg es) st.gates [], d ≤ D)

theorem slpScan_append_eq {n : ℕ} {α : Type*} (step : List α → SLPGate n → α)
    (gs hs : List (SLPGate n)) (acc : List α) :
    slpScan step (gs ++ hs) acc = slpScan step hs (slpScan step gs acc) := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih => simp [slpScan_cons, ih]

theorem gateVal_mono {n : ℕ} {R : Type*} [CommRing R] {st₁ st₂ : SLPState n}
    (hpre : st₁.gates <+: st₂.gates) {x : Fin n → R} {idx : ℕ} {v : R}
    (hg : GateVal st₁ x idx v) : GateVal st₂ x idx v := by
  obtain ⟨hs, hst⟩ := hpre
  unfold GateVal
  rw [← hst]
  refine ⟨by rw [List.length_append]; have := hg.1; omega, ?_⟩
  rw [slpScan_append_eq]
  have hpre2 := prefix_slpScan (fun vs g => g.eval x vs) hs (slpScan (fun vs g => g.eval x vs) st₁.gates [])
  obtain ⟨tail, htail⟩ := hpre2
  rw [← htail, List.getD_append _ _ _ _ (by
    rw [length_slpScan, List.length_nil, zero_add]; exact hg.1)]
  exact hg.2

theorem gateVal_emitGate {n : ℕ} {R : Type*} [CommRing R] (g : SLPGate n) (st : SLPState n)
    (x : Fin n → R) :
    let (idx, st') := emitGate g st
    st.gates <+: st'.gates ∧
    GateVal st' x idx (g.eval x (slpScan (fun vs g => g.eval x vs) st.gates [])) := by
  dsimp only [emitGate]
  refine ⟨List.prefix_append _ _, by simp, ?_⟩
  rw [slpScan_append_eq, slpScan_cons, slpScan_nil, getD_snoc]
  rw [length_slpScan, List.length_nil, zero_add]
  simp

theorem gateVal_emitConst {n : ℕ} {R : Type*} [CommRing R] (c : ℤ) (st : SLPState n)
    (x : Fin n → R) :
    st.gates <+: (emitConst c st).2.gates ∧ GateVal (emitConst c st).2 x (emitConst c st).1 (c : R) :=
  gateVal_emitGate (.const c) st x

theorem gateVal_emitVar {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (st : SLPState n)
    (x : Fin n → R) :
    st.gates <+: (emitVar i st).2.gates ∧ GateVal (emitVar i st).2 x (emitVar i st).1 (x i) :=
  gateVal_emitGate (.var i) st x

theorem gateVal_emitAdd {n : ℕ} {R : Type*} [CommRing R] {st : SLPState n} {x : Fin n → R}
    {j k : ℕ} {vj vk : R} (hj : GateVal st x j vj) (hk : GateVal st x k vk) :
    st.gates <+: (emitAdd j k st).2.gates ∧
    GateVal (emitAdd j k st).2 x (emitAdd j k st).1 (vj + vk) := by
  have h := gateVal_emitGate (.add j k) st x
  dsimp only at h
  rw [emitAdd]
  refine ⟨h.1, h.2.1, ?_⟩
  rw [← hj.2, ← hk.2]
  exact h.2.2

theorem gateVal_emitSub {n : ℕ} {R : Type*} [CommRing R] {st : SLPState n} {x : Fin n → R}
    {j k : ℕ} {vj vk : R} (hj : GateVal st x j vj) (hk : GateVal st x k vk) :
    st.gates <+: (emitSub j k st).2.gates ∧
    GateVal (emitSub j k st).2 x (emitSub j k st).1 (vj - vk) := by
  have h := gateVal_emitGate (.sub j k) st x
  dsimp only at h
  rw [emitSub]
  refine ⟨h.1, h.2.1, ?_⟩
  rw [← hj.2, ← hk.2]
  exact h.2.2

theorem gateVal_emitMul {n : ℕ} {R : Type*} [CommRing R] {st : SLPState n} {x : Fin n → R}
    {j k : ℕ} {vj vk : R} (hj : GateVal st x j vj) (hk : GateVal st x k vk) :
    st.gates <+: (emitMul j k st).2.gates ∧
    GateVal (emitMul j k st).2 x (emitMul j k st).1 (vj * vk) := by
  have h := gateVal_emitGate (.mul j k) st x
  dsimp only at h
  rw [emitMul]
  refine ⟨h.1, h.2.1, ?_⟩
  rw [← hj.2, ← hk.2]
  exact h.2.2

theorem gateVal_emitSum {n : ℕ} {R : Type*} [CommRing R] {x : Fin n → R} :
    ∀ (idxs : List ℕ) (vals : List R) (st : SLPState n),
      idxs.length = vals.length →
      (∀ k, k < idxs.length → GateVal st x (idxs.getD k 0) (vals.getD k 0)) →
      st.gates <+: (emitSum idxs st).2.gates ∧
      GateVal (emitSum idxs st).2 x (emitSum idxs st).1 vals.sum
  | [], [], st, _, _ => by
    simpa [emitSum] using gateVal_emitConst 0 st x
  | i :: is, v :: vs, st, hlen, hg => by
    simp only [List.length_cons] at hlen
    have hi0 : GateVal st x i v := hg 0 (by simp)
    have hfold : ∀ (js : List ℕ) (ws : List R) (accIdx : ℕ) (accVal : R) (s : SLPState n),
        js.length = ws.length →
        GateVal s x accIdx accVal →
        (∀ k, k < js.length → GateVal s x (js.getD k 0) (ws.getD k 0)) →
        let res := js.foldl (fun (a : ℕ × SLPState n) idx => emitAdd a.1 idx a.2) (accIdx, s)
        s.gates <+: res.2.gates ∧ GateVal res.2 x res.1 (accVal + ws.sum) := by
      intro js
      induction js with
      | nil =>
        intro ws accIdx accVal s hjl hacc _
        cases ws with
        | nil => exact ⟨List.prefix_refl _, by simpa using hacc⟩
        | cons _ _ => simp at hjl
      | cons j js ihjs =>
        intro ws accIdx accVal s hjl hacc hjs
        cases ws with
        | nil => simp at hjl
        | cons w ws =>
          simp only [List.length_cons] at hjl
          have hj0 : GateVal s x j w := hjs 0 (by simp)
          have hadd := gateVal_emitAdd hacc hj0
          have hrec := ihjs ws (emitAdd accIdx j s).1 (accVal + w) (emitAdd accIdx j s).2
            (by omega) hadd.2 (fun k hk => gateVal_mono hadd.1 (hjs (k + 1) (by simp; omega)))
          refine ⟨hadd.1.trans hrec.1, ?_⟩
          simpa [List.foldl_cons, List.sum_cons, add_assoc] using hrec.2
    have hres := hfold is vs i v st (by omega) hi0 fun k hk => hg (k + 1) (by simp; omega)
    simpa [emitSum, List.sum_cons] using hres

theorem eval_extractSLP {n : ℕ} {R : Type*} [CommRing R] {st : SLPState n} {x : Fin n → R}
    {idx : ℕ} {v : R} (hg : GateVal st x idx v) :
    (extractSLP idx st).eval x = v := by
  unfold extractSLP SLP.eval SLP.values
  have htake : st.gates = st.gates.take (idx + 1) ++ st.gates.drop (idx + 1) :=
    (List.take_append_drop (idx + 1) st.gates).symm
  have hidx_le : idx + 1 ≤ st.gates.length := hg.1
  have hlen : (st.gates.take (idx + 1)).length = idx + 1 := by
    rw [List.length_take]; exact Nat.min_eq_left hidx_le
  have hscan_len : (slpScan (fun vs g => g.eval x vs) (st.gates.take (idx + 1)) []).length = idx + 1 := by
    rw [length_slpScan, List.length_nil, zero_add, hlen]
  have hpre : slpScan (fun vs g => g.eval x vs) (st.gates.take (idx + 1)) [] <+:
      slpScan (fun vs g => g.eval x vs) st.gates [] := by
    conv_rhs => rw [htake, slpScan_append_eq]
    exact prefix_slpScan _ _ _
  rw [getLastD_eq_getD, hscan_len, Nat.add_sub_cancel]
  obtain ⟨tail, htail⟩ := hpre
  have hget : (slpScan (fun vs g => g.eval x vs) st.gates []).getD idx 0 =
      (slpScan (fun vs g => g.eval x vs) (st.gates.take (idx + 1)) []).getD idx 0 := by
    rw [← htail, List.getD_append _ _ _ _ (by omega)]
  rw [← hget]
  exact hg.2

/-- Degree bound of gate `idx` in `st.gates`. -/
def degAt {n : ℕ} (st : SLPState n) (idx : ℕ) : ℕ :=
  (slpScan (fun es g => g.deg es) st.gates []).getD idx 0

theorem degAt_mono {n : ℕ} {st₁ st₂ : SLPState n} (hpre : st₁.gates <+: st₂.gates)
    {idx : ℕ} (hidx : idx < st₁.gates.length) : degAt st₂ idx = degAt st₁ idx := by
  obtain ⟨hs, hst⟩ := hpre
  unfold degAt
  rw [← hst, slpScan_append_eq]
  obtain ⟨tail, htail⟩ := prefix_slpScan (fun es g => g.deg es) hs
    (slpScan (fun es g => g.deg es) st₁.gates [])
  rw [← htail, List.getD_append _ _ _ _ (by
    rw [length_slpScan, List.length_nil, zero_add]; exact hidx)]

theorem degAt_le_of_stateBounds {n : ℕ} {st : SLPState n} {B D : ℕ} (hb : StateBounds st B D)
    (i : ℕ) : degAt st i ≤ D := by
  unfold degAt
  by_cases hi : i < (slpScan (fun es g => g.deg es) st.gates []).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hb.2 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le D

theorem stateBounds_emitGate {n : ℕ} {st : SLPState n} {g : SLPGate n} {B D D' : ℕ}
    (hb : StateBounds st B D) (hB : g.constBits ≤ B)
    (hD : g.deg (slpScan (fun es g => g.deg es) st.gates []) ≤ D')
    (hDD' : D ≤ D') : StateBounds (emitGate g st).2 B D' := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    simp only [emitGate, List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hg' | rfl
    · exact hb.1 g' hg'
    · exact hB
  · intro d hd
    simp only [emitGate] at hd
    rw [slpScan_append_eq, slpScan_cons, slpScan_nil, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact (hb.2 d hd).trans hDD'
    · exact hD

theorem degAt_emitGate {n : ℕ} (g : SLPGate n) (st : SLPState n) :
    degAt (emitGate g st).2 (emitGate g st).1 = g.deg (slpScan (fun es g => g.deg es) st.gates []) := by
  unfold degAt emitGate
  dsimp only
  rw [slpScan_append_eq, slpScan_cons, slpScan_nil, getD_snoc, length_slpScan, List.length_nil,
    zero_add]
  simp

theorem stateBounds_emitConst {n : ℕ} {st : SLPState n} {c : ℤ} {B D : ℕ}
    (hb : StateBounds st B D) (hc : bitLen c ≤ B) (hD : 1 ≤ D) :
    StateBounds (emitConst c st).2 B D ∧ degAt (emitConst c st).2 (emitConst c st).1 = 1 :=
  ⟨stateBounds_emitGate hb hc (by simp [SLPGate.deg]; exact hD) le_rfl,
   by rw [emitConst]; simpa [SLPGate.deg] using degAt_emitGate (.const c) st⟩

theorem stateBounds_emitVar {n : ℕ} {st : SLPState n} {i : Fin n} {B D : ℕ}
    (hb : StateBounds st B D) (hD : 1 ≤ D) :
    StateBounds (emitVar i st).2 B D ∧ degAt (emitVar i st).2 (emitVar i st).1 = 1 :=
  ⟨stateBounds_emitGate hb (by simp [SLPGate.constBits]) (by simp [SLPGate.deg]; exact hD) le_rfl,
   by rw [emitVar]; simpa [SLPGate.deg] using degAt_emitGate (.var i) st⟩

theorem stateBounds_emitAdd_deg {n : ℕ} {st : SLPState n} {j k B D Dj Dk : ℕ}
    (hb : StateBounds st B D) (hj : degAt st j ≤ Dj) (hk : degAt st k ≤ Dk) :
    StateBounds (emitAdd j k st).2 B (max D (max Dj Dk + 1)) ∧
    degAt (emitAdd j k st).2 (emitAdd j k st).1 ≤ max Dj Dk + 1 := by
  have hdeg : (SLPGate.add j k : SLPGate n).deg (slpScan (fun es g => g.deg es) st.gates []) ≤
      max Dj Dk + 1 := by
    change max (degAt st j) (degAt st k) + 1 ≤ max Dj Dk + 1
    omega
  refine ⟨stateBounds_emitGate hb (by simp [SLPGate.constBits]) (hdeg.trans (le_max_right _ _))
    (le_max_left _ _), ?_⟩
  rw [emitAdd, degAt_emitGate]
  exact hdeg

theorem stateBounds_emitSub_deg {n : ℕ} {st : SLPState n} {j k B D Dj Dk : ℕ}
    (hb : StateBounds st B D) (hj : degAt st j ≤ Dj) (hk : degAt st k ≤ Dk) :
    StateBounds (emitSub j k st).2 B (max D (max Dj Dk + 1)) ∧
    degAt (emitSub j k st).2 (emitSub j k st).1 ≤ max Dj Dk + 1 := by
  have hdeg : (SLPGate.sub j k : SLPGate n).deg (slpScan (fun es g => g.deg es) st.gates []) ≤
      max Dj Dk + 1 := by
    change max (degAt st j) (degAt st k) + 1 ≤ max Dj Dk + 1
    omega
  refine ⟨stateBounds_emitGate hb (by simp [SLPGate.constBits]) (hdeg.trans (le_max_right _ _))
    (le_max_left _ _), ?_⟩
  rw [emitSub, degAt_emitGate]
  exact hdeg

theorem stateBounds_emitMul_deg {n : ℕ} {st : SLPState n} {j k B D Dj Dk : ℕ}
    (hb : StateBounds st B D) (hj : degAt st j ≤ Dj) (hk : degAt st k ≤ Dk) :
    StateBounds (emitMul j k st).2 B (max D (Dj + Dk)) ∧
    degAt (emitMul j k st).2 (emitMul j k st).1 ≤ Dj + Dk := by
  have hdeg : (SLPGate.mul j k : SLPGate n).deg (slpScan (fun es g => g.deg es) st.gates []) ≤
      Dj + Dk := by
    change degAt st j + degAt st k ≤ Dj + Dk
    omega
  refine ⟨stateBounds_emitGate hb (by simp [SLPGate.constBits]) (hdeg.trans (le_max_right _ _))
    (le_max_left _ _), ?_⟩
  rw [emitMul, degAt_emitGate]
  exact hdeg

theorem stateBounds_mono {n : ℕ} {st : SLPState n} {B₁ B₂ D₁ D₂ : ℕ}
    (hb : StateBounds st B₁ D₁) (hB : B₁ ≤ B₂) (hD : D₁ ≤ D₂) : StateBounds st B₂ D₂ :=
  ⟨fun g hg => (hb.1 g hg).trans hB, fun d hd => (hb.2 d hd).trans hD⟩

theorem extractSLP_bounds {n : ℕ} {st : SLPState n} {B D : ℕ} (hb : StateBounds st B D)
    (idx : ℕ) :
    (extractSLP idx st).gates.length ≤ st.gates.length ∧
    (extractSLP idx st).size ≤ st.gates.length * (B + 1) ∧
    (extractSLP idx st).deg ≤ D := by
  have htake : (extractSLP idx st).gates.length ≤ st.gates.length := by
    simp [extractSLP, List.length_take]
  have hbits : ((extractSLP idx st).gates.map SLPGate.constBits).sum ≤
      (extractSLP idx st).gates.length * B := by
    refine (List.sum_le_length_nsmul _ B ?_).trans ?_
    · intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact hb.1 g (List.mem_of_mem_take hg)
    · simp [smul_eq_mul]
  have hsz : (extractSLP idx st).size ≤ st.gates.length * (B + 1) := by
    unfold SLP.size
    calc (extractSLP idx st).gates.length + ((extractSLP idx st).gates.map SLPGate.constBits).sum
        ≤ (extractSLP idx st).gates.length + (extractSLP idx st).gates.length * B := by omega
      _ = (extractSLP idx st).gates.length * (B + 1) := by ring
      _ ≤ st.gates.length * (B + 1) := Nat.mul_le_mul_right _ htake
  have hdeg : (extractSLP idx st).deg ≤ D := by
    unfold SLP.deg SLP.degs extractSLP
    apply foldr_max_le
    intro d hd
    have hpre : slpScan (fun es g => g.deg es) (st.gates.take (idx + 1)) [] <+:
        slpScan (fun es g => g.deg es) st.gates [] := by
      conv_rhs => rw [← List.take_append_drop (idx + 1) st.gates, slpScan_append_eq]
      exact prefix_slpScan _ _ _
    exact hb.2 d (hpre.subset hd)
  exact ⟨htake, hsz, hdeg⟩

end CycSLPSemantics

section CycSLPMulProofs

theorem reduceModStep_spec {n : ℕ} {R : Type*} [CommRing R] {x : Fin n → R}
    (φ : List ℤ) (r : ℕ) (hr : 1 ≤ r) (ζ : R)
    (hζ : ζ ^ r + ∑ j ∈ Finset.range r, (φ.getD j 0 : R) * ζ ^ j = 0)
    (cur : List ℕ) (vals : List R) (st : SLPState n)
    (hlen : cur.length = vals.length) (hcur : r < cur.length)
    (hg : ∀ k, k < cur.length → GateVal st x (cur.getD k 0) (vals.getD k 0)) :
    let (cur', st') := reduceModStep φ r cur st
    st.gates <+: st'.gates ∧
    cur'.length = cur.length - 1 ∧
    st'.gates.length ≤ st.gates.length + 3 * r ∧
    (∃ vals' : List R, cur'.length = vals'.length ∧
      (∀ k, k < cur'.length → GateVal st' x (cur'.getD k 0) (vals'.getD k 0)) ∧
      ∑ k ∈ Finset.range vals'.length, vals'.getD k 0 * ζ ^ k =
        ∑ k ∈ Finset.range vals.length, vals.getD k 0 * ζ ^ k) := by
  have hnot : ¬ cur.length ≤ r := by omega
  simp only [reduceModStep, hnot, ↓reduceIte]
  set top := cur.getLastD 0
  set rest := cur.dropLast
  set shift := rest.length - r
  have hrest_len : rest.length = cur.length - 1 := List.length_dropLast
  have htop_val : GateVal st x top (vals.getD (cur.length - 1) 0) := by
    have h1 := hg (cur.length - 1) (by omega)
    have htop : top = cur.getD (cur.length - 1) 0 := getLastD_eq_getD cur 0
    rw [htop]
    exact h1
  have hrest_val : ∀ idx, idx < rest.length → GateVal st x (rest.getD idx 0) (vals.getD idx 0) := by
    intro idx hidx
    have hget : rest.getD idx 0 = cur.getD idx 0 := by
      rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast]
    rw [hget]
    exact hg idx (by omega)
  let stepFn := fun (acc : List ℕ × SLPState n) (idx : ℕ) =>
    if idx < shift then (acc.1 ++ [rest.getD idx 0], acc.2)
    else
      let (c, s1) := emitConst (φ.getD (idx - shift) 0) acc.2
      let (p, s2) := emitMul c top s1
      let (d, s3) := emitSub (rest.getD idx 0) p s2
      (acc.1 ++ [d], s3)
  have hfold : ∀ m ≤ rest.length,
      let (out, st') := (List.range m).foldl stepFn ([], st)
      st.gates <+: st'.gates ∧
      out.length = m ∧
      st'.gates.length ≤ st.gates.length + 3 * (m - min m shift) ∧
      ∃ vs : List R, vs.length = m ∧
        (∀ k, k < m → GateVal st' x (out.getD k 0) (vs.getD k 0)) ∧
        (∀ k, k < m → vs.getD k 0 =
          vals.getD k 0 - if k < shift then 0 else (φ.getD (k - shift) 0 : R) * vals.getD (cur.length - 1) 0) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨List.prefix_refl _, rfl, by omega, [], rfl, fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ihm =>
      have hprev := ihm (Nat.le_of_succ_le hm)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range m).foldl stepFn ([], st) with ⟨out0, st0⟩
      rw [h0] at hprev
      obtain ⟨hpre0, hlen0, hglen0, vs0, hvlen0, hgv0, hveq0⟩ := hprev
      dsimp only [stepFn]
      by_cases hlt : m < shift
      · simp only [hlt, ↓reduceIte]
        refine ⟨hpre0, by simp [hlen0], by omega, vs0 ++ [vals.getD m 0], by simp [hvlen0],
          fun k hk => ?_, fun k hk => ?_⟩
        · by_cases hkm : k < m
          · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
            exact hgv0 k hkm
          · have heq : k = m := by omega
            subst k
            rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
              hlen0, hvlen0, Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
            exact gateVal_mono hpre0 (hrest_val m (by omega))
        · by_cases hkm : k < m
          · rw [List.getD_append _ _ _ _ (by omega)]
            exact hveq0 k hkm
          · have heq : k = m := by omega
            subst k
            rw [List.getD_append_right _ _ _ _ (by omega), hvlen0, Nat.sub_self, List.getD_cons_zero]
            simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hc := gateVal_emitConst (φ.getD (m - shift) 0) st0 x
        have htop0 := gateVal_mono (hpre0.trans hc.1) htop_val
        have hm0 := gateVal_mono (hpre0.trans hc.1) (hrest_val m (by omega))
        set s1 := (emitConst (φ.getD (m - shift) 0) st0).2
        set c := (emitConst (φ.getD (m - shift) 0) st0).1
        have hp := gateVal_emitMul hc.2 htop0
        set s2 := (emitMul c top s1).2
        set p := (emitMul c top s1).1
        have hm2 := gateVal_mono hp.1 hm0
        have hd := gateVal_emitSub hm2 hp.2
        set s3 := (emitSub (rest.getD m 0) p s2).2
        set d := (emitSub (rest.getD m 0) p s2).1
        have hpre03 : st0.gates <+: s3.gates := hc.1.trans (hp.1.trans hd.1)
        have hlen_s3 : s3.gates.length = st0.gates.length + 3 := by
          simp [s3, s2, s1, emitSub, emitMul, emitConst, emitGate]
        set vNew : R := vals.getD m 0 - (φ.getD (m - shift) 0 : R) * vals.getD (cur.length - 1) 0
        refine ⟨hpre0.trans hpre03, by simp [hlen0], by omega, vs0 ++ [vNew], by simp [hvlen0],
          fun k hk => ?_, fun k hk => ?_⟩
        · by_cases hkm : k < m
          · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
            exact gateVal_mono hpre03 (hgv0 k hkm)
          · have heq : k = m := by omega
            subst k
            rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
              hlen0, hvlen0, Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
            exact hd.2
        · by_cases hkm : k < m
          · rw [List.getD_append _ _ _ _ (by omega)]
            exact hveq0 k hkm
          · have heq : k = m := by omega
            subst k
            rw [List.getD_append_right _ _ _ _ (by omega), hvlen0, Nat.sub_self, List.getD_cons_zero]
            simp [hlt, vNew]
  have hres := hfold rest.length le_rfl
  rcases hfold_eq : (List.range rest.length).foldl stepFn ([], st) with ⟨out, st'⟩
  rw [hfold_eq] at hres
  obtain ⟨hpre, hlen_out, hglen, vs, hvlen, hgv, hveq⟩ := hres
  have hmin_eq : rest.length - min rest.length shift = r := by omega
  rw [hmin_eq] at hglen
  dsimp only
  refine ⟨hpre, by rw [hlen_out, hrest_len], hglen, vs, by rw [hlen_out, hvlen],
    fun k hk => hgv k (by omega), ?_⟩
  have hsum_split : (∑ k ∈ Finset.range vs.length, vs.getD k 0 * ζ ^ k) =
      (∑ k ∈ Finset.range rest.length, vals.getD k 0 * ζ ^ k) -
        vals.getD (cur.length - 1) 0 * ζ ^ shift *
          ∑ j ∈ Finset.range r, (φ.getD j 0 : R) * ζ ^ j := by
    rw [hvlen]
    have hsum1 : (∑ k ∈ Finset.range rest.length, vs.getD k 0 * ζ ^ k) =
        ∑ k ∈ Finset.range rest.length,
          (vals.getD k 0 - if k < shift then 0 else
            (φ.getD (k - shift) 0 : R) * vals.getD (cur.length - 1) 0) * ζ ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hveq k (Finset.mem_range.1 hk)]
    rw [hsum1]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    have hshift_eq : (∑ k ∈ Finset.range rest.length,
        (if k < shift then 0 else (φ.getD (k - shift) 0 : R) * vals.getD (cur.length - 1) 0) * ζ ^ k) =
        ∑ j ∈ Finset.range r,
          (φ.getD j 0 : R) * vals.getD (cur.length - 1) 0 * ζ ^ (shift + j) := by
      have hrest_eq : rest.length = shift + r := by omega
      rw [hrest_eq, Finset.sum_range_add]
      have h0 : (∑ k ∈ Finset.range shift,
          (if k < shift then 0 else (φ.getD (k - shift) 0 : R) * vals.getD (cur.length - 1) 0) * ζ ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [Finset.mem_range.1 hk]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hge : ¬ shift + j < shift := by omega
      simp [hge]
    rw [hshift_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hsum_split]
  have hζ' : ∑ j ∈ Finset.range r, (φ.getD j 0 : R) * ζ ^ j = - ζ ^ r := by
    linear_combination hζ
  rw [hζ']
  have hlast : (∑ k ∈ Finset.range vals.length, vals.getD k 0 * ζ ^ k) =
      (∑ k ∈ Finset.range rest.length, vals.getD k 0 * ζ ^ k) +
        vals.getD (cur.length - 1) 0 * ζ ^ rest.length := by
    have hcur_eq : vals.length = rest.length + 1 := by omega
    rw [hcur_eq, Finset.sum_range_succ, hrest_len]
  rw [hlast, show rest.length = shift + r by omega, pow_add]
  ring

theorem reduceModPoly_spec {n : ℕ} {R : Type*} [CommRing R] {x : Fin n → R}
    (φ : List ℤ) (r : ℕ) (hr : 1 ≤ r) (ζ : R)
    (hζ : ζ ^ r + ∑ j ∈ Finset.range r, (φ.getD j 0 : R) * ζ ^ j = 0) :
    ∀ (fuel : ℕ) (cur : List ℕ) (vals : List R) (st : SLPState n),
      cur.length = vals.length → r ≤ cur.length → cur.length ≤ r + fuel →
      (∀ k, k < cur.length → GateVal st x (cur.getD k 0) (vals.getD k 0)) →
      let (cur', st') := reduceModPoly φ r fuel cur st
      st.gates <+: st'.gates ∧
      cur'.length = r ∧
      st'.gates.length ≤ st.gates.length + fuel * (3 * r) ∧
      (∃ vals' : List R, cur'.length = vals'.length ∧
        (∀ k, k < cur'.length → GateVal st' x (cur'.getD k 0) (vals'.getD k 0)) ∧
        ∑ k ∈ Finset.range vals'.length, vals'.getD k 0 * ζ ^ k =
          ∑ k ∈ Finset.range vals.length, vals.getD k 0 * ζ ^ k)
  | 0, cur, vals, st, hlen, hge, hle, hg => by
    have heq : cur.length = r := by omega
    exact ⟨List.prefix_refl _, heq, by omega, vals, hlen, hg, rfl⟩
  | fuel + 1, cur, vals, st, hlen, hge, hle, hg => by
    simp only [reduceModPoly]
    by_cases hcur_le : cur.length ≤ r
    · simp only [hcur_le, ↓reduceIte]
      have heq : cur.length = r := by omega
      exact ⟨List.prefix_refl _, heq, by omega, vals, hlen, hg, rfl⟩
    · simp only [hcur_le, ↓reduceIte]
      have hstep := reduceModStep_spec φ r hr ζ hζ cur vals st hlen (by omega) hg
      rcases h1 : reduceModStep φ r cur st with ⟨cur1, st1⟩
      rw [h1] at hstep
      obtain ⟨hpre1, hlen1, hglen1, vals1, hvlen1, hgv1, hsum1⟩ := hstep
      have hrec := reduceModPoly_spec φ r hr ζ hζ fuel cur1 vals1 st1 hvlen1 (by omega) (by omega) hgv1
      rcases h2 : reduceModPoly φ r fuel cur1 st1 with ⟨cur2, st2⟩
      rw [h2] at hrec
      obtain ⟨hpre2, hlen2, hglen2, vals2, hvlen2, hgv2, hsum2⟩ := hrec
      dsimp only
      refine ⟨hpre1.trans hpre2, hlen2, by rw [Nat.succ_mul]; omega, vals2, hvlen2, hgv2, hsum2.trans hsum1⟩

theorem cycSLPMul_spec {n : ℕ} {R : Type*} [CommRing R] {x : Fin n → R}
    (φ : List ℤ) (r : ℕ) (hr : 1 ≤ r) (ζ : R)
    (hζ : ζ ^ r + ∑ j ∈ Finset.range r, (φ.getD j 0 : R) * ζ ^ j = 0)
    (a b : List ℕ) (va vb : List R) (st : SLPState n)
    (ha_len : a.length = r) (hb_len : b.length = r)
    (hva_len : va.length = r) (hvb_len : vb.length = r)
    (hga : ∀ k, k < r → GateVal st x (a.getD k 0) (va.getD k 0))
    (hgb : ∀ k, k < r → GateVal st x (b.getD k 0) (vb.getD k 0)) :
    let (out, st') := cycSLPMul r φ a b st
    st.gates <+: st'.gates ∧
    out.length = r ∧
    st'.gates.length ≤ st.gates.length + (7 * r ^ 2 + 4 * r) ∧
    (∃ vout : List R, out.length = vout.length ∧
      (∀ k, k < out.length → GateVal st' x (out.getD k 0) (vout.getD k 0)) ∧
      (∑ k ∈ Finset.range vout.length, vout.getD k 0 * ζ ^ k) =
        (∑ i ∈ Finset.range r, va.getD i 0 * ζ ^ i) *
          (∑ j ∈ Finset.range r, vb.getD j 0 * ζ ^ j)) := by
  have hr0 : r ≠ 0 := by omega
  simp only [cycSLPMul, hr0, ↓reduceIte]
  have hz := gateVal_emitConst (n := n) (R := R) 0 st x
  set z := (emitConst 0 st).1
  set st0 := (emitConst 0 st).2
  have hga0 : ∀ k, k < r → GateVal st0 x (a.getD k z) (va.getD k 0) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem a 0 (by omega)]
    exact gateVal_mono hz.1 (hga k hk)
  have hgb0 : ∀ k, k < r → GateVal st0 x (b.getD k z) (vb.getD k 0) := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem b 0 (by omega)]
    exact gateVal_mono hz.1 (hgb k hk)
  let innerStep := fun (k : ℕ) (tAcc : List ℕ × SLPState n) (i : ℕ) =>
    if i ≤ k ∧ k - i < r then
      let (p, s') := emitMul (a.getD i z) (b.getD (k - i) z) tAcc.2
      (tAcc.1 ++ [p], s')
    else tAcc
  have hinner : ∀ (k : ℕ) (m : ℕ) (hm : m ≤ r) (sInit : SLPState n) (hsPre : st0.gates <+: sInit.gates),
      let (ts, sOut) := (List.range m).foldl (innerStep k) ([], sInit)
      sInit.gates <+: sOut.gates ∧
      sOut.gates.length ≤ sInit.gates.length + m ∧
      ts.length ≤ m ∧
      ∃ vs : List R, ts.length = vs.length ∧
        (∀ idx, idx < ts.length → GateVal sOut x (ts.getD idx 0) (vs.getD idx 0)) ∧
        vs.sum = ∑ i ∈ Finset.range m,
          if i ≤ k ∧ k - i < r then va.getD i 0 * vb.getD (k - i) 0 else 0 := by
    intro k m hm sInit hsPre
    induction m with
    | zero =>
      dsimp only
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨List.prefix_refl _, le_rfl, by simp, [], rfl,
        fun idx hidx => absurd hidx (Nat.not_lt_zero _), by simp⟩
    | succ m ihm =>
      have hprev := ihm (Nat.le_of_succ_le hm)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range m).foldl (innerStep k) ([], sInit) with ⟨ts0, s0⟩
      rw [h0] at hprev
      obtain ⟨hpre0, hlen0, htslen0, vs0, hvlen0, hgv0, hsum0⟩ := hprev
      dsimp only [innerStep]
      by_cases hcond : m ≤ k ∧ k - m < r
      · simp only [hcond, and_self, ↓reduceIte]
        have hma := gateVal_mono (hsPre.trans hpre0) (hga0 m (by omega))
        have hmb := gateVal_mono (hsPre.trans hpre0) (hgb0 (k - m) hcond.2)
        have hmul := gateVal_emitMul hma hmb
        set p := (emitMul (a.getD m z) (b.getD (k - m) z) s0).1
        set s' := (emitMul (a.getD m z) (b.getD (k - m) z) s0).2
        have hlen_mul : s'.gates.length = s0.gates.length + 1 := by
          simp [s', emitMul, emitGate]
        refine ⟨hpre0.trans hmul.1, by omega, by simp; omega,
          vs0 ++ [va.getD m 0 * vb.getD (k - m) 0], by simp [hvlen0], fun idx hidx => ?_, ?_⟩
        · by_cases hi : idx < ts0.length
          · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]
            exact gateVal_mono hmul.1 (hgv0 idx hi)
          · have hieq : idx = ts0.length := by simp at hidx; omega
            subst idx
            rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (by omega),
              hvlen0, Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
            exact hmul.2
        · simp only [List.sum_append, List.sum_singleton, hsum0, Finset.sum_range_succ, hcond,
            and_self, ↓reduceIte]
      · simp only [hcond, ↓reduceIte]
        refine ⟨hpre0, by omega, by omega, vs0, hvlen0, hgv0, ?_⟩
        simp only [hsum0, Finset.sum_range_succ, hcond, ↓reduceIte, add_zero]
  let outerStep := fun (acc : List ℕ × SLPState n) (k : ℕ) =>
    let (terms, sTerms) := (List.range r).foldl (innerStep k) ([], acc.2)
    let (sumIdx, sSum) := emitSum terms sTerms
    (acc.1 ++ [sumIdx], sSum)
  have houter : ∀ M ≤ 2 * r - 1,
      let (conv, sConv) := (List.range M).foldl outerStep ([], st0)
      st0.gates <+: sConv.gates ∧
      conv.length = M ∧
      sConv.gates.length ≤ st0.gates.length + M * (2 * r + 1) ∧
      ∃ vc : List R, conv.length = vc.length ∧
        (∀ k, k < conv.length → GateVal sConv x (conv.getD k 0) (vc.getD k 0)) ∧
        (∀ k, k < M → vc.getD k 0 = ∑ i ∈ Finset.range r,
          if i ≤ k ∧ k - i < r then va.getD i 0 * vb.getD (k - i) 0 else 0) := by
    intro M hM
    induction M with
    | zero =>
      refine ⟨List.prefix_refl _, rfl, by omega, [], rfl,
        fun k hk => absurd hk (Nat.not_lt_zero _), fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ M ihM =>
      have hprev := ihM (Nat.le_of_succ_le hM)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range M).foldl outerStep ([], st0) with ⟨conv0, s0⟩
      rw [h0] at hprev
      obtain ⟨hpre0, hlen0, hglen0, vc0, hvlen0, hgv0, hveq0⟩ := hprev
      dsimp only [outerStep]
      have hin := hinner M r le_rfl s0 hpre0
      rcases h1 : (List.range r).foldl (innerStep M) ([], s0) with ⟨ts, sTerms⟩
      rw [h1] at hin
      obtain ⟨hpre1, hglen1, hts_len, vs, hvslen, hgv1, hsum1⟩ := hin
      have hsum := gateVal_emitSum ts vs sTerms hvslen hgv1
      set sSum := (emitSum ts sTerms).2
      have hsum_gates : sSum.gates.length ≤ sTerms.gates.length + ts.length + 1 := by
        have hlen_sum : ∀ (l : List ℕ) (s : SLPState n),
            (emitSum l s).2.gates.length ≤ s.gates.length + l.length + 1 := by
          intro l s
          cases l with
          | nil => simp [emitSum, emitConst, emitGate]
          | cons a l =>
            have hf : ∀ (js : List ℕ) (accIdx : ℕ) (s' : SLPState n),
                (js.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2) (accIdx, s')).2.gates.length =
                  s'.gates.length + js.length := by
              intro js
              induction js with
              | nil => intro _ _; simp
              | cons j js ihjs =>
                intro accIdx s'
                simp only [List.foldl_cons, ihjs]
                simp [emitAdd, emitGate]; omega
            simp only [emitSum, hf, List.length_cons]
            omega
        exact hlen_sum ts sTerms
      have hpre0s : s0.gates <+: sSum.gates := hpre1.trans hsum.1
      refine ⟨hpre0.trans hpre0s, by simp [hlen0], ?_, vc0 ++ [vs.sum], by simp [hvlen0],
        fun k hk => ?_, fun k hk => ?_⟩
      · rw [Nat.succ_mul]; omega
      · by_cases hkm : k < conv0.length
        · rw [List.getD_append _ _ _ _ hkm, List.getD_append _ _ _ _ (by omega)]
          exact gateVal_mono hpre0s (hgv0 k hkm)
        · have hkeq : k = conv0.length := by simp at hk; omega
          subst k
          rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (by omega),
            ← hvlen0, Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
          exact hsum.2
      · by_cases hkm : k < M
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact hveq0 k hkm
        · have hkeq : k = M := by omega
          subst k
          rw [List.getD_append_right _ _ _ _ (by omega), ← hvlen0, hlen0, Nat.sub_self,
            List.getD_cons_zero]
          exact hsum1
  have ho := houter (2 * r - 1) le_rfl
  rcases hconv_eq : (List.range (2 * r - 1)).foldl outerStep ([], st0) with ⟨conv, st1⟩
  rw [hconv_eq] at ho
  obtain ⟨hpre1, hlen1, hglen1, vc, hvlen1, hgv1, hveq1⟩ := ho
  have hred := reduceModPoly_spec φ r hr ζ hζ (r - 1) conv vc st1 hvlen1 (by omega) (by omega) hgv1
  rcases hred_eq : reduceModPoly φ r (r - 1) conv st1 with ⟨out, st'⟩
  rw [hred_eq] at hred
  obtain ⟨hpre2, hlen2, hglen2, vout, hvlen2, hgv2, hsum2⟩ := hred
  have hst0_len : st0.gates.length = st.gates.length + 1 := by
    simp [st0, emitConst, emitGate]
  have hgate_bnd : st'.gates.length ≤ st.gates.length + (7 * r ^ 2 + 4 * r) := by
    have hmul1 : (2 * r - 1) * (2 * r + 1) ≤ 4 * r ^ 2 + 2 * r := by
      calc (2 * r - 1) * (2 * r + 1) ≤ (2 * r) * (2 * r + 1) := Nat.mul_le_mul (Nat.sub_le _ _) le_rfl
        _ = 4 * r ^ 2 + 2 * r := by ring
    have hmul2 : (r - 1) * (3 * r) ≤ 3 * r ^ 2 := by
      calc (r - 1) * (3 * r) ≤ r * (3 * r) := Nat.mul_le_mul (Nat.sub_le _ _) le_rfl
        _ = 3 * r ^ 2 := by ring
    omega
  dsimp only
  refine ⟨hz.1.trans (hpre1.trans hpre2), hlen2, hgate_bnd, vout, hvlen2, hgv2, ?_⟩
  rw [hsum2]
  have h1 : (∑ k ∈ Finset.range vc.length, vc.getD k 0 * ζ ^ k) =
      ∑ k ∈ Finset.range (2 * r - 1),
        (∑ i ∈ Finset.range r,
          if i ≤ k ∧ k - i < r then va.getD i 0 * vb.getD (k - i) 0 else 0) * ζ ^ k := by
    rw [show vc.length = 2 * r - 1 by omega]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hveq1 k (Finset.mem_range.1 hk)]
  rw [h1]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < r := Finset.mem_range.1 hi
  rw [Finset.mul_sum]
  have hfilt : (∑ k ∈ Finset.range (2 * r - 1),
      (if i ≤ k ∧ k - i < r then va.getD i 0 * vb.getD (k - i) 0 else 0) * ζ ^ k) =
      ∑ k ∈ Finset.Ico i (i + r), (va.getD i 0 * vb.getD (k - i) 0) * ζ ^ k := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hIco : (Finset.range (2 * r - 1)).filter (fun k => i ≤ k ∧ k - i < r) =
        Finset.Ico i (i + r) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hIco]
  rw [hfilt, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_sub_cancel_left, pow_add]
  ring

theorem cycSLPProd_spec {n : ℕ} {R : Type*} [CommRing R] {x : Fin n → R}
    (φ : List ℤ) (r : ℕ) (hr : 1 ≤ r) (ζ : R)
    (hζ : ζ ^ r + ∑ j ∈ Finset.range r, (φ.getD j 0 : R) * ζ ^ j = 0) :
    ∀ (factors : List (List ℕ)) (fvals : List (List R)) (st : SLPState n),
      factors.length = fvals.length →
      (∀ t, t < factors.length →
        (factors.getD t []).length = r ∧ (fvals.getD t []).length = r ∧
        ∀ k, k < r → GateVal st x ((factors.getD t []).getD k 0) ((fvals.getD t []).getD k 0)) →
      let (out, st') := cycSLPProd r φ factors st
      st.gates <+: st'.gates ∧
      out.length = r ∧
      st'.gates.length ≤ st.gates.length + 2 + factors.length * (7 * r ^ 2 + 4 * r) ∧
      ∃ vout : List R, out.length = vout.length ∧
        (∀ k, k < out.length → GateVal st' x (out.getD k 0) (vout.getD k 0)) ∧
        (∑ k ∈ Finset.range vout.length, vout.getD k 0 * ζ ^ k) =
          (fvals.map fun v => ∑ j ∈ Finset.range r, v.getD j 0 * ζ ^ j).prod := by
  intro factors fvals st hlen hf
  have hr0 : r ≠ 0 := by omega
  simp only [cycSLPProd, hr0, ↓reduceIte]
  have hc1 := gateVal_emitConst (n := n) (R := R) 1 st x
  set c1 := (emitConst 1 st).1
  set s1 := (emitConst 1 st).2
  have hc0 := gateVal_emitConst (n := n) (R := R) 0 s1 x
  set c0 := (emitConst 0 s1).1
  set s2 := (emitConst 0 s1).2
  set one := c1 :: List.replicate (r - 1) c0
  have hone_len : one.length = r := by simp [one]; omega
  set vone : List R := (1 : R) :: List.replicate (r - 1) (0 : R)
  have hvone_len : vone.length = r := by simp [vone]; omega
  have hgone : ∀ k, k < r → GateVal s2 x (one.getD k 0) (vone.getD k 0) := by
    intro k hk
    cases k with
    | zero =>
      simp only [one, vone, List.getD_cons_zero]
      exact gateVal_mono hc0.1 (by simpa using hc1.2)
    | succ k' =>
      have hk_lt : k' < r - 1 := by omega
      simp only [one, vone, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp; exact hk_lt), List.getD_eq_getElem _ _ (by simp; exact hk_lt),
        List.getElem_replicate, List.getElem_replicate]
      simpa using hc0.2
  have hs2_pre : st.gates <+: s2.gates := hc1.1.trans hc0.1
  have hs2_len : s2.gates.length = st.gates.length + 2 := by
    simp [s2, s1, emitConst, emitGate]
  have hone_sum : (∑ k ∈ Finset.range vone.length, vone.getD k 0 * ζ ^ k) = 1 := by
    rw [hvone_len]
    have hre : r = 1 + (r - 1) := by omega
    conv_lhs => rw [hre]
    rw [Finset.sum_range_add]
    have h0 : (∑ k ∈ Finset.range (r - 1), vone.getD (1 + k) 0 * ζ ^ (1 + k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k < r - 1 := Finset.mem_range.1 hk
      have hget : vone.getD (1 + k) 0 = 0 := by
        rw [Nat.add_comm 1 k]
        simp only [vone, List.getD_cons_succ]
        rw [List.getD_eq_getElem _ _ (by simp; exact hk_lt), List.getElem_replicate]
      rw [hget, zero_mul]
    rw [h0, add_zero]
    simp [vone]
  have hfold : ∀ (fs : List (List ℕ)) (fvs : List (List R)) (acc : List ℕ) (vacc : List R)
      (s : SLPState n),
      fs.length = fvs.length →
      s2.gates <+: s.gates →
      acc.length = r → vacc.length = r →
      (∀ k, k < r → GateVal s x (acc.getD k 0) (vacc.getD k 0)) →
      (∀ t, t < fs.length → (fs.getD t []).length = r ∧ (fvs.getD t []).length = r ∧
        ∀ k, k < r → GateVal s x ((fs.getD t []).getD k 0) ((fvs.getD t []).getD k 0)) →
      let (out, st') := fs.foldl (fun (a : List ℕ × SLPState n) f => cycSLPMul r φ a.1 f a.2) (acc, s)
      s.gates <+: st'.gates ∧ out.length = r ∧
      st'.gates.length ≤ s.gates.length + fs.length * (7 * r ^ 2 + 4 * r) ∧
      ∃ vout : List R, out.length = vout.length ∧
        (∀ k, k < out.length → GateVal st' x (out.getD k 0) (vout.getD k 0)) ∧
        (∑ k ∈ Finset.range vout.length, vout.getD k 0 * ζ ^ k) =
          (∑ k ∈ Finset.range vacc.length, vacc.getD k 0 * ζ ^ k) *
            (fvs.map fun v => ∑ j ∈ Finset.range r, v.getD j 0 * ζ ^ j).prod := by
    intro fs
    induction fs with
    | nil =>
      intro fvs acc vacc s hfl _ hal hval hga _
      cases fvs with
      | nil => exact ⟨List.prefix_refl _, hal, by omega, vacc, by omega,
          fun k hk => hga k (by omega), by simp⟩
      | cons _ _ => simp at hfl
    | cons f fs ihfs =>
      intro fvs acc vacc s hfl hpre hal hval hga hfs
      cases fvs with
      | nil => simp at hfl
      | cons fv fvs =>
        simp only [List.length_cons] at hfl
        have hf0 := hfs 0 (by simp)
        simp only [List.getD_cons_zero] at hf0
        have hmul := cycSLPMul_spec φ r hr ζ hζ acc f vacc fv s hal hf0.1 hval hf0.2.1 hga hf0.2.2
        rcases h1 : cycSLPMul r φ acc f s with ⟨acc1, sNext⟩
        rw [h1] at hmul
        obtain ⟨hpre1, hlen1, hglen1, vacc1, hvlen1, hgv1, hsum1⟩ := hmul
        have hrec := ihfs fvs acc1 vacc1 sNext (by omega) (hpre.trans hpre1) hlen1 (by omega)
          (fun k hk => hgv1 k (by omega)) (fun t ht => by
            have ht' := hfs (t + 1) (by simp; omega)
            simp only [List.getD_cons_succ] at ht'
            exact ⟨ht'.1, ht'.2.1, fun k hk => gateVal_mono hpre1 (ht'.2.2 k hk)⟩)
        simp only [List.foldl_cons]
        rw [h1]
        rcases h2 : fs.foldl (fun (a : List ℕ × SLPState n) f => cycSLPMul r φ a.1 f a.2) (acc1, sNext) with
          ⟨out, st'⟩
        rw [h2] at hrec
        obtain ⟨hpre2, hlen2, hglen2, vout, hvlen2, hgv2, hsum2⟩ := hrec
        dsimp only
        refine ⟨hpre1.trans hpre2, hlen2, ?_, vout, hvlen2, hgv2, ?_⟩
        · simp only [List.length_cons]
          calc st'.gates.length
              ≤ sNext.gates.length + fs.length * (7 * r ^ 2 + 4 * r) := hglen2
            _ ≤ (s.gates.length + (7 * r ^ 2 + 4 * r)) + fs.length * (7 * r ^ 2 + 4 * r) :=
                Nat.add_le_add_right hglen1 _
            _ = s.gates.length + (fs.length + 1) * (7 * r ^ 2 + 4 * r) := by ring
        · rw [hsum2, hsum1, List.map_cons, List.prod_cons, hval]
          ring
  have hf2 : ∀ t, t < factors.length →
      (factors.getD t []).length = r ∧ (fvals.getD t []).length = r ∧
      ∀ k, k < r → GateVal s2 x ((factors.getD t []).getD k 0) ((fvals.getD t []).getD k 0) :=
    fun t ht => ⟨(hf t ht).1, (hf t ht).2.1, fun k hk => gateVal_mono (hc1.1.trans hc0.1) ((hf t ht).2.2 k hk)⟩
  have hres := hfold factors fvals one vone s2 hlen (List.prefix_refl _) hone_len hvone_len hgone hf2
  rcases hprod_eq : factors.foldl (fun (a : List ℕ × SLPState n) f => cycSLPMul r φ a.1 f a.2) (one, s2) with
    ⟨out, st'⟩
  rw [hprod_eq] at hres
  obtain ⟨hpre', hlen', hglen', vout, hvlen', hgv', hsum'⟩ := hres
  dsimp only
  refine ⟨hs2_pre.trans hpre', hlen', by omega, vout, hvlen', hgv', ?_⟩
  rw [hsum', hone_sum, one_mul]

end CycSLPMulProofs

end CycSLPRing

/-! ### Part A.3: Cyclotomic Coordinate SLPs `F_θ(u)` and Bounds -/

section FThetaCycSLP

/-- Horner evaluation of `∑_{e=0}^{n-1} (u * x_v)^e` in an `SLPState n`. -/
def hornerPowSum {n : ℕ} (v : Fin n) (u : ℕ) (st : SLPState n) : ℕ × SLPState n :=
  let (c0, s0) := emitConst 0 st
  let (c1, s1) := emitConst 1 s0
  let (cu, s2) := emitConst (u : ℤ) s1
  let (xv, s3) := emitVar v s2
  let (ux, s4) := emitMul cu xv s3
  (List.range n).foldl
    (fun (acc : ℕ × SLPState n) _ =>
      let (p, sa) := emitMul ux acc.1 acc.2
      emitAdd c1 p sa)
    (c0, s4)

/-- Single projective-line cyclotomic factor `∑_{k < |P|} ζ^k * ∑_{e < n} (u * x_{P[k]})^e`,
represented as a length-`r` list of gate indices reduced modulo `φ = Φ_m(T)`. -/
def lineCycFactor {n : ℕ} (φ : List ℤ) (r : ℕ) (P : List (Fin n)) (u : ℕ) (st : SLPState n) :
    List ℕ × SLPState n :=
  if r = 0 then ([], st)
  else
    let (hs, s1) := P.foldl
      (fun (acc : List ℕ × SLPState n) v =>
        let (hv, s') := hornerPowSum v u acc.2
        (acc.1 ++ [hv], s'))
      ([], st)
    let (c0, s2) := emitConst 0 s1
    let hsPad := if hs.length < r then hs ++ List.replicate (r - hs.length) c0 else hs
    reduceModPoly φ r (hsPad.length - r) hsPad s2

/-- Pure integer-coefficient coordinate SLPs `F_0, ..., F_{r-1} : SLP n` (`r = φ(m)`)
representing `F_θ(u)` over `ℤ[T] / (Φ_m(T))`. -/
def fThetaCycSLPs (n m : ℕ) (lines : List (List (Fin n))) (u : ℕ) : List (SLP n) :=
  let r := m.totient
  if r = 0 then []
  else
    let φ := cyclotomicIntPoly m
    let st0 : SLPState n := ⟨[]⟩
    let (factors, st1) := lines.foldl
      (fun (acc : List (List ℕ) × SLPState n) P =>
        let (fP, s') := lineCycFactor φ r P u acc.2
        (acc.1 ++ [fP], s'))
      ([], st0)
    let (out, st2) := cycSLPProd r φ factors st1
    out.map (fun idx => extractSLP idx st2)

/-- `GProg` wrapper constructing `fThetaCycSLPs n m lines u`, charging `stepsP` for the
polynomial-size local circuit construction. -/
def fThetaCycSLPP (n m : ℕ) (lines : List (List (Fin n))) (u : ℕ) : GProg (List (SLP n)) := do
  stepsP (lines.length * (m + 1) * (n + 1) + bitLen (u : ℤ) + 1)
  pure (fThetaCycSLPs n m lines u)

#assert_computable hornerPowSum lineCycFactor fThetaCycSLPs fThetaCycSLPP

@[simp] theorem run_fThetaCycSLPP (O : GOracle) (n m : ℕ) (lines : List (List (Fin n))) (u : ℕ) :
    (fThetaCycSLPP n m lines u).run O = fThetaCycSLPs n m lines u := by
  simp [fThetaCycSLPP]

/-- Semantic value of one projective-line factor over any `CommRing R`. -/
def lineEvalFactor {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (u : ℕ) (ζ : R)
    (P : List (Fin n)) : R :=
  (P.zipIdx.map fun p => ζ ^ p.2 * ∑ e ∈ Finset.range n, (u : R) ^ e * (x p.1) ^ e).sum

theorem lineEvalFactor_eq_finset {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (u : ℕ) (ζ : R)
    (P : List (Fin n)) (v₀ : Fin n) :
    lineEvalFactor x u ζ P =
      ∑ k ∈ Finset.range P.length,
        ζ ^ k * ∑ e ∈ Finset.range n, (u : R) ^ e * (x (P.getD k v₀)) ^ e := by
  unfold lineEvalFactor
  have hzip : ∀ (Q : List (Fin n)) (offset : ℕ),
      (Q.zipIdx offset |>.map fun p =>
        ζ ^ p.2 * ∑ e ∈ Finset.range n, (u : R) ^ e * (x p.1) ^ e).sum =
      ∑ k ∈ Finset.range Q.length,
        ζ ^ (offset + k) * ∑ e ∈ Finset.range n, (u : R) ^ e * (x (Q.getD k v₀)) ^ e := by
    intro Q
    induction Q with
    | nil => intro offset; simp
    | cons a Q ih =>
      intro offset
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
        Finset.sum_range_succ', add_zero, List.getD_cons_zero]
      rw [ih (offset + 1), add_comm (ζ ^ offset * _)]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [List.getD_cons_succ, add_assoc]
      ring_nf
  simpa using hzip P 0

section FThetaProofs

private theorem prefix_emitGate {n : ℕ} (g : SLPGate n) (st : SLPState n) :
    st.gates <+: (emitGate g st).2.gates :=
  List.prefix_append _ _

private theorem prefix_emitConst {n : ℕ} (c : ℤ) (st : SLPState n) :
    st.gates <+: (emitConst c st).2.gates := prefix_emitGate (.const c) st

private theorem prefix_emitVar {n : ℕ} (v : Fin n) (st : SLPState n) :
    st.gates <+: (emitVar v st).2.gates := prefix_emitGate (.var v) st

private theorem prefix_emitAdd {n : ℕ} (j k : ℕ) (st : SLPState n) :
    st.gates <+: (emitAdd j k st).2.gates := prefix_emitGate (.add j k) st

private theorem prefix_emitSub {n : ℕ} (j k : ℕ) (st : SLPState n) :
    st.gates <+: (emitSub j k st).2.gates := prefix_emitGate (.sub j k) st

private theorem prefix_emitMul {n : ℕ} (j k : ℕ) (st : SLPState n) :
    st.gates <+: (emitMul j k st).2.gates := prefix_emitGate (.mul j k) st

private theorem foldl_emitAdd_bounds {n : ℕ} :
    ∀ (js : List ℕ) (accIdx : ℕ) (st : SLPState n) (B D Ds : ℕ),
      StateBounds st B D → 1 ≤ Ds → Ds ≤ D → accIdx < st.gates.length → degAt st accIdx ≤ Ds →
      (∀ idx ∈ js, idx < st.gates.length ∧ degAt st idx ≤ Ds) →
      let (out, st') := js.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2)
        (accIdx, st)
      st.gates <+: st'.gates ∧
      StateBounds st' B (max D (Ds + js.length)) ∧
      out < st'.gates.length ∧
      degAt st' out ≤ Ds + js.length := by
  intro js
  induction js with
  | nil =>
    intro accIdx st B D Ds hb _ hDsD hacc hdeg _
    refine ⟨List.prefix_refl _, stateBounds_mono hb le_rfl (le_max_left _ _), hacc, by simpa using hdeg⟩
  | cons j js ih =>
    intro accIdx st B D Ds hb h1Ds hDsD hacc hdeg hjs
    have hj := hjs j (by simp)
    have hadd_b := stateBounds_emitAdd_deg hb hdeg hj.2
    have hadd_len : (emitAdd accIdx j st).1 < (emitAdd accIdx j st).2.gates.length := by
      simp [emitAdd, emitGate]
    have hadd_pre : st.gates <+: (emitAdd accIdx j st).2.gates := prefix_emitAdd accIdx j st
    have hadd_deg : degAt (emitAdd accIdx j st).2 (emitAdd accIdx j st).1 ≤ Ds + 1 := by
      have := hadd_b.2
      omega
    have hD1 : max D (max Ds Ds + 1) = max D (Ds + 1) := by congr 1; omega
    have hb1 : StateBounds (emitAdd accIdx j st).2 B (max D (Ds + 1)) := by
      simpa [hD1] using hadd_b.1
    have hrec := ih (emitAdd accIdx j st).1 (emitAdd accIdx j st).2 B (max D (Ds + 1)) (Ds + 1)
      hb1 (by omega) (le_max_right _ _) hadd_len hadd_deg fun idx hidx => by
        have hidx' := hjs idx (by simp [hidx])
        exact ⟨Nat.lt_of_lt_of_le hidx'.1 hadd_pre.length_le,
          by rw [degAt_mono hadd_pre hidx'.1]; exact hidx'.2.trans (Nat.le_succ _)⟩
    simp only [List.foldl_cons]
    rcases hfold : js.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2)
        (emitAdd accIdx j st) with ⟨out, st'⟩
    rw [hfold] at hrec
    obtain ⟨hpre', hb', hout', hdeg'⟩ := hrec
    have hmax : max (max D (Ds + 1)) (Ds + 1 + js.length) = max D (Ds + (j :: js).length) := by
      simp only [List.length_cons]
      omega
    refine ⟨hadd_pre.trans hpre', ?_, hout', ?_⟩
    · simpa [hmax] using hb'
    · simp only [List.length_cons]; omega

private theorem bitLen_zero_eq : bitLen 0 = 1 := rfl
private theorem bitLen_one_eq : bitLen 1 = 2 := by decide

theorem stateBounds_emitSum_deg {n : ℕ} {st : SLPState n} {idxs : List ℕ} {B D Ds : ℕ}
    (hb : StateBounds st B D) (h1B : 1 ≤ B) (h1Ds : 1 ≤ Ds) (hDsD : Ds ≤ D)
    (hidxs : ∀ idx ∈ idxs, idx < st.gates.length ∧ degAt st idx ≤ Ds) :
    let (out, st') := emitSum idxs st
    st.gates <+: st'.gates ∧
    StateBounds st' B (max D (Ds + idxs.length)) ∧
    out < st'.gates.length ∧
    degAt st' out ≤ Ds + idxs.length := by
  cases idxs with
  | nil =>
    have hc0 := stateBounds_emitConst hb (show bitLen 0 ≤ B by rw [bitLen_zero_eq]; exact h1B) (by omega)
    change st.gates <+: (emitConst 0 st).2.gates ∧
      StateBounds (emitConst 0 st).2 B (max D (Ds + 0)) ∧
      (emitConst 0 st).1 < (emitConst 0 st).2.gates.length ∧
      degAt (emitConst 0 st).2 (emitConst 0 st).1 ≤ Ds + 0
    refine ⟨prefix_emitConst 0 st, stateBounds_mono hc0.1 le_rfl (le_max_left _ _),
      by simp [emitConst, emitGate], ?_⟩
    rw [hc0.2]; omega
  | cons i is =>
    have hi := hidxs i (by simp)
    obtain ⟨hpre, hbs, hlt, hdeg⟩ := foldl_emitAdd_bounds is i st B D Ds hb h1Ds hDsD hi.1 hi.2
      fun idx hidx => hidxs idx (by simp [hidx])
    refine ⟨hpre, stateBounds_mono hbs le_rfl (by simp [List.length_cons]; omega), hlt,
      by simp only [List.length_cons]; omega⟩

theorem reduceModStep_bounds {n : ℕ} (φ : List ℤ) (r : ℕ) (cur : List ℕ) (st : SLPState n)
    (B D Dc : ℕ) (hb : StateBounds st B D)
    (hφ : ∀ j < r, bitLen (φ.getD j 0) ≤ B)
    (h1Dc : 1 ≤ Dc) (_hDcD : Dc ≤ D) (hcur : r < cur.length)
    (hgates : ∀ k < cur.length, cur.getD k 0 < st.gates.length ∧ degAt st (cur.getD k 0) ≤ Dc) :
    let (cur', st') := reduceModStep φ r cur st
    st.gates <+: st'.gates ∧
    cur'.length = cur.length - 1 ∧
    StateBounds st' B (max D (Dc + 2)) ∧
    ∀ k < cur'.length, cur'.getD k 0 < st'.gates.length ∧ degAt st' (cur'.getD k 0) ≤ Dc + 2 := by
  have hnot : ¬ cur.length ≤ r := by omega
  simp only [reduceModStep, hnot, ↓reduceIte]
  set top := cur.getLastD 0
  set rest := cur.dropLast
  set shift := rest.length - r
  have hrest_len : rest.length = cur.length - 1 := List.length_dropLast
  have htop_b : top < st.gates.length ∧ degAt st top ≤ Dc := by
    have h := hgates (cur.length - 1) (by omega)
    rwa [← getLastD_eq_getD cur 0] at h
  have hrest_b : ∀ idx < rest.length, rest.getD idx 0 < st.gates.length ∧ degAt st (rest.getD idx 0) ≤ Dc := by
    intro idx hidx
    have hget : rest.getD idx 0 = cur.getD idx 0 := by
      rw [List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast]
    rw [hget]
    exact hgates idx (by omega)
  let stepFn := fun (acc : List ℕ × SLPState n) (idx : ℕ) =>
    if idx < shift then (acc.1 ++ [rest.getD idx 0], acc.2)
    else
      let (c, s1) := emitConst (φ.getD (idx - shift) 0) acc.2
      let (p, s2) := emitMul c top s1
      let (d, s3) := emitSub (rest.getD idx 0) p s2
      (acc.1 ++ [d], s3)
  have hfold : ∀ m ≤ rest.length,
      match (List.range m).foldl stepFn ([], st) with
      | (cur', st') =>
        st.gates <+: st'.gates ∧
        cur'.length = m ∧
        StateBounds st' B (max D (Dc + 2)) ∧
        ∀ k < cur'.length, cur'.getD k 0 < st'.gates.length ∧ degAt st' (cur'.getD k 0) ≤ Dc + 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨List.prefix_refl _, rfl, stateBounds_mono hb le_rfl (le_max_left _ _),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range m).foldl stepFn ([], st) with ⟨c0, s0⟩
      rw [h0] at ih'
      obtain ⟨hpre0, hlen0, hb0, hdeg0⟩ := ih'
      dsimp only [stepFn]
      by_cases hlt : m < shift
      · simp only [hlt, ↓reduceIte]
        have hr0 := hrest_b m (by omega)
        refine ⟨hpre0, by simp [hlen0], hb0, fun k hk => ?_⟩
        by_cases hkm : k < c0.length
        · rw [List.getD_append _ _ _ _ hkm]
          exact hdeg0 k hkm
        · have hkeq : k = c0.length := by simp at hk; omega
          subst k
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          refine ⟨Nat.lt_of_lt_of_le hr0.1 hpre0.length_le, ?_⟩
          rw [degAt_mono hpre0 hr0.1]
          exact hr0.2.trans (by omega)
      · simp only [hlt, ↓reduceIte]
        have hidx_r : m - shift < r := by omega
        have hc_b := stateBounds_emitConst hb0 (hφ (m - shift) hidx_r) (by omega)
        have htop_s1 : degAt (emitConst (φ.getD (m - shift) 0) s0).2 top ≤ Dc := by
          have hpre_s1 : st.gates <+: (emitConst (φ.getD (m - shift) 0) s0).2.gates :=
            hpre0.trans (prefix_emitConst _ _)
          rw [degAt_mono hpre_s1 htop_b.1]
          exact htop_b.2
        have hm_b := stateBounds_emitMul_deg hc_b.1 (le_of_eq hc_b.2) htop_s1
        have hpre_s2 : st.gates <+: (emitMul (emitConst (φ.getD (m - shift) 0) s0).1 top
            (emitConst (φ.getD (m - shift) 0) s0).2).2.gates :=
          hpre0.trans ((prefix_emitConst _ _).trans (prefix_emitMul _ _ _))
        have hrest_s2 : degAt (emitMul (emitConst (φ.getD (m - shift) 0) s0).1 top
            (emitConst (φ.getD (m - shift) 0) s0).2).2 (rest.getD m 0) ≤ Dc := by
          have hrm := hrest_b m (by omega)
          rw [degAt_mono hpre_s2 hrm.1]
          exact hrm.2
        have hsub_b := stateBounds_emitSub_deg hm_b.1 hrest_s2 hm_b.2
        set s3 := (emitSub (rest.getD m 0) (emitMul (emitConst (φ.getD (m - shift) 0) s0).1 top
            (emitConst (φ.getD (m - shift) 0) s0).2).1
            (emitMul (emitConst (φ.getD (m - shift) 0) s0).1 top
            (emitConst (φ.getD (m - shift) 0) s0).2).2).2
        set d := (emitSub (rest.getD m 0) (emitMul (emitConst (φ.getD (m - shift) 0) s0).1 top
            (emitConst (φ.getD (m - shift) 0) s0).2).1
            (emitMul (emitConst (φ.getD (m - shift) 0) s0).1 top
            (emitConst (φ.getD (m - shift) 0) s0).2).2).1
        have hpre03 : s0.gates <+: s3.gates :=
          (prefix_emitConst _ _).trans ((prefix_emitMul _ _ _).trans (prefix_emitSub _ _ _))
        have hb3 : StateBounds s3 B (max D (Dc + 2)) :=
          stateBounds_mono hsub_b.1 le_rfl (by omega)
        have hd_deg : degAt s3 d ≤ Dc + 2 := by
          have := hsub_b.2
          omega
        have hd_lt : d < s3.gates.length := by
          simp [d, s3, emitSub, emitGate]
        refine ⟨hpre0.trans hpre03, by simp [hlen0], hb3, fun k hk => ?_⟩
        by_cases hkm : k < c0.length
        · rw [List.getD_append _ _ _ _ hkm]
          have hck := hdeg0 k hkm
          exact ⟨Nat.lt_of_lt_of_le hck.1 hpre03.length_le,
            by rw [degAt_mono hpre03 hck.1]; exact hck.2⟩
        · have hkeq : k = c0.length := by simp at hk; omega
          subst k
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          exact ⟨hd_lt, hd_deg⟩
  simpa [stepFn, hrest_len] using hfold rest.length le_rfl

theorem reduceModPoly_bounds {n : ℕ} (φ : List ℤ) (r : ℕ) (B : ℕ)
    (hφ : ∀ j < r, bitLen (φ.getD j 0) ≤ B) :
    ∀ (fuel : ℕ) (cur : List ℕ) (st : SLPState n) (D Dc : ℕ),
      StateBounds st B D → 1 ≤ Dc → Dc ≤ D →
      (∀ k < cur.length, cur.getD k 0 < st.gates.length ∧ degAt st (cur.getD k 0) ≤ Dc) →
      let (out, st') := reduceModPoly φ r fuel cur st
      st.gates <+: st'.gates ∧
      StateBounds st' B (max D (Dc + 2 * fuel)) ∧
      ∀ k < out.length, out.getD k 0 < st'.gates.length ∧ degAt st' (out.getD k 0) ≤ Dc + 2 * fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur st D Dc hb _ _ hgates
    refine ⟨List.prefix_refl _, stateBounds_mono hb le_rfl (le_max_left _ _), fun k hk => ?_⟩
    simpa using hgates k hk
  | succ fuel ih =>
    intro cur st D Dc hb h1Dc hDcD hgates
    by_cases hle : cur.length ≤ r
    · simp only [reduceModPoly, hle, ↓reduceIte]
      refine ⟨List.prefix_refl _, stateBounds_mono hb le_rfl (le_max_left _ _), fun k hk => ?_⟩
      exact ⟨(hgates k hk).1, (hgates k hk).2.trans (by omega)⟩
    · simp only [reduceModPoly, hle, ↓reduceIte]
      have hstep := reduceModStep_bounds φ r cur st B D Dc hb hφ h1Dc hDcD (by omega) hgates
      rcases h1 : reduceModStep φ r cur st with ⟨cur', st'⟩
      rw [h1] at hstep
      obtain ⟨hpre1, _, hb1, hgates1⟩ := hstep
      have hrec := ih cur' st' (max D (Dc + 2)) (Dc + 2) hb1 (by omega) (le_max_right _ _) hgates1
      rcases h2 : reduceModPoly φ r fuel cur' st' with ⟨out, st''⟩
      rw [h2] at hrec
      obtain ⟨hpre2, hb2, hgates2⟩ := hrec
      dsimp only
      have hmax : max (max D (Dc + 2)) (Dc + 2 + 2 * fuel) = max D (Dc + 2 * (fuel + 1)) := by omega
      refine ⟨hpre1.trans hpre2, ?_, fun k hk => ?_⟩
      · simpa [hmax] using hb2
      · exact ⟨(hgates2 k hk).1, (hgates2 k hk).2.trans (by omega)⟩

theorem reduceModStep_length {n : ℕ} (φ : List ℤ) (r : ℕ) (cur : List ℕ) (st : SLPState n)
    (hcur : r < cur.length) :
    (reduceModStep φ r cur st).1.length = cur.length - 1 := by
  have hnot : ¬ cur.length ≤ r := by omega
  simp only [reduceModStep, hnot, ↓reduceIte]
  set rest := cur.dropLast
  have hrest_len : rest.length = cur.length - 1 := List.length_dropLast
  let stepFn := fun (acc : List ℕ × SLPState n) (idx : ℕ) =>
    if idx < rest.length - r then (acc.1 ++ [rest.getD idx 0], acc.2)
    else
      let (c, s1) := emitConst (φ.getD (idx - (rest.length - r)) 0) acc.2
      let (p, s2) := emitMul c (cur.getLastD 0) s1
      let (d, s3) := emitSub (rest.getD idx 0) p s2
      (acc.1 ++ [d], s3)
  have hfold : ∀ m, ((List.range m).foldl stepFn ([], st)).1.length = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range m).foldl stepFn ([], st) with ⟨a, s⟩
      rw [h0] at ih
      dsimp only [stepFn]
      split_ifs <;> simp [ih]
  simpa [stepFn, hrest_len] using hfold rest.length

theorem reduceModPoly_length {n : ℕ} (φ : List ℤ) (r : ℕ) :
    ∀ (fuel : ℕ) (cur : List ℕ) (st : SLPState n),
      r ≤ cur.length → cur.length ≤ r + fuel →
      (reduceModPoly φ r fuel cur st).1.length = r := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur st hge hle
    have : cur.length = r := by omega
    simpa [reduceModPoly] using this
  | succ fuel ih =>
    intro cur st hge hle
    by_cases hcr : cur.length ≤ r
    · have : cur.length = r := by omega
      simp [reduceModPoly, this]
    · simp only [reduceModPoly, hcr, ↓reduceIte]
      have hstep := reduceModStep_length φ r cur st (by omega)
      rcases h0 : reduceModStep φ r cur st with ⟨cur', st'⟩
      rw [h0] at hstep
      dsimp only at hstep
      exact ih cur' st' (by omega) (by omega)

theorem cycSLPMul_bounds {n : ℕ} (r : ℕ) (φ : List ℤ) (B : ℕ)
    (hr : 1 ≤ r) (h1B : 1 ≤ B) (hφ : ∀ j < r, bitLen (φ.getD j 0) ≤ B)
    (a b : List ℕ) (st : SLPState n) (D Da Db : ℕ)
    (hb : StateBounds st B D) (h1Da : 1 ≤ Da) (h1Db : 1 ≤ Db) (hDaD : Da ≤ D) (_hDbD : Db ≤ D)
    (ha_len : a.length = r) (hb_len : b.length = r)
    (hga : ∀ k < r, a.getD k 0 < st.gates.length ∧ degAt st (a.getD k 0) ≤ Da)
    (hgb : ∀ k < r, b.getD k 0 < st.gates.length ∧ degAt st (b.getD k 0) ≤ Db) :
    let (out, st') := cycSLPMul r φ a b st
    st.gates <+: st'.gates ∧
    out.length = r ∧
    StateBounds st' B (max D (Da + Db + 3 * r)) ∧
    ∀ k < r, out.getD k 0 < st'.gates.length ∧ degAt st' (out.getD k 0) ≤ Da + Db + 3 * r := by
  have hr0 : r ≠ 0 := by omega
  simp only [cycSLPMul, hr0, ↓reduceIte]
  set z := (emitConst 0 st).1
  set st0 := (emitConst 0 st).2
  have hpre0 : st.gates <+: st0.gates := prefix_emitConst 0 st
  have hb0 : StateBounds st0 B D ∧ degAt st0 z = 1 :=
    stateBounds_emitConst hb (show bitLen 0 ≤ B by rw [bitLen_zero_eq]; exact h1B) (by omega)
  have hga0 : ∀ k < r, a.getD k z < st0.gates.length ∧ degAt st0 (a.getD k z) ≤ Da := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem a 0 (by omega)]
    exact ⟨Nat.lt_of_lt_of_le (hga k hk).1 hpre0.length_le,
      by rw [degAt_mono hpre0 (hga k hk).1]; exact (hga k hk).2⟩
  have hgb0 : ∀ k < r, b.getD k z < st0.gates.length ∧ degAt st0 (b.getD k z) ≤ Db := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem b 0 (by omega)]
    exact ⟨Nat.lt_of_lt_of_le (hgb k hk).1 hpre0.length_le,
      by rw [degAt_mono hpre0 (hgb k hk).1]; exact (hgb k hk).2⟩
  let innerStep := fun (k : ℕ) (tAcc : List ℕ × SLPState n) (i : ℕ) =>
    if i ≤ k ∧ k - i < r then
      match emitMul (a.getD i z) (b.getD (k - i) z) tAcc.2 with
      | (p, s') => (tAcc.1 ++ [p], s')
    else tAcc
  have hinner : ∀ (k m : ℕ), m ≤ r → ∀ (sInit : SLPState n),
      st0.gates <+: sInit.gates → StateBounds sInit B (max D (Da + Db + r)) →
      match (List.range m).foldl (innerStep k) ([], sInit) with
      | (ts, sOut) =>
        sInit.gates <+: sOut.gates ∧
        ts.length ≤ m ∧
        StateBounds sOut B (max D (Da + Db + r)) ∧
        ∀ idx < ts.length, ts.getD idx 0 < sOut.gates.length ∧ degAt sOut (ts.getD idx 0) ≤ Da + Db := by
    intro k m
    induction m with
    | zero =>
      intro _ sInit _ hbs
      simp only [List.range_zero, List.foldl_nil]
      exact ⟨List.prefix_refl _, le_rfl, hbs, fun idx hidx => absurd hidx (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm sInit hpreInit hbs
      have ih' := ih (by omega) sInit hpreInit hbs
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range m).foldl (innerStep k) ([], sInit) with ⟨ts0, s0⟩
      rw [h0] at ih'
      obtain ⟨hpre00, hlen0, hbs0, hdeg0⟩ := ih'
      dsimp only [innerStep]
      by_cases hc : m ≤ k ∧ k - m < r
      · simp only [hc, and_self, ↓reduceIte]
        have ha_m := hga0 m (by omega)
        have hb_m := hgb0 (k - m) hc.2
        have hpre_s0 : st0.gates <+: s0.gates := hpreInit.trans hpre00
        have ha_deg : degAt s0 (a.getD m z) ≤ Da := by
          rw [degAt_mono hpre_s0 ha_m.1]; exact ha_m.2
        have hb_deg : degAt s0 (b.getD (k - m) z) ≤ Db := by
          rw [degAt_mono hpre_s0 hb_m.1]; exact hb_m.2
        have hmul_b := stateBounds_emitMul_deg hbs0 ha_deg hb_deg
        have hpre_m : s0.gates <+: (emitMul (a.getD m z) (b.getD (k - m) z) s0).2.gates :=
          prefix_emitMul _ _ _
        have hp_lt : (emitMul (a.getD m z) (b.getD (k - m) z) s0).1 <
            (emitMul (a.getD m z) (b.getD (k - m) z) s0).2.gates.length := by
          simp [emitMul, emitGate]
        have hbs_next : StateBounds (emitMul (a.getD m z) (b.getD (k - m) z) s0).2 B (max D (Da + Db + r)) :=
          stateBounds_mono hmul_b.1 le_rfl (max_le le_rfl (le_max_of_le_right (by omega)))
        refine ⟨hpre00.trans hpre_m, by simp; omega, hbs_next, fun idx hidx => ?_⟩
        by_cases hidx0 : idx < ts0.length
        · rw [List.getD_append _ _ _ _ hidx0]
          have hti := hdeg0 idx hidx0
          exact ⟨Nat.lt_of_lt_of_le hti.1 hpre_m.length_le,
            by rw [degAt_mono hpre_m hti.1]; exact hti.2⟩
        · have heq : idx = ts0.length := by simp at hidx; omega
          subst heq
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          exact ⟨hp_lt, hmul_b.2⟩
      · have hnc : (m ≤ k ∧ k - m < r) = False := eq_false hc
        simp only [hnc, ↓reduceIte]
        exact ⟨hpre00, by omega, hbs0, hdeg0⟩
  let outerStep := fun (acc : List ℕ × SLPState n) (k : ℕ) =>
    let (terms, sTerms) := (List.range r).foldl (innerStep k) ([], acc.2)
    let (sumIdx, sSum) := emitSum terms sTerms
    (acc.1 ++ [sumIdx], sSum)
  have houter : ∀ M ≤ 2 * r - 1,
      match (List.range M).foldl outerStep ([], st0) with
      | (conv, sConv) =>
        st0.gates <+: sConv.gates ∧
        conv.length = M ∧
        StateBounds sConv B (max D (Da + Db + r)) ∧
        ∀ k < conv.length, conv.getD k 0 < sConv.gates.length ∧ degAt sConv (conv.getD k 0) ≤ Da + Db + r := by
    intro M
    induction M with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      exact ⟨List.prefix_refl _, rfl, stateBounds_mono hb0.1 le_rfl (le_max_left _ _),
        fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ M ih =>
      intro hM
      have ih' := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range M).foldl outerStep ([], st0) with ⟨conv0, s0⟩
      rw [h0] at ih'
      dsimp only at ih'
      obtain ⟨hpre00, hlen0, hbs0, hdeg0⟩ := ih'
      dsimp only [outerStep]
      have hin := hinner M r le_rfl s0 hpre00 hbs0
      rcases h1 : (List.range r).foldl (innerStep M) ([], s0) with ⟨terms, sTerms⟩
      rw [h1] at hin
      dsimp only at hin
      obtain ⟨hpre1, hlen1, hbs1, hdeg1⟩ := hin
      have hsum_b := stateBounds_emitSum_deg hbs1 h1B (Ds := Da + Db) (by omega) (le_max_of_le_right (by omega))
        fun idx hidx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hidx
          rw [← List.getD_eq_getElem terms 0 hj]
          exact hdeg1 j hj
      rcases h2 : emitSum terms sTerms with ⟨sumIdx, sSum⟩
      rw [h2] at hsum_b
      dsimp only at hsum_b
      obtain ⟨hpre2, hbs2, hsum_lt, hsum_deg⟩ := hsum_b
      have hmax : max (max D (Da + Db + r)) (Da + Db + terms.length) ≤ max D (Da + Db + r) :=
        max_le le_rfl (le_max_of_le_right (by omega))
      refine ⟨hpre00.trans (hpre1.trans hpre2), by simp [hlen0],
        stateBounds_mono hbs2 le_rfl hmax, fun k hk => ?_⟩
      by_cases hk0 : k < conv0.length
      · rw [List.getD_append _ _ _ _ hk0]
        have hck := hdeg0 k hk0
        exact ⟨Nat.lt_of_lt_of_le hck.1 (hpre1.trans hpre2).length_le,
          by rw [degAt_mono (hpre1.trans hpre2) hck.1]; exact hck.2⟩
      · have hkeq : k = conv0.length := by simp at hk; omega
        subst hkeq
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
        exact ⟨hsum_lt, hsum_deg.trans (by omega)⟩
  have hconv := houter (2 * r - 1) le_rfl
  rcases hconv_eq : (List.range (2 * r - 1)).foldl outerStep ([], st0) with ⟨conv, st1⟩
  rw [hconv_eq] at hconv
  dsimp only at hconv
  obtain ⟨hpre1, hlen1, hb1, hdeg1⟩ := hconv
  have hred := reduceModPoly_bounds φ r B hφ (r - 1) conv st1 (max D (Da + Db + r))
    (Da + Db + r) hb1 (by omega) (le_max_right _ _) hdeg1
  have hred_len := reduceModPoly_length φ r (r - 1) conv st1 (by omega) (by omega)
  rcases hred_eq : reduceModPoly φ r (r - 1) conv st1 with ⟨out, st'⟩
  rw [hred_eq] at hred hred_len
  dsimp only at hred hred_len
  obtain ⟨hpre2, hb2, hdeg2⟩ := hred
  dsimp only
  have hmax_out : max (max D (Da + Db + r)) (Da + Db + r + 2 * (r - 1)) ≤ max D (Da + Db + 3 * r) := by
    omega
  refine ⟨hpre0.trans (hpre1.trans hpre2), hred_len, stateBounds_mono hb2 le_rfl hmax_out, fun k hk => ?_⟩
  have hk' := hdeg2 k (by omega)
  exact ⟨hk'.1, hk'.2.trans (by omega)⟩

theorem cycSLPProd_bounds {n : ℕ} (r : ℕ) (φ : List ℤ) (B : ℕ)
    (hr : 1 ≤ r) (h2B : 2 ≤ B) (hφ : ∀ j < r, bitLen (φ.getD j 0) ≤ B)
    (factors : List (List ℕ)) (st : SLPState n) (D Df : ℕ)
    (hb : StateBounds st B D) (h1Df : 1 ≤ Df) (hDfD : Df ≤ D)
    (hf : ∀ f ∈ factors, f.length = r ∧ ∀ k < r, f.getD k 0 < st.gates.length ∧ degAt st (f.getD k 0) ≤ Df) :
    let (out, st') := cycSLPProd r φ factors st
    st.gates <+: st'.gates ∧
    out.length = r ∧
    StateBounds st' B (max D (1 + factors.length * (Df + 3 * r))) ∧
    ∀ k < r, out.getD k 0 < st'.gates.length ∧ degAt st' (out.getD k 0) ≤ 1 + factors.length * (Df + 3 * r) := by
  have hr0 : r ≠ 0 := by omega
  simp only [cycSLPProd, hr0, ↓reduceIte]
  set c1 := (emitConst 1 st).1
  set s1 := (emitConst 1 st).2
  set c0 := (emitConst 0 s1).1
  set s2 := (emitConst 0 s1).2
  set one := c1 :: List.replicate (r - 1) c0
  have hc1 := stateBounds_emitConst hb (show bitLen 1 ≤ B by rw [bitLen_one_eq]; exact h2B) (by omega)
  have hc0 := stateBounds_emitConst hc1.1 (show bitLen 0 ≤ B by rw [bitLen_zero_eq]; omega) (by omega)
  have hs2_pre : st.gates <+: s2.gates := (prefix_emitConst 1 st).trans (prefix_emitConst 0 s1)
  have hc1_lt : c1 < s2.gates.length :=
    Nat.lt_of_lt_of_le (by simp [c1, s1, emitConst, emitGate]) (prefix_emitConst 0 s1).length_le
  have hc0_lt : c0 < s2.gates.length := by simp [c0, s2, emitConst, emitGate]
  have hc1_deg : degAt s2 c1 = 1 := by
    rw [degAt_mono (prefix_emitConst 0 s1) (by simp [c1, s1, emitConst, emitGate])]
    exact hc1.2
  have hone_len : one.length = r := by simp [one]; omega
  have hone_b : ∀ k < r, one.getD k 0 < s2.gates.length ∧ degAt s2 (one.getD k 0) ≤ 1 := by
    intro k hk
    cases k with
    | zero => simp only [one, List.getD_cons_zero]; exact ⟨hc1_lt, le_of_eq hc1_deg⟩
    | succ k' =>
      have hk_lt : k' < r - 1 := by omega
      simp only [one, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp; exact hk_lt), List.getElem_replicate]
      exact ⟨hc0_lt, le_of_eq hc0.2⟩
  have hfold : ∀ (fs : List (List ℕ)) (acc : List ℕ) (s : SLPState n) (t : ℕ),
      st.gates <+: s.gates →
      acc.length = r →
      StateBounds s B (max D (1 + t * (Df + 3 * r))) →
      (∀ k < r, acc.getD k 0 < s.gates.length ∧ degAt s (acc.getD k 0) ≤ 1 + t * (Df + 3 * r)) →
      (∀ f ∈ fs, f.length = r ∧ ∀ k < r, f.getD k 0 < s.gates.length ∧ degAt s (f.getD k 0) ≤ Df) →
      let (out, st') := fs.foldl (fun (a : List ℕ × SLPState n) f => cycSLPMul r φ a.1 f a.2) (acc, s)
      s.gates <+: st'.gates ∧
      out.length = r ∧
      StateBounds st' B (max D (1 + (t + fs.length) * (Df + 3 * r))) ∧
      ∀ k < r, out.getD k 0 < st'.gates.length ∧ degAt st' (out.getD k 0) ≤ 1 + (t + fs.length) * (Df + 3 * r) := by
    intro fs
    induction fs with
    | nil =>
      intro acc s t _ hal hbs hacc _
      simp only [List.foldl_nil, List.length_nil, add_zero]
      exact ⟨List.prefix_refl _, hal, hbs, hacc⟩
    | cons f fs ih =>
      intro acc s t hpre hal hbs hacc hfs
      have hf0 := hfs f (by simp)
      have hmul := cycSLPMul_bounds r φ B hr (by omega) hφ acc f s (max D (1 + t * (Df + 3 * r)))
        (1 + t * (Df + 3 * r)) Df hbs (by omega) h1Df (le_max_right _ _)
        (hDfD.trans (le_max_left _ _)) hal hf0.1 hacc hf0.2
      rcases h1 : cycSLPMul r φ acc f s with ⟨acc1, sNext⟩
      rw [h1] at hmul
      obtain ⟨hpre1, hlen1, hbs1, hacc1⟩ := hmul
      have hmax1 : max (max D (1 + t * (Df + 3 * r))) (1 + t * (Df + 3 * r) + Df + 3 * r) =
          max D (1 + (t + 1) * (Df + 3 * r)) := by
        have : 1 + t * (Df + 3 * r) + Df + 3 * r = 1 + (t + 1) * (Df + 3 * r) := by ring
        rw [this]
        omega
      have hbs1' : StateBounds sNext B (max D (1 + (t + 1) * (Df + 3 * r))) := by
        simpa [hmax1] using hbs1
      have hacc1' : ∀ k < r, acc1.getD k 0 < sNext.gates.length ∧
          degAt sNext (acc1.getD k 0) ≤ 1 + (t + 1) * (Df + 3 * r) := by
        intro k hk
        have h := hacc1 k hk
        exact ⟨h.1, h.2.trans (le_of_eq (by ring))⟩
      have hrec := ih acc1 sNext (t + 1) (hpre.trans hpre1) hlen1 hbs1' hacc1' fun g hg => by
        have hg0 := hfs g (by simp [hg])
        exact ⟨hg0.1, fun k hk => ⟨Nat.lt_of_lt_of_le (hg0.2 k hk).1 hpre1.length_le,
          by rw [degAt_mono hpre1 (hg0.2 k hk).1]; exact (hg0.2 k hk).2⟩⟩
      simp only [List.foldl_cons]
      rw [h1]
      rcases h2 : fs.foldl (fun (a : List ℕ × SLPState n) f => cycSLPMul r φ a.1 f a.2) (acc1, sNext) with
        ⟨out, st'⟩
      rw [h2] at hrec
      obtain ⟨hpre2, hlen2, hbs2, hacc2⟩ := hrec
      dsimp only
      have hlen_eq : t + 1 + fs.length = t + (f :: fs).length := by
        simp only [List.length_cons]; omega
      rw [hlen_eq] at hbs2 hacc2
      exact ⟨hpre1.trans hpre2, hlen2, hbs2, hacc2⟩
  have hf2' : ∀ f ∈ factors, f.length = r ∧ ∀ k < r, f.getD k 0 < s2.gates.length ∧ degAt s2 (f.getD k 0) ≤ Df := by
    intro f hf0
    have := hf f hf0
    refine ⟨this.1, fun k hk => ?_⟩
    have hk0 := this.2 k hk
    exact ⟨Nat.lt_of_lt_of_le hk0.1 hs2_pre.length_le,
      by rw [degAt_mono hs2_pre hk0.1]; exact hk0.2⟩
  have hres := hfold factors one s2 0 hs2_pre hone_len (stateBounds_mono hc0.1 le_rfl (by omega))
    (fun k hk => ⟨(hone_b k hk).1, (hone_b k hk).2.trans (by simp)⟩) hf2'
  rcases hprod_eq : factors.foldl (fun (a : List ℕ × SLPState n) f => cycSLPMul r φ a.1 f a.2) (one, s2) with
    ⟨out, st'⟩
  rw [hprod_eq] at hres
  dsimp only at hres
  obtain ⟨hpre', hlen', hbs', hacc'⟩ := hres
  rw [Nat.zero_add] at hbs' hacc'
  dsimp only
  exact ⟨hs2_pre.trans hpre', hlen', hbs', hacc'⟩

theorem hornerPowSum_bounds {n : ℕ} (v : Fin n) (u : ℕ) (st : SLPState n) (B D : ℕ)
    (hb : StateBounds st B D) (huB : bitLen (u : ℤ) ≤ B) (h2B : 2 ≤ B) (h2D : 2 ≤ D) :
    let (out, st') := hornerPowSum v u st
    st.gates <+: st'.gates ∧
    st'.gates.length = st.gates.length + (2 * n + 5) ∧
    StateBounds st' B (max D (3 * n + 1)) ∧
    out < st'.gates.length ∧
    degAt st' out ≤ 3 * n + 1 := by
  unfold hornerPowSum
  dsimp only
  set c0 := (emitConst 0 st).1
  set s0 := (emitConst 0 st).2
  set c1 := (emitConst 1 s0).1
  set s1 := (emitConst 1 s0).2
  set cu := (emitConst (u : ℤ) s1).1
  set s2 := (emitConst (u : ℤ) s1).2
  set xv := (emitVar v s2).1
  set s3 := (emitVar v s2).2
  set ux := (emitMul cu xv s3).1
  set s4 := (emitMul cu xv s3).2
  have hc0 := stateBounds_emitConst hb (show bitLen 0 ≤ B by rw [bitLen_zero_eq]; omega) (by omega)
  have hc1 := stateBounds_emitConst hc0.1 (show bitLen 1 ≤ B by rw [bitLen_one_eq]; exact h2B) (by omega)
  have hcu := stateBounds_emitConst hc1.1 huB (by omega)
  have hxv := stateBounds_emitVar (i := v) hcu.1 (by omega)
  have hpre04 : st.gates <+: s4.gates :=
    (prefix_emitConst _ _).trans ((prefix_emitConst _ _).trans
      ((prefix_emitConst _ _).trans ((prefix_emitVar _ _).trans (prefix_emitMul _ _ _))))
  have hpre14 : s1.gates <+: s4.gates :=
    (prefix_emitConst _ _).trans ((prefix_emitVar _ _).trans (prefix_emitMul _ _ _))
  have hpre24 : s2.gates <+: s4.gates := (prefix_emitVar _ _).trans (prefix_emitMul _ _ _)
  have hpre34 : s3.gates <+: s4.gates := prefix_emitMul _ _ _
  have hcu_deg : degAt s3 cu = 1 := by
    rw [degAt_mono (prefix_emitVar _ _) (by simp [cu, s2, emitConst, emitGate])]
    exact hcu.2
  have hux := stateBounds_emitMul_deg hxv.1 (le_of_eq hcu_deg) (le_of_eq hxv.2)
  have hs4_len : s4.gates.length = st.gates.length + 5 := by
    simp [s4, s3, s2, s1, s0, emitMul, emitVar, emitConst, emitGate]
  have hc0_lt : c0 < s4.gates.length := by simp [c0, emitConst, emitGate]; omega
  have hc0_deg : degAt s4 c0 = 1 := by
    have hpre04' : s0.gates <+: s4.gates :=
      (prefix_emitConst _ _).trans ((prefix_emitConst _ _).trans
        ((prefix_emitVar _ _).trans (prefix_emitMul _ _ _)))
    rw [degAt_mono hpre04' (by simp [c0, s0, emitConst, emitGate])]
    exact hc0.2
  have hc1_deg : degAt s4 c1 = 1 := by
    rw [degAt_mono hpre14 (by simp [c1, s1, emitConst, emitGate])]
    exact hc1.2
  have hux_lt : ux < s4.gates.length := by simp [ux, s4, emitMul, emitGate]
  have hux_deg : degAt s4 ux ≤ 2 := by simpa using hux.2
  have hs4_b : StateBounds s4 B D := by
    have : max D (1 + 1) = D := by omega
    simpa [this] using hux.1
  let stepFn := fun (acc : ℕ × SLPState n) (_ : ℕ) =>
    let (p, sa) := emitMul ux acc.1 acc.2
    emitAdd c1 p sa
  have hfold : ∀ k,
      match (List.range k).foldl stepFn (c0, s4) with
      | (out, sk) =>
        s4.gates <+: sk.gates ∧
        sk.gates.length = s4.gates.length + 2 * k ∧
        StateBounds sk B (max D (3 * k + 1)) ∧
        out < sk.gates.length ∧
        degAt sk out ≤ 3 * k + 1 := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, mul_zero, add_zero]
      exact ⟨List.prefix_refl _, by trivial, stateBounds_mono hs4_b le_rfl (le_max_left _ _),
        hc0_lt, le_of_eq hc0_deg⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range k).foldl stepFn (c0, s4) with ⟨acc, sa⟩
      rw [h0] at ih
      obtain ⟨hpre_k, hlen_k, hb_k, hacc_lt, hacc_deg⟩ := ih
      dsimp only [stepFn]
      have hux_sa : degAt sa ux ≤ 2 := by rw [degAt_mono hpre_k hux_lt]; exact hux_deg
      have hm_b := stateBounds_emitMul_deg hb_k hux_sa hacc_deg
      have hpre_p : sa.gates <+: (emitMul ux acc sa).2.gates := prefix_emitMul _ _ _
      have hc1_p : degAt (emitMul ux acc sa).2 c1 = 1 := by
        rw [degAt_mono (hpre14.trans (hpre_k.trans hpre_p)) (by simp [c1, s1, emitConst, emitGate])]
        exact hc1.2
      have ha_b := stateBounds_emitAdd_deg hm_b.1 (le_of_eq hc1_p) hm_b.2
      have hpre_a : (emitMul ux acc sa).2.gates <+:
          (emitAdd c1 (emitMul ux acc sa).1 (emitMul ux acc sa).2).2.gates := prefix_emitAdd _ _ _
      refine ⟨hpre_k.trans (hpre_p.trans hpre_a), ?_,
        stateBounds_mono ha_b.1 le_rfl (by omega),
        by simp [emitAdd, emitGate], by have := ha_b.2; omega⟩
      simp only [emitAdd, emitMul, emitGate, List.length_append, List.length_singleton]
      omega
  rcases hres : (List.range n).foldl stepFn (c0, s4) with ⟨out, st'⟩
  have hf := hfold n
  rw [hres] at hf
  dsimp only at hf
  obtain ⟨hpre', hlen', hb', hout_lt, hdeg'⟩ := hf
  dsimp only
  exact ⟨hpre04.trans hpre', by omega, hb', hout_lt, hdeg'⟩

theorem hornerPowSum_eval {n : ℕ} {R : Type*} [CommRing R] {x : Fin n → R}
    (v : Fin n) (u : ℕ) (st : SLPState n) :
    let (out, st') := hornerPowSum v u st
    st.gates <+: st'.gates ∧
    GateVal st' x out (∑ e ∈ Finset.range n, ((u : R) * x v) ^ e) := by
  unfold hornerPowSum
  dsimp only
  set c0 := (emitConst 0 st).1
  set s0 := (emitConst 0 st).2
  set c1 := (emitConst 1 s0).1
  set s1 := (emitConst 1 s0).2
  set cu := (emitConst (u : ℤ) s1).1
  set s2 := (emitConst (u : ℤ) s1).2
  set xv := (emitVar v s2).1
  set s3 := (emitVar v s2).2
  set ux := (emitMul cu xv s3).1
  set s4 := (emitMul cu xv s3).2
  have hc0 := gateVal_emitConst (R := R) (x := x) 0 st
  have hc1 := gateVal_emitConst (R := R) (x := x) 1 s0
  have hcu := gateVal_emitConst (R := R) (x := x) (u : ℤ) s1
  have hxv := gateVal_emitVar (R := R) (x := x) v s2
  have hpre04 : st.gates <+: s4.gates :=
    (prefix_emitConst _ _).trans ((prefix_emitConst _ _).trans
      ((prefix_emitConst _ _).trans ((prefix_emitVar _ _).trans (prefix_emitMul _ _ _))))
  have hpre14 : s1.gates <+: s4.gates :=
    (prefix_emitConst _ _).trans ((prefix_emitVar _ _).trans (prefix_emitMul _ _ _))
  have hcu_s3 : GateVal s3 x cu (u : R) := by
    simpa using gateVal_mono (prefix_emitVar v s2) hcu.2
  have hux := gateVal_emitMul hcu_s3 hxv.2
  have hc0_s4 : GateVal s4 x c0 (0 : R) := by
    have h04 : s0.gates <+: s4.gates :=
      (prefix_emitConst _ _).trans ((prefix_emitConst _ _).trans
        ((prefix_emitVar _ _).trans (prefix_emitMul _ _ _)))
    simpa using gateVal_mono h04 hc0.2
  have hc1_s4 : GateVal s4 x c1 (1 : R) := by simpa using gateVal_mono hpre14 hc1.2
  let stepFn := fun (acc : ℕ × SLPState n) (_ : ℕ) =>
    let (p, sa) := emitMul ux acc.1 acc.2
    emitAdd c1 p sa
  have hfold : ∀ k,
      match (List.range k).foldl stepFn (c0, s4) with
      | (out, sk) =>
        s4.gates <+: sk.gates ∧
        GateVal sk x out (∑ e ∈ Finset.range k, ((u : R) * x v) ^ e) := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
      exact ⟨List.prefix_refl _, hc0_s4⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range k).foldl stepFn (c0, s4) with ⟨acc, sa⟩
      rw [h0] at ih
      obtain ⟨hpre_k, hacc⟩ := ih
      dsimp only [stepFn]
      have hm := gateVal_emitMul (gateVal_mono hpre_k hux.2) hacc
      have ha : GateVal (emitAdd c1 (emitMul ux acc sa).1 (emitMul ux acc sa).2).2 x
          (emitAdd c1 (emitMul ux acc sa).1 (emitMul ux acc sa).2).1
          (1 + ((u : R) * x v) * ∑ e ∈ Finset.range k, ((u : R) * x v) ^ e) := by
        simpa [ux] using (gateVal_emitAdd (gateVal_mono (hpre_k.trans (prefix_emitMul _ _ _)) hc1_s4) hm.2).2
      have ha_pre : sa.gates <+: (emitAdd c1 (emitMul ux acc sa).1 (emitMul ux acc sa).2).2.gates :=
        (prefix_emitMul _ _ _).trans (prefix_emitAdd _ _ _)
      refine ⟨hpre_k.trans ha_pre, ?_⟩
      have hsum : 1 + ((u : R) * x v) * ∑ e ∈ Finset.range k, ((u : R) * x v) ^ e =
          ∑ e ∈ Finset.range (k + 1), ((u : R) * x v) ^ e := by
        rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
        simp_rw [← pow_succ']
        ring
      rwa [hsum] at ha
  rcases hres : (List.range n).foldl stepFn (c0, s4) with ⟨out, st'⟩
  have hf := hfold n
  rw [hres] at hf
  dsimp only at hf
  dsimp only
  exact ⟨hpre04.trans hf.1, hf.2⟩

theorem lineCycFactor_bounds {n : ℕ} (φ : List ℤ) (r : ℕ) (P : List (Fin n)) (u : ℕ)
    (st : SLPState n) (B D : ℕ) (hr : 1 ≤ r) (h2B : 2 ≤ B) (h2D : 2 ≤ D)
    (hφ : ∀ j < r, bitLen (φ.getD j 0) ≤ B) (huB : bitLen (u : ℤ) ≤ B)
    (hb : StateBounds st B D) :
    let (out, st') := lineCycFactor φ r P u st
    st.gates <+: st'.gates ∧
    out.length = r ∧
    st'.gates.length ≤ st.gates.length + (P.length * (2 * n + 5) + 1 + P.length * (3 * r)) ∧
    StateBounds st' B (max D (3 * n + 1 + 2 * P.length)) ∧
    ∀ k < r, out.getD k 0 < st'.gates.length ∧ degAt st' (out.getD k 0) ≤ 3 * n + 1 + 2 * P.length := by
  have hr0 : r ≠ 0 := by omega
  simp only [lineCycFactor, hr0, ↓reduceIte]
  have hfold : ∀ (Q : List (Fin n)) (acc : List ℕ) (s : SLPState n),
      st.gates <+: s.gates →
      StateBounds s B (max D (3 * n + 1)) →
      (∀ k < acc.length, acc.getD k 0 < s.gates.length ∧ degAt s (acc.getD k 0) ≤ 3 * n + 1) →
      let (hs, s1) := Q.foldl (fun (a : List ℕ × SLPState n) v =>
        let (hv, s') := hornerPowSum v u a.2; (a.1 ++ [hv], s')) (acc, s)
      s.gates <+: s1.gates ∧
      hs.length = acc.length + Q.length ∧
      s1.gates.length = s.gates.length + Q.length * (2 * n + 5) ∧
      StateBounds s1 B (max D (3 * n + 1)) ∧
      ∀ k < hs.length, hs.getD k 0 < s1.gates.length ∧ degAt s1 (hs.getD k 0) ≤ 3 * n + 1 := by
    intro Q
    induction Q with
    | nil =>
      intro acc s _ hbs hacc
      exact ⟨List.prefix_refl _, by simp, by simp, hbs, hacc⟩
    | cons v Q ih =>
      intro acc s hpre hbs hacc
      have hv := hornerPowSum_bounds v u s B (max D (3 * n + 1)) hbs huB h2B (by omega)
      rcases h1 : hornerPowSum v u s with ⟨hvIdx, s'⟩
      rw [h1] at hv
      obtain ⟨hpre1, hlen1, hbs1, hv_lt, hv_deg⟩ := hv
      have hmax : max (max D (3 * n + 1)) (3 * n + 1) = max D (3 * n + 1) := by omega
      have hbs1' : StateBounds s' B (max D (3 * n + 1)) := by simpa [hmax] using hbs1
      have hacc1 : ∀ k < (acc ++ [hvIdx]).length,
          (acc ++ [hvIdx]).getD k 0 < s'.gates.length ∧ degAt s' ((acc ++ [hvIdx]).getD k 0) ≤ 3 * n + 1 := by
        intro k hk
        by_cases hka : k < acc.length
        · rw [List.getD_append _ _ _ _ hka]
          have ha := hacc k hka
          exact ⟨Nat.lt_of_lt_of_le ha.1 hpre1.length_le, by rw [degAt_mono hpre1 ha.1]; exact ha.2⟩
        · have heq : k = acc.length := by simp at hk; omega
          subst heq
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          exact ⟨hv_lt, hv_deg⟩
      have hrec := ih (acc ++ [hvIdx]) s' (hpre.trans hpre1) hbs1' hacc1
      simp only [List.foldl_cons]
      rw [h1]
      dsimp only
      rcases h2 : Q.foldl _ (acc ++ [hvIdx], s') with ⟨hs, s1⟩
      rw [h2] at hrec
      dsimp only at hrec
      obtain ⟨hpre2, hlen2, hglen2, hbs2, hhs2⟩ := hrec
      dsimp only
      refine ⟨hpre1.trans hpre2, ?_, ?_, hbs2, hhs2⟩
      · rw [hlen2, List.length_append, List.length_singleton, List.length_cons]; omega
      · have hmul : (Q.length + 1) * (2 * n + 5) = (2 * n + 5) + Q.length * (2 * n + 5) := by ring
        simp only [List.length_cons]; omega
  have hf := hfold P [] st (List.prefix_refl _) (stateBounds_mono hb le_rfl (le_max_left _ _))
    (fun k hk => absurd hk (Nat.not_lt_zero _))
  have h1_ex : ∃ hs s1, P.foldl (fun (a : List ℕ × SLPState n) v =>
      let (hv, s') := hornerPowSum v u a.2; (a.1 ++ [hv], s')) ([], st) = (hs, s1) :=
    ⟨_, _, Prod.mk.eta.symm⟩
  rcases h1_ex with ⟨hs, s1, h1⟩
  have h1' : P.foldl (fun (a : List ℕ × SLPState n) v =>
      (a.1 ++ [(hornerPowSum v u a.2).1], (hornerPowSum v u a.2).2)) ([], st) = (hs, s1) := h1
  rw [h1']
  dsimp only
  rw [h1] at hf
  dsimp only at hf
  obtain ⟨hpre1, hlen1, hglen1, hbs1, hhs1⟩ := hf
  simp only [List.length_nil, zero_add] at hlen1
  set c0 := (emitConst 0 s1).1
  set s2 := (emitConst 0 s1).2
  have hc0 := stateBounds_emitConst hbs1 (show bitLen 0 ≤ B by rw [bitLen_zero_eq]; omega) (by omega)
  have hpre12 : s1.gates <+: s2.gates := prefix_emitConst 0 s1
  have hs2_len : s2.gates.length = s1.gates.length + 1 := by simp [s2, emitConst, emitGate]
  have hc0_lt : c0 < s2.gates.length := by simp [c0, s2, emitConst, emitGate]
  set hsPad := if hs.length < r then hs ++ List.replicate (r - hs.length) c0 else hs
  have hpad_len_ge : r ≤ hsPad.length := by
    dsimp [hsPad]; split_ifs <;> ((try simp only [List.length_append, List.length_replicate]); omega)
  have hpad_fuel : hsPad.length - r ≤ P.length := by
    dsimp [hsPad]; split_ifs <;> ((try simp only [List.length_append, List.length_replicate]); omega)
  have hpad_b : ∀ k < hsPad.length, hsPad.getD k 0 < s2.gates.length ∧ degAt s2 (hsPad.getD k 0) ≤ 3 * n + 1 := by
    intro k hk
    dsimp only [hsPad] at hk ⊢
    split_ifs at hk ⊢ with hlt
    · by_cases hkh : k < hs.length
      · rw [List.getD_append _ _ _ _ hkh]
        have hk1 := hhs1 k hkh
        exact ⟨Nat.lt_of_lt_of_le hk1.1 hpre12.length_le, by rw [degAt_mono hpre12 hk1.1]; exact hk1.2⟩
      · have hkr : k - hs.length < r - hs.length := by
          simp only [List.length_append, List.length_replicate] at hk; omega
        rw [List.getD_append_right _ _ _ _ (not_lt.1 hkh),
          List.getD_eq_getElem _ _ (by simp [List.length_replicate]; exact hkr), List.getElem_replicate]
        exact ⟨hc0_lt, by rw [hc0.2]; omega⟩
    · have hk1 := hhs1 k hk
      exact ⟨Nat.lt_of_lt_of_le hk1.1 hpre12.length_le, by rw [degAt_mono hpre12 hk1.1]; exact hk1.2⟩
  have hred_b := reduceModPoly_bounds φ r B hφ (hsPad.length - r) hsPad s2
    (max D (3 * n + 1)) (3 * n + 1) hc0.1 (by omega) (le_max_right _ _) hpad_b
  have hred_len := reduceModPoly_length φ r (hsPad.length - r) hsPad s2 hpad_len_ge (by omega)
  have hstep_glen : ∀ (c : List ℕ) (s : SLPState n),
      (reduceModStep φ r c s).2.gates.length ≤ s.gates.length + 3 * r := by
    intro c s
    by_cases hle : c.length ≤ r
    · simp [reduceModStep, hle]
    · simp only [reduceModStep, hle, ↓reduceIte]
      set rest := c.dropLast
      set shift := rest.length - r
      let sf := fun (acc : List ℕ × SLPState n) (idx : ℕ) =>
        if idx < shift then (acc.1 ++ [rest.getD idx 0], acc.2)
        else
          let (cc, s1) := emitConst (φ.getD (idx - shift) 0) acc.2
          let (p, s2') := emitMul cc (c.getLastD 0) s1
          let (d, s3) := emitSub (rest.getD idx 0) p s2'
          (acc.1 ++ [d], s3)
      have hsf : ∀ m, ((List.range m).foldl sf ([], s)).2.gates.length ≤
          s.gates.length + 3 * (m - min m shift) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases h0 : (List.range m).foldl sf ([], s) with ⟨a, s0⟩
          rw [h0] at ih
          dsimp only at ih
          dsimp only [sf]
          split_ifs with hlt
          · exact ih.trans (by omega)
          · simp only [emitSub, emitMul, emitConst, emitGate, List.length_append,
              List.length_singleton]
            omega
      have hfin := hsf rest.length
      have hmin : rest.length - min rest.length shift ≤ r := by
        dsimp [shift]; omega
      exact hfin.trans (by nlinarith)
  have hred_glen : ∀ (fuel : ℕ) (c : List ℕ) (s : SLPState n),
      (reduceModPoly φ r fuel c s).2.gates.length ≤ s.gates.length + fuel * (3 * r) := by
    intro fuel
    induction fuel with
    | zero => intro c s; simp [reduceModPoly]
    | succ fuel ih =>
      intro c s
      by_cases hle : c.length ≤ r
      · simp [reduceModPoly, hle]
      · simp only [reduceModPoly, hle, ↓reduceIte]
        have h1 := hstep_glen c s
        rcases h0 : reduceModStep φ r c s with ⟨c', s'⟩
        rw [h0] at h1
        dsimp only at h1
        have h2 := ih c' s'
        have : (fuel + 1) * (3 * r) = 3 * r + fuel * (3 * r) := by ring
        dsimp only
        omega
  have hred_g := hred_glen (hsPad.length - r) hsPad s2
  rcases hred_eq : reduceModPoly φ r (hsPad.length - r) hsPad s2 with ⟨out, st'⟩
  rw [hred_eq] at hred_b hred_len hred_g
  dsimp only at hred_b hred_len hred_g
  obtain ⟨hpre2, hb2, hdeg2⟩ := hred_b
  dsimp only
  have hglen_tot : st'.gates.length ≤
      st.gates.length + (P.length * (2 * n + 5) + 1 + P.length * (3 * r)) := by
    have hmul : (hsPad.length - r) * (3 * r) ≤ P.length * (3 * r) :=
      Nat.mul_le_mul_right (3 * r) hpad_fuel
    omega
  have hmax : max (max D (3 * n + 1)) (3 * n + 1 + 2 * (hsPad.length - r)) ≤
      max D (3 * n + 1 + 2 * P.length) := by omega
  refine ⟨hpre1.trans (hpre12.trans hpre2), hred_len, hglen_tot, stateBounds_mono hb2 le_rfl hmax,
    fun k hk => ?_⟩
  have hk' := hdeg2 k (by omega)
  exact ⟨hk'.1, hk'.2.trans (by omega)⟩

theorem lineCycFactor_eval {n : ℕ} {R : Type*} [CommRing R] {x : Fin n → R}
    (φ : List ℤ) (r : ℕ) (hr : 1 ≤ r) (ζ : R)
    (hζ : ζ ^ r + ∑ j ∈ Finset.range r, (φ.getD j 0 : R) * ζ ^ j = 0)
    (P : List (Fin n)) (u : ℕ) (st : SLPState n) :
    let (out, st') := lineCycFactor φ r P u st
    st.gates <+: st'.gates ∧
    out.length = r ∧
    ∃ vout : List R, out.length = vout.length ∧
      (∀ k < r, GateVal st' x (out.getD k 0) (vout.getD k 0)) ∧
      ∑ k ∈ Finset.range r, vout.getD k 0 * ζ ^ k = lineEvalFactor x u ζ P := by
  have hr0 : r ≠ 0 := by omega
  simp only [lineCycFactor, hr0, ↓reduceIte]
  let valOf : Fin n → R := fun v => ∑ e ∈ Finset.range n, ((u : R) * x v) ^ e
  have hfold : ∀ (Q : List (Fin n)) (acc : List ℕ) (vacc : List R) (s : SLPState n),
      st.gates <+: s.gates →
      acc.length = vacc.length →
      (∀ k < acc.length, GateVal s x (acc.getD k 0) (vacc.getD k 0)) →
      let (hs, s1) := Q.foldl (fun (a : List ℕ × SLPState n) v =>
        let (hv, s') := hornerPowSum v u a.2; (a.1 ++ [hv], s')) (acc, s)
      s.gates <+: s1.gates ∧
      hs.length = acc.length + Q.length ∧
      ∃ vhs : List R, hs.length = vhs.length ∧
        (∀ k < hs.length, GateVal s1 x (hs.getD k 0) (vhs.getD k 0)) ∧
        (∀ k < acc.length, vhs.getD k 0 = vacc.getD k 0) ∧
        (∀ k < Q.length, (hkl : k < Q.length) →
          vhs.getD (acc.length + k) 0 = valOf (Q[k]'hkl)) := by
    intro Q
    induction Q with
    | nil =>
      intro acc vacc s _ hlen hgv
      exact ⟨List.prefix_refl _, by simp, vacc, hlen, hgv, fun _ _ => rfl,
        fun k hk _ => absurd hk (Nat.not_lt_zero _)⟩
    | cons v Q ih =>
      intro acc vacc s hpre hlen hgv
      have hv := hornerPowSum_eval (R := R) (x := x) v u s
      rcases h1 : hornerPowSum v u s with ⟨hvIdx, s'⟩
      rw [h1] at hv
      obtain ⟨hpre1, hgv1⟩ := hv
      have hgv_app : ∀ k < (acc ++ [hvIdx]).length,
          GateVal s' x ((acc ++ [hvIdx]).getD k 0) ((vacc ++ [valOf v]).getD k 0) := by
        intro k hk
        by_cases hka : k < acc.length
        · rw [List.getD_append _ _ _ _ hka, List.getD_append _ _ _ _ (by omega)]
          exact gateVal_mono hpre1 (hgv k hka)
        · have heq : k = acc.length := by simp at hk; omega
          subst heq
          rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (by omega),
            hlen, Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
          exact hgv1
      have hrec := ih (acc ++ [hvIdx]) (vacc ++ [valOf v]) s' (hpre.trans hpre1)
        (by simp [hlen]) hgv_app
      simp only [List.foldl_cons]
      rw [h1]
      dsimp only
      rcases h2 : Q.foldl _ (acc ++ [hvIdx], s') with ⟨hs, s1⟩
      rw [h2] at hrec
      dsimp only at hrec
      obtain ⟨hpre2, hlen2, vhs, hvlen2, hgv2, hveq_pre, hveq_Q⟩ := hrec
      dsimp only
      refine ⟨hpre1.trans hpre2, ?_, vhs, hvlen2, hgv2, ?_, ?_⟩
      · rw [hlen2, List.length_append, List.length_singleton, List.length_cons]; omega
      · intro k hk
        have := hveq_pre k (by simp; omega)
        rw [this, List.getD_append _ _ _ _ (by omega)]
      · intro k hk hkl
        cases k with
        | zero =>
          have := hveq_pre acc.length (by simp)
          rw [add_zero, this, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self,
            List.getD_cons_zero]
          rfl
        | succ k' =>
          have := hveq_Q k' (by simp at hk; omega) (by simp at hk; omega)
          simp only [List.length_append, List.length_singleton] at this
          rw [show acc.length + (k' + 1) = acc.length + 1 + k' by omega, this]
          rfl
  have hf := hfold P [] [] st (List.prefix_refl _) rfl (fun k hk => absurd hk (Nat.not_lt_zero _))
  have h1_ex : ∃ hs s1, P.foldl (fun a v => let (hv, s') := hornerPowSum v u a.2; (a.1 ++ [hv], s')) ([], st) = (hs, s1) :=
    ⟨_, _, Prod.mk.eta.symm⟩
  rcases h1_ex with ⟨hs, s1, h1⟩
  have h1' : P.foldl (fun a v => (a.1 ++ [(hornerPowSum v u a.2).1], (hornerPowSum v u a.2).2)) ([], st) = (hs, s1) := h1
  rw [h1']
  dsimp only
  rw [h1] at hf
  dsimp only at hf
  obtain ⟨hpre1, hlen1, vhs, hvlen1, hgv1, _, hveq1⟩ := hf
  simp only [List.length_nil, zero_add] at hlen1 hveq1
  have hc0 := gateVal_emitConst (R := R) (x := x) 0 s1
  set c0 := (emitConst 0 s1).1
  set s2 := (emitConst 0 s1).2
  set hsPad := if hs.length < r then hs ++ List.replicate (r - hs.length) c0 else hs
  set vhsPad : List R := if hs.length < r then vhs ++ List.replicate (r - hs.length) 0 else vhs
  have hpad_len : hsPad.length = vhsPad.length := by
    dsimp [hsPad, vhsPad]; split_ifs <;> simp [hvlen1]
  have hpad_ge : r ≤ hsPad.length := by
    dsimp [hsPad]; split_ifs <;> ((try simp only [List.length_append, List.length_replicate]); omega)
  have hpad_le : hsPad.length ≤ r + (hsPad.length - r) := by omega
  have hpad_gv : ∀ k < hsPad.length, GateVal s2 x (hsPad.getD k 0) (vhsPad.getD k 0) := by
    intro k hk
    dsimp only [hsPad, vhsPad] at hk ⊢
    split_ifs at hk ⊢ with hlt
    · by_cases hkh : k < hs.length
      · rw [List.getD_append _ _ _ _ hkh, List.getD_append _ _ _ _ (by omega)]
        exact gateVal_mono hc0.1 (hgv1 k hkh)
      · have hkr : k - hs.length < r - hs.length := by
          simp only [List.length_append, List.length_replicate] at hk; omega
        rw [List.getD_append_right _ _ _ _ (not_lt.1 hkh),
          List.getD_append_right _ _ _ _ (by omega), ← hvlen1,
          List.getD_eq_getElem _ _ (by simp [List.length_replicate]; exact hkr),
          List.getD_eq_getElem _ _ (by simp [List.length_replicate]; exact hkr),
          List.getElem_replicate, List.getElem_replicate]
        simpa using hc0.2
    · exact gateVal_mono hc0.1 (hgv1 k hk)
  have hred := reduceModPoly_spec φ r hr ζ hζ (hsPad.length - r) hsPad vhsPad s2
    hpad_len hpad_ge hpad_le hpad_gv
  rcases hred_eq : reduceModPoly φ r (hsPad.length - r) hsPad s2 with ⟨out, st'⟩
  rw [hred_eq] at hred
  obtain ⟨hpre2, hlen2, _, vout, hvlen2, hgv2, hsum2⟩ := hred
  dsimp only
  refine ⟨hpre1.trans (hc0.1.trans hpre2), hlen2, vout, hvlen2, fun k hk => hgv2 k (by omega), ?_⟩
  rw [← hlen2, hvlen2, hsum2]
  have hpad_sum : ∑ k ∈ Finset.range vhsPad.length, vhsPad.getD k 0 * ζ ^ k =
      ∑ k ∈ Finset.range vhs.length, vhs.getD k 0 * ζ ^ k := by
    dsimp only [vhsPad]
    split_ifs with hlt
    · rw [List.length_append, List.length_replicate, Finset.sum_range_add]
      have hz : ∑ k ∈ Finset.range (r - hs.length),
          (vhs ++ List.replicate (r - hs.length) (0 : R)).getD (vhs.length + k) 0 *
            ζ ^ (vhs.length + k) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkr : k < r - hs.length := Finset.mem_range.1 hk
        rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ (by simp; exact hkr), List.getElem_replicate, zero_mul]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hk)]
    · rfl
  rw [hpad_sum]
  have hline_sum : ∑ k ∈ Finset.range vhs.length, vhs.getD k 0 * ζ ^ k = lineEvalFactor x u ζ P := by
    unfold lineEvalFactor
    have hzip : ∀ (Q : List (Fin n)) (offset : ℕ) (f : ℕ → R),
        (∀ k, (hkl : k < Q.length) → f (offset + k) = valOf (Q[k]'hkl)) →
        ∑ k ∈ Finset.range Q.length, f (offset + k) * ζ ^ (offset + k) =
          (Q.zipIdx offset |>.map fun p => ζ ^ p.2 * ∑ e ∈ Finset.range n, (u : R) ^ e * (x p.1) ^ e).sum := by
      intro Q
      induction Q with
      | nil => intro offset f _; simp
      | cons a Q ih =>
        intro offset f hf
        simp only [List.length_cons, Finset.sum_range_succ', add_zero, List.zipIdx_cons,
          List.map_cons, List.sum_cons]
        have hf0 : f offset = valOf a := hf 0 (by simp)
        have ha : valOf a = ∑ e ∈ Finset.range n, (u : R) ^ e * (x a) ^ e := by
          dsimp [valOf]; refine Finset.sum_congr rfl fun e _ => mul_pow _ _ _
        rw [hf0, ha, mul_comm (valOf a |> fun _ => _)]
        have ih' := ih (offset + 1) f fun k hkl => by
          have h' := hf (k + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at h'
          rwa [show offset + 1 + k = offset + (k + 1) by omega]
        have hsum_eq : ∑ x_1 ∈ Finset.range Q.length, f (offset + (x_1 + 1)) * ζ ^ (offset + (x_1 + 1)) =
            ∑ k ∈ Finset.range Q.length, f (offset + 1 + k) * ζ ^ (offset + 1 + k) := by
          refine Finset.sum_congr rfl fun k _ => ?_; rw [show offset + (k + 1) = offset + 1 + k by omega]
        rw [hsum_eq, ih']
        dsimp [valOf]
        ring_nf
    rw [← hvlen1, hlen1]
    simpa using hzip P 0 (fun k => vhs.getD k 0) fun k hkl => by simpa using hveq1 k hkl hkl
  exact hline_sum

/-- Gate-length bound for `cycSLPMul` without semantic hypotheses. -/
theorem cycSLPMul_gate_len {n : ℕ} (r : ℕ) (φ : List ℤ) (a b : List ℕ) (st : SLPState n)
    (hr : 1 ≤ r) :
    (cycSLPMul r φ a b st).2.gates.length ≤ st.gates.length + (7 * r ^ 2 + 4 * r) := by
  have hr0 : r ≠ 0 := by omega
  simp only [cycSLPMul, hr0, ↓reduceIte]
  set z := (emitConst 0 st).1
  set st0 := (emitConst 0 st).2
  have hst0 : st0.gates.length = st.gates.length + 1 := by simp [st0, emitConst, emitGate]
  let innerStep := fun (k : ℕ) (tAcc : List ℕ × SLPState n) (i : ℕ) =>
    if i ≤ k ∧ k - i < r then
      match emitMul (a.getD i z) (b.getD (k - i) z) tAcc.2 with
      | (p, s') => (tAcc.1 ++ [p], s')
    else tAcc
  have hinner : ∀ (k m : ℕ) (sInit : SLPState n),
      ((List.range m).foldl (innerStep k) ([], sInit)).2.gates.length ≤ sInit.gates.length + m ∧
      ((List.range m).foldl (innerStep k) ([], sInit)).1.length ≤ m := by
    intro k m
    induction m with
    | zero => intro sInit; simp
    | succ m ih =>
      intro sInit
      have ih' := ih sInit
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range m).foldl (innerStep k) ([], sInit) with ⟨ts, s0⟩
      rw [h0] at ih'
      dsimp only at ih'
      dsimp only [innerStep]
      by_cases hc : m ≤ k ∧ k - m < r
      · simp only [hc, and_self, ↓reduceIte, emitMul, emitGate, List.length_append, List.length_singleton]
        omega
      · have hnc : (m ≤ k ∧ k - m < r) = False := eq_false hc
        simp only [hnc, ↓reduceIte]
        exact ⟨ih'.1.trans (by omega), ih'.2.trans (by omega)⟩
  let outerStep := fun (acc : List ℕ × SLPState n) (k : ℕ) =>
    let (terms, sTerms) := (List.range r).foldl (innerStep k) ([], acc.2)
    let (sumIdx, sSum) := emitSum terms sTerms
    (acc.1 ++ [sumIdx], sSum)
  have houter : ∀ M,
      ((List.range M).foldl outerStep ([], st0)).2.gates.length ≤ st0.gates.length + M * (2 * r + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases h0 : (List.range M).foldl outerStep ([], st0) with ⟨conv0, s0⟩
      rw [h0] at ih
      dsimp only at ih
      dsimp only [outerStep]
      have hin := hinner M r s0
      rcases h1 : (List.range r).foldl (innerStep M) ([], s0) with ⟨terms, sTerms⟩
      rw [h1] at hin
      have hsum : (emitSum terms sTerms).2.gates.length ≤ sTerms.gates.length + (terms.length + 1) := by
        cases terms with
        | nil => simp [emitSum, emitConst, emitGate]
        | cons t ts =>
          have hfa : ∀ (l : List ℕ) (idx : ℕ) (s : SLPState n),
              (l.foldl (fun (a : ℕ × SLPState n) j => emitAdd a.1 j a.2) (idx, s)).2.gates.length =
                s.gates.length + l.length := by
            intro l; induction l with
            | nil => intro _ _; simp
            | cons x l ih' =>
              intro idx s
              simp only [List.foldl_cons, List.length_cons]
              rw [ih']
              simp [emitAdd, emitGate]
              omega
          simp [emitSum, hfa, List.length_cons]
          omega
      have hmul_s : (M + 1) * (2 * r + 1) = M * (2 * r + 1) + (2 * r + 1) := by ring
      dsimp only at hin ⊢
      omega
  have hstep_glen : ∀ (c : List ℕ) (s : SLPState n),
      (reduceModStep φ r c s).2.gates.length ≤ s.gates.length + 3 * r := by
    intro c s
    by_cases hle : c.length ≤ r
    · simp [reduceModStep, hle]
    · simp only [reduceModStep, hle, ↓reduceIte]
      set rest := c.dropLast
      set shift := rest.length - r
      let sf := fun (acc : List ℕ × SLPState n) (idx : ℕ) =>
        if idx < shift then (acc.1 ++ [rest.getD idx 0], acc.2)
        else
          let (cc, s1) := emitConst (φ.getD (idx - shift) 0) acc.2
          let (p, s2') := emitMul cc (c.getLastD 0) s1
          let (d, s3) := emitSub (rest.getD idx 0) p s2'
          (acc.1 ++ [d], s3)
      have hsf : ∀ m, ((List.range m).foldl sf ([], s)).2.gates.length ≤
          s.gates.length + 3 * (m - min m shift) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases h0 : (List.range m).foldl sf ([], s) with ⟨a, s0⟩
          rw [h0] at ih
          dsimp only at ih
          dsimp only [sf]; split_ifs with hlt
          · exact ih.trans (by omega)
          · simp only [emitSub, emitMul, emitConst, emitGate, List.length_append,
              List.length_singleton]
            omega
      have hmin : rest.length - min rest.length shift ≤ r := by dsimp [shift]; omega
      exact (hsf rest.length).trans (by nlinarith)
  have hred_glen : ∀ (fuel : ℕ) (c : List ℕ) (s : SLPState n),
      (reduceModPoly φ r fuel c s).2.gates.length ≤ s.gates.length + fuel * (3 * r) := by
    intro fuel; induction fuel with
    | zero => intro c s; simp [reduceModPoly]
    | succ fuel ih =>
      intro c s; by_cases hle : c.length ≤ r
      · simp [reduceModPoly, hle]
      · simp only [reduceModPoly, hle, ↓reduceIte]
        have h1 := hstep_glen c s
        rcases h0 : reduceModStep φ r c s with ⟨c', s'⟩
        rw [h0] at h1
        dsimp only at h1
        have h2 := ih c' s'
        have : (fuel + 1) * (3 * r) = 3 * r + fuel * (3 * r) := by ring
        dsimp only
        omega
  have hc := houter (2 * r - 1)
  rcases hconv_eq : (List.range (2 * r - 1)).foldl outerStep ([], st0) with ⟨conv, st1⟩
  rw [hconv_eq] at hc
  dsimp only at hc
  have hred := hred_glen (r - 1) conv st1
  have hquad : 1 + (2 * r - 1) * (2 * r + 1) + (r - 1) * (3 * r) ≤ 7 * r ^ 2 + 4 * r := by
    have h1a : (2 * r - 1) * (2 * r + 1) ≤ (2 * r) * (2 * r + 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h1b : (2 * r) * (2 * r + 1) = 4 * r ^ 2 + 2 * r := by ring
    have h2a : (r - 1) * (3 * r) ≤ r * (3 * r) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2b : r * (3 * r) = 3 * r ^ 2 := by ring
    omega
  change (reduceModPoly φ r (r - 1) conv st1).2.gates.length ≤ _
  omega

/-- Gate-length bound for `cycSLPProd` without semantic hypotheses. -/
theorem cycSLPProd_gate_len {n : ℕ} (r : ℕ) (φ : List ℤ) (factors : List (List ℕ))
    (st : SLPState n) (hr : 1 ≤ r) :
    (cycSLPProd r φ factors st).2.gates.length ≤
      st.gates.length + 2 + factors.length * (7 * r ^ 2 + 4 * r) := by
  have hr0 : r ≠ 0 := by omega
  simp only [cycSLPProd, hr0, ↓reduceIte]
  set c1 := (emitConst 1 st).1
  set s1 := (emitConst 1 st).2
  set c0 := (emitConst 0 s1).1
  set s2 := (emitConst 0 s1).2
  have hs2 : s2.gates.length = st.gates.length + 2 := by
    simp [s2, s1, emitConst, emitGate]
  have hfold : ∀ (fs : List (List ℕ)) (acc : List ℕ) (s : SLPState n),
      (fs.foldl (fun (a : List ℕ × SLPState n) f => cycSLPMul r φ a.1 f a.2) (acc, s)).2.gates.length ≤
        s.gates.length + fs.length * (7 * r ^ 2 + 4 * r) := by
    intro fs; induction fs with
    | nil => intro acc s; simp
    | cons f fs ih =>
      intro acc s
      simp only [List.foldl_cons, List.length_cons]
      have hm := cycSLPMul_gate_len r φ acc f s hr
      rcases h1 : cycSLPMul r φ acc f s with ⟨acc1, sNext⟩
      rw [h1] at hm
      dsimp only at hm
      have h2 := ih acc1 sNext
      have hmul : (fs.length + 1) * (7 * r ^ 2 + 4 * r) =
          (7 * r ^ 2 + 4 * r) + fs.length * (7 * r ^ 2 + 4 * r) := by ring
      omega
  exact (hfold factors (c1 :: List.replicate (r - 1) c0) s2).trans (by omega)

private theorem cycSLPMul_length {n : ℕ} (r : ℕ) (hr : 1 ≤ r) (φ : List ℤ)
    (a b : List ℕ) (st : SLPState n) :
    (cycSLPMul r φ a b st).1.length = r := by
  have hr0 : r ≠ 0 := by omega
  simp only [cycSLPMul, hr0, ↓reduceIte]
  have houter_len : ∀ (M : ℕ) (init : List ℕ × SLPState n),
      ((List.range M).foldl (fun (acc : List ℕ × SLPState n) (k : ℕ) =>
        let (terms, sTerms) := (List.range r).foldl (fun (tAcc : List ℕ × SLPState n) i =>
          if i ≤ k ∧ k - i < r then
            match emitMul (a.getD i (emitConst 0 st).1) (b.getD (k - i) (emitConst 0 st).1) tAcc.2 with
            | (p, s'') => (tAcc.1 ++ [p], s'')
          else tAcc) ([], acc.2)
        let (sumIdx, sSum) := emitSum terms sTerms
        (acc.1 ++ [sumIdx], sSum)) init).1.length = init.1.length + M := by
    intro M; induction M with
    | zero => intro init; simp
    | succ M ihM =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [List.length_append, List.length_singleton, ihM]
      omega
  have hconv_len := houter_len (2 * r - 1) ([], (emitConst 0 st).2)
  simp only [List.length_nil, zero_add] at hconv_len
  exact reduceModPoly_length φ r (r - 1) _ _ (by rw [hconv_len]; omega) (by rw [hconv_len]; omega)

theorem fThetaCycSLPs_length (n m : ℕ) (hm : 1 ≤ m) (lines : List (List (Fin n))) (u : ℕ) :
    (fThetaCycSLPs n m lines u).length = m.totient := by
  have hr : 1 ≤ m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hr0 : m.totient ≠ 0 := by omega
  simp only [fThetaCycSLPs, hr0, ↓reduceIte, List.length_map]
  set φ := cyclotomicIntPoly m
  have hprod_len : ∀ (fs : List (List ℕ)) (s : SLPState n),
      (cycSLPProd m.totient φ fs s).1.length = m.totient := by
    intro fs s
    simp only [cycSLPProd, hr0, ↓reduceIte]
    have hfl : ∀ (l : List (List ℕ)) (a : List ℕ) (s' : SLPState n),
        a.length = m.totient →
        (l.foldl (fun (p : List ℕ × SLPState n) f => cycSLPMul m.totient φ p.1 f p.2) (a, s')).1.length =
          m.totient := by
      intro l; induction l with
      | nil => intro a s' ha; simpa using ha
      | cons g l ih =>
        intro a s' ha
        simp only [List.foldl_cons]
        exact ih _ _ (cycSLPMul_length m.totient hr φ a g s')
    refine hfl fs _ _ ?_
    simp; omega
  exact hprod_len _ _

theorem fThetaCycSLPs_eval_ring {n m : ℕ} (hm : 1 ≤ m) (lines : List (List (Fin n))) (u : ℕ)
    {R : Type*} [CommRing R] (x : Fin n → R) (ζ : R)
    (hζ : Polynomial.eval ζ (Polynomial.map (Int.castRingHom R) (Polynomial.cyclotomic m ℤ)) = 0) :
    let F := fThetaCycSLPs n m lines u
    ∑ j ∈ Finset.range m.totient, ((F.getD j ⟨[]⟩).eval x) * ζ ^ j =
      (lines.map (lineEvalFactor x u ζ)).prod := by
  have hr : 1 ≤ m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hr0 : m.totient ≠ 0 := by omega
  set φ := cyclotomicIntPoly m
  have hcyc_spec := cyclotomicIntPoly_spec m
  have hζ_poly : ζ ^ m.totient + ∑ j ∈ Finset.range m.totient, (φ.getD j 0 : R) * ζ ^ j = 0 := by
    have hpoly : Polynomial.map (Int.castRingHom R) (intPoly φ) =
        Polynomial.map (Int.castRingHom R) (Polynomial.cyclotomic m ℤ) := by
      rw [intPoly_cyclotomicIntPoly]
    rw [← hpoly, Polynomial.eval_map] at hζ
    have hsum : Polynomial.eval₂ (Int.castRingHom R) ζ (intPoly φ) =
        ∑ j ∈ Finset.range φ.length, (φ.getD j 0 : R) * ζ ^ j := by
      have hdeg : (intPoly φ).support ⊆ Finset.range φ.length := by
        intro j hj
        rw [Finset.mem_range]
        by_contra hge
        have hc : (intPoly φ).coeff j = 0 := by
          rw [coeff_intPoly]; exact List.getD_eq_default _ _ (not_lt.1 hge)
        exact Polynomial.mem_support_iff.1 hj hc
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_subset hdeg fun j _ hj => ?_
      have hc : (intPoly φ).coeff j = 0 := by
        by_contra hc; exact hj (Polynomial.mem_support_iff.2 hc)
      simp [hc]
    have hlast : φ.getD m.totient 0 = 1 := by
      have hlen_m : m.totient = φ.length - 1 := by dsimp [φ]; omega
      rw [hlen_m, ← getLastD_eq_getD φ 0]
      exact hcyc_spec.2
    rw [hsum, show φ.length = m.totient + 1 from hcyc_spec.1, Finset.sum_range_succ, hlast] at hζ
    simpa [add_comm] using hζ
  simp only [fThetaCycSLPs, hr0, ↓reduceIte]
  set st0 : SLPState n := ⟨[]⟩
  let stepL := fun (acc : List (List ℕ) × SLPState n) (P : List (Fin n)) =>
    let (fP, s') := lineCycFactor φ m.totient P u acc.2
    (acc.1 ++ [fP], s')
  have hfold : ∀ (ls : List (List (Fin n))) (acc : List (List ℕ)) (fvals : List (List R)) (s : SLPState n),
      st0.gates <+: s.gates →
      acc.length = fvals.length →
      (∀ t < acc.length, (acc.getD t []).length = m.totient ∧ (fvals.getD t []).length = m.totient ∧
        ∀ k < m.totient, GateVal s x ((acc.getD t []).getD k 0) ((fvals.getD t []).getD k 0)) →
      let (factors, s1) := ls.foldl stepL (acc, s)
      s.gates <+: s1.gates ∧
      factors.length = acc.length + ls.length ∧
      ∃ fvals' : List (List R), factors.length = fvals'.length ∧
        (∀ t < factors.length, (factors.getD t []).length = m.totient ∧ (fvals'.getD t []).length = m.totient ∧
          ∀ k < m.totient, GateVal s1 x ((factors.getD t []).getD k 0) ((fvals'.getD t []).getD k 0)) ∧
        (fvals'.map fun fv => ∑ k ∈ Finset.range m.totient, fv.getD k 0 * ζ ^ k).prod =
          (fvals.map fun fv => ∑ k ∈ Finset.range m.totient, fv.getD k 0 * ζ ^ k).prod *
            (ls.map (lineEvalFactor x u ζ)).prod := by
    intro ls
    induction ls with
    | nil =>
      intro acc fvals s _ hlen hgv
      exact ⟨List.prefix_refl _, by simp, fvals, hlen, hgv, by simp⟩
    | cons P ls ih =>
      intro acc fvals s hpre hlen hgv
      have hP := lineCycFactor_eval (R := R) (x := x) φ m.totient hr ζ hζ_poly P u s
      rcases h1 : lineCycFactor φ m.totient P u s with ⟨fP, s'⟩
      rw [h1] at hP
      obtain ⟨hpre1, hlen1, vP, hvlen1, hgv1, hsum1⟩ := hP
      have hgv_app : ∀ t < (acc ++ [fP]).length,
          ((acc ++ [fP]).getD t []).length = m.totient ∧
          ((fvals ++ [vP]).getD t []).length = m.totient ∧
          ∀ k < m.totient, GateVal s' x (((acc ++ [fP]).getD t []).getD k 0)
            (((fvals ++ [vP]).getD t []).getD k 0) := by
        intro t ht
        by_cases hta : t < acc.length
        · rw [List.getD_append _ _ _ _ hta, List.getD_append _ _ _ _ (by omega)]
          have ht0 := hgv t hta
          exact ⟨ht0.1, ht0.2.1, fun k hk => gateVal_mono hpre1 (ht0.2.2 k hk)⟩
        · have hteq : t = acc.length := by simp at ht; omega
          subst hteq
          rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (by omega),
            hlen, Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
          exact ⟨hlen1, by rw [← hvlen1, hlen1], hgv1⟩
      have hrec := ih (acc ++ [fP]) (fvals ++ [vP]) s' (hpre.trans hpre1) (by simp [hlen]) hgv_app
      simp only [List.foldl_cons]
      dsimp only [stepL]
      rw [h1]
      rcases h2 : ls.foldl stepL (acc ++ [fP], s') with ⟨factors, s1⟩
      rw [h2] at hrec
      obtain ⟨hpre2, hlen2, fvals', hvlen2, hgv2, hprod2⟩ := hrec
      dsimp only
      refine ⟨hpre1.trans hpre2, ?_, fvals', hvlen2, hgv2, ?_⟩
      · rw [hlen2, List.length_append, List.length_singleton, List.length_cons]; omega
      rw [hprod2, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hsum1, List.map_cons, List.prod_cons]
      ring
  have hf := hfold lines [] [] st0 (List.prefix_refl _) rfl (fun t ht => absurd ht (Nat.not_lt_zero _))
  rcases h1 : lines.foldl stepL ([], st0) with ⟨factors, st1⟩
  rw [h1] at hf
  obtain ⟨hpre1, _, fvals', hflen', hgv1, hprod1⟩ := hf
  simp only [List.map_nil, List.prod_nil, one_mul] at hprod1
  have hprod_spec := cycSLPProd_spec (R := R) (x := x) φ m.totient hr ζ hζ_poly factors fvals' st1
    hflen' (fun t ht => by
      have ht' := hgv1 t ht
      exact ⟨ht'.1, ht'.2.1, ht'.2.2⟩)
  rcases h2 : cycSLPProd m.totient φ factors st1 with ⟨out, st2⟩
  rw [h2] at hprod_spec
  obtain ⟨_, hlen_out, _, vout, hvlen_out, hgv2, hsum_out⟩ := hprod_spec
  dsimp only
  have hcongr : ∑ j ∈ Finset.range m.totient, ((out.map fun idx => extractSLP idx st2).getD j ⟨[]⟩).eval x * ζ ^ j =
      ∑ j ∈ Finset.range vout.length, vout.getD j 0 * ζ ^ j := by
    rw [← hvlen_out, hlen_out]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < m.totient := Finset.mem_range.1 hj
    rw [List.getD_eq_getElem _ _ (by simp [hlen_out, hj_lt]), List.getElem_map,
      ← List.getD_eq_getElem out 0 (by omega)]
    rw [eval_extractSLP (hgv2 j (by omega))]
  rw [hcongr, hsum_out, hprod1]

/-- Exact complex evaluation identity for `fThetaCycSLPP`. -/
theorem fThetaCycSLPP_eval (O : GOracle) {n m : ℕ} (hm : 1 ≤ m)
    (lines : List (List (Fin n))) (u : ℕ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (x : Fin n → ℂ) :
    let F := (fThetaCycSLPP n m lines u).run O
    ∑ j ∈ Finset.range m.totient, (F.getD j ⟨[]⟩).eval x * ζ ^ j =
      (lines.map (lineEvalFactor x u ζ)).prod := by
  rw [run_fThetaCycSLPP]
  apply fThetaCycSLPs_eval_ring hm lines u x ζ
  have hcyc : Polynomial.map (Int.castRingHom ℂ) (Polynomial.cyclotomic m ℤ) =
      ∏ z ∈ primitiveRoots m ℂ, (Polynomial.X - Polynomial.C z) := by
    rw [(Polynomial.int_cyclotomic_spec m).1, Polynomial.cyclotomic']
  rw [hcyc, Polynomial.eval_prod]
  exact Finset.prod_eq_zero ((mem_primitiveRoots (Nat.pos_of_ne_zero (by omega))).2 hζ) (by simp)

/-- Relabeling invariance of `fThetaCycSLPP` coordinates. -/
theorem fThetaCycSLPP_eval_relabel (O : GOracle) (n m : ℕ) (lines : List (List (Fin n))) (u : ℕ)
    {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n)) (x : Fin n → R) (j : ℕ) :
    (((fThetaCycSLPP n m lines u).run O).getD j ⟨[]⟩ |>.relabel σ).eval x =
      (((fThetaCycSLPP n m lines u).run O).getD j ⟨[]⟩).eval (x ∘ ⇑σ) :=
  SLP.eval_relabel _ σ x

/-- Cyclic scaling-homomorphism identity for `fThetaCycSLPP` over `ℂ`:
if `g` permutes `lines` by `π` and shifts each line `a` cyclically by `s a`, then
`F_θ(g • x) = ζ^{∑ s_a} F_θ(x)`. -/
theorem fThetaCycSLPP_scaling_hom (O : GOracle) {n m : ℕ} (hm : 1 ≤ m)
    (lines : List (List (Fin n))) (hlen : ∀ P ∈ lines, P.length = m) (u : ℕ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (x : Fin n → ℂ)
    (g : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin lines.length)) (s : Fin lines.length → ℕ)
    (hact : ∀ (a : Fin lines.length) (k : Fin m),
      g (lines[a.1][k.1]'(by rw [hlen _ (List.getElem_mem a.2)]; exact k.2)) =
        lines[(π a).1][(k.1 + s a) % m]'(by rw [hlen _ (List.getElem_mem (π a).2)]; exact Nat.mod_lt _ hm)) :
    let F := (fThetaCycSLPP n m lines u).run O
    (ζ ^ (∑ a : Fin lines.length, s a) *
      ∑ j ∈ Finset.range m.totient, (F.getD j ⟨[]⟩).eval (x ∘ ⇑g) * ζ ^ j =
        ∑ j ∈ Finset.range m.totient, (F.getD j ⟨[]⟩).eval x * ζ ^ j) ∧
    (∑ j ∈ Finset.range m.totient, (F.getD j ⟨[]⟩).eval (x ∘ ⇑g⁻¹) * ζ ^ j =
      ζ ^ (∑ a : Fin lines.length, s a) *
        ∑ j ∈ Finset.range m.totient, (F.getD j ⟨[]⟩).eval x * ζ ^ j) := by
  have hfirst : ∀ (y : Fin n → ℂ),
      ζ ^ (∑ a : Fin lines.length, s a) *
        ∑ j ∈ Finset.range m.totient,
          (((fThetaCycSLPP n m lines u).run O).getD j ⟨[]⟩).eval (y ∘ ⇑g) * ζ ^ j =
        ∑ j ∈ Finset.range m.totient,
          (((fThetaCycSLPP n m lines u).run O).getD j ⟨[]⟩).eval y * ζ ^ j := by
    intro y
    rw [fThetaCycSLPP_eval O hm lines u hζ (y ∘ ⇑g), fThetaCycSLPP_eval O hm lines u hζ y]
    have hprod_fin : ∀ (z : Fin n → ℂ),
        (lines.map (lineEvalFactor z u ζ)).prod =
          ∏ a : Fin lines.length, lineEvalFactor z u ζ (lines[a.1]) := by
      intro z
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hprod_fin (y ∘ ⇑g), hprod_fin y, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    have hfactor : ∀ a : Fin lines.length,
        ζ ^ s a * lineEvalFactor (y ∘ ⇑g) u ζ (lines[a.1]) =
          lineEvalFactor y u ζ (lines[(π a).1]) := by
      intro a
      have ha_len : (lines[a.1]).length = m := hlen _ (List.getElem_mem a.2)
      have hpa_len : (lines[(π a).1]).length = m := hlen _ (List.getElem_mem (π a).2)
      have hv₀ : Fin n := lines[a.1][0]'(by rw [ha_len]; exact hm)
      rw [lineEvalFactor_eq_finset (y ∘ ⇑g) u ζ (lines[a.1]) hv₀,
        lineEvalFactor_eq_finset y u ζ (lines[(π a).1]) hv₀, ha_len, hpa_len]
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      let shiftEq : Fin m ≃ Fin m :=
        { toFun := fun k => ⟨(k.1 + s a) % m, Nat.mod_lt _ hm⟩
          invFun := fun k => ⟨(k.1 + (m - s a % m)) % m, Nat.mod_lt _ hm⟩
          left_inv := fun k => by
            ext; dsimp only
            rw [Nat.mod_add_mod, show k.1 + s a + (m - s a % m) = m * (s a / m) + (k.1 + m) by
              have := Nat.div_add_mod (s a) m; have := Nat.mod_lt (s a) hm; omega,
              Nat.mul_add_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
          right_inv := fun k => by
            ext; dsimp only
            rw [Nat.mod_add_mod, show k.1 + (m - s a % m) + s a = m * (s a / m) + (k.1 + m) by
              have := Nat.div_add_mod (s a) m; have := Nat.mod_lt (s a) hm; omega,
              Nat.mul_add_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt k.2] }
      conv_rhs => rw [← Equiv.sum_comp shiftEq]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : (lines[a.1]).getD k.1 hv₀ = lines[a.1][k.1]'(by rw [ha_len]; exact k.2) :=
        List.getD_eq_getElem _ _ (by rw [ha_len]; exact k.2)
      have hk2 : (lines[(π a).1]).getD ((k.1 + s a) % m) hv₀ =
          lines[(π a).1][(k.1 + s a) % m]'(by rw [hpa_len]; exact Nat.mod_lt _ hm) :=
        List.getD_eq_getElem _ _ (by rw [hpa_len]; exact Nat.mod_lt _ hm)
      dsimp only [shiftEq, Equiv.coe_fn_mk, Function.comp_apply]
      rw [hk1, hk2, hact a k]
      have hpow_mod : ζ ^ s a * ζ ^ k.1 = ζ ^ ((k.1 + s a) % m) := by
        rw [← pow_add, add_comm (s a) k.1]
        have hdm := Nat.div_add_mod (k.1 + s a) m
        conv_lhs => rw [← hdm, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      rw [← mul_assoc, hpow_mod]
    simp_rw [hfactor]
    exact Fintype.prod_equiv π _ _ (fun _ => rfl)
  refine ⟨hfirst x, ?_⟩
  have hsec := hfirst (x ∘ ⇑g⁻¹)
  have hcomp : (x ∘ ⇑g⁻¹) ∘ ⇑g = x := by
    ext v; simp
  rw [hcomp] at hsec
  exact hsec.symm

/-- Nonvanishing witness existence for `fThetaCycSLPP`: for any injective complex root labelling
`ℓ : Fin n → ℂ` and `Nodup` length-`m` lines, there is `u ≤ lines.length * n` with
`∃ j < φ(m), F_j(ℓ) ≠ 0`. -/
theorem fThetaCycSLPP_exists_nonzero_u (O : GOracle) {n m : ℕ} (hm : 1 ≤ m)
    (lines : List (List (Fin n))) (hlen : ∀ P ∈ lines, P.length = m ∧ P.Nodup)
    (ℓ : Fin n → ℂ) (hℓ : Function.Injective ℓ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ u ≤ lines.length * n,
      ∃ j < m.totient, (((fThetaCycSLPP n m lines u).run O).getD j ⟨[]⟩).eval ℓ ≠ 0 := by
  have hr : 1 ≤ m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hex_u : ∃ u ≤ lines.length * n, (lines.map (lineEvalFactor ℓ u ζ)).prod ≠ 0 := by
    by_cases hlines : lines = []
    · subst hlines
      exact ⟨0, Nat.zero_le _, by simp⟩
    · have hm_le_n : m ≤ n := by
        obtain ⟨P₀, hP₀⟩ := List.exists_mem_of_ne_nil lines hlines
        have := (hlen P₀ hP₀)
        simpa [this.1] using this.2.length_le_card
      have hn : 1 ≤ n := le_trans hm hm_le_n
      let linePoly : List (Fin n) → Polynomial ℂ := fun P =>
        ∑ e ∈ Finset.range n,
          Polynomial.C (P.zipIdx.map fun p => ζ ^ p.2 * (ℓ p.1) ^ e).sum * Polynomial.X ^ e
      have heval_poly : ∀ (P : List (Fin n)) (u : ℕ),
          (linePoly P).eval (u : ℂ) = lineEvalFactor ℓ u ζ P := by
        intro P u
        dsimp [linePoly, lineEvalFactor]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hswap : ∀ (L : List (Fin n × ℕ)),
            ∑ e ∈ Finset.range n, (L.map fun p => ζ ^ p.2 * (ℓ p.1) ^ e).sum * (u : ℂ) ^ e =
              (L.map fun p => ζ ^ p.2 * ∑ e ∈ Finset.range n, (u : ℂ) ^ e * (ℓ p.1) ^ e).sum := by
          intro L
          induction L with
          | nil => simp
          | cons p L ih =>
            simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
        exact hswap P.zipIdx
      have hdeg_poly : ∀ P : List (Fin n), (linePoly P).natDegree ≤ n - 1 := by
        intro P
        refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range n) _ fun e he => ?_
        have he_lt : e < n := Finset.mem_range.1 he
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      have hne_poly : ∀ P ∈ lines, linePoly P ≠ 0 := by
        intro P hP hzero
        have ⟨hPlen, hPnodup⟩ := hlen P hP
        let α : Fin m → ℂ := fun k => ℓ (P[k.1]'(by rw [hPlen]; exact k.2))
        have hα_inj : Function.Injective α := by
          intro i j hij
          have hPeq := hℓ hij
          have := hPnodup.get_inj_iff.1 hPeq
          exact Fin.ext (by simpa using congrArg Fin.val this)
        let V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde α
        have hVdet : V.det ≠ 0 := by
          rw [Matrix.det_vandermonde]
          refine Finset.prod_ne_zero_iff.2 fun i _ =>
            Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun heq => ?_
          exact (Finset.mem_Ioi.1 hj).ne' (hα_inj heq)
        have hVt_det : V.transpose.det ≠ 0 := by simpa using hVdet
        let v : Fin m → ℂ := fun k => ζ ^ (k : ℕ)
        have hv_mul : Matrix.mulVec V.transpose v = 0 := by
          ext e
          have he_lt : (e : ℕ) < n := lt_of_lt_of_le e.2 hm_le_n
          have hcoeff : (linePoly P).coeff (e : ℕ) = 0 := by rw [hzero]; simp
          dsimp [linePoly] at hcoeff
          rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
          simp only [Polynomial.lcoeff_apply] at hcoeff
          let term : ℕ → ℂ := fun x =>
            (Polynomial.C (P.zipIdx.map fun (p : Fin n × ℕ) => ζ ^ p.2 * (ℓ p.1) ^ x).sum *
              Polynomial.X ^ x).coeff (e : ℕ)
          have hsingle : ∑ x ∈ Finset.range n, term x =
              (P.zipIdx.map fun (p : Fin n × ℕ) => ζ ^ p.2 * (ℓ p.1) ^ (e : ℕ)).sum := by
            rw [Finset.sum_eq_single (e : ℕ)]
            · dsimp [term]; rw [Polynomial.coeff_C_mul_X_pow]; simp only [↓reduceIte]
            · intro b _ hbe
              dsimp [term]; rw [Polynomial.coeff_C_mul_X_pow]; simp only [hbe.symm, ↓reduceIte]
            · intro hmem; exact absurd (Finset.mem_range.2 he_lt) hmem
          change (∑ x ∈ Finset.range n, term x) = 0 at hcoeff
          rw [hsingle] at hcoeff
          have hzip_fin : ∀ (Q : List (Fin n)) (offset : ℕ),
              (Q.zipIdx offset |>.map fun p => ζ ^ p.2 * (ℓ p.1) ^ (e : ℕ)).sum =
                ∑ k : Fin Q.length, ζ ^ (offset + k.1) * (ℓ (Q[k.1]'k.2)) ^ (e : ℕ) := by
            intro Q
            induction Q with
            | nil => intro offset; simp
            | cons a Q ih =>
              intro offset
              simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
                Fin.sum_univ_succ, Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ,
                List.getElem_cons_succ]
              rw [ih (offset + 1)]
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [show offset + 1 + k.1 = offset + (k.1 + 1) by omega]
          have hsum_eq : (P.zipIdx.map fun p => ζ ^ p.2 * (ℓ p.1) ^ (e : ℕ)).sum =
              ∑ k : Fin m, ζ ^ k.1 * (α k) ^ (e : ℕ) := by
            have := hzip_fin P 0
            simp only [zero_add] at this
            rw [this]
            let eqv : Fin P.length ≃ Fin m := Fin.castOrderIso hPlen |>.toEquiv
            rw [← Equiv.sum_comp eqv]
            refine Finset.sum_congr rfl fun k _ => ?_
            rfl
          rw [hsum_eq] at hcoeff
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, V, v]
          simpa [mul_comm] using hcoeff
        have hv0 : v = 0 := by
          have hunit : IsUnit V.transpose.det := isUnit_iff_ne_zero.2 hVt_det
          calc v = Matrix.mulVec (V.transpose)⁻¹ (Matrix.mulVec V.transpose v) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
            _ = Matrix.mulVec (V.transpose)⁻¹ 0 := by rw [hv_mul]
            _ = 0 := Matrix.mulVec_zero _
        have h0 := congrFun hv0 ⟨0, hm⟩
        simp [v] at h0
      let S : Finset ℂ := (Finset.range (lines.length * n + 1)).image (Nat.cast : ℕ → ℂ)
      let bad : List (Fin n) → Finset ℂ := fun P => S.filter fun z => (linePoly P).eval z = 0
      have hbad_card : ∀ P ∈ lines, (bad P).card ≤ n - 1 := by
        intro P hP
        have hsub : bad P ⊆ (linePoly P).roots.toFinset := by
          intro z hz
          rw [Finset.mem_filter] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (hne_poly P hP)]
          exact hz.2
        exact (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (linePoly P)).trans (hdeg_poly P)))
      have hunion_card : (lines.toFinset.biUnion bad).card ≤ lines.length * n := by
        calc (lines.toFinset.biUnion bad).card
            ≤ ∑ P ∈ lines.toFinset, (bad P).card := Finset.card_biUnion_le
          _ ≤ ∑ P ∈ lines.toFinset, (n - 1) :=
              Finset.sum_le_sum fun P hP => hbad_card P (List.mem_toFinset.1 hP)
          _ = lines.toFinset.card * (n - 1) := by simp
          _ ≤ lines.length * (n - 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le _)
          _ ≤ lines.length * n := Nat.mul_le_mul_left _ (by omega)
      have hS_card : S.card = lines.length * n + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have hne : (S \ lines.toFinset.biUnion bad).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter S (lines.toFinset.biUnion bad)
        have hinter : (S ∩ lines.toFinset.biUnion bad).card ≤ (lines.toFinset.biUnion bad).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨z, hz⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_image] at hz
      obtain ⟨⟨u, hu_range, rfl⟩, hz_not_bad⟩ := hz
      refine ⟨u, by have := Finset.mem_range.1 hu_range; omega, ?_⟩
      have hlist_ne : ∀ (L : List ℂ), (∀ y ∈ L, y ≠ 0) → L.prod ≠ 0 := by
        intro L; induction L with
        | nil => simp
        | cons a L ih =>
          intro h; rw [List.prod_cons]; exact mul_ne_zero (h a (by simp)) (ih fun y hy => h y (by simp [hy]))
      apply hlist_ne
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨P, hP, rfl⟩ := hy
      rw [← heval_poly P u]
      intro hzero
      apply hz_not_bad
      exact Finset.mem_biUnion.2 ⟨P, List.mem_toFinset.2 hP,
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨u, hu_range, rfl⟩, hzero⟩⟩
  obtain ⟨u, hu_le, hu_prod⟩ := hex_u
  refine ⟨u, hu_le, ?_⟩
  by_contra hnone
  push Not at hnone
  have hev := fThetaCycSLPP_eval O hm lines u hζ ℓ
  dsimp only at hev
  have hsum0 : ∑ j ∈ Finset.range m.totient,
      (((fThetaCycSLPP n m lines u).run O).getD j ⟨[]⟩).eval ℓ * ζ ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hnone j (Finset.mem_range.1 hj), zero_mul]
  rw [hsum0] at hev
  exact hu_prod hev.symm

/-- Size, degree, and gate-count bounds for every SLP emitted by `fThetaCycSLPP`. -/
theorem fThetaCycSLPP_measure_le (O : GOracle) {n m : ℕ} (hm : 1 ≤ m)
    (lines : List (List (Fin n))) (hlen : ∀ P ∈ lines, P.length = m) (u : ℕ) :
    ∀ P ∈ (fThetaCycSLPP n m lines u).run O,
      P.gates.length ≤ lines.length * (m * (2 * n + 5) + 1 + 10 * m ^ 2 + 4 * m) + 2 ∧
      P.size ≤ (lines.length * (m * (2 * n + 5) + 1 + 10 * m ^ 2 + 4 * m) + 2) *
        (max (m + 2) (bitLen (u : ℤ)) + 1) ∧
      P.deg ≤ (lines.length + 1) * (3 * n + 1 + 5 * m) + 1 := by
  have hr : 1 ≤ m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hr0 : m.totient ≠ 0 := by omega
  have hr_le : m.totient ≤ m := Nat.totient_le m
  set r := m.totient
  set φ := cyclotomicIntPoly m
  set B := max (m + 2) (bitLen (u : ℤ))
  set Df := 3 * n + 1 + 2 * m
  have h2B : 2 ≤ B := by omega
  have hφ : ∀ j < r, bitLen (φ.getD j 0) ≤ B :=
    fun j _ => (bitLen_coeff_cyclotomicIntPoly_le m j).trans (le_max_left _ _)
  have huB : bitLen (u : ℤ) ≤ B := le_max_right _ _
  let stepL := fun (acc : List (List ℕ) × SLPState n) (P : List (Fin n)) =>
    let (fP, s') := lineCycFactor φ r P u acc.2
    (acc.1 ++ [fP], s')
  have hfold : ∀ (ls : List (List (Fin n))) (acc : List (List ℕ)) (s : SLPState n),
      (∀ P ∈ ls, P.length = m) →
      StateBounds s B Df →
      (∀ f ∈ acc, f.length = r ∧ ∀ k < r, f.getD k 0 < s.gates.length ∧ degAt s (f.getD k 0) ≤ Df) →
      let (factors, s1) := ls.foldl stepL (acc, s)
      s.gates <+: s1.gates ∧
      factors.length = acc.length + ls.length ∧
      s1.gates.length ≤ s.gates.length + ls.length * (m * (2 * n + 5) + 1 + m * (3 * r)) ∧
      StateBounds s1 B Df ∧
      ∀ f ∈ factors, f.length = r ∧ ∀ k < r, f.getD k 0 < s1.gates.length ∧ degAt s1 (f.getD k 0) ≤ Df := by
    intro ls
    induction ls with
    | nil =>
      intro acc s _ hbs hacc
      exact ⟨List.prefix_refl _, by simp, by simp, hbs, hacc⟩
    | cons Q ls ih =>
      intro acc s hls hbs hacc
      have hQlen : Q.length = m := hls Q (by simp)
      have hQ := lineCycFactor_bounds φ r Q u s B Df hr h2B (by omega) hφ huB hbs
      rcases h1 : lineCycFactor φ r Q u s with ⟨fQ, s'⟩
      rw [h1] at hQ
      obtain ⟨hpre1, hlen1, hglen1, hbs1, hdeg1⟩ := hQ
      rw [hQlen] at hglen1 hdeg1 hbs1
      have hmax : max Df (3 * n + 1 + 2 * m) = Df := by simp [Df]
      rw [hmax] at hbs1
      have hacc1 : ∀ f ∈ acc ++ [fQ], f.length = r ∧
          ∀ k < r, f.getD k 0 < s'.gates.length ∧ degAt s' (f.getD k 0) ≤ Df := by
        intro f hf
        simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · have hf0 := hacc f hf
          exact ⟨hf0.1, fun k hk => ⟨Nat.lt_of_lt_of_le (hf0.2 k hk).1 hpre1.length_le,
            by rw [degAt_mono hpre1 (hf0.2 k hk).1]; exact (hf0.2 k hk).2⟩⟩
        · exact ⟨hlen1, hdeg1⟩
      have hrec := ih (acc ++ [fQ]) s' (fun P hP => hls P (by simp [hP])) hbs1 hacc1
      simp only [List.foldl_cons]
      dsimp only [stepL]
      rw [h1]
      dsimp only
      rcases h2 : ls.foldl stepL (acc ++ [fQ], s') with ⟨factors, s1⟩
      rw [h2] at hrec
      obtain ⟨hpre2, hlen2, hglen2, hbs2, hf2⟩ := hrec
      dsimp only
      refine ⟨hpre1.trans hpre2, ?_, ?_, hbs2, hf2⟩
      · rw [hlen2, List.length_append, List.length_singleton, List.length_cons]; omega
      · have hmul : (ls.length + 1) * (m * (2 * n + 5) + 1 + m * (3 * r)) =
            (m * (2 * n + 5) + 1 + m * (3 * r)) + ls.length * (m * (2 * n + 5) + 1 + m * (3 * r)) := by
          ring
        simp only [List.length_cons]
        omega
  set st0 : SLPState n := ⟨[]⟩
  have hb0 : StateBounds st0 B Df :=
    ⟨fun _ h => by simp [st0] at h, fun _ h => by simp [st0, slpScan] at h⟩
  have hf := hfold lines [] st0 hlen hb0 (fun _ h => by simp at h)
  dsimp only at hf
  rcases h1 : lines.foldl stepL ([], st0) with ⟨factors, st1⟩
  rw [h1] at hf
  obtain ⟨_, hflen, hglen1, hbs1, hfac1⟩ := hf
  simp only [List.length_nil, zero_add] at hflen
  have hprod_b := cycSLPProd_bounds r φ B hr h2B hφ factors st1 Df Df hbs1 (by omega) le_rfl hfac1
  have hprod_glen := cycSLPProd_gate_len r φ factors st1 hr
  rcases h2 : cycSLPProd r φ factors st1 with ⟨out, st2⟩
  rw [h2] at hprod_b hprod_glen
  dsimp only at hprod_b hprod_glen
  obtain ⟨_, _, hbs2, _⟩ := hprod_b
  have hst2_glen : st2.gates.length ≤
      lines.length * (m * (2 * n + 5) + 1 + 10 * m ^ 2 + 4 * m) + 2 := by
    have hmul_r1 : m * (3 * r) ≤ 3 * m ^ 2 := by nlinarith
    have hmul_r2 : 7 * r ^ 2 + 4 * r ≤ 7 * m ^ 2 + 4 * m := by nlinarith
    have hst1_le : st1.gates.length ≤ lines.length * (m * (2 * n + 5) + 1 + 3 * m ^ 2) := by
      have hmul1 : lines.length * (m * (2 * n + 5) + 1 + m * (3 * r)) ≤
          lines.length * (m * (2 * n + 5) + 1 + 3 * m ^ 2) :=
        Nat.mul_le_mul_left lines.length (by omega)
      simp only [st0, List.length_nil, zero_add] at hglen1
      exact hglen1.trans hmul1
    have hst2_le : lines.length * (m * (2 * n + 5) + 1 + 3 * m ^ 2) + 2 +
        lines.length * (7 * m ^ 2 + 4 * m) =
        lines.length * (m * (2 * n + 5) + 1 + 10 * m ^ 2 + 4 * m) + 2 := by ring
    have hmul_f : factors.length * (7 * r ^ 2 + 4 * r) ≤ lines.length * (7 * m ^ 2 + 4 * m) := by
      rw [hflen]
      exact Nat.mul_le_mul_left _ hmul_r2
    omega
  have hdeg_tot : max Df (1 + factors.length * (Df + 3 * r)) ≤
      (lines.length + 1) * (3 * n + 1 + 5 * m) + 1 := by
    rw [hflen]
    have hr3 : Df + 3 * r ≤ 3 * n + 1 + 5 * m := by dsimp [Df]; omega
    have hmul : lines.length * (Df + 3 * r) ≤ lines.length * (3 * n + 1 + 5 * m) :=
      Nat.mul_le_mul_left _ hr3
    have hmul2 : (lines.length + 1) * (3 * n + 1 + 5 * m) + 1 =
        lines.length * (3 * n + 1 + 5 * m) + (3 * n + 1 + 5 * m) + 1 := by ring
    dsimp [Df] at hmul ⊢
    omega
  have hbs2' := stateBounds_mono hbs2 le_rfl hdeg_tot
  intro P hP
  rw [run_fThetaCycSLPP] at hP
  have hmem_f : ∃ idx ∈ out, P = extractSLP idx st2 := by
    unfold fThetaCycSLPs at hP
    have hne0 : (m.totient = 0) = False := eq_false hr0
    simp only [hne0, ↓reduceIte] at hP
    change P ∈ (let (factors', st1') := lines.foldl stepL ([], st0)
      let (out', st2') := cycSLPProd r φ factors' st1'
      out'.map fun idx => extractSLP idx st2') at hP
    rw [h1] at hP
    dsimp only at hP
    rw [h2] at hP
    dsimp only at hP
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.1 hP
    exact ⟨idx, hidx, rfl⟩
  obtain ⟨idx, _, rfl⟩ := hmem_f
  have hex := extractSLP_bounds hbs2' idx
  refine ⟨hex.1.trans hst2_glen, hex.2.1.trans (Nat.mul_le_mul_right _ hst2_glen), hex.2.2⟩

/-- Explicit and `PolyB` cost bounds for `fThetaCycSLPP`. -/
theorem fThetaCycSLPP_cost_le {O : GOracle} {K₀ : ℕ}
    (hK₀ : ∀ q, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (n m : ℕ) (lines : List (List (Fin n))) (u : ℕ) :
    (fThetaCycSLPP n m lines u).cost O ≤
      (lines.length * (m + 1) * (n + 1) + bitLen (u : ℤ) + 1) * (K₀ * 3 ^ K₀) := by
  simpa [fThetaCycSLPP] using cost_stepsP hK₀ (lines.length * (m + 1) * (n + 1) + bitLen (u : ℤ) + 1)

theorem fThetaCycSLPP_cost {O : GOracle} (hO : Level0Spec O)
    {B_L B_m B_n B_u : ℕ → ℕ} (hL : PolyB B_L) (hm : PolyB B_m) (hn : PolyB B_n) (hu : PolyB B_u) :
    ∃ K : ℕ, ∀ (X n m : ℕ) (lines : List (List (Fin n))) (u : ℕ),
      lines.length ≤ B_L X → m ≤ B_m X → n ≤ B_n X → u ≤ B_u X →
      (fThetaCycSLPP n m lines u).cost O ≤ K * (X + 2) ^ K := by
  have hB : PolyB fun X => B_L X * (B_m X + 1) * (B_n X + 1) + (B_u X + 1) + 1 :=
    polyB_add (polyB_add (polyB_mul (polyB_mul hL (polyB_add hm (polyB_const 1)))
      (polyB_add hn (polyB_const 1))) (polyB_add hu (polyB_const 1))) (polyB_const 1)
  obtain ⟨K, hK⟩ := cost_stepsP_polyB hO hB
  refine ⟨K, fun X n m lines u h1 h2 h3 h4 => ?_⟩
  have hbit : bitLen (u : ℤ) ≤ u + 1 := by
    unfold bitLen
    simp only [Int.natAbs_natCast]
    exact Nat.succ_le_succ (Nat.size_le.2 Nat.lt_two_pow_self)
  have hmul : lines.length * (m + 1) * (n + 1) ≤ B_L X * (B_m X + 1) * (B_n X + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
  simpa [fThetaCycSLPP] using hK X (lines.length * (m + 1) * (n + 1) + bitLen (u : ℤ) + 1) (by omega)

end FThetaProofs

end FThetaCycSLP


