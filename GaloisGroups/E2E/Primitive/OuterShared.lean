import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.Omega2fSLP.BoseMesner
import GaloisGroups.E2E.Primitive.Omega2fSLP.O6Minus
import GaloisGroups.E2E.Primitive.Omega2fSLP.MProjSLP
import GaloisGroups.E2E.OuterSubs.ChebGoodScan
import GaloisGroups.E2E.NumberTheoryProg.P49Final

/-!
# Shared Algebraic and `K_eig` Ring-SLP Berkowitz Infrastructure

This module provides shared certified infrastructure for the `PhaseC_HA` and `PhaseD_AS` outer
modules (`Tschirnhaus` and `ChebCert` live in sibling `OuterShared/` submodules importing this
file):

1. **Algebraic Preliminaries (`AlgebraicPrelims`)**:
   Monic polynomial construction (`monicPolyOfList`), irreducibility linear independence
   (`linearIndependent_powers_of_irreducible`), and multivariate polynomial equality from integer
   evaluations (`mvPolynomial_eq_of_eval_int_eq`).

2. **`K_eig` Ring-SLP Berkowitz Determinant (`RingSLP`)**:
   Computable DAG operations (`ringSLPZero`, `ringSLPOne`, `ringSLPConst`, `ringSLPAdd`,
   `ringSLPSub`, `ringSLPReduceStep`, `ringSLPMul`, `ringEmitDot`, `ringEmitMatVec`,
   `ringEmitBerkowitzStep`, `ringEmitBerkowitzCharPoly`, `ringEmitBerkowitzDet`,
   `ringEmitLinearEntry`, `ringSLPBerkowitzDet`, `ringSLPBerkowitzDetP`) over
   `ℤ[T] / (ψ(T))` multiplying length-`r` SLP tuples modulo monic `ψ` in `O(r²)` gates per
   ring multiplication and producing `r` pure integer-coefficient SLPs `F₀, …, F_{r-1} : SLP n`
   such that `det M(x) = ∑ j < r, F_j(x) α^j` (avoiding field norms, which lose sign when `r`
   is even). Includes evaluation (`ringSLPBerkowitzDet_eval`), `Ω`-invariance
   (`ringSLPBerkowitzDet_invariant`), `O \ Ω`-anti-invariance
   (`ringSLPBerkowitzDet_antiinvariant`), gate/depth/degree/size bounds
   (`ringSLPBerkowitzDet_measure_le`), and polynomial cost (`ringSLPBerkowitzDetP_cost`).
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.Omega2fSLP

/-! ## Section 1: Algebraic & Polynomial Preliminaries -/

section AlgebraicPrelims

/-- Monic integer polynomial `X^r + ∑ k < r, ψ[k] * X^k` represented by lower-degree
coefficient list `ψ = [ψ_0, ..., ψ_{r-1}]`. -/
noncomputable def monicPolyOfList (ψ : List ℤ) : ℤ[X] :=
  Polynomial.X ^ ψ.length +
    ∑ k ∈ Finset.range ψ.length, Polynomial.C (ψ.getD k 0) * Polynomial.X ^ k

theorem monicPolyOfList_natDegree_le (ψ : List ℤ) :
    (monicPolyOfList ψ).natDegree ≤ ψ.length := by
  unfold monicPolyOfList
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le ψ.length) ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  rw [Finset.mem_range] at hk
  exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le k)).trans (by omega)

theorem monicPolyOfList_monic (ψ : List ℤ) : (monicPolyOfList ψ).Monic := by
  unfold monicPolyOfList
  have hdeg_lt : (∑ k ∈ Finset.range ψ.length,
      Polynomial.C (ψ.getD k 0) * Polynomial.X ^ k).degree <
      (Polynomial.X ^ ψ.length : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe ψ.length)).2 fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk1 : (Polynomial.C (ψ.getD k 0) * Polynomial.X ^ k).degree ≤ (k : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans (by
        rw [Polynomial.degree_X_pow]
        have hc : (Polynomial.C (ψ.getD k 0)).degree ≤ 0 := Polynomial.degree_C_le
        have hc' : (Polynomial.C (ψ.getD k 0)).degree + (k : WithBot ℕ) ≤ 0 + (k : WithBot ℕ) := by
          gcongr
        exact hc'.trans_eq (zero_add _))
    exact hk1.trans_lt (WithBot.coe_lt_coe.2 hk)
  simpa only [add_comm] using
    (Polynomial.monic_X_pow ψ.length).add_of_left hdeg_lt

theorem monicPolyOfList_natDegree (ψ : List ℤ) :
    (monicPolyOfList ψ).natDegree = ψ.length := by
  unfold monicPolyOfList
  have hdeg_lt : (∑ k ∈ Finset.range ψ.length,
      Polynomial.C (ψ.getD k 0) * Polynomial.X ^ k).degree <
      (Polynomial.X ^ ψ.length : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe ψ.length)).2 fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk1 : (Polynomial.C (ψ.getD k 0) * Polynomial.X ^ k).degree ≤ (k : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans (by
        rw [Polynomial.degree_X_pow]
        have hc : (Polynomial.C (ψ.getD k 0)).degree ≤ 0 := Polynomial.degree_C_le
        have hc' : (Polynomial.C (ψ.getD k 0)).degree + (k : WithBot ℕ) ≤ 0 + (k : WithBot ℕ) := by
          gcongr
        exact hc'.trans_eq (zero_add _))
    exact hk1.trans_lt (WithBot.coe_lt_coe.2 hk)
  rw [add_comm, Polynomial.natDegree_add_eq_right_of_degree_lt hdeg_lt, Polynomial.natDegree_X_pow]

theorem aeval_monicPolyOfList_eq {R : Type*} [CommRing R] (ψ : List ℤ) (α : R) :
    Polynomial.aeval α (monicPolyOfList ψ) =
      α ^ ψ.length + ∑ k ∈ Finset.range ψ.length, (ψ.getD k 0 : R) * α ^ k := by
  unfold monicPolyOfList
  simp [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X]

/-- If `ψ : ℤ[X]` is monic and irreducible over `ℚ`, and `α : ℂ` is a root of `ψ`, then
`{1, α, ..., α^{deg ψ - 1}}` is `ℚ`-linearly independent in `ℂ`. -/
theorem linearIndependent_powers_of_irreducible {α : ℂ} (ψ : ℤ[X]) (hψ : ψ.Monic)
    (hirr : Irreducible (ψ.map (Int.castRingHom ℚ))) (hroot : Polynomial.aeval α ψ = 0) :
    LinearIndependent ℚ (fun j : Fin ψ.natDegree => α ^ j.1) := by
  set ψQ : ℚ[X] := ψ.map (Int.castRingHom ℚ)
  have hψQ_mon : ψQ.Monic := hψ.map (Int.castRingHom ℚ)
  have hψQ_deg : ψQ.natDegree = ψ.natDegree := hψ.natDegree_map (Int.castRingHom ℚ)
  have hα_root : Polynomial.aeval α ψQ = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) = Int.castRingHom ℂ := by
      ext1; simp
    rw [hcomp]
    simpa [Polynomial.aeval_def] using hroot
  have hmin : minpoly ℚ α = ψQ :=
    (minpoly.eq_of_irreducible_of_monic hirr hα_root hψQ_mon).symm
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let P : ℚ[X] := ∑ k : Fin ψ.natDegree, Polynomial.C (c k) * Polynomial.X ^ k.1
  by_contra hc_ne
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : ℚ[X] => Polynomial.lcoeff ℚ j.1 p) h0
    simp only [P, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single j] at hcoeff
    · simp only [↓reduceIte] at hcoeff; exact hc_ne hcoeff
    · intro k _ hk; simp [show j.1 ≠ k.1 from Fin.val_ne_of_ne hk.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hP_eval : Polynomial.aeval α P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.smul_def, eq_ratCast] at hc ⊢
    exact hc
  have hP_deg : P.natDegree < ψ.natDegree := by
    have hj_pos : 0 < ψ.natDegree := j.isLt.trans_le' (Nat.zero_le _)
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hj_pos, fun k _ => ?_⟩
    exact ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le k.1)).trans_lt k.isLt
  have hdvd : ψQ ∣ P := by
    rw [← hmin]
    exact minpoly.dvd ℚ α hP_eval
  have hle := Polynomial.natDegree_le_of_dvd hdvd hP_ne
  omega

/-- Two multivariate polynomials over `ℤ` that agree on all integer inputs are identical. -/
theorem mvPolynomial_eq_of_eval_int_eq :
    ∀ {n : ℕ} (P Q : MvPolynomial (Fin n) ℤ),
      (∀ x : Fin n → ℤ, MvPolynomial.eval x P = MvPolynomial.eval x Q) → P = Q
  | 0, P, Q, h => by
    have heval_eq : ∀ R : MvPolynomial (Fin 0) ℤ,
        MvPolynomial.eval Fin.elim0 R = MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X p i => exact Fin.elim0 i
    apply (MvPolynomial.isEmptyAlgEquiv ℤ (Fin 0)).injective
    rw [← heval_eq P, ← heval_eq Q]
    exact h Fin.elim0
  | n + 1, P, Q, h => by
    let e := MvPolynomial.finSuccEquiv ℤ n
    suffices hD : e (P - Q) = 0 by
      have hsub : P - Q = 0 := e.injective (by simpa using hD)
      exact sub_eq_zero.mp hsub
    ext d m
    simp only [Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero]
    have hcoeff : ∀ y : Fin n → ℤ,
        MvPolynomial.eval y ((e (P - Q)).coeff d) = 0 := by
      intro y
      let f : ℤ[X] := (e (P - Q)).map (MvPolynomial.eval y)
      have hf_zero : ∀ z : ℤ, f.eval z = 0 := by
        intro z
        have heval_fin : ∀ R : MvPolynomial (Fin (n + 1)) ℤ,
            ((e R).map (MvPolynomial.eval y)).eval z = MvPolynomial.eval (Fin.cons z y) R := by
          intro R
          let φ : MvPolynomial (Fin (n + 1)) ℤ →+* ℤ :=
            (Polynomial.eval₂RingHom (MvPolynomial.eval y) z).comp (e : MvPolynomial (Fin (n + 1)) ℤ →+* (MvPolynomial (Fin n) ℤ)[X])
          have hφ : φ = MvPolynomial.eval (Fin.cons z y) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [φ, e]
            · intro i
              refine Fin.cases ?_ ?_ i
              · simp [φ, e, MvPolynomial.finSuccEquiv_apply]
              · intro k; simp [φ, e, MvPolynomial.finSuccEquiv_apply]
          have h1 := congrArg (fun f : MvPolynomial (Fin (n + 1)) ℤ →+* ℤ => f R) hφ
          simpa [φ, Polynomial.eval_map] using h1
        dsimp only [f]
        rw [heval_fin (P - Q), map_sub, h (Fin.cons z y), sub_self]
      have hf0 : f = 0 := Polynomial.funext fun z => by simpa using hf_zero z
      have := congrArg (fun p : ℤ[X] => p.coeff d) hf0
      simpa [f] using this
    have hzero := mvPolynomial_eq_of_eval_int_eq ((e (P - Q)).coeff d) 0 fun y => by
      simpa using hcoeff y
    rw [hzero]; rfl

end AlgebraicPrelims

/-! ## Section 2: `K_eig` Ring-SLP Arithmetic & Berkowitz Determinant -/

section RingSLP

/-- Emit a ring zero `(0, ..., 0)` of length `r` in `SLPState n`. -/
def ringSLPZero {n : ℕ} (r : ℕ) (st : SLPState n) : List ℕ × SLPState n :=
  let (z, st1) := emitConst 0 st
  (List.replicate r z, st1)

/-- Emit a ring one `(1, 0, ..., 0)` of length `r` in `SLPState n`. -/
def ringSLPOne {n : ℕ} (r : ℕ) (st : SLPState n) : List ℕ × SLPState n :=
  match r with
  | 0 => ([], st)
  | m + 1 =>
    let (c1, st1) := emitConst 1 st
    let (c0, st2) := emitConst 0 st1
    (c1 :: List.replicate m c0, st2)

/-- Emit a ring integer constant `(c, 0, ..., 0)` of length `r` in `SLPState n`. -/
def ringSLPConst {n : ℕ} (r : ℕ) (c : ℤ) (st : SLPState n) : List ℕ × SLPState n :=
  match r with
  | 0 => ([], st)
  | m + 1 =>
    let (cc, st1) := emitConst c st
    let (c0, st2) := emitConst 0 st1
    (cc :: List.replicate m c0, st2)

/-- Componentwise addition of two length-`r` gate-index tuples in `SLPState n`. -/
def ringSLPAdd {n : ℕ} (a b : List ℕ) (st : SLPState n) : List ℕ × SLPState n :=
  (a.zip b).foldl
    (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
      let res := emitAdd p.1 p.2 acc.2
      (acc.1 ++ [res.1], res.2))
    ([], st)

/-- Componentwise subtraction of two length-`r` gate-index tuples in `SLPState n`. -/
def ringSLPSub {n : ℕ} (a b : List ℕ) (st : SLPState n) : List ℕ × SLPState n :=
  (a.zip b).foldl
    (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
      let res := emitSub p.1 p.2 acc.2
      (acc.1 ++ [res.1], res.2))
    ([], st)

/-- Reduce the top coefficient of `cs` (`cs.length > ψ.length`) using `T^r ≡ -∑ ψ_j T^j`,
dropping the top position and shortening `cs` by `1`. -/
def ringSLPReduceStep {n : ℕ} (ψ : List ℤ) (cs : List ℕ) (st : SLPState n) :
    List ℕ × SLPState n :=
  let r := ψ.length
  if cs.length ≤ r then (cs, st)
  else
    let m := cs.length - 1 - r
    let top := cs.getLastD 0
    let pref := cs.take m
    let mid := (cs.drop m).take r
    let res := (mid.zip ψ).foldl
      (fun (acc : List ℕ × SLPState n) (p : ℕ × ℤ) =>
        let p1 := emitConst p.2 acc.2
        let p2 := emitMul p1.1 top p1.2
        let p3 := emitSub p.1 p2.1 p2.2
        (acc.1 ++ [p3.1], p3.2))
      ([], st)
    (pref ++ res.1, res.2)

/-- Multiply two length-`r` SLP tuples modulo monic `ψ` (`r = ψ.length`) in `O(r²)` gates. -/
def ringSLPMul {n : ℕ} (ψ : List ℤ) (a b : List ℕ) (st : SLPState n) :
    List ℕ × SLPState n :=
  let r := ψ.length
  if r = 0 then ([], st)
  else
    let convRes := (List.range (2 * r - 1)).foldl
      (fun (acc : List ℕ × SLPState n) (k : ℕ) =>
        let pairs := (List.range r).filterMap fun i =>
          if i ≤ k ∧ k - i < r then some (a.getD i 0, b.getD (k - i) 0) else none
        let dotRes := emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2
        (acc.1 ++ [dotRes.1], dotRes.2))
      ([], st)
    (List.range (r - 1)).foldl
      (fun (acc : List ℕ × SLPState n) _ => ringSLPReduceStep ψ acc.1 acc.2)
      convRes

/-- Ring-SLP dot product `∑ j, u[j] * v[j]` in `ℤ[T] / (ψ(T))`. -/
def ringEmitDot {n : ℕ} (ψ : List ℤ) (u v : List (List ℕ)) (st : SLPState n) :
    List ℕ × SLPState n :=
  let z0 := ringSLPZero ψ.length st
  (u.zip v).foldl
    (fun (acc : List ℕ × SLPState n) (p : List ℕ × List ℕ) =>
      let pr := ringSLPMul ψ p.1 p.2 acc.2
      ringSLPAdd acc.1 pr.1 pr.2)
    z0

/-- Ring-SLP matrix-vector product `M *ᵥ v` in `ℤ[T] / (ψ(T))`. -/
def ringEmitMatVec {n : ℕ} (ψ : List ℤ) (M : List (List (List ℕ)))
    (v : List (List ℕ)) (st : SLPState n) : List (List ℕ) × SLPState n :=
  M.foldl
    (fun (acc : List (List ℕ) × SLPState n) row =>
      let d := ringEmitDot ψ row v acc.2
      (acc.1 ++ [d.1], d.2))
    ([], st)

/-- One Berkowitz recursion step over `ℤ[T] / (ψ(T))`. -/
def ringEmitBerkowitzStep {n : ℕ} (ψ : List ℤ) (a : List ℕ)
    (r s : List (List ℕ)) (M' : List (List (List ℕ))) (c : List (List ℕ))
    (st : SLPState n) : List (List ℕ) × SLPState n :=
  let m := r.length
  let qRes := (List.range m).foldl
    (fun (acc : List (List ℕ) × List (List ℕ) × SLPState n) _ =>
      let q := ringEmitDot ψ r acc.2.1 acc.2.2
      let vNext := ringEmitMatVec ψ M' acc.2.1 q.2
      (q.1 :: acc.1, vNext.1, vNext.2))
    ([], s, st)
  let qs := qRes.1.reverse
  let st1 := qRes.2.2
  let c0Res := match c.head? with
    | some idx => (idx, st1)
    | none => ringSLPOne ψ.length st1
  let cTailRes := (List.range (m + 1)).foldl
    (fun (acc : List (List ℕ) × SLPState n) idx0 =>
      let l := idx0 + 1
      let sCur := acc.2
      let t1Res := if l < c.length then (c.getD l [], sCur)
        else ringSLPZero ψ.length sCur
      let acRes := ringSLPMul ψ a (c.getD (l - 1) []) t1Res.2
      let baseRes := ringSLPSub t1Res.1 acRes.1 acRes.2
      let inRes := if l ≥ 2 then
          (List.range (l - 1)).foldl
            (fun (inAcc : List ℕ × SLPState n) j =>
              let qIdx := qs.getD (l - 2 - j) []
              let cIdx := c.getD j []
              let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
              ringSLPSub inAcc.1 prodRes.1 prodRes.2)
            baseRes
        else
          baseRes
      (acc.1 ++ [inRes.1], inRes.2))
    ([], c0Res.2)
  (c0Res.1 :: cTailRes.1, cTailRes.2)

/-- Recursively emit the Berkowitz characteristic polynomial of a `D × D` matrix over
`ℤ[T] / (ψ(T))`. -/
def ringEmitBerkowitzCharPoly {n : ℕ} (ψ : List ℤ) :
    ℕ → List (List (List ℕ)) → SLPState n → List (List ℕ) × SLPState n
  | 0, _, st =>
    let (c0, st1) := ringSLPOne ψ.length st
    ([c0], st1)
  | m + 1, M, st =>
    let (z, st0) := ringSLPZero ψ.length st
    let (a, r, s, M') := splitMat M z
    let (cSub, st1) := ringEmitBerkowitzCharPoly ψ m M' st0
    ringEmitBerkowitzStep ψ a r s M' cSub st1

/-- Emit the Berkowitz determinant of a `D × D` matrix over `ℤ[T] / (ψ(T))`, returning a
length-`r` list of gate indices representing `F₀, ..., F_{r-1}`. -/
def ringEmitBerkowitzDet {n : ℕ} (ψ : List ℤ) (D : ℕ) (M : List (List (List ℕ)))
    (st : SLPState n) : List ℕ × SLPState n :=
  let (coeffs, st1) := ringEmitBerkowitzCharPoly ψ D M st
  let (z0, st1z) := ringSLPZero ψ.length st1
  let cLast := coeffs.getD D z0
  if D % 2 = 0 then (cLast, st1z)
  else
    let (z, st2) := ringSLPZero ψ.length st1z
    ringSLPSub z cLast st2

/-- Emit a length-`r` tuple of linear forms in `SLPState n`. -/
def ringEmitLinearEntry {n : ℕ} (e : List (ℤ × List (ℤ × Fin n))) (st : SLPState n) :
    List ℕ × SLPState n :=
  e.foldl
    (fun (acc : List ℕ × SLPState n) lin =>
      let res := emitLinearEntry lin acc.2
      (acc.1 ++ [res.1], res.2))
    ([], st)

/-- Build `r = ψ.length` pure integer-coefficient SLPs `F₀, ..., F_{r-1} : SLP n` such that
`det M(x) = ∑ j < r, F_j(x) α^j` whenever `ψ(α) = 0`. -/
def ringSLPBerkowitzDet {n : ℕ} (ψ : List ℤ) (D : ℕ)
    (entries : List (List (List (ℤ × List (ℤ × Fin n))))) : List (SLP n) :=
  let matRes := entries.foldl
    (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
      let rRes := row.foldl
        (fun (colAcc : List (List ℕ) × SLPState n) e =>
          let res := ringEmitLinearEntry e colAcc.2
          (colAcc.1 ++ [res.1], res.2))
        ([], rowAcc.2)
      (rowAcc.1 ++ [rRes.1], rRes.2))
    ([], ⟨[]⟩)
  let detRes := ringEmitBerkowitzDet ψ D matRes.1 matRes.2
  let zRes := emitConst 0 detRes.2
  detRes.1.map fun idx => ⟨(emitAdd idx zRes.1 zRes.2).2.gates⟩

/-- `GProg` wrapper building `ringSLPBerkowitzDet ψ D entries` and charging `stepsP` for the
`O((D+1)⁴ (r+1)² + totalTerms)` construction work.

Uncharged local steps:
* `ringSLPBerkowitzDet`: emits `O(D⁴ r² + totalTerms)` `SLPGate`s via list folds (charged by
  `stepsP` right before returning). -/
def ringSLPBerkowitzDetP {n : ℕ} (ψ : List ℤ) (D : ℕ)
    (entries : List (List (List (ℤ × List (ℤ × Fin n))))) : GProg (List (SLP n)) := do
  let totalTerms := (entries.map fun row =>
    (row.map fun e => (e.map fun lin => lin.2.length + 1).sum).sum).sum
  stepsP ((D + 1) ^ 4 * (ψ.length + 1) ^ 2 + totalTerms + 1)
  pure (ringSLPBerkowitzDet ψ D entries)

#assert_computable ringSLPZero ringSLPOne ringSLPConst ringSLPAdd ringSLPSub ringSLPReduceStep
  ringSLPMul ringEmitDot ringEmitMatVec ringEmitBerkowitzStep ringEmitBerkowitzCharPoly
  ringEmitBerkowitzDet ringEmitLinearEntry ringSLPBerkowitzDet ringSLPBerkowitzDetP

end RingSLP

/-! ### Verification of `ringSLPBerkowitzDet` (`eval`, `invariant`, `antiinvariant`, `measure_le`, `cost`) -/

section RingSLPProofs

/-- Ring evaluation of a length-`r` tuple `v : List ℕ` in `st : SLPState n` at `(x, α)`:
`∑ j : Fin r, stVal st x (v.getD j.1 0) * α ^ j.1`. -/
def ringStVal {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (st : SLPState n)
    (x : Fin n → R) (α : R) (v : List ℕ) : R :=
  ∑ j : Fin r, stVal st x (v.getD j.1 0) * α ^ j.1

theorem ringStVal_of_stExt {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) {s₁ s₂ : SLPState n}
    (h : StExt s₁ s₂) (x : Fin n → R) (α : R) {v : List ℕ}
    (hv : ∀ i ∈ v, i < s₁.gates.length) (hlen : v.length = r) :
    ringStVal r s₂ x α v = ringStVal r s₁ x α v := by
  unfold ringStVal
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.1 < v.length := hlen ▸ j.2
  have hmem : v.getD j.1 0 ∈ v := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  rw [stVal_of_stExt h x (hv _ hmem)]

private def maxConstBits (l : List ℤ) : ℕ :=
  (l.map bitLen).foldr max 2

private lemma two_le_maxConstBits (l : List ℤ) : 2 ≤ maxConstBits l := by
  unfold maxConstBits
  induction l with
  | nil => simp
  | cons a l ih => exact le_trans ih (le_max_right _ _)

private lemma bitLen_le_maxConstBits {l : List ℤ} {a : ℤ} (ha : a ∈ l) :
    bitLen a ≤ maxConstBits l := by
  unfold maxConstBits
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | hxs
    · exact le_max_left _ _
    · exact le_trans (ih hxs) (le_max_right _ _)

/-- Gate-constant bit-length extension invariant with per-gate constant bound `B`. -/
private def RingBitsExt {n : ℕ} (B : ℕ) (st st' : SLPState n) : Prop :=
  st.gates.length ≤ st'.gates.length ∧
  (st'.gates.map SLPGate.constBits).sum ≤
    (st.gates.map SLPGate.constBits).sum + B * (st'.gates.length - st.gates.length)

private lemma ringBitsExt_refl {n : ℕ} (B : ℕ) (st : SLPState n) : RingBitsExt B st st :=
  ⟨le_rfl, by simp⟩

private lemma ringBitsExt_trans {n : ℕ} {B : ℕ} {s1 s2 s3 : SLPState n}
    (h12 : RingBitsExt B s1 s2) (h23 : RingBitsExt B s2 s3) : RingBitsExt B s1 s3 := by
  refine ⟨le_trans h12.1 h23.1, ?_⟩
  have hlen1 := h12.1; have hlen2 := h23.1
  have hb1 := h12.2; have hb2 := h23.2
  have hmul : B * (s3.gates.length - s1.gates.length) =
      B * (s2.gates.length - s1.gates.length) + B * (s3.gates.length - s2.gates.length) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

private lemma ringBitsExt_emitGate {n : ℕ} {B : ℕ} {g : SLPGate n} (hg : g.constBits ≤ B)
    (st : SLPState n) : RingBitsExt B st (emitGate g st).2 := by
  refine ⟨by simp [emitGate], ?_⟩
  simp only [emitGate, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    List.length_append, List.length_singleton, Nat.add_sub_cancel_left, mul_one]
  omega

private lemma ringBitsExt_emitConst {n : ℕ} {B : ℕ} (c : ℤ) (hc : bitLen c ≤ B)
    (st : SLPState n) : RingBitsExt B st (emitConst c st).2 :=
  ringBitsExt_emitGate (by simpa [SLPGate.constBits] using hc) st

private lemma ringBitsExt_emitZero {n : ℕ} {B : ℕ} (hB : 2 ≤ B) (st : SLPState n) :
    RingBitsExt B st (emitConst 0 st).2 :=
  ringBitsExt_emitConst 0 (le_trans (by change bitLen 0 ≤ 2; decide) hB) st

private lemma ringBitsExt_emitOne {n : ℕ} {B : ℕ} (hB : 2 ≤ B) (st : SLPState n) :
    RingBitsExt B st (emitConst 1 st).2 :=
  ringBitsExt_emitConst 1 (le_trans (by change bitLen 1 ≤ 2; decide) hB) st

private lemma ringBitsExt_emitAdd {n : ℕ} (B : ℕ) (j k : ℕ) (st : SLPState n) :
    RingBitsExt B st (emitAdd j k st).2 :=
  ringBitsExt_emitGate (by simp [SLPGate.constBits]) st

private lemma ringBitsExt_emitSub {n : ℕ} (B : ℕ) (j k : ℕ) (st : SLPState n) :
    RingBitsExt B st (emitSub j k st).2 :=
  ringBitsExt_emitGate (by simp [SLPGate.constBits]) st

private lemma ringBitsExt_emitMul {n : ℕ} (B : ℕ) (j k : ℕ) (st : SLPState n) :
    RingBitsExt B st (emitMul j k st).2 :=
  ringBitsExt_emitGate (by simp [SLPGate.constBits]) st

private lemma ringBitsExt_emitDot {n : ℕ} {B : ℕ} (hB : 2 ≤ B) (u v : List ℕ) (st : SLPState n) :
    RingBitsExt B st (emitDot u v st).2 := by
  unfold emitDot
  have h0 := ringBitsExt_emitZero hB st
  have hfold : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × SLPState n),
      RingBitsExt B acc.2 (l.foldl (fun (accIdx, s) (a, b) =>
        let (p, s1) := emitMul a b s; emitAdd accIdx p s1) acc).2 := by
    intro l
    induction l with
    | nil => intro acc; exact ringBitsExt_refl B _
    | cons p l ih =>
      intro acc
      simp only [List.foldl_cons]
      exact ringBitsExt_trans
        (ringBitsExt_trans (ringBitsExt_emitMul B p.1 p.2 acc.2) (ringBitsExt_emitAdd B _ _ _))
        (ih _)
  exact ringBitsExt_trans h0 (hfold (u.zip v) _)

theorem ringSLPZero_struct {n : ℕ} (r : ℕ) (st : SLPState n) (B : ℕ) (hB : 2 ≤ B) :
    let (v, st') := ringSLPZero r st
    StExt st st' ∧ RingBitsExt B st st' ∧ v.length = r ∧
    (∀ i ∈ v, i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + 1 ∧
    (∀ i ∈ v, stDeg st' i ≤ 1) := by
  unfold ringSLPZero
  have hze := emitConst_struct 0 st
  have hrb := ringBitsExt_emitZero hB st
  generalize hz_eq : emitConst 0 st = pz; rcases pz with ⟨z, st1⟩; dsimp only
  rw [hz_eq] at hze hrb; dsimp only at hze hrb
  obtain ⟨hze, hzlt, hzlen, hzdeg⟩ := hze
  refine ⟨hze, hrb, List.length_replicate, ?_, by omega, ?_⟩
  · intro i hi; rw [List.eq_of_mem_replicate hi]; exact hzlt
  · intro i hi; rw [List.eq_of_mem_replicate hi, hzdeg]

theorem ringSLPZero_eval {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (st : SLPState n)
    (x : Fin n → R) (α : R) :
    ringStVal r (ringSLPZero r st).2 x α (ringSLPZero r st).1 = 0 := by
  unfold ringSLPZero ringStVal
  dsimp only
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : j.1 < (List.replicate r (emitConst 0 st).1).length := by simp
  rw [List.getD_eq_getElem _ _ hj, List.getElem_replicate, emitConst_eval, Int.cast_zero, zero_mul]

theorem ringSLPOne_struct {n : ℕ} (r : ℕ) (hr : 1 ≤ r) (st : SLPState n) (B : ℕ) (hB : 2 ≤ B) :
    let (v, st') := ringSLPOne r st
    StExt st st' ∧ RingBitsExt B st st' ∧ v.length = r ∧
    (∀ i ∈ v, i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + 2 ∧
    (∀ i ∈ v, stDeg st' i ≤ 1) := by
  rcases r with _ | m
  · omega
  unfold ringSLPOne
  have h1 := emitConst_struct 1 st
  have hrb1 := ringBitsExt_emitOne hB st
  generalize h1_eq : emitConst 1 st = p1; rcases p1 with ⟨c1, st1⟩; dsimp only
  rw [h1_eq] at h1 hrb1; dsimp only at h1 hrb1
  obtain ⟨h1e, h1lt, h1len, h1deg⟩ := h1
  have h0 := emitConst_struct 0 st1
  have hrb0 := ringBitsExt_emitZero hB st1
  generalize h0_eq : emitConst 0 st1 = p0; rcases p0 with ⟨c0, st2⟩; dsimp only
  rw [h0_eq] at h0 hrb0; dsimp only at h0 hrb0
  obtain ⟨h0e, h0lt, h0len, h0deg⟩ := h0
  refine ⟨stExt_trans h1e h0e, ringBitsExt_trans hrb1 hrb0, by simp, ?_, by omega, ?_⟩
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact lt_of_lt_of_le h1lt h0e.length_le
    · rw [List.eq_of_mem_replicate hi]; exact h0lt
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [stDeg_of_stExt h0e h1lt, h1deg]
    · rw [List.eq_of_mem_replicate hi, h0deg]

theorem ringSLPOne_eval {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (hr : 1 ≤ r)
    (st : SLPState n) (x : Fin n → R) (α : R) :
    ringStVal r (ringSLPOne r st).2 x α (ringSLPOne r st).1 = 1 := by
  rcases r with _ | m
  · omega
  unfold ringSLPOne ringStVal
  have h1 := emitConst_struct 1 st
  have h1v := emitConst_eval (R := R) 1 st x
  generalize h1_eq : emitConst 1 st = p1; rcases p1 with ⟨c1, st1⟩; dsimp only
  rw [h1_eq] at h1 h1v; dsimp only at h1 h1v
  have h0 := emitConst_struct 0 st1
  have h0v := emitConst_eval (R := R) 0 st1 x
  generalize h0_eq : emitConst 0 st1 = p0; rcases p0 with ⟨c0, st2⟩; dsimp only
  rw [h0_eq] at h0 h0v; dsimp only at h0 h0v
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero, Fin.val_succ,
    List.getD_cons_succ]
  rw [stVal_of_stExt h0.1 x h1.2.1, h1v, Int.cast_one]
  have htail : ∑ i : Fin m, stVal st2 x ((List.replicate m c0).getD i.1 0) * α ^ (i.1 + 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.1 < (List.replicate m c0).length := by simp
    rw [List.getD_eq_getElem _ _ hi, List.getElem_replicate, h0v, Int.cast_zero, zero_mul]
  rw [htail, add_zero]

theorem ringSLPAdd_struct {n : ℕ} (r : ℕ) (a b : List ℕ) (st : SLPState n) (B : ℕ)
    (ha_len : a.length = r) (hb_len : b.length = r)
    (ha : ∀ i ∈ a, i < st.gates.length) (hb : ∀ i ∈ b, i < st.gates.length)
    (dA dB : ℕ) (hdA : ∀ i ∈ a, stDeg st i ≤ dA) (hdB : ∀ i ∈ b, stDeg st i ≤ dB) :
    let (v, st') := ringSLPAdd a b st
    StExt st st' ∧ RingBitsExt B st st' ∧ v.length = r ∧
    (∀ i ∈ v, i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + r ∧
    (∀ i ∈ v, stDeg st' i ≤ max dA dB + 1) := by
  unfold ringSLPAdd
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st sAcc → RingBitsExt B st sAcc →
      (∀ i ∈ acc, i < sAcc.gates.length) →
      (∀ i ∈ acc, stDeg sAcc i ≤ max dA dB + 1) →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length) →
      (∀ p ∈ ps, stDeg st p.1 ≤ dA ∧ stDeg st p.2 ≤ dB) →
      let res := ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
        let res := emitAdd p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) (acc, sAcc)
      StExt sAcc res.2 ∧ RingBitsExt B sAcc res.2 ∧ res.1.length = acc.length + ps.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ sAcc.gates.length + ps.length ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max dA dB + 1) := by
    intro ps
    induction ps with
    | nil =>
      intro acc sAcc _ _ hacc hdeg _ _
      exact ⟨stExt_refl _, ringBitsExt_refl B _, by simp, hacc, le_rfl, hdeg⟩
    | cons p ps ih =>
      intro acc sAcc hst hrb hacc hdeg hlt hd
      simp only [List.foldl_cons]
      have hp_lt := hlt p List.mem_cons_self
      have hp_d := hd p List.mem_cons_self
      have ha_s := emitAdd_struct p.1 p.2 sAcc
      have hrb_s := ringBitsExt_emitAdd B p.1 p.2 sAcc
      generalize ha_eq : emitAdd p.1 p.2 sAcc = pa; rcases pa with ⟨idx, s1⟩; dsimp only
      rw [ha_eq] at ha_s hrb_s; dsimp only at ha_s hrb_s
      obtain ⟨hae, halt, halen, hadeg⟩ := ha_s
      have hacc1_lt : ∀ i ∈ acc ++ [idx], i < s1.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hae.length_le
        · rw [List.mem_singleton.1 hi]; exact halt
      have hacc1_deg : ∀ i ∈ acc ++ [idx], stDeg s1 i ≤ max dA dB + 1 := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · rw [stDeg_of_stExt hae (hacc i hi)]; exact hdeg i hi
        · rw [List.mem_singleton.1 hi, hadeg,
            stDeg_of_stExt hst hp_lt.1, stDeg_of_stExt hst hp_lt.2]
          exact Nat.add_le_add_right (max_le (hp_d.1.trans (le_max_left _ _))
            (hp_d.2.trans (le_max_right _ _))) 1
      have ih_res := ih (acc ++ [idx]) s1 (stExt_trans hst hae) (ringBitsExt_trans hrb hrb_s)
        hacc1_lt hacc1_deg (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
        (fun q hq => hd q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      refine ⟨stExt_trans hae ih_res.1, ringBitsExt_trans hrb_s ih_res.2.1, ?_,
        ih_res.2.2.2.1, ?_, ih_res.2.2.2.2.2⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega
      · have hlen_ih := ih_res.2.2.2.2.1
        simp only [List.length_cons]
        omega
  have hps_lt : ∀ p ∈ a.zip b, p.1 < st.gates.length ∧ p.2 < st.gates.length := fun p hp =>
    ⟨ha p.1 (List.of_mem_zip hp).1, hb p.2 (List.of_mem_zip hp).2⟩
  have hps_d : ∀ p ∈ a.zip b, stDeg st p.1 ≤ dA ∧ stDeg st p.2 ≤ dB := fun p hp =>
    ⟨hdA p.1 (List.of_mem_zip hp).1, hdB p.2 (List.of_mem_zip hp).2⟩
  have res := hfold (a.zip b) [] st (stExt_refl st) (ringBitsExt_refl B st)
    (by simp) (by simp) hps_lt hps_d
  have hzip_len : (a.zip b).length = r := by rw [List.length_zip, ha_len, hb_len, min_self]
  rw [hzip_len] at res
  exact ⟨res.1, res.2.1, by simpa using res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2⟩

theorem ringSLPAdd_eval {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (a b : List ℕ)
    (st : SLPState n) (ha_len : a.length = r) (hb_len : b.length = r)
    (ha : ∀ i ∈ a, i < st.gates.length) (hb : ∀ i ∈ b, i < st.gates.length)
    (x : Fin n → R) (α : R) :
    ringStVal r (ringSLPAdd a b st).2 x α (ringSLPAdd a b st).1 =
      ringStVal r st x α a + ringStVal r st x α b := by
  unfold ringSLPAdd
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st sAcc → (∀ i ∈ acc, i < sAcc.gates.length) →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length) →
      let res := ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
        let res := emitAdd p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) (acc, sAcc)
      StExt sAcc res.2 ∧ (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.1.length = acc.length + ps.length ∧
      (∀ k : ℕ, k < ps.length →
        stVal res.2 x (res.1.getD (acc.length + k) 0) =
          stVal st x (ps.getD k (0, 0)).1 + stVal st x (ps.getD k (0, 0)).2) := by
    intro ps
    induction ps with
    | nil =>
      intro acc sAcc _ hacc _
      exact ⟨stExt_refl _, hacc, by simp, fun _ hk => by simp at hk⟩
    | cons p ps ih =>
      intro acc sAcc hst hacc hlt
      simp only [List.foldl_cons]
      have hp_lt := hlt p List.mem_cons_self
      have ha_s := emitAdd_struct p.1 p.2 sAcc
      have hev := emitAdd_eval p.1 p.2 sAcc x
      generalize ha_eq : emitAdd p.1 p.2 sAcc = pa; rcases pa with ⟨idx, s1⟩; dsimp only
      rw [ha_eq] at ha_s hev; dsimp only at ha_s hev
      obtain ⟨hae, halt, _, _⟩ := ha_s
      have hacc1_lt : ∀ i ∈ acc ++ [idx], i < s1.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hae.length_le
        · rw [List.mem_singleton.1 hi]; exact halt
      have ih_res := ih (acc ++ [idx]) s1 (stExt_trans hst hae) hacc1_lt
        (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      refine ⟨stExt_trans hae ih_res.1, ih_res.2.1, ?_, ?_⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega
      · intro k hk
        cases k with
        | zero =>
          rw [Nat.add_zero]
          have hmem : idx ∈ acc ++ [idx] := List.mem_append_right _ (List.mem_singleton_self _)
          have hval := stVal_of_stExt ih_res.1 x (hacc1_lt idx hmem)
          have hget : (acc ++ [idx]).getD acc.length 0 = idx := by
            rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          have hpre : (acc ++ [idx]) <+: ((ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
              let res := emitAdd p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) (acc ++ [idx], s1)).1) := by
            clear ih_res hmem hval hget
            suffices H : ∀ (qs : List (ℕ × ℕ)) (a0 : List ℕ) (s0 : SLPState n),
                a0 <+: (qs.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
                  let res := emitAdd p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) (a0, s0)).1 from
              H ps (acc ++ [idx]) s1
            intro qs
            induction qs with
            | nil => intro a0 s0; exact List.prefix_refl _
            | cons q qs ihq =>
              intro a0 s0
              rw [List.foldl_cons]
              exact (List.prefix_append _ _).trans (ihq _ _)
          obtain ⟨tail, htail⟩ := hpre
          rw [← htail, List.getD_append _ _ _ _ (by simp), hget, hval, hev,
            stVal_of_stExt hst x hp_lt.1, stVal_of_stExt hst x hp_lt.2]
          rfl
        | succ k' =>
          have hk' : k' < ps.length := by simpa using hk
          have h1 := ih_res.2.2.2 k' hk'
          simp only [List.length_append, List.length_singleton] at h1
          have hidx : acc.length + (k' + 1) = acc.length + 1 + k' := by omega
          rw [hidx, h1]
          rfl
  have hps_lt : ∀ p ∈ a.zip b, p.1 < st.gates.length ∧ p.2 < st.gates.length := fun p hp =>
    ⟨ha p.1 (List.of_mem_zip hp).1, hb p.2 (List.of_mem_zip hp).2⟩
  have res := hfold (a.zip b) [] st (stExt_refl st) (by simp) hps_lt
  have hzip_len : (a.zip b).length = r := by rw [List.length_zip, ha_len, hb_len, min_self]
  unfold ringStVal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.1 < (a.zip b).length := hzip_len ▸ j.2
  have hget := res.2.2.2 j.1 hj
  simp only [List.length_nil, zero_add] at hget
  have hzip_get : ((a.zip b).getD j.1 (0, 0)) = (a.getD j.1 0, b.getD j.1 0) := by
    have hj_a : j.1 < a.length := ha_len ▸ j.2
    have hj_b : j.1 < b.length := hb_len ▸ j.2
    rw [List.getD_eq_getElem _ _ hj, List.getElem_zip, List.getD_eq_getElem _ _ hj_a,
      List.getD_eq_getElem _ _ hj_b]
  rw [hget, hzip_get, add_mul]

theorem ringSLPSub_struct {n : ℕ} (r : ℕ) (a b : List ℕ) (st : SLPState n) (B : ℕ)
    (ha_len : a.length = r) (hb_len : b.length = r)
    (ha : ∀ i ∈ a, i < st.gates.length) (hb : ∀ i ∈ b, i < st.gates.length)
    (dA dB : ℕ) (hdA : ∀ i ∈ a, stDeg st i ≤ dA) (hdB : ∀ i ∈ b, stDeg st i ≤ dB) :
    let (v, st') := ringSLPSub a b st
    StExt st st' ∧ RingBitsExt B st st' ∧ v.length = r ∧
    (∀ i ∈ v, i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + r ∧
    (∀ i ∈ v, stDeg st' i ≤ max dA dB + 1) := by
  unfold ringSLPSub
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st sAcc → RingBitsExt B st sAcc →
      (∀ i ∈ acc, i < sAcc.gates.length) →
      (∀ i ∈ acc, stDeg sAcc i ≤ max dA dB + 1) →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length) →
      (∀ p ∈ ps, stDeg st p.1 ≤ dA ∧ stDeg st p.2 ≤ dB) →
      let res := ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
        let res := emitSub p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) (acc, sAcc)
      StExt sAcc res.2 ∧ RingBitsExt B sAcc res.2 ∧ res.1.length = acc.length + ps.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ sAcc.gates.length + ps.length ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max dA dB + 1) := by
    intro ps
    induction ps with
    | nil =>
      intro acc sAcc _ _ hacc hdeg _ _
      exact ⟨stExt_refl _, ringBitsExt_refl B _, by simp, hacc, le_rfl, hdeg⟩
    | cons p ps ih =>
      intro acc sAcc hst hrb hacc hdeg hlt hd
      simp only [List.foldl_cons]
      have hp_lt := hlt p List.mem_cons_self
      have hp_d := hd p List.mem_cons_self
      have hs_s := emitSub_struct p.1 p.2 sAcc
      have hrb_s := ringBitsExt_emitSub B p.1 p.2 sAcc
      generalize hs_eq : emitSub p.1 p.2 sAcc = ps1; rcases ps1 with ⟨idx, s1⟩; dsimp only
      rw [hs_eq] at hs_s hrb_s; dsimp only at hs_s hrb_s
      obtain ⟨hse, hslt, hslen, hsdeg⟩ := hs_s
      have hacc1_lt : ∀ i ∈ acc ++ [idx], i < s1.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hse.length_le
        · rw [List.mem_singleton.1 hi]; exact hslt
      have hacc1_deg : ∀ i ∈ acc ++ [idx], stDeg s1 i ≤ max dA dB + 1 := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · rw [stDeg_of_stExt hse (hacc i hi)]; exact hdeg i hi
        · rw [List.mem_singleton.1 hi, hsdeg,
            stDeg_of_stExt hst hp_lt.1, stDeg_of_stExt hst hp_lt.2]
          exact Nat.add_le_add_right (max_le (hp_d.1.trans (le_max_left _ _))
            (hp_d.2.trans (le_max_right _ _))) 1
      have ih_res := ih (acc ++ [idx]) s1 (stExt_trans hst hse) (ringBitsExt_trans hrb hrb_s)
        hacc1_lt hacc1_deg (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
        (fun q hq => hd q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      refine ⟨stExt_trans hse ih_res.1, ringBitsExt_trans hrb_s ih_res.2.1, ?_,
        ih_res.2.2.2.1, ?_, ih_res.2.2.2.2.2⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega
      · have hlen_ih := ih_res.2.2.2.2.1
        simp only [List.length_cons]
        omega
  have hps_lt : ∀ p ∈ a.zip b, p.1 < st.gates.length ∧ p.2 < st.gates.length := fun p hp =>
    ⟨ha p.1 (List.of_mem_zip hp).1, hb p.2 (List.of_mem_zip hp).2⟩
  have hps_d : ∀ p ∈ a.zip b, stDeg st p.1 ≤ dA ∧ stDeg st p.2 ≤ dB := fun p hp =>
    ⟨hdA p.1 (List.of_mem_zip hp).1, hdB p.2 (List.of_mem_zip hp).2⟩
  have res := hfold (a.zip b) [] st (stExt_refl st) (ringBitsExt_refl B st)
    (by simp) (by simp) hps_lt hps_d
  have hzip_len : (a.zip b).length = r := by rw [List.length_zip, ha_len, hb_len, min_self]
  rw [hzip_len] at res
  exact ⟨res.1, res.2.1, by simpa using res.2.2.1, res.2.2.2.1, res.2.2.2.2.1, res.2.2.2.2.2⟩

theorem ringSLPSub_eval {n : ℕ} {R : Type*} [CommRing R] (r : ℕ) (a b : List ℕ)
    (st : SLPState n) (ha_len : a.length = r) (hb_len : b.length = r)
    (ha : ∀ i ∈ a, i < st.gates.length) (hb : ∀ i ∈ b, i < st.gates.length)
    (x : Fin n → R) (α : R) :
    ringStVal r (ringSLPSub a b st).2 x α (ringSLPSub a b st).1 =
      ringStVal r st x α a - ringStVal r st x α b := by
  unfold ringSLPSub
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st sAcc → (∀ i ∈ acc, i < sAcc.gates.length) →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length) →
      let res := ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
        let res := emitSub p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) (acc, sAcc)
      StExt sAcc res.2 ∧ (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.1.length = acc.length + ps.length ∧
      (∀ k : ℕ, k < ps.length →
        stVal res.2 x (res.1.getD (acc.length + k) 0) =
          stVal st x (ps.getD k (0, 0)).1 - stVal st x (ps.getD k (0, 0)).2) := by
    intro ps
    induction ps with
    | nil =>
      intro acc sAcc _ hacc _
      exact ⟨stExt_refl _, hacc, by simp, fun _ hk => by simp at hk⟩
    | cons p ps ih =>
      intro acc sAcc hst hacc hlt
      simp only [List.foldl_cons]
      have hp_lt := hlt p List.mem_cons_self
      have hs_s := emitSub_struct p.1 p.2 sAcc
      have hev := emitSub_eval p.1 p.2 sAcc x
      generalize hs_eq : emitSub p.1 p.2 sAcc = ps1; rcases ps1 with ⟨idx, s1⟩; dsimp only
      rw [hs_eq] at hs_s hev; dsimp only at hs_s hev
      obtain ⟨hse, hslt, _, _⟩ := hs_s
      have hacc1_lt : ∀ i ∈ acc ++ [idx], i < s1.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hse.length_le
        · rw [List.mem_singleton.1 hi]; exact hslt
      have ih_res := ih (acc ++ [idx]) s1 (stExt_trans hst hse) hacc1_lt
        (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      refine ⟨stExt_trans hse ih_res.1, ih_res.2.1, ?_, ?_⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega
      · intro k hk
        cases k with
        | zero =>
          rw [Nat.add_zero]
          have hmem : idx ∈ acc ++ [idx] := List.mem_append_right _ (List.mem_singleton_self _)
          have hval := stVal_of_stExt ih_res.1 x (hacc1_lt idx hmem)
          have hget : (acc ++ [idx]).getD acc.length 0 = idx := by
            rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          have hpre : (acc ++ [idx]) <+: ((ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
              let res := emitSub p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) (acc ++ [idx], s1)).1) := by
            clear ih_res hmem hval hget
            suffices H : ∀ (qs : List (ℕ × ℕ)) (a0 : List ℕ) (s0 : SLPState n),
                a0 <+: (qs.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
                  let res := emitSub p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) (a0, s0)).1 from
              H ps (acc ++ [idx]) s1
            intro qs
            induction qs with
            | nil => intro a0 s0; exact List.prefix_refl _
            | cons q qs ihq =>
              intro a0 s0
              rw [List.foldl_cons]
              exact (List.prefix_append _ _).trans (ihq _ _)
          obtain ⟨tail, htail⟩ := hpre
          rw [← htail, List.getD_append _ _ _ _ (by simp), hget, hval, hev,
            stVal_of_stExt hst x hp_lt.1, stVal_of_stExt hst x hp_lt.2]
          rfl
        | succ k' =>
          have hk' : k' < ps.length := by simpa using hk
          have h1 := ih_res.2.2.2 k' hk'
          simp only [List.length_append, List.length_singleton] at h1
          have hidx : acc.length + (k' + 1) = acc.length + 1 + k' := by omega
          rw [hidx, h1]
          rfl
  have hps_lt : ∀ p ∈ a.zip b, p.1 < st.gates.length ∧ p.2 < st.gates.length := fun p hp =>
    ⟨ha p.1 (List.of_mem_zip hp).1, hb p.2 (List.of_mem_zip hp).2⟩
  have res := hfold (a.zip b) [] st (stExt_refl st) (by simp) hps_lt
  have hzip_len : (a.zip b).length = r := by rw [List.length_zip, ha_len, hb_len, min_self]
  unfold ringStVal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.1 < (a.zip b).length := hzip_len ▸ j.2
  have hget := res.2.2.2 j.1 hj
  simp only [List.length_nil, zero_add] at hget
  have hzip_get : ((a.zip b).getD j.1 (0, 0)) = (a.getD j.1 0, b.getD j.1 0) := by
    have hj_a : j.1 < a.length := ha_len ▸ j.2
    have hj_b : j.1 < b.length := hb_len ▸ j.2
    rw [List.getD_eq_getElem _ _ hj, List.getElem_zip, List.getD_eq_getElem _ _ hj_a,
      List.getD_eq_getElem _ _ hj_b]
  rw [hget, hzip_get, sub_mul]

/-! #### Reduction step and multiplication in `ℤ[T] / (ψ(T))` -/

private lemma stVal_foldl_reduceMid {n : ℕ} {R : Type*} [CommRing R] (top : ℕ) (st0 : SLPState n)
    (htop : top < st0.gates.length) (x : Fin n → R) :
    ∀ (ps : List (ℕ × ℤ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st0 sAcc → (∀ i ∈ acc, i < sAcc.gates.length) →
      (∀ p ∈ ps, p.1 < st0.gates.length) →
      let res := ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℤ) =>
        let p1 := emitConst p.2 acc.2
        let p2 := emitMul p1.1 top p1.2
        let p3 := emitSub p.1 p2.1 p2.2
        (acc.1 ++ [p3.1], p3.2)) (acc, sAcc)
      StExt sAcc res.2 ∧ (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.1.length = acc.length + ps.length ∧
      (∀ k : ℕ, k < ps.length →
        stVal res.2 x (res.1.getD (acc.length + k) 0) =
          stVal st0 x (ps.getD k (0, 0)).1 - ((ps.getD k (0, 0)).2 : R) * stVal st0 x top) := by
  intro ps
  induction ps with
  | nil =>
    intro acc sAcc _ hacc _
    exact ⟨stExt_refl _, hacc, by simp, fun _ hk => by simp at hk⟩
  | cons p ps ih =>
    intro acc sAcc hst hacc hlt
    simp only [List.foldl_cons]
    have hp_lt := hlt p List.mem_cons_self
    have h1 := emitConst_struct p.2 sAcc
    have hev1 := emitConst_eval (R := R) p.2 sAcc x
    generalize h1_eq : emitConst p.2 sAcc = p1; rcases p1 with ⟨cψ, s1⟩; dsimp only
    rw [h1_eq] at h1 hev1; dsimp only at h1 hev1
    obtain ⟨h1e, h1lt, _, _⟩ := h1
    have h2 := emitMul_struct cψ top s1
    have hev2 := emitMul_eval cψ top s1 x
    generalize h2_eq : emitMul cψ top s1 = p2; rcases p2 with ⟨pr, s2⟩; dsimp only
    rw [h2_eq] at h2 hev2; dsimp only at h2 hev2
    obtain ⟨h2e, h2lt, _, _⟩ := h2
    have h3 := emitSub_struct p.1 pr s2
    have hev3 := emitSub_eval p.1 pr s2 x
    generalize h3_eq : emitSub p.1 pr s2 = p3; rcases p3 with ⟨sub, s3⟩; dsimp only
    rw [h3_eq] at h3 hev3; dsimp only at h3 hev3
    obtain ⟨h3e, h3lt, _, _⟩ := h3
    have hs_step : StExt sAcc s3 := stExt_trans h1e (stExt_trans h2e h3e)
    have hacc1_lt : ∀ i ∈ acc ++ [sub], i < s3.gates.length := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · exact lt_of_lt_of_le (hacc i hi) hs_step.length_le
      · rw [List.mem_singleton.1 hi]; exact h3lt
    have ih_res := ih (acc ++ [sub]) s3 (stExt_trans hst hs_step) hacc1_lt
      (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
    dsimp only at ih_res
    refine ⟨stExt_trans hs_step ih_res.1, ih_res.2.1, ?_, ?_⟩
    · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega
    · intro k hk
      cases k with
      | zero =>
        rw [Nat.add_zero]
        have hmem : sub ∈ acc ++ [sub] := List.mem_append_right _ (List.mem_singleton_self _)
        have hval := stVal_of_stExt ih_res.1 x (hacc1_lt sub hmem)
        have hget : (acc ++ [sub]).getD acc.length 0 = sub := by
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
        have hpre : (acc ++ [sub]) <+: ((ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℤ) =>
            let p1 := emitConst p.2 acc.2
            let p2 := emitMul p1.1 top p1.2
            let p3 := emitSub p.1 p2.1 p2.2
            (acc.1 ++ [p3.1], p3.2)) (acc ++ [sub], s3)).1) := by
          clear ih_res hmem hval hget
          suffices H : ∀ (qs : List (ℕ × ℤ)) (a0 : List ℕ) (s0 : SLPState n),
              a0 <+: (qs.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℤ) =>
                let p1 := emitConst p.2 acc.2
                let p2 := emitMul p1.1 top p1.2
                let p3 := emitSub p.1 p2.1 p2.2
                (acc.1 ++ [p3.1], p3.2)) (a0, s0)).1 from H ps (acc ++ [sub]) s3
          intro qs
          induction qs with
          | nil => intro a0 s0; exact List.prefix_refl _
          | cons q qs ihq =>
            intro a0 s0
            rw [List.foldl_cons]
            exact (List.prefix_append _ _).trans (ihq _ _)
        obtain ⟨tail, htail⟩ := hpre
        rw [← htail, List.getD_append _ _ _ _ (by simp), hget, hval, hev3,
          stVal_of_stExt (stExt_trans hst (stExt_trans h1e h2e)) x hp_lt,
          hev2, hev1,
          stVal_of_stExt (stExt_trans hst h1e) x htop]
        rfl
      | succ k' =>
        have hk' : k' < ps.length := by simpa using hk
        have h1' := ih_res.2.2.2 k' hk'
        simp only [List.length_append, List.length_singleton] at h1'
        have hidx : acc.length + (k' + 1) = acc.length + 1 + k' := by omega
        rw [hidx, h1']
        rfl

theorem ringSLPReduceStep_struct {n : ℕ} (ψ : List ℤ) (cs : List ℕ) (st : SLPState n)
    (hgt : ψ.length < cs.length) (hcs : ∀ i ∈ cs, i < st.gates.length)
    (dC : ℕ) (hdC : ∀ i ∈ cs, stDeg st i ≤ dC) :
    let B := maxConstBits ψ
    let (cs', st') := ringSLPReduceStep ψ cs st
    StExt st st' ∧ RingBitsExt B st st' ∧ cs'.length = cs.length - 1 ∧
    (∀ i ∈ cs', i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + 3 * ψ.length ∧
    (∀ i ∈ cs', stDeg st' i ≤ max dC 1 + 2) := by
  intro B
  unfold ringSLPReduceStep
  have hnot : ¬ (cs.length ≤ ψ.length) := by omega
  rw [if_neg hnot]
  dsimp only
  set r := ψ.length
  set m := cs.length - 1 - r
  set top := cs.getLastD 0
  set pref := cs.take m
  set mid := (cs.drop m).take r
  have htop_lt : top < st.gates.length := by
    have hmem : top ∈ cs := by
      dsimp only [top]
      rw [getLastD_eq_getD, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact hcs top hmem
  have htop_deg : stDeg st top ≤ dC := by
    have hmem : top ∈ cs := by
      dsimp only [top]
      rw [getLastD_eq_getD, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    exact hdC top hmem
  have hmid_len : mid.length = r := by
    dsimp only [mid]; rw [List.length_take, List.length_drop]; omega
  have hpref_len : pref.length = m := by
    dsimp only [pref]; rw [List.length_take]; omega
  have hzip_len : (mid.zip ψ).length = r := by
    rw [List.length_zip, hmid_len]; exact min_self r
  have hfold : ∀ (ps : List (ℕ × ℤ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st sAcc → RingBitsExt B st sAcc →
      (∀ i ∈ acc, i < sAcc.gates.length) →
      (∀ i ∈ acc, stDeg sAcc i ≤ max dC 1 + 2) →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ stDeg st p.1 ≤ dC ∧ p.2 ∈ ψ) →
      let res := ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℤ) =>
        let p1 := emitConst p.2 acc.2
        let p2 := emitMul p1.1 top p1.2
        let p3 := emitSub p.1 p2.1 p2.2
        (acc.1 ++ [p3.1], p3.2)) (acc, sAcc)
      StExt sAcc res.2 ∧ RingBitsExt B sAcc res.2 ∧ res.1.length = acc.length + ps.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ sAcc.gates.length + 3 * ps.length ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max dC 1 + 2) := by
    intro ps
    induction ps with
    | nil =>
      intro acc sAcc _ _ hacc hdeg _
      exact ⟨stExt_refl _, ringBitsExt_refl B _, by simp, hacc, le_rfl, hdeg⟩
    | cons p ps ih =>
      intro acc sAcc hst hrb hacc hdeg hps
      simp only [List.foldl_cons]
      obtain ⟨hp1_lt, hp1_d, hp2_mem⟩ := hps p List.mem_cons_self
      have h1 := emitConst_struct p.2 sAcc
      have hrb1 := ringBitsExt_emitConst p.2 (bitLen_le_maxConstBits hp2_mem) sAcc
      generalize h1_eq : emitConst p.2 sAcc = p1; rcases p1 with ⟨cψ, s1⟩; dsimp only
      rw [h1_eq] at h1 hrb1; dsimp only at h1 hrb1
      obtain ⟨h1e, h1lt, h1len, h1deg⟩ := h1
      have h2 := emitMul_struct cψ top s1
      have hrb2 := ringBitsExt_emitMul B cψ top s1
      generalize h2_eq : emitMul cψ top s1 = p2; rcases p2 with ⟨pr, s2⟩; dsimp only
      rw [h2_eq] at h2 hrb2; dsimp only at h2 hrb2
      obtain ⟨h2e, h2lt, h2len, h2deg⟩ := h2
      have h3 := emitSub_struct p.1 pr s2
      have hrb3 := ringBitsExt_emitSub B p.1 pr s2
      generalize h3_eq : emitSub p.1 pr s2 = p3; rcases p3 with ⟨sub, s3⟩; dsimp only
      rw [h3_eq] at h3 hrb3; dsimp only at h3 hrb3
      obtain ⟨h3e, h3lt, h3len, h3deg⟩ := h3
      have hs_step : StExt sAcc s3 := stExt_trans h1e (stExt_trans h2e h3e)
      have hrb_step : RingBitsExt B sAcc s3 := ringBitsExt_trans hrb1 (ringBitsExt_trans hrb2 hrb3)
      have hacc1_lt : ∀ i ∈ acc ++ [sub], i < s3.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hs_step.length_le
        · rw [List.mem_singleton.1 hi]; exact h3lt
      have hacc1_deg : ∀ i ∈ acc ++ [sub], stDeg s3 i ≤ max dC 1 + 2 := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · rw [stDeg_of_stExt hs_step (hacc i hi)]; exact hdeg i hi
        · rw [List.mem_singleton.1 hi, h3deg, stDeg_of_stExt (stExt_trans hst (stExt_trans h1e h2e)) hp1_lt,
            h2deg, h1deg, stDeg_of_stExt (stExt_trans hst h1e) htop_lt]
          omega
      have ih_res := ih (acc ++ [sub]) s3 (stExt_trans hst hs_step) (ringBitsExt_trans hrb hrb_step)
        hacc1_lt hacc1_deg (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      refine ⟨stExt_trans hs_step ih_res.1, ringBitsExt_trans hrb_step ih_res.2.1, ?_,
        ih_res.2.2.2.1, ?_, ih_res.2.2.2.2.2⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega
      · have hlen_ih := ih_res.2.2.2.2.1
        simp only [List.length_cons]
        omega
  have hps : ∀ p ∈ mid.zip ψ, p.1 < st.gates.length ∧ stDeg st p.1 ≤ dC ∧ p.2 ∈ ψ := by
    intro p hp
    have hmem := List.of_mem_zip hp
    have hmem_cs : p.1 ∈ cs :=
      List.mem_of_mem_drop (List.mem_of_mem_take hmem.1)
    exact ⟨hcs p.1 hmem_cs, hdC p.1 hmem_cs, hmem.2⟩
  have res := hfold (mid.zip ψ) [] st (stExt_refl st) (ringBitsExt_refl B st)
    (by simp) (by simp) hps
  rw [hzip_len] at res
  obtain ⟨hst_ext, hrb_ext, hnew_len, hnew_lt, hgates_le, hnew_deg⟩ := res
  simp only [List.length_nil, zero_add] at hnew_len
  refine ⟨hst_ext, hrb_ext, ?_, ?_, hgates_le, ?_⟩
  · rw [List.length_append, hpref_len, hnew_len]; omega
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact lt_of_lt_of_le (hcs i (List.mem_of_mem_take hi)) hst_ext.length_le
    · exact hnew_lt i hi
  · intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · rw [stDeg_of_stExt hst_ext (hcs i (List.mem_of_mem_take hi))]
      exact (hdC i (List.mem_of_mem_take hi)).trans (by omega)
    · exact hnew_deg i hi

theorem ringSLPReduceStep_eval {n : ℕ} {R : Type*} [CommRing R] (ψ : List ℤ) (cs : List ℕ)
    (st : SLPState n) (hgt : ψ.length < cs.length) (hcs : ∀ i ∈ cs, i < st.gates.length)
    (x : Fin n → R) (α : R) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) :
    let (cs', st') := ringSLPReduceStep ψ cs st
    (∑ i : Fin cs'.length, stVal st' x (cs'.getD i.1 0) * α ^ i.1) =
      ∑ i : Fin cs.length, stVal st x (cs.getD i.1 0) * α ^ i.1 := by
  unfold ringSLPReduceStep
  have hnot : ¬ (cs.length ≤ ψ.length) := by omega
  rw [if_neg hnot]
  dsimp only
  set r := ψ.length
  set m := cs.length - 1 - r
  set top := cs.getLastD 0
  set pref := cs.take m
  set mid := (cs.drop m).take r
  have htop_mem : top ∈ cs := by
    dsimp only [top]
    rw [getLastD_eq_getD, List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have htop_lt : top < st.gates.length := hcs top htop_mem
  have hmid_len : mid.length = r := by
    dsimp only [mid]
    rw [List.length_take, List.length_drop]
    omega
  have hpref_len : pref.length = m := by
    dsimp only [pref]
    rw [List.length_take]
    omega
  have hzip_len : (mid.zip ψ).length = r := by
    rw [List.length_zip, hmid_len]
    exact min_self r
  have hfold := stVal_foldl_reduceMid top st htop_lt x (mid.zip ψ) [] st (stExt_refl st)
    (by simp) (fun p hp => hcs p.1 (List.mem_of_mem_drop (List.mem_of_mem_take (List.of_mem_zip hp).1)))
  generalize hres_eq : (mid.zip ψ).foldl _ ([], st) = pres
  rcases pres with ⟨newMid, stFin⟩
  rw [hres_eq] at hfold
  dsimp only at hfold ⊢
  obtain ⟨hst_ext, _, hnew_len, hnew_val⟩ := hfold
  simp only [List.length_nil, zero_add, hzip_len] at hnew_len hnew_val
  have hlen_eq : (pref ++ newMid).length = m + r := by rw [List.length_append, hpref_len, hnew_len]
  have hcs_len : cs.length = (m + r) + 1 := by omega
  -- Split LHS at `m + r` using `Fin.sum_univ_add`
  have hsum_lhs : (∑ i : Fin (pref ++ newMid).length, stVal stFin x ((pref ++ newMid).getD i.1 0) * α ^ i.1) =
      (∑ i : Fin m, stVal st x (cs.getD i.1 0) * α ^ i.1) +
      ∑ j : Fin r, (stVal st x (cs.getD (m + j.1) 0) - (ψ.getD j.1 0 : R) * stVal st x top) * α ^ (m + j.1) := by
    let e : Fin m ⊕ Fin r ≃ Fin (pref ++ newMid).length :=
      finSumFinEquiv.trans (Fin.castOrderIso hlen_eq.symm).toEquiv
    rw [Fintype.sum_equiv e.symm
      (fun i => stVal stFin x ((pref ++ newMid).getD i.1 0) * α ^ i.1)
      (fun z => stVal stFin x ((pref ++ newMid).getD (e z).1 0) * α ^ (e z).1)
      (fun i => by simp), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have he_val : (e (Sum.inl i)).1 = i.1 := by simp [e]
      have hi_pref : i.1 < pref.length := by rw [hpref_len]; exact i.2
      have hi_cs : i.1 < cs.length := by omega
      rw [he_val, List.getD_append _ _ _ _ hi_pref]
      have hmem_pref : pref.getD i.1 0 ∈ cs := by
        rw [List.getD_eq_getElem _ _ hi_pref]
        exact List.mem_of_mem_take (List.getElem_mem hi_pref)
      rw [stVal_of_stExt hst_ext x (hcs _ hmem_pref)]
      have hget_pref : pref.getD i.1 0 = cs.getD i.1 0 := by
        dsimp only [pref]
        rw [List.getD_eq_getElem _ _ hi_pref, List.getElem_take, List.getD_eq_getElem _ _ hi_cs]
      rw [hget_pref]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have he_val : (e (Sum.inr j)).1 = m + j.1 := by simp [e]
      have hj_new : j.1 < newMid.length := by rw [hnew_len]; exact j.2
      have hj_mid : j.1 < mid.length := by rw [hmid_len]; exact j.2
      have hj_psi : j.1 < ψ.length := j.2
      rw [he_val, List.getD_append_right _ _ _ _ (by omega), hpref_len, Nat.add_sub_cancel_left,
        hnew_val j.1 j.2]
      have hzip_get : (mid.zip ψ).getD j.1 (0, 0) = (mid.getD j.1 0, ψ.getD j.1 0) := by
        rw [List.getD_eq_getElem _ _ (by rw [hzip_len]; exact j.2), List.getElem_zip,
          List.getD_eq_getElem _ _ hj_mid, List.getD_eq_getElem _ _ hj_psi]
      have hmid_get : mid.getD j.1 0 = cs.getD (m + j.1) 0 := by
        dsimp only [mid]
        rw [List.getD_eq_getElem _ _ hj_mid, List.getElem_take, List.getElem_drop,
          List.getD_eq_getElem _ _ (by omega)]
      rw [hzip_get, hmid_get]
  -- Split RHS at `m + r` and `m`
  have hsum_rhs : (∑ i : Fin cs.length, stVal st x (cs.getD i.1 0) * α ^ i.1) =
      (∑ i : Fin m, stVal st x (cs.getD i.1 0) * α ^ i.1) +
      (∑ j : Fin r, stVal st x (cs.getD (m + j.1) 0) * α ^ (m + j.1)) +
      stVal st x top * α ^ (m + r) := by
    let e1 : Fin (m + r) ⊕ Fin 1 ≃ Fin cs.length :=
      finSumFinEquiv.trans (Fin.castOrderIso hcs_len.symm).toEquiv
    rw [Fintype.sum_equiv e1.symm
      (fun i => stVal st x (cs.getD i.1 0) * α ^ i.1)
      (fun z => stVal st x (cs.getD (e1 z).1 0) * α ^ (e1 z).1)
      (fun i => by simp), Fintype.sum_sum_type]
    have hlast : ∑ z : Fin 1, stVal st x (cs.getD (e1 (Sum.inr z)).1 0) * α ^ (e1 (Sum.inr z)).1 =
        stVal st x top * α ^ (m + r) := by
      rw [Fin.sum_univ_one]
      have he_val : (e1 (Sum.inr 0)).1 = m + r := by simp [e1]
      rw [he_val]
      have htop_eq : top = cs.getD (m + r) 0 := by
        dsimp only [top]; rw [getLastD_eq_getD]; congr 1; omega
      rw [htop_eq]
    rw [hlast]
    congr 1
    let e2 : Fin m ⊕ Fin r ≃ Fin (m + r) := finSumFinEquiv
    rw [Fintype.sum_equiv e2.symm
      (fun i => stVal st x (cs.getD (e1 (Sum.inl i)).1 0) * α ^ (e1 (Sum.inl i)).1)
      (fun z => stVal st x (cs.getD (e1 (Sum.inl (e2 z))).1 0) * α ^ (e1 (Sum.inl (e2 z))).1)
      (fun i => by simp), Fintype.sum_sum_type]
    congr 1
  rw [hsum_lhs, hsum_rhs]
  have hα_eq : α ^ r + ∑ j : Fin r, (ψ.getD j.1 0 : R) * α ^ j.1 = 0 := by
    rw [aeval_monicPolyOfList_eq] at hα
    simpa [r, Fin.sum_univ_def, Finset.sum_range] using hα
  have hdiff : (∑ j : Fin r, (stVal st x (cs.getD (m + j.1) 0) - (ψ.getD j.1 0 : R) * stVal st x top) * α ^ (m + j.1)) =
      (∑ j : Fin r, stVal st x (cs.getD (m + j.1) 0) * α ^ (m + j.1)) -
      stVal st x top * α ^ m * ∑ j : Fin r, (ψ.getD j.1 0 : R) * α ^ j.1 := by
    have hsub : ∀ j : Fin r,
        (stVal st x (cs.getD (m + j.1) 0) - (ψ.getD j.1 0 : R) * stVal st x top) * α ^ (m + j.1) =
        stVal st x (cs.getD (m + j.1) 0) * α ^ (m + j.1) -
        stVal st x top * α ^ m * ((ψ.getD j.1 0 : R) * α ^ j.1) := fun j => by
      rw [pow_add]; ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdiff]
  have hneg : - (∑ j : Fin r, (ψ.getD j.1 0 : R) * α ^ j.1) = α ^ r :=
    neg_eq_of_add_eq_zero_left hα_eq
  calc (∑ i : Fin m, stVal st x (cs.getD i.1 0) * α ^ i.1) +
        ((∑ j : Fin r, stVal st x (cs.getD (m + j.1) 0) * α ^ (m + j.1)) -
          stVal st x top * α ^ m * ∑ j : Fin r, (ψ.getD j.1 0 : R) * α ^ j.1)
      = (∑ i : Fin m, stVal st x (cs.getD i.1 0) * α ^ i.1) +
        (∑ j : Fin r, stVal st x (cs.getD (m + j.1) 0) * α ^ (m + j.1)) +
        stVal st x top * α ^ m * (- ∑ j : Fin r, (ψ.getD j.1 0 : R) * α ^ j.1) := by ring
    _ = _ := by rw [hneg, mul_assoc, ← pow_add]

theorem ringSLPMul_struct {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (a b : List ℕ)
    (st : SLPState n) (ha_len : a.length = ψ.length) (hb_len : b.length = ψ.length)
    (ha : ∀ i ∈ a, i < st.gates.length) (hb : ∀ i ∈ b, i < st.gates.length)
    (dA dB : ℕ) (hdA : ∀ i ∈ a, stDeg st i ≤ dA) (hdB : ∀ i ∈ b, stDeg st i ≤ dB) :
    let r := ψ.length
    let B := maxConstBits ψ
    let (v, st') := ringSLPMul ψ a b st
    StExt st st' ∧ RingBitsExt B st st' ∧ v.length = r ∧
    (∀ i ∈ v, i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + 9 * r ^ 2 ∧
    (∀ i ∈ v, stDeg st' i ≤ max 1 (dA + dB) + 3 * r) := by
  intro r B
  have hB2 : 2 ≤ B := two_le_maxConstBits ψ
  unfold ringSLPMul
  have hr0 : r ≠ 0 := by omega
  rw [if_neg hr0]
  dsimp only
  -- Phase 1: convolution fold
  have hconv_fold : ∀ (ks : List ℕ) (acc : List ℕ × SLPState n),
      StExt st acc.2 → RingBitsExt B st acc.2 →
      (∀ i ∈ acc.1, i < acc.2.gates.length) →
      (∀ i ∈ acc.1, stDeg acc.2 i ≤ max 1 (dA + dB) + r) →
      let res := ks.foldl (fun (acc : List ℕ × SLPState n) (k : ℕ) =>
        let pairs := (List.range r).filterMap fun i =>
          if i ≤ k ∧ k - i < r then some (a.getD i 0, b.getD (k - i) 0) else none
        let dotRes := emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2
        (acc.1 ++ [dotRes.1], dotRes.2)) acc
      StExt acc.2 res.2 ∧ RingBitsExt B acc.2 res.2 ∧ res.1.length = acc.1.length + ks.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ acc.2.gates.length + ks.length * (2 * r + 1) ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max 1 (dA + dB) + r) := by
    intro ks
    induction ks with
    | nil =>
      intro acc _ _ hlt hd
      exact ⟨stExt_refl _, ringBitsExt_refl B _, by simp, hlt, by simp, hd⟩
    | cons k ks ih =>
      intro acc hst hrb hlt hd
      simp only [List.foldl_cons]
      set pairs := (List.range r).filterMap fun i =>
        if i ≤ k ∧ k - i < r then some (a.getD i 0, b.getD (k - i) 0) else none
      have hp_len : pairs.length ≤ r := by
        dsimp only [pairs]
        exact (List.length_filterMap_le _ _).trans (by simp)
      have hfst_lt : ∀ i ∈ pairs.map Prod.fst, i < acc.2.gates.length := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        rw [List.mem_range] at hj
        split_ifs at hif with hc
        cases hif
        have hmem : a.getD j 0 ∈ a := by
          rw [List.getD_eq_getElem _ _ (by rw [ha_len]; exact hj)]; exact List.getElem_mem _
        exact lt_of_lt_of_le (ha _ hmem) hst.length_le
      have hsnd_lt : ∀ i ∈ pairs.map Prod.snd, i < acc.2.gates.length := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        split_ifs at hif with hc
        cases hif
        have hmem : b.getD (k - j) 0 ∈ b := by
          rw [List.getD_eq_getElem _ _ (by rw [hb_len]; exact hc.2)]; exact List.getElem_mem _
        exact lt_of_lt_of_le (hb _ hmem) hst.length_le
      have hfst_deg : ∀ i ∈ pairs.map Prod.fst, stDeg acc.2 i ≤ dA := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        rw [List.mem_range] at hj
        split_ifs at hif with hc
        cases hif
        have hmem : a.getD j 0 ∈ a := by
          rw [List.getD_eq_getElem _ _ (by rw [ha_len]; exact hj)]; exact List.getElem_mem _
        rw [stDeg_of_stExt hst (ha _ hmem)]; exact hdA _ hmem
      have hsnd_deg : ∀ i ∈ pairs.map Prod.snd, stDeg acc.2 i ≤ dB := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        split_ifs at hif with hc
        cases hif
        have hmem : b.getD (k - j) 0 ∈ b := by
          rw [List.getD_eq_getElem _ _ (by rw [hb_len]; exact hc.2)]; exact List.getElem_mem _
        rw [stDeg_of_stExt hst (hb _ hmem)]; exact hdB _ hmem
      have hdot := emitDot_struct (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2
        hfst_lt hsnd_lt dA dB hfst_deg hsnd_deg
      have hrb_dot := ringBitsExt_emitDot hB2 (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2
      generalize hdot_eq : emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2 = pdot
      rcases pdot with ⟨ck, s1⟩; dsimp only
      rw [hdot_eq] at hdot hrb_dot; dsimp only at hdot hrb_dot
      obtain ⟨hde, hdlt, hdlen, hddeg⟩ := hdot
      have hzip_le : ((pairs.map Prod.fst).zip (pairs.map Prod.snd)).length ≤ r := by
        rw [List.length_zip, List.length_map, List.length_map, min_self]; exact hp_len
      have hacc1_lt : ∀ i ∈ acc.1 ++ [ck], i < s1.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hlt i hi) hde.length_le
        · rw [List.mem_singleton.1 hi]; exact hdlt
      have hacc1_deg : ∀ i ∈ acc.1 ++ [ck], stDeg s1 i ≤ max 1 (dA + dB) + r := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · rw [stDeg_of_stExt hde (hlt i hi)]; exact hd i hi
        · rw [List.mem_singleton.1 hi]; exact hddeg.trans (Nat.add_le_add_left hzip_le _)
      have ih_res := ih (acc.1 ++ [ck], s1) (stExt_trans hst hde) (ringBitsExt_trans hrb hrb_dot)
        hacc1_lt hacc1_deg
      dsimp only at ih_res
      refine ⟨stExt_trans hde ih_res.1, ringBitsExt_trans hrb_dot ih_res.2.1, ?_,
        ih_res.2.2.2.1, ?_, ih_res.2.2.2.2.2⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · have hs1_le : s1.gates.length ≤ acc.2.gates.length + (2 * r + 1) := by
          rw [hdlen]; omega
        calc (List.foldl _ (acc.1 ++ [ck], s1) ks).2.gates.length
            ≤ s1.gates.length + ks.length * (2 * r + 1) := ih_res.2.2.2.2.1
          _ ≤ acc.2.gates.length + (2 * r + 1) + ks.length * (2 * r + 1) :=
              Nat.add_le_add_right hs1_le _
          _ = acc.2.gates.length + (k :: ks).length * (2 * r + 1) := by
              simp only [List.length_cons]; ring
  have hconv := hconv_fold (List.range (2 * r - 1)) ([], st) (stExt_refl st)
    (ringBitsExt_refl B st) (by simp) (by simp)
  generalize hconv_eq : (List.range (2 * r - 1)).foldl _ ([], st) = pconv
  rcases pconv with ⟨conv, st1⟩
  rw [hconv_eq] at hconv
  obtain ⟨hst1_ext, hrb1_ext, hconv_len, hconv_lt, hconv_gates, hconv_deg⟩ := hconv
  simp only [List.length_nil, zero_add, List.length_range] at hconv_len hconv_gates
  -- Phase 2: reduction fold
  have hred_fold : ∀ k : ℕ, k ≤ r - 1 →
      let res := (List.range k).foldl
        (fun (acc : List ℕ × SLPState n) _ => ringSLPReduceStep ψ acc.1 acc.2) (conv, st1)
      StExt st1 res.2 ∧ RingBitsExt B st1 res.2 ∧ res.1.length = 2 * r - 1 - k ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ st1.gates.length + k * (3 * r) ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max 1 (dA + dB) + r + 2 * k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨stExt_refl _, ringBitsExt_refl B _, by simp [hconv_len], hconv_lt,
        by simp, fun i hi => by simpa using hconv_deg i hi⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hcur_eq : (List.range k).foldl _ (conv, st1) = pcur
      rcases pcur with ⟨cs, sCur⟩; dsimp only
      rw [hcur_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hse, hrbe, hlen, hlt, hgates, hd⟩ := ih_res
      have hgt : r < cs.length := by omega
      have hstep := ringSLPReduceStep_struct ψ cs sCur hgt hlt
        (max 1 (dA + dB) + r + 2 * k) hd
      generalize hstep_eq : ringSLPReduceStep ψ cs sCur = pnext
      rcases pnext with ⟨cs', sNext⟩; dsimp only
      rw [hstep_eq] at hstep; dsimp only at hstep
      obtain ⟨hs_ext, hrb_ext, hlen', hlt', hgates', hd'⟩ := hstep
      refine ⟨stExt_trans hse hs_ext, ringBitsExt_trans hrbe hrb_ext, by omega, hlt', ?_, ?_⟩
      · have hmul : (k + 1) * (3 * r) = k * (3 * r) + 3 * r := by ring
        omega
      · intro i hi
        have hle : max (max 1 (dA + dB) + r + 2 * k) 1 + 2 ≤
            max 1 (dA + dB) + r + 2 * (k + 1) := by omega
        exact (hd' i hi).trans hle
  have hred := hred_fold (r - 1) le_rfl
  generalize hfin_eq : (List.range (r - 1)).foldl _ (conv, st1) = pfin
  rcases pfin with ⟨out, stFin⟩; dsimp only
  rw [hfin_eq] at hred; dsimp only at hred
  obtain ⟨hfin_ext, hrb_fin, hfin_len, hfin_lt, hfin_gates, hfin_deg⟩ := hred
  refine ⟨stExt_trans hst1_ext hfin_ext, ringBitsExt_trans hrb1_ext hrb_fin, by omega, hfin_lt, ?_, ?_⟩
  · have h1 : (2 * r - 1) * (2 * r + 1) ≤ 4 * r ^ 2 + 2 * r := by
      calc (2 * r - 1) * (2 * r + 1) ≤ (2 * r) * (2 * r + 1) :=
            Nat.mul_le_mul_right _ (Nat.sub_le (2 * r) 1)
        _ = 4 * r ^ 2 + 2 * r := by ring
    have h2 : (r - 1) * (3 * r) ≤ 3 * r ^ 2 := by
      calc (r - 1) * (3 * r) ≤ r * (3 * r) := Nat.mul_le_mul_right _ (Nat.sub_le r 1)
        _ = 3 * r ^ 2 := by ring
    have h3 : r ≤ r ^ 2 := by
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * r := Nat.mul_le_mul_left r hψ
        _ = r ^ 2 := (sq r).symm
    omega
  · intro i hi
    exact (hfin_deg i hi).trans (by omega)

theorem ringSLPMul_eval {n : ℕ} {R : Type*} [CommRing R] (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (a b : List ℕ) (st : SLPState n) (ha_len : a.length = ψ.length) (hb_len : b.length = ψ.length)
    (ha : ∀ i ∈ a, i < st.gates.length) (hb : ∀ i ∈ b, i < st.gates.length)
    (x : Fin n → R) (α : R) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) :
    ringStVal ψ.length (ringSLPMul ψ a b st).2 x α (ringSLPMul ψ a b st).1 =
      ringStVal ψ.length st x α a * ringStVal ψ.length st x α b := by
  set r := ψ.length
  unfold ringSLPMul
  have hr0 : r ≠ 0 := by omega
  rw [if_neg hr0]
  dsimp only
  -- Phase 1: convolution invariant directly from `([], st)`
  have hconv_fold : ∀ m : ℕ,
      let res := (List.range m).foldl (fun (acc : List ℕ × SLPState n) (k : ℕ) =>
        let pairs := (List.range r).filterMap fun i =>
          if i ≤ k ∧ k - i < r then some (a.getD i 0, b.getD (k - i) 0) else none
        let dotRes := emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2
        (acc.1 ++ [dotRes.1], dotRes.2)) ([], st)
      StExt st res.2 ∧ res.1.length = m ∧ (∀ i ∈ res.1, i < res.2.gates.length) ∧
      (∀ k : ℕ, k < m →
        stVal res.2 x (res.1.getD k 0) =
          ∑ i : Fin r, ∑ j : Fin r,
            if i.1 + j.1 = k then stVal st x (a.getD i.1 0) * stVal st x (b.getD j.1 0) else 0) := by
    intro m
    induction m with
    | zero =>
      exact ⟨stExt_refl _, rfl, by simp, fun _ hk => by simp at hk⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hcur_eq : (List.range m).foldl _ ([], st) = pcur
      rcases pcur with ⟨cs, sCur⟩; dsimp only
      rw [hcur_eq] at ih; dsimp only at ih
      obtain ⟨hse, hlen, hcs_lt, hcs_val⟩ := ih
      set pairs := (List.range r).filterMap fun i =>
        if i ≤ m ∧ m - i < r then some (a.getD i 0, b.getD (m - i) 0) else none
      have hfst_lt : ∀ i ∈ pairs.map Prod.fst, i < sCur.gates.length := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        rw [List.mem_range] at hj
        split_ifs at hif with hc
        cases hif
        exact lt_of_lt_of_le (ha _ (by rw [List.getD_eq_getElem a 0 (by rw [ha_len]; exact hj)]; exact List.getElem_mem _))
          hse.length_le
      have hsnd_lt : ∀ i ∈ pairs.map Prod.snd, i < sCur.gates.length := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        split_ifs at hif with hc
        cases hif
        exact lt_of_lt_of_le (hb _ (by rw [List.getD_eq_getElem b 0 (by rw [hb_len]; exact hc.2)]; exact List.getElem_mem _))
          hse.length_le
      obtain ⟨hde, hdlt⟩ := emitDot_ext (pairs.map Prod.fst) (pairs.map Prod.snd) sCur
      have hdev := emitDot_eval (pairs.map Prod.fst) (pairs.map Prod.snd) sCur hfst_lt hsnd_lt x
      generalize hdot_eq : emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) sCur = pdot
      rcases pdot with ⟨ck, s1⟩; dsimp only
      rw [hdot_eq] at hde hdlt hdev; dsimp only at hde hdlt hdev
      refine ⟨stExt_trans hse hde, by rw [List.length_append, List.length_singleton, hlen], ?_, ?_⟩
      · intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hcs_lt i hi) hde.length_le
        · rw [List.mem_singleton.1 hi]; exact hdlt
      · intro k hk
        by_cases hk_lt : k < cs.length
        · rw [List.getD_append _ _ _ _ hk_lt]
          have hmem : cs.getD k 0 ∈ cs := by rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem _
          rw [stVal_of_stExt hde x (hcs_lt _ hmem)]
          exact hcs_val k (by omega)
        · have hk_eq : k = m := by omega
          subst hk_eq
          rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self, List.getD_cons_zero, hdev]
          have hzip_map : (((pairs.map Prod.fst).zip (pairs.map Prod.snd)).map
              (fun p => stVal sCur x p.1 * stVal sCur x p.2)).sum =
              (pairs.map fun p => stVal sCur x p.1 * stVal sCur x p.2).sum := by
            congr 1
            clear hdev hde hdlt hfst_lt hsnd_lt hcs_val hcs_lt hlen hse
            induction pairs with
            | nil => rfl
            | cons q qs ihq => simp [ihq]
          rw [hzip_map]
          have hfilter_sum : ∀ (L : List ℕ) (f : ℕ → ℕ → R),
              ((L.filterMap fun i =>
                if i ≤ k ∧ k - i < r then some (a.getD i 0, b.getD (k - i) 0) else none).map
                  fun p => f p.1 p.2).sum =
              (L.map fun i =>
                if i ≤ k ∧ k - i < r then f (a.getD i 0) (b.getD (k - i) 0) else 0).sum := by
            intro L f
            induction L with
            | nil => simp
            | cons i L ihL =>
              simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
              split_ifs with hif
              · simp only [List.map_cons, List.sum_cons, ihL]
              · simp only [zero_add, ihL]
          rw [hfilter_sum (List.range r) (fun u v => stVal sCur x u * stVal sCur x v)]
          have hrange_fin : List.range r = (List.finRange r).map Fin.val := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp [List.getElem_finRange]
          have hrange_sum : ((List.range r).map fun i =>
              if i ≤ k ∧ k - i < r then stVal sCur x (a.getD i 0) * stVal sCur x (b.getD (k - i) 0) else 0).sum =
              ∑ i : Fin r, ∑ j : Fin r,
                if i.1 + j.1 = k then stVal st x (a.getD i.1 0) * stVal st x (b.getD j.1 0) else 0 := by
            rw [hrange_fin, List.map_map]
            dsimp only [Function.comp_def]
            rw [← Fin.sum_univ_def (fun i : Fin r =>
              if i.1 ≤ k ∧ k - i.1 < r then
                stVal sCur x (a.getD i.1 0) * stVal sCur x (b.getD (k - i.1) 0) else 0)]
            refine Finset.sum_congr rfl fun i _ => ?_
            have ha_i : a.getD i.1 0 ∈ a := by
              rw [List.getD_eq_getElem _ _ (by rw [ha_len]; exact i.2)]; exact List.getElem_mem _
            by_cases hc : i.1 ≤ k ∧ k - i.1 < r
            · rw [if_pos hc]
              have hb_j : b.getD (k - i.1) 0 ∈ b := by
                rw [List.getD_eq_getElem _ _ (by rw [hb_len]; exact hc.2)]; exact List.getElem_mem _
              rw [stVal_of_stExt hse x (ha _ ha_i), stVal_of_stExt hse x (hb _ hb_j)]
              let j₀ : Fin r := ⟨k - i.1, hc.2⟩
              rw [Finset.sum_eq_single j₀]
              · have heq : i.1 + j₀.1 = k := by dsimp [j₀]; omega
                rw [if_pos heq]
              · intro j _ hj
                have hne : i.1 + j.1 ≠ k := fun h => hj (Fin.ext (by dsimp [j₀]; omega))
                rw [if_neg hne]
              · intro hj; exact absurd (Finset.mem_univ j₀) hj
            · rw [if_neg hc]
              symm
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne : i.1 + j.1 ≠ k := fun h => hc ⟨by omega, by omega⟩
              rw [if_neg hne]
          exact hrange_sum
  have hconv := hconv_fold (2 * r - 1)
  generalize hconv_eq : (List.range (2 * r - 1)).foldl _ ([], st) = pconv
  rcases pconv with ⟨conv, st1⟩
  rw [hconv_eq] at hconv
  obtain ⟨hst1_ext, hconv_len, hconv_lt, hconv_val⟩ := hconv
  -- Phase 2: reduction preserves polynomial value
  have hred_fold : ∀ k : ℕ, k ≤ r - 1 →
      let res := (List.range k).foldl
        (fun (acc : List ℕ × SLPState n) _ => ringSLPReduceStep ψ acc.1 acc.2) (conv, st1)
      StExt st1 res.2 ∧ res.1.length = 2 * r - 1 - k ∧ (∀ i ∈ res.1, i < res.2.gates.length) ∧
      (∑ i : Fin res.1.length, stVal res.2 x (res.1.getD i.1 0) * α ^ i.1) =
        ∑ i : Fin conv.length, stVal st1 x (conv.getD i.1 0) * α ^ i.1 := by
    intro k hk
    induction k with
    | zero => exact ⟨stExt_refl _, by simp [hconv_len], hconv_lt, rfl⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hcur_eq : (List.range k).foldl _ (conv, st1) = pcur
      rcases pcur with ⟨cs, sCur⟩; dsimp only
      rw [hcur_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hse, hlen, hlt, hval⟩ := ih_res
      have hgt : ψ.length < cs.length := by change r < cs.length; omega
      let dCur := (List.range sCur.gates.length).foldr (fun i acc => max (stDeg sCur i) acc) 1
      have hdCur : ∀ i ∈ cs, stDeg sCur i ≤ dCur := fun i hi => by
        have hmem : ∀ (l : List ℕ), i ∈ l →
            stDeg sCur i ≤ l.foldr (fun j acc => max (stDeg sCur j) acc) 1 := by
          intro l hil
          induction l with
          | nil => simp at hil
          | cons a l ih =>
            rcases List.mem_cons.1 hil with rfl | hil
            · exact le_max_left _ _
            · exact le_trans (ih hil) (le_max_right _ _)
        exact hmem _ (List.mem_range.2 (hlt i hi))
      have hs_s := ringSLPReduceStep_struct ψ cs sCur hgt hlt dCur hdCur
      have hs_e := ringSLPReduceStep_eval ψ cs sCur hgt hlt x α hα
      generalize hstep_eq : ringSLPReduceStep ψ cs sCur = pnext
      rcases pnext with ⟨cs', sNext⟩; dsimp only
      rw [hstep_eq] at hs_s hs_e; dsimp only at hs_s hs_e
      obtain ⟨hs_ext, _, hlen', hlt', _, _⟩ := hs_s
      refine ⟨stExt_trans hse hs_ext, by omega, hlt', ?_⟩
      rw [hs_e, hval]
  have hred := hred_fold (r - 1) le_rfl
  generalize hfin_eq : (List.range (r - 1)).foldl _ (conv, st1) = pfin
  rcases pfin with ⟨out, stFin⟩; dsimp only
  rw [hfin_eq] at hred; dsimp only at hred
  obtain ⟨_, hfin_len, _, hfin_val⟩ := hred
  have hfin_r : out.length = r := by omega
  unfold ringStVal
  have hcast : (∑ j : Fin r, stVal stFin x (out.getD j.1 0) * α ^ j.1) =
      ∑ i : Fin out.length, stVal stFin x (out.getD i.1 0) * α ^ i.1 := by
    let e : Fin r ≃ Fin out.length := (Fin.castOrderIso hfin_r.symm).toEquiv
    exact Fintype.sum_equiv e _ _ fun j => rfl
  rw [hcast, hfin_val]
  have hconv_sum : (∑ k : Fin conv.length, stVal st1 x (conv.getD k.1 0) * α ^ k.1) =
      ∑ k : Fin (2 * r - 1), stVal st1 x (conv.getD k.1 0) * α ^ k.1 := by
    let e : Fin conv.length ≃ Fin (2 * r - 1) := (Fin.castOrderIso hconv_len).toEquiv
    exact Fintype.sum_equiv e _ _ fun j => rfl
  rw [hconv_sum]
  have hconv_eq2 : (∑ k : Fin (2 * r - 1), stVal st1 x (conv.getD k.1 0) * α ^ k.1) =
      ∑ k : Fin (2 * r - 1), ∑ i : Fin r, ∑ j : Fin r,
        (if i.1 + j.1 = k.1 then stVal st x (a.getD i.1 0) * stVal st x (b.getD j.1 0) else 0) * α ^ k.1 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hconv_val k.1 k.2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  rw [hconv_eq2, Finset.sum_comm]
  have hswap : (∑ i : Fin r, ∑ k : Fin (2 * r - 1), ∑ j : Fin r,
      (if i.1 + j.1 = k.1 then stVal st x (a.getD i.1 0) * stVal st x (b.getD j.1 0) else 0) * α ^ k.1) =
      ∑ i : Fin r, ∑ j : Fin r,
        (stVal st x (a.getD i.1 0) * α ^ i.1) * (stVal st x (b.getD j.1 0) * α ^ j.1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij : i.1 + j.1 < 2 * r - 1 := by omega
    let k₀ : Fin (2 * r - 1) := ⟨i.1 + j.1, hij⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [k₀, ↓reduceIte, pow_add]; ring
    · intro k _ hk
      have hne : i.1 + j.1 ≠ k.1 := fun h => hk (Fin.ext (by dsimp [k₀]; exact h.symm))
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  rw [hswap, Finset.sum_mul_sum]

/-! #### Ring-SLP dot product, MatVec, and Berkowitz determinant -/

private def maxStDeg {n : ℕ} (st : SLPState n) : ℕ :=
  (List.range st.gates.length).foldr (fun i acc => max (stDeg st i) acc) 1

private lemma stDeg_le_maxStDeg {n : ℕ} (st : SLPState n) {i : ℕ} (hi : i < st.gates.length) :
    stDeg st i ≤ maxStDeg st := by
  have hmem : ∀ (l : List ℕ), i ∈ l →
      stDeg st i ≤ l.foldr (fun j acc => max (stDeg st j) acc) 1 := by
    intro l hil
    induction l with
    | nil => simp at hil
    | cons a l ih =>
      rcases List.mem_cons.1 hil with rfl | hil
      · exact le_max_left _ _
      · exact le_trans (ih hil) (le_max_right _ _)
  exact hmem _ (List.mem_range.2 hi)

private theorem ringSLPMul_ext {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (a b : List ℕ)
    (st : SLPState n) (ha_len : a.length = ψ.length) (hb_len : b.length = ψ.length)
    (ha : ∀ i ∈ a, i < st.gates.length) (hb : ∀ i ∈ b, i < st.gates.length) :
    StExt st (ringSLPMul ψ a b st).2 ∧
    (ringSLPMul ψ a b st).1.length = ψ.length ∧
    (∀ i ∈ (ringSLPMul ψ a b st).1, i < (ringSLPMul ψ a b st).2.gates.length) := by
  have h := ringSLPMul_struct ψ hψ a b st ha_len hb_len ha hb (maxStDeg st) (maxStDeg st)
    (fun i hi => stDeg_le_maxStDeg st (ha i hi)) (fun i hi => stDeg_le_maxStDeg st (hb i hi))
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

theorem ringEmitDot_struct {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (u v : List (List ℕ)) (st : SLPState n)
    (hu_len : ∀ e ∈ u, e.length = ψ.length) (hv_len : ∀ e ∈ v, e.length = ψ.length)
    (hu : ∀ e ∈ u, ∀ i ∈ e, i < st.gates.length)
    (hv : ∀ e ∈ v, ∀ i ∈ e, i < st.gates.length)
    (dU dV : ℕ)
    (hdU : ∀ e ∈ u, ∀ i ∈ e, stDeg st i ≤ dU)
    (hdV : ∀ e ∈ v, ∀ i ∈ e, stDeg st i ≤ dV) :
    let r := ψ.length
    let B := maxConstBits ψ
    let res := ringEmitDot ψ u v st
    StExt st res.2 ∧ RingBitsExt B st res.2 ∧ res.1.length = r ∧
    (∀ i ∈ res.1, i < res.2.gates.length) ∧
    res.2.gates.length ≤ st.gates.length + 1 + (u.zip v).length * (9 * r ^ 2 + r) ∧
    (∀ i ∈ res.1, stDeg res.2 i ≤ max 1 (dU + dV) + 3 * r + (u.zip v).length) := by
  intro r B
  have hB2 : 2 ≤ B := two_le_maxConstBits ψ
  unfold ringEmitDot
  have hz := ringSLPZero_struct r st B hB2
  generalize hz_eq : ringSLPZero r st = pz; rcases pz with ⟨z, s0⟩; dsimp only
  rw [hz_eq] at hz; dsimp only at hz
  obtain ⟨hze, hzrb, hzlen, hzlt, hzgates, hzdeg⟩ := hz
  have hfold : ∀ (ps : List (List ℕ × List ℕ)) (acc : List ℕ × SLPState n) (k : ℕ),
      StExt s0 acc.2 → RingBitsExt B s0 acc.2 →
      acc.1.length = r →
      (∀ i ∈ acc.1, i < acc.2.gates.length) →
      (∀ i ∈ acc.1, stDeg acc.2 i ≤ max 1 (dU + dV) + 3 * r + k) →
      (∀ p ∈ ps, p.1.length = r ∧ p.2.length = r ∧
        (∀ i ∈ p.1, i < st.gates.length) ∧ (∀ i ∈ p.2, i < st.gates.length) ∧
        (∀ i ∈ p.1, stDeg st i ≤ dU) ∧ (∀ i ∈ p.2, stDeg st i ≤ dV)) →
      let res := ps.foldl (fun (acc : List ℕ × SLPState n) (p : List ℕ × List ℕ) =>
        let pr := ringSLPMul ψ p.1 p.2 acc.2
        ringSLPAdd acc.1 pr.1 pr.2) acc
      StExt acc.2 res.2 ∧ RingBitsExt B acc.2 res.2 ∧ res.1.length = r ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ acc.2.gates.length + ps.length * (9 * r ^ 2 + r) ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max 1 (dU + dV) + 3 * r + k + ps.length) := by
    intro ps
    induction ps with
    | nil =>
      intro acc k _ _ hlen hlt hdeg _
      exact ⟨stExt_refl _, ringBitsExt_refl B _, hlen, hlt, by simp, fun i hi => by simpa using hdeg i hi⟩
    | cons p ps ih =>
      intro acc k hst0 hrb0 hlen hlt hdeg hps
      simp only [List.foldl_cons]
      obtain ⟨hp1_len, hp2_len, hp1_lt, hp2_lt, hp1_d, hp2_d⟩ := hps p List.mem_cons_self
      have hst_all : StExt st acc.2 := stExt_trans hze hst0
      have hmul := ringSLPMul_struct ψ hψ p.1 p.2 acc.2 hp1_len hp2_len
        (fun i hi => lt_of_lt_of_le (hp1_lt i hi) hst_all.length_le)
        (fun i hi => lt_of_lt_of_le (hp2_lt i hi) hst_all.length_le) dU dV
        (fun i hi => by rw [stDeg_of_stExt hst_all (hp1_lt i hi)]; exact hp1_d i hi)
        (fun i hi => by rw [stDeg_of_stExt hst_all (hp2_lt i hi)]; exact hp2_d i hi)
      generalize hmul_eq : ringSLPMul ψ p.1 p.2 acc.2 = pmul; rcases pmul with ⟨pr, s1⟩; dsimp only
      rw [hmul_eq] at hmul; dsimp only at hmul
      obtain ⟨hmul_e, hmul_rb, hmul_len, hmul_lt, hmul_gates, hmul_deg⟩ := hmul
      have hadd := ringSLPAdd_struct r acc.1 pr s1 B hlen hmul_len
        (fun i hi => lt_of_lt_of_le (hlt i hi) hmul_e.length_le) hmul_lt
        (max 1 (dU + dV) + 3 * r + k) (max 1 (dU + dV) + 3 * r)
        (fun i hi => by rw [stDeg_of_stExt hmul_e (hlt i hi)]; exact hdeg i hi)
        hmul_deg
      generalize hadd_eq : ringSLPAdd acc.1 pr s1 = padd; rcases padd with ⟨sumV, s2⟩
      rw [hadd_eq] at hadd; dsimp only at hadd
      obtain ⟨hadd_e, hadd_rb, hadd_len, hadd_lt, hadd_gates, hadd_deg⟩ := hadd
      have hdeg2 : ∀ i ∈ sumV, stDeg s2 i ≤ max 1 (dU + dV) + 3 * r + (k + 1) := fun i hi =>
        (hadd_deg i hi).trans (by omega)
      have ih_res := ih (sumV, s2) (k + 1) (stExt_trans hst0 (stExt_trans hmul_e hadd_e))
        (ringBitsExt_trans hrb0 (ringBitsExt_trans hmul_rb hadd_rb)) hadd_len hadd_lt hdeg2
        (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      refine ⟨stExt_trans (stExt_trans hmul_e hadd_e) ih_res.1,
        ringBitsExt_trans (ringBitsExt_trans hmul_rb hadd_rb) ih_res.2.1,
        ih_res.2.2.1, ih_res.2.2.2.1, ?_, ?_⟩
      · calc (List.foldl _ (sumV, s2) ps).2.gates.length
            ≤ s2.gates.length + ps.length * (9 * r ^ 2 + r) := ih_res.2.2.2.2.1
          _ ≤ (s1.gates.length + r) + ps.length * (9 * r ^ 2 + r) :=
              Nat.add_le_add_right hadd_gates _
          _ ≤ (acc.2.gates.length + 9 * r ^ 2 + r) + ps.length * (9 * r ^ 2 + r) := by
              dsimp only [r] at hmul_gates ⊢; omega
          _ = acc.2.gates.length + (p :: ps).length * (9 * r ^ 2 + r) := by
              simp only [List.length_cons]; ring
      · intro i hi
        exact (ih_res.2.2.2.2.2 i hi).trans (by simp only [List.length_cons]; omega)
  have hps : ∀ p ∈ u.zip v, p.1.length = r ∧ p.2.length = r ∧
      (∀ i ∈ p.1, i < st.gates.length) ∧ (∀ i ∈ p.2, i < st.gates.length) ∧
      (∀ i ∈ p.1, stDeg st i ≤ dU) ∧ (∀ i ∈ p.2, stDeg st i ≤ dV) := fun p hp => by
    have hmem := List.of_mem_zip hp
    exact ⟨hu_len _ hmem.1, hv_len _ hmem.2, hu _ hmem.1, hv _ hmem.2, hdU _ hmem.1, hdV _ hmem.2⟩
  have res := hfold (u.zip v) (z, s0) 0 (stExt_refl s0) (ringBitsExt_refl B s0) hzlen hzlt
    (fun i hi => (hzdeg i hi).trans (by omega)) hps
  refine ⟨stExt_trans hze res.1, ringBitsExt_trans hzrb res.2.1, res.2.2.1, res.2.2.2.1, ?_, ?_⟩
  · have h1 := res.2.2.2.2.1
    dsimp only [r] at h1 hzgates ⊢
    omega
  · intro i hi; exact (res.2.2.2.2.2 i hi).trans (by omega)

private theorem ringEmitDot_ext {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (u v : List (List ℕ)) (st : SLPState n)
    (hu_len : ∀ e ∈ u, e.length = ψ.length) (hv_len : ∀ e ∈ v, e.length = ψ.length)
    (hu : ∀ e ∈ u, ∀ i ∈ e, i < st.gates.length)
    (hv : ∀ e ∈ v, ∀ i ∈ e, i < st.gates.length) :
    StExt st (ringEmitDot ψ u v st).2 ∧
    (ringEmitDot ψ u v st).1.length = ψ.length ∧
    (∀ i ∈ (ringEmitDot ψ u v st).1, i < (ringEmitDot ψ u v st).2.gates.length) := by
  have h := ringEmitDot_struct ψ hψ u v st hu_len hv_len hu hv (maxStDeg st) (maxStDeg st)
    (fun e he i hi => stDeg_le_maxStDeg st (hu e he i hi))
    (fun e he i hi => stDeg_le_maxStDeg st (hv e he i hi))
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

theorem ringEmitDot_eval {n : ℕ} {R : Type*} [CommRing R] (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (u v : List (List ℕ)) (st : SLPState n)
    (hu_len : ∀ e ∈ u, e.length = ψ.length) (hv_len : ∀ e ∈ v, e.length = ψ.length)
    (hu : ∀ e ∈ u, ∀ i ∈ e, i < st.gates.length)
    (hv : ∀ e ∈ v, ∀ i ∈ e, i < st.gates.length)
    (x : Fin n → R) (α : R) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) :
    ringStVal ψ.length (ringEmitDot ψ u v st).2 x α (ringEmitDot ψ u v st).1 =
      ((u.zip v).map fun p => ringStVal ψ.length st x α p.1 * ringStVal ψ.length st x α p.2).sum := by
  set r := ψ.length
  unfold ringEmitDot
  have hzs := ringSLPZero_struct r st 2 le_rfl
  have hzev := ringSLPZero_eval r st x α
  generalize hz_eq : ringSLPZero r st = pz; rcases pz with ⟨z, s0⟩; dsimp only
  rw [hz_eq] at hzs hzev; dsimp only at hzs hzev
  obtain ⟨hze, _, hzlen, hzlt, _, _⟩ := hzs
  have hfold : ∀ (ps : List (List ℕ × List ℕ)) (acc : List ℕ × SLPState n),
      StExt s0 acc.2 → acc.1.length = r → (∀ i ∈ acc.1, i < acc.2.gates.length) →
      (∀ p ∈ ps, p.1.length = r ∧ p.2.length = r ∧
        (∀ i ∈ p.1, i < st.gates.length) ∧ (∀ i ∈ p.2, i < st.gates.length)) →
      let res := ps.foldl (fun (acc : List ℕ × SLPState n) (p : List ℕ × List ℕ) =>
        let pr := ringSLPMul ψ p.1 p.2 acc.2
        ringSLPAdd acc.1 pr.1 pr.2) acc
      ringStVal r res.2 x α res.1 =
        ringStVal r acc.2 x α acc.1 +
          (ps.map fun p => ringStVal r st x α p.1 * ringStVal r st x α p.2).sum := by
    intro ps
    induction ps with
    | nil => intro acc _ _ _ _; simp
    | cons p ps ih =>
      intro acc hst0 hlen hlt hps
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨hp1_len, hp2_len, hp1_lt, hp2_lt⟩ := hps p List.mem_cons_self
      have hst_all : StExt st acc.2 := stExt_trans hze hst0
      have hmul_s := ringSLPMul_ext ψ hψ p.1 p.2 acc.2 hp1_len hp2_len
        (fun i hi => lt_of_lt_of_le (hp1_lt i hi) hst_all.length_le)
        (fun i hi => lt_of_lt_of_le (hp2_lt i hi) hst_all.length_le)
      have hmul_ev := ringSLPMul_eval ψ hψ p.1 p.2 acc.2 hp1_len hp2_len
        (fun i hi => lt_of_lt_of_le (hp1_lt i hi) hst_all.length_le)
        (fun i hi => lt_of_lt_of_le (hp2_lt i hi) hst_all.length_le) x α hα
      generalize hmul_eq : ringSLPMul ψ p.1 p.2 acc.2 = pmul; rcases pmul with ⟨pr, s1⟩; dsimp only
      rw [hmul_eq] at hmul_s hmul_ev; dsimp only at hmul_s hmul_ev
      obtain ⟨hmul_e, hmul_len, hmul_lt⟩ := hmul_s
      have hadd_s' := ringSLPAdd_struct r acc.1 pr s1 2 hlen hmul_len
        (fun i hi => lt_of_lt_of_le (hlt i hi) hmul_e.length_le) hmul_lt
        (maxStDeg s1) (maxStDeg s1)
        (fun i hi => stDeg_le_maxStDeg s1 (lt_of_lt_of_le (hlt i hi) hmul_e.length_le))
        (fun i hi => stDeg_le_maxStDeg s1 (hmul_lt i hi))
      have hadd_ev := ringSLPAdd_eval r acc.1 pr s1 hlen hmul_len
        (fun i hi => lt_of_lt_of_le (hlt i hi) hmul_e.length_le) hmul_lt x α
      generalize hadd_eq : ringSLPAdd acc.1 pr s1 = padd; rcases padd with ⟨sumV, s2⟩
      rw [hadd_eq] at hadd_s' hadd_ev; dsimp only at hadd_s' hadd_ev
      obtain ⟨hadd_e, _, hadd_len, hadd_lt, _, _⟩ := hadd_s'
      have ih_res := ih (sumV, s2) (stExt_trans hst0 (stExt_trans hmul_e hadd_e)) hadd_len hadd_lt
        (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      rw [ih_res, hadd_ev, ringStVal_of_stExt r hmul_e x α hlt hlen, hmul_ev,
        ringStVal_of_stExt r hst_all x α hp1_lt hp1_len, ringStVal_of_stExt r hst_all x α hp2_lt hp2_len]
      ring
  have hps : ∀ p ∈ u.zip v, p.1.length = r ∧ p.2.length = r ∧
      (∀ i ∈ p.1, i < st.gates.length) ∧ (∀ i ∈ p.2, i < st.gates.length) := fun p hp => by
    have hmem := List.of_mem_zip hp
    exact ⟨hu_len _ hmem.1, hv_len _ hmem.2, hu _ hmem.1, hv _ hmem.2⟩
  have res := hfold (u.zip v) (z, s0) (stExt_refl s0) hzlen hzlt hps
  rw [res, hzev, zero_add]

theorem ringEmitMatVec_struct {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (M : List (List (List ℕ))) (v : List (List ℕ)) (st : SLPState n)
    (hM_len : ∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length)
    (hv_len : ∀ e ∈ v, e.length = ψ.length)
    (hM : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (hv : ∀ e ∈ v, ∀ i ∈ e, i < st.gates.length)
    (dM dv rowMax : ℕ) (hrowLen : ∀ row ∈ M, row.length ≤ rowMax)
    (hdM : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ dM)
    (hdv : ∀ e ∈ v, ∀ i ∈ e, stDeg st i ≤ dv) :
    let r := ψ.length
    let B := maxConstBits ψ
    let res := ringEmitMatVec ψ M v st
    StExt st res.2 ∧ RingBitsExt B st res.2 ∧ res.1.length = M.length ∧
    (∀ e ∈ res.1, e.length = r) ∧
    (∀ e ∈ res.1, ∀ i ∈ e, i < res.2.gates.length) ∧
    res.2.gates.length ≤ st.gates.length + M.length * (1 + min rowMax v.length * (9 * r ^ 2 + r)) ∧
    (∀ e ∈ res.1, ∀ i ∈ e, stDeg res.2 i ≤ max 1 (dM + dv) + 3 * r + min rowMax v.length) := by
  intro r B
  unfold ringEmitMatVec
  have hfold : ∀ (rows : List (List (List ℕ))) (acc : List (List ℕ)) (sAcc : SLPState n),
      StExt st sAcc → RingBitsExt B st sAcc →
      (∀ e ∈ acc, e.length = r) →
      (∀ e ∈ acc, ∀ i ∈ e, i < sAcc.gates.length) →
      (∀ e ∈ acc, ∀ i ∈ e, stDeg sAcc i ≤ max 1 (dM + dv) + 3 * r + min rowMax v.length) →
      (∀ row ∈ rows, row.length ≤ rowMax) →
      (∀ row ∈ rows, ∀ e ∈ row, e.length = r) →
      (∀ row ∈ rows, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length) →
      (∀ row ∈ rows, ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ dM) →
      let res := rows.foldl (fun (acc : List (List ℕ) × SLPState n) row =>
        let d := ringEmitDot ψ row v acc.2; (acc.1 ++ [d.1], d.2)) (acc, sAcc)
      StExt sAcc res.2 ∧ RingBitsExt B sAcc res.2 ∧ res.1.length = acc.length + rows.length ∧
      (∀ e ∈ res.1, e.length = r) ∧
      (∀ e ∈ res.1, ∀ i ∈ e, i < res.2.gates.length) ∧
      res.2.gates.length ≤ sAcc.gates.length + rows.length * (1 + min rowMax v.length * (9 * r ^ 2 + r)) ∧
      (∀ e ∈ res.1, ∀ i ∈ e, stDeg res.2 i ≤ max 1 (dM + dv) + 3 * r + min rowMax v.length) := by
    intro rows
    induction rows with
    | nil =>
      intro acc sAcc _ _ helen helt hedeg _ _ _ _
      exact ⟨stExt_refl _, ringBitsExt_refl B _, by simp, helen, helt, by simp, hedeg⟩
    | cons row rows ih =>
      intro acc sAcc hst hrb helen helt hedeg hrl hr_el hr_lt hr_d
      simp only [List.foldl_cons]
      have hrl_row := hrl row List.mem_cons_self
      have hrel_row := hr_el row List.mem_cons_self
      have hrlt_row := hr_lt row List.mem_cons_self
      have hrd_row := hr_d row List.mem_cons_self
      have hd := ringEmitDot_struct ψ hψ row v sAcc hrel_row hv_len
        (fun e he i hi => lt_of_lt_of_le (hrlt_row e he i hi) hst.length_le)
        (fun e he i hi => lt_of_lt_of_le (hv e he i hi) hst.length_le)
        dM dv
        (fun e he i hi => by rw [stDeg_of_stExt hst (hrlt_row e he i hi)]; exact hrd_row e he i hi)
        (fun e he i hi => by rw [stDeg_of_stExt hst (hv e he i hi)]; exact hdv e he i hi)
      generalize hd_eq : ringEmitDot ψ row v sAcc = pd; rcases pd with ⟨d, s1⟩; dsimp only
      rw [hd_eq] at hd; dsimp only at hd
      obtain ⟨hde, hdrb, hdlen, hdlt, hdgates, hddeg⟩ := hd
      have hzip_le : (row.zip v).length ≤ min rowMax v.length := by rw [List.length_zip]; omega
      have hacc1_len : ∀ e ∈ acc ++ [d], e.length = r := fun e he => by
        rcases List.mem_append.1 he with he | he
        · exact helen e he
        · rw [List.mem_singleton.1 he]; exact hdlen
      have hacc1_lt : ∀ e ∈ acc ++ [d], ∀ i ∈ e, i < s1.gates.length := fun e he i hi => by
        rcases List.mem_append.1 he with he | he
        · exact lt_of_lt_of_le (helt e he i hi) hde.length_le
        · rw [List.mem_singleton.1 he] at hi; exact hdlt i hi
      have hacc1_deg : ∀ e ∈ acc ++ [d], ∀ i ∈ e,
          stDeg s1 i ≤ max 1 (dM + dv) + 3 * r + min rowMax v.length := fun e he i hi => by
        rcases List.mem_append.1 he with he | he
        · rw [stDeg_of_stExt hde (helt e he i hi)]; exact hedeg e he i hi
        · rw [List.mem_singleton.1 he] at hi
          exact (hddeg i hi).trans (Nat.add_le_add_left hzip_le _)
      have ih_res := ih (acc ++ [d]) s1 (stExt_trans hst hde) (ringBitsExt_trans hrb hdrb)
        hacc1_len hacc1_lt hacc1_deg
        (fun q hq => hrl q (List.mem_cons_of_mem _ hq))
        (fun q hq => hr_el q (List.mem_cons_of_mem _ hq))
        (fun q hq => hr_lt q (List.mem_cons_of_mem _ hq))
        (fun q hq => hr_d q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      refine ⟨stExt_trans hde ih_res.1, ringBitsExt_trans hdrb ih_res.2.1, ?_,
        ih_res.2.2.2.1, ih_res.2.2.2.2.1, ?_, ih_res.2.2.2.2.2.2⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · set stepSz := 1 + min rowMax v.length * (9 * r ^ 2 + r)
        have hs1_le : s1.gates.length ≤ sAcc.gates.length + stepSz := by
          have hmul : (row.zip v).length * (9 * r ^ 2 + r) ≤
              min rowMax v.length * (9 * r ^ 2 + r) := Nat.mul_le_mul_right _ hzip_le
          dsimp only [r, stepSz] at hdgates hmul ⊢; omega
        calc (List.foldl _ (acc ++ [d], s1) rows).2.gates.length
            ≤ s1.gates.length + rows.length * stepSz := ih_res.2.2.2.2.2.1
          _ ≤ sAcc.gates.length + stepSz + rows.length * stepSz :=
              Nat.add_le_add_right hs1_le _
          _ = sAcc.gates.length + (row :: rows).length * stepSz := by
              simp only [List.length_cons]; ring
  have res := hfold M [] st (stExt_refl st) (ringBitsExt_refl B st)
    (by simp) (by simp) (by simp) hrowLen hM_len hM hdM
  exact ⟨res.1, res.2.1, by simpa using res.2.2.1, res.2.2.2.1, res.2.2.2.2.1,
    res.2.2.2.2.2.1, res.2.2.2.2.2.2⟩

private theorem ringEmitMatVec_ext {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (M : List (List (List ℕ))) (v : List (List ℕ)) (st : SLPState n)
    (hM_len : ∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length)
    (hv_len : ∀ e ∈ v, e.length = ψ.length)
    (hM : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (hv : ∀ e ∈ v, ∀ i ∈ e, i < st.gates.length) :
    StExt st (ringEmitMatVec ψ M v st).2 ∧
    (ringEmitMatVec ψ M v st).1.length = M.length ∧
    (∀ e ∈ (ringEmitMatVec ψ M v st).1, e.length = ψ.length) ∧
    (∀ e ∈ (ringEmitMatVec ψ M v st).1, ∀ i ∈ e, i < (ringEmitMatVec ψ M v st).2.gates.length) := by
  let rowMax := (M.map List.length).foldr max 0
  have hrowMax : ∀ row ∈ M, row.length ≤ rowMax := by
    intro row hrow
    have hmem : ∀ (L : List (List (List ℕ))), row ∈ L →
        row.length ≤ (L.map List.length).foldr max 0 := by
      intro L hL
      induction L with
      | nil => simp at hL
      | cons a L ih =>
        rcases List.mem_cons.1 hL with rfl | hL
        · exact le_max_left _ _
        · exact le_trans (ih hL) (le_max_right _ _)
    exact hmem M hrow
  have h := ringEmitMatVec_struct ψ hψ M v st hM_len hv_len hM hv (maxStDeg st) (maxStDeg st)
    rowMax hrowMax
    (fun row hrow e he i hi => stDeg_le_maxStDeg st (hM row hrow e he i hi))
    (fun e he i hi => stDeg_le_maxStDeg st (hv e he i hi))
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem ringEmitMatVec_eval {n : ℕ} {R : Type*} [CommRing R] (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (M : List (List (List ℕ))) (v : List (List ℕ)) (st : SLPState n)
    (hM_len : ∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length)
    (hv_len : ∀ e ∈ v, e.length = ψ.length)
    (hM : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (hv : ∀ e ∈ v, ∀ i ∈ e, i < st.gates.length)
    (x : Fin n → R) (α : R) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) :
    (ringEmitMatVec ψ M v st).1.map (ringStVal ψ.length (ringEmitMatVec ψ M v st).2 x α) =
      M.map fun row =>
        ((row.zip v).map fun p => ringStVal ψ.length st x α p.1 * ringStVal ψ.length st x α p.2).sum := by
  set r := ψ.length
  unfold ringEmitMatVec
  have hfold : ∀ (rows : List (List (List ℕ))) (acc : List (List ℕ)) (sAcc : SLPState n),
      StExt st sAcc → (∀ e ∈ acc, e.length = r) → (∀ e ∈ acc, ∀ i ∈ e, i < sAcc.gates.length) →
      (∀ row ∈ rows, ∀ e ∈ row, e.length = r) →
      (∀ row ∈ rows, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length) →
      let res := rows.foldl (fun (acc : List (List ℕ) × SLPState n) row =>
        let d := ringEmitDot ψ row v acc.2; (acc.1 ++ [d.1], d.2)) (acc, sAcc)
      StExt sAcc res.2 ∧ (∀ e ∈ res.1, e.length = r) ∧ (∀ e ∈ res.1, ∀ i ∈ e, i < res.2.gates.length) ∧
      res.1.map (ringStVal r res.2 x α) = acc.map (ringStVal r sAcc x α) ++
        rows.map fun row =>
          ((row.zip v).map fun p => ringStVal r st x α p.1 * ringStVal r st x α p.2).sum := by
    intro rows
    induction rows with
    | nil =>
      intro acc sAcc _ helen helt _ _
      exact ⟨stExt_refl _, helen, helt, by simp⟩
    | cons row rows ih =>
      intro acc sAcc hst helen helt hr_el hr_lt
      simp only [List.foldl_cons]
      have hrel_row := hr_el row List.mem_cons_self
      have hrlt_row := hr_lt row List.mem_cons_self
      have hd_s := ringEmitDot_ext ψ hψ row v sAcc hrel_row hv_len
        (fun e he i hi => lt_of_lt_of_le (hrlt_row e he i hi) hst.length_le)
        (fun e he i hi => lt_of_lt_of_le (hv e he i hi) hst.length_le)
      have hd_ev := ringEmitDot_eval ψ hψ row v sAcc hrel_row hv_len
        (fun e he i hi => lt_of_lt_of_le (hrlt_row e he i hi) hst.length_le)
        (fun e he i hi => lt_of_lt_of_le (hv e he i hi) hst.length_le) x α hα
      generalize hd_eq : ringEmitDot ψ row v sAcc = pd; rcases pd with ⟨d, s1⟩; dsimp only
      rw [hd_eq] at hd_s hd_ev; dsimp only at hd_s hd_ev
      obtain ⟨hde, hdlen, hdlt⟩ := hd_s
      have hacc1_len : ∀ e ∈ acc ++ [d], e.length = r := fun e he => by
        rcases List.mem_append.1 he with he | he
        · exact helen e he
        · rw [List.mem_singleton.1 he]; exact hdlen
      have hacc1_lt : ∀ e ∈ acc ++ [d], ∀ i ∈ e, i < s1.gates.length := fun e he i hi => by
        rcases List.mem_append.1 he with he | he
        · exact lt_of_lt_of_le (helt e he i hi) hde.length_le
        · rw [List.mem_singleton.1 he] at hi; exact hdlt i hi
      have ih_res := ih (acc ++ [d]) s1 (stExt_trans hst hde) hacc1_len hacc1_lt
        (fun q hq => hr_el q (List.mem_cons_of_mem _ hq))
        (fun q hq => hr_lt q (List.mem_cons_of_mem _ hq))
      dsimp only at ih_res
      refine ⟨stExt_trans hde ih_res.1, ih_res.2.1, ih_res.2.2.1, ?_⟩
      rw [ih_res.2.2.2, List.map_append, List.map_singleton, hd_ev]
      have hmap_acc : acc.map (ringStVal r s1 x α) = acc.map (ringStVal r sAcc x α) :=
        List.map_congr_left fun e he => ringStVal_of_stExt r hde x α (helt e he) (helen e he)
      have hmap_row : ((row.zip v).map fun p => ringStVal r sAcc x α p.1 * ringStVal r sAcc x α p.2).sum =
          ((row.zip v).map fun p => ringStVal r st x α p.1 * ringStVal r st x α p.2).sum := by
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have hmem := List.of_mem_zip hp
        rw [ringStVal_of_stExt r hst x α (hrlt_row _ hmem.1) (hrel_row _ hmem.1),
          ringStVal_of_stExt r hst x α (hv _ hmem.2) (hv_len _ hmem.2)]
      rw [hmap_acc, hmap_row]
      simp [List.append_assoc]
  simpa using (hfold M [] st (stExt_refl st) (by simp) (by simp) hM_len hM).2.2.2

private lemma ring_berkowitz_gate_bound (m rr : ℕ) (hrr : 1 ≤ rr) :
    m * (1 + m * (9 * rr ^ 2 + rr) + m * (1 + m * (9 * rr ^ 2 + rr))) +
      2 + (m + 1) * (1 + 9 * rr ^ 2 + rr + m * (9 * rr ^ 2 + rr)) ≤
      (m + 1) ^ 3 * (22 * rr ^ 2) + 10 := by
  have hr_le : rr ≤ rr ^ 2 := by nlinarith
  have h1 : 9 * rr ^ 2 + rr ≤ 10 * rr ^ 2 := by omega
  have h2 : 1 + m * (9 * rr ^ 2 + rr) ≤ 10 * (m + 1) * rr ^ 2 + 1 := by
    have : m * (9 * rr ^ 2 + rr) ≤ m * (10 * rr ^ 2) := Nat.mul_le_mul_left m h1
    nlinarith
  have h3 : 1 + m * (9 * rr ^ 2 + rr) + m * (1 + m * (9 * rr ^ 2 + rr)) ≤
      10 * (m + 1) ^ 2 * rr ^ 2 + (m + 1) := by
    have : m * (1 + m * (9 * rr ^ 2 + rr)) ≤ m * (10 * (m + 1) * rr ^ 2 + 1) :=
      Nat.mul_le_mul_left m h2
    nlinarith
  have h4 : m * (1 + m * (9 * rr ^ 2 + rr) + m * (1 + m * (9 * rr ^ 2 + rr))) ≤
      10 * (m + 1) ^ 3 * rr ^ 2 + (m + 1) ^ 2 := by
    have : m * (1 + m * (9 * rr ^ 2 + rr) + m * (1 + m * (9 * rr ^ 2 + rr))) ≤
        (m + 1) * (10 * (m + 1) ^ 2 * rr ^ 2 + (m + 1)) := Nat.mul_le_mul (Nat.le_succ m) h3
    nlinarith
  have h5 : 1 + 9 * rr ^ 2 + rr + m * (9 * rr ^ 2 + rr) ≤ 10 * (m + 1) * rr ^ 2 + 1 := by
    have : (m + 1) * (9 * rr ^ 2 + rr) ≤ (m + 1) * (10 * rr ^ 2) :=
      Nat.mul_le_mul_left (m + 1) h1
    nlinarith
  have h6 : (m + 1) * (1 + 9 * rr ^ 2 + rr + m * (9 * rr ^ 2 + rr)) ≤
      10 * (m + 1) ^ 2 * rr ^ 2 + (m + 1) := by
    have := Nat.mul_le_mul_left (m + 1) h5
    nlinarith
  have hsq : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by nlinarith
  have hm3 : (m + 1) ^ 2 ≤ (m + 1) ^ 3 * rr ^ 2 := by
    have hrr2 : 1 ≤ rr ^ 2 := Nat.one_le_pow 2 rr hrr
    nlinarith
  have hm1 : m + 1 ≤ (m + 1) ^ 3 * rr ^ 2 := by
    have hrr2 : 1 ≤ rr ^ 2 := Nat.one_le_pow 2 rr hrr
    nlinarith
  nlinarith

theorem ringEmitBerkowitzStep_struct {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (a : List ℕ) (r s : List (List ℕ)) (M' : List (List (List ℕ))) (c : List (List ℕ))
    (st : SLPState n)
    (ha_len : a.length = ψ.length) (hr_len : ∀ e ∈ r, e.length = ψ.length)
    (hs_len : ∀ e ∈ s, e.length = ψ.length) (hM'_el : ∀ row ∈ M', ∀ e ∈ row, e.length = ψ.length)
    (hc_el : ∀ e ∈ c, e.length = ψ.length)
    (ha : ∀ i ∈ a, i < st.gates.length)
    (hr : ∀ e ∈ r, ∀ i ∈ e, i < st.gates.length)
    (hs : ∀ e ∈ s, ∀ i ∈ e, i < st.gates.length)
    (hM' : ∀ row ∈ M', ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (hc : ∀ e ∈ c, ∀ i ∈ e, i < st.gates.length)
    (hc_len : c.length = r.length + 1) (hs_len_r : s.length = r.length)
    (hM'_len : M'.length = r.length) (hM'_row : ∀ row ∈ M', row.length ≤ r.length)
    (d₀ dC : ℕ) (hd₀ : 1 ≤ d₀) (hdC : 1 ≤ dC)
    (hda : ∀ i ∈ a, stDeg st i ≤ d₀)
    (hdr : ∀ e ∈ r, ∀ i ∈ e, stDeg st i ≤ d₀)
    (hds : ∀ e ∈ s, ∀ i ∈ e, stDeg st i ≤ d₀)
    (hdM' : ∀ row ∈ M', ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ d₀)
    (hdc : ∀ e ∈ c, ∀ i ∈ e, stDeg st i ≤ dC) :
    let rr := ψ.length
    let B := maxConstBits ψ
    let (out, st') := ringEmitBerkowitzStep ψ a r s M' c st
    StExt st st' ∧ RingBitsExt B st st' ∧ out.length = r.length + 2 ∧
    (∀ e ∈ out, e.length = rr) ∧
    (∀ e ∈ out, ∀ i ∈ e, i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + (r.length + 1) ^ 3 * (22 * rr ^ 2) + 10 ∧
    (∀ e ∈ out, ∀ i ∈ e,
      stDeg st' i ≤ dC + (r.length + 1) * (d₀ + 3 * rr + r.length + 1) + 3 * rr + r.length + 5) := by
  intro rr B
  have hB2 : 2 ≤ B := two_le_maxConstBits ψ
  unfold ringEmitBerkowitzStep
  set m := r.length
  set stepSz := 1 + m * (9 * rr ^ 2 + rr) + m * (1 + m * (9 * rr ^ 2 + rr))
  have hqfold : ∀ k : ℕ, k ≤ m →
      let qRes := (List.range k).foldl
        (fun (acc : List (List ℕ) × List (List ℕ) × SLPState n) _ =>
          let q := ringEmitDot ψ r acc.2.1 acc.2.2
          let vNext := ringEmitMatVec ψ M' acc.2.1 q.2
          (q.1 :: acc.1, vNext.1, vNext.2))
        ([], s, st)
      StExt st qRes.2.2 ∧ RingBitsExt B st qRes.2.2 ∧ qRes.1.length = k ∧ qRes.2.1.length = m ∧
      (∀ e ∈ qRes.1, e.length = rr) ∧ (∀ e ∈ qRes.2.1, e.length = rr) ∧
      (∀ e ∈ qRes.1, ∀ i ∈ e, i < qRes.2.2.gates.length) ∧
      (∀ e ∈ qRes.2.1, ∀ i ∈ e, i < qRes.2.2.gates.length) ∧
      qRes.2.2.gates.length ≤ st.gates.length + k * stepSz ∧
      (∀ e ∈ qRes.1, ∀ i ∈ e, stDeg qRes.2.2 i ≤ (k + 1) * (d₀ + 3 * rr + m + 1)) ∧
      (∀ e ∈ qRes.2.1, ∀ i ∈ e, stDeg qRes.2.2 i ≤ (k + 1) * (d₀ + 3 * rr + m + 1)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨stExt_refl _, ringBitsExt_refl B _, rfl, hs_len_r, by simp, hs_len,
        by simp, hs, by simp, by simp, fun e he i hi => (hds e he i hi).trans (by nlinarith)⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hcur_eq : (List.range k).foldl _ ([], s, st) = pcur
      rcases pcur with ⟨qs, v, sCur⟩; dsimp only
      rw [hcur_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hse, hrb, hqlen, hvlen, hqel, hvel, hqlt, hvlt, hgates, hqdeg, hvdeg⟩ := ih_res
      have hdot := ringEmitDot_struct ψ hψ r v sCur hr_len hvel
        (fun e he i hi => lt_of_lt_of_le (hr e he i hi) hse.length_le) hvlt
        d₀ ((k + 1) * (d₀ + 3 * rr + m + 1))
        (fun e he i hi => by rw [stDeg_of_stExt hse (hr e he i hi)]; exact hdr e he i hi) hvdeg
      generalize hd_eq : ringEmitDot ψ r v sCur = pd; rcases pd with ⟨q, s1⟩; dsimp only
      rw [hd_eq] at hdot; dsimp only at hdot
      obtain ⟨hde, hdrb, hdlen, hdlt, hdgates, hddeg⟩ := hdot
      have hmv := ringEmitMatVec_struct ψ hψ M' v s1 hM'_el hvel
        (fun row hrow e he i hi => lt_of_lt_of_le (hM' row hrow e he i hi) (stExt_trans hse hde).length_le)
        (fun e he i hi => lt_of_lt_of_le (hvlt e he i hi) hde.length_le)
        d₀ ((k + 1) * (d₀ + 3 * rr + m + 1)) m hM'_row
        (fun row hrow e he i hi => by
          rw [stDeg_of_stExt (stExt_trans hse hde) (hM' row hrow e he i hi)]; exact hdM' row hrow e he i hi)
        (fun e he i hi => by rw [stDeg_of_stExt hde (hvlt e he i hi)]; exact hvdeg e he i hi)
      generalize hmv_eq : ringEmitMatVec ψ M' v s1 = pmv; rcases pmv with ⟨vNext, s2⟩; dsimp only
      rw [hmv_eq] at hmv; dsimp only at hmv
      obtain ⟨hmve, hmvrb, hmvlen, hmvel, hmvlt, hmvgates, hmvdeg⟩ := hmv
      have hzip_le : (r.zip v).length ≤ m := by rw [List.length_zip]; omega
      have hmin_le : min m v.length ≤ m := min_le_left _ _
      have hs1_le : s1.gates.length ≤ sCur.gates.length + (1 + m * (9 * rr ^ 2 + rr)) := by
        have hmul : (r.zip v).length * (9 * rr ^ 2 + rr) ≤ m * (9 * rr ^ 2 + rr) :=
          Nat.mul_le_mul_right _ hzip_le
        dsimp only [rr] at hmul ⊢
        omega
      have hs2_le : s2.gates.length ≤ s1.gates.length + m * (1 + m * (9 * rr ^ 2 + rr)) := by
        have h1 : 1 + min m v.length * (9 * rr ^ 2 + rr) ≤ 1 + m * (9 * rr ^ 2 + rr) := by
          have := Nat.mul_le_mul_right (9 * rr ^ 2 + rr) hmin_le; omega
        have h2 := Nat.mul_le_mul_left M'.length h1
        rw [hM'_len] at h2 hmvgates
        dsimp only [rr] at h1 h2 ⊢
        omega
      refine ⟨stExt_trans hse (stExt_trans hde hmve), ringBitsExt_trans hrb (ringBitsExt_trans hdrb hmvrb),
        by simp [hqlen], by rw [hmvlen, hM'_len], ?_, hmvel, ?_, hmvlt, ?_, ?_, ?_⟩
      · intro e he; rcases List.mem_cons.1 he with rfl | he; exacts [hdlen, hqel e he]
      · intro e he i hi
        rcases List.mem_cons.1 he with rfl | he
        · exact lt_of_lt_of_le (hdlt i hi) hmve.length_le
        · exact lt_of_lt_of_le (hqlt e he i hi) (stExt_trans hde hmve).length_le
      · have hmul : (k + 1) * stepSz = k * stepSz + stepSz := by ring
        have hstep_eq : stepSz = (1 + m * (9 * rr ^ 2 + rr)) + m * (1 + m * (9 * rr ^ 2 + rr)) := rfl
        omega
      · intro e he i hi
        rcases List.mem_cons.1 he with rfl | he
        · rw [stDeg_of_stExt hmve (hdlt i hi)]
          refine (hddeg i hi).trans ?_
          have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + 3 * rr + m + 1) := by
            have : 1 ≤ d₀ := hd₀
            omega
          have hmax : max 1 (d₀ + (k + 1) * (d₀ + 3 * rr + m + 1)) =
              d₀ + (k + 1) * (d₀ + 3 * rr + m + 1) := max_eq_right h1
          rw [hmax]
          have hstep_k : (k + 1 + 1) * (d₀ + 3 * rr + m + 1) =
              (k + 1) * (d₀ + 3 * rr + m + 1) + (d₀ + 3 * rr + m + 1) := by ring
          dsimp only [rr] at hstep_k ⊢
          omega
        · rw [stDeg_of_stExt (stExt_trans hde hmve) (hqlt e he i hi)]
          have hle : (k + 1) * (d₀ + 3 * rr + m + 1) ≤ (k + 2) * (d₀ + 3 * rr + m + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact (hqdeg e he i hi).trans hle
      · intro e he i hi
        refine (hmvdeg e he i hi).trans ?_
        have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + 3 * rr + m + 1) := by
          have : 1 ≤ d₀ := hd₀
          omega
        have hmax : max 1 (d₀ + (k + 1) * (d₀ + 3 * rr + m + 1)) =
            d₀ + (k + 1) * (d₀ + 3 * rr + m + 1) := max_eq_right h1
        rw [hmax]
        have hstep_k : (k + 1 + 1) * (d₀ + 3 * rr + m + 1) =
            (k + 1) * (d₀ + 3 * rr + m + 1) + (d₀ + 3 * rr + m + 1) := by ring
        dsimp only [rr] at hstep_k ⊢
        omega
  have hq_all := hqfold m le_rfl
  generalize hq_eq : (List.range m).foldl _ ([], s, st) = pq
  rcases pq with ⟨qsRev, v_unused, st1⟩; dsimp only
  rw [hq_eq] at hq_all; dsimp only at hq_all
  obtain ⟨hst1_ext, hrb1, hqs_len, _, hqs_el, _, hqs_lt, _, hst1_len, hqs_deg, _⟩ := hq_all
  rcases c with _ | ⟨c0, cRest⟩
  · simp at hc_len
  simp only [List.head?_cons]
  set qs := qsRev.reverse
  have hqs_el' : ∀ e ∈ qs, e.length = rr := fun e he => hqs_el e (List.mem_reverse.1 he)
  have hqs_lt' : ∀ e ∈ qs, ∀ i ∈ e, i < st1.gates.length := fun e he => hqs_lt e (List.mem_reverse.1 he)
  have hqs_deg' : ∀ e ∈ qs, ∀ i ∈ e, stDeg st1 i ≤ (m + 1) * (d₀ + 3 * rr + m + 1) :=
    fun e he => hqs_deg e (List.mem_reverse.1 he)
  have hc0_el : c0.length = rr := hc_el c0 List.mem_cons_self
  have hc0_lt : ∀ i ∈ c0, i < st1.gates.length := fun i hi =>
    lt_of_lt_of_le (hc c0 List.mem_cons_self i hi) hst1_ext.length_le
  have hc0_deg : ∀ i ∈ c0, stDeg st1 i ≤ dC := fun i hi => by
    rw [stDeg_of_stExt hst1_ext (hc c0 List.mem_cons_self i hi)]
    exact hdc c0 List.mem_cons_self i hi
  set Mbig := (m + 1) * (d₀ + 3 * rr + m + 1)
  have hcfold : ∀ k : ℕ, k ≤ m + 1 →
      let cTailRes := (List.range k).foldl
        (fun (acc : List (List ℕ) × SLPState n) idx0 =>
          let l := idx0 + 1
          let sCur := acc.2
          let t1Res := if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
            else ringSLPZero ψ.length sCur
          let acRes := ringSLPMul ψ a ((c0 :: cRest).getD (l - 1) []) t1Res.2
          let baseRes := ringSLPSub t1Res.1 acRes.1 acRes.2
          let inRes := if l ≥ 2 then
              (List.range (l - 1)).foldl
                (fun (inAcc : List ℕ × SLPState n) j =>
                  let qIdx := qs.getD (l - 2 - j) []
                  let cIdx := (c0 :: cRest).getD j []
                  let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
                  ringSLPSub inAcc.1 prodRes.1 prodRes.2)
                baseRes
            else baseRes
          (acc.1 ++ [inRes.1], inRes.2))
        ([], st1)
      StExt st1 cTailRes.2 ∧ RingBitsExt B st1 cTailRes.2 ∧ cTailRes.1.length = k ∧
      (∀ e ∈ cTailRes.1, e.length = rr) ∧
      (∀ e ∈ cTailRes.1, ∀ i ∈ e, i < cTailRes.2.gates.length) ∧
      cTailRes.2.gates.length ≤ st1.gates.length + k * (1 + 9 * rr ^ 2 + rr + m * (9 * rr ^ 2 + rr)) ∧
      (∀ e ∈ cTailRes.1, ∀ i ∈ e, stDeg cTailRes.2 i ≤ dC + Mbig + 3 * rr + m + 5) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨stExt_refl _, ringBitsExt_refl B _, rfl, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hacc_eq : (List.range k).foldl _ ([], st1) = pacc
      rcases pacc with ⟨out, sCur⟩; dsimp only
      rw [hacc_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hsc_ext, hsc_rb, hout_len, hout_el, hout_lt, hsc_len, hout_deg⟩ := ih_res
      set l := k + 1
      have hst_sCur : StExt st sCur := stExt_trans hst1_ext hsc_ext
      have ht1_spec : ∀ p : List ℕ × SLPState n,
          p = (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
            else ringSLPZero rr sCur) →
          StExt sCur p.2 ∧ RingBitsExt B sCur p.2 ∧ p.1.length = rr ∧
          (∀ i ∈ p.1, i < p.2.gates.length) ∧ (∀ i ∈ p.1, stDeg p.2 i ≤ dC) ∧
          p.2.gates.length ≤ sCur.gates.length + 1 := by
        intro p hp; subst hp
        by_cases hlt : l < (c0 :: cRest).length
        · rw [if_pos hlt]
          have hmem : (c0 :: cRest).getD l [] ∈ c0 :: cRest := by
            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
          refine ⟨stExt_refl _, ringBitsExt_refl B _, hc_el _ hmem,
            fun i hi => lt_of_lt_of_le (hc _ hmem i hi) hst_sCur.length_le,
            fun i hi => by rw [stDeg_of_stExt hst_sCur (hc _ hmem i hi)]; exact hdc _ hmem i hi,
            Nat.le_succ _⟩
        · rw [if_neg hlt]
          have hzs := ringSLPZero_struct rr sCur B hB2
          exact ⟨hzs.1, hzs.2.1, hzs.2.2.1, hzs.2.2.2.1,
            fun i hi => (hzs.2.2.2.2.2 i hi).trans hdC, hzs.2.2.2.2.1⟩
      generalize ht1_eq : (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
        else ringSLPZero rr sCur) = pt1
      have ht1_res := ht1_spec pt1 ht1_eq.symm
      rcases pt1 with ⟨t1, s1⟩; dsimp only at ht1_res ⊢
      obtain ⟨hs1_ext, hs1_rb, ht1_len, ht1_lt, ht1_deg, hs1_gates⟩ := ht1_res
      have hs1_all : StExt st s1 := stExt_trans hst_sCur hs1_ext
      have hlm1 : l - 1 < (c0 :: cRest).length := by omega
      have hcm1_mem : (c0 :: cRest).getD (l - 1) [] ∈ c0 :: cRest := by
        rw [List.getD_eq_getElem _ _ hlm1]; exact List.getElem_mem hlm1
      have hac := ringSLPMul_struct ψ hψ a ((c0 :: cRest).getD (l - 1) []) s1 ha_len (hc_el _ hcm1_mem)
        (fun i hi => lt_of_lt_of_le (ha i hi) hs1_all.length_le)
        (fun i hi => lt_of_lt_of_le (hc _ hcm1_mem i hi) hs1_all.length_le) d₀ dC
        (fun i hi => by rw [stDeg_of_stExt hs1_all (ha i hi)]; exact hda i hi)
        (fun i hi => by rw [stDeg_of_stExt hs1_all (hc _ hcm1_mem i hi)]; exact hdc _ hcm1_mem i hi)
      generalize hac_eq : ringSLPMul ψ a ((c0 :: cRest).getD (l - 1) []) s1 = pac
      rcases pac with ⟨ac, s2⟩; dsimp only
      rw [hac_eq] at hac; dsimp only at hac
      obtain ⟨hs2_ext, hs2_rb, hac_len, hac_lt, hs2_gates, hac_deg⟩ := hac
      have hbase := ringSLPSub_struct rr t1 ac s2 B ht1_len hac_len
        (fun i hi => lt_of_lt_of_le (ht1_lt i hi) hs2_ext.length_le) hac_lt
        dC (max 1 (d₀ + dC) + 3 * rr)
        (fun i hi => by rw [stDeg_of_stExt hs2_ext (ht1_lt i hi)]; exact ht1_deg i hi)
        hac_deg
      generalize hbase_eq : ringSLPSub t1 ac s2 = pbase
      rcases pbase with ⟨base, s3⟩
      rw [hbase_eq] at hbase; dsimp only at hbase
      obtain ⟨hs3_ext, hs3_rb, hbase_len, hbase_lt, hs3_gates, hbase_deg⟩ := hbase
      have hs13 : StExt sCur s3 := stExt_trans hs1_ext (stExt_trans hs2_ext hs3_ext)
      have hrb13 : RingBitsExt B sCur s3 := ringBitsExt_trans hs1_rb (ringBitsExt_trans hs2_rb hs3_rb)
      have hd0_le : d₀ ≤ Mbig := by dsimp [Mbig]; nlinarith
      have hbase_deg' : ∀ i ∈ base, stDeg s3 i ≤ Mbig + dC + 3 * rr + 1 := fun i hi => by
        have h1 := hbase_deg i hi
        have h2 : max dC (max 1 (d₀ + dC) + 3 * rr) + 1 ≤ Mbig + dC + 3 * rr + 1 := by omega
        exact h1.trans h2
      have hin_fold : ∀ t : ℕ, t ≤ l - 1 →
          let inRes := (List.range t).foldl
            (fun (inAcc : List ℕ × SLPState n) j =>
              let qIdx := qs.getD (l - 2 - j) []
              let cIdx := (c0 :: cRest).getD j []
              let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
              ringSLPSub inAcc.1 prodRes.1 prodRes.2)
            (base, s3)
          StExt s3 inRes.2 ∧ RingBitsExt B s3 inRes.2 ∧ inRes.1.length = rr ∧
          (∀ i ∈ inRes.1, i < inRes.2.gates.length) ∧
          inRes.2.gates.length ≤ s3.gates.length + t * (9 * rr ^ 2 + rr) ∧
          (∀ i ∈ inRes.1, stDeg inRes.2 i ≤ Mbig + dC + 3 * rr + 1 + t) := by
        intro t ht
        induction t with
        | zero =>
          exact ⟨stExt_refl _, ringBitsExt_refl B _, hbase_len, hbase_lt, by simp, hbase_deg'⟩
        | succ t iht =>
          have iht_res := iht (Nat.le_of_succ_le ht)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          generalize hin_eq : (List.range t).foldl _ (base, s3) = pin
          rcases pin with ⟨r0, sA0⟩; dsimp only
          rw [hin_eq] at iht_res; dsimp only at iht_res
          obtain ⟨hsA_ext, hrbA, hr0_len, hr0_lt, hsA_gates, hr0_deg⟩ := iht_res
          set qIdx := qs.getD (l - 2 - t) []
          set cIdx := (c0 :: cRest).getD t []
          have hq_mem : qIdx ∈ qs := by
            have hql : l - 2 - t < qs.length := by simp [qs, hqs_len]; omega
            dsimp [qIdx]; rw [List.getD_eq_getElem _ _ hql]; exact List.getElem_mem hql
          have hc_mem : cIdx ∈ c0 :: cRest := by
            have hcl : t < (c0 :: cRest).length := by omega
            dsimp [cIdx]; rw [List.getD_eq_getElem _ _ hcl]; exact List.getElem_mem hcl
          have hsA0_st1 : StExt st1 sA0 := stExt_trans (stExt_trans hsc_ext hs13) hsA_ext
          have hsA0_st : StExt st sA0 := stExt_trans hst1_ext hsA0_st1
          have hpr := ringSLPMul_struct ψ hψ qIdx cIdx sA0 (hqs_el' _ hq_mem) (hc_el _ hc_mem)
            (fun i hi => lt_of_lt_of_le (hqs_lt' _ hq_mem i hi) hsA0_st1.length_le)
            (fun i hi => lt_of_lt_of_le (hc _ hc_mem i hi) hsA0_st.length_le)
            Mbig dC
            (fun i hi => by rw [stDeg_of_stExt hsA0_st1 (hqs_lt' _ hq_mem i hi)]; exact hqs_deg' _ hq_mem i hi)
            (fun i hi => by rw [stDeg_of_stExt hsA0_st (hc _ hc_mem i hi)]; exact hdc _ hc_mem i hi)
          generalize hpr_eq : ringSLPMul ψ qIdx cIdx sA0 = ppr
          rcases ppr with ⟨prodIdx, sA⟩; dsimp only
          rw [hpr_eq] at hpr; dsimp only at hpr
          obtain ⟨hpr_ext, hpr_rb, hpr_len, hpr_lt, hpr_gates, hpr_deg⟩ := hpr
          have hsub := ringSLPSub_struct rr r0 prodIdx sA B hr0_len hpr_len
            (fun i hi => lt_of_lt_of_le (hr0_lt i hi) hpr_ext.length_le) hpr_lt
            (Mbig + dC + 3 * rr + 1 + t) (max 1 (Mbig + dC) + 3 * rr)
            (fun i hi => by rw [stDeg_of_stExt hpr_ext (hr0_lt i hi)]; exact hr0_deg i hi)
            hpr_deg
          generalize hsub_eq : ringSLPSub r0 prodIdx sA = psub
          rcases psub with ⟨r1, s4⟩; dsimp only
          rw [hsub_eq] at hsub; dsimp only at hsub
          obtain ⟨hsub_ext, hsub_rb, hr1_len, hr1_lt, hs4_gates, hr1_deg⟩ := hsub
          refine ⟨stExt_trans hsA_ext (stExt_trans hpr_ext hsub_ext),
            ringBitsExt_trans hrbA (ringBitsExt_trans hpr_rb hsub_rb), hr1_len, hr1_lt, ?_, ?_⟩
          · have hmul : (t + 1) * (9 * rr ^ 2 + rr) = t * (9 * rr ^ 2 + rr) + (9 * rr ^ 2 + rr) := by ring
            dsimp only [rr] at *
            omega
          · intro i hi
            have h1 := hr1_deg i hi
            have h2 : max (Mbig + dC + 3 * rr + 1 + t) (max 1 (Mbig + dC) + 3 * rr) + 1 ≤
                Mbig + dC + 3 * rr + 1 + (t + 1) := by omega
            exact h1.trans h2
      have hres_inv : ∀ pr : List ℕ × SLPState n,
          pr = (if l ≥ 2 then
              (List.range (l - 1)).foldl (fun (inAcc : List ℕ × SLPState n) j =>
                let qIdx := qs.getD (l - 2 - j) []
                let cIdx := (c0 :: cRest).getD j []
                let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
                ringSLPSub inAcc.1 prodRes.1 prodRes.2) (base, s3)
            else (base, s3)) →
          StExt s3 pr.2 ∧ RingBitsExt B s3 pr.2 ∧ pr.1.length = rr ∧
          (∀ i ∈ pr.1, i < pr.2.gates.length) ∧
          pr.2.gates.length ≤ s3.gates.length + m * (9 * rr ^ 2 + rr) ∧
          (∀ i ∈ pr.1, stDeg pr.2 i ≤ dC + Mbig + 3 * rr + m + 5) := by
        intro pr hpr; subst hpr
        by_cases hl2 : l ≥ 2
        · rw [if_pos hl2]
          have hin_res := hin_fold (l - 1) le_rfl
          have hm1 : l - 1 ≤ m := by omega
          have hmul : (l - 1) * (9 * rr ^ 2 + rr) ≤ m * (9 * rr ^ 2 + rr) :=
            Nat.mul_le_mul_right _ hm1
          refine ⟨hin_res.1, hin_res.2.1, hin_res.2.2.1, hin_res.2.2.2.1,
            hin_res.2.2.2.2.1.trans (by omega), fun i hi => (hin_res.2.2.2.2.2 i hi).trans (by omega)⟩
        · rw [if_neg hl2]
          exact ⟨stExt_refl _, ringBitsExt_refl B _, hbase_len, hbase_lt, Nat.le_add_right _ _,
            fun i hi => (hbase_deg' i hi).trans (by omega)⟩
      generalize hfin_eq : (if l ≥ 2 then _ else (base, s3)) = pfin
      have hfin_res := hres_inv pfin hfin_eq.symm
      rcases pfin with ⟨res, s4⟩; dsimp only at hfin_res ⊢
      obtain ⟨hs34_ext, hrb34, hres_len, hres_lt, hs4_gates, hres_deg⟩ := hfin_res
      have hs_step : StExt sCur s4 := stExt_trans hs13 hs34_ext
      have hrb_step : RingBitsExt B sCur s4 := ringBitsExt_trans hrb13 hrb34
      refine ⟨stExt_trans hsc_ext hs_step, ringBitsExt_trans hsc_rb hrb_step,
        by simp only [List.length_append, List.length_cons, List.length_nil]; omega, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hout_el e he
        · rw [List.mem_singleton.1 he]; exact hres_len
      · intro e he i hi
        rcases List.mem_append.1 he with he | he
        · exact lt_of_lt_of_le (hout_lt e he i hi) hs_step.length_le
        · rw [List.mem_singleton.1 he] at hi; exact hres_lt i hi
      · have htot : s4.gates.length ≤ sCur.gates.length + (1 + 9 * rr ^ 2 + rr + m * (9 * rr ^ 2 + rr)) := by
          dsimp only [rr] at *
          omega
        have hmul : (k + 1) * (1 + 9 * rr ^ 2 + rr + m * (9 * rr ^ 2 + rr)) =
            k * (1 + 9 * rr ^ 2 + rr + m * (9 * rr ^ 2 + rr)) +
              (1 + 9 * rr ^ 2 + rr + m * (9 * rr ^ 2 + rr)) := by ring
        dsimp only [rr, l] at *
        omega
      · intro e he i hi
        rcases List.mem_append.1 he with he | he
        · rw [stDeg_of_stExt hs_step (hout_lt e he i hi)]; exact hout_deg e he i hi
        · rw [List.mem_singleton.1 he] at hi; exact hres_deg i hi
  have hc_all := hcfold (m + 1) le_rfl
  generalize hc_eq : (List.range (m + 1)).foldl _ ([], st1) = pc
  rcases pc with ⟨cTail, st3⟩
  rw [hc_eq] at hc_all; dsimp only at hc_all
  obtain ⟨hst3_ext, hrb3, htail_len, htail_el, htail_lt, hst3_len, htail_deg⟩ := hc_all
  rw [hq_eq]; dsimp only
  rw [hc_eq]; dsimp only
  refine ⟨stExt_trans hst1_ext hst3_ext, ringBitsExt_trans hrb1 hrb3, by simp [htail_len, m],
    ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hc0_el
    · exact htail_el e he
  · intro e he i hi
    rcases List.mem_cons.1 he with rfl | he
    · exact lt_of_lt_of_le (hc0_lt i hi) hst3_ext.length_le
    · exact htail_lt e he i hi
  · have hb := ring_berkowitz_gate_bound m rr hψ
    dsimp only [stepSz] at hst1_len
    omega
  · intro e he i hi
    rcases List.mem_cons.1 he with rfl | he
    · rw [stDeg_of_stExt hst3_ext (hc0_lt i hi)]
      exact (hc0_deg i hi).trans (by omega)
    · exact htail_deg e he i hi

theorem ringEmitBerkowitzStep_eval {n m : ℕ} {R : Type*} [CommRing R] (ψ : List ℤ)
    (hψ : 1 ≤ ψ.length) (Mat : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (a : List ℕ) (r s : List (List ℕ)) (M' : List (List (List ℕ))) (c : List (List ℕ))
    (st : SLPState n)
    (ha_len : a.length = ψ.length) (hr_el : ∀ e ∈ r, e.length = ψ.length)
    (hs_el : ∀ e ∈ s, e.length = ψ.length) (hM'_el : ∀ row ∈ M', ∀ e ∈ row, e.length = ψ.length)
    (hc_el : ∀ e ∈ c, e.length = ψ.length)
    (ha : ∀ i ∈ a, i < st.gates.length)
    (hr : ∀ e ∈ r, ∀ i ∈ e, i < st.gates.length)
    (hs : ∀ e ∈ s, ∀ i ∈ e, i < st.gates.length)
    (hM' : ∀ row ∈ M', ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (hc : ∀ e ∈ c, ∀ i ∈ e, i < st.gates.length)
    (hr_len : r.length = m) (hs_len : s.length = m) (hM'_len : M'.length = m)
    (hM'_row : ∀ row ∈ M', row.length = m) (hc_len : c.length = m + 1)
    (x : Fin n → R) (α : R) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (ha_val : ringStVal ψ.length st x α a = Mat 0 0)
    (hr_val : ∀ j : Fin m, ringStVal ψ.length st x α (r.getD j []) = Mat 0 j.succ)
    (hs_val : ∀ i : Fin m, ringStVal ψ.length st x α (s.getD i []) = Mat i.succ 0)
    (hM'_val : ∀ i j : Fin m, ringStVal ψ.length st x α ((M'.getD i []).getD j []) = Mat i.succ j.succ)
    (hc_val : ∀ j : ℕ, j < m + 1 →
      ringStVal ψ.length st x α (c.getD j []) = (Mat.submatrix Fin.succ Fin.succ).charpoly.coeff (m - j)) :
    let (out, st') := ringEmitBerkowitzStep ψ a r s M' c st
    out.length = m + 2 ∧
    ∀ l : ℕ, l < m + 2 →
      ringStVal ψ.length st' x α (out.getD l []) = Mat.charpoly.coeff (m + 1 - l) := by
  set rr := ψ.length
  let Msub : Matrix (Fin m) (Fin m) R := Mat.submatrix Fin.succ Fin.succ
  let rVec : Fin m → R := fun j => Mat 0 j.succ
  let sVec : Fin m → R := fun i => Mat i.succ 0
  let qFun : ℕ → R := fun k => dotProduct rVec ((Msub ^ k) *ᵥ sVec)
  have hchar := charpoly_succ_eq_berkowitz Mat
  unfold ringEmitBerkowitzStep
  rw [hr_len]
  have hq_inv : ∀ k : ℕ, k ≤ m →
      let qRes := (List.range k).foldl
        (fun (acc : List (List ℕ) × List (List ℕ) × SLPState n) _ =>
          let q := ringEmitDot ψ r acc.2.1 acc.2.2
          let vNext := ringEmitMatVec ψ M' acc.2.1 q.2
          (q.1 :: acc.1, vNext.1, vNext.2))
        ([], s, st)
      StExt st qRes.2.2 ∧ qRes.1.length = k ∧ qRes.2.1.length = m ∧
      (∀ e ∈ qRes.1, e.length = rr) ∧ (∀ e ∈ qRes.2.1, e.length = rr) ∧
      (∀ e ∈ qRes.1, ∀ i ∈ e, i < qRes.2.2.gates.length) ∧
      (∀ e ∈ qRes.2.1, ∀ i ∈ e, i < qRes.2.2.gates.length) ∧
      (∀ j : Fin m, ringStVal rr qRes.2.2 x α (qRes.2.1.getD j []) = ((Msub ^ k) *ᵥ sVec) j) ∧
      (∀ j : ℕ, j < k → ringStVal rr qRes.2.2 x α (qRes.1.reverse.getD j []) = qFun j) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, pow_zero, Matrix.one_mulVec]
      exact ⟨stExt_refl _, rfl, hs_len, by simp, hs_el, by simp, hs, hs_val, fun _ h => by omega⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hcur_eq : (List.range k).foldl _ ([], s, st) = pcur
      rcases pcur with ⟨qs, v, sCur⟩; dsimp only
      rw [hcur_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hse, hqlen, hvlen, hqel, hvel, hqlt, hvlt, hv_val, hq_val⟩ := ih_res
      have hd_s := ringEmitDot_ext ψ hψ r v sCur hr_el hvel
        (fun e he i hi => lt_of_lt_of_le (hr e he i hi) hse.length_le) hvlt
      have hd_ev := ringEmitDot_eval ψ hψ r v sCur hr_el hvel
        (fun e he i hi => lt_of_lt_of_le (hr e he i hi) hse.length_le) hvlt x α hα
      generalize hd_eq : ringEmitDot ψ r v sCur = pd; rcases pd with ⟨q, s1⟩; dsimp only
      rw [hd_eq] at hd_s hd_ev; dsimp only at hd_s hd_ev
      obtain ⟨hde, hdlen, hdlt⟩ := hd_s
      have hmv_s := ringEmitMatVec_ext ψ hψ M' v s1 hM'_el hvel
        (fun row hrow e he i hi => lt_of_lt_of_le (hM' row hrow e he i hi) (stExt_trans hse hde).length_le)
        (fun e he i hi => lt_of_lt_of_le (hvlt e he i hi) hde.length_le)
      have hmv_ev := ringEmitMatVec_eval ψ hψ M' v s1 hM'_el hvel
        (fun row hrow e he i hi => lt_of_lt_of_le (hM' row hrow e he i hi) (stExt_trans hse hde).length_le)
        (fun e he i hi => lt_of_lt_of_le (hvlt e he i hi) hde.length_le) x α hα
      generalize hmv_eq : ringEmitMatVec ψ M' v s1 = pmv; rcases pmv with ⟨vNext, s2⟩; dsimp only
      rw [hmv_eq] at hmv_s hmv_ev; dsimp only at hmv_s hmv_ev
      obtain ⟨hmve, hmvlen, hmvel, hmvlt⟩ := hmv_s
      have hs12 : StExt sCur s2 := stExt_trans hde hmve
      have hsum_zip : ∀ (k : ℕ) (l₁ l₂ : List (List ℕ)) (f g : List ℕ → R),
          l₁.length = k → l₂.length = k →
          ((l₁.zip l₂).map fun p => f p.1 * g p.2).sum =
            ∑ i : Fin k, f (l₁.getD i.1 []) * g (l₂.getD i.1 []) := by
        intro k
        induction k with
        | zero =>
          intro l₁ l₂ f g hl₁ hl₂
          obtain rfl : l₁ = [] := List.length_eq_zero_iff.mp hl₁
          obtain rfl : l₂ = [] := List.length_eq_zero_iff.mp hl₂
          simp
        | succ m' ihm =>
          intro l₁ l₂ f g hl₁ hl₂
          cases l₁ with
          | nil => simp at hl₁
          | cons a1 l₁ =>
            cases l₂ with
            | nil => simp at hl₂
            | cons b1 l₂ =>
              simp only [List.length_cons, Nat.succ.injEq] at hl₁ hl₂
              rw [List.zip_cons_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
              simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
              rw [ihm l₁ l₂ f g hl₁ hl₂]
      refine ⟨stExt_trans hse hs12, by simp [hqlen], by rw [hmvlen, hM'_len], ?_, hmvel, ?_, hmvlt, ?_, ?_⟩
      · intro e he; rcases List.mem_cons.1 he with rfl | he; exacts [hdlen, hqel e he]
      · intro e he i hi
        rcases List.mem_cons.1 he with rfl | he
        · exact lt_of_lt_of_le (hdlt i hi) hmve.length_le
        · exact lt_of_lt_of_le (hqlt e he i hi) hs12.length_le
      · intro j
        have hj_lt : j.1 < vNext.length := by rw [hmvlen, hM'_len]; exact j.2
        have hj_M : j.1 < M'.length := by rw [hM'_len]; exact j.2
        have hmap1 : ringStVal rr s2 x α (vNext.getD j.1 []) =
            (vNext.map (ringStVal rr s2 x α)).getD j.1 0 := by
          rw [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by simp [hj_lt]),
            List.getElem_map]
        have hmap2 : (M'.map fun row =>
            ((row.zip v).map fun p => ringStVal rr s1 x α p.1 * ringStVal rr s1 x α p.2).sum).getD j.1 0 =
            (((M'[j.1]'hj_M).zip v).map fun p => ringStVal rr s1 x α p.1 * ringStVal rr s1 x α p.2).sum := by
          rw [List.getD_eq_getElem _ _ (by simp [hj_M]), List.getElem_map]
        rw [hmap1, hmv_ev, hmap2, pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        have hrow_len : (M'[j.1]'hj_M).length = m := hM'_row _ (List.getElem_mem hj_M)
        rw [hsum_zip m _ _ (ringStVal rr s1 x α) (ringStVal rr s1 x α) hrow_len hvlen]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hMij_mem : (M'[j.1]'hj_M).getD i.1 [] ∈ M'[j.1]'hj_M := by
          rw [List.getD_eq_getElem _ _ (by rw [hrow_len]; exact i.2)]; exact List.getElem_mem _
        have hMij_eq : (M'[j.1]'hj_M).getD i.1 [] = (M'.getD j.1 []).getD i.1 [] := by
          rw [List.getD_eq_getElem _ _ hj_M]
        have hvi_mem : v.getD i.1 [] ∈ v := by
          rw [List.getD_eq_getElem _ _ (by rw [hvlen]; exact i.2)]; exact List.getElem_mem _
        rw [ringStVal_of_stExt rr (stExt_trans hse hde) x α (hM' _ (List.getElem_mem hj_M) _ hMij_mem)
            (hM'_el _ (List.getElem_mem hj_M) _ hMij_mem), hMij_eq, hM'_val j i,
          ringStVal_of_stExt rr hde x α (hvlt _ hvi_mem) (hvel _ hvi_mem), hv_val i]
        rfl
      · intro j hj
        rw [List.reverse_cons]
        have hqrev_len : qs.reverse.length = k := by simp [hqlen]
        by_cases hjk : j < k
        · have hjr : j < qs.reverse.length := by omega
          rw [List.getD_append _ _ _ _ hjr]
          have hmem : qs.reverse.getD j [] ∈ qs := by
            rw [List.getD_eq_getElem _ _ hjr]
            exact List.mem_reverse.1 (List.getElem_mem hjr)
          rw [ringStVal_of_stExt rr hs12 x α (hqlt _ hmem) (hqel _ hmem)]
          exact hq_val j hjk
        · have hjk_eq : j = k := by omega
          subst hjk_eq
          rw [List.getD_append_right _ _ _ _ (by omega), hqrev_len, Nat.sub_self, List.getD_cons_zero]
          rw [ringStVal_of_stExt rr hmve x α hdlt hdlen, hd_ev,
            hsum_zip m _ _ (ringStVal rr sCur x α) (ringStVal rr sCur x α) hr_len hvlen]
          simp only [qFun, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hri_mem : r.getD i.1 [] ∈ r := by
            rw [List.getD_eq_getElem _ _ (by rw [hr_len]; exact i.2)]; exact List.getElem_mem _
          have hvi_mem : v.getD i.1 [] ∈ v := by
            rw [List.getD_eq_getElem _ _ (by rw [hvlen]; exact i.2)]; exact List.getElem_mem _
          rw [ringStVal_of_stExt rr hse x α (hr _ hri_mem) (hr_el _ hri_mem), hr_val i, hv_val i]
  have hq_all := hq_inv m le_rfl
  generalize hq_eq : (List.range m).foldl _ ([], s, st) = pq
  rcases pq with ⟨qsRev, v_unused, st1⟩; dsimp only
  rw [hq_eq] at hq_all; dsimp only at hq_all
  obtain ⟨hst1_ext, hqs_len, _, hqs_el, _, hqs_lt, _, _, hqs_val⟩ := hq_all
  rcases c with _ | ⟨c0, cRest⟩
  · simp at hc_len
  simp only [List.head?_cons]
  set qs := qsRev.reverse
  have hqs_el' : ∀ e ∈ qs, e.length = rr := fun e he => hqs_el e (List.mem_reverse.1 he)
  have hqs_lt' : ∀ e ∈ qs, ∀ i ∈ e, i < st1.gates.length := fun e he => hqs_lt e (List.mem_reverse.1 he)
  have hqs_val' : ∀ k, k < m → ringStVal rr st1 x α (qs.getD k []) = qFun k := hqs_val
  have hcfold : ∀ k : ℕ, k ≤ m + 1 →
      let cTailRes := (List.range k).foldl
        (fun (acc : List (List ℕ) × SLPState n) idx0 =>
          let l := idx0 + 1
          let sCur := acc.2
          let t1Res := if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
            else ringSLPZero ψ.length sCur
          let acRes := ringSLPMul ψ a ((c0 :: cRest).getD (l - 1) []) t1Res.2
          let baseRes := ringSLPSub t1Res.1 acRes.1 acRes.2
          let inRes := if l ≥ 2 then
              (List.range (l - 1)).foldl
                (fun (inAcc : List ℕ × SLPState n) j =>
                  let qIdx := qs.getD (l - 2 - j) []
                  let cIdx := (c0 :: cRest).getD j []
                  let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
                  ringSLPSub inAcc.1 prodRes.1 prodRes.2)
                baseRes
            else baseRes
          (acc.1 ++ [inRes.1], inRes.2))
        ([], st1)
      StExt st1 cTailRes.2 ∧ cTailRes.1.length = k ∧
      (∀ e ∈ cTailRes.1, e.length = rr) ∧
      (∀ e ∈ cTailRes.1, ∀ i ∈ e, i < cTailRes.2.gates.length) ∧
      (∀ idx0 : ℕ, idx0 < k →
        ringStVal rr cTailRes.2 x α (cTailRes.1.getD idx0 []) =
          Mat.charpoly.coeff (m + 1 - (idx0 + 1))) := by
    intro k hk
    induction k with
    | zero => exact ⟨stExt_refl _, rfl, by simp, by simp, fun _ h => by simp at h⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hacc_eq : (List.range k).foldl _ ([], st1) = pacc
      rcases pacc with ⟨out, sCur⟩; dsimp only
      rw [hacc_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hsc_ext, hout_len, hout_el, hout_lt, hout_val⟩ := ih_res
      set l := k + 1
      have hst_sCur : StExt st sCur := stExt_trans hst1_ext hsc_ext
      have ht1_spec : ∀ p : List ℕ × SLPState n,
          p = (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
            else ringSLPZero rr sCur) →
          StExt sCur p.2 ∧ p.1.length = rr ∧ (∀ i ∈ p.1, i < p.2.gates.length) ∧
          ringStVal rr p.2 x α p.1 =
            (if l < m + 1 then Msub.charpoly.coeff (m - l) else 0) := by
        intro p hp; subst hp
        by_cases hlt : l < (c0 :: cRest).length
        · rw [if_pos hlt]
          have hmem : (c0 :: cRest).getD l [] ∈ c0 :: cRest := by
            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
          have hlt' : l < m + 1 := by omega
          refine ⟨stExt_refl _, hc_el _ hmem,
            fun i hi => lt_of_lt_of_le (hc _ hmem i hi) hst_sCur.length_le, ?_⟩
          rw [if_pos hlt', ringStVal_of_stExt rr hst_sCur x α (hc _ hmem) (hc_el _ hmem)]
          exact hc_val l hlt'
        · rw [if_neg hlt]
          have hzs := ringSLPZero_struct rr sCur 2 le_rfl
          have hnot' : ¬ l < m + 1 := by omega
          rw [if_neg hnot']
          exact ⟨hzs.1, hzs.2.2.1, hzs.2.2.2.1, ringSLPZero_eval rr sCur x α⟩
      generalize ht1_eq : (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
        else ringSLPZero rr sCur) = pt1
      have ht1_res := ht1_spec pt1 ht1_eq.symm
      rcases pt1 with ⟨t1, s1⟩; dsimp only at ht1_res ⊢
      obtain ⟨hs1_ext, ht1_len, ht1_lt, ht1_val⟩ := ht1_res
      have hs1_all : StExt st s1 := stExt_trans hst_sCur hs1_ext
      have hlm1 : l - 1 < (c0 :: cRest).length := by omega
      have hcm1_mem : (c0 :: cRest).getD (l - 1) [] ∈ c0 :: cRest := by
        rw [List.getD_eq_getElem _ _ hlm1]; exact List.getElem_mem hlm1
      have hac_s := ringSLPMul_ext ψ hψ a ((c0 :: cRest).getD (l - 1) []) s1 ha_len (hc_el _ hcm1_mem)
        (fun i hi => lt_of_lt_of_le (ha i hi) hs1_all.length_le)
        (fun i hi => lt_of_lt_of_le (hc _ hcm1_mem i hi) hs1_all.length_le)
      have hac_ev := ringSLPMul_eval ψ hψ a ((c0 :: cRest).getD (l - 1) []) s1 ha_len (hc_el _ hcm1_mem)
        (fun i hi => lt_of_lt_of_le (ha i hi) hs1_all.length_le)
        (fun i hi => lt_of_lt_of_le (hc _ hcm1_mem i hi) hs1_all.length_le) x α hα
      generalize hac_eq : ringSLPMul ψ a ((c0 :: cRest).getD (l - 1) []) s1 = pac
      rcases pac with ⟨ac, s2⟩; dsimp only
      rw [hac_eq] at hac_s hac_ev; dsimp only at hac_s hac_ev
      obtain ⟨hs2_ext, hac_len, hac_lt⟩ := hac_s
      have hbase_s := ringSLPSub_struct rr t1 ac s2 2 ht1_len hac_len
        (fun i hi => lt_of_lt_of_le (ht1_lt i hi) hs2_ext.length_le) hac_lt
        (maxStDeg s2) (maxStDeg s2)
        (fun i hi => stDeg_le_maxStDeg s2 (lt_of_lt_of_le (ht1_lt i hi) hs2_ext.length_le))
        (fun i hi => stDeg_le_maxStDeg s2 (hac_lt i hi))
      have hbase_ev := ringSLPSub_eval rr t1 ac s2 ht1_len hac_len
        (fun i hi => lt_of_lt_of_le (ht1_lt i hi) hs2_ext.length_le) hac_lt x α
      generalize hbase_eq : ringSLPSub t1 ac s2 = pbase
      rcases pbase with ⟨base, s3⟩
      rw [hbase_eq] at hbase_s hbase_ev; dsimp only at hbase_s hbase_ev
      obtain ⟨hs3_ext, _, hbase_len, hbase_lt, _, _⟩ := hbase_s
      have hbase_val : ringStVal rr s3 x α base =
          ((Polynomial.X - Polynomial.C (Mat 0 0)) * Msub.charpoly).coeff (m + 1 - l) := by
        rw [hbase_ev, ringStVal_of_stExt rr hs2_ext x α ht1_lt ht1_len, ht1_val, hac_ev,
          ringStVal_of_stExt rr hs1_all x α ha ha_len, ha_val,
          ringStVal_of_stExt rr hs1_all x α (hc _ hcm1_mem) (hc_el _ hcm1_mem), hc_val (l - 1) (by omega)]
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases hlt : l < m + 1
        · have hml : m + 1 - l = (m - l) + 1 := by omega
          have heq1 : m - l + 1 = m - (l - 1) := by omega
          rw [if_pos hlt, hml, Polynomial.coeff_X_mul, heq1]
        · have h0 : m + 1 - l = 0 := by omega
          have hml1 : m - (l - 1) = 0 := by omega
          rw [if_neg hlt, h0, Polynomial.coeff_X_mul_zero, zero_sub, hml1]
          simp [Msub]
      have hin_eval : ∀ t : ℕ, t ≤ l - 1 →
          let inRes := (List.range t).foldl
            (fun (inAcc : List ℕ × SLPState n) j =>
              let qIdx := qs.getD (l - 2 - j) []
              let cIdx := (c0 :: cRest).getD j []
              let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
              ringSLPSub inAcc.1 prodRes.1 prodRes.2)
            (base, s3)
          StExt s3 inRes.2 ∧ inRes.1.length = rr ∧ (∀ i ∈ inRes.1, i < inRes.2.gates.length) ∧
          ringStVal rr inRes.2 x α inRes.1 =
            ringStVal rr s3 x α base -
              ∑ j ∈ Finset.range t, Msub.charpoly.coeff (m - j) * qFun (l - 2 - j) := by
        intro t ht
        induction t with
        | zero => exact ⟨stExt_refl _, hbase_len, hbase_lt, by simp⟩
        | succ t iht =>
          have iht_res := iht (Nat.le_of_succ_le ht)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          generalize hin_eq : (List.range t).foldl _ (base, s3) = pin
          rcases pin with ⟨r0, sA0⟩; dsimp only
          rw [hin_eq] at iht_res; dsimp only at iht_res
          obtain ⟨hsA_ext, hr0_len, hr0_lt, hr0_val⟩ := iht_res
          set qIdx := qs.getD (l - 2 - t) []
          set cIdx := (c0 :: cRest).getD t []
          have hq_mem : qIdx ∈ qs := by
            have hql : l - 2 - t < qs.length := by simp [qs, hqs_len]; omega
            dsimp [qIdx]; rw [List.getD_eq_getElem _ _ hql]; exact List.getElem_mem hql
          have hc_mem : cIdx ∈ c0 :: cRest := by
            have hcl : t < (c0 :: cRest).length := by omega
            dsimp [cIdx]; rw [List.getD_eq_getElem _ _ hcl]; exact List.getElem_mem hcl
          have hs13 : StExt sCur s3 := stExt_trans hs1_ext (stExt_trans hs2_ext hs3_ext)
          have hsA0_st1 : StExt st1 sA0 := stExt_trans (stExt_trans hsc_ext hs13) hsA_ext
          have hsA0_st : StExt st sA0 := stExt_trans hst1_ext hsA0_st1
          have hpr_s := ringSLPMul_ext ψ hψ qIdx cIdx sA0 (hqs_el' _ hq_mem) (hc_el _ hc_mem)
            (fun i hi => lt_of_lt_of_le (hqs_lt' _ hq_mem i hi) hsA0_st1.length_le)
            (fun i hi => lt_of_lt_of_le (hc _ hc_mem i hi) hsA0_st.length_le)
          have hpr_ev := ringSLPMul_eval ψ hψ qIdx cIdx sA0 (hqs_el' _ hq_mem) (hc_el _ hc_mem)
            (fun i hi => lt_of_lt_of_le (hqs_lt' _ hq_mem i hi) hsA0_st1.length_le)
            (fun i hi => lt_of_lt_of_le (hc _ hc_mem i hi) hsA0_st.length_le) x α hα
          generalize hpr_eq : ringSLPMul ψ qIdx cIdx sA0 = ppr
          rcases ppr with ⟨prodIdx, sA⟩; dsimp only
          rw [hpr_eq] at hpr_s hpr_ev; dsimp only at hpr_s hpr_ev
          obtain ⟨hpr_ext, hpr_len, hpr_lt⟩ := hpr_s
          have hsub_s := ringSLPSub_struct rr r0 prodIdx sA 2 hr0_len hpr_len
            (fun i hi => lt_of_lt_of_le (hr0_lt i hi) hpr_ext.length_le) hpr_lt
            (maxStDeg sA) (maxStDeg sA)
            (fun i hi => stDeg_le_maxStDeg sA (lt_of_lt_of_le (hr0_lt i hi) hpr_ext.length_le))
            (fun i hi => stDeg_le_maxStDeg sA (hpr_lt i hi))
          have hsub_ev := ringSLPSub_eval rr r0 prodIdx sA hr0_len hpr_len
            (fun i hi => lt_of_lt_of_le (hr0_lt i hi) hpr_ext.length_le) hpr_lt x α
          generalize hsub_eq : ringSLPSub r0 prodIdx sA = psub
          rcases psub with ⟨r1, s4⟩; dsimp only
          rw [hsub_eq] at hsub_s hsub_ev; dsimp only at hsub_s hsub_ev
          obtain ⟨hsub_ext, _, hr1_len, hr1_lt, _, _⟩ := hsub_s
          refine ⟨stExt_trans hsA_ext (stExt_trans hpr_ext hsub_ext), hr1_len, hr1_lt, ?_⟩
          rw [hsub_ev, ringStVal_of_stExt rr hpr_ext x α hr0_lt hr0_len, hr0_val, hpr_ev,
            ringStVal_of_stExt rr hsA0_st1 x α (hqs_lt' _ hq_mem) (hqs_el' _ hq_mem),
            hqs_val' (l - 2 - t) (by omega),
            ringStVal_of_stExt rr hsA0_st x α (hc _ hc_mem) (hc_el _ hc_mem),
            hc_val t (by omega), Finset.sum_range_succ]
          ring
      have hcoeff_sum_lemma : ∀ (sSet : Finset ℕ) (f : ℕ → R[X]) (d : ℕ),
          (∑ u ∈ sSet, f u).coeff d = ∑ u ∈ sSet, (f u).coeff d := fun sSet f d => by
        induction sSet using Finset.induction with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hsum_coeff : (∑ u ∈ Finset.range m, Polynomial.X ^ (m - 1 - u) *
          Polynomial.C (∑ j ∈ Finset.range (u + 1), Msub.charpoly.coeff (m - j) * qFun (u - j))).coeff
            (m + 1 - l) =
          if l ≥ 2 then ∑ j ∈ Finset.range (l - 1), Msub.charpoly.coeff (m - j) * qFun (l - 2 - j)
          else 0 := by
        rw [hcoeff_sum_lemma]
        by_cases hl2 : l ≥ 2
        · rw [if_pos hl2]
          have hu_mem : l - 2 ∈ Finset.range m := Finset.mem_range.2 (by omega)
          rw [Finset.sum_eq_single (l - 2)]
          · rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
            have hdeg_eq : m + 1 - l = m - 1 - (l - 2) := by omega
            have hlen_eq : l - 2 + 1 = l - 1 := by omega
            simp only [hdeg_eq, ↓reduceIte, hlen_eq]
          · intro u hu hne
            rw [Finset.mem_range] at hu
            rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
            have hne' : ¬ (m + 1 - l = m - 1 - u) := by omega
            simp [hne']
          · intro hnot; exact absurd hu_mem hnot
        · rw [if_neg hl2]
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [Finset.mem_range] at hu
          rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
          have hne' : ¬ (m + 1 - l = m - 1 - u) := by omega
          simp [hne']
      have hchar_eq : (fun i j => Mat i.succ j.succ) = Msub := rfl
      have hchar' : Mat.charpoly = (Polynomial.X - Polynomial.C (Mat 0 0)) * Msub.charpoly -
          ∑ u ∈ Finset.range m, Polynomial.X ^ (m - 1 - u) *
            Polynomial.C (∑ j ∈ Finset.range (u + 1), Msub.charpoly.coeff (m - j) * qFun (u - j)) := by
        simpa only [hchar_eq] using hchar
      have hs13 : StExt sCur s3 := stExt_trans hs1_ext (stExt_trans hs2_ext hs3_ext)
      have hres_inv : ∀ pr : List ℕ × SLPState n,
          pr = (if l ≥ 2 then
              (List.range (l - 1)).foldl (fun (inAcc : List ℕ × SLPState n) j =>
                let qIdx := qs.getD (l - 2 - j) []
                let cIdx := (c0 :: cRest).getD j []
                let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
                ringSLPSub inAcc.1 prodRes.1 prodRes.2) (base, s3)
            else (base, s3)) →
          StExt s3 pr.2 ∧ pr.1.length = rr ∧ (∀ i ∈ pr.1, i < pr.2.gates.length) ∧
          ringStVal rr pr.2 x α pr.1 = Mat.charpoly.coeff (m + 1 - l) := by
        intro pr hpr; subst hpr
        by_cases hl2 : l ≥ 2
        · rw [if_pos hl2]
          have hin_res := hin_eval (l - 1) le_rfl
          refine ⟨hin_res.1, hin_res.2.1, hin_res.2.2.1, ?_⟩
          rw [hin_res.2.2.2, hbase_val, hchar', Polynomial.coeff_sub, hsum_coeff, if_pos hl2]
        · rw [if_neg hl2]
          refine ⟨stExt_refl _, hbase_len, hbase_lt, ?_⟩
          rw [hbase_val, hchar', Polynomial.coeff_sub, hsum_coeff, if_neg hl2, sub_zero]
      generalize hres_eq : (if l ≥ 2 then _ else (base, s3)) = pres
      have hres_got := hres_inv pres hres_eq.symm
      rcases pres with ⟨rIdx, s4⟩; dsimp only at hres_got ⊢
      obtain ⟨hs34_ext, hres_len, hres_lt, hres_val⟩ := hres_got
      have hs_step : StExt sCur s4 := stExt_trans hs13 hs34_ext
      refine ⟨stExt_trans hsc_ext hs_step, by simp [hout_len, l], ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hout_el e he
        · rw [List.mem_singleton.1 he]; exact hres_len
      · intro e he i hi
        rcases List.mem_append.1 he with he | he
        · exact lt_of_lt_of_le (hout_lt e he i hi) hs_step.length_le
        · rw [List.mem_singleton.1 he] at hi; exact hres_lt i hi
      · intro idx0 hidx0
        by_cases hk0 : idx0 < k
        · have hmem : out.getD idx0 [] ∈ out := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          rw [List.getD_append _ _ _ _ (by omega),
            ringStVal_of_stExt rr hs_step x α (hout_lt _ hmem) (hout_el _ hmem)]
          exact hout_val idx0 hk0
        · have heq : idx0 = k := by omega
          subst heq
          rw [List.getD_append_right _ _ _ _ (by omega), hout_len, Nat.sub_self, List.getD_cons_zero]
          exact hres_val
  have hc_all := hcfold (m + 1) le_rfl
  generalize hc_eq : (List.range (m + 1)).foldl _ ([], st1) = pc
  rcases pc with ⟨cTail, st3⟩
  rw [hc_eq] at hc_all; dsimp only at hc_all
  obtain ⟨hst3_ext, htail_len, _, _, htail_val⟩ := hc_all
  rw [hq_eq]; dsimp only
  rw [hc_eq]; dsimp only
  refine ⟨by simp [htail_len], ?_⟩
  intro l hl
  cases l with
  | zero =>
    rw [List.getD_cons_zero, Nat.sub_zero,
      ringStVal_of_stExt rr (stExt_trans hst1_ext hst3_ext) x α
        (hc c0 List.mem_cons_self) (hc_el c0 List.mem_cons_self)]
    have hc0_eq : c0 = (c0 :: cRest).getD 0 [] := rfl
    rw [hc0_eq, hc_val 0 (by omega), Nat.sub_zero]
    have hchar_eq : (fun i j => Mat i.succ j.succ) = Msub := rfl
    have hchar' : Mat.charpoly = (Polynomial.X - Polynomial.C (Mat 0 0)) * Msub.charpoly -
        ∑ u ∈ Finset.range m, Polynomial.X ^ (m - 1 - u) *
          Polynomial.C (∑ j ∈ Finset.range (u + 1), Msub.charpoly.coeff (m - j) * qFun (u - j)) := by
      simpa only [hchar_eq] using hchar
    change Msub.charpoly.coeff m = Mat.charpoly.coeff (m + 1)
    rw [hchar', Polynomial.coeff_sub]
    have hcoeff_sum_lemma : ∀ (sSet : Finset ℕ) (f : ℕ → R[X]) (d : ℕ),
        (∑ u ∈ sSet, f u).coeff d = ∑ u ∈ sSet, (f u).coeff d := fun sSet f d => by
      induction sSet using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hsum0 : (∑ u ∈ Finset.range m, Polynomial.X ^ (m - 1 - u) *
        Polynomial.C (∑ j ∈ Finset.range (u + 1), Msub.charpoly.coeff (m - j) * qFun (u - j))).coeff
          (m + 1) = 0 := by
      rw [hcoeff_sum_lemma]
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [Finset.mem_range] at hu
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
      have hne : ¬ (m + 1 = m - 1 - u) := by omega
      simp [hne]
    have hdeg_le : Msub.charpoly.coeff (m + 1) = 0 := by
      by_cases hnt : Nontrivial R
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        rw [Matrix.charpoly_natDegree_eq_dim]; simp
      · rw [not_nontrivial_iff_subsingleton] at hnt
        exact Subsingleton.elim _ _
    rw [hsum0, sub_zero, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, hdeg_le, mul_zero, sub_zero]
  | succ l' =>
    rw [List.getD_cons_succ]
    exact htail_val l' (by omega)

theorem ringEmitBerkowitzCharPoly_struct {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length) :
    ∀ (D : ℕ) (M : List (List (List ℕ))) (st : SLPState n),
      M.length = D → (∀ row ∈ M, row.length = D) →
      (∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length) →
      (∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length) →
      ∀ (d₀ : ℕ), 1 ≤ d₀ →
      (∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ d₀) →
      let rr := ψ.length
      let B := maxConstBits ψ
      let (out, st') := ringEmitBerkowitzCharPoly ψ D M st
      StExt st st' ∧ RingBitsExt B st st' ∧ out.length = D + 1 ∧
      (∀ e ∈ out, e.length = rr) ∧
      (∀ e ∈ out, ∀ i ∈ e, i < st'.gates.length) ∧
      st'.gates.length ≤ st.gates.length + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) ∧
      (∀ e ∈ out, ∀ i ∈ e, stDeg st' i ≤ (D + 1) ^ 2 * (d₀ + 3 * rr + D + 6))
  | 0, M, st, _, _, _, _, d₀, hd₀, _ => by
    unfold ringEmitBerkowitzCharPoly
    have h1 := ringSLPOne_struct ψ.length hψ st (maxConstBits ψ) (two_le_maxConstBits ψ)
    generalize h1_eq : ringSLPOne ψ.length st = p1; rcases p1 with ⟨c0, st1⟩; dsimp only
    rw [h1_eq] at h1; dsimp only at h1
    obtain ⟨h1e, h1rb, h1len, h1lt, h1gates, h1deg⟩ := h1
    refine ⟨h1e, h1rb, rfl, ?_, ?_, ?_, ?_⟩
    · intro e he; rw [List.mem_singleton.1 he]; exact h1len
    · intro e he i hi; rw [List.mem_singleton.1 he] at hi; exact h1lt i hi
    · have hrr : 1 ≤ 22 * ψ.length ^ 2 + 12 := by omega
      nlinarith
    · intro e he i hi
      rw [List.mem_singleton.1 he] at hi
      exact (h1deg i hi).trans (by nlinarith)
  | m + 1, M, st, hM_len, hM_row, hM_el, hM_lt, d₀, hd₀, hM_deg => by
    unfold ringEmitBerkowitzCharPoly
    have hz := ringSLPZero_struct ψ.length st (maxConstBits ψ) (two_le_maxConstBits ψ)
    generalize hz_eq : ringSLPZero ψ.length st = pz; rcases pz with ⟨z, st0⟩; dsimp only
    rw [hz_eq] at hz; dsimp only at hz
    obtain ⟨hze, hzrb, hzlen, hzlt, hzgates, hzdeg⟩ := hz
    have hM_lt0 : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st0.gates.length := fun row hr e he i hi =>
      lt_of_lt_of_le (hM_lt row hr e he i hi) hze.length_le
    have hM_deg0 : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, stDeg st0 i ≤ d₀ := fun row hr e he i hi => by
      rw [stDeg_of_stExt hze (hM_lt row hr e he i hi)]; exact hM_deg row hr e he i hi
    rcases M with _ | ⟨row0, rest⟩
    · simp at hM_len
    simp only [splitMat]
    have hrow0_len : row0.length = m + 1 := hM_row row0 List.mem_cons_self
    have hrest_len : rest.length = m := by simpa using hM_len
    set a := row0.getD 0 z
    set r := row0.drop 1
    set s := rest.map fun row => row.getD 0 z
    set M' := rest.map fun row => row.drop 1
    have ha_mem : a ∈ row0 := by
      dsimp [a]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have ha_len : a.length = ψ.length := hM_el row0 List.mem_cons_self a ha_mem
    have ha_lt : ∀ i ∈ a, i < st0.gates.length := hM_lt0 row0 List.mem_cons_self a ha_mem
    have ha_deg : ∀ i ∈ a, stDeg st0 i ≤ d₀ := hM_deg0 row0 List.mem_cons_self a ha_mem
    have hr_len : r.length = m := by simp [r, hrow0_len]
    have hr_el : ∀ e ∈ r, e.length = ψ.length := fun e he =>
      hM_el row0 List.mem_cons_self e (List.mem_of_mem_drop he)
    have hr_lt : ∀ e ∈ r, ∀ i ∈ e, i < st0.gates.length := fun e he =>
      hM_lt0 row0 List.mem_cons_self e (List.mem_of_mem_drop he)
    have hr_deg : ∀ e ∈ r, ∀ i ∈ e, stDeg st0 i ≤ d₀ := fun e he =>
      hM_deg0 row0 List.mem_cons_self e (List.mem_of_mem_drop he)
    have hs_len : s.length = m := by simp [s, hrest_len]
    have hs_el : ∀ e ∈ s, e.length = ψ.length := fun e he => by
      rcases List.mem_map.1 he with ⟨row, hrow, rfl⟩
      have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
      have hmem : row.getD 0 z ∈ row := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact hM_el row (List.mem_cons_of_mem _ hrow) _ hmem
    have hs_lt : ∀ e ∈ s, ∀ i ∈ e, i < st0.gates.length := fun e he => by
      rcases List.mem_map.1 he with ⟨row, hrow, rfl⟩
      have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
      have hmem : row.getD 0 z ∈ row := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact hM_lt0 row (List.mem_cons_of_mem _ hrow) _ hmem
    have hs_deg : ∀ e ∈ s, ∀ i ∈ e, stDeg st0 i ≤ d₀ := fun e he => by
      rcases List.mem_map.1 he with ⟨row, hrow, rfl⟩
      have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
      have hmem : row.getD 0 z ∈ row := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact hM_deg0 row (List.mem_cons_of_mem _ hrow) _ hmem
    have hM'_len : M'.length = m := by simp [M', hrest_len]
    have hM'_row : ∀ row' ∈ M', row'.length = m := fun row' hr' => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      simp [hM_row row (List.mem_cons_of_mem _ hrow)]
    have hM'_el : ∀ row' ∈ M', ∀ e ∈ row', e.length = ψ.length := fun row' hr' e he => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      exact hM_el row (List.mem_cons_of_mem _ hrow) e (List.mem_of_mem_drop he)
    have hM'_lt : ∀ row' ∈ M', ∀ e ∈ row', ∀ i ∈ e, i < st0.gates.length := fun row' hr' e he => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      exact hM_lt0 row (List.mem_cons_of_mem _ hrow) e (List.mem_of_mem_drop he)
    have hM'_deg : ∀ row' ∈ M', ∀ e ∈ row', ∀ i ∈ e, stDeg st0 i ≤ d₀ := fun row' hr' e he => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      exact hM_deg0 row (List.mem_cons_of_mem _ hrow) e (List.mem_of_mem_drop he)
    have ih := ringEmitBerkowitzCharPoly_struct ψ hψ m M' st0 hM'_len hM'_row hM'_el hM'_lt d₀ hd₀ hM'_deg
    generalize hrec_eq : ringEmitBerkowitzCharPoly ψ m M' st0 = prec; rcases prec with ⟨cSub, st1⟩; dsimp only
    rw [hrec_eq] at ih; dsimp only at ih
    obtain ⟨hst1_ext, hrb1, hcSub_len, hcSub_el, hcSub_lt, hst1_len, hcSub_deg⟩ := ih
    have hstep := ringEmitBerkowitzStep_struct ψ hψ a r s M' cSub st1 ha_len hr_el hs_el hM'_el hcSub_el
      (fun i hi => lt_of_lt_of_le (ha_lt i hi) hst1_ext.length_le)
      (fun e he i hi => lt_of_lt_of_le (hr_lt e he i hi) hst1_ext.length_le)
      (fun e he i hi => lt_of_lt_of_le (hs_lt e he i hi) hst1_ext.length_le)
      (fun row hrow e he i hi => lt_of_lt_of_le (hM'_lt row hrow e he i hi) hst1_ext.length_le)
      hcSub_lt (by omega) (by omega) (by omega) (fun row hrow => by rw [hM'_row row hrow, hr_len])
      d₀ ((m + 1) ^ 2 * (d₀ + 3 * ψ.length + m + 6)) hd₀ (by nlinarith)
      (fun i hi => by rw [stDeg_of_stExt hst1_ext (ha_lt i hi)]; exact ha_deg i hi)
      (fun e he i hi => by rw [stDeg_of_stExt hst1_ext (hr_lt e he i hi)]; exact hr_deg e he i hi)
      (fun e he i hi => by rw [stDeg_of_stExt hst1_ext (hs_lt e he i hi)]; exact hs_deg e he i hi)
      (fun row hrow e he i hi => by
        rw [stDeg_of_stExt hst1_ext (hM'_lt row hrow e he i hi)]; exact hM'_deg row hrow e he i hi)
      hcSub_deg
    generalize hfin_eq : ringEmitBerkowitzStep ψ a r s M' cSub st1 = pfin
    rcases pfin with ⟨out, st'⟩; dsimp only
    rw [hfin_eq] at hstep; dsimp only at hstep
    obtain ⟨hst'_ext, hrb', hout_len, hout_el, hout_lt, hst'_len, hout_deg⟩ := hstep
    refine ⟨stExt_trans hze (stExt_trans hst1_ext hst'_ext),
      ringBitsExt_trans hzrb (ringBitsExt_trans hrb1 hrb'), by rw [hout_len, hr_len],
      hout_el, hout_lt, ?_, ?_⟩
    · rw [hr_len] at hst'_len
      set C := 22 * ψ.length ^ 2 + 12
      have hm1 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (by omega)
      have hC_ge : (m + 1) ^ 3 * (22 * ψ.length ^ 2) + 11 ≤ (m + 1) ^ 3 * C := by
        dsimp [C]; nlinarith
      have hstep4 : (m + 1) ^ 4 * C + (m + 1) ^ 3 * C ≤ (m + 2) ^ 4 * C := by
        have hexp : (m + 2) ^ 4 = (m + 1) ^ 4 + 4 * (m + 1) ^ 3 + 6 * (m + 1) ^ 2 + 4 * (m + 1) + 1 := by ring
        nlinarith
      have hm2 : (m + 2) ^ 4 * C = (m + 1 + 1) ^ 4 * C := rfl
      have hC_eq : (m + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) = (m + 1) ^ 4 * C := rfl
      rw [hC_eq] at hst1_len
      rw [hm2] at hstep4
      omega
    · intro e he i hi
      refine (hout_deg e he i hi).trans ?_
      rw [hr_len]
      set A := d₀ + 3 * ψ.length
      have hsq : (m + 1) ^ 2 * (A + m + 6) + (m + 1) * (A + m + 1) + 3 * ψ.length + m + 5 ≤
          (m + 2) ^ 2 * (A + (m + 1) + 6) := by
        have h3 : 3 * ψ.length ≤ A := by dsimp [A]; omega
        nlinarith
      exact hsq

theorem ringEmitBerkowitzCharPoly_eval {n : ℕ} {R : Type*} [CommRing R] (ψ : List ℤ)
    (hψ : 1 ≤ ψ.length) :
    ∀ (D : ℕ) (Mat : Matrix (Fin D) (Fin D) R) (M : List (List (List ℕ))) (st : SLPState n),
      M.length = D → (∀ row ∈ M, row.length = D) →
      (∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length) →
      (∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length) →
      (x : Fin n → R) → (α : R) → (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) →
      (∀ i j : Fin D, ringStVal ψ.length st x α ((M.getD i.1 []).getD j.1 []) = Mat i j) →
      let (out, st') := ringEmitBerkowitzCharPoly ψ D M st
      out.length = D + 1 ∧
      ∀ l : ℕ, l < D + 1 →
        ringStVal ψ.length st' x α (out.getD l []) = Mat.charpoly.coeff (D - l)
  | 0, Mat, _, st, _, _, _, _, x, α, _, _ => by
    have h1v := ringSLPOne_eval ψ.length hψ st x α
    unfold ringEmitBerkowitzCharPoly
    refine ⟨rfl, fun l hl => ?_⟩
    have hl0 : l = 0 := by omega
    subst hl0
    rw [List.getD_cons_zero, Nat.sub_zero, Matrix.charpoly, Matrix.det_isEmpty,
      Polynomial.coeff_one_zero]
    exact h1v
  | m + 1, Mat, M, st, hM_len, hM_row, hM_el, hM_lt, x, α, hα, hM_val => by
    unfold ringEmitBerkowitzCharPoly
    have hz := ringSLPZero_struct ψ.length st 2 le_rfl
    generalize hz_eq : ringSLPZero ψ.length st = pz; rcases pz with ⟨z, st0⟩; dsimp only
    rw [hz_eq] at hz; dsimp only at hz
    obtain ⟨hze, _, hzlen, hzlt, _, _⟩ := hz
    have hM_lt0 : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st0.gates.length := fun row hr e he i hi =>
      lt_of_lt_of_le (hM_lt row hr e he i hi) hze.length_le
    have hM_val0 : ∀ i j : Fin (m + 1),
        ringStVal ψ.length st0 x α ((M.getD i.1 []).getD j.1 []) = Mat i j := by
      intro i j
      have hi : i.1 < M.length := by omega
      have hrl : (M[i.1]'hi).length = m + 1 := hM_row _ (List.getElem_mem hi)
      have hmem : (M.getD i.1 []).getD j.1 [] ∈ M[i.1]'hi := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      rw [ringStVal_of_stExt ψ.length hze x α (hM_lt _ (List.getElem_mem hi) _ hmem)
        (hM_el _ (List.getElem_mem hi) _ hmem)]
      exact hM_val i j
    rcases M with _ | ⟨row0, rest⟩
    · simp at hM_len
    simp only [splitMat]
    have hrow0_len : row0.length = m + 1 := hM_row row0 List.mem_cons_self
    have hrest_len : rest.length = m := by simpa using hM_len
    set a := row0.getD 0 z
    set r := row0.drop 1
    set s := rest.map fun row => row.getD 0 z
    set M' := rest.map fun row => row.drop 1
    have ha_mem : a ∈ row0 := by
      dsimp [a]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have ha_len : a.length = ψ.length := hM_el row0 List.mem_cons_self a ha_mem
    have ha_lt : ∀ i ∈ a, i < st0.gates.length := hM_lt0 row0 List.mem_cons_self a ha_mem
    have ha_val : ringStVal ψ.length st0 x α a = Mat 0 0 := by
      have h := hM_val0 0 0
      simp only [Fin.val_zero] at h
      rw [List.getD_cons_zero] at h
      have ha_eq : a = row0.getD 0 [] := by
        dsimp [a]; rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      rw [ha_eq]; exact h
    have hr_len : r.length = m := by simp [r, hrow0_len]
    have hr_el : ∀ e ∈ r, e.length = ψ.length := fun e he =>
      hM_el row0 List.mem_cons_self e (List.mem_of_mem_drop he)
    have hr_lt : ∀ e ∈ r, ∀ i ∈ e, i < st0.gates.length := fun e he =>
      hM_lt0 row0 List.mem_cons_self e (List.mem_of_mem_drop he)
    have hr_val : ∀ j : Fin m, ringStVal ψ.length st0 x α (r.getD j.1 []) = Mat 0 j.succ := by
      intro j
      have h := hM_val0 0 j.succ
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero] at h
      have hget : r.getD j.1 [] = row0.getD (j.1 + 1) [] := by
        dsimp [r]
        rw [List.getD_eq_getElem _ _ (by simp [hrow0_len]), List.getElem_drop,
          List.getD_eq_getElem _ _ (by rw [hrow0_len]; exact j.succ.2)]
        congr 1; omega
      rw [hget]
      simpa [Nat.add_comm] using h
    have hs_len : s.length = m := by simp [s, hrest_len]
    have hs_el : ∀ e ∈ s, e.length = ψ.length := fun e he => by
      rcases List.mem_map.1 he with ⟨row, hrow, rfl⟩
      have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
      have hmem : row.getD 0 z ∈ row := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact hM_el row (List.mem_cons_of_mem _ hrow) _ hmem
    have hs_lt : ∀ e ∈ s, ∀ i ∈ e, i < st0.gates.length := fun e he => by
      rcases List.mem_map.1 he with ⟨row, hrow, rfl⟩
      have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
      have hmem : row.getD 0 z ∈ row := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact hM_lt0 row (List.mem_cons_of_mem _ hrow) _ hmem
    have hs_val : ∀ i : Fin m, ringStVal ψ.length st0 x α (s.getD i.1 []) = Mat i.succ 0 := by
      intro i
      have hi : i.1 < rest.length := by omega
      have hrl : (rest[i.1]'hi).length = m + 1 := hM_row _ (List.mem_cons_of_mem _ (List.getElem_mem hi))
      have h := hM_val0 i.succ 0
      simp only [Fin.val_succ, Fin.val_zero, List.getD_cons_succ] at h
      have hget : s.getD i.1 [] = (rest.getD i.1 []).getD 0 [] := by
        dsimp [s]
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
          List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega),
          List.getD_eq_getElem _ _ (by omega)]
      rw [hget]; exact h
    have hM'_len : M'.length = m := by simp [M', hrest_len]
    have hM'_row : ∀ row' ∈ M', row'.length = m := fun row' hr' => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      simp [hM_row row (List.mem_cons_of_mem _ hrow)]
    have hM'_el : ∀ row' ∈ M', ∀ e ∈ row', e.length = ψ.length := fun row' hr' e he => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      exact hM_el row (List.mem_cons_of_mem _ hrow) e (List.mem_of_mem_drop he)
    have hM'_lt : ∀ row' ∈ M', ∀ e ∈ row', ∀ i ∈ e, i < st0.gates.length := fun row' hr' e he => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      exact hM_lt0 row (List.mem_cons_of_mem _ hrow) e (List.mem_of_mem_drop he)
    let Msub : Matrix (Fin m) (Fin m) R := Mat.submatrix Fin.succ Fin.succ
    have hM'_val : ∀ i j : Fin m,
        ringStVal ψ.length st0 x α ((M'.getD i.1 []).getD j.1 []) = Msub i j := by
      intro i j
      have hi : i.1 < rest.length := by omega
      have hrl : (rest[i.1]'hi).length = m + 1 := hM_row _ (List.mem_cons_of_mem _ (List.getElem_mem hi))
      have h := hM_val0 i.succ j.succ
      simp only [Fin.val_succ, List.getD_cons_succ] at h
      have hdrop : (M'.getD i.1 []).getD j.1 [] = (rest.getD i.1 []).getD (j.1 + 1) [] := by
        have hget_m : M'.getD i.1 [] = (rest[i.1]'hi).drop 1 := by
          dsimp [M']; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
        have hj_drop : j.1 < ((rest[i.1]'hi).drop 1).length := by simp [hrl]
        have hget_drop : ((rest[i.1]'hi).drop 1)[j.1]'hj_drop = (rest[i.1]'hi)[1 + j.1]'(by omega) :=
          List.getElem_drop
        rw [hget_m, List.getD_eq_getElem _ _ hj_drop, hget_drop,
          List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]
        congr 1; omega
      rw [hdrop]
      simpa [Msub, Nat.add_comm] using h
    have ih_s := ringEmitBerkowitzCharPoly_struct ψ hψ m M' st0 hM'_len hM'_row hM'_el hM'_lt
      (maxStDeg st0) (by
        have : ∀ l : List ℕ, 1 ≤ l.foldr (fun i acc => max (stDeg st0 i) acc) 1 := fun l => by
          induction l with | nil => exact le_rfl | cons _ _ ih => exact le_trans ih (le_max_right _ _)
        exact this _)
      (fun _ hr' _ he i hi => stDeg_le_maxStDeg st0 (hM'_lt _ hr' _ he i hi))
    have ih_e := ringEmitBerkowitzCharPoly_eval ψ hψ m Msub M' st0 hM'_len hM'_row hM'_el hM'_lt
      x α hα hM'_val
    generalize hrec_eq : ringEmitBerkowitzCharPoly ψ m M' st0 = prec; rcases prec with ⟨cSub, st1⟩; dsimp only
    rw [hrec_eq] at ih_s ih_e; dsimp only at ih_s ih_e
    obtain ⟨hst1_ext, _, hcSub_len, hcSub_el, hcSub_lt, _, _⟩ := ih_s
    obtain ⟨_, hcSub_val⟩ := ih_e
    exact ringEmitBerkowitzStep_eval ψ hψ Mat a r s M' cSub st1 ha_len hr_el hs_el hM'_el hcSub_el
      (fun i hi => lt_of_lt_of_le (ha_lt i hi) hst1_ext.length_le)
      (fun e he i hi => lt_of_lt_of_le (hr_lt e he i hi) hst1_ext.length_le)
      (fun e he i hi => lt_of_lt_of_le (hs_lt e he i hi) hst1_ext.length_le)
      (fun row hrow e he i hi => lt_of_lt_of_le (hM'_lt row hrow e he i hi) hst1_ext.length_le)
      hcSub_lt hr_len hs_len hM'_len hM'_row hcSub_len x α hα
      (by rw [ringStVal_of_stExt ψ.length hst1_ext x α ha_lt ha_len]; exact ha_val)
      (fun j => by
        have hmem : r.getD j.1 [] ∈ r := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [ringStVal_of_stExt ψ.length hst1_ext x α (hr_lt _ hmem) (hr_el _ hmem)]; exact hr_val j)
      (fun i => by
        have hmem : s.getD i.1 [] ∈ s := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [ringStVal_of_stExt ψ.length hst1_ext x α (hs_lt _ hmem) (hs_el _ hmem)]; exact hs_val i)
      (fun i j => by
        have hi : i.1 < M'.length := by omega
        have hrl : (M'[i.1]'hi).length = m := hM'_row _ (List.getElem_mem hi)
        have hmem : (M'.getD i.1 []).getD j.1 [] ∈ M'[i.1]'hi := by
          rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [ringStVal_of_stExt ψ.length hst1_ext x α (hM'_lt _ (List.getElem_mem hi) _ hmem)
          (hM'_el _ (List.getElem_mem hi) _ hmem)]
        exact hM'_val i j)
      hcSub_val

theorem ringEmitBerkowitzDet_struct {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (D : ℕ)
    (M : List (List (List ℕ))) (st : SLPState n)
    (hM_len : M.length = D) (hM_row : ∀ row ∈ M, row.length = D)
    (hM_el : ∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length)
    (hM_lt : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hM_deg : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ d₀) :
    let rr := ψ.length
    let B := maxConstBits ψ
    let (detIdxs, st') := ringEmitBerkowitzDet ψ D M st
    StExt st st' ∧ RingBitsExt B st st' ∧ detIdxs.length = rr ∧
    (∀ i ∈ detIdxs, i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 2 ∧
    (∀ i ∈ detIdxs, stDeg st' i ≤ (D + 1) ^ 2 * (d₀ + 3 * rr + D + 6) + 1) := by
  intro rr B
  have hB2 : 2 ≤ B := two_le_maxConstBits ψ
  unfold ringEmitBerkowitzDet
  have hcp := ringEmitBerkowitzCharPoly_struct ψ hψ D M st hM_len hM_row hM_el hM_lt d₀ hd₀ hM_deg
  generalize hcp_eq : ringEmitBerkowitzCharPoly ψ D M st = pcp; rcases pcp with ⟨coeffs, st1⟩; dsimp only
  rw [hcp_eq] at hcp; dsimp only at hcp
  obtain ⟨hst1_ext, hrb1, hclen, hcel, hclt, hst1_len, hcdeg⟩ := hcp
  have hz0 := ringSLPZero_struct rr st1 B hB2
  generalize hz0_eq : ringSLPZero rr st1 = pz0; rcases pz0 with ⟨z0, st1z⟩; dsimp only
  rw [hz0_eq] at hz0; dsimp only at hz0
  obtain ⟨hz0e, hz0rb, _, _, hz0gates, _⟩ := hz0
  have hmem : coeffs.getD D z0 ∈ coeffs := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  split_ifs with heven
  · refine ⟨stExt_trans hst1_ext hz0e, ringBitsExt_trans hrb1 hz0rb, hcel _ hmem,
      fun i hi => lt_of_lt_of_le (hclt _ hmem i hi) hz0e.length_le,
      by dsimp only [rr] at hst1_len hz0gates ⊢; omega, fun i hi => ?_⟩
    rw [stDeg_of_stExt hz0e (hclt _ hmem i hi)]
    exact (hcdeg _ hmem i hi).trans (Nat.le_succ _)
  · have hz := ringSLPZero_struct rr st1z B hB2
    generalize hz_eq : ringSLPZero rr st1z = pz; rcases pz with ⟨z, st2⟩; dsimp only
    rw [hz_eq] at hz; dsimp only at hz
    obtain ⟨hze, hzrb, hzlen, hzlt, hzgates, hzdeg⟩ := hz
    have hst12 : StExt st1 st2 := stExt_trans hz0e hze
    have hsub := ringSLPSub_struct rr z (coeffs.getD D z0) st2 B hzlen (hcel _ hmem)
      hzlt (fun i hi => lt_of_lt_of_le (hclt _ hmem i hi) hst12.length_le)
      1 ((D + 1) ^ 2 * (d₀ + 3 * rr + D + 6)) hzdeg
      (fun i hi => by rw [stDeg_of_stExt hst12 (hclt _ hmem i hi)]; exact hcdeg _ hmem i hi)
    generalize hsub_eq : ringSLPSub z (coeffs.getD D z0) st2 = psub
    rcases psub with ⟨res, st3⟩
    rw [hsub_eq] at hsub; dsimp only at hsub
    obtain ⟨hsube, hsubrb, hreslen, hreslt, hsubgates, hresdeg⟩ := hsub
    have h1_pos : 1 ≤ (D + 1) ^ 2 * (d₀ + 3 * rr + D + 6) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (by omega)
    refine ⟨stExt_trans hst1_ext (stExt_trans hst12 hsube),
      ringBitsExt_trans hrb1 (ringBitsExt_trans hz0rb (ringBitsExt_trans hzrb hsubrb)),
      hreslen, hreslt, by dsimp only [rr] at hst1_len hz0gates hzgates hsubgates ⊢; omega,
      fun i hi => ?_⟩
    exact (hresdeg i hi).trans (by omega)

theorem ringEmitBerkowitzDet_eval {n : ℕ} {R : Type*} [CommRing R] (ψ : List ℤ)
    (hψ : 1 ≤ ψ.length) (D : ℕ) (Mat : Matrix (Fin D) (Fin D) R)
    (M : List (List (List ℕ))) (st : SLPState n)
    (hM_len : M.length = D) (hM_row : ∀ row ∈ M, row.length = D)
    (hM_el : ∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length)
    (hM_lt : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (x : Fin n → R) (α : R) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hM_val : ∀ i j : Fin D, ringStVal ψ.length st x α ((M.getD i.1 []).getD j.1 []) = Mat i j) :
    ringStVal ψ.length (ringEmitBerkowitzDet ψ D M st).2 x α
      (ringEmitBerkowitzDet ψ D M st).1 = Mat.det := by
  set rr := ψ.length
  unfold ringEmitBerkowitzDet
  have hcp_s := ringEmitBerkowitzCharPoly_struct ψ hψ D M st hM_len hM_row hM_el hM_lt (maxStDeg st)
    (by
      have : ∀ l : List ℕ, 1 ≤ l.foldr (fun i acc => max (stDeg st i) acc) 1 := fun l => by
        induction l with | nil => exact le_rfl | cons _ _ ih => exact le_trans ih (le_max_right _ _)
      exact this _)
    (fun _ hr _ he i hi => stDeg_le_maxStDeg st (hM_lt _ hr _ he i hi))
  have hcp_e := ringEmitBerkowitzCharPoly_eval ψ hψ D Mat M st hM_len hM_row hM_el hM_lt x α hα hM_val
  generalize hcp_eq : ringEmitBerkowitzCharPoly ψ D M st = pcp; rcases pcp with ⟨coeffs, st1⟩
  rw [hcp_eq] at hcp_s hcp_e
  obtain ⟨_, _, hclen, hcel, hclt, _, _⟩ := hcp_s
  obtain ⟨_, hcval⟩ := hcp_e
  have h0 : Mat.charpoly.coeff 0 = (-1 : R) ^ D * Mat.det := by
    rw [Matrix.charpoly, Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    have hmat : (Polynomial.evalRingHom (0 : R)).mapMatrix Mat.charmatrix = -Mat := by
      ext i j; by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.diagonal_apply, h]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
  have hz0 := ringSLPZero_struct rr st1 2 le_rfl
  generalize hz0_eq : ringSLPZero rr st1 = pz0; rcases pz0 with ⟨z0, st1z⟩
  rw [hz0_eq] at hz0
  obtain ⟨hz0e, _, _, _, _, _⟩ := hz0
  have hmem : coeffs.getD D z0 ∈ coeffs := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hcD_eq : coeffs.getD D z0 = coeffs.getD D [] := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hcLast : ringStVal rr st1 x α (coeffs.getD D z0) = (-1 : R) ^ D * Mat.det := by
    rw [hcD_eq]
    have h1 := hcval D (by omega)
    rwa [Nat.sub_self, h0] at h1
  have hz0_eq' : ringSLPZero ψ.length st1 = (z0, st1z) := hz0_eq
  dsimp only
  rw [hz0_eq']; dsimp only
  split_ifs with heven
  · have hD : D = 2 * (D / 2) := by omega
    have hneg1 : (-1 : R) ^ D = 1 := by rw [hD, pow_mul]; simp
    rw [ringStVal_of_stExt rr hz0e x α (hclt _ hmem) (hcel _ hmem), hcLast, hneg1, one_mul]
  · have hD : D = 2 * (D / 2) + 1 := by omega
    have hneg1 : (-1 : R) ^ D = -1 := by rw [hD, pow_add, pow_mul, pow_one]; simp
    have hz := ringSLPZero_struct rr st1z 2 le_rfl
    have hzev := ringSLPZero_eval rr st1z x α
    generalize hz_eq : ringSLPZero rr st1z = pz; rcases pz with ⟨z, st2⟩
    rw [hz_eq] at hz hzev
    obtain ⟨hze, _, hzlen, hzlt, _, _⟩ := hz
    have hst12 : StExt st1 st2 := stExt_trans hz0e hze
    dsimp only
    rw [ringSLPSub_eval rr z (coeffs.getD D z0) st2 hzlen (hcel _ hmem)
        hzlt (fun i hi => lt_of_lt_of_le (hclt _ hmem i hi) hst12.length_le) x α,
      hzev, zero_sub, ringStVal_of_stExt rr hst12 x α (hclt _ hmem) (hcel _ hmem),
      hcLast, hneg1, neg_one_mul, neg_neg]

/-- Evaluation of a single linear form `e = (c₀, [(a_k, v_k)])` in `CommRing R`. -/
def evalLinearForm {n : ℕ} {R : Type*} [CommRing R] (e : ℤ × List (ℤ × Fin n))
    (x : Fin n → R) : R :=
  (e.1 : R) + (e.2.map fun p => (p.1 : R) * x p.2).sum

/-- Matrix evaluated from `entries : List (List (List (ℤ × List (ℤ × Fin n))))` over `K`
at `(x, α)`. -/
def ringLinearMatrix {n D : ℕ} {K : Type*} [CommRing K] (r : ℕ)
    (entries : List (List (List (ℤ × List (ℤ × Fin n)))))
    (x : Fin n → K) (α : K) : Matrix (Fin D) (Fin D) K :=
  fun i j => ∑ k : Fin r,
    evalLinearForm (((entries.getD i.1 []).getD j.1 []).getD k.1 (0, [])) x * α ^ k.1

private theorem ringEmitLinearEntry_struct {n : ℕ} (r : ℕ) (e : List (ℤ × List (ℤ × Fin n)))
    (st : SLPState n) (he_len : e.length = r) :
    let B := (e.map fun lin => max (bitLen lin.1) (maxConstBits (lin.2.map Prod.fst))).foldr max 2
    let (idxs, st') := ringEmitLinearEntry e st
    StExt st st' ∧ idxs.length = r ∧ (∀ i ∈ idxs, i < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + r + 4 * (e.map fun lin => lin.2.length).sum ∧
    (∀ i ∈ idxs, stDeg st' i ≤ 2 + (e.map fun lin => lin.2.length).foldr max 0) ∧
    (st'.gates.map SLPGate.constBits).sum ≤
      (st.gates.map SLPGate.constBits).sum +
        (e.map fun lin => bitLen lin.1 + (lin.2.map fun p => bitLen p.1).sum).sum +
        2 * (st'.gates.length - st.gates.length) := by
  -- Simplified via fold induction on `e`
  intro B
  unfold ringEmitLinearEntry
  have hfold : ∀ (ls : List (ℤ × List (ℤ × Fin n))) (acc : List ℕ × SLPState n),
      (∀ i ∈ acc.1, i < acc.2.gates.length) →
      let res := ls.foldl (fun (acc : List ℕ × SLPState n) lin =>
        let r1 := emitLinearEntry lin acc.2; (acc.1 ++ [r1.1], r1.2)) acc
      StExt acc.2 res.2 ∧ res.1.length = acc.1.length + ls.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ acc.2.gates.length + ls.length + 4 * (ls.map fun lin => lin.2.length).sum ∧
      (∀ i ∈ res.1, i ∈ acc.1 ∨ stDeg res.2 i ≤ 2 + (ls.map fun lin => lin.2.length).foldr max 0) := by
    intro ls
    induction ls with
    | nil =>
      intro acc hacc
      exact ⟨stExt_refl _, by simp, hacc, by simp, fun i hi => Or.inl hi⟩
    | cons lin ls ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.foldr_cons]
      have hes := emitLinearEntry_struct lin acc.2
      generalize hes_eq : emitLinearEntry lin acc.2 = pres; rcases pres with ⟨idx, s1⟩; dsimp only
      rw [hes_eq] at hes; dsimp only at hes
      obtain ⟨he_ext, he_lt, he_len_g, he_deg⟩ := hes
      have hacc1 : ∀ i ∈ acc.1 ++ [idx], i < s1.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) he_ext.length_le
        · rw [List.mem_singleton.1 hi]; exact he_lt
      have ih_res := ih (acc.1 ++ [idx], s1) hacc1
      dsimp only at ih_res
      refine ⟨stExt_trans he_ext ih_res.1, ?_, ih_res.2.2.1, ?_, ?_⟩
      · rw [ih_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have h2 := ih_res.2.2.2.1
        have he_len_g' : s1.gates.length = acc.2.gates.length + 1 + 4 * lin.2.length := he_len_g
        have hlist : (lin :: ls).length = ls.length + 1 := List.length_cons
        omega
      · intro i hi
        rcases ih_res.2.2.2.2 i hi with hi_acc1 | hi_deg
        · rcases List.mem_append.1 hi_acc1 with hi_acc | hi_eq
          · exact Or.inl hi_acc
          · rw [List.mem_singleton.1 hi_eq]
            right
            rw [stDeg_of_stExt ih_res.1 he_lt]
            exact he_deg.trans (Nat.add_le_add_left (le_max_left _ _) 2)
        · right
          exact hi_deg.trans (Nat.add_le_add_left (le_max_right _ _) 2)
  have res := hfold e ([], st) (by simp)
  -- Track constBits directly via `emitLinearEntry`
  have hbits_fold : ∀ (ls : List (ℤ × List (ℤ × Fin n))) (acc : List ℕ × SLPState n),
      let res := ls.foldl (fun (acc : List ℕ × SLPState n) lin =>
        let r1 := emitLinearEntry lin acc.2; (acc.1 ++ [r1.1], r1.2)) acc
      StExt acc.2 res.2 ∧
      (res.2.gates.map SLPGate.constBits).sum ≤
        (acc.2.gates.map SLPGate.constBits).sum +
          (ls.map fun lin => bitLen lin.1 + (lin.2.map fun p => bitLen p.1).sum).sum +
          2 * (res.2.gates.length - acc.2.gates.length) := by
    intro ls
    induction ls with
    | nil => intro acc; exact ⟨stExt_refl _, by simp⟩
    | cons lin ls ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hes := emitLinearEntry_struct lin acc.2
      have hcb : ∀ (l : List (ℤ × Fin n)) (acc0 : ℕ × SLPState n),
          let r0 := l.foldl (fun (acc : ℕ × SLPState n) (a, v) =>
            let (ca, s1) := emitConst a acc.2
            let (xv, s2) := emitVar v s1
            let (pr, s3) := emitMul ca xv s2
            emitAdd acc.1 pr s3) acc0
          acc0.2.gates.length ≤ r0.2.gates.length ∧
          (r0.2.gates.map SLPGate.constBits).sum ≤
            (acc0.2.gates.map SLPGate.constBits).sum +
              (l.map fun p => bitLen p.1).sum + 2 * (r0.2.gates.length - acc0.2.gates.length) := by
        intro l
        induction l with
        | nil => intro acc0; exact ⟨le_rfl, by simp⟩
        | cons p l ihl =>
          intro acc0
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          set p4 := emitAdd acc0.1 (emitMul (emitConst p.1 acc0.2).1
            (emitVar p.2 (emitConst p.1 acc0.2).2).1 (emitVar p.2 (emitConst p.1 acc0.2).2).2).1
            (emitMul (emitConst p.1 acc0.2).1 (emitVar p.2 (emitConst p.1 acc0.2).2).1
              (emitVar p.2 (emitConst p.1 acc0.2).2).2).2
          have hs4_len : p4.2.gates.length = acc0.2.gates.length + 4 := by
            simp [p4, emitAdd, emitMul, emitVar, emitConst, emitGate]
          have hs4_sum : (p4.2.gates.map SLPGate.constBits).sum =
              (acc0.2.gates.map SLPGate.constBits).sum + bitLen p.1 := by
            simp [p4, emitAdd, emitMul, emitVar, emitConst, emitGate, SLPGate.constBits]
          have ihl_res := ihl p4
          refine ⟨le_trans (by omega) ihl_res.1, ?_⟩
          set lEnd := l.foldl (fun (acc : ℕ × SLPState n) (a, v) =>
            let (ca, s1) := emitConst a acc.2
            let (xv, s2) := emitVar v s1
            let (pr, s3) := emitMul ca xv s2
            emitAdd acc.1 pr s3) p4
          have hsub : lEnd.2.gates.length - acc0.2.gates.length =
              (lEnd.2.gates.length - p4.2.gates.length) + 4 := by
            have := ihl_res.1; dsimp only [lEnd] at this ⊢; omega
          have h2 := ihl_res.2
          dsimp only [lEnd] at hsub h2 ⊢
          omega
      rcases hc0 : emitConst lin.1 acc.2 with ⟨c0, st0⟩
      have hc0_sum : (st0.gates.map SLPGate.constBits).sum =
          (acc.2.gates.map SLPGate.constBits).sum + bitLen lin.1 := by
        have h := congrArg (fun p => (p.2.gates.map SLPGate.constBits).sum) hc0
        simp [emitConst, emitGate, SLPGate.constBits] at h
        exact h.symm
      have hc0_len : st0.gates.length = acc.2.gates.length + 1 := by
        have h := congrArg (fun p => p.2.gates.length) hc0
        simp [emitConst, emitGate] at h
        exact h.symm
      have hcb_res := hcb lin.2 (c0, st0)
      have hlin_sum : ((emitLinearEntry lin acc.2).2.gates.map SLPGate.constBits).sum ≤
          (acc.2.gates.map SLPGate.constBits).sum + (bitLen lin.1 + (lin.2.map fun p => bitLen p.1).sum) +
            2 * ((emitLinearEntry lin acc.2).2.gates.length - acc.2.gates.length) := by
        unfold emitLinearEntry
        rw [hc0]; dsimp only
        have hlen1 := hcb_res.1
        have hsum1 := hcb_res.2
        dsimp only at hlen1 hsum1
        omega
      have ih_res := ih (acc.1 ++ [(emitLinearEntry lin acc.2).1], (emitLinearEntry lin acc.2).2)
      refine ⟨stExt_trans hes.1 ih_res.1, ?_⟩
      set foldEnd := ls.foldl (fun (acc : List ℕ × SLPState n) lin =>
        let r1 := emitLinearEntry lin acc.2; (acc.1 ++ [r1.1], r1.2))
        (acc.1 ++ [(emitLinearEntry lin acc.2).1], (emitLinearEntry lin acc.2).2)
      have hlen1 : acc.2.gates.length ≤ (emitLinearEntry lin acc.2).2.gates.length := hes.1.length_le
      have hlen2 : (emitLinearEntry lin acc.2).2.gates.length ≤ foldEnd.2.gates.length := ih_res.1.length_le
      have hsub : foldEnd.2.gates.length - acc.2.gates.length =
          (foldEnd.2.gates.length - (emitLinearEntry lin acc.2).2.gates.length) +
            ((emitLinearEntry lin acc.2).2.gates.length - acc.2.gates.length) := by omega
      have h2 := ih_res.2
      dsimp only [foldEnd] at h2 hlen2 hsub ⊢
      omega
  have hbits := hbits_fold e ([], st)
  refine ⟨res.1, by simpa [he_len] using res.2.1, res.2.2.1,
    by simpa [he_len] using res.2.2.2.1, ?_, hbits.2⟩
  intro i hi
  rcases res.2.2.2.2 i hi with hi_nil | hi_deg
  · simp at hi_nil
  · exact hi_deg

private theorem ringEmitLinearEntry_eval {n : ℕ} {R : Type*} [CommRing R] (r : ℕ)
    (e : List (ℤ × List (ℤ × Fin n))) (st : SLPState n) (he_len : e.length = r)
    (x : Fin n → R) (α : R) :
    ringStVal r (ringEmitLinearEntry e st).2 x α (ringEmitLinearEntry e st).1 =
      ∑ k : Fin r, evalLinearForm (e.getD k.1 (0, [])) x * α ^ k.1 := by
  unfold ringEmitLinearEntry
  have hfold : ∀ (ls : List (ℤ × List (ℤ × Fin n))) (acc : List ℕ × SLPState n),
      (∀ i ∈ acc.1, i < acc.2.gates.length) →
      let res := ls.foldl (fun (acc : List ℕ × SLPState n) lin =>
        let r1 := emitLinearEntry lin acc.2; (acc.1 ++ [r1.1], r1.2)) acc
      StExt acc.2 res.2 ∧ res.1.length = acc.1.length + ls.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      (∀ k : ℕ, k < ls.length →
        stVal res.2 x (res.1.getD (acc.1.length + k) 0) =
          evalLinearForm (ls.getD k (0, [])) x) := by
    intro ls
    induction ls with
    | nil =>
      intro acc hacc
      exact ⟨stExt_refl _, by simp, hacc, fun _ hk => by simp at hk⟩
    | cons lin ls ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      have hes := emitLinearEntry_struct lin acc.2
      have hee := emitLinearEntry_eval lin acc.2 x
      generalize hes_eq : emitLinearEntry lin acc.2 = pres; rcases pres with ⟨idx, s1⟩; dsimp only
      rw [hes_eq] at hes hee; dsimp only at hes hee
      obtain ⟨he_ext, he_lt, _, _⟩ := hes
      have hacc1 : ∀ i ∈ acc.1 ++ [idx], i < s1.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) he_ext.length_le
        · rw [List.mem_singleton.1 hi]; exact he_lt
      have ih_res := ih (acc.1 ++ [idx], s1) hacc1
      dsimp only at ih_res
      refine ⟨stExt_trans he_ext ih_res.1, ?_, ih_res.2.2.1, ?_⟩
      · rw [ih_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro k hk
        cases k with
        | zero =>
          rw [Nat.add_zero]
          have hmem : idx ∈ acc.1 ++ [idx] := List.mem_append_right _ (List.mem_singleton_self _)
          have hval := stVal_of_stExt ih_res.1 x (hacc1 idx hmem)
          have hget : (acc.1 ++ [idx]).getD acc.1.length 0 = idx := by
            rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          have hpre : (acc.1 ++ [idx]) <+: ((ls.foldl (fun (acc : List ℕ × SLPState n) lin =>
              let r1 := emitLinearEntry lin acc.2; (acc.1 ++ [r1.1], r1.2)) (acc.1 ++ [idx], s1)).1) := by
            clear ih_res hmem hval hget
            suffices H : ∀ (qs : List (ℤ × List (ℤ × Fin n))) (a0 : List ℕ) (s0 : SLPState n),
                a0 <+: (qs.foldl (fun (acc : List ℕ × SLPState n) lin =>
                  let r1 := emitLinearEntry lin acc.2; (acc.1 ++ [r1.1], r1.2)) (a0, s0)).1 from
              H ls (acc.1 ++ [idx]) s1
            intro qs
            induction qs with
            | nil => intro a0 s0; exact List.prefix_refl _
            | cons q qs ihq =>
              intro a0 s0; rw [List.foldl_cons]; exact (List.prefix_append _ _).trans (ihq _ _)
          obtain ⟨tail, htail⟩ := hpre
          rw [← htail, List.getD_append _ _ _ _ (by simp), hget, hval, hee]
          rfl
        | succ k' =>
          have hk' : k' < ls.length := by simpa using hk
          have h1 := ih_res.2.2.2 k' hk'
          simp only [List.length_append, List.length_singleton] at h1
          have hidx : acc.1.length + (k' + 1) = acc.1.length + 1 + k' := by omega
          rw [hidx, h1]
          rfl
  have res := hfold e ([], st) (by simp)
  unfold ringStVal
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.1 < e.length := he_len ▸ k.2
  have hget := res.2.2.2 k.1 hk
  simp only [List.length_nil, zero_add] at hget
  rw [hget]

/-- **Semantic evaluation of `ringSLPBerkowitzDet`**: over any commutative ring `K` and any
root `α : K` of the monic integer polynomial `ψ`, the `r = ψ.length` pure integer-coefficient
SLPs `F₀, ..., F_{r-1}` satisfy `∑ j < r, F_j(x) * α^j = det M(x)`. -/
theorem ringSLPBerkowitzDet_eval {n D : ℕ} {K : Type*} [CommRing K]
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (entries : List (List (List (ℤ × List (ℤ × Fin n)))))
    (hD_rows : entries.length = D) (hD_cols : ∀ row ∈ entries, row.length = D)
    (hD_el : ∀ row ∈ entries, ∀ e ∈ row, e.length = ψ.length)
    (α : K) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) :
    (ringSLPBerkowitzDet ψ D entries).length = ψ.length ∧
    ∀ x : Fin n → K,
      ∑ j : Fin ψ.length, ((ringSLPBerkowitzDet ψ D entries).getD j.1 ⟨[]⟩).eval x * α ^ j.1 =
        (ringLinearMatrix (D := D) ψ.length entries x α).det := by
  set r := ψ.length
  unfold ringSLPBerkowitzDet
  have hrow_fold : ∀ (rows : List (List (List (ℤ × List (ℤ × Fin n)))))
      (acc : List (List (List ℕ)) × SLPState n),
      (∀ row ∈ acc.1, ∀ e ∈ row, e.length = r) →
      (∀ row ∈ acc.1, ∀ e ∈ row, ∀ i ∈ e, i < acc.2.gates.length) →
      (∀ row ∈ acc.1, row.length = D) →
      (∀ row ∈ rows, row.length = D) →
      (∀ row ∈ rows, ∀ e ∈ row, e.length = r) →
      let res := rows.foldl (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
        let rRes := row.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
          let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) ([], rowAcc.2)
        (rowAcc.1 ++ [rRes.1], rRes.2)) acc
      StExt acc.2 res.2 ∧ res.1.length = acc.1.length + rows.length ∧
      (∀ row ∈ res.1, row.length = D) ∧
      (∀ row ∈ res.1, ∀ e ∈ row, e.length = r) ∧
      (∀ row ∈ res.1, ∀ e ∈ row, ∀ i ∈ e, i < res.2.gates.length) ∧
      ∀ (x : Fin n → K) (i j : ℕ), i < rows.length → j < D →
        ringStVal r res.2 x α ((res.1.getD (acc.1.length + i) []).getD j []) =
          ∑ k : Fin r, evalLinearForm (((rows.getD i []).getD j []).getD k.1 (0, [])) x * α ^ k.1 := by
    intro rows
    induction rows with
    | nil =>
      intro acc h1 h2 h3 _ _
      exact ⟨stExt_refl _, by simp, h3, h1, h2, fun _ _ _ hi => by simp at hi⟩
    | cons row rows ih =>
      intro acc hacc_el hacc_lt hacc_row hrows_row hrows_el
      simp only [List.foldl_cons]
      have hcol_fold : ∀ (cols : List (List (ℤ × List (ℤ × Fin n))))
          (cAcc : List (List ℕ) × SLPState n),
          (∀ e ∈ cAcc.1, e.length = r) → (∀ e ∈ cAcc.1, ∀ i ∈ e, i < cAcc.2.gates.length) →
          (∀ e ∈ cols, e.length = r) →
          let res := cols.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
            let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) cAcc
          StExt cAcc.2 res.2 ∧ res.1.length = cAcc.1.length + cols.length ∧
          (∀ e ∈ res.1, e.length = r) ∧ (∀ e ∈ res.1, ∀ i ∈ e, i < res.2.gates.length) ∧
          ∀ (x : Fin n → K) (j : ℕ), j < cols.length →
            ringStVal r res.2 x α (res.1.getD (cAcc.1.length + j) []) =
              ∑ k : Fin r, evalLinearForm ((cols.getD j []).getD k.1 (0, [])) x * α ^ k.1 := by
        intro cols
        induction cols with
        | nil =>
          intro cAcc h1 h2 _
          exact ⟨stExt_refl _, by simp, h1, h2, fun _ _ hj => by simp at hj⟩
        | cons e cols ihc =>
          intro cAcc hc_el hc_lt hcols_el
          simp only [List.foldl_cons]
          have he_r := hcols_el e List.mem_cons_self
          have hes := ringEmitLinearEntry_struct r e cAcc.2 he_r
          generalize hes_eq : ringEmitLinearEntry e cAcc.2 = pres; rcases pres with ⟨eIdxs, s1⟩; dsimp only
          rw [hes_eq] at hes; dsimp only at hes
          obtain ⟨he_ext, he_len, he_lt, _, _, _⟩ := hes
          have hc1_el : ∀ e' ∈ cAcc.1 ++ [eIdxs], e'.length = r := fun e' he' => by
            rcases List.mem_append.1 he' with he' | he'
            · exact hc_el e' he'
            · rw [List.mem_singleton.1 he']; exact he_len
          have hc1_lt : ∀ e' ∈ cAcc.1 ++ [eIdxs], ∀ i ∈ e', i < s1.gates.length := fun e' he' i hi => by
            rcases List.mem_append.1 he' with he' | he'
            · exact lt_of_lt_of_le (hc_lt e' he' i hi) he_ext.length_le
            · rw [List.mem_singleton.1 he'] at hi; exact he_lt i hi
          have ihc_res := ihc (cAcc.1 ++ [eIdxs], s1) hc1_el hc1_lt
            (fun e' he' => hcols_el e' (List.mem_cons_of_mem _ he'))
          dsimp only at ihc_res
          refine ⟨stExt_trans he_ext ihc_res.1, ?_, ihc_res.2.2.1, ihc_res.2.2.2.1, ?_⟩
          · rw [ihc_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
          · intro x j hj
            cases j with
            | zero =>
              rw [Nat.add_zero]
              have hmem : eIdxs ∈ cAcc.1 ++ [eIdxs] := List.mem_append_right _ (List.mem_singleton_self _)
              have hpre : (cAcc.1 ++ [eIdxs]) <+: (cols.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
                  let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) (cAcc.1 ++ [eIdxs], s1)).1 := by
                clear ihc_res hmem
                suffices H : ∀ (qs : List (List (ℤ × List (ℤ × Fin n)))) (a0 : List (List ℕ)) (s0 : SLPState n),
                    a0 <+: (qs.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
                      let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) (a0, s0)).1 from
                  H cols (cAcc.1 ++ [eIdxs]) s1
                intro qs
                induction qs with
                | nil => intro a0 s0; exact List.prefix_refl _
                | cons q qs ihq => intro a0 s0; rw [List.foldl_cons]; exact (List.prefix_append _ _).trans (ihq _ _)
              obtain ⟨tail, htail⟩ := hpre
              have hget : (cAcc.1 ++ [eIdxs]).getD cAcc.1.length [] = eIdxs := by
                rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
              rw [← htail, List.getD_append _ _ _ _ (by simp), hget,
                ringStVal_of_stExt r ihc_res.1 x α (hc1_lt eIdxs hmem) (hc1_el eIdxs hmem)]
              have hev := ringEmitLinearEntry_eval r e cAcc.2 he_r x α
              rw [hes_eq] at hev; dsimp only at hev
              exact hev
            | succ j' =>
              have hj' : j' < cols.length := by simpa using hj
              have h1 := ihc_res.2.2.2.2 x j' hj'
              simp only [List.length_append, List.length_singleton] at h1
              have hidx : cAcc.1.length + (j' + 1) = cAcc.1.length + 1 + j' := by omega
              rw [hidx, h1]
              rfl
      have hcr := hcol_fold row ([], acc.2) (by simp) (by simp) (hrows_el row List.mem_cons_self)
      generalize hcr_eq : row.foldl _ ([], acc.2) = pcr; rcases pcr with ⟨rIdxs, s1⟩; dsimp only
      rw [hcr_eq] at hcr; dsimp only at hcr
      obtain ⟨hcr_ext, hcr_len, hcr_el, hcr_lt, hcr_val⟩ := hcr
      have hacc1_el : ∀ row' ∈ acc.1 ++ [rIdxs], ∀ e ∈ row', e.length = r := fun row' hr' => by
        rcases List.mem_append.1 hr' with hr' | hr'
        · exact hacc_el row' hr'
        · rw [List.mem_singleton.1 hr']; exact hcr_el
      have hacc1_lt : ∀ row' ∈ acc.1 ++ [rIdxs], ∀ e ∈ row', ∀ i ∈ e, i < s1.gates.length := fun row' hr' e he i hi => by
        rcases List.mem_append.1 hr' with hr' | hr'
        · exact lt_of_lt_of_le (hacc_lt row' hr' e he i hi) hcr_ext.length_le
        · rw [List.mem_singleton.1 hr'] at he; exact hcr_lt e he i hi
      have hacc1_row : ∀ row' ∈ acc.1 ++ [rIdxs], row'.length = D := fun row' hr' => by
        rcases List.mem_append.1 hr' with hr' | hr'
        · exact hacc_row row' hr'
        · rw [List.mem_singleton.1 hr', hcr_len, hrows_row row List.mem_cons_self]; simp
      have ih_res := ih (acc.1 ++ [rIdxs], s1) hacc1_el hacc1_lt hacc1_row
        (fun row' hr' => hrows_row row' (List.mem_cons_of_mem _ hr'))
        (fun row' hr' => hrows_el row' (List.mem_cons_of_mem _ hr'))
      dsimp only at ih_res
      refine ⟨stExt_trans hcr_ext ih_res.1, ?_, ih_res.2.2.1, ih_res.2.2.2.1, ih_res.2.2.2.2.1, ?_⟩
      · rw [ih_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro x i j hi hj
        cases i with
        | zero =>
          rw [Nat.add_zero]
          have hmem : rIdxs ∈ acc.1 ++ [rIdxs] := List.mem_append_right _ (List.mem_singleton_self _)
          have hpre : (acc.1 ++ [rIdxs]) <+: (rows.foldl (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
              let rRes := row.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
                let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) ([], rowAcc.2)
              (rowAcc.1 ++ [rRes.1], rRes.2)) (acc.1 ++ [rIdxs], s1)).1 := by
            clear ih_res hmem
            suffices H : ∀ (qs : List (List (List (ℤ × List (ℤ × Fin n))))) (a0 : List (List (List ℕ))) (s0 : SLPState n),
                a0 <+: (qs.foldl (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
                  let rRes := row.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
                    let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) ([], rowAcc.2)
                  (rowAcc.1 ++ [rRes.1], rRes.2)) (a0, s0)).1 from
              H rows (acc.1 ++ [rIdxs]) s1
            intro qs
            induction qs with
            | nil => intro a0 s0; exact List.prefix_refl _
            | cons q qs ihq => intro a0 s0; rw [List.foldl_cons]; exact (List.prefix_append _ _).trans (ihq _ _)
          obtain ⟨tail, htail⟩ := hpre
          have hget : (acc.1 ++ [rIdxs]).getD acc.1.length [] = rIdxs := by
            rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          have hj_row : j < row.length := by rw [hrows_row row List.mem_cons_self]; exact hj
          have hj_r : j < rIdxs.length := by rw [hcr_len]; simpa using hj_row
          have hmem_e : rIdxs.getD j [] ∈ rIdxs := by
            rw [List.getD_eq_getElem _ _ hj_r]; exact List.getElem_mem hj_r
          rw [← htail, List.getD_append _ _ _ _ (by simp), hget,
            ringStVal_of_stExt r ih_res.1 x α (hcr_lt _ hmem_e) (hcr_el _ hmem_e)]
          simpa using hcr_val x j hj_row
        | succ i' =>
          have hi' : i' < rows.length := by simpa using hi
          have h1 := ih_res.2.2.2.2.2 x i' j hi' hj
          simp only [List.length_append, List.length_singleton] at h1
          have hidx : acc.1.length + (i' + 1) = acc.1.length + 1 + i' := by omega
          rw [hidx, h1]
          rfl
  have hmat := hrow_fold entries ([], (⟨[]⟩ : SLPState n)) (by simp) (by simp) (by simp) hD_cols hD_el
  generalize hmat_eq : entries.foldl (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
    let rRes := row.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
      let res := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [res.1], res.2)) ([], rowAcc.2)
    (rowAcc.1 ++ [rRes.1], rRes.2)) ([], (⟨[]⟩ : SLPState n)) = pmat
  rcases pmat with ⟨matIdxs, st1⟩; dsimp only
  rw [hmat_eq] at hmat; dsimp only at hmat
  obtain ⟨_, hmat_len, hmat_row, hmat_el, hmat_lt, hmat_val⟩ := hmat
  have hmat_len' : matIdxs.length = D := by simpa [hD_rows] using hmat_len
  have hdet_s := ringEmitBerkowitzDet_struct ψ hψ D matIdxs st1 hmat_len' hmat_row hmat_el hmat_lt
    (maxStDeg st1) (by
      have : ∀ l : List ℕ, 1 ≤ l.foldr (fun i acc => max (stDeg st1 i) acc) 1 := fun l => by
        induction l with | nil => exact le_rfl | cons _ _ ih => exact le_trans ih (le_max_right _ _)
      exact this _)
    (fun _ hr _ he i hi => stDeg_le_maxStDeg st1 (hmat_lt _ hr _ he i hi))
  generalize hdet_eq : ringEmitBerkowitzDet ψ D matIdxs st1 = pdet; rcases pdet with ⟨detIdxs, st2⟩; dsimp only
  rw [hdet_eq] at hdet_s; dsimp only at hdet_s
  obtain ⟨_, _, hdet_len, hdet_lt, _, _⟩ := hdet_s
  have hzc := emitConst_struct 0 st2
  generalize hz_eq : emitConst 0 st2 = pz; rcases pz with ⟨z, st3⟩; dsimp only
  rw [hz_eq] at hzc; dsimp only at hzc
  obtain ⟨hze, hzlt, _, _⟩ := hzc
  refine ⟨by simp [hdet_len, r], fun x => ?_⟩
  have hdet_e := ringEmitBerkowitzDet_eval ψ hψ D (ringLinearMatrix r entries x α) matIdxs st1
    hmat_len' hmat_row hmat_el hmat_lt x α hα (fun i j => by
      simpa [ringLinearMatrix] using hmat_val x i.1 j.1 (by omega) j.2)
  rw [hdet_eq] at hdet_e; dsimp only at hdet_e
  rw [← hdet_e]
  unfold ringStVal
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hj : j.1 < detIdxs.length := hdet_len ▸ j.2
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map,
    List.getD_eq_getElem _ _ hj]
  set idx := detIdxs[j.1]'hj
  have hidx_lt : idx < st2.gates.length := hdet_lt idx (List.getElem_mem hj)
  have hgate : (emitAdd idx z st3).2.gates = st3.gates ++ [SLPGate.add idx z] := rfl
  rw [hgate, eval_snoc_add_zero st3 idx z x (lt_of_lt_of_le hidx_lt hze.length_le) hzlt ?_]
  · exact stVal_of_stExt hze x hidx_lt
  · have hev := emitConst_eval (R := K) 0 st2 x
    rw [hz_eq] at hev; dsimp only at hev
    simpa [stVal] using hev

/-- **`Ω`-invariance of every integer-coefficient SLP `F ∈ ringSLPBerkowitzDet ψ D entries`**:
if `α : ℂ` is a root of `ψ` whose powers `1, α, ..., α^{r-1}` are `ℚ`-linearly independent,
and `π : Perm (Fin n)` preserves `det M(x)` on integer vectors `x : Fin n → ℤ`, then every
component `F ∈ ringSLPBerkowitzDet ψ D entries` is strictly `π`-invariant over EVERY
commutative ring `R`. -/
theorem ringSLPBerkowitzDet_invariant {n D : ℕ}
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (entries : List (List (List (ℤ × List (ℤ × Fin n)))))
    (hD_rows : entries.length = D) (hD_cols : ∀ row ∈ entries, row.length = D)
    (hD_el : ∀ row ∈ entries, ∀ e ∈ row, e.length = ψ.length)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1))
    (π : Perm (Fin n))
    (hdet_inv : ∀ x : Fin n → ℤ,
      (ringLinearMatrix (D := D) ψ.length entries (fun i => (x (π i) : ℂ)) α).det =
      (ringLinearMatrix (D := D) ψ.length entries (fun i => (x i : ℂ)) α).det) :
    ∀ F ∈ ringSLPBerkowitzDet ψ D entries,
      ∀ (R : Type*) [CommRing R] (x : Fin n → R), F.eval (fun i => x (π i)) = F.eval x := by
  have hev := ringSLPBerkowitzDet_eval (K := ℂ) ψ hψ entries hD_rows hD_cols hD_el α hα
  set Fs := ringSLPBerkowitzDet ψ D entries
  have hint : ∀ (F : SLP n), F ∈ Fs → ∀ x : Fin n → ℤ, F.eval (fun i => x (π i)) = F.eval x := by
    intro F hF x
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hF
    have hj' : j < ψ.length := by rw [← hev.1]; exact hj
    have hsum1 := hev.2 (fun i => (x (π i) : ℂ))
    have hsum2 := hev.2 (fun i => (x i : ℂ))
    rw [hdet_inv x, ← hsum2] at hsum1
    have heq_sum : (∑ k : Fin ψ.length,
        (((Fs.getD k.1 ⟨[]⟩).eval (fun i => x (π i)) : ℤ) : ℚ) • α ^ k.1) =
        ∑ k : Fin ψ.length, (((Fs.getD k.1 ⟨[]⟩).eval x : ℤ) : ℚ) • α ^ k.1 := by
      have hcast : ∀ (y : Fin n → ℤ) (k : Fin ψ.length),
          ((Fs.getD k.1 ⟨[]⟩).eval (fun i => (y i : ℂ))) =
            (((Fs.getD k.1 ⟨[]⟩).eval y : ℤ) : ℂ) := fun y k => by
        change (Fs.getD k.1 ⟨[]⟩).eval (⇑(Int.castRingHom ℂ) ∘ y) = _
        rw [← SLP.eval_map (Int.castRingHom ℂ)]; rfl
      simpa only [hcast, Algebra.smul_def, eq_ratCast, Rat.cast_intCast] using hsum1
    have hcoeff := Fintype.linearIndependent_iff.mp hlin
      (fun k => (((Fs.getD k.1 ⟨[]⟩).eval (fun i => x (π i)) : ℤ) : ℚ) -
        (((Fs.getD k.1 ⟨[]⟩).eval x : ℤ) : ℚ))
      (by simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact heq_sum) ⟨j, hj'⟩
    have hq : (((Fs.getD j ⟨[]⟩).eval (fun i => x (π i)) : ℤ) : ℚ) =
        (((Fs.getD j ⟨[]⟩).eval x : ℤ) : ℚ) :=
      sub_eq_zero.mp hcoeff
    have hz : (Fs.getD j ⟨[]⟩).eval (fun i => x (π i)) = (Fs.getD j ⟨[]⟩).eval x :=
      Int.cast_injective hq
    have hget : Fs.getD j ⟨[]⟩ = Fs[j] := List.getD_eq_getElem Fs ⟨[]⟩ hj
    rwa [hget] at hz
  intro F hF R _ x
  have hpoly : (F.relabel π).toMvPolynomial = F.toMvPolynomial := by
    apply mvPolynomial_eq_of_eval_int_eq
    intro y
    rw [SLP.eval_toMvPolynomial, SLP.eval_toMvPolynomial, SLP.eval_relabel]
    exact hint F hF y
  change F.eval (x ∘ π) = F.eval x
  rw [← SLP.eval_relabel, ← SLP.aeval_toMvPolynomial, hpoly, SLP.aeval_toMvPolynomial]

/-- **`O \ Ω`-anti-invariance of every integer-coefficient SLP `F ∈ ringSLPBerkowitzDet ψ D entries`**:
if `α : ℂ` is a root of `ψ` whose powers `1, α, ..., α^{r-1}` are `ℚ`-linearly independent,
and `π : Perm (Fin n)` negates `det M(x)` on integer vectors `x : Fin n → ℤ`, then every
component `F ∈ ringSLPBerkowitzDet ψ D entries` is strictly `π`-anti-invariant over EVERY
commutative ring `R`. -/
theorem ringSLPBerkowitzDet_antiinvariant {n D : ℕ}
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (entries : List (List (List (ℤ × List (ℤ × Fin n)))))
    (hD_rows : entries.length = D) (hD_cols : ∀ row ∈ entries, row.length = D)
    (hD_el : ∀ row ∈ entries, ∀ e ∈ row, e.length = ψ.length)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1))
    (π : Perm (Fin n))
    (hdet_anti : ∀ x : Fin n → ℤ,
      (ringLinearMatrix (D := D) ψ.length entries (fun i => (x (π i) : ℂ)) α).det =
      -(ringLinearMatrix (D := D) ψ.length entries (fun i => (x i : ℂ)) α).det) :
    ∀ F ∈ ringSLPBerkowitzDet ψ D entries,
      ∀ (R : Type*) [CommRing R] (x : Fin n → R), F.eval (fun i => x (π i)) = -F.eval x := by
  have hev := ringSLPBerkowitzDet_eval (K := ℂ) ψ hψ entries hD_rows hD_cols hD_el α hα
  set Fs := ringSLPBerkowitzDet ψ D entries
  have hint : ∀ (F : SLP n), F ∈ Fs → ∀ x : Fin n → ℤ, F.eval (fun i => x (π i)) = -F.eval x := by
    intro F hF x
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hF
    have hj' : j < ψ.length := by rw [← hev.1]; exact hj
    have hsum1 := hev.2 (fun i => (x (π i) : ℂ))
    have hsum2 := hev.2 (fun i => (x i : ℂ))
    rw [hdet_anti x, ← hsum2] at hsum1
    have heq_sum : (∑ k : Fin ψ.length,
        (((Fs.getD k.1 ⟨[]⟩).eval (fun i => x (π i)) : ℤ) : ℚ) • α ^ k.1) =
        ∑ k : Fin ψ.length, ((-((Fs.getD k.1 ⟨[]⟩).eval x : ℤ) : ℤ) : ℚ) • α ^ k.1 := by
      have hcast : ∀ (y : Fin n → ℤ) (k : Fin ψ.length),
          ((Fs.getD k.1 ⟨[]⟩).eval (fun i => (y i : ℂ))) =
            (((Fs.getD k.1 ⟨[]⟩).eval y : ℤ) : ℂ) := fun y k => by
        change (Fs.getD k.1 ⟨[]⟩).eval (⇑(Int.castRingHom ℂ) ∘ y) = _
        rw [← SLP.eval_map (Int.castRingHom ℂ)]; rfl
      have hsum1' : (∑ k : Fin ψ.length,
          (((Fs.getD k.1 ⟨[]⟩).eval (fun i => x (π i)) : ℤ) : ℂ) * α ^ k.1) =
          ∑ k : Fin ψ.length, ((-((Fs.getD k.1 ⟨[]⟩).eval x : ℤ) : ℤ) : ℂ) * α ^ k.1 := by
        simpa only [hcast, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] using hsum1
      simpa only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast] using hsum1'
    have hcoeff := Fintype.linearIndependent_iff.mp hlin
      (fun k => (((Fs.getD k.1 ⟨[]⟩).eval (fun i => x (π i)) : ℤ) : ℚ) -
        ((-((Fs.getD k.1 ⟨[]⟩).eval x : ℤ) : ℤ) : ℚ))
      (by simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact heq_sum) ⟨j, hj'⟩
    have hq : (((Fs.getD j ⟨[]⟩).eval (fun i => x (π i)) : ℤ) : ℚ) =
        ((-((Fs.getD j ⟨[]⟩).eval x : ℤ) : ℤ) : ℚ) := sub_eq_zero.mp hcoeff
    have hz : (Fs.getD j ⟨[]⟩).eval (fun i => x (π i)) = -(Fs.getD j ⟨[]⟩).eval x :=
      Int.cast_injective hq
    have hget : Fs.getD j ⟨[]⟩ = Fs[j] := List.getD_eq_getElem Fs ⟨[]⟩ hj
    rwa [hget] at hz
  intro F hF R _ x
  have hpoly : (F.relabel π).toMvPolynomial = -F.toMvPolynomial := by
    apply mvPolynomial_eq_of_eval_int_eq
    intro y
    rw [SLP.eval_toMvPolynomial, map_neg, SLP.eval_toMvPolynomial, SLP.eval_relabel]
    exact hint F hF y
  change F.eval (x ∘ π) = -F.eval x
  rw [← SLP.eval_relabel, ← SLP.aeval_toMvPolynomial, hpoly, map_neg, SLP.aeval_toMvPolynomial]

private theorem ringSLPZero_allDeg {n : ℕ} (r : ℕ) (st : SLPState n) (B : ℕ)
    (hB : AllDeg st B) (hB1 : 1 ≤ B) : AllDeg (ringSLPZero r st).2 B := by
  unfold ringSLPZero
  exact allDeg_mono (allDeg_emitConst 0 st B hB) (max_le le_rfl hB1)

private theorem ringSLPOne_allDeg {n : ℕ} (r : ℕ) (st : SLPState n) (B : ℕ)
    (hB : AllDeg st B) (hB1 : 1 ≤ B) : AllDeg (ringSLPOne r st).2 B := by
  cases r with
  | zero => exact hB
  | succ m =>
    unfold ringSLPOne
    have h1 : AllDeg (emitConst 1 st).2 B :=
      allDeg_mono (allDeg_emitConst 1 st B hB) (max_le le_rfl hB1)
    exact allDeg_mono (allDeg_emitConst 0 _ B h1) (max_le le_rfl hB1)

private theorem ringSLPAdd_allDeg {n : ℕ} (a b : List ℕ) (st : SLPState n) (B dA dB : ℕ)
    (hB : AllDeg st B) (ha_lt : ∀ i ∈ a, i < st.gates.length) (hb_lt : ∀ i ∈ b, i < st.gates.length)
    (hdA : ∀ i ∈ a, stDeg st i ≤ dA) (hdB : ∀ i ∈ b, stDeg st i ≤ dB)
    (hBound : max dA dB + 1 ≤ B) : AllDeg (ringSLPAdd a b st).2 B := by
  unfold ringSLPAdd
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : List ℕ × SLPState n),
      StExt st acc.2 → AllDeg acc.2 B →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length ∧ stDeg st p.1 ≤ dA ∧ stDeg st p.2 ≤ dB) →
      AllDeg (ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
        let res := emitAdd p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) acc).2 B := by
    intro ps
    induction ps with
    | nil => intro acc _ hA _; exact hA
    | cons p ps ih =>
      intro acc hst hA hps
      obtain ⟨hp1, hp2, hpd1, hpd2⟩ := hps p List.mem_cons_self
      have he := emitAdd_struct p.1 p.2 acc.2
      have hadd := allDeg_emitAdd' p.1 p.2 acc.2 B hA
        (by rw [stDeg_of_stExt hst hp1]; omega)
        (by rw [stDeg_of_stExt hst hp2]; omega)
      exact ih _ (stExt_trans hst he.1) hadd fun q hq => hps q (List.mem_cons_of_mem _ hq)
  exact hfold (a.zip b) ([], st) (stExt_refl st) hB fun p hp => by
    have hmem := List.of_mem_zip hp
    exact ⟨ha_lt _ hmem.1, hb_lt _ hmem.2, hdA _ hmem.1, hdB _ hmem.2⟩

private theorem ringSLPSub_allDeg {n : ℕ} (a b : List ℕ) (st : SLPState n) (B dA dB : ℕ)
    (hB : AllDeg st B) (ha_lt : ∀ i ∈ a, i < st.gates.length) (hb_lt : ∀ i ∈ b, i < st.gates.length)
    (hdA : ∀ i ∈ a, stDeg st i ≤ dA) (hdB : ∀ i ∈ b, stDeg st i ≤ dB)
    (hBound : max dA dB + 1 ≤ B) : AllDeg (ringSLPSub a b st).2 B := by
  unfold ringSLPSub
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : List ℕ × SLPState n),
      StExt st acc.2 → AllDeg acc.2 B →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length ∧ stDeg st p.1 ≤ dA ∧ stDeg st p.2 ≤ dB) →
      AllDeg (ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℕ) =>
        let res := emitSub p.1 p.2 acc.2; (acc.1 ++ [res.1], res.2)) acc).2 B := by
    intro ps
    induction ps with
    | nil => intro acc _ hA _; exact hA
    | cons p ps ih =>
      intro acc hst hA hps
      obtain ⟨hp1, hp2, hpd1, hpd2⟩ := hps p List.mem_cons_self
      have he := emitSub_struct p.1 p.2 acc.2
      have hsub := allDeg_emitSub' p.1 p.2 acc.2 B hA
        (by rw [stDeg_of_stExt hst hp1]; omega)
        (by rw [stDeg_of_stExt hst hp2]; omega)
      exact ih _ (stExt_trans hst he.1) hsub fun q hq => hps q (List.mem_cons_of_mem _ hq)
  exact hfold (a.zip b) ([], st) (stExt_refl st) hB fun p hp => by
    have hmem := List.of_mem_zip hp
    exact ⟨ha_lt _ hmem.1, hb_lt _ hmem.2, hdA _ hmem.1, hdB _ hmem.2⟩

private theorem ringSLPReduceStep_allDeg {n : ℕ} (ψ : List ℤ) (cs : List ℕ) (st : SLPState n)
    (B dC : ℕ) (hψ : 1 ≤ ψ.length) (hB : AllDeg st B)
    (hcs_lt : ∀ i ∈ cs, i < st.gates.length) (hcs_deg : ∀ i ∈ cs, stDeg st i ≤ dC)
    (hBound : dC + 2 ≤ B) : AllDeg (ringSLPReduceStep ψ cs st).2 B := by
  unfold ringSLPReduceStep
  dsimp only
  split_ifs with hle
  · exact hB
  · set m := cs.length - 1 - ψ.length
    set top := cs.getLastD 0
    set mid := (cs.drop m).take ψ.length
    have htop_mem : top ∈ cs := by
      dsimp [top]
      have hne : 0 < cs.length := by omega
      rw [getLastD_eq_getD, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have htop_lt : top < st.gates.length := hcs_lt top htop_mem
    have htop_deg : stDeg st top ≤ dC := hcs_deg top htop_mem
    have hmid_sub : ∀ i ∈ mid, i ∈ cs := fun i hi => List.mem_of_mem_drop (List.mem_of_mem_take hi)
    have hfold : ∀ (ps : List (ℕ × ℤ)) (acc : List ℕ × SLPState n),
        StExt st acc.2 → AllDeg acc.2 B →
        (∀ p ∈ ps, p.1 ∈ cs) →
        AllDeg (ps.foldl (fun (acc : List ℕ × SLPState n) (p : ℕ × ℤ) =>
          let p1 := emitConst p.2 acc.2; let p2 := emitMul p1.1 top p1.2
          let p3 := emitSub p.1 p2.1 p2.2; (acc.1 ++ [p3.1], p3.2)) acc).2 B := by
      intro ps
      induction ps with
      | nil => intro acc _ hA _; exact hA
      | cons p ps ih =>
        intro acc hst hA hps
        have hp_mem := hps p List.mem_cons_self
        have hc_s := emitConst_struct p.2 acc.2
        have hm_s := emitMul_struct (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2
        have hs_s := emitSub_struct p.1
          (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).1
          (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).2
        have hA1 : AllDeg (emitConst p.2 acc.2).2 B :=
          allDeg_mono (allDeg_emitConst p.2 acc.2 B hA) (max_le le_rfl (by omega))
        have hc_deg : stDeg (emitConst p.2 acc.2).2 (emitConst p.2 acc.2).1 = 1 := hc_s.2.2.2
        have htop_deg1 : stDeg (emitConst p.2 acc.2).2 top ≤ dC := by
          rw [stDeg_of_stExt (stExt_trans hst hc_s.1) htop_lt]; exact htop_deg
        have hA2 : AllDeg (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).2 B :=
          allDeg_emitMul _ _ _ B hA1 (by omega)
        have hst12 : StExt acc.2 (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).2 :=
          stExt_trans hc_s.1 hm_s.1
        have hp_deg2 : stDeg (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).2 p.1 ≤ dC := by
          rw [stDeg_of_stExt (stExt_trans hst hst12) (hcs_lt _ hp_mem)]; exact hcs_deg _ hp_mem
        have hm_deg2 : stDeg (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).2
            (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).1 ≤ dC + 1 := by
          rw [hm_s.2.2.2, hc_deg]; omega
        have hA3 : AllDeg (emitSub p.1
            (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).1
            (emitMul (emitConst p.2 acc.2).1 top (emitConst p.2 acc.2).2).2).2 B :=
          allDeg_emitSub' _ _ _ B hA2 (by omega) (by omega)
        exact ih _ (stExt_trans hst (stExt_trans hst12 hs_s.1)) hA3
          fun q hq => hps q (List.mem_cons_of_mem _ hq)
    exact hfold (mid.zip ψ) ([], st) (stExt_refl st) hB fun p hp => hmid_sub p.1 (List.of_mem_zip hp).1

private theorem ringSLPMul_allDeg {n : ℕ} (ψ : List ℤ) (a b : List ℕ) (st : SLPState n)
    (B dA dB : ℕ) (hψ : 1 ≤ ψ.length) (hB : AllDeg st B)
    (ha_len : a.length = ψ.length) (hb_len : b.length = ψ.length)
    (ha_lt : ∀ i ∈ a, i < st.gates.length) (hb_lt : ∀ i ∈ b, i < st.gates.length)
    (hdA : ∀ i ∈ a, stDeg st i ≤ dA) (hdB : ∀ i ∈ b, stDeg st i ≤ dB)
    (hBound : max 1 (dA + dB) + 3 * ψ.length ≤ B) : AllDeg (ringSLPMul ψ a b st).2 B := by
  set r := ψ.length
  unfold ringSLPMul
  rw [if_neg (by omega : r ≠ 0)]
  have hconv_fold : ∀ (ks : List ℕ) (acc : List ℕ × SLPState n),
      StExt st acc.2 → AllDeg acc.2 B →
      (∀ i ∈ acc.1, i < acc.2.gates.length) →
      (∀ i ∈ acc.1, stDeg acc.2 i ≤ max 1 (dA + dB) + r) →
      let res := ks.foldl (fun (acc : List ℕ × SLPState n) (k : ℕ) =>
        let pairs := (List.range r).filterMap fun i =>
          if i ≤ k ∧ k - i < r then some (a.getD i 0, b.getD (k - i) 0) else none
        let dotRes := emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2
        (acc.1 ++ [dotRes.1], dotRes.2)) acc
      StExt acc.2 res.2 ∧ AllDeg res.2 B ∧ res.1.length = acc.1.length + ks.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max 1 (dA + dB) + r) := by
    intro ks
    induction ks with
    | nil => intro acc _ hA hlt hd; exact ⟨stExt_refl _, hA, by simp, hlt, hd⟩
    | cons k ks ih =>
      intro acc hst hA hlt hd
      set pairs := (List.range r).filterMap fun i =>
        if i ≤ k ∧ k - i < r then some (a.getD i 0, b.getD (k - i) 0) else none
      have hp_len : pairs.length ≤ r := (List.length_filterMap_le _ _).trans (by simp)
      have hfst_lt : ∀ i ∈ pairs.map Prod.fst, i < acc.2.gates.length := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        rw [List.mem_range] at hj; split_ifs at hif with hc; cases hif
        have hmem : a.getD j 0 ∈ a := by
          rw [List.getD_eq_getElem _ _ (by rw [ha_len]; exact hj)]; exact List.getElem_mem _
        exact lt_of_lt_of_le (ha_lt _ hmem) hst.length_le
      have hsnd_lt : ∀ i ∈ pairs.map Prod.snd, i < acc.2.gates.length := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        split_ifs at hif with hc; cases hif
        have hmem : b.getD (k - j) 0 ∈ b := by
          rw [List.getD_eq_getElem _ _ (by rw [hb_len]; exact hc.2)]; exact List.getElem_mem _
        exact lt_of_lt_of_le (hb_lt _ hmem) hst.length_le
      have hfst_deg : ∀ i ∈ pairs.map Prod.fst, stDeg acc.2 i ≤ dA := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        rw [List.mem_range] at hj; split_ifs at hif with hc; cases hif
        have hmem : a.getD j 0 ∈ a := by
          rw [List.getD_eq_getElem _ _ (by rw [ha_len]; exact hj)]; exact List.getElem_mem _
        rw [stDeg_of_stExt hst (ha_lt _ hmem)]; exact hdA _ hmem
      have hsnd_deg : ∀ i ∈ pairs.map Prod.snd, stDeg acc.2 i ≤ dB := fun i hi => by
        rcases List.mem_map.1 hi with ⟨p, hp, rfl⟩
        rcases List.mem_filterMap.1 hp with ⟨j, hj, hif⟩
        split_ifs at hif with hc; cases hif
        have hmem : b.getD (k - j) 0 ∈ b := by
          rw [List.getD_eq_getElem _ _ (by rw [hb_len]; exact hc.2)]; exact List.getElem_mem _
        rw [stDeg_of_stExt hst (hb_lt _ hmem)]; exact hdB _ hmem
      have hdot_s := emitDot_struct (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2
        hfst_lt hsnd_lt dA dB hfst_deg hsnd_deg
      have hdot_A := emitDot_allDeg (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2 B dA dB
        hA hfst_lt hsnd_lt hfst_deg hsnd_deg
      have hzip_le : ((pairs.map Prod.fst).zip (pairs.map Prod.snd)).length ≤ r := by
        rw [List.length_zip, List.length_map, List.length_map, min_self]; exact hp_len
      have hA1 : AllDeg (emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2).2 B :=
        allDeg_mono hdot_A (max_le le_rfl (by omega))
      have hacc1_lt : ∀ i ∈ acc.1 ++ [(emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2).1],
          i < (emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2).2.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hlt i hi) hdot_s.1.length_le
        · rw [List.mem_singleton.1 hi]; exact hdot_s.2.1
      have hacc1_deg : ∀ i ∈ acc.1 ++ [(emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2).1],
          stDeg (emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2).2 i ≤ max 1 (dA + dB) + r := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · rw [stDeg_of_stExt hdot_s.1 (hlt i hi)]; exact hd i hi
        · rw [List.mem_singleton.1 hi]; exact hdot_s.2.2.2.trans (Nat.add_le_add_left hzip_le _)
      have ih_res := ih (acc.1 ++ [(emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2).1],
        (emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2).2)
        (stExt_trans hst hdot_s.1) hA1 hacc1_lt hacc1_deg
      refine ⟨stExt_trans hdot_s.1 ih_res.1, ih_res.2.1, ?_, ih_res.2.2.2⟩
      rw [List.foldl_cons, ih_res.2.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hconv := hconv_fold (List.range (2 * r - 1)) ([], st) (stExt_refl st) hB (by simp) (by simp)
  dsimp only at hconv ⊢
  generalize hconv_eq : (List.range (2 * r - 1)).foldl
    (fun (acc : List ℕ × SLPState n) (k : ℕ) =>
      let pairs := (List.range r).filterMap fun i =>
        if i ≤ k ∧ k - i < r then some (a.getD i 0, b.getD (k - i) 0) else none
      let dotRes := emitDot (pairs.map Prod.fst) (pairs.map Prod.snd) acc.2
      (acc.1 ++ [dotRes.1], dotRes.2)) ([], st) = pconv
  rcases pconv with ⟨convOut, sConv⟩
  rw [hconv_eq] at hconv; dsimp only at hconv
  have hconv_len : convOut.length = 2 * r - 1 := by simpa using hconv.2.2.1
  have hr_fold : ∀ t : ℕ, t ≤ r - 1 →
      let res := (List.range t).foldl
        (fun (acc : List ℕ × SLPState n) _ => ringSLPReduceStep ψ acc.1 acc.2) (convOut, sConv)
      AllDeg res.2 B ∧ res.1.length = 2 * r - 1 - t ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max 1 (dA + dB) + r + 2 * t) := by
    intro t ht
    induction t with
    | zero => exact ⟨hconv.2.1, hconv_len, hconv.2.2.2.1, fun i hi => by simpa using hconv.2.2.2.2 i hi⟩
    | succ t ih =>
      have ih_res := ih (Nat.le_of_succ_le ht)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range t).foldl
        (fun (acc : List ℕ × SLPState n) _ => ringSLPReduceStep ψ acc.1 acc.2) (convOut, sConv)
      have hgt : ψ.length < cur.1.length := by
        have := ih_res.2.1
        dsimp [r] at this hψ ⊢; omega
      have hred_s := ringSLPReduceStep_struct ψ cur.1 cur.2 hgt ih_res.2.2.1
        (max 1 (dA + dB) + r + 2 * t) ih_res.2.2.2
      have hred_A := ringSLPReduceStep_allDeg ψ cur.1 cur.2 B (max 1 (dA + dB) + r + 2 * t) hψ
        ih_res.1 ih_res.2.2.1 ih_res.2.2.2 (by dsimp [r] at hBound ⊢; omega)
      generalize hred_eq : ringSLPReduceStep ψ cur.1 cur.2 = pred
      rcases pred with ⟨cur', s'⟩; dsimp only
      rw [hred_eq] at hred_s hred_A; dsimp only at hred_s hred_A
      obtain ⟨_, _, hclen', hclt', _, hcdeg'⟩ := hred_s
      refine ⟨hred_A, by rw [hclen', ih_res.2.1]; omega, hclt', fun i hi => ?_⟩
      have hmax1 : max (max 1 (dA + dB) + r + 2 * t) 1 = max 1 (dA + dB) + r + 2 * t :=
        max_eq_left (by omega)
      have := hcdeg' i hi
      rw [hmax1] at this
      omega
  exact (hr_fold (r - 1) le_rfl).1

private theorem ringEmitDot_allDeg {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (u v : List (List ℕ)) (st : SLPState n) (B dU dV : ℕ)
    (hB : AllDeg st B) (hu_len : ∀ e ∈ u, e.length = ψ.length) (hv_len : ∀ e ∈ v, e.length = ψ.length)
    (hu : ∀ e ∈ u, ∀ i ∈ e, i < st.gates.length) (hv : ∀ e ∈ v, ∀ i ∈ e, i < st.gates.length)
    (hdU : ∀ e ∈ u, ∀ i ∈ e, stDeg st i ≤ dU) (hdV : ∀ e ∈ v, ∀ i ∈ e, stDeg st i ≤ dV)
    (hBound : max 1 (dU + dV) + 3 * ψ.length + (u.zip v).length ≤ B) :
    AllDeg (ringEmitDot ψ u v st).2 B := by
  set r := ψ.length
  unfold ringEmitDot
  have hzs := ringSLPZero_struct r st 2 le_rfl
  have hzA := ringSLPZero_allDeg r st B hB (by omega)
  have hfold : ∀ (ps : List (List ℕ × List ℕ)) (acc : List ℕ × SLPState n) (k : ℕ),
      StExt (ringSLPZero r st).2 acc.2 → AllDeg acc.2 B →
      acc.1.length = r → (∀ i ∈ acc.1, i < acc.2.gates.length) →
      (∀ i ∈ acc.1, stDeg acc.2 i ≤ max 1 (dU + dV) + 3 * r + k) →
      k + ps.length ≤ (u.zip v).length →
      (∀ p ∈ ps, p.1.length = r ∧ p.2.length = r ∧
        (∀ i ∈ p.1, i < st.gates.length) ∧ (∀ i ∈ p.2, i < st.gates.length) ∧
        (∀ i ∈ p.1, stDeg st i ≤ dU) ∧ (∀ i ∈ p.2, stDeg st i ≤ dV)) →
      AllDeg (ps.foldl (fun (acc : List ℕ × SLPState n) (p : List ℕ × List ℕ) =>
        let pr := ringSLPMul ψ p.1 p.2 acc.2; ringSLPAdd acc.1 pr.1 pr.2) acc).2 B := by
    intro ps
    induction ps with
    | nil => intro acc _ _ hA _ _ _ _ _; exact hA
    | cons p ps ih =>
      intro acc k hst0 hA hlen hlt hd hk hps
      obtain ⟨hp1_len, hp2_len, hp1_lt, hp2_lt, hp1_d, hp2_d⟩ := hps p List.mem_cons_self
      have hst_all : StExt st acc.2 := stExt_trans hzs.1 hst0
      have hmul_s := ringSLPMul_struct ψ hψ p.1 p.2 acc.2 hp1_len hp2_len
        (fun i hi => lt_of_lt_of_le (hp1_lt i hi) hst_all.length_le)
        (fun i hi => lt_of_lt_of_le (hp2_lt i hi) hst_all.length_le) dU dV
        (fun i hi => by rw [stDeg_of_stExt hst_all (hp1_lt i hi)]; exact hp1_d i hi)
        (fun i hi => by rw [stDeg_of_stExt hst_all (hp2_lt i hi)]; exact hp2_d i hi)
      have hmul_A := ringSLPMul_allDeg ψ p.1 p.2 acc.2 B dU dV hψ hA hp1_len hp2_len
        (fun i hi => lt_of_lt_of_le (hp1_lt i hi) hst_all.length_le)
        (fun i hi => lt_of_lt_of_le (hp2_lt i hi) hst_all.length_le)
        (fun i hi => by rw [stDeg_of_stExt hst_all (hp1_lt i hi)]; exact hp1_d i hi)
        (fun i hi => by rw [stDeg_of_stExt hst_all (hp2_lt i hi)]; exact hp2_d i hi)
        (by dsimp [r] at hBound ⊢; omega)
      generalize hmul_eq : ringSLPMul ψ p.1 p.2 acc.2 = pmul; rcases pmul with ⟨pr, s1⟩; dsimp only
      rw [hmul_eq] at hmul_s hmul_A; dsimp only at hmul_s hmul_A
      have hadd_s := ringSLPAdd_struct r acc.1 pr s1 2 hlen hmul_s.2.2.1
        (fun i hi => lt_of_lt_of_le (hlt i hi) hmul_s.1.length_le) hmul_s.2.2.2.1
        (max 1 (dU + dV) + 3 * r + k) (max 1 (dU + dV) + 3 * r)
        (fun i hi => by rw [stDeg_of_stExt hmul_s.1 (hlt i hi)]; exact hd i hi) hmul_s.2.2.2.2.2
      have hadd_A := ringSLPAdd_allDeg acc.1 pr s1 B
        (max 1 (dU + dV) + 3 * r + k) (max 1 (dU + dV) + 3 * r) hmul_A
        (fun i hi => lt_of_lt_of_le (hlt i hi) hmul_s.1.length_le) hmul_s.2.2.2.1
        (fun i hi => by rw [stDeg_of_stExt hmul_s.1 (hlt i hi)]; exact hd i hi) hmul_s.2.2.2.2.2
        (by simp only [List.length_cons] at hk; dsimp [r] at hBound ⊢; omega)
      generalize hadd_eq : ringSLPAdd acc.1 pr s1 = padd; rcases padd with ⟨sumV, s2⟩
      rw [hadd_eq] at hadd_s hadd_A; dsimp only at hadd_s hadd_A
      obtain ⟨hadd_e, _, hadd_len, hadd_lt, _, hadd_deg⟩ := hadd_s
      have ih_res := ih (sumV, s2) (k + 1) (stExt_trans hst0 (stExt_trans hmul_s.1 hadd_e)) hadd_A
        hadd_len hadd_lt (fun i hi => (hadd_deg i hi).trans (by omega))
        (by simp only [List.length_cons] at hk; omega)
        fun q hq => hps q (List.mem_cons_of_mem _ hq)
      rw [List.foldl_cons, hmul_eq]; dsimp only; rw [hadd_eq]
      exact ih_res
  exact hfold (u.zip v) (ringSLPZero r st) 0 (stExt_refl _) hzA hzs.2.2.1 hzs.2.2.2.1
    (fun i hi => (hzs.2.2.2.2.2 i hi).trans (by omega)) (by simp) fun p hp => by
      have hmem := List.of_mem_zip hp
      exact ⟨hu_len _ hmem.1, hv_len _ hmem.2, hu _ hmem.1, hv _ hmem.2, hdU _ hmem.1, hdV _ hmem.2⟩

private theorem ringEmitMatVec_allDeg {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (M : List (List (List ℕ))) (v : List (List ℕ)) (st : SLPState n) (B dM dv rowMax : ℕ)
    (hB : AllDeg st B) (hM_len : ∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length)
    (hv_len : ∀ e ∈ v, e.length = ψ.length)
    (hM : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (hv : ∀ e ∈ v, ∀ i ∈ e, i < st.gates.length)
    (hrowLen : ∀ row ∈ M, row.length ≤ rowMax)
    (hdM : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ dM)
    (hdv : ∀ e ∈ v, ∀ i ∈ e, stDeg st i ≤ dv)
    (hBound : max 1 (dM + dv) + 3 * ψ.length + min rowMax v.length ≤ B) :
    AllDeg (ringEmitMatVec ψ M v st).2 B := by
  unfold ringEmitMatVec
  have hfold : ∀ (rows : List (List (List ℕ))) (acc : List (List ℕ) × SLPState n),
      StExt st acc.2 → AllDeg acc.2 B →
      (∀ row ∈ rows, row.length ≤ rowMax) →
      (∀ row ∈ rows, ∀ e ∈ row, e.length = ψ.length) →
      (∀ row ∈ rows, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length) →
      (∀ row ∈ rows, ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ dM) →
      AllDeg (rows.foldl (fun (acc : List (List ℕ) × SLPState n) row =>
        let d := ringEmitDot ψ row v acc.2; (acc.1 ++ [d.1], d.2)) acc).2 B := by
    intro rows
    induction rows with
    | nil => intro acc _ hA _ _ _ _; exact hA
    | cons row rows ih =>
      intro acc hst hA hrl hr_el hr_lt hr_d
      have hd_s := ringEmitDot_struct ψ hψ row v acc.2 (hr_el row List.mem_cons_self) hv_len
        (fun e he i hi => lt_of_lt_of_le (hr_lt row List.mem_cons_self e he i hi) hst.length_le)
        (fun e he i hi => lt_of_lt_of_le (hv e he i hi) hst.length_le) dM dv
        (fun e he i hi => by rw [stDeg_of_stExt hst (hr_lt row List.mem_cons_self e he i hi)]; exact hr_d row List.mem_cons_self e he i hi)
        (fun e he i hi => by rw [stDeg_of_stExt hst (hv e he i hi)]; exact hdv e he i hi)
      have hzip_le : (row.zip v).length ≤ min rowMax v.length := by
        rw [List.length_zip]; have := hrl row List.mem_cons_self; omega
      have hd_A := ringEmitDot_allDeg ψ hψ row v acc.2 B dM dv hA
        (hr_el row List.mem_cons_self) hv_len
        (fun e he i hi => lt_of_lt_of_le (hr_lt row List.mem_cons_self e he i hi) hst.length_le)
        (fun e he i hi => lt_of_lt_of_le (hv e he i hi) hst.length_le)
        (fun e he i hi => by rw [stDeg_of_stExt hst (hr_lt row List.mem_cons_self e he i hi)]; exact hr_d row List.mem_cons_self e he i hi)
        (fun e he i hi => by rw [stDeg_of_stExt hst (hv e he i hi)]; exact hdv e he i hi)
        (by omega)
      exact ih _ (stExt_trans hst hd_s.1) hd_A
        (fun q hq => hrl q (List.mem_cons_of_mem _ hq))
        (fun q hq => hr_el q (List.mem_cons_of_mem _ hq))
        (fun q hq => hr_lt q (List.mem_cons_of_mem _ hq))
        (fun q hq => hr_d q (List.mem_cons_of_mem _ hq))
  exact hfold M ([], st) (stExt_refl st) hB hrowLen hM_len hM hdM

private theorem ringEmitBerkowitzStep_allDeg {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (a : List ℕ) (r s : List (List ℕ)) (M' : List (List (List ℕ))) (c : List (List ℕ))
    (st : SLPState n) (B d₀ dC : ℕ) (hB : AllDeg st B) (hd₀ : 1 ≤ d₀) (hdC : 1 ≤ dC)
    (ha_len : a.length = ψ.length) (hr_len : ∀ e ∈ r, e.length = ψ.length)
    (hs_len : ∀ e ∈ s, e.length = ψ.length) (hM'_el : ∀ row ∈ M', ∀ e ∈ row, e.length = ψ.length)
    (hc_el : ∀ e ∈ c, e.length = ψ.length) (hs_len_r : s.length = r.length)
    (hM'_len : M'.length = r.length) (hM'_row : ∀ row ∈ M', row.length = r.length)
    (hc_len : c.length = r.length + 1)
    (ha : ∀ i ∈ a, i < st.gates.length) (hr : ∀ e ∈ r, ∀ i ∈ e, i < st.gates.length)
    (hs : ∀ e ∈ s, ∀ i ∈ e, i < st.gates.length)
    (hM' : ∀ row ∈ M', ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (hc : ∀ e ∈ c, ∀ i ∈ e, i < st.gates.length)
    (hda : ∀ i ∈ a, stDeg st i ≤ d₀) (hdr : ∀ e ∈ r, ∀ i ∈ e, stDeg st i ≤ d₀)
    (hds : ∀ e ∈ s, ∀ i ∈ e, stDeg st i ≤ d₀) (hdM' : ∀ row ∈ M', ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ d₀)
    (hdc : ∀ e ∈ c, ∀ i ∈ e, stDeg st i ≤ dC)
    (hBound : dC + (r.length + 1) * (d₀ + 3 * ψ.length + r.length + 1) + 3 * ψ.length + r.length + 5 ≤ B) :
    AllDeg (ringEmitBerkowitzStep ψ a r s M' c st).2 B := by
  set rr := ψ.length
  set m := r.length
  set Mbig := (m + 1) * (d₀ + 3 * rr + m + 1)
  have h1_B : 1 ≤ B := by
    have : 1 ≤ (m + 1) * (d₀ + 3 * rr + m + 1) := Nat.mul_pos (Nat.succ_pos m) (by omega)
    omega
  unfold ringEmitBerkowitzStep
  have hqfold : ∀ k : ℕ, k ≤ m →
      let qRes := (List.range k).foldl
        (fun (acc : List (List ℕ) × List (List ℕ) × SLPState n) _ =>
          let q := ringEmitDot ψ r acc.2.1 acc.2.2
          let vNext := ringEmitMatVec ψ M' acc.2.1 q.2
          (q.1 :: acc.1, vNext.1, vNext.2))
        ([], s, st)
      StExt st qRes.2.2 ∧ AllDeg qRes.2.2 B ∧ qRes.1.length = k ∧ qRes.2.1.length = m ∧
      (∀ e ∈ qRes.1, e.length = rr) ∧ (∀ e ∈ qRes.2.1, e.length = rr) ∧
      (∀ e ∈ qRes.1, ∀ i ∈ e, i < qRes.2.2.gates.length) ∧
      (∀ e ∈ qRes.2.1, ∀ i ∈ e, i < qRes.2.2.gates.length) ∧
      (∀ e ∈ qRes.1, ∀ i ∈ e, stDeg qRes.2.2 i ≤ (k + 1) * (d₀ + 3 * rr + m + 1)) ∧
      (∀ e ∈ qRes.2.1, ∀ i ∈ e, stDeg qRes.2.2 i ≤ (k + 1) * (d₀ + 3 * rr + m + 1)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨stExt_refl _, hB, rfl, hs_len_r, by simp, hs_len, by simp, hs, by simp,
        fun e he i hi => (hds e he i hi).trans (by nlinarith)⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hcur_eq : (List.range k).foldl _ ([], s, st) = pcur
      rcases pcur with ⟨qs, v, sCur⟩
      rw [hcur_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hse, hACur, hqlen, hvlen, hqel, hvel, hqlt, hvlt, hqdeg, hvdeg⟩ := ih_res
      have hdot_s := ringEmitDot_struct ψ hψ r v sCur hr_len hvel
        (fun e he i hi => lt_of_lt_of_le (hr e he i hi) hse.length_le) hvlt
        d₀ ((k + 1) * (d₀ + 3 * rr + m + 1))
        (fun e he i hi => by rw [stDeg_of_stExt hse (hr e he i hi)]; exact hdr e he i hi) hvdeg
      have hzip_le : (r.zip v).length ≤ m := by rw [List.length_zip]; omega
      have hkm_le : d₀ + (k + 1) * (d₀ + 3 * ψ.length + m + 1) + 3 * ψ.length + m ≤ Mbig := by
        have h1 : k + 1 ≤ m := hk
        have hmul : (k + 1) * (d₀ + 3 * ψ.length + m + 1) ≤ m * (d₀ + 3 * ψ.length + m + 1) :=
          Nat.mul_le_mul_right _ h1
        have hstep : Mbig = m * (d₀ + 3 * ψ.length + m + 1) + (d₀ + 3 * ψ.length + m + 1) := by
          dsimp [Mbig, rr]; ring
        omega
      have hdot_A := ringEmitDot_allDeg ψ hψ r v sCur B d₀ ((k + 1) * (d₀ + 3 * rr + m + 1))
        hACur hr_len hvel (fun e he i hi => lt_of_lt_of_le (hr e he i hi) hse.length_le) hvlt
        (fun e he i hi => by rw [stDeg_of_stExt hse (hr e he i hi)]; exact hdr e he i hi) hvdeg
        (by
          have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + 3 * ψ.length + m + 1) := by have : 1 ≤ d₀ := hd₀; omega
          have hmax : max 1 (d₀ + (k + 1) * (d₀ + 3 * ψ.length + m + 1)) =
              d₀ + (k + 1) * (d₀ + 3 * ψ.length + m + 1) := max_eq_right h1
          dsimp only [rr] at hBound ⊢; rw [hmax]; omega)
      generalize hd_eq : ringEmitDot ψ r v sCur = pd; rcases pd with ⟨q, s1⟩; dsimp only
      rw [hd_eq] at hdot_s hdot_A; dsimp only at hdot_s hdot_A
      obtain ⟨hde, _, hdlen, hdlt, _, hddeg⟩ := hdot_s
      have hmv_s := ringEmitMatVec_struct ψ hψ M' v s1 hM'_el hvel
        (fun row hrow e he i hi => lt_of_lt_of_le (hM' row hrow e he i hi) (stExt_trans hse hde).length_le)
        (fun e he i hi => lt_of_lt_of_le (hvlt e he i hi) hde.length_le)
        d₀ ((k + 1) * (d₀ + 3 * rr + m + 1)) m (fun row hrow => (hM'_row row hrow).le)
        (fun row hrow e he i hi => by
          rw [stDeg_of_stExt (stExt_trans hse hde) (hM' row hrow e he i hi)]; exact hdM' row hrow e he i hi)
        (fun e he i hi => by rw [stDeg_of_stExt hde (hvlt e he i hi)]; exact hvdeg e he i hi)
      have hmin_le : min m v.length ≤ m := min_le_left _ _
      have hmv_A := ringEmitMatVec_allDeg ψ hψ M' v s1 B d₀ ((k + 1) * (d₀ + 3 * rr + m + 1)) m
        hdot_A hM'_el hvel
        (fun row hrow e he i hi => lt_of_lt_of_le (hM' row hrow e he i hi) (stExt_trans hse hde).length_le)
        (fun e he i hi => lt_of_lt_of_le (hvlt e he i hi) hde.length_le)
        (fun row hrow => (hM'_row row hrow).le)
        (fun row hrow e he i hi => by
          rw [stDeg_of_stExt (stExt_trans hse hde) (hM' row hrow e he i hi)]; exact hdM' row hrow e he i hi)
        (fun e he i hi => by rw [stDeg_of_stExt hde (hvlt e he i hi)]; exact hvdeg e he i hi)
        (by
          have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + 3 * ψ.length + m + 1) := by have : 1 ≤ d₀ := hd₀; omega
          have hmax : max 1 (d₀ + (k + 1) * (d₀ + 3 * ψ.length + m + 1)) =
              d₀ + (k + 1) * (d₀ + 3 * ψ.length + m + 1) := max_eq_right h1
          dsimp only [rr] at hBound ⊢; rw [hmax]; omega)
      generalize hmv_eq : ringEmitMatVec ψ M' v s1 = pmv; rcases pmv with ⟨vNext, s2⟩
      rw [hmv_eq] at hmv_s hmv_A; dsimp only at hmv_s hmv_A
      obtain ⟨hmve, _, hmvlen, hmvel, hmvlt, _, hmvdeg⟩ := hmv_s
      refine ⟨stExt_trans hse (stExt_trans hde hmve), hmv_A, by simp [hqlen], by rw [hmvlen, hM'_len],
        ?_, hmvel, ?_, hmvlt, ?_, ?_⟩
      · intro e he; rcases List.mem_cons.1 he with rfl | he; exacts [hdlen, hqel e he]
      · intro e he i hi
        rcases List.mem_cons.1 he with rfl | he
        · exact lt_of_lt_of_le (hdlt i hi) hmve.length_le
        · exact lt_of_lt_of_le (hqlt e he i hi) (stExt_trans hde hmve).length_le
      · intro e he i hi
        rcases List.mem_cons.1 he with rfl | he
        · rw [stDeg_of_stExt hmve (hdlt i hi)]
          refine (hddeg i hi).trans ?_
          have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + 3 * rr + m + 1) := by have : 1 ≤ d₀ := hd₀; omega
          rw [max_eq_right h1]
          have hstep_k : (k + 1 + 1) * (d₀ + 3 * rr + m + 1) =
              (k + 1) * (d₀ + 3 * rr + m + 1) + (d₀ + 3 * rr + m + 1) := by ring
          dsimp only [rr] at hstep_k ⊢; omega
        · rw [stDeg_of_stExt (stExt_trans hde hmve) (hqlt e he i hi)]
          exact (hqdeg e he i hi).trans (Nat.mul_le_mul_right _ (by omega))
      · intro e he i hi
        refine (hmvdeg e he i hi).trans ?_
        have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + 3 * rr + m + 1) := by have : 1 ≤ d₀ := hd₀; omega
        rw [max_eq_right h1]
        have hstep_k : (k + 1 + 1) * (d₀ + 3 * rr + m + 1) =
            (k + 1) * (d₀ + 3 * rr + m + 1) + (d₀ + 3 * rr + m + 1) := by ring
        dsimp only [rr] at hstep_k ⊢; omega
  have hq_all := hqfold m le_rfl
  generalize hq_eq : (List.range m).foldl _ ([], s, st) = pq
  rcases pq with ⟨qsRev, v_unused, st1⟩
  rw [hq_eq] at hq_all; dsimp only at hq_all
  obtain ⟨hst1_ext, hAst1, hqs_len, _, hqs_el, _, hqs_lt, _, hqs_deg, _⟩ := hq_all
  rcases c with _ | ⟨c0, cRest⟩
  · simp at hc_len
  simp only [List.head?_cons]
  set qs := qsRev.reverse
  have hqs_el' : ∀ e ∈ qs, e.length = rr := fun e he => hqs_el e (List.mem_reverse.1 he)
  have hqs_lt' : ∀ e ∈ qs, ∀ i ∈ e, i < st1.gates.length := fun e he =>
    hqs_lt e (List.mem_reverse.1 he)
  have hqs_deg' : ∀ e ∈ qs, ∀ i ∈ e, stDeg st1 i ≤ Mbig := fun e he =>
    hqs_deg e (List.mem_reverse.1 he)
  have hcfold : ∀ k : ℕ, k ≤ m + 1 →
      let cTailRes := (List.range k).foldl
        (fun (acc : List (List ℕ) × SLPState n) idx0 =>
          let l := idx0 + 1; let sCur := acc.2
          let t1Res := if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
            else ringSLPZero ψ.length sCur
          let acRes := ringSLPMul ψ a ((c0 :: cRest).getD (l - 1) []) t1Res.2
          let baseRes := ringSLPSub t1Res.1 acRes.1 acRes.2
          let inRes := if l ≥ 2 then
              (List.range (l - 1)).foldl
                (fun (inAcc : List ℕ × SLPState n) j =>
                  let qIdx := qs.getD (l - 2 - j) []; let cIdx := (c0 :: cRest).getD j []
                  let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
                  ringSLPSub inAcc.1 prodRes.1 prodRes.2)
                baseRes
            else baseRes
          (acc.1 ++ [inRes.1], inRes.2))
        ([], st1)
      StExt st1 cTailRes.2 ∧ AllDeg cTailRes.2 B := by
    intro k hk
    induction k with
    | zero => exact ⟨stExt_refl _, hAst1⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hacc_eq : (List.range k).foldl _ ([], st1) = pacc
      rcases pacc with ⟨out, sCur⟩
      rw [hacc_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hsc_ext, hACur⟩ := ih_res
      set l := k + 1
      have hst_sCur : StExt st sCur := stExt_trans hst1_ext hsc_ext
      have ht1_spec : ∀ p : List ℕ × SLPState n,
          p = (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
            else ringSLPZero rr sCur) →
          StExt sCur p.2 ∧ AllDeg p.2 B ∧ p.1.length = rr ∧
          (∀ i ∈ p.1, i < p.2.gates.length) ∧ (∀ i ∈ p.1, stDeg p.2 i ≤ dC) := by
        intro p hp; subst hp
        by_cases hlt : l < (c0 :: cRest).length
        · rw [if_pos hlt]
          have hmem : (c0 :: cRest).getD l [] ∈ c0 :: cRest := by
            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
          exact ⟨stExt_refl _, hACur, hc_el _ hmem,
            fun i hi => lt_of_lt_of_le (hc _ hmem i hi) hst_sCur.length_le,
            fun i hi => by rw [stDeg_of_stExt hst_sCur (hc _ hmem i hi)]; exact hdc _ hmem i hi⟩
        · rw [if_neg hlt]
          have hzs := ringSLPZero_struct rr sCur 2 le_rfl
          exact ⟨hzs.1, ringSLPZero_allDeg rr sCur B hACur h1_B, hzs.2.2.1, hzs.2.2.2.1,
            fun i hi => (hzs.2.2.2.2.2 i hi).trans hdC⟩
      generalize ht1_eq : (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
        else ringSLPZero rr sCur) = pt1
      have ht1_res := ht1_spec pt1 ht1_eq.symm
      rcases pt1 with ⟨t1, s1⟩; dsimp only at ht1_res ⊢
      obtain ⟨hs1_ext, hAs1, ht1_len, ht1_lt, ht1_deg⟩ := ht1_res
      have hs1_all : StExt st s1 := stExt_trans hst_sCur hs1_ext
      have hlm1 : l - 1 < (c0 :: cRest).length := by omega
      have hcm1_mem : (c0 :: cRest).getD (l - 1) [] ∈ c0 :: cRest := by
        rw [List.getD_eq_getElem _ _ hlm1]; exact List.getElem_mem hlm1
      have hd₀_le : d₀ ≤ Mbig := by dsimp [Mbig]; nlinarith
      have hac_s := ringSLPMul_struct ψ hψ a ((c0 :: cRest).getD (l - 1) []) s1 ha_len (hc_el _ hcm1_mem)
        (fun i hi => lt_of_lt_of_le (ha i hi) hs1_all.length_le)
        (fun i hi => lt_of_lt_of_le (hc _ hcm1_mem i hi) hs1_all.length_le) d₀ dC
        (fun i hi => by rw [stDeg_of_stExt hs1_all (ha i hi)]; exact hda i hi)
        (fun i hi => by rw [stDeg_of_stExt hs1_all (hc _ hcm1_mem i hi)]; exact hdc _ hcm1_mem i hi)
      have hac_A := ringSLPMul_allDeg ψ a ((c0 :: cRest).getD (l - 1) []) s1 B d₀ dC hψ hAs1
        ha_len (hc_el _ hcm1_mem)
        (fun i hi => lt_of_lt_of_le (ha i hi) hs1_all.length_le)
        (fun i hi => lt_of_lt_of_le (hc _ hcm1_mem i hi) hs1_all.length_le)
        (fun i hi => by rw [stDeg_of_stExt hs1_all (ha i hi)]; exact hda i hi)
        (fun i hi => by rw [stDeg_of_stExt hs1_all (hc _ hcm1_mem i hi)]; exact hdc _ hcm1_mem i hi)
        (by dsimp [rr] at hBound ⊢; omega)
      generalize hac_eq : ringSLPMul ψ a ((c0 :: cRest).getD (l - 1) []) s1 = pac
      rcases pac with ⟨ac, s2⟩
      rw [hac_eq] at hac_s hac_A; dsimp only at hac_s hac_A
      obtain ⟨hs2_ext, _, hac_len, hac_lt, _, hac_deg⟩ := hac_s
      have hbase_s := ringSLPSub_struct rr t1 ac s2 2 ht1_len hac_len
        (fun i hi => lt_of_lt_of_le (ht1_lt i hi) hs2_ext.length_le) hac_lt
        dC (max 1 (d₀ + dC) + 3 * rr)
        (fun i hi => by rw [stDeg_of_stExt hs2_ext (ht1_lt i hi)]; exact ht1_deg i hi) hac_deg
      have hbase_A := ringSLPSub_allDeg t1 ac s2 B dC (max 1 (d₀ + dC) + 3 * rr) hac_A
        (fun i hi => lt_of_lt_of_le (ht1_lt i hi) hs2_ext.length_le) hac_lt
        (fun i hi => by rw [stDeg_of_stExt hs2_ext (ht1_lt i hi)]; exact ht1_deg i hi) hac_deg
        (by dsimp [rr] at hBound ⊢; omega)
      generalize hbase_eq : ringSLPSub t1 ac s2 = pbase
      rcases pbase with ⟨base, s3⟩
      rw [hbase_eq] at hbase_s hbase_A; dsimp only at hbase_s hbase_A
      obtain ⟨hs3_ext, _, hbase_len, hbase_lt, _, hbase_deg⟩ := hbase_s
      have hs13 : StExt sCur s3 := stExt_trans hs1_ext (stExt_trans hs2_ext hs3_ext)
      have hbase_deg' : ∀ i ∈ base, stDeg s3 i ≤ Mbig + dC + 3 * rr + 1 := fun i hi =>
        (hbase_deg i hi).trans (by omega)
      have hres_inv : ∀ pr : List ℕ × SLPState n,
          pr = (if l ≥ 2 then
              (List.range (l - 1)).foldl
                (fun (inAcc : List ℕ × SLPState n) j =>
                  let qIdx := qs.getD (l - 2 - j) []; let cIdx := (c0 :: cRest).getD j []
                  let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
                  ringSLPSub inAcc.1 prodRes.1 prodRes.2)
                (base, s3)
            else (base, s3)) →
          StExt s3 pr.2 ∧ AllDeg pr.2 B := by
        intro pr hpr; subst hpr
        by_cases hl2 : l ≥ 2
        · rw [if_pos hl2]
          have hin_fold : ∀ t : ℕ, t ≤ l - 1 →
              let rIn := (List.range t).foldl
                (fun (inAcc : List ℕ × SLPState n) j =>
                  let qIdx := qs.getD (l - 2 - j) []; let cIdx := (c0 :: cRest).getD j []
                  let prodRes := ringSLPMul ψ qIdx cIdx inAcc.2
                  ringSLPSub inAcc.1 prodRes.1 prodRes.2)
                (base, s3)
              StExt s3 rIn.2 ∧ AllDeg rIn.2 B ∧ rIn.1.length = rr ∧
              (∀ i ∈ rIn.1, i < rIn.2.gates.length) ∧
              (∀ i ∈ rIn.1, stDeg rIn.2 i ≤ Mbig + dC + 3 * rr + 1 + t) := by
            intro t ht
            induction t with
            | zero => exact ⟨stExt_refl _, hbase_A, hbase_len, hbase_lt, fun i hi => by simpa using hbase_deg' i hi⟩
            | succ t iht =>
              have iht_res := iht (Nat.le_of_succ_le ht)
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              generalize hin_eq : (List.range t).foldl _ (base, s3) = pin
              rcases pin with ⟨accIn, sIn⟩; dsimp only
              rw [hin_eq] at iht_res; dsimp only at iht_res
              obtain ⟨hsIn_ext, hAIn, haccIn_len, haccIn_lt, haccIn_deg⟩ := iht_res
              have hq_mem : qs.getD (l - 2 - t) [] ∈ qs := by
                have hltq : l - 2 - t < qs.length := by rw [List.length_reverse, hqs_len]; omega
                rw [List.getD_eq_getElem _ _ hltq]; exact List.getElem_mem hltq
              have hc_mem : (c0 :: cRest).getD t [] ∈ c0 :: cRest := by
                have hltc : t < (c0 :: cRest).length := by omega
                rw [List.getD_eq_getElem _ _ hltc]; exact List.getElem_mem hltc
              have hs1_sIn : StExt st1 sIn := stExt_trans (stExt_trans hsc_ext hs13) hsIn_ext
              have hst_sIn : StExt st sIn := stExt_trans hst1_ext hs1_sIn
              have hpr_s := ringSLPMul_struct ψ hψ (qs.getD (l - 2 - t) []) ((c0 :: cRest).getD t []) sIn
                (hqs_el' _ hq_mem) (hc_el _ hc_mem)
                (fun i hi => lt_of_lt_of_le (hqs_lt' _ hq_mem i hi) hs1_sIn.length_le)
                (fun i hi => lt_of_lt_of_le (hc _ hc_mem i hi) hst_sIn.length_le) Mbig dC
                (fun i hi => by rw [stDeg_of_stExt hs1_sIn (hqs_lt' _ hq_mem i hi)]; exact hqs_deg' _ hq_mem i hi)
                (fun i hi => by rw [stDeg_of_stExt hst_sIn (hc _ hc_mem i hi)]; exact hdc _ hc_mem i hi)
              have hpr_A := ringSLPMul_allDeg ψ (qs.getD (l - 2 - t) []) ((c0 :: cRest).getD t []) sIn B
                Mbig dC hψ hAIn (hqs_el' _ hq_mem) (hc_el _ hc_mem)
                (fun i hi => lt_of_lt_of_le (hqs_lt' _ hq_mem i hi) hs1_sIn.length_le)
                (fun i hi => lt_of_lt_of_le (hc _ hc_mem i hi) hst_sIn.length_le)
                (fun i hi => by rw [stDeg_of_stExt hs1_sIn (hqs_lt' _ hq_mem i hi)]; exact hqs_deg' _ hq_mem i hi)
                (fun i hi => by rw [stDeg_of_stExt hst_sIn (hc _ hc_mem i hi)]; exact hdc _ hc_mem i hi)
                (by
                  have h1 : 1 ≤ Mbig + dC := by have := hd₀_le; omega
                  dsimp [rr] at hBound ⊢; omega)
              generalize hpr_eq : ringSLPMul ψ (qs.getD (l - 2 - t) []) ((c0 :: cRest).getD t []) sIn = ppr
              rcases ppr with ⟨pr, sPr⟩; dsimp only
              rw [hpr_eq] at hpr_s hpr_A; dsimp only at hpr_s hpr_A
              obtain ⟨hsPr_ext, _, hpr_len, hpr_lt, _, hpr_deg⟩ := hpr_s
              have hsub_s := ringSLPSub_struct rr accIn pr sPr 2 haccIn_len hpr_len
                (fun i hi => lt_of_lt_of_le (haccIn_lt i hi) hsPr_ext.length_le) hpr_lt
                (Mbig + dC + 3 * rr + 1 + t) (max 1 (Mbig + dC) + 3 * rr)
                (fun i hi => by rw [stDeg_of_stExt hsPr_ext (haccIn_lt i hi)]; exact haccIn_deg i hi) hpr_deg
              have hsub_A := ringSLPSub_allDeg accIn pr sPr B
                (Mbig + dC + 3 * rr + 1 + t) (max 1 (Mbig + dC) + 3 * rr) hpr_A
                (fun i hi => lt_of_lt_of_le (haccIn_lt i hi) hsPr_ext.length_le) hpr_lt
                (fun i hi => by rw [stDeg_of_stExt hsPr_ext (haccIn_lt i hi)]; exact haccIn_deg i hi) hpr_deg
                (by
                  have h1 : 1 ≤ Mbig + dC := by have := hd₀_le; omega
                  have htm : t ≤ m := by omega
                  dsimp [rr] at hBound ⊢; omega)
              generalize hs_eq : ringSLPSub accIn pr sPr = psf; rcases psf with ⟨res, sF⟩; dsimp only
              rw [hs_eq] at hsub_s hsub_A; dsimp only at hsub_s hsub_A
              obtain ⟨hsF_ext, _, hres_len, hres_lt, _, hres_deg⟩ := hsub_s
              refine ⟨stExt_trans hsIn_ext (stExt_trans hsPr_ext hsF_ext), hsub_A, hres_len, hres_lt, fun i hi => ?_⟩
              refine (hres_deg i hi).trans ?_
              have h1 : 1 ≤ Mbig + dC := by have := hd₀_le; omega
              rw [max_eq_right h1]; omega
          have hin := hin_fold (l - 1) le_rfl
          exact ⟨hin.1, hin.2.1⟩
        · rw [if_neg hl2]
          exact ⟨stExt_refl _, hbase_A⟩
      have ht1_eq' : (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l [], sCur)
        else ringSLPZero ψ.length sCur) = (t1, s1) := ht1_eq
      rw [ht1_eq', hac_eq]; dsimp only; rw [hbase_eq]
      have hfin := hres_inv _ rfl
      exact ⟨stExt_trans hsc_ext (stExt_trans hs13 hfin.1), hfin.2⟩
  rw [hq_eq]; dsimp only
  exact (hcfold (m + 1) le_rfl).2

private theorem ringEmitBerkowitzCharPoly_allDeg {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length) :
    ∀ (D : ℕ) (M : List (List (List ℕ))) (st : SLPState n) (B d₀ : ℕ),
      AllDeg st B → M.length = D → (∀ row ∈ M, row.length = D) →
      (∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length) →
      (∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length) →
      1 ≤ d₀ → (∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ d₀) →
      (D + 1) ^ 2 * (d₀ + 3 * ψ.length + D + 6) ≤ B →
      AllDeg (ringEmitBerkowitzCharPoly ψ D M st).2 B
  | 0, _, st, B, _, hB, _, _, _, _, _, _, hBound => by
    unfold ringEmitBerkowitzCharPoly
    have h1_B : 1 ≤ B := le_trans (by nlinarith) hBound
    exact ringSLPOne_allDeg ψ.length st B hB h1_B
  | m + 1, M, st, B, d₀, hB, hM_len, hM_row, hM_el, hM_lt, hd₀, hdM, hBound => by
    unfold ringEmitBerkowitzCharPoly
    have h1_B : 1 ≤ B := le_trans (by nlinarith) hBound
    have hz_s := ringSLPZero_struct ψ.length st 2 le_rfl
    have hz_A := ringSLPZero_allDeg ψ.length st B hB h1_B
    generalize hz_eq : ringSLPZero ψ.length st = pz; rcases pz with ⟨z, st0⟩
    rw [hz_eq] at hz_s hz_A; dsimp only at hz_s hz_A
    obtain ⟨hze, _, hzlen, hzlt, _, hzdeg⟩ := hz_s
    rcases M with _ | ⟨row0, rest⟩
    · simp at hM_len
    simp only [splitMat]
    have hrow0_len : row0.length = m + 1 := hM_row row0 List.mem_cons_self
    have hrest_len : rest.length = m := by simpa using hM_len
    set a := row0.getD 0 z; set r := row0.drop 1
    set s := rest.map fun row => row.getD 0 z; set M' := rest.map fun row => row.drop 1
    have hM_lt0 : ∀ row ∈ row0 :: rest, ∀ e ∈ row, ∀ i ∈ e, i < st0.gates.length := fun row hr e he i hi =>
      lt_of_lt_of_le (hM_lt row hr e he i hi) hze.length_le
    have hM_deg0 : ∀ row ∈ row0 :: rest, ∀ e ∈ row, ∀ i ∈ e, stDeg st0 i ≤ d₀ := fun row hr e he i hi => by
      rw [stDeg_of_stExt hze (hM_lt row hr e he i hi)]; exact hdM row hr e he i hi
    have ha_mem : a ∈ row0 := by dsimp [a]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have ha_len : a.length = ψ.length := hM_el row0 List.mem_cons_self a ha_mem
    have hr_len : r.length = m := by simp [r, hrow0_len]
    have hr_el : ∀ e ∈ r, e.length = ψ.length := fun e he => hM_el row0 List.mem_cons_self e (List.mem_of_mem_drop he)
    have hs_len : ∀ e ∈ s, e.length = ψ.length := fun e he => by
      rcases List.mem_map.1 he with ⟨row, hrow, rfl⟩
      have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
      exact hM_el row (List.mem_cons_of_mem _ hrow) _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    have hM'_len : M'.length = m := by simp [M', hrest_len]
    have hM'_row : ∀ row' ∈ M', row'.length = m := fun row' hr' => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩; simp [hM_row row (List.mem_cons_of_mem _ hrow)]
    have hM'_el : ∀ row' ∈ M', ∀ e ∈ row', e.length = ψ.length := fun row' hr' e he => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      exact hM_el row (List.mem_cons_of_mem _ hrow) e (List.mem_of_mem_drop he)
    have hM'_lt : ∀ row' ∈ M', ∀ e ∈ row', ∀ i ∈ e, i < st0.gates.length := fun row' hr' e he => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      exact hM_lt0 row (List.mem_cons_of_mem _ hrow) e (List.mem_of_mem_drop he)
    have hM'_deg : ∀ row' ∈ M', ∀ e ∈ row', ∀ i ∈ e, stDeg st0 i ≤ d₀ := fun row' hr' e he => by
      rcases List.mem_map.1 hr' with ⟨row, hrow, rfl⟩
      exact hM_deg0 row (List.mem_cons_of_mem _ hrow) e (List.mem_of_mem_drop he)
    have hrec_B : (m + 1) ^ 2 * (d₀ + 3 * ψ.length + m + 6) ≤ B := by
      have h1 : (m + 1) ^ 2 * (d₀ + 3 * ψ.length + m + 6) ≤ (m + 1 + 1) ^ 2 * (d₀ + 3 * ψ.length + (m + 1) + 6) := by
        nlinarith
      omega
    have ih_s := ringEmitBerkowitzCharPoly_struct ψ hψ m M' st0 hM'_len hM'_row hM'_el hM'_lt d₀ hd₀ hM'_deg
    have ih_A := ringEmitBerkowitzCharPoly_allDeg ψ hψ m M' st0 B d₀ hz_A hM'_len hM'_row hM'_el hM'_lt hd₀ hM'_deg hrec_B
    generalize hrec_eq : ringEmitBerkowitzCharPoly ψ m M' st0 = prec; rcases prec with ⟨cSub, st1⟩
    rw [hrec_eq] at ih_s ih_A; dsimp only at ih_s ih_A
    obtain ⟨hst1_ext, _, hcSub_len, hcSub_el, hcSub_lt, _, hcSub_deg⟩ := ih_s
    have h1_cSub : 1 ≤ (m + 1) ^ 2 * (d₀ + 3 * ψ.length + m + 6) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos m)) (by omega)
    have hstep_B : (m + 1) ^ 2 * (d₀ + 3 * ψ.length + m + 6) +
        (r.length + 1) * (d₀ + 3 * ψ.length + r.length + 1) + 3 * ψ.length + r.length + 5 ≤ B := by
      rw [hr_len]
      set A := d₀ + 3 * ψ.length
      have hsq : (m + 1) ^ 2 * (A + m + 6) + (m + 1) * (A + m + 1) + 3 * ψ.length + m + 5 ≤
          (m + 2) ^ 2 * (A + (m + 1) + 6) := by
        have h3 : 3 * ψ.length ≤ A := by dsimp [A]; omega
        nlinarith
      exact hsq.trans (by exact hBound)
    have ha_lt0 := hM_lt0 row0 List.mem_cons_self a ha_mem
    have hr_lt0 : ∀ e ∈ r, ∀ i ∈ e, i < st0.gates.length := fun e he => hM_lt0 row0 List.mem_cons_self e (List.mem_of_mem_drop he)
    have hs_lt0 : ∀ e ∈ s, ∀ i ∈ e, i < st0.gates.length := fun e he => by
      rcases List.mem_map.1 he with ⟨row, hrow, rfl⟩
      have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
      exact hM_lt0 row (List.mem_cons_of_mem _ hrow) _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    have ha_deg0 := hM_deg0 row0 List.mem_cons_self a ha_mem
    have hr_deg0 : ∀ e ∈ r, ∀ i ∈ e, stDeg st0 i ≤ d₀ := fun e he => hM_deg0 row0 List.mem_cons_self e (List.mem_of_mem_drop he)
    have hs_deg0 : ∀ e ∈ s, ∀ i ∈ e, stDeg st0 i ≤ d₀ := fun e he => by
      rcases List.mem_map.1 he with ⟨row, hrow, rfl⟩
      have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
      exact hM_deg0 row (List.mem_cons_of_mem _ hrow) _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    exact ringEmitBerkowitzStep_allDeg ψ hψ a r s M' cSub st1 B d₀ ((m + 1) ^ 2 * (d₀ + 3 * ψ.length + m + 6))
      ih_A hd₀ h1_cSub ha_len hr_el hs_len hM'_el hcSub_el (by simp [s, hr_len, hrest_len])
      (by rw [hM'_len, hr_len]) (fun row' hr' => by rw [hr_len]; exact hM'_row row' hr')
      (by rw [hcSub_len, hr_len])
      (fun i hi => lt_of_lt_of_le (ha_lt0 i hi) hst1_ext.length_le)
      (fun e he i hi => lt_of_lt_of_le (hr_lt0 e he i hi) hst1_ext.length_le)
      (fun e he i hi => lt_of_lt_of_le (hs_lt0 e he i hi) hst1_ext.length_le)
      (fun row' hr' e he i hi => lt_of_lt_of_le (hM'_lt row' hr' e he i hi) hst1_ext.length_le)
      hcSub_lt
      (fun i hi => by rw [stDeg_of_stExt hst1_ext (ha_lt0 i hi)]; exact ha_deg0 i hi)
      (fun e he i hi => by rw [stDeg_of_stExt hst1_ext (hr_lt0 e he i hi)]; exact hr_deg0 e he i hi)
      (fun e he i hi => by rw [stDeg_of_stExt hst1_ext (hs_lt0 e he i hi)]; exact hs_deg0 e he i hi)
      (fun row' hr' e he i hi => by rw [stDeg_of_stExt hst1_ext (hM'_lt row' hr' e he i hi)]; exact hM'_deg row' hr' e he i hi)
      hcSub_deg hstep_B

private theorem ringEmitBerkowitzDet_allDeg {n : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (D : ℕ)
    (M : List (List (List ℕ))) (st : SLPState n) (B d₀ : ℕ)
    (hB : AllDeg st B) (hM_len : M.length = D) (hM_row : ∀ row ∈ M, row.length = D)
    (hM_el : ∀ row ∈ M, ∀ e ∈ row, e.length = ψ.length)
    (hM_lt : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, i < st.gates.length)
    (hd₀ : 1 ≤ d₀) (hdM : ∀ row ∈ M, ∀ e ∈ row, ∀ i ∈ e, stDeg st i ≤ d₀)
    (hBound : (D + 1) ^ 2 * (d₀ + 3 * ψ.length + D + 6) + 2 ≤ B) :
    AllDeg (ringEmitBerkowitzDet ψ D M st).2 B := by
  set rr := ψ.length
  unfold ringEmitBerkowitzDet
  have h1_B : 1 ≤ B := by
    have : 1 ≤ (D + 1) ^ 2 * (d₀ + 3 * rr + D + 6) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (by omega)
    omega
  have hcp_s := ringEmitBerkowitzCharPoly_struct ψ hψ D M st hM_len hM_row hM_el hM_lt d₀ hd₀ hdM
  have hcp_A := ringEmitBerkowitzCharPoly_allDeg ψ hψ D M st B d₀ hB hM_len hM_row hM_el hM_lt hd₀ hdM
    (by dsimp [rr] at *; omega)
  generalize hcp_eq : ringEmitBerkowitzCharPoly ψ D M st = pcp; rcases pcp with ⟨coeffs, st1⟩
  rw [hcp_eq] at hcp_s hcp_A; dsimp only at hcp_s hcp_A
  obtain ⟨_, _, hclen, hcel, hclt, _, hcdeg⟩ := hcp_s
  have hz0_s := ringSLPZero_struct rr st1 2 le_rfl
  have hz0_A := ringSLPZero_allDeg rr st1 B hcp_A h1_B
  generalize hz0_eq : ringSLPZero rr st1 = pz0; rcases pz0 with ⟨z0, st1z⟩
  rw [hz0_eq] at hz0_s hz0_A; dsimp only at hz0_s hz0_A
  obtain ⟨hz0e, _, _, _, _, _⟩ := hz0_s
  have hmem : coeffs.getD D z0 ∈ coeffs := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hz0_eq' : ringSLPZero ψ.length st1 = (z0, st1z) := hz0_eq
  dsimp only
  rw [hz0_eq']; dsimp only
  split_ifs with heven
  · exact hz0_A
  · have hz_s := ringSLPZero_struct rr st1z 2 le_rfl
    have hz_A := ringSLPZero_allDeg rr st1z B hz0_A h1_B
    generalize hz_eq : ringSLPZero rr st1z = pz; rcases pz with ⟨z, st2⟩
    rw [hz_eq] at hz_s hz_A; dsimp only at hz_s hz_A
    obtain ⟨hze, _, hzlen, hzlt, _, hzdeg⟩ := hz_s
    have hst12 : StExt st1 st2 := stExt_trans hz0e hze
    dsimp only
    exact ringSLPSub_allDeg z (coeffs.getD D z0) st2 B 1 ((D + 1) ^ 2 * (d₀ + 3 * rr + D + 6))
      hz_A hzlt (fun i hi => lt_of_lt_of_le (hclt _ hmem i hi) hst12.length_le) hzdeg
      (fun i hi => by rw [stDeg_of_stExt hst12 (hclt _ hmem i hi)]; exact hcdeg _ hmem i hi)
      (by
        have h1 : 1 ≤ (D + 1) ^ 2 * (d₀ + 3 * rr + D + 6) :=
          Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (by omega)
        dsimp [rr] at hBound ⊢; omega)

private theorem ringEmitLinearEntry_allDeg {n : ℕ} (e : List (ℤ × List (ℤ × Fin n)))
    (st : SLPState n) (B maxTerms : ℕ) (hB : AllDeg st B)
    (hterms : ∀ lin ∈ e, lin.2.length ≤ maxTerms) (hBound : 2 + maxTerms ≤ B) :
    AllDeg (ringEmitLinearEntry e st).2 B := by
  unfold ringEmitLinearEntry
  have hfold : ∀ (ls : List (ℤ × List (ℤ × Fin n))) (acc : List ℕ × SLPState n),
      AllDeg acc.2 B → (∀ lin ∈ ls, lin.2.length ≤ maxTerms) →
      AllDeg (ls.foldl (fun (acc : List ℕ × SLPState n) lin =>
        let res := emitLinearEntry lin acc.2; (acc.1 ++ [res.1], res.2)) acc).2 B := by
    intro ls
    induction ls with
    | nil => intro acc hA _; exact hA
    | cons lin ls ih =>
      intro acc hA hls
      have hl := emitLinearEntry_allDeg lin acc.2 B hA
      have hlt : lin.2.length ≤ maxTerms := hls lin List.mem_cons_self
      have hA1 : AllDeg (emitLinearEntry lin acc.2).2 B :=
        allDeg_mono hl (max_le le_rfl (by omega))
      exact ih _ hA1 fun q hq => hls q (List.mem_cons_of_mem _ hq)
  exact hfold e ([], st) hB hterms

/-- Total constant bit-length of all linear entries in a `K_eig`-matrix. -/
def ringEntryConstBits {n : ℕ} (entries : List (List (List (ℤ × List (ℤ × Fin n))))) : ℕ :=
  (entries.map fun row => (row.map fun e =>
    (e.map fun lin => bitLen lin.1 + (lin.2.map fun p => bitLen p.1).sum).sum).sum).sum

/-- Polynomial gate-count, depth, degree, and size bounds for every `F ∈ ringSLPBerkowitzDet ψ D entries`. -/
theorem ringSLPBerkowitzDet_measure_le {n D maxTerms : ℕ}
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (entries : List (List (List (ℤ × List (ℤ × Fin n)))))
    (hD_rows : entries.length = D) (hD_cols : ∀ row ∈ entries, row.length = D)
    (hD_el : ∀ row ∈ entries, ∀ e ∈ row, e.length = ψ.length)
    (hterms : ∀ row ∈ entries, ∀ e ∈ row, ∀ lin ∈ e, lin.2.length ≤ maxTerms) :
    let rr := ψ.length
    let B := maxConstBits ψ
    let G := D ^ 2 * rr + 4 * D ^ 2 * rr * maxTerms + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
    ∀ F ∈ ringSLPBerkowitzDet ψ D entries,
      F.gates.length ≤ G ∧ F.depth ≤ G ∧
      F.deg ≤ (D + 1) ^ 2 * (2 + maxTerms + 3 * rr + D + 6) + 2 ∧
      F.size ≤ G + ringEntryConstBits entries + B * G := by
  intro rr B G
  have hB2 : 2 ≤ B := two_le_maxConstBits ψ
  unfold ringSLPBerkowitzDet
  have hrow_fold : ∀ (rows : List (List (List (ℤ × List (ℤ × Fin n)))))
      (acc : List (List (List ℕ)) × SLPState n),
      (∀ row ∈ acc.1, ∀ e ∈ row, e.length = rr) →
      (∀ row ∈ acc.1, ∀ e ∈ row, ∀ i ∈ e, i < acc.2.gates.length) →
      (∀ row ∈ acc.1, ∀ e ∈ row, ∀ i ∈ e, stDeg acc.2 i ≤ 2 + maxTerms) →
      (∀ row ∈ acc.1, row.length = D) →
      (∀ row ∈ rows, row.length = D) →
      (∀ row ∈ rows, ∀ e ∈ row, e.length = rr) →
      (∀ row ∈ rows, ∀ e ∈ row, ∀ lin ∈ e, lin.2.length ≤ maxTerms) →
      let res := rows.foldl (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
        let rRes := row.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
          let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) ([], rowAcc.2)
        (rowAcc.1 ++ [rRes.1], rRes.2)) acc
      StExt acc.2 res.2 ∧ res.1.length = acc.1.length + rows.length ∧
      (∀ row ∈ res.1, row.length = D) ∧
      (∀ row ∈ res.1, ∀ e ∈ row, e.length = rr) ∧
      (∀ row ∈ res.1, ∀ e ∈ row, ∀ i ∈ e, i < res.2.gates.length) ∧
      (∀ row ∈ res.1, ∀ e ∈ row, ∀ i ∈ e, stDeg res.2 i ≤ 2 + maxTerms) ∧
      res.2.gates.length ≤ acc.2.gates.length + rows.length * (D * (rr + 4 * rr * maxTerms)) ∧
      (res.2.gates.map SLPGate.constBits).sum ≤
        (acc.2.gates.map SLPGate.constBits).sum + ringEntryConstBits rows +
          2 * (res.2.gates.length - acc.2.gates.length) := by
    intro rows
    induction rows with
    | nil =>
      intro acc h1 h2 h3 h4 _ _ _
      exact ⟨stExt_refl _, by simp, h4, h1, h2, h3, by simp, by simp [ringEntryConstBits]⟩
    | cons row rows ih =>
      intro acc hacc_el hacc_lt hacc_deg hacc_row hrows_row hrows_el hrows_t
      simp only [List.foldl_cons]
      have hcol_fold : ∀ (cols : List (List (ℤ × List (ℤ × Fin n))))
          (cAcc : List (List ℕ) × SLPState n),
          (∀ e ∈ cAcc.1, e.length = rr) →
          (∀ e ∈ cAcc.1, ∀ i ∈ e, i < cAcc.2.gates.length) →
          (∀ e ∈ cAcc.1, ∀ i ∈ e, stDeg cAcc.2 i ≤ 2 + maxTerms) →
          (∀ e ∈ cols, e.length = rr) →
          (∀ e ∈ cols, ∀ lin ∈ e, lin.2.length ≤ maxTerms) →
          let res := cols.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
            let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) cAcc
          StExt cAcc.2 res.2 ∧ res.1.length = cAcc.1.length + cols.length ∧
          (∀ e ∈ res.1, e.length = rr) ∧ (∀ e ∈ res.1, ∀ i ∈ e, i < res.2.gates.length) ∧
          (∀ e ∈ res.1, ∀ i ∈ e, stDeg res.2 i ≤ 2 + maxTerms) ∧
          res.2.gates.length ≤ cAcc.2.gates.length + cols.length * (rr + 4 * rr * maxTerms) ∧
          (res.2.gates.map SLPGate.constBits).sum ≤
            (cAcc.2.gates.map SLPGate.constBits).sum +
              (cols.map fun e => (e.map fun lin => bitLen lin.1 + (lin.2.map fun p => bitLen p.1).sum).sum).sum +
              2 * (res.2.gates.length - cAcc.2.gates.length) := by
        intro cols
        induction cols with
        | nil =>
          intro cAcc h1 h2 h3 _ _
          exact ⟨stExt_refl _, by simp, h1, h2, h3, by simp, by simp⟩
        | cons e cols ihc =>
          intro cAcc hc_el hc_lt hc_deg hcols_el hcols_t
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have he_r := hcols_el e List.mem_cons_self
          have he_t := hcols_t e List.mem_cons_self
          have hes := ringEmitLinearEntry_struct rr e cAcc.2 he_r
          generalize hes_eq : ringEmitLinearEntry e cAcc.2 = pres; rcases pres with ⟨eIdxs, s1⟩; dsimp only
          rw [hes_eq] at hes; dsimp only at hes
          obtain ⟨he_ext, he_len, he_lt, he_gates, he_deg, he_bits⟩ := hes
          have hsum_t : (e.map fun lin => lin.2.length).sum ≤ rr * maxTerms := by
            have hle : ∀ x ∈ e.map fun lin => lin.2.length, x ≤ maxTerms := by
              intro x hx; rcases List.mem_map.1 hx with ⟨lin, hlin, rfl⟩; exact he_t lin hlin
            have h1 := List.sum_le_length_nsmul (e.map fun lin => lin.2.length) maxTerms hle
            rw [List.length_map, he_r, smul_eq_mul] at h1
            exact h1
          have hfold_t : (e.map fun lin => lin.2.length).foldr max 0 ≤ maxTerms := by
            have hle : ∀ x ∈ e.map fun lin => lin.2.length, x ≤ maxTerms := by
              intro x hx; rcases List.mem_map.1 hx with ⟨lin, hlin, rfl⟩; exact he_t lin hlin
            have : ∀ l : List ℕ, (∀ x ∈ l, x ≤ maxTerms) → l.foldr max 0 ≤ maxTerms := by
              intro l hl; induction l with | nil => simp | cons a l ih =>
                exact max_le (hl a List.mem_cons_self) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
            exact this _ hle
          have hc1_el : ∀ e' ∈ cAcc.1 ++ [eIdxs], e'.length = rr := fun e' he' => by
            rcases List.mem_append.1 he' with he' | he'
            · exact hc_el e' he'
            · rw [List.mem_singleton.1 he']; exact he_len
          have hc1_lt : ∀ e' ∈ cAcc.1 ++ [eIdxs], ∀ i ∈ e', i < s1.gates.length := fun e' he' i hi => by
            rcases List.mem_append.1 he' with he' | he'
            · exact lt_of_lt_of_le (hc_lt e' he' i hi) he_ext.length_le
            · rw [List.mem_singleton.1 he'] at hi; exact he_lt i hi
          have hc1_deg : ∀ e' ∈ cAcc.1 ++ [eIdxs], ∀ i ∈ e', stDeg s1 i ≤ 2 + maxTerms := fun e' he' i hi => by
            rcases List.mem_append.1 he' with he' | he'
            · rw [stDeg_of_stExt he_ext (hc_lt e' he' i hi)]; exact hc_deg e' he' i hi
            · rw [List.mem_singleton.1 he'] at hi; exact (he_deg i hi).trans (by omega)
          have ihc_res := ihc (cAcc.1 ++ [eIdxs], s1) hc1_el hc1_lt hc1_deg
            (fun e' he' => hcols_el e' (List.mem_cons_of_mem _ he'))
            (fun e' he' => hcols_t e' (List.mem_cons_of_mem _ he'))
          dsimp only at ihc_res
          refine ⟨stExt_trans he_ext ihc_res.1, ?_, ihc_res.2.2.1, ihc_res.2.2.2.1, ihc_res.2.2.2.2.1, ?_, ?_⟩
          · rw [ihc_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
          · have hs1_le : s1.gates.length ≤ cAcc.2.gates.length + (rr + 4 * rr * maxTerms) := by
              have : 4 * (e.map fun lin => lin.2.length).sum ≤ 4 * (rr * maxTerms) :=
                Nat.mul_le_mul_left 4 hsum_t
              linarith
            have h2 := ihc_res.2.2.2.2.2.1
            simp only [List.length_cons]
            nlinarith
          · have hl1 := he_ext.length_le
            have hl2 := ihc_res.1.length_le
            set cFold := cols.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
              let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2))
              (cAcc.1 ++ [eIdxs], s1)
            have hsub : cFold.2.gates.length - cAcc.2.gates.length =
                (cFold.2.gates.length - s1.gates.length) +
                  (s1.gates.length - cAcc.2.gates.length) := by
              dsimp only [cFold] at hl2 ⊢; omega
            have h2 := ihc_res.2.2.2.2.2.2
            dsimp only [cFold] at hsub
            omega
      have hcr := hcol_fold row ([], acc.2) (by simp) (by simp) (by simp)
        (hrows_el row List.mem_cons_self) (hrows_t row List.mem_cons_self)
      generalize hcr_eq : row.foldl _ ([], acc.2) = pcr; rcases pcr with ⟨rIdxs, s1⟩; dsimp only
      rw [hcr_eq] at hcr; dsimp only at hcr
      obtain ⟨hcr_ext, hcr_len, hcr_el, hcr_lt, hcr_deg, hcr_gates, hcr_bits⟩ := hcr
      have hacc1_el : ∀ row' ∈ acc.1 ++ [rIdxs], ∀ e ∈ row', e.length = rr := fun row' hr' => by
        rcases List.mem_append.1 hr' with hr' | hr'
        · exact hacc_el row' hr'
        · rw [List.mem_singleton.1 hr']; exact hcr_el
      have hacc1_lt : ∀ row' ∈ acc.1 ++ [rIdxs], ∀ e ∈ row', ∀ i ∈ e, i < s1.gates.length := fun row' hr' e he i hi => by
        rcases List.mem_append.1 hr' with hr' | hr'
        · exact lt_of_lt_of_le (hacc_lt row' hr' e he i hi) hcr_ext.length_le
        · rw [List.mem_singleton.1 hr'] at he; exact hcr_lt e he i hi
      have hacc1_deg : ∀ row' ∈ acc.1 ++ [rIdxs], ∀ e ∈ row', ∀ i ∈ e, stDeg s1 i ≤ 2 + maxTerms :=
        fun row' hr' e he i hi => by
          rcases List.mem_append.1 hr' with hr' | hr'
          · rw [stDeg_of_stExt hcr_ext (hacc_lt row' hr' e he i hi)]; exact hacc_deg row' hr' e he i hi
          · rw [List.mem_singleton.1 hr'] at he; exact hcr_deg e he i hi
      have hacc1_row : ∀ row' ∈ acc.1 ++ [rIdxs], row'.length = D := fun row' hr' => by
        rcases List.mem_append.1 hr' with hr' | hr'
        · exact hacc_row row' hr'
        · rw [List.mem_singleton.1 hr', hcr_len, hrows_row row List.mem_cons_self]; simp
      have ih_res := ih (acc.1 ++ [rIdxs], s1) hacc1_el hacc1_lt hacc1_deg hacc1_row
        (fun row' hr' => hrows_row row' (List.mem_cons_of_mem _ hr'))
        (fun row' hr' => hrows_el row' (List.mem_cons_of_mem _ hr'))
        (fun row' hr' => hrows_t row' (List.mem_cons_of_mem _ hr'))
      dsimp only at ih_res
      refine ⟨stExt_trans hcr_ext ih_res.1, ?_, ih_res.2.2.1, ih_res.2.2.2.1, ih_res.2.2.2.2.1,
        ih_res.2.2.2.2.2.1, ?_, ?_⟩
      · rw [ih_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have hs1_le : s1.gates.length ≤ acc.2.gates.length + D * (rr + 4 * rr * maxTerms) := by
          rw [hrows_row row List.mem_cons_self] at hcr_gates; exact hcr_gates
        have h2 := ih_res.2.2.2.2.2.2.1
        simp only [List.length_cons]; nlinarith
      · have hl1 := hcr_ext.length_le
        have hl2 := ih_res.1.length_le
        set rFold := rows.foldl (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
          let rRes := row.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
            let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) ([], rowAcc.2)
          (rowAcc.1 ++ [rRes.1], rRes.2)) (acc.1 ++ [rIdxs], s1)
        have hsub : rFold.2.gates.length - acc.2.gates.length =
            (rFold.2.gates.length - s1.gates.length) +
              (s1.gates.length - acc.2.gates.length) := by
          dsimp only [rFold] at hl2 ⊢; omega
        have h2 := ih_res.2.2.2.2.2.2.2
        simp only [ringEntryConstBits, List.map_cons, List.sum_cons] at h2 ⊢
        dsimp only [rFold] at hsub
        omega
  have hmat := hrow_fold entries ([], (⟨[]⟩ : SLPState n)) (by simp) (by simp) (by simp) (by simp)
    hD_cols hD_el hterms
  generalize hmat_eq : entries.foldl (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
    let rRes := row.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
      let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) ([], rowAcc.2)
    (rowAcc.1 ++ [rRes.1], rRes.2)) ([], (⟨[]⟩ : SLPState n)) = pmat
  rcases pmat with ⟨matIdxs, st1⟩; dsimp only
  rw [hmat_eq] at hmat; dsimp only at hmat
  obtain ⟨_, hmat_len, hmat_row, hmat_el, hmat_lt, hmat_deg, hmat_gates, hmat_bits⟩ := hmat
  have hmat_len' : matIdxs.length = D := by simpa [hD_rows] using hmat_len
  have hdet_s := ringEmitBerkowitzDet_struct ψ hψ D matIdxs st1 hmat_len' hmat_row hmat_el hmat_lt
    (2 + maxTerms) (by omega) hmat_deg
  generalize hdet_eq : ringEmitBerkowitzDet ψ D matIdxs st1 = pdet; rcases pdet with ⟨detIdxs, st2⟩; dsimp only
  rw [hdet_eq] at hdet_s; dsimp only at hdet_s
  obtain ⟨hdet_ext, hdet_rb, hdet_len, hdet_lt, hdet_gates, hdet_deg⟩ := hdet_s
  have hzc := emitConst_struct 0 st2
  have hz_rb := ringBitsExt_emitZero hB2 st2
  generalize hz_eq : emitConst 0 st2 = pz; rcases pz with ⟨z, st3⟩; dsimp only
  rw [hz_eq] at hzc hz_rb; dsimp only at hzc hz_rb
  obtain ⟨hze, hzlt, hzlen, hzdeg⟩ := hzc
  intro F hF
  rcases List.mem_map.1 hF with ⟨idx, hidx, rfl⟩
  have hadd_s := emitAdd_struct idx z st3
  have hadd_rb := ringBitsExt_emitAdd B idx z st3
  generalize hadd_eq : emitAdd idx z st3 = padd; rcases padd with ⟨resIdx, st4⟩; dsimp only
  rw [hadd_eq] at hadd_s hadd_rb; dsimp only at hadd_s hadd_rb
  obtain ⟨hadde, _, haddlen, hadddeg⟩ := hadd_s
  have hst1_g : st1.gates.length ≤ D ^ 2 * rr + 4 * D ^ 2 * rr * maxTerms := by
    simp only [hD_rows, List.length_nil, zero_add] at hmat_gates
    calc st1.gates.length ≤ D * (D * (rr + 4 * rr * maxTerms)) := hmat_gates
      _ = D ^ 2 * rr + 4 * D ^ 2 * rr * maxTerms := by ring
  have hst4_len : st4.gates.length ≤ G := by
    dsimp [G, rr] at hdet_gates hst1_g ⊢; omega
  have hdeg_all : AllDeg st4 ((D + 1) ^ 2 * (2 + maxTerms + 3 * rr + D + 6) + 2) := by
    set Bdeg := (D + 1) ^ 2 * (2 + maxTerms + 3 * rr + D + 6) + 2
    have h2m_le : 2 + maxTerms ≤ Bdeg := by
      have h1 : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow 2 (D + 1) (by omega)
      have h2 : 2 + maxTerms ≤ (D + 1) ^ 2 * (2 + maxTerms + 3 * rr + D + 6) := by nlinarith
      dsimp [Bdeg]; omega
    have hmat_A : ∀ (rows : List (List (List (ℤ × List (ℤ × Fin n)))))
        (acc : List (List (List ℕ)) × SLPState n),
        AllDeg acc.2 Bdeg →
        (∀ row ∈ rows, ∀ e ∈ row, ∀ lin ∈ e, lin.2.length ≤ maxTerms) →
        AllDeg (rows.foldl (fun (rowAcc : List (List (List ℕ)) × SLPState n) row =>
          let rRes := row.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
            let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) ([], rowAcc.2)
          (rowAcc.1 ++ [rRes.1], rRes.2)) acc).2 Bdeg := by
      intro rows
      induction rows with
      | nil => intro acc hA _; exact hA
      | cons row rows ih =>
        intro acc hA hrows_t
        have hcol_A : ∀ (cols : List (List (ℤ × List (ℤ × Fin n))))
            (cAcc : List (List ℕ) × SLPState n),
            AllDeg cAcc.2 Bdeg →
            (∀ e ∈ cols, ∀ lin ∈ e, lin.2.length ≤ maxTerms) →
            AllDeg (cols.foldl (fun (colAcc : List (List ℕ) × SLPState n) e =>
              let r1 := ringEmitLinearEntry e colAcc.2; (colAcc.1 ++ [r1.1], r1.2)) cAcc).2 Bdeg := by
          intro cols
          induction cols with
          | nil => intro cAcc hA _; exact hA
          | cons e cols ihc =>
            intro cAcc hA hcols_t
            exact ihc _ (ringEmitLinearEntry_allDeg e cAcc.2 Bdeg maxTerms hA
              (hcols_t e List.mem_cons_self) h2m_le)
              fun e' he' => hcols_t e' (List.mem_cons_of_mem _ he')
        exact ih _ (hcol_A row ([], acc.2) hA (hrows_t row List.mem_cons_self))
          fun r' hr' => hrows_t r' (List.mem_cons_of_mem _ hr')
    have hdeg1 : AllDeg st1 Bdeg := by
      have h0 : AllDeg (⟨[]⟩ : SLPState n) Bdeg := fun i hi => by simp at hi
      have h := hmat_A entries ([], (⟨[]⟩ : SLPState n)) h0 hterms
      rw [hmat_eq] at h; exact h
    have hdeg2 : AllDeg st2 Bdeg := by
      have h := ringEmitBerkowitzDet_allDeg ψ hψ D matIdxs st1 Bdeg (2 + maxTerms) hdeg1
        hmat_len' hmat_row hmat_el hmat_lt (by omega) hmat_deg (by dsimp [Bdeg, rr]; omega)
      rw [hdet_eq] at h; exact h
    have hdeg3 : AllDeg st3 Bdeg := by
      have h := allDeg_emitConst 0 st2 Bdeg hdeg2
      rw [hz_eq] at h
      exact allDeg_mono h (max_le le_rfl (by omega))
    have hidx_deg : stDeg st3 idx ≤ (D + 1) ^ 2 * (2 + maxTerms + 3 * rr + D + 6) + 1 := by
      rw [stDeg_of_stExt hze (hdet_lt idx hidx)]
      exact hdet_deg idx hidx
    have hdeg4 : AllDeg st4 Bdeg := by
      have h := allDeg_emitAdd' idx z st3 Bdeg hdeg3
        (by dsimp [Bdeg]; omega) (by rw [hzdeg]; dsimp [Bdeg]; omega)
      rw [hadd_eq] at h; exact h
    exact hdeg4
  refine ⟨hst4_len, (depth_le_length _).trans hst4_len, slp_deg_le_of_allDeg st4 _ hdeg_all, ?_⟩
  have hrb_tot : RingBitsExt B st1 st4 :=
    ringBitsExt_trans hdet_rb (ringBitsExt_trans hz_rb hadd_rb)
  have hst1_bits : (st1.gates.map SLPGate.constBits).sum ≤
      ringEntryConstBits entries + 2 * st1.gates.length := by
    simpa using hmat_bits
  have hst4_bits : (st4.gates.map SLPGate.constBits).sum ≤
      ringEntryConstBits entries + B * G := by
    have hb1 := hrb_tot.2
    have hl1 := hrb_tot.1
    have h2B : 2 * st1.gates.length ≤ B * st1.gates.length := Nat.mul_le_mul_right _ hB2
    have hmul : B * (st4.gates.length - st1.gates.length) + B * st1.gates.length = B * st4.gates.length := by
      rw [← Nat.mul_add]; congr 1; omega
    have hBG : B * st4.gates.length ≤ B * G := Nat.mul_le_mul_left B hst4_len
    omega
  unfold SLP.size
  dsimp only
  omega

/-- Polynomial cost bound for `ringSLPBerkowitzDetP` under `Level0Spec O`. -/
theorem ringSLPBerkowitzDetP_cost {O : GOracle} {K₀ : ℕ}
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    {n : ℕ} (ψ : List ℤ) (D : ℕ)
    (entries : List (List (List (ℤ × List (ℤ × Fin n))))) :
    let totalTerms := (entries.map fun row =>
      (row.map fun e => (e.map fun lin => lin.2.length + 1).sum).sum).sum
    (ringSLPBerkowitzDetP ψ D entries).cost O ≤
      ((D + 1) ^ 4 * (ψ.length + 1) ^ 2 + totalTerms + 1) * (K₀ * 3 ^ K₀) := by
  unfold ringSLPBerkowitzDetP
  rw [Prog.cost_bind, Prog.cost_pure', add_zero]
  exact cost_stepsP hK₀ _

end RingSLPProofs
