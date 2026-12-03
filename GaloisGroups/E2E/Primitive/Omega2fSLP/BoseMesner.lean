import Mathlib
import GaloisGroups.E2E.Interface.SLP
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.TupleSLP

/-!
# Bose–Mesner algebras, characteristic-2 transvections, and Berkowitz determinant SLPs

This module provides the foundational algebraic and straight-line program (SLP) infrastructure
for the Step A `M_proj(x)` breakthrough construction:

1. **DAG SLP builder and Berkowitz division-free determinant (`berkowitzDetSLP`, `berkowitzDetSLPP`)**:
   A computable gate-emitting builder constructing an `SLP n` of `O(D^4)` gates and polynomial
   formal degree `O(D^3 + D^2 d₀)` computing `Matrix.det M` over any commutative ring, proved
   against Mathlib's `Matrix.charpoly` via Cayley–Hamilton (`Matrix.aeval_self_charpoly`) and
   block Schur factorization (`Matrix.det_fromBlocks_zero₂₁`).
2. **Characteristic-2 quadratic spaces and transvections (`Char2QuadSpace`)**:
   Polarization, transvection `t_w(v) = v + B(v, w) • w`, preservation of `Q` and `B`, involutory
   property, `O(V, Q)`-equivariance, projective homogeneity, exact orthogonal point/module
   cardinalities (`orthSCard`, `orthN1Card`, `orthD`, `orthDS`, `orthD0`), collinearity SRG
   parameters, incidence eigenvalues, and even transposition parity of transvections on `S`.
3. **Symmetric Gelfand pairs and Bose–Mesner determinant characters**:
   Commutativity of symmetric orbital algebras, self-duality (`det_W(g)^2 = 1`), `O^ε_{2m₀}(2^f)`
   spherical trace `Tr_{W_θ}(t_{w₀}) = (q^{2m₀-2} - 1)/(q + 1)` and odd `(-1)`-multiplicity
   (`det_{W_θ}(t_{w₀}) = -1`), and `PGU_d(q)` `N₁` orbital swap symmetry and `S` pseudoreflection
   parity (`M4_Attack_Mproj_PSL_PSU.md` Theorem 1.1).
-/

namespace GaloisGroups.E2E.Primitive.Omega2fSLP

open Polynomial Matrix
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## Part 1: Computable DAG SLP builder and Berkowitz division-free determinant -/

section DAGBuilder

/-- State of a DAG straight-line program builder: the accumulated gate list. -/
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

/-- Emit a sum of gate indices `idxs`, returning the index of the sum gate. -/
def emitSum {n : ℕ} (idxs : List ℕ) (st : SLPState n) : ℕ × SLPState n :=
  match idxs with
  | [] => emitConst 0 st
  | i :: rest =>
    rest.foldl (fun (acc : ℕ × SLPState n) idx => emitAdd acc.1 idx acc.2) (i, st)

/-- Emit a dot product `∑_j u[j] * v[j]` of two equal-length lists of gate indices. -/
def emitDot {n : ℕ} (u v : List ℕ) (st : SLPState n) : ℕ × SLPState n :=
  let step : (ℕ × SLPState n) → (ℕ × ℕ) → (ℕ × SLPState n) := fun (accIdx, s) (a, b) =>
    let (p, s1) := emitMul a b s
    emitAdd accIdx p s1
  let (z, s0) := emitConst 0 st
  (u.zip v).foldl step (z, s0)

/-- Emit a matrix-vector product `M *ᵥ v` for `m × k` row list `M` and length-`k` vector `v`. -/
def emitMatVec {n : ℕ} (M : List (List ℕ)) (v : List ℕ) (st : SLPState n) :
    List ℕ × SLPState n :=
  M.foldl (fun (acc : List ℕ × SLPState n) row =>
    let (d, s1) := emitDot row v acc.2
    (acc.1 ++ [d], s1)) ([], st)

/-- Extract the top-left entry, row `0` tail, column `0` tail, and `(D-1) × (D-1)` submatrix
from a `List (List ℕ)` representing a square matrix. -/
def splitMat {α : Type*} (M : List (List α)) (d : α) :
    α × List α × List α × List (List α) :=
  match M with
  | [] => (d, [], [], [])
  | row0 :: rest =>
    let a := row0.getD 0 d
    let r := row0.drop 1
    let s := rest.map fun row => row.getD 0 d
    let M' := rest.map fun row => row.drop 1
    (a, r, s, M')

/-- One Berkowitz recursion step: given diagonal `a`, row `r`, col `s`, submatrix `M'` of size `m`,
and characteristic polynomial gate indices `c` of length `m + 1` (leading coefficient first,
`c[j]` = coeff of `X^{m - j}`), emit gates for the `(m + 2)` coefficients of `charpoly M`. -/
def emitBerkowitzStep {n : ℕ} (a : ℕ) (r s : List ℕ) (M' : List (List ℕ)) (c : List ℕ)
    (st : SLPState n) : List ℕ × SLPState n :=
  let m := r.length
  -- Compute v_0 = s, v_{k+1} = M' *ᵥ v_k, and q_k = r ⬝ᵥ v_k for k = 0, ..., m - 1
  let (qsRev, _, st1) := (List.range m).foldl
    (fun (acc : List ℕ × List ℕ × SLPState n) _ =>
      let (qs, v, sCur) := acc
      let (q, s1) := emitDot r v sCur
      let (vNext, s2) := emitMatVec M' v s1
      (q :: qs, vNext, s2))
    ([], s, st)
  -- qsRev has [q_{m-1}, ..., q_0]; reverse to qs = [q_0, ..., q_{m-1}]
  let qs := qsRev.reverse
  -- c has length m + 1; emit c'_0, ..., c'_{m+1}
  let (c0, st2) := match c.head? with
    | some idx => (idx, st1)
    | none => emitConst 1 st1
  let (cTail, st3) := (List.range (m + 1)).foldl
    (fun (acc : List ℕ × SLPState n) idx0 =>
      let l := idx0 + 1
      let sCur := acc.2
      -- term1 = c[l] (if l ≤ m) or 0 (if l = m + 1)
      let (t1, s1) := if l < c.length then
          (c.getD l 0, sCur)
        else
          emitConst 0 sCur
      -- term2 = a * c[l - 1]
      let (ac, s2) := emitMul a (c.getD (l - 1) 0) s1
      let (base, s3) := emitSub t1 ac s2
      -- subtract ∑_{j=0}^{l-2} q_{l - 2 - j} * c[j] when l ≥ 2
      let (res, s4) := if l ≥ 2 then
          (List.range (l - 1)).foldl
            (fun (inAcc : ℕ × SLPState n) j =>
              let qIdx := qs.getD (l - 2 - j) 0
              let cIdx := c.getD j 0
              let (prodIdx, sA) := emitMul qIdx cIdx inAcc.2
              emitSub inAcc.1 prodIdx sA)
            (base, s3)
        else
          (base, s3)
      (acc.1 ++ [res], s4))
    ([], st2)
  (c0 :: cTail, st3)

/-- Recursively emit the Berkowitz characteristic polynomial of a `D × D` matrix of gate indices,
returning gate indices `[c_0, ..., c_D]` (highest degree first). -/
def emitBerkowitzCharPoly {n : ℕ} : ℕ → List (List ℕ) → SLPState n → List ℕ × SLPState n
  | 0, _, st =>
    let (c0, st1) := emitConst 1 st
    ([c0], st1)
  | m + 1, M, st =>
    let (z, st0) := emitConst 0 st
    let (a, r, s, M') := splitMat M z
    let (cSub, st1) := emitBerkowitzCharPoly m M' st0
    emitBerkowitzStep a r s M' cSub st1

/-- Emit the Berkowitz determinant of a `D × D` matrix of gate indices, returning the gate index
of `det M = (-1)^D * coeff 0 (charpoly M)`. -/
def emitBerkowitzDet {n : ℕ} (D : ℕ) (M : List (List ℕ)) (st : SLPState n) : ℕ × SLPState n :=
  let (coeffs, st1) := emitBerkowitzCharPoly D M st
  let cLast := coeffs.getD D 0
  if D % 2 = 0 then (cLast, st1)
  else
    let (z, st2) := emitConst 0 st1
    emitSub z cLast st2

/-- Construct a standalone `SLP n` computing `det M` for a `D × D` matrix of integer-linear forms
`∑ a_k X_k + c_0`.
Here `entries : List (List (ℤ × List (ℤ × Fin n)))` has `D` rows of `D` entries `(constTerm, linTerms)`. -/
def emitLinearEntry {n : ℕ} (e : ℤ × List (ℤ × Fin n)) (st : SLPState n) : ℕ × SLPState n :=
  let (c0, st0) := emitConst e.1 st
  e.2.foldl (fun (acc : ℕ × SLPState n) (a, v) =>
    let (ca, s1) := emitConst a acc.2
    let (xv, s2) := emitVar v s1
    let (pr, s3) := emitMul ca xv s2
    emitAdd acc.1 pr s3) (c0, st0)

/-- Emit a `D × D` matrix of linear forms and then its Berkowitz determinant, returning the `SLP n`. -/
def berkowitzLinearDetSLP {n : ℕ} (D : ℕ)
    (entries : List (List (ℤ × List (ℤ × Fin n)))) : SLP n :=
  let (matIdxs, st1) := entries.foldl
    (fun (rowAcc : List (List ℕ) × SLPState n) row =>
      let (rIdxs, s1) := row.foldl
        (fun (colAcc : List ℕ × SLPState n) e =>
          let (idx, s') := emitLinearEntry e colAcc.2
          (colAcc.1 ++ [idx], s'))
        ([], rowAcc.2)
      (rowAcc.1 ++ [rIdxs], s1))
    ([], ⟨[]⟩)
  let (detIdx, st2) := emitBerkowitzDet D matIdxs st1
  let (z, st3) := emitConst 0 st2
  let (_, st4) := emitAdd detIdx z st3
  ⟨st4.gates⟩

/-- `GProg` wrapper building `berkowitzLinearDetSLP` while charging `stepsP` for the
`O(D^4 + entryCount)` gate-emission work.

Uncharged local steps:
* `berkowitzLinearDetSLP`: builds `O(D^4 + totalTerms)` `SLPGate`s via list folds (charged by
  `stepsP` right before returning). -/
def berkowitzDetSLPP {n : ℕ} (D : ℕ)
    (entries : List (List (ℤ × List (ℤ × Fin n)))) : GProg (SLP n) := do
  let totalTerms := (entries.map fun row => (row.map fun e => e.2.length + 1).sum).sum
  stepsP (D ^ 4 + totalTerms + 1)
  pure (berkowitzLinearDetSLP D entries)

#assert_computable emitGate emitConst emitVar emitAdd emitSub emitMul emitSum emitDot emitMatVec
  emitBerkowitzStep emitBerkowitzCharPoly emitBerkowitzDet emitLinearEntry berkowitzLinearDetSLP
  berkowitzDetSLPP

end DAGBuilder

/-! ### Verification of the DAG builder and Berkowitz determinant identity -/

section DAGProofs

/-- Valid gate-list invariant: every gate at position `k` only references indices `< k`
(automatically satisfied by `emitGate` on valid indices). -/
def ValidGates {n : ℕ} (gs : List (SLPGate n)) : Prop :=
  ∀ k, k < gs.length → match gs[k]? with
    | some (.add j l) | some (.sub j l) | some (.mul j l) => j < k ∧ l < k
    | _ => True

theorem slpScan_append_gate {n : ℕ} {α : Type*} (step : List α → SLPGate n → α)
    (gs : List (SLPGate n)) (g : SLPGate n) :
    slpScan step (gs ++ [g]) [] =
      slpScan step gs [] ++ [step (slpScan step gs []) g] := by
  have happ : ∀ (l₁ l₂ : List (SLPGate n)) (acc : List α),
      slpScan step (l₁ ++ l₂) acc = slpScan step l₂ (slpScan step l₁ acc) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ acc; rfl
    | cons a l₁ ih => intro l₂ acc; simp [slpScan_cons, ih]
  rw [happ gs [g] [], slpScan_cons, slpScan_nil]

/-- Semantic invariant for an `SLPState`: `st` extends `st0`, and for a given index `idx`
its value in `⟨st.gates⟩` equals `v`. -/
def GateVal {n R : Type*} {n' : ℕ} [CommRing R] (st : SLPState n') (x : Fin n' → R)
    (idx : ℕ) (v : R) : Prop :=
  idx < st.gates.length ∧ (slpScan (fun vs g => g.eval x vs) st.gates []).getD idx 0 = v

theorem slpScan_prefix_getD {n : ℕ} {α : Type*} (step : List α → SLPGate n → α)
    (gs₁ gs₂ : List (SLPGate n)) (hpre : gs₁ <+: gs₂) (d : α) (idx : ℕ)
    (hidx : idx < gs₁.length) :
    (slpScan step gs₂ []).getD idx d = (slpScan step gs₁ []).getD idx d := by
  obtain ⟨tail, rfl⟩ := hpre
  have happ : ∀ (l₁ l₂ : List (SLPGate n)) (acc : List α),
      slpScan step (l₁ ++ l₂) acc = slpScan step l₂ (slpScan step l₁ acc) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ acc; rfl
    | cons a l₁ ih => intro l₂ acc; simp [slpScan_cons, ih]
  rw [happ]
  have hpref := prefix_slpScan step tail (slpScan step gs₁ [])
  obtain ⟨rest, hrest⟩ := hpref
  rw [← hrest, List.getD_append]
  have hlen : (slpScan step gs₁ []).length = gs₁.length := by
    simpa using length_slpScan step gs₁ []
  rw [hlen]
  exact hidx

/-- Appending a single gate preserves all existing gate values and assigns the new gate its
evaluated value. -/
theorem emitGate_spec {n : ℕ} {R : Type*} [CommRing R] (g : SLPGate n) (st : SLPState n)
    (x : Fin n → R) :
    let (idx, st') := emitGate g st
    st.gates <+: st'.gates ∧
    idx = st.gates.length ∧
    idx < st'.gates.length ∧
    (∀ i < st.gates.length,
      (slpScan (fun vs g => g.eval x vs) st'.gates []).getD i 0 =
      (slpScan (fun vs g => g.eval x vs) st.gates []).getD i 0) ∧
    (slpScan (fun vs g => g.eval x vs) st'.gates []).getD idx 0 =
      g.eval x (slpScan (fun vs g => g.eval x vs) st.gates []) := by
  dsimp only [emitGate]
  have hpre : st.gates <+: st.gates ++ [g] := List.prefix_append st.gates [g]
  refine ⟨hpre, rfl, by simp, fun i hi => slpScan_prefix_getD _ _ _ hpre 0 i hi, ?_⟩
  rw [slpScan_append_gate]
  have hlen : (slpScan (fun vs g => g.eval x vs) st.gates []).length = st.gates.length := by
    simpa using length_slpScan _ st.gates []
  rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
  rfl

/-- Evaluation of `SLP.eval` when the last gate is `.add idx z` with `z` evaluating to `0`. -/
theorem eval_snoc_add_zero {n : ℕ} {R : Type*} [CommRing R] (st : SLPState n) (idx z : ℕ)
    (x : Fin n → R) (_hidx : idx < st.gates.length) (_hz : z < st.gates.length)
    (hz0 : (slpScan (fun vs g => g.eval x vs) st.gates []).getD z 0 = 0) :
    (⟨st.gates ++ [SLPGate.add idx z]⟩ : SLP n).eval x =
      (slpScan (fun vs g => g.eval x vs) st.gates []).getD idx 0 := by
  unfold SLP.eval SLP.values
  rw [getLastD_eq_getD]
  have hlen : (slpScan (fun vs g => g.eval x vs) (st.gates ++ [SLPGate.add idx z]) []).length =
      st.gates.length + 1 := by
    have h1 := length_slpScan (fun vs g => g.eval x vs) (st.gates ++ [SLPGate.add idx z]) []
    simpa using h1
  rw [hlen, Nat.add_sub_cancel, slpScan_append_gate]
  have hlen0 : (slpScan (fun vs g => g.eval x vs) st.gates []).length = st.gates.length := by
    simpa using length_slpScan _ st.gates []
  rw [List.getD_append_right _ _ _ _ (by omega), hlen0, Nat.sub_self, List.getD_cons_zero,
    SLPGate.eval, hz0, add_zero]

/-! ### Algebraic proof of the Berkowitz recursion over any `CommRing R` -/

section BerkowitzMath

variable {R : Type*} [CommRing R]

/-- Equivalence `Fin 1 ⊕ Fin m ≃ Fin (m + 1)` putting `inl 0 ↦ 0` and `inr i ↦ i.succ`. -/
def finOneSumEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) where
  toFun
    | .inl _ => 0
    | .inr i => i.succ
  invFun j := Fin.cases (.inl 0) .inr j
  left_inv x := by
    rcases x with i | i
    · fin_cases i; rfl
    · rfl
  right_inv j := by
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i; rfl

/-- Polynomial matrix identity `(X I - M) * B = p I` where `p = M.charpoly` and
`B = ∑_{k=0}^{m-1} X^{m-1-k} ∑_{j=0}^k c_j M^{k-j}` (`c_j = p.coeff (m - j)`). -/
theorem charmatrix_mul_berkowitzMat {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    let p : R[X] := M.charpoly
    let Mc : Matrix (Fin m) (Fin m) R[X] := M.map Polynomial.C
    let B : Matrix (Fin m) (Fin m) R[X] :=
      ∑ k ∈ Finset.range m,
        ((Polynomial.X : R[X]) ^ (m - 1 - k)) •
          (∑ j ∈ Finset.range (k + 1), Polynomial.C (p.coeff (m - j)) • Mc ^ (k - j))
    M.charmatrix * B = p • (1 : Matrix (Fin m) (Fin m) R[X]) := by
  intro p Mc B
  by_cases hm : m = 0
  · subst hm
    ext ⟨i, hi⟩
    omega
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hchar : M.charmatrix = (Polynomial.X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) - Mc := by
    ext i j
    simp [Matrix.charmatrix, Mc, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hchar, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  -- Simplify X • B and Mc * B
  have hXB : (Polynomial.X : R[X]) • B =
      ∑ k ∈ Finset.range m,
        ((Polynomial.X : R[X]) ^ (m - k)) •
          (∑ j ∈ Finset.range (k + 1), Polynomial.C (p.coeff (m - j)) • Mc ^ (k - j)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [smul_smul, ← pow_succ']
    have hexp : m - 1 - k + 1 = m - k := by omega
    rw [hexp]
  have hMcB : Mc * B =
      ∑ k ∈ Finset.range m,
        ((Polynomial.X : R[X]) ^ (m - 1 - k)) •
          (∑ j ∈ Finset.range (k + 1), Polynomial.C (p.coeff (m - j)) • Mc ^ (k + 1 - j)) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Matrix.mul_smul, ← pow_succ']
    have hexp : k - j + 1 = k + 1 - j := by omega
    rw [hexp]
  -- Reindex hMcB to k' = k + 1 ∈ Ico 1 (m + 1)
  let F : ℕ → Matrix (Fin m) (Fin m) R[X] := fun k =>
    ((Polynomial.X : R[X]) ^ (m - k)) •
      (∑ j ∈ Finset.range k, Polynomial.C (p.coeff (m - j)) • Mc ^ (k - j))
  have hMcB' : Mc * B = ∑ k ∈ Finset.range m, F (k + 1) := by
    rw [hMcB]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hexp' : m - (k + 1) = m - 1 - k := by omega
    simp only [F, hexp']
  rw [hXB, hMcB']
  -- Split off k = 0 from hXB and k = m - 1 from hMcB'
  let G : ℕ → Matrix (Fin m) (Fin m) R[X] := fun k =>
    ((Polynomial.X : R[X]) ^ (m - k)) •
      (∑ j ∈ Finset.range (k + 1), Polynomial.C (p.coeff (m - j)) • Mc ^ (k - j))
  change (∑ k ∈ Finset.range m, G k) - (∑ k ∈ Finset.range m, F (k + 1)) = p • 1
  -- Telescope: for 0 ≤ k < m, G k - F k = X^{m-k} • (C (p.coeff (m - k)) • 1)
  have hdiff : ∀ k ∈ Finset.range m,
      G k - F k = ((Polynomial.X : R[X]) ^ (m - k)) • (Polynomial.C (p.coeff (m - k)) • (1 : Matrix (Fin m) (Fin m) R[X])) := by
    intro k _
    simp only [G, F, Finset.sum_range_succ, smul_add, Nat.sub_self, pow_zero]
    abel
  -- Note F 0 = 0
  have hF0 : F 0 = 0 := by simp [F]
  -- Shift ∑_{k < m} F (k+1) = (∑_{k < m} F k) + F m - F 0
  have hshift : ∑ k ∈ Finset.range m, F (k + 1) = (∑ k ∈ Finset.range m, F k) + F m := by
    have h1 : (∑ k ∈ Finset.range m, F (k + 1)) - ∑ k ∈ Finset.range m, F k = F m - F 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_range_sub F m
    rw [hF0, sub_zero] at h1
    exact sub_eq_iff_eq_add'.mp h1
  rw [hshift, sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ k ∈ Finset.range m, (G k - F k) =
      ∑ k ∈ Finset.range m, (Polynomial.X ^ (m - k) * Polynomial.C (p.coeff (m - k))) • (1 : Matrix (Fin m) (Fin m) R[X]) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hdiff k hk, smul_smul]
  rw [hsum_eq]
  -- Now F m = - (p.coeff 0 • 1) because aeval M p = 0!
  have hCH : (aeval M p).map Polynomial.C = 0 := by
    rw [show p = M.charpoly from rfl, Matrix.aeval_self_charpoly]
    ext i j; simp
  have hCH_expand : ∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff (m - j)) • Mc ^ (m - j) = 0 := by
    have hdeg : p.natDegree ≤ m := by
      by_cases hnt : Nontrivial R
      · exact (Matrix.charpoly_natDegree_eq_dim M).le.trans (by simp)
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have hp0 : p = 0 := Subsingleton.elim _ _
        simp [hp0]
    have hsum : aeval M p = ∑ j ∈ Finset.range (m + 1), p.coeff (m - j) • M ^ (m - j) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg)]
      rw [← Finset.sum_range_reflect (fun i => algebraMap R (Matrix (Fin m) (Fin m) R) (p.coeff i) * M ^ i) (m + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hexp : m + 1 - 1 - j = m - j := by omega
      rw [hexp, ← Algebra.smul_def]
    have hmap : (∑ j ∈ Finset.range (m + 1), p.coeff (m - j) • M ^ (m - j)).map Polynomial.C =
        ∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff (m - j)) • Mc ^ (m - j) := by
      refine Matrix.ext fun u v => ?_
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [map_sum (Polynomial.C : R →+* R[X])]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul (Polynomial.C : R →+* R[X])]
      have hmp : (M ^ (m - j)).map Polynomial.C = Mc ^ (m - j) := by
        simpa [Mc] using Matrix.map_pow M Polynomial.C (m - j)
      have hmp_uv : Polynomial.C ((M ^ (m - j)) u v) = (Mc ^ (m - j)) u v := by
        simpa [Matrix.map_apply] using congr_arg (fun A : Matrix (Fin m) (Fin m) R[X] => A u v) hmp
      rw [hmp_uv]
    rw [← hmap, ← hsum]
    exact hCH
  have hFm : F m = - (Polynomial.C (p.coeff 0) • (1 : Matrix (Fin m) (Fin m) R[X])) := by
    simp only [F, Nat.sub_self, pow_zero, one_smul]
    have hsplit : ∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff (m - j)) • Mc ^ (m - j) =
        (∑ j ∈ Finset.range m, Polynomial.C (p.coeff (m - j)) • Mc ^ (m - j)) +
          Polynomial.C (p.coeff 0) • (1 : Matrix (Fin m) (Fin m) R[X]) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    rw [hsplit] at hCH_expand
    exact eq_neg_of_add_eq_zero_left hCH_expand
  rw [hFm, sub_neg_eq_add, ← Finset.sum_smul]
  have h0term : Polynomial.C (p.coeff 0) • (1 : Matrix (Fin m) (Fin m) R[X]) =
      ((Polynomial.X : R[X]) ^ (m - m) * Polynomial.C (p.coeff (m - m))) • (1 : Matrix (Fin m) (Fin m) R[X]) := by
    simp only [Nat.sub_self, pow_zero, one_mul]
  rw [h0term, ← add_smul]
  congr 1
  -- Finally show (∑ k ∈ range m, X^(m-k) * C (p.coeff (m-k))) + X^0 * C (p.coeff 0) = p
  have hdeg : p.natDegree ≤ m := by
    by_cases hnt : Nontrivial R
    · exact (Matrix.charpoly_natDegree_eq_dim M).le.trans (by simp)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      simp [Subsingleton.elim p 0]
  have hp_eq : p = ∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range' p (m + 1) (Nat.lt_succ_of_le hdeg)]
    refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.C_mul_X_pow_eq_monomial]
  conv_rhs =>
    rw [hp_eq, ← Finset.sum_range_reflect (fun j => Polynomial.C (p.coeff j) * Polynomial.X ^ j) (m + 1),
      Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have : m + 1 - 1 - k = m - k := by omega
    rw [this, mul_comm]
  · simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, one_mul]

/-- Exact Berkowitz polynomial identity for `M : Matrix (Fin (m + 1)) (Fin (m + 1)) R`. -/
theorem charpoly_succ_eq_berkowitz {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    let a : R := M 0 0
    let r : Fin m → R := fun j => M 0 j.succ
    let s : Fin m → R := fun i => M i.succ 0
    let M' : Matrix (Fin m) (Fin m) R := fun i j => M i.succ j.succ
    let p : R[X] := M'.charpoly
    let q : ℕ → R := fun k => dotProduct r ((M' ^ k) *ᵥ s)
    M.charpoly = (Polynomial.X - Polynomial.C a) * p -
      ∑ k ∈ Finset.range m, Polynomial.X ^ (m - 1 - k) *
        Polynomial.C (∑ j ∈ Finset.range (k + 1), p.coeff (m - j) * q (k - j)) := by
  intro a r s M' p q
  let e := finOneSumEquiv m
  let Me : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R := Matrix.reindex e.symm e.symm M
  have hchar_e : M.charpoly = Me.charpoly := (Matrix.charpoly_reindex e.symm M).symm
  let A : Matrix (Fin 1) (Fin 1) R := fun _ _ => a
  let Rrow : Matrix (Fin 1) (Fin m) R := fun _ j => r j
  let Scol : Matrix (Fin m) (Fin 1) R := fun i _ => s i
  have hMe : Me = Matrix.fromBlocks A Rrow Scol M' := by
    ext i j
    rcases i with i1 | i2 <;> rcases j with j1 | j2
    · obtain rfl : i1 = 0 := Subsingleton.elim _ _; obtain rfl : j1 = 0 := Subsingleton.elim _ _
      rfl
    · obtain rfl : i1 = 0 := Subsingleton.elim _ _; rfl
    · obtain rfl : j1 = 0 := Subsingleton.elim _ _; rfl
    · rfl
  let Mc : Matrix (Fin m) (Fin m) R[X] := M'.map Polynomial.C
  let B : Matrix (Fin m) (Fin m) R[X] :=
    ∑ k ∈ Finset.range m,
      ((Polynomial.X : R[X]) ^ (m - 1 - k)) •
        (∑ j ∈ Finset.range (k + 1), Polynomial.C (p.coeff (m - j)) • Mc ^ (k - j))
  have hcharm_B : M'.charmatrix * B = p • (1 : Matrix (Fin m) (Fin m) R[X]) :=
    charmatrix_mul_berkowitzMat M'
  let ScolC : Matrix (Fin m) (Fin 1) R[X] := Scol.map Polynomial.C
  let RrowC : Matrix (Fin 1) (Fin m) R[X] := Rrow.map Polynomial.C
  let AC : Matrix (Fin 1) (Fin 1) R[X] := A.map Polynomial.C
  have hcharm_Me : Me.charmatrix =
      Matrix.fromBlocks (Matrix.scalar (Fin 1) Polynomial.X - AC) (-RrowC) (-ScolC) M'.charmatrix := by
    rw [hMe]
    ext i j
    rcases i with i1 | i2 <;> rcases j with j1 | j2 <;>
      simp [Matrix.charmatrix, Matrix.fromBlocks, AC, RrowC, ScolC, Matrix.diagonal_apply] <;>
      try rfl
  let Pmat : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) R[X] :=
    Matrix.fromBlocks (Matrix.scalar (Fin 1) p) 0 (B * ScolC) 1
  have hmul : Me.charmatrix * Pmat =
      Matrix.fromBlocks
        ((Matrix.scalar (Fin 1) Polynomial.X - AC) * Matrix.scalar (Fin 1) p - RrowC * (B * ScolC))
        (-RrowC)
        0
        M'.charmatrix := by
    rw [hcharm_Me]
    simp only [Pmat, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · rw [Matrix.neg_mul, ← sub_eq_add_neg]
    · rw [Matrix.neg_mul, ← Matrix.mul_assoc, hcharm_B, Matrix.smul_mul, Matrix.one_mul]
      have hsc : ScolC * Matrix.scalar (Fin 1) p = p • ScolC := by
        ext i j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        simp [Matrix.mul_apply, Matrix.scalar_apply, Fin.sum_univ_one, mul_comm]
      rw [hsc, neg_add_cancel]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁] at hdet
  have hdet_P : (Matrix.scalar (Fin 1) p).det = p := by
    simp [Matrix.det_unique]
  have hdet_1 : (1 : Matrix (Fin m) (Fin m) R[X]).det = 1 := Matrix.det_one
  have hdet_lhs : Me.charmatrix.det = Me.charpoly := rfl
  have hdet_rhs : M'.charmatrix.det = p := rfl
  rw [hdet_lhs, hdet_rhs, hdet_P, hdet_1, mul_one] at hdet
  have hdet_tl : ((Matrix.scalar (Fin 1) Polynomial.X - AC) * Matrix.scalar (Fin 1) p -
      RrowC * (B * ScolC)).det =
      ((Polynomial.X - Polynomial.C a) * p - (RrowC * B * ScolC) 0 0) := by
    have hassoc : RrowC * (B * ScolC) = RrowC * B * ScolC := (Matrix.mul_assoc _ _ _).symm
    have hAC00 : AC 0 0 = Polynomial.C a := rfl
    rw [hassoc, Matrix.det_unique]
    simp [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.scalar_apply,
      Matrix.map_apply, hAC00]
  rw [hdet_tl] at hdet
  have hmon : p.Monic := Matrix.charpoly_monic M'
  have hres : Me.charpoly = (Polynomial.X - Polynomial.C a) * p - (RrowC * B * ScolC) 0 0 :=
    hmon.isRegular.right hdet
  rw [hchar_e, hres]
  congr 1
  dsimp only [B]
  have hsum_mat : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin 1) (Fin 1) R[X]),
      (∑ k ∈ s, f k) 0 0 = ∑ k ∈ s, f k 0 0 := fun s f => by simp
  rw [Matrix.mul_sum, Matrix.sum_mul, hsum_mat]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul, hsum_mat, map_sum Polynomial.C]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    Polynomial.C_mul]
  congr 1
  have hpow : Mc ^ (k - j) = (M' ^ (k - j)).map Polynomial.C := by
    rw [Matrix.map_pow]
  rw [hpow]
  have hprod : (RrowC * (M' ^ (k - j)).map Polynomial.C * ScolC) 0 0 =
      Polynomial.C ((Rrow * (M' ^ (k - j)) * Scol) 0 0) := by
    simp only [RrowC, ScolC, ← Matrix.map_mul, Matrix.map_apply]
  rw [hprod]
  congr 1
  simp only [q, dotProduct, Matrix.mulVec]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  simp only [Rrow, Scol, Finset.mul_sum]

end BerkowitzMath

section DAGSemantics

/-- Value of gate `idx` in `st : SLPState n` at `x : Fin n → R`. -/
def stVal {n : ℕ} {R : Type*} [CommRing R] (st : SLPState n) (x : Fin n → R) (idx : ℕ) : R :=
  (slpScan (fun vs g => g.eval x vs) st.gates []).getD idx 0

/-- Degree bound of gate `idx` in `st : SLPState n`. -/
def stDeg {n : ℕ} (st : SLPState n) (idx : ℕ) : ℕ :=
  (slpScan (fun es g => g.deg es) st.gates []).getD idx 0

/-- `st₁` is a gate-prefix of `st₂`. -/
def StExt {n : ℕ} (st₁ st₂ : SLPState n) : Prop := st₁.gates <+: st₂.gates

theorem stExt_refl {n : ℕ} (st : SLPState n) : StExt st st := List.prefix_refl _

theorem stExt_trans {n : ℕ} {s₁ s₂ s₃ : SLPState n} (h₁ : StExt s₁ s₂) (h₂ : StExt s₂ s₃) :
    StExt s₁ s₃ := h₁.trans h₂

theorem stVal_of_stExt {n : ℕ} {R : Type*} [CommRing R] {s₁ s₂ : SLPState n}
    (h : StExt s₁ s₂) (x : Fin n → R) {idx : ℕ} (hidx : idx < s₁.gates.length) :
    stVal s₂ x idx = stVal s₁ x idx :=
  slpScan_prefix_getD _ _ _ h 0 idx hidx

theorem stDeg_of_stExt {n : ℕ} {s₁ s₂ : SLPState n}
    (h : StExt s₁ s₂) {idx : ℕ} (hidx : idx < s₁.gates.length) :
    stDeg s₂ idx = stDeg s₁ idx :=
  slpScan_prefix_getD _ _ _ h 0 idx hidx

theorem stDeg_emitGate {n : ℕ} (g : SLPGate n) (st : SLPState n) :
    let (idx, st') := emitGate g st
    StExt st st' ∧
    idx = st.gates.length ∧
    idx < st'.gates.length ∧
    st'.gates.length = st.gates.length + 1 ∧
    (∀ i < st.gates.length, stDeg st' i = stDeg st i) ∧
    stDeg st' idx = g.deg (slpScan (fun es g => g.deg es) st.gates []) := by
  dsimp only [emitGate]
  have hpre : st.gates <+: st.gates ++ [g] := List.prefix_append st.gates [g]
  refine ⟨hpre, rfl, by simp, by simp, fun i hi => stDeg_of_stExt hpre hi, ?_⟩
  unfold stDeg
  rw [slpScan_append_gate]
  have hlen : (slpScan (fun es g => g.deg es) st.gates []).length = st.gates.length := by
    simpa using length_slpScan _ st.gates []
  rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
  rfl

theorem emitConst_struct {n : ℕ} (c : ℤ) (st : SLPState n) :
    StExt st (emitConst c st).2 ∧ (emitConst c st).1 < (emitConst c st).2.gates.length ∧
    (emitConst c st).2.gates.length = st.gates.length + 1 ∧
    stDeg (emitConst c st).2 (emitConst c st).1 = 1 :=
  ⟨(stDeg_emitGate (.const c) st).1, (stDeg_emitGate (.const c) st).2.2.1,
    (stDeg_emitGate (.const c) st).2.2.2.1, (stDeg_emitGate (.const c) st).2.2.2.2.2⟩

theorem emitConst_eval {n : ℕ} {R : Type*} [CommRing R] (c : ℤ) (st : SLPState n)
    (x : Fin n → R) :
    stVal (emitConst c st).2 x (emitConst c st).1 = (c : R) :=
  (emitGate_spec (.const c) st x).2.2.2.2

theorem emitVar_struct {n : ℕ} (v : Fin n) (st : SLPState n) :
    StExt st (emitVar v st).2 ∧ (emitVar v st).1 < (emitVar v st).2.gates.length ∧
    (emitVar v st).2.gates.length = st.gates.length + 1 ∧
    stDeg (emitVar v st).2 (emitVar v st).1 = 1 :=
  ⟨(stDeg_emitGate (.var v) st).1, (stDeg_emitGate (.var v) st).2.2.1,
    (stDeg_emitGate (.var v) st).2.2.2.1, (stDeg_emitGate (.var v) st).2.2.2.2.2⟩

theorem emitVar_eval {n : ℕ} {R : Type*} [CommRing R] (v : Fin n) (st : SLPState n)
    (x : Fin n → R) :
    stVal (emitVar v st).2 x (emitVar v st).1 = x v :=
  (emitGate_spec (.var v) st x).2.2.2.2

theorem emitAdd_struct {n : ℕ} (j k : ℕ) (st : SLPState n) :
    StExt st (emitAdd j k st).2 ∧ (emitAdd j k st).1 < (emitAdd j k st).2.gates.length ∧
    (emitAdd j k st).2.gates.length = st.gates.length + 1 ∧
    stDeg (emitAdd j k st).2 (emitAdd j k st).1 = max (stDeg st j) (stDeg st k) + 1 :=
  ⟨(stDeg_emitGate (.add j k) st).1, (stDeg_emitGate (.add j k) st).2.2.1,
    (stDeg_emitGate (.add j k) st).2.2.2.1, (stDeg_emitGate (.add j k) st).2.2.2.2.2⟩

theorem emitAdd_eval {n : ℕ} {R : Type*} [CommRing R] (j k : ℕ) (st : SLPState n)
    (x : Fin n → R) :
    stVal (emitAdd j k st).2 x (emitAdd j k st).1 = stVal st x j + stVal st x k :=
  (emitGate_spec (.add j k) st x).2.2.2.2

theorem emitSub_struct {n : ℕ} (j k : ℕ) (st : SLPState n) :
    StExt st (emitSub j k st).2 ∧ (emitSub j k st).1 < (emitSub j k st).2.gates.length ∧
    (emitSub j k st).2.gates.length = st.gates.length + 1 ∧
    stDeg (emitSub j k st).2 (emitSub j k st).1 = max (stDeg st j) (stDeg st k) + 1 :=
  ⟨(stDeg_emitGate (.sub j k) st).1, (stDeg_emitGate (.sub j k) st).2.2.1,
    (stDeg_emitGate (.sub j k) st).2.2.2.1, (stDeg_emitGate (.sub j k) st).2.2.2.2.2⟩

theorem emitSub_eval {n : ℕ} {R : Type*} [CommRing R] (j k : ℕ) (st : SLPState n)
    (x : Fin n → R) :
    stVal (emitSub j k st).2 x (emitSub j k st).1 = stVal st x j - stVal st x k :=
  (emitGate_spec (.sub j k) st x).2.2.2.2

theorem emitMul_struct {n : ℕ} (j k : ℕ) (st : SLPState n) :
    StExt st (emitMul j k st).2 ∧ (emitMul j k st).1 < (emitMul j k st).2.gates.length ∧
    (emitMul j k st).2.gates.length = st.gates.length + 1 ∧
    stDeg (emitMul j k st).2 (emitMul j k st).1 = stDeg st j + stDeg st k :=
  ⟨(stDeg_emitGate (.mul j k) st).1, (stDeg_emitGate (.mul j k) st).2.2.1,
    (stDeg_emitGate (.mul j k) st).2.2.2.1, (stDeg_emitGate (.mul j k) st).2.2.2.2.2⟩

theorem emitMul_eval {n : ℕ} {R : Type*} [CommRing R] (j k : ℕ) (st : SLPState n)
    (x : Fin n → R) :
    stVal (emitMul j k st).2 x (emitMul j k st).1 = stVal st x j * stVal st x k :=
  (emitGate_spec (.mul j k) st x).2.2.2.2

private def linearEntryStep {n : ℕ} (acc : ℕ × SLPState n) (p : ℤ × Fin n) : ℕ × SLPState n :=
  let (ca, s1) := emitConst p.1 acc.2
  let (xv, s2) := emitVar p.2 s1
  let (pr, s3) := emitMul ca xv s2
  emitAdd acc.1 pr s3

private theorem linearEntryStep_struct {n : ℕ} (acc : ℕ × SLPState n) (p : ℤ × Fin n)
    (hacc : acc.1 < acc.2.gates.length) :
    StExt acc.2 (linearEntryStep acc p).2 ∧
    (linearEntryStep acc p).1 < (linearEntryStep acc p).2.gates.length ∧
    (linearEntryStep acc p).2.gates.length = acc.2.gates.length + 4 ∧
    stDeg (linearEntryStep acc p).2 (linearEntryStep acc p).1 ≤ max (stDeg acc.2 acc.1) 2 + 1 := by
  unfold linearEntryStep
  have h1 := emitConst_struct p.1 acc.2
  generalize h1_eq : emitConst p.1 acc.2 = p1; rcases p1 with ⟨ca, s1⟩; dsimp only
  rw [h1_eq] at h1; dsimp only at h1
  obtain ⟨h1e, h1lt, h1len, h1deg⟩ := h1
  have h2 := emitVar_struct p.2 s1
  generalize h2_eq : emitVar p.2 s1 = p2; rcases p2 with ⟨xv, s2⟩; dsimp only
  rw [h2_eq] at h2; dsimp only at h2
  obtain ⟨h2e, h2lt, h2len, h2deg⟩ := h2
  have h3 := emitMul_struct ca xv s2
  generalize h3_eq : emitMul ca xv s2 = p3; rcases p3 with ⟨pr, s3⟩; dsimp only
  rw [h3_eq] at h3; dsimp only at h3
  obtain ⟨h3e, h3lt, h3len, h3deg⟩ := h3
  have h4 := emitAdd_struct acc.1 pr s3
  generalize h4_eq : emitAdd acc.1 pr s3 = p4; rcases p4 with ⟨res, s4⟩; dsimp only
  rw [h4_eq] at h4; dsimp only at h4
  obtain ⟨h4e, h4lt, h4len, h4deg⟩ := h4
  refine ⟨stExt_trans h1e (stExt_trans h2e (stExt_trans h3e h4e)), h4lt, by omega, ?_⟩
  have hd_ca : stDeg s2 ca = 1 := by rw [stDeg_of_stExt h2e h1lt, h1deg]
  have hd_pr : stDeg s3 pr = 2 := by rw [h3deg, hd_ca, h2deg]
  have hd_acc : stDeg s3 acc.1 = stDeg acc.2 acc.1 :=
    stDeg_of_stExt (stExt_trans h1e (stExt_trans h2e h3e)) hacc
  rw [h4deg, hd_acc, hd_pr]

private theorem linearEntryStep_eval {n : ℕ} {R : Type*} [CommRing R]
    (acc : ℕ × SLPState n) (p : ℤ × Fin n) (hacc : acc.1 < acc.2.gates.length) (x : Fin n → R) :
    stVal (linearEntryStep acc p).2 x (linearEntryStep acc p).1 =
      stVal acc.2 x acc.1 + (p.1 : R) * x p.2 := by
  unfold linearEntryStep
  obtain ⟨h1e, h1lt, _, _⟩ := emitConst_struct p.1 acc.2
  obtain ⟨h2e, _, _, _⟩ := emitVar_struct p.2 (emitConst p.1 acc.2).2
  obtain ⟨h3e, _, _, _⟩ := emitMul_struct (emitConst p.1 acc.2).1 (emitVar p.2 _).1
    (emitVar p.2 (emitConst p.1 acc.2).2).2
  rw [emitAdd_eval, stVal_of_stExt (stExt_trans h1e (stExt_trans h2e h3e)) x hacc,
    emitMul_eval, stVal_of_stExt h2e x h1lt, emitConst_eval, emitVar_eval]

theorem emitLinearEntry_struct {n : ℕ} (e : ℤ × List (ℤ × Fin n)) (st : SLPState n) :
    StExt st (emitLinearEntry e st).2 ∧
    (emitLinearEntry e st).1 < (emitLinearEntry e st).2.gates.length ∧
    (emitLinearEntry e st).2.gates.length = st.gates.length + 1 + 4 * e.2.length ∧
    stDeg (emitLinearEntry e st).2 (emitLinearEntry e st).1 ≤ 2 + e.2.length := by
  have hfold : ∀ (ts : List (ℤ × Fin n)) (acc : ℕ × SLPState n) (dAcc : ℕ),
      acc.1 < acc.2.gates.length → stDeg acc.2 acc.1 ≤ dAcc →
      let res := ts.foldl linearEntryStep acc
      StExt acc.2 res.2 ∧ res.1 < res.2.gates.length ∧
      res.2.gates.length = acc.2.gates.length + 4 * ts.length ∧
      stDeg res.2 res.1 ≤ max dAcc 2 + ts.length := by
    intro ts
    induction ts with
    | nil =>
      intro acc dAcc hacc hdeg
      refine ⟨stExt_refl _, hacc, by simp, ?_⟩
      simp only [List.foldl_nil, List.length_nil]
      omega
    | cons p ts ih =>
      intro acc dAcc hacc hdeg
      have hs := linearEntryStep_struct acc p hacc
      have ih_res := ih (linearEntryStep acc p) (max dAcc 2 + 1) hs.2.1 (by omega)
      refine ⟨stExt_trans hs.1 ih_res.1, ih_res.2.1, ?_, ?_⟩
      · change (ts.foldl linearEntryStep (linearEntryStep acc p)).2.gates.length = _
        rw [ih_res.2.2.1, hs.2.2.1]
        simp only [List.length_cons]; ring
      · change stDeg (ts.foldl linearEntryStep (linearEntryStep acc p)).2
          (ts.foldl linearEntryStep (linearEntryStep acc p)).1 ≤ _
        refine ih_res.2.2.2.trans ?_
        simp only [List.length_cons]; omega
  obtain ⟨hc0e, hc0lt, hc0len, hc0deg⟩ := emitConst_struct e.1 st
  have res := hfold e.2 (emitConst e.1 st) 1 hc0lt (by omega)
  change StExt st (e.2.foldl linearEntryStep (emitConst e.1 st)).2 ∧
    (e.2.foldl linearEntryStep (emitConst e.1 st)).1 <
      (e.2.foldl linearEntryStep (emitConst e.1 st)).2.gates.length ∧
    (e.2.foldl linearEntryStep (emitConst e.1 st)).2.gates.length =
      st.gates.length + 1 + 4 * e.2.length ∧
    stDeg (e.2.foldl linearEntryStep (emitConst e.1 st)).2
      (e.2.foldl linearEntryStep (emitConst e.1 st)).1 ≤ 2 + e.2.length
  refine ⟨stExt_trans hc0e res.1, res.2.1, ?_, ?_⟩
  · rw [res.2.2.1, hc0len]
  · refine res.2.2.2.trans ?_; omega

theorem emitLinearEntry_eval {n : ℕ} {R : Type*} [CommRing R] (e : ℤ × List (ℤ × Fin n))
    (st : SLPState n) (x : Fin n → R) :
    stVal (emitLinearEntry e st).2 x (emitLinearEntry e st).1 =
      (e.1 : R) + (e.2.map fun p => (p.1 : R) * x p.2).sum := by
  have hfold : ∀ (ts : List (ℤ × Fin n)) (acc : ℕ × SLPState n),
      acc.1 < acc.2.gates.length →
      stVal (ts.foldl linearEntryStep acc).2 x (ts.foldl linearEntryStep acc).1 =
        stVal acc.2 x acc.1 + (ts.map fun p => (p.1 : R) * x p.2).sum := by
    intro ts
    induction ts with
    | nil => intro acc _; simp
    | cons p ts ih =>
      intro acc hacc
      have hs := linearEntryStep_struct acc p hacc
      rw [List.foldl_cons, ih _ hs.2.1, linearEntryStep_eval acc p hacc x]
      simp only [List.map_cons, List.sum_cons]
      ring
  obtain ⟨_, hc0lt, _, _⟩ := emitConst_struct e.1 st
  change stVal (e.2.foldl linearEntryStep (emitConst e.1 st)).2 x
    (e.2.foldl linearEntryStep (emitConst e.1 st)).1 = _
  rw [hfold e.2 _ hc0lt, emitConst_eval]

private def dotStep {n : ℕ} (acc : ℕ × SLPState n) (ab : ℕ × ℕ) : ℕ × SLPState n :=
  let (p, s1) := emitMul ab.1 ab.2 acc.2
  emitAdd acc.1 p s1

private theorem dotStep_struct {n : ℕ} (acc : ℕ × SLPState n) (ab : ℕ × ℕ)
    (hacc : acc.1 < acc.2.gates.length) :
    StExt acc.2 (dotStep acc ab).2 ∧
    (dotStep acc ab).1 < (dotStep acc ab).2.gates.length ∧
    (dotStep acc ab).2.gates.length = acc.2.gates.length + 2 ∧
    stDeg (dotStep acc ab).2 (dotStep acc ab).1 ≤
      max (stDeg acc.2 acc.1) (stDeg acc.2 ab.1 + stDeg acc.2 ab.2) + 1 := by
  unfold dotStep
  have h1 := emitMul_struct ab.1 ab.2 acc.2
  generalize h1_eq : emitMul ab.1 ab.2 acc.2 = p1; rcases p1 with ⟨p, s1⟩; dsimp only
  rw [h1_eq] at h1; dsimp only at h1
  obtain ⟨h1e, h1lt, h1len, h1deg⟩ := h1
  have h2 := emitAdd_struct acc.1 p s1
  generalize h2_eq : emitAdd acc.1 p s1 = p2; rcases p2 with ⟨res, s2⟩; dsimp only
  rw [h2_eq] at h2; dsimp only at h2
  obtain ⟨h2e, h2lt, h2len, h2deg⟩ := h2
  refine ⟨stExt_trans h1e h2e, h2lt, by omega, ?_⟩
  rw [h2deg, stDeg_of_stExt h1e hacc, h1deg]

private theorem dotStep_eval {n : ℕ} {R : Type*} [CommRing R] (acc : ℕ × SLPState n)
    (ab : ℕ × ℕ) (hacc : acc.1 < acc.2.gates.length) (ha : ab.1 < acc.2.gates.length)
    (hb : ab.2 < acc.2.gates.length) (x : Fin n → R) :
    stVal (dotStep acc ab).2 x (dotStep acc ab).1 =
      stVal acc.2 x acc.1 + stVal acc.2 x ab.1 * stVal acc.2 x ab.2 := by
  unfold dotStep
  obtain ⟨h1e, _, _, _⟩ := emitMul_struct ab.1 ab.2 acc.2
  rw [emitAdd_eval, stVal_of_stExt h1e x hacc, emitMul_eval]

theorem emitDot_struct {n : ℕ} (u v : List ℕ) (st : SLPState n)
    (hu : ∀ i ∈ u, i < st.gates.length) (hv : ∀ j ∈ v, j < st.gates.length)
    (du dv : ℕ) (hdu : ∀ i ∈ u, stDeg st i ≤ du) (hdv : ∀ j ∈ v, stDeg st j ≤ dv) :
    StExt st (emitDot u v st).2 ∧ (emitDot u v st).1 < (emitDot u v st).2.gates.length ∧
    (emitDot u v st).2.gates.length = st.gates.length + 1 + 2 * (u.zip v).length ∧
    stDeg (emitDot u v st).2 (emitDot u v st).1 ≤ max 1 (du + dv) + (u.zip v).length := by
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : ℕ × SLPState n) (dAcc : ℕ),
      StExt st acc.2 → acc.1 < acc.2.gates.length →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length ∧
        stDeg st p.1 ≤ du ∧ stDeg st p.2 ≤ dv) →
      stDeg acc.2 acc.1 ≤ dAcc →
      let res := ps.foldl dotStep acc
      StExt acc.2 res.2 ∧ res.1 < res.2.gates.length ∧
      res.2.gates.length = acc.2.gates.length + 2 * ps.length ∧
      stDeg res.2 res.1 ≤ max dAcc (du + dv) + ps.length := by
    intro ps
    induction ps with
    | nil =>
      intro acc dAcc _ hacc _ hdeg
      refine ⟨stExt_refl _, hacc, by simp, ?_⟩
      simp only [List.foldl_nil, List.length_nil]; omega
    | cons q ps ih =>
      intro acc dAcc hst hacc hps hdeg
      have hq := hps q List.mem_cons_self
      have hs := dotStep_struct acc q hacc
      have hq1_deg : stDeg acc.2 q.1 ≤ du := by rw [stDeg_of_stExt hst hq.1]; exact hq.2.2.1
      have hq2_deg : stDeg acc.2 q.2 ≤ dv := by rw [stDeg_of_stExt hst hq.2.1]; exact hq.2.2.2
      have ih_res := ih (dotStep acc q) (max dAcc (du + dv) + 1)
        (stExt_trans hst hs.1) hs.2.1 (fun p hp => hps p (List.mem_cons_of_mem _ hp)) (by omega)
      refine ⟨stExt_trans hs.1 ih_res.1, ih_res.2.1, ?_, ?_⟩
      · change (ps.foldl dotStep (dotStep acc q)).2.gates.length = _
        rw [ih_res.2.2.1, hs.2.2.1]
        simp only [List.length_cons]; ring
      · change stDeg (ps.foldl dotStep (dotStep acc q)).2
          (ps.foldl dotStep (dotStep acc q)).1 ≤ _
        refine ih_res.2.2.2.trans ?_
        simp only [List.length_cons]; omega
  obtain ⟨hze, hzlt, hzlen, hzdeg⟩ := emitConst_struct 0 st
  have hps : ∀ p ∈ u.zip v, p.1 < st.gates.length ∧ p.2 < st.gates.length ∧
      stDeg st p.1 ≤ du ∧ stDeg st p.2 ≤ dv := fun p hp => by
    have h1 := List.of_mem_zip hp
    exact ⟨hu p.1 h1.1, hv p.2 h1.2, hdu p.1 h1.1, hdv p.2 h1.2⟩
  have res := hfold (u.zip v) (emitConst 0 st) 1 hze hzlt hps (by omega)
  change StExt st ((u.zip v).foldl dotStep (emitConst 0 st)).2 ∧
    ((u.zip v).foldl dotStep (emitConst 0 st)).1 <
      ((u.zip v).foldl dotStep (emitConst 0 st)).2.gates.length ∧
    ((u.zip v).foldl dotStep (emitConst 0 st)).2.gates.length =
      st.gates.length + 1 + 2 * (u.zip v).length ∧
    stDeg ((u.zip v).foldl dotStep (emitConst 0 st)).2
      ((u.zip v).foldl dotStep (emitConst 0 st)).1 ≤ max 1 (du + dv) + (u.zip v).length
  refine ⟨stExt_trans hze res.1, res.2.1, ?_, res.2.2.2⟩
  rw [res.2.2.1, hzlen]

theorem emitDot_eval {n : ℕ} {R : Type*} [CommRing R] (u v : List ℕ) (st : SLPState n)
    (hu : ∀ i ∈ u, i < st.gates.length) (hv : ∀ j ∈ v, j < st.gates.length) (x : Fin n → R) :
    stVal (emitDot u v st).2 x (emitDot u v st).1 =
      ((u.zip v).map fun p => stVal st x p.1 * stVal st x p.2).sum := by
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : ℕ × SLPState n),
      StExt st acc.2 → acc.1 < acc.2.gates.length →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length) →
      stVal (ps.foldl dotStep acc).2 x (ps.foldl dotStep acc).1 =
        stVal acc.2 x acc.1 + (ps.map fun p => stVal st x p.1 * stVal st x p.2).sum := by
    intro ps
    induction ps with
    | nil => intro acc _ _ _; simp
    | cons q ps ih =>
      intro acc hst hacc hps
      have hq := hps q List.mem_cons_self
      have hs := dotStep_struct acc q hacc
      have hq1 := lt_of_lt_of_le hq.1 hst.length_le
      have hq2 := lt_of_lt_of_le hq.2 hst.length_le
      rw [List.foldl_cons, ih _ (stExt_trans hst hs.1) hs.2.1
        (fun p hp => hps p (List.mem_cons_of_mem _ hp)), dotStep_eval acc q hacc hq1 hq2 x,
        stVal_of_stExt hst x hq.1, stVal_of_stExt hst x hq.2]
      simp only [List.map_cons, List.sum_cons]; ring
  obtain ⟨hze, hzlt, _, _⟩ := emitConst_struct 0 st
  have hps : ∀ p ∈ u.zip v, p.1 < st.gates.length ∧ p.2 < st.gates.length := fun p hp => by
    have h1 := List.of_mem_zip hp
    exact ⟨hu p.1 h1.1, hv p.2 h1.2⟩
  change stVal ((u.zip v).foldl dotStep (emitConst 0 st)).2 x
    ((u.zip v).foldl dotStep (emitConst 0 st)).1 = _
  rw [hfold (u.zip v) _ hze hzlt hps, emitConst_eval]
  simp

theorem emitMatVec_struct {n : ℕ} (M : List (List ℕ)) (v : List ℕ) (st : SLPState n)
    (hM : ∀ row ∈ M, ∀ i ∈ row, i < st.gates.length)
    (hv : ∀ j ∈ v, j < st.gates.length)
    (dM dv rowMax : ℕ) (hrowLen : ∀ row ∈ M, row.length ≤ rowMax)
    (hdM : ∀ row ∈ M, ∀ i ∈ row, stDeg st i ≤ dM)
    (hdv : ∀ j ∈ v, stDeg st j ≤ dv) :
    StExt st (emitMatVec M v st).2 ∧ (emitMatVec M v st).1.length = M.length ∧
    (∀ idx ∈ (emitMatVec M v st).1, idx < (emitMatVec M v st).2.gates.length) ∧
    (emitMatVec M v st).2.gates.length ≤ st.gates.length + M.length * (2 * min rowMax v.length + 1) ∧
    (∀ idx ∈ (emitMatVec M v st).1,
      stDeg (emitMatVec M v st).2 idx ≤ max 1 (dM + dv) + min rowMax v.length) := by
  unfold emitMatVec
  have hfold : ∀ (rows : List (List ℕ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st sAcc → (∀ i ∈ acc, i < sAcc.gates.length) →
      (∀ i ∈ acc, stDeg sAcc i ≤ max 1 (dM + dv) + min rowMax v.length) →
      (∀ row ∈ rows, ∀ i ∈ row, i < st.gates.length) →
      (∀ row ∈ rows, row.length ≤ rowMax) →
      (∀ row ∈ rows, ∀ i ∈ row, stDeg st i ≤ dM) →
      let res := rows.foldl (fun (acc : List ℕ × SLPState n) row =>
        let (d, s1) := emitDot row v acc.2
        (acc.1 ++ [d], s1)) (acc, sAcc)
      StExt sAcc res.2 ∧ res.1.length = acc.length + rows.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ sAcc.gates.length + rows.length * (2 * min rowMax v.length + 1) ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ max 1 (dM + dv) + min rowMax v.length) := by
    intro rows
    induction rows with
    | nil =>
      intro acc sAcc _ hacc hdeg _ _ _
      exact ⟨stExt_refl _, by simp, hacc, by simp, hdeg⟩
    | cons row rows ih =>
      intro acc sAcc hst hacc hdeg hrows hrl hdr
      simp only [List.foldl_cons]
      have hrow := hrows row List.mem_cons_self
      have hdrow := hdr row List.mem_cons_self
      have hrlrow := hrl row List.mem_cons_self
      have hd := emitDot_struct row v sAcc
        (fun i hi => lt_of_lt_of_le (hrow i hi) hst.length_le)
        (fun j hj => lt_of_lt_of_le (hv j hj) hst.length_le)
        dM dv
        (fun i hi => by rw [stDeg_of_stExt hst (hrow i hi)]; exact hdrow i hi)
        (fun j hj => by rw [stDeg_of_stExt hst (hv j hj)]; exact hdv j hj)
      rcases hd_eq : emitDot row v sAcc with ⟨d, s1⟩
      rw [hd_eq] at hd
      obtain ⟨hde, hdlt, hdlen, hddeg⟩ := hd
      have hzip_le : (row.zip v).length ≤ min rowMax v.length := by rw [List.length_zip]; omega
      have hacc1_lt : ∀ i ∈ acc ++ [d], i < s1.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hde.length_le
        · rw [List.mem_singleton.1 hi]; exact hdlt
      have hacc1_deg : ∀ i ∈ acc ++ [d],
          stDeg s1 i ≤ max 1 (dM + dv) + min rowMax v.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · rw [stDeg_of_stExt hde (hacc i hi)]; exact hdeg i hi
        · rw [List.mem_singleton.1 hi]
          exact hddeg.trans (Nat.add_le_add_left hzip_le _)
      have ih_res := ih (acc ++ [d]) s1
        (stExt_trans hst hde) hacc1_lt hacc1_deg
        (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
        (fun r hr => hrl r (List.mem_cons_of_mem _ hr))
        (fun r hr => hdr r (List.mem_cons_of_mem _ hr))
      refine ⟨stExt_trans hde ih_res.1, ?_, ih_res.2.2.1, ?_, ih_res.2.2.2.2⟩
      · rw [ih_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · set stepSz := 2 * min rowMax v.length + 1
        have hs1_le : s1.gates.length ≤ sAcc.gates.length + stepSz := by
          have hmul2 : 2 * (row.zip v).length ≤ 2 * min rowMax v.length := Nat.mul_le_mul_left 2 hzip_le
          have h1 : s1.gates.length = sAcc.gates.length + 1 + 2 * (row.zip v).length := hdlen
          dsimp only [stepSz]
          omega
        have h2 := ih_res.2.2.2.1
        have hmul : (row :: rows).length * stepSz = stepSz + rows.length * stepSz := by
          simp only [List.length_cons, Nat.succ_mul]; ring
        linarith
  have res := hfold M [] st (stExt_refl st) (by simp) (by simp) hM hrowLen hdM
  exact ⟨res.1, by simpa using res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩

theorem emitDot_ext {n : ℕ} (u v : List ℕ) (st : SLPState n) :
    StExt st (emitDot u v st).2 ∧ (emitDot u v st).1 < (emitDot u v st).2.gates.length := by
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : ℕ × SLPState n),
      acc.1 < acc.2.gates.length →
      StExt acc.2 (ps.foldl dotStep acc).2 ∧
        (ps.foldl dotStep acc).1 < (ps.foldl dotStep acc).2.gates.length := by
    intro ps
    induction ps with
    | nil => intro acc hacc; exact ⟨stExt_refl _, hacc⟩
    | cons q ps ih =>
      intro acc hacc
      have hs := dotStep_struct acc q hacc
      have ih_res := ih (dotStep acc q) hs.2.1
      exact ⟨stExt_trans hs.1 ih_res.1, ih_res.2⟩
  obtain ⟨hze, hzlt, _, _⟩ := emitConst_struct 0 st
  have res := hfold (u.zip v) (emitConst 0 st) hzlt
  exact ⟨stExt_trans hze res.1, res.2⟩

theorem emitMatVec_eval {n : ℕ} {R : Type*} [CommRing R] (M : List (List ℕ)) (v : List ℕ)
    (st : SLPState n) (hM : ∀ row ∈ M, ∀ i ∈ row, i < st.gates.length)
    (hv : ∀ j ∈ v, j < st.gates.length) (x : Fin n → R) :
    (emitMatVec M v st).1.map (stVal (emitMatVec M v st).2 x) =
      M.map fun row => ((row.zip v).map fun p => stVal st x p.1 * stVal st x p.2).sum := by
  unfold emitMatVec
  have hfold : ∀ (rows : List (List ℕ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st sAcc → (∀ i ∈ acc, i < sAcc.gates.length) →
      (∀ row ∈ rows, ∀ i ∈ row, i < st.gates.length) →
      let res := rows.foldl (fun (acc : List ℕ × SLPState n) row =>
        let (d, s1) := emitDot row v acc.2
        (acc.1 ++ [d], s1)) (acc, sAcc)
      StExt sAcc res.2 ∧ (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.1.map (stVal res.2 x) = acc.map (stVal sAcc x) ++
        rows.map fun row => ((row.zip v).map fun p => stVal st x p.1 * stVal st x p.2).sum := by
    intro rows
    induction rows with
    | nil => intro acc sAcc _ hacc _; exact ⟨stExt_refl _, hacc, by simp⟩
    | cons row rows ih =>
      intro acc sAcc hst hacc hrows
      simp only [List.foldl_cons]
      have hrow := hrows row List.mem_cons_self
      obtain ⟨hde, hdlt⟩ := emitDot_ext row v sAcc
      have hacc1 : ∀ i ∈ acc ++ [(emitDot row v sAcc).1],
          i < (emitDot row v sAcc).2.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hde.length_le
        · rw [List.mem_singleton.1 hi]; exact hdlt
      have ih_res := ih (acc ++ [(emitDot row v sAcc).1]) (emitDot row v sAcc).2
        (stExt_trans hst hde) hacc1 (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      refine ⟨stExt_trans hde ih_res.1, ih_res.2.1, ?_⟩
      rw [ih_res.2.2, List.map_append, List.map_singleton,
        emitDot_eval row v sAcc (fun i hi => lt_of_lt_of_le (hrow i hi) hst.length_le)
          (fun j hj => lt_of_lt_of_le (hv j hj) hst.length_le) x]
      have hmap_acc : acc.map (stVal (emitDot row v sAcc).2 x) = acc.map (stVal sAcc x) :=
        List.map_congr_left fun i hi => stVal_of_stExt hde x (hacc i hi)
      have hmap_row : ((row.zip v).map fun p => stVal sAcc x p.1 * stVal sAcc x p.2).sum =
          ((row.zip v).map fun p => stVal st x p.1 * stVal st x p.2).sum := by
        congr 1
        refine List.map_congr_left fun p hp => ?_
        have h1 := List.of_mem_zip hp
        rw [stVal_of_stExt hst x (hrow p.1 h1.1), stVal_of_stExt hst x (hv p.2 h1.2)]
      rw [hmap_acc, hmap_row]
      simp [List.append_assoc]
  simpa using (hfold M [] st (stExt_refl st) (by simp) hM).2.2

private def berkowitzInStep {n : ℕ} (qs cList : List ℕ) (l : ℕ)
    (inAcc : ℕ × SLPState n) (j : ℕ) : ℕ × SLPState n :=
  let qIdx := qs.getD (l - 2 - j) 0
  let cIdx := cList.getD j 0
  let (prodIdx, sA) := emitMul qIdx cIdx inAcc.2
  emitSub inAcc.1 prodIdx sA

private lemma berkowitzInStep_eq {n : ℕ} (qs cList : List ℕ) (l : ℕ) :
    (fun (inAcc : ℕ × SLPState n) j =>
      let qIdx := qs.getD (l - 2 - j) 0
      let cIdx := cList.getD j 0
      let (prodIdx, sA) := emitMul qIdx cIdx inAcc.2
      emitSub inAcc.1 prodIdx sA) = berkowitzInStep qs cList l := rfl

private theorem berkowitzInStep_struct {n : ℕ} (qs cList : List ℕ) (l base : ℕ)
    (s3 st1 st : SLPState n) (m d₀ dC : ℕ)
    (hs3_st1 : StExt st1 s3) (hst1_st : StExt st st1)
    (hqs_len : qs.length = m) (hl_le : l ≤ m + 1) (hc_len : cList.length = m + 1)
    (hqs_lt : ∀ q ∈ qs, q < st1.gates.length)
    (hqs_deg : ∀ q ∈ qs, stDeg st1 q ≤ (m + 1) * (d₀ + m + 1))
    (hc_lt : ∀ c ∈ cList, c < st.gates.length)
    (hc_deg : ∀ c ∈ cList, stDeg st c ≤ dC)
    (hbase_lt : base < s3.gates.length)
    (hbase_deg : stDeg s3 base ≤ (m + 1) * (d₀ + m + 1) + dC + 1) :
    ∀ t, t ≤ l - 1 →
      let res := (List.range t).foldl (berkowitzInStep qs cList l) (base, s3)
      StExt s3 res.2 ∧ res.1 < res.2.gates.length ∧
      res.2.gates.length ≤ s3.gates.length + 2 * t ∧
      stDeg res.2 res.1 ≤ (m + 1) * (d₀ + m + 1) + dC + 1 + t := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨stExt_refl _, hbase_lt, le_rfl, ?_⟩
    exact hbase_deg.trans (by omega)
  | succ t iht =>
    have iht_res := iht (Nat.le_of_succ_le ht)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hin_eq : (List.range t).foldl (berkowitzInStep qs cList l) (base, s3) = p0
    rcases p0 with ⟨r0, sA0⟩; dsimp only
    rw [hin_eq] at iht_res; dsimp only at iht_res
    obtain ⟨hsA_ext, hr0_lt, hsA_len, hr0_deg⟩ := iht_res
    dsimp only [berkowitzInStep]
    set qIdx := qs.getD (l - 2 - t) 0
    set cIdx := cList.getD t 0
    have hq_mem : qIdx ∈ qs := by
      have hql : l - 2 - t < qs.length := by omega
      dsimp only [qIdx]
      rw [List.getD_eq_getElem _ _ hql]; exact List.getElem_mem hql
    have hc_mem : cIdx ∈ cList := by
      have hcl : t < cList.length := by omega
      dsimp only [cIdx]
      rw [List.getD_eq_getElem _ _ hcl]; exact List.getElem_mem hcl
    have hsA0_st1 : StExt st1 sA0 := stExt_trans hs3_st1 hsA_ext
    have hsA0_st : StExt st sA0 := stExt_trans hst1_st hsA0_st1
    have hp := emitMul_struct qIdx cIdx sA0
    generalize hp_eq : emitMul qIdx cIdx sA0 = p1; rcases p1 with ⟨prodIdx, sA⟩; dsimp only
    rw [hp_eq] at hp; dsimp only at hp
    obtain ⟨hp_ext, _, hp_len, hp_deg⟩ := hp
    have hs' := emitSub_struct r0 prodIdx sA
    generalize hs'_eq : emitSub r0 prodIdx sA = p2; rcases p2 with ⟨r1, s4⟩; dsimp only
    rw [hs'_eq] at hs'; dsimp only at hs'
    obtain ⟨hs_ext, hs_lt, hs_len, hs_deg⟩ := hs'
    refine ⟨stExt_trans hsA_ext (stExt_trans hp_ext hs_ext), hs_lt, ?_, ?_⟩
    · have hmul2 : 2 * (t + 1) = 2 * t + 2 := by ring
      omega
    · rw [hs_deg, stDeg_of_stExt hp_ext hr0_lt, hp_deg,
        stDeg_of_stExt hsA0_st1 (hqs_lt qIdx hq_mem),
        stDeg_of_stExt hsA0_st (hc_lt cIdx hc_mem)]
      have hqd := hqs_deg qIdx hq_mem
      have hcd := hc_deg cIdx hc_mem
      set Mbig := (m + 1) * (d₀ + m + 1)
      have h1 : stDeg sA0 r0 ≤ Mbig + dC + 1 + t := hr0_deg
      have h2 : stDeg st1 qIdx + stDeg st cIdx ≤ Mbig + dC := Nat.add_le_add hqd hcd
      omega

private lemma berkowitz_gate_bound (m : ℕ) :
    m * (2 * m + 1 + m * (2 * m + 1)) + (m + 1) * (2 * m + 4) ≤ (m + 1) ^ 3 * 4 + 10 := by
  have : m * (2 * m + 1 + m * (2 * m + 1)) ≤ 2 * (m + 1) ^ 3 + 2 * (m + 1) ^ 2 := by nlinarith
  have : (m + 1) * (2 * m + 4) ≤ 2 * (m + 1) ^ 2 + 2 * (m + 1) := by nlinarith
  nlinarith

/-- Structure and gate-count/degree invariants for `emitBerkowitzStep` (valid for any `m = r.length`). -/
theorem emitBerkowitzStep_struct {n : ℕ} (a : ℕ) (r s : List ℕ) (M' : List (List ℕ)) (c : List ℕ)
    (st : SLPState n) (ha : a < st.gates.length) (hr : ∀ i ∈ r, i < st.gates.length)
    (hs : ∀ i ∈ s, i < st.gates.length) (hM' : ∀ row ∈ M', ∀ i ∈ row, i < st.gates.length)
    (hc : ∀ i ∈ c, i < st.gates.length) (hc_len : c.length = r.length + 1)
    (hs_len : s.length = r.length) (hM'_len : M'.length = r.length)
    (hM'_row : ∀ row ∈ M', row.length ≤ r.length)
    (d₀ dC : ℕ) (hd₀ : 1 ≤ d₀) (hdC : 1 ≤ dC)
    (hda : stDeg st a ≤ d₀) (hdr : ∀ i ∈ r, stDeg st i ≤ d₀)
    (hds : ∀ i ∈ s, stDeg st i ≤ d₀) (hdM' : ∀ row ∈ M', ∀ i ∈ row, stDeg st i ≤ d₀)
    (hdc : ∀ i ∈ c, stDeg st i ≤ dC) :
    let (out, st') := emitBerkowitzStep a r s M' c st
    StExt st st' ∧ out.length = r.length + 2 ∧
    (∀ idx ∈ out, idx < st'.gates.length) ∧
    st'.gates.length ≤ st.gates.length + (r.length + 1) ^ 3 * 4 + 10 ∧
    (∀ idx ∈ out, stDeg st' idx ≤ dC + (r.length + 1) * (d₀ + r.length + 1) + r.length + 5) := by
  -- Step 1: fold over List.range r.length producing qsRev and v
  unfold emitBerkowitzStep
  set m := r.length
  let qStep : List ℕ × List ℕ × SLPState n → ℕ → List ℕ × List ℕ × SLPState n :=
    fun (qs, v, sCur) _ =>
      let (q, s1) := emitDot r v sCur
      let (vNext, s2) := emitMatVec M' v s1
      (q :: qs, vNext, s2)
  have hqfold : ∀ k, k ≤ m →
      let (qsRev, v, s1) := (List.range k).foldl qStep ([], s, st)
      StExt st s1 ∧ qsRev.length = k ∧ v.length = m ∧
      (∀ q ∈ qsRev, q < s1.gates.length) ∧
      (∀ i ∈ v, i < s1.gates.length) ∧
      s1.gates.length ≤ st.gates.length + k * (2 * m + 1 + m * (2 * m + 1)) ∧
      (∀ q ∈ qsRev, stDeg s1 q ≤ (k + 1) * (d₀ + m + 1)) ∧
      (∀ i ∈ v, stDeg s1 i ≤ (k + 1) * (d₀ + m + 1)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨stExt_refl _, rfl, hs_len, by simp, hs, by simp, by simp, fun i hi => ?_⟩
      exact (hds i hi).trans (by nlinarith)
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have ih_res := ih hk_le
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hcur : (List.range k).foldl qStep ([], s, st) with ⟨qs, v, sCur⟩
      rw [hcur] at ih_res
      obtain ⟨hse, hqlen, hvlen, hqlt, hvlt, hslen, hqdeg, hvdeg⟩ := ih_res
      simp only [qStep]
      have hdot := emitDot_struct r v sCur
        (fun i hi => lt_of_lt_of_le (hr i hi) hse.length_le) hvlt
        d₀ ((k + 1) * (d₀ + m + 1))
        (fun i hi => by rw [stDeg_of_stExt hse (hr i hi)]; exact hdr i hi) hvdeg
      rcases hdot_eq : emitDot r v sCur with ⟨q, s1⟩
      rw [hdot_eq] at hdot
      have hzip_le : (r.zip v).length ≤ m := by rw [List.length_zip]; omega
      have hmv := emitMatVec_struct M' v s1
        (fun row hrow i hi => lt_of_lt_of_le (hM' row hrow i hi) (stExt_trans hse hdot.1).length_le)
        (fun j hj => lt_of_lt_of_le (hvlt j hj) hdot.1.length_le)
        d₀ ((k + 1) * (d₀ + m + 1)) m hM'_row
        (fun row hrow i hi => by
          rw [stDeg_of_stExt (stExt_trans hse hdot.1) (hM' row hrow i hi)]
          exact hdM' row hrow i hi)
        (fun j hj => by rw [stDeg_of_stExt hdot.1 (hvlt j hj)]; exact hvdeg j hj)
      rcases hmv_eq : emitMatVec M' v s1 with ⟨vNext, s2⟩
      rw [hmv_eq] at hmv
      have hs12 : StExt sCur s2 := stExt_trans hdot.1 hmv.1
      refine ⟨stExt_trans hse hs12, by simp [hqlen], by rw [hmv.2.1, hM'_len], ?_, hmv.2.2.1, ?_, ?_, ?_⟩
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact lt_of_lt_of_le hdot.2.1 hmv.1.length_le
        · exact lt_of_lt_of_le (hqlt q' hq') hs12.length_le
      · have hs1_le : s1.gates.length ≤ sCur.gates.length + 2 * m + 1 := by
          rw [hdot.2.2.1]; omega
        have hmin_le : min m v.length ≤ m := min_le_left _ _
        have hs2_le : s2.gates.length ≤ s1.gates.length + m * (2 * m + 1) := by
          refine hmv.2.2.2.1.trans ?_
          rw [hM'_len]
          nlinarith
        have hstep_mul : (k + 1) * (2 * m + 1 + m * (2 * m + 1)) =
            k * (2 * m + 1 + m * (2 * m + 1)) + (2 * m + 1 + m * (2 * m + 1)) := by
          ring
        linarith
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · rw [stDeg_of_stExt hmv.1 hdot.2.1]
          refine hdot.2.2.2.trans ?_
          have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + m + 1) := by nlinarith
          rw [max_eq_right h1]
          have h2 : (k + 2) * (d₀ + m + 1) = (k + 1) * (d₀ + m + 1) + (d₀ + m + 1) := by ring
          linarith
        · rw [stDeg_of_stExt hs12 (hqlt q' hq')]
          exact (hqdeg q' hq').trans (by nlinarith)
      · intro i hi
        refine (hmv.2.2.2.2 i hi).trans ?_
        have hmin : min m v.length ≤ m := min_le_left _ _
        have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + m + 1) := by nlinarith
        rw [max_eq_right h1]
        have h2 : (k + 2) * (d₀ + m + 1) = (k + 1) * (d₀ + m + 1) + (d₀ + m + 1) := by ring
        linarith
  have hq_all := hqfold m le_rfl
  rcases hq_eq : (List.range m).foldl qStep ([], s, st) with ⟨qsRev, v_unused, st1⟩
  rw [hq_eq] at hq_all
  obtain ⟨hst1_ext, hqs_len, _, hqs_lt, _, hst1_len, hqs_deg, _⟩ := hq_all
  -- Note c.head? is `some c0` since c.length = m + 1 ≥ 1
  rcases c with _ | ⟨c0, cRest⟩
  · simp at hc_len
  simp only [List.head?_cons]
  have hc0_lt : c0 < st1.gates.length := lt_of_lt_of_le (hc c0 List.mem_cons_self) hst1_ext.length_le
  have hc0_deg : stDeg st1 c0 ≤ dC := by
    rw [stDeg_of_stExt hst1_ext (hc c0 List.mem_cons_self)]
    exact hdc c0 List.mem_cons_self
  -- Step 2: fold over List.range (m + 1)
  set qs := qsRev.reverse
  have hqs_lt' : ∀ q ∈ qs, q < st1.gates.length := fun q hq => hqs_lt q (List.mem_reverse.1 hq)
  have hqs_deg' : ∀ q ∈ qs, stDeg st1 q ≤ (m + 1) * (d₀ + m + 1) := fun q hq =>
    hqs_deg q (List.mem_reverse.1 hq)
  let cStep : List ℕ × SLPState n → ℕ → List ℕ × SLPState n := fun acc idx0 =>
    let l := idx0 + 1
    let sCur := acc.2
    let (t1, s1) := if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur)
      else emitConst 0 sCur
    let (ac, s2) := emitMul a ((c0 :: cRest).getD (l - 1) 0) s1
    let (base, s3) := emitSub t1 ac s2
    let (res, s4) := if l ≥ 2 then
        (List.range (l - 1)).foldl
          (fun (inAcc : ℕ × SLPState n) j =>
            let qIdx := qs.getD (l - 2 - j) 0
            let cIdx := (c0 :: cRest).getD j 0
            let (prodIdx, sA) := emitMul qIdx cIdx inAcc.2
            emitSub inAcc.1 prodIdx sA)
          (base, s3)
      else (base, s3)
    (acc.1 ++ [res], s4)
  have hcfold : ∀ k, k ≤ m + 1 →
      let (out, stFin) := (List.range k).foldl cStep ([], st1)
      StExt st1 stFin ∧ out.length = k ∧
      (∀ idx ∈ out, idx < stFin.gates.length) ∧
      stFin.gates.length ≤ st1.gates.length + k * (2 * m + 4) ∧
      (∀ idx ∈ out, stDeg stFin idx ≤ dC + (m + 1) * (d₀ + m + 1) + m + 5) := by
    intro k hk
    induction k with
    | zero => exact ⟨stExt_refl _, rfl, by simp, by simp, by simp⟩
    | succ k ih =>
      have hk_le : k ≤ m + 1 := Nat.le_of_succ_le hk
      have ih_res := ih hk_le
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hacc_eq : (List.range k).foldl cStep ([], st1) with ⟨out, sCur⟩
      rw [hacc_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hsc_ext, hout_len, hout_lt, hsc_len, hout_deg⟩ := ih_res
      simp only [cStep, berkowitzInStep_eq]
      set l := k + 1
      have ht1_spec : ∀ p : ℕ × SLPState n,
          p = (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur) else emitConst 0 sCur) →
          StExt sCur p.2 ∧ p.1 < p.2.gates.length ∧
          stDeg p.2 p.1 ≤ dC ∧ p.2.gates.length ≤ sCur.gates.length + 1 := by
        intro p hp
        subst hp
        by_cases hlt : l < (c0 :: cRest).length
        · rw [if_pos hlt]
          have hmem : (c0 :: cRest).getD l 0 ∈ c0 :: cRest := by
            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
          refine ⟨stExt_refl _, lt_of_lt_of_le (hc _ hmem) (stExt_trans hst1_ext hsc_ext).length_le,
            ?_, Nat.le_succ _⟩
          rw [stDeg_of_stExt (stExt_trans hst1_ext hsc_ext) (hc _ hmem)]
          exact hdc _ hmem
        · rw [if_neg hlt]
          have hcs := emitConst_struct 0 sCur
          exact ⟨hcs.1, hcs.2.1, by rw [hcs.2.2.2]; exact hdC, by omega⟩
      generalize ht1_eq : (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur)
        else emitConst 0 sCur) = pt1
      have ht1_res := ht1_spec pt1 ht1_eq.symm
      rcases pt1 with ⟨t1, s1⟩; dsimp only
      dsimp only at ht1_res
      obtain ⟨hs1_ext, ht1_lt, ht1_deg, hs1_len⟩ := ht1_res
      have hlm1 : l - 1 < (c0 :: cRest).length := by omega
      have hcm1_mem : (c0 :: cRest).getD (l - 1) 0 ∈ (c0 :: cRest) := by
        rw [List.getD_eq_getElem _ _ hlm1]; exact List.getElem_mem hlm1
      have hs1_all : StExt st s1 := stExt_trans hst1_ext (stExt_trans hsc_ext hs1_ext)
      have ha_s1 : a < s1.gates.length := lt_of_lt_of_le ha hs1_all.length_le
      have hcm1_s1 : (c0 :: cRest).getD (l - 1) 0 < s1.gates.length :=
        lt_of_lt_of_le (hc _ hcm1_mem) hs1_all.length_le
      have hmul2 := emitMul_struct a ((c0 :: cRest).getD (l - 1) 0) s1
      generalize hmul2_eq : emitMul a ((c0 :: cRest).getD (l - 1) 0) s1 = pm2
      rcases pm2 with ⟨ac, s2⟩; dsimp only
      rw [hmul2_eq] at hmul2; dsimp only at hmul2
      obtain ⟨hs2e, hs2lt, hs2len, hs2deg⟩ := hmul2
      have ht1_s2 : t1 < s2.gates.length := lt_of_lt_of_le ht1_lt hs2e.length_le
      have hsub3 := emitSub_struct t1 ac s2
      generalize hsub3_eq : emitSub t1 ac s2 = ps3; rcases ps3 with ⟨base, s3⟩; dsimp only
      rw [hsub3_eq] at hsub3; dsimp only at hsub3
      obtain ⟨hs3e, hs3lt, hs3len, hs3deg⟩ := hsub3
      have hbase_deg : stDeg s3 base ≤ max dC (d₀ + dC) + 1 := by
        rw [hs3deg, stDeg_of_stExt hs2e ht1_lt, hs2deg,
          stDeg_of_stExt hs1_all ha, stDeg_of_stExt hs1_all (hc _ hcm1_mem)]
        have hda' := hda
        have hdc' := hdc _ hcm1_mem
        refine Nat.add_le_add_right (max_le (le_trans ht1_deg (le_max_left _ _)) ?_) 1
        exact le_trans (Nat.add_le_add hda' hdc') (le_max_right _ _)
      have hs13 : StExt sCur s3 := stExt_trans hs1_ext (stExt_trans hs2e hs3e)
      have hres_inv : ∀ pr : ℕ × SLPState n,
          pr = (if l ≥ 2 then (List.range (l - 1)).foldl (berkowitzInStep qs (c0 :: cRest) l) (base, s3)
            else (base, s3)) →
          StExt s3 pr.2 ∧ pr.1 < pr.2.gates.length ∧
          pr.2.gates.length ≤ s3.gates.length + 2 * m ∧
          stDeg pr.2 pr.1 ≤ dC + (m + 1) * (d₀ + m + 1) + m + 5 := by
        intro pr hpr
        subst hpr
        have hm_bound : d₀ ≤ (m + 1) * (d₀ + m + 1) := by
          calc d₀ ≤ 1 * (d₀ + m + 1) := by omega
            _ ≤ (m + 1) * (d₀ + m + 1) := Nat.mul_le_mul_right _ (by omega)
        set Mbig := (m + 1) * (d₀ + m + 1)
        have hmax : max dC (d₀ + dC) ≤ Mbig + dC := max_le (by omega) (by omega)
        have hbase_deg' : stDeg s3 base ≤ Mbig + dC + 1 := hbase_deg.trans (by omega)
        by_cases hl2 : l ≥ 2
        · rw [if_pos hl2]
          have hin_res := berkowitzInStep_struct qs (c0 :: cRest) l base s3 st1 st m d₀ dC
            (stExt_trans hsc_ext hs13) hst1_ext (by simp [qs, hqs_len]) (by omega) hc_len
            hqs_lt' hqs_deg' hc hdc hs3lt hbase_deg' (l - 1) le_rfl
          dsimp only at hin_res
          have h2t : 2 * (l - 1) ≤ 2 * m := by omega
          refine ⟨hin_res.1, hin_res.2.1, hin_res.2.2.1.trans (by omega), ?_⟩
          have hd := hin_res.2.2.2
          dsimp only [Mbig] at hd ⊢
          omega
        · rw [if_neg hl2]; dsimp only
          refine ⟨stExt_refl _, hs3lt, Nat.le_add_right _ _, ?_⟩
          have hd := hbase_deg'
          dsimp only [Mbig] at hd ⊢
          omega
      generalize hres_eq : (if l ≥ 2 then
          (List.range (l - 1)).foldl (berkowitzInStep qs (c0 :: cRest) l) (base, s3)
        else (base, s3)) = pres
      have hres_got := hres_inv pres hres_eq.symm
      rcases pres with ⟨rIdx, s4⟩; dsimp only
      dsimp only at hres_got
      rcases hres_got with ⟨hs34_ext, hres_lt, hs4_len, hres_deg⟩
      have hs_step : StExt sCur s4 := stExt_trans hs13 hs34_ext
      refine ⟨stExt_trans hsc_ext hs_step, by simp [hout_len, l], ?_, ?_, ?_⟩
      · intro idx hidx
        rcases List.mem_append.1 hidx with hidx | hidx
        · exact lt_of_lt_of_le (hout_lt idx hidx) hs_step.length_le
        · rw [List.mem_singleton.1 hidx]; exact hres_lt
      · have hs3_le : s3.gates.length ≤ sCur.gates.length + 3 := by omega
        have htot : s4.gates.length ≤ sCur.gates.length + (2 * m + 4) := by omega
        have hmul : (k + 1) * (2 * m + 4) = k * (2 * m + 4) + (2 * m + 4) := by ring
        rw [hmul]
        omega
      · intro idx hidx
        rcases List.mem_append.1 hidx with hidx | hidx
        · rw [stDeg_of_stExt hs_step (hout_lt idx hidx)]; exact hout_deg idx hidx
        · rw [List.mem_singleton.1 hidx]; exact hres_deg
  have hc_all := hcfold (m + 1) le_rfl
  rcases hc_eq : (List.range (m + 1)).foldl cStep ([], st1) with ⟨cTail, st3⟩
  rw [hc_eq] at hc_all
  obtain ⟨hst3_ext, htail_len, htail_lt, hst3_len, htail_deg⟩ := hc_all
  rw [hq_eq]
  dsimp only
  rw [hc_eq]
  dsimp only
  refine ⟨stExt_trans hst1_ext hst3_ext, by simp [htail_len, m], ?_, ?_, ?_⟩
  · intro idx hidx
    rcases List.mem_cons.1 hidx with rfl | hidx
    · exact lt_of_lt_of_le hc0_lt hst3_ext.length_le
    · exact htail_lt idx hidx
  · have hq_bound := berkowitz_gate_bound m
    linarith
  · intro idx hidx
    rcases List.mem_cons.1 hidx with rfl | hidx
    · rw [stDeg_of_stExt hst3_ext hc0_lt]
      exact hc0_deg.trans (by omega)
    · exact htail_deg idx hidx

theorem emitMatVec_ext {n : ℕ} (M : List (List ℕ)) (v : List ℕ) (st : SLPState n) :
    StExt st (emitMatVec M v st).2 ∧ (emitMatVec M v st).1.length = M.length ∧
    (∀ idx ∈ (emitMatVec M v st).1, idx < (emitMatVec M v st).2.gates.length) := by
  unfold emitMatVec
  have hfold : ∀ (rows : List (List ℕ)) (acc : List ℕ) (sAcc : SLPState n),
      (∀ i ∈ acc, i < sAcc.gates.length) →
      let res := rows.foldl (fun (acc : List ℕ × SLPState n) row =>
        let (d, s1) := emitDot row v acc.2
        (acc.1 ++ [d], s1)) (acc, sAcc)
      StExt sAcc res.2 ∧ res.1.length = acc.length + rows.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) := by
    intro rows
    induction rows with
    | nil => intro acc sAcc hacc; exact ⟨stExt_refl _, by simp, hacc⟩
    | cons row rows ih =>
      intro acc sAcc hacc
      simp only [List.foldl_cons]
      obtain ⟨hde, hdlt⟩ := emitDot_ext row v sAcc
      have hacc1 : ∀ i ∈ acc ++ [(emitDot row v sAcc).1],
          i < (emitDot row v sAcc).2.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hde.length_le
        · rw [List.mem_singleton.1 hi]; exact hdlt
      have ih_res := ih (acc ++ [(emitDot row v sAcc).1]) (emitDot row v sAcc).2 hacc1
      refine ⟨stExt_trans hde ih_res.1, ?_, ih_res.2.2⟩
      rw [ih_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have res := hfold M [] st (by simp)
  exact ⟨res.1, by simpa using res.2.1, res.2.2⟩

private theorem sum_map_zip_eq {R : Type*} [CommRing R] {m : ℕ} (f g : ℕ → R)
    (l₁ l₂ : List ℕ) (hl₁ : l₁.length = m) (hl₂ : l₂.length = m) :
    ((l₁.zip l₂).map fun p => f p.1 * g p.2).sum =
      ∑ i : Fin m, f (l₁.getD i 0) * g (l₂.getD i 0) := by
  induction m generalizing l₁ l₂ with
  | zero =>
    obtain rfl : l₁ = [] := List.length_eq_zero_iff.mp hl₁
    obtain rfl : l₂ = [] := List.length_eq_zero_iff.mp hl₂
    simp
  | succ m ih =>
    cases l₁ with
    | nil => simp at hl₁
    | cons a l₁ =>
      cases l₂ with
      | nil => simp at hl₂
      | cons b l₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at hl₁ hl₂
        rw [List.zip_cons_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
        rw [ih l₁ l₂ hl₁ hl₂]

private theorem berkowitzInStep_eval {n m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (qs cList : List ℕ) (l base : ℕ)
    (s3 st1 st : SLPState n) (x : Fin n → R) (qFun : ℕ → R)
    (hs3_st1 : StExt st1 s3) (hst1_st : StExt st st1)
    (hqs_len : qs.length = m) (hl_le : l ≤ m + 1) (hc_len : cList.length = m + 1)
    (hqs_lt : ∀ q ∈ qs, q < st1.gates.length)
    (hqs_val : ∀ k, k < m → stVal st1 x (qs.getD k 0) = qFun k)
    (hc_lt : ∀ c ∈ cList, c < st.gates.length)
    (hc_val : ∀ j : ℕ, j < m + 1 →
      stVal st x (cList.getD j 0) = (M.submatrix Fin.succ Fin.succ).charpoly.coeff (m - j))
    (hbase_lt : base < s3.gates.length) :
    ∀ t, t ≤ l - 1 →
      let res := (List.range t).foldl (berkowitzInStep qs cList l) (base, s3)
      StExt s3 res.2 ∧ res.1 < res.2.gates.length ∧
      stVal res.2 x res.1 = stVal s3 x base -
        ∑ j ∈ Finset.range t, (M.submatrix Fin.succ Fin.succ).charpoly.coeff (m - j) * qFun (l - 2 - j) := by
  intro t ht
  induction t with
  | zero => exact ⟨stExt_refl _, hbase_lt, by simp⟩
  | succ t iht =>
    have iht_res := iht (Nat.le_of_succ_le ht)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hin_eq : (List.range t).foldl (berkowitzInStep qs cList l) (base, s3) = p0
    rcases p0 with ⟨r0, sA0⟩; dsimp only
    rw [hin_eq] at iht_res; dsimp only at iht_res
    obtain ⟨hsA_ext, hr0_lt, hr0_val⟩ := iht_res
    dsimp only [berkowitzInStep]
    set qIdx := qs.getD (l - 2 - t) 0
    set cIdx := cList.getD t 0
    have hql : l - 2 - t < qs.length := by omega
    have hq_mem : qIdx ∈ qs := by
      dsimp only [qIdx]; rw [List.getD_eq_getElem _ _ hql]; exact List.getElem_mem hql
    have hcl : t < cList.length := by omega
    have hc_mem : cIdx ∈ cList := by
      dsimp only [cIdx]; rw [List.getD_eq_getElem _ _ hcl]; exact List.getElem_mem hcl
    have hsA0_st1 : StExt st1 sA0 := stExt_trans hs3_st1 hsA_ext
    have hsA0_st : StExt st sA0 := stExt_trans hst1_st hsA0_st1
    have hp := emitMul_struct qIdx cIdx sA0
    generalize hp_eq : emitMul qIdx cIdx sA0 = p1; rcases p1 with ⟨prodIdx, sA⟩; dsimp only
    rw [hp_eq] at hp; dsimp only at hp
    obtain ⟨hp_ext, _, _, _⟩ := hp
    have hs' := emitSub_struct r0 prodIdx sA
    generalize hs'_eq : emitSub r0 prodIdx sA = p2; rcases p2 with ⟨r1, s4⟩; dsimp only
    rw [hs'_eq] at hs'; dsimp only at hs'
    obtain ⟨hs_ext, hs_lt, _, _⟩ := hs'
    refine ⟨stExt_trans hsA_ext (stExt_trans hp_ext hs_ext), hs_lt, ?_⟩
    have hsub_ev := emitSub_eval r0 prodIdx sA x
    rw [hs'_eq] at hsub_ev; dsimp only at hsub_ev
    have hmul_ev := emitMul_eval qIdx cIdx sA0 x
    rw [hp_eq] at hmul_ev; dsimp only at hmul_ev
    rw [hsub_ev, stVal_of_stExt hp_ext x hr0_lt, hr0_val, hmul_ev]
    have hqv : stVal sA0 x qIdx = qFun (l - 2 - t) := by
      dsimp only [qIdx]
      rw [stVal_of_stExt hsA0_st1 x (hqs_lt _ hq_mem), hqs_val (l - 2 - t) (by omega)]
    have hcv : stVal sA0 x cIdx = (M.submatrix Fin.succ Fin.succ).charpoly.coeff (m - t) := by
      dsimp only [cIdx]
      rw [stVal_of_stExt hsA0_st x (hc_lt _ hc_mem), hc_val t (by omega)]
    rw [hqv, hcv, Finset.sum_range_succ, mul_comm (qFun (l - 2 - t)) _]
    ring

theorem emitBerkowitzStep_eval {n m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (a : ℕ) (r s : List ℕ) (M' : List (List ℕ)) (c : List ℕ) (st : SLPState n)
    (ha : a < st.gates.length) (hr : ∀ i ∈ r, i < st.gates.length)
    (hs : ∀ i ∈ s, i < st.gates.length) (hM' : ∀ row ∈ M', ∀ i ∈ row, i < st.gates.length)
    (hc : ∀ i ∈ c, i < st.gates.length)
    (hr_len : r.length = m) (hs_len : s.length = m) (hM'_len : M'.length = m)
    (hM'_row : ∀ row ∈ M', row.length = m) (hc_len : c.length = m + 1)
    (x : Fin n → R)
    (ha_val : stVal st x a = M 0 0)
    (hr_val : ∀ j : Fin m, stVal st x (r.getD j 0) = M 0 j.succ)
    (hs_val : ∀ i : Fin m, stVal st x (s.getD i 0) = M i.succ 0)
    (hM'_val : ∀ i j : Fin m, stVal st x ((M'.getD i []).getD j 0) = M i.succ j.succ)
    (hc_val : ∀ j : ℕ, j < m + 1 →
      stVal st x (c.getD j 0) = (M.submatrix Fin.succ Fin.succ).charpoly.coeff (m - j)) :
    let (out, st') := emitBerkowitzStep a r s M' c st
    out.length = m + 2 ∧
    ∀ l : ℕ, l < m + 2 → stVal st' x (out.getD l 0) = M.charpoly.coeff (m + 1 - l) := by
  let Msub : Matrix (Fin m) (Fin m) R := M.submatrix Fin.succ Fin.succ
  let rVec : Fin m → R := fun j => M 0 j.succ
  let sVec : Fin m → R := fun i => M i.succ 0
  let qFun : ℕ → R := fun k => dotProduct rVec ((Msub ^ k) *ᵥ sVec)
  have hchar := charpoly_succ_eq_berkowitz M
  unfold emitBerkowitzStep
  rw [hr_len]
  set qStep : List ℕ × List ℕ × SLPState n → ℕ → List ℕ × List ℕ × SLPState n :=
    fun (qs, v, sCur) _ =>
      let (q, s1) := emitDot r v sCur
      let (vNext, s2) := emitMatVec M' v s1
      (q :: qs, vNext, s2)
  have hq_inv : ∀ k, k ≤ m →
      let (qsRev, v, s1) := (List.range k).foldl qStep ([], s, st)
      StExt st s1 ∧ qsRev.length = k ∧ v.length = m ∧
      (∀ q ∈ qsRev, q < s1.gates.length) ∧
      (∀ i ∈ v, i < s1.gates.length) ∧
      (∀ j : Fin m, stVal s1 x (v.getD j 0) = ((Msub ^ k) *ᵥ sVec) j) ∧
      (∀ j : ℕ, j < k → stVal s1 x (qsRev.reverse.getD j 0) = qFun j) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, pow_zero, Matrix.one_mulVec]
      exact ⟨stExt_refl _, rfl, hs_len, by simp, hs, hs_val, fun _ h => by omega⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hcur : (List.range k).foldl qStep ([], s, st) with ⟨qs, v, sCur⟩
      rw [hcur] at ih_res
      obtain ⟨hse, hqlen, hvlen, hqlt, hvlt, hv_val, hq_val⟩ := ih_res
      simp only [qStep]
      have hd := emitDot_ext r v sCur
      rcases hd_eq : emitDot r v sCur with ⟨q, s1⟩
      rw [hd_eq] at hd
      obtain ⟨hde, hdlt⟩ := hd
      have hmv := emitMatVec_ext M' v s1
      rcases hmv_eq : emitMatVec M' v s1 with ⟨vNext, s2⟩
      rw [hmv_eq] at hmv
      obtain ⟨hmve, hmvlen, hmvlt⟩ := hmv
      have hs12 : StExt sCur s2 := stExt_trans hde hmve
      have hr_sCur : ∀ i ∈ r, i < sCur.gates.length := fun i hi => lt_of_lt_of_le (hr i hi) hse.length_le
      have hM'_s1 : ∀ row ∈ M', ∀ i ∈ row, i < s1.gates.length := fun row hrow i hi =>
        lt_of_lt_of_le (hM' row hrow i hi) (stExt_trans hse hde).length_le
      have hv_s1 : ∀ j ∈ v, j < s1.gates.length := fun j hj => lt_of_lt_of_le (hvlt j hj) hde.length_le
      refine ⟨stExt_trans hse hs12, by simp [hqlen], by rw [hmvlen, hM'_len], ?_, hmvlt, ?_, ?_⟩
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact lt_of_lt_of_le hdlt hmve.length_le
        · exact lt_of_lt_of_le (hqlt q' hq') hs12.length_le
      · intro j
        have hev := emitMatVec_eval M' v s1 hM'_s1 hv_s1 x
        rw [hmv_eq] at hev
        have hj_lt : (j : ℕ) < vNext.length := by rw [hmvlen, hM'_len]; exact j.2
        have hj_M : (j : ℕ) < M'.length := by rw [hM'_len]; exact j.2
        have hmap1 : stVal s2 x (vNext.getD j 0) = (vNext.map (stVal s2 x)).getD j 0 := by
          rw [List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ (by simp [hj_lt]),
            List.getElem_map]
        have hmap2 : (M'.map fun row =>
            ((row.zip v).map fun p => stVal s1 x p.1 * stVal s1 x p.2).sum).getD j 0 =
            (((M'[j.1]'hj_M).zip v).map fun p => stVal s1 x p.1 * stVal s1 x p.2).sum := by
          rw [List.getD_eq_getElem _ _ (by simp [hj_M]), List.getElem_map]
        rw [hmap1, hev, hmap2, pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        have hrow_len : (M'[j.1]'hj_M).length = m := hM'_row _ (List.getElem_mem hj_M)
        rw [sum_map_zip_eq (stVal s1 x) (stVal s1 x) (M'[j.1]'hj_M) v hrow_len hvlen]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hMij_mem : (M'[j.1]'hj_M).getD i 0 ∈ M'[j.1]'hj_M := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hMij_lt : (M'[j.1]'hj_M).getD i 0 < st.gates.length :=
          hM' _ (List.getElem_mem hj_M) _ hMij_mem
        have hMij_eq : (M'[j.1]'hj_M).getD i 0 = (M'.getD j []).getD i 0 := by
          rw [List.getD_eq_getElem _ _ hj_M]
        have hvi_mem : v.getD i 0 ∈ v := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [stVal_of_stExt (stExt_trans hse hde) x hMij_lt, hMij_eq, hM'_val j i]
        rw [stVal_of_stExt hde x (hvlt _ hvi_mem), hv_val i]
        rfl
      · intro j hj
        rw [List.reverse_cons]
        have hqrev_len : qs.reverse.length = k := by simp [hqlen]
        by_cases hjk : j < k
        · have hjr : j < qs.reverse.length := by omega
          rw [List.getD_append _ _ _ _ hjr]
          have hmem : qs.reverse.getD j 0 ∈ qs := by
            rw [List.getD_eq_getElem _ _ hjr]
            exact List.mem_reverse.1 (List.getElem_mem hjr)
          rw [stVal_of_stExt hs12 x (hqlt _ hmem)]
          exact hq_val j hjk
        · have hjk_eq : j = k := by omega
          subst hjk_eq
          rw [List.getD_append_right _ _ _ _ (by omega), hqrev_len, Nat.sub_self,
            List.getD_cons_zero]
          have hdot_ev := emitDot_eval r v sCur hr_sCur hvlt x
          rw [hd_eq] at hdot_ev
          rw [stVal_of_stExt hmve x hdlt, hdot_ev]
          rw [sum_map_zip_eq (stVal sCur x) (stVal sCur x) r v hr_len hvlen]
          simp only [qFun, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hri_mem : r.getD i 0 ∈ r := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hvi_mem : v.getD i 0 ∈ v := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          rw [stVal_of_stExt hse x (hr _ hri_mem), hr_val i, hv_val i]
  have hq_all := hq_inv m le_rfl
  rcases hq_eq : (List.range m).foldl qStep ([], s, st) with ⟨qsRev, v_unused, st1⟩
  rw [hq_eq] at hq_all
  obtain ⟨hst1_ext, hqs_len, _, hqs_lt, _, _, hqs_val⟩ := hq_all
  rcases c with _ | ⟨c0, cRest⟩
  · simp at hc_len
  simp only [List.head?_cons]
  have hc0_lt : c0 < st1.gates.length :=
    lt_of_lt_of_le (hc c0 List.mem_cons_self) hst1_ext.length_le
  set qs := qsRev.reverse
  have hqs_lt' : ∀ q ∈ qs, q < st1.gates.length := fun q hq => hqs_lt q (List.mem_reverse.1 hq)
  let cStep : List ℕ × SLPState n → ℕ → List ℕ × SLPState n := fun acc idx0 =>
    let l := idx0 + 1
    let sCur := acc.2
    let (t1, s1) := if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur)
      else emitConst 0 sCur
    let (ac, s2) := emitMul a ((c0 :: cRest).getD (l - 1) 0) s1
    let (base, s3) := emitSub t1 ac s2
    let (res, s4) := if l ≥ 2 then
        (List.range (l - 1)).foldl
          (fun (inAcc : ℕ × SLPState n) j =>
            let qIdx := qs.getD (l - 2 - j) 0
            let cIdx := (c0 :: cRest).getD j 0
            let (prodIdx, sA) := emitMul qIdx cIdx inAcc.2
            emitSub inAcc.1 prodIdx sA)
          (base, s3)
      else (base, s3)
    (acc.1 ++ [res], s4)
  have hcfold : ∀ k, k ≤ m + 1 →
      let (out, stFin) := (List.range k).foldl cStep ([], st1)
      StExt st1 stFin ∧ out.length = k ∧
      (∀ idx ∈ out, idx < stFin.gates.length) ∧
      ∀ idx0 < k, stVal stFin x (out.getD idx0 0) = M.charpoly.coeff (m + 1 - (idx0 + 1)) := by
    intro k hk
    induction k with
    | zero => exact ⟨stExt_refl _, rfl, by simp, fun _ h => by omega⟩
    | succ k ih =>
      have hk_le : k ≤ m + 1 := Nat.le_of_succ_le hk
      have ih_res := ih hk_le
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hacc_eq : (List.range k).foldl cStep ([], st1) with ⟨out, sCur⟩
      rw [hacc_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hsc_ext, hout_len, hout_lt, hout_val⟩ := ih_res
      simp only [cStep, berkowitzInStep_eq]
      set l := k + 1
      have hst_sCur : StExt st sCur := stExt_trans hst1_ext hsc_ext
      have ht1_spec : ∀ p : ℕ × SLPState n,
          p = (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur) else emitConst 0 sCur) →
          StExt sCur p.2 ∧ p.1 < p.2.gates.length ∧
          stVal p.2 x p.1 = (Polynomial.X * Msub.charpoly).coeff (m + 1 - l) := by
        intro p hp
        subst hp
        by_cases hlt : l < (c0 :: cRest).length
        · rw [if_pos hlt]
          have hlt' : l < m + 1 := by omega
          have hmem : (c0 :: cRest).getD l 0 ∈ c0 :: cRest := by
            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
          refine ⟨stExt_refl _, lt_of_lt_of_le (hc _ hmem) hst_sCur.length_le, ?_⟩
          rw [stVal_of_stExt hst_sCur x (hc _ hmem), hc_val l hlt']
          have hsucc : m + 1 - l = (m - l) + 1 := by omega
          rw [hsucc, Polynomial.coeff_X_mul]
        · rw [if_neg hlt]
          have hcs := emitConst_struct 0 sCur
          refine ⟨hcs.1, hcs.2.1, ?_⟩
          rw [emitConst_eval, Int.cast_zero]
          have h0 : m + 1 - l = 0 := by omega
          rw [h0, Polynomial.coeff_X_mul_zero]
      generalize ht1_eq : (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur)
        else emitConst 0 sCur) = pt1
      have ht1_res := ht1_spec pt1 ht1_eq.symm
      rcases pt1 with ⟨t1, s1⟩; dsimp only
      dsimp only at ht1_res
      obtain ⟨hs1_ext, ht1_lt, ht1_val⟩ := ht1_res
      have hlm1 : l - 1 < (c0 :: cRest).length := by omega
      have hcm1_mem : (c0 :: cRest).getD (l - 1) 0 ∈ (c0 :: cRest) := by
        rw [List.getD_eq_getElem _ _ hlm1]; exact List.getElem_mem hlm1
      have hs1_all : StExt st s1 := stExt_trans hst_sCur hs1_ext
      have hmul2 := emitMul_struct a ((c0 :: cRest).getD (l - 1) 0) s1
      generalize hmul2_eq : emitMul a ((c0 :: cRest).getD (l - 1) 0) s1 = pm2
      rcases pm2 with ⟨ac, s2⟩; dsimp only
      rw [hmul2_eq] at hmul2; dsimp only at hmul2
      obtain ⟨hs2e, hs2lt, _, _⟩ := hmul2
      have hsub3 := emitSub_struct t1 ac s2
      generalize hsub3_eq : emitSub t1 ac s2 = ps3; rcases ps3 with ⟨base, s3⟩; dsimp only
      rw [hsub3_eq] at hsub3; dsimp only at hsub3
      obtain ⟨hs3e, hs3lt, _, _⟩ := hsub3
      have hbase_val : stVal s3 x base =
          ((Polynomial.X - Polynomial.C (M 0 0)) * Msub.charpoly).coeff (m + 1 - l) := by
        have hac_val : stVal s2 x ac = M 0 0 * Msub.charpoly.coeff (m + 1 - l) := by
          have := emitMul_eval a ((c0 :: cRest).getD (l - 1) 0) s1 x
          rw [hmul2_eq] at this
          rw [this, stVal_of_stExt hs1_all x ha, ha_val,
            stVal_of_stExt hs1_all x (hc _ hcm1_mem), hc_val (l - 1) (by omega)]
          have : m - (l - 1) = m + 1 - l := by omega
          rw [this]
        have hsub_ev := emitSub_eval t1 ac s2 x
        rw [hsub3_eq] at hsub_ev
        rw [hsub_ev, stVal_of_stExt hs2e x ht1_lt, ht1_val, hac_val]
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hcoeff_sum_lemma : ∀ (s : Finset ℕ) (f : ℕ → R[X]) (d : ℕ),
          (∑ u ∈ s, f u).coeff d = ∑ u ∈ s, (f u).coeff d := fun s f d => by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hsum_coeff : (∑ u ∈ Finset.range m, Polynomial.X ^ (m - 1 - u) *
            Polynomial.C (∑ j ∈ Finset.range (u + 1), Msub.charpoly.coeff (m - j) * qFun (u - j))).coeff
            (m + 1 - l) =
          if l ≥ 2 then ∑ j ∈ Finset.range (l - 1), Msub.charpoly.coeff (m - j) * qFun (l - 2 - j)
          else 0 := by
        rw [hcoeff_sum_lemma]
        by_cases hl2 : l ≥ 2
        · simp only [hl2, ↓reduceIte]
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
        · simp only [hl2, ↓reduceIte]
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [Finset.mem_range] at hu
          rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
          have hne' : ¬ (m + 1 - l = m - 1 - u) := by omega
          simp [hne']
      have hchar_eq : (fun i j => M i.succ j.succ) = Msub := rfl
      have hchar' : M.charpoly = (Polynomial.X - Polynomial.C (M 0 0)) * Msub.charpoly -
          ∑ u ∈ Finset.range m, Polynomial.X ^ (m - 1 - u) *
            Polynomial.C (∑ j ∈ Finset.range (u + 1), Msub.charpoly.coeff (m - j) * qFun (u - j)) := by
        simpa only [hchar_eq] using hchar
      have hs13 : StExt sCur s3 := stExt_trans hs1_ext (stExt_trans hs2e hs3e)
      have hres_inv : ∀ pr : ℕ × SLPState n,
          pr = (if l ≥ 2 then (List.range (l - 1)).foldl (berkowitzInStep qs (c0 :: cRest) l) (base, s3)
            else (base, s3)) →
          StExt s3 pr.2 ∧ pr.1 < pr.2.gates.length ∧
          stVal pr.2 x pr.1 = M.charpoly.coeff (m + 1 - l) := by
        intro pr hpr
        subst hpr
        by_cases hl2 : l ≥ 2
        · rw [if_pos hl2]
          have hin_res := berkowitzInStep_eval M qs (c0 :: cRest) l base s3 st1 st x qFun
            (stExt_trans hsc_ext hs13) hst1_ext (by simp [qs, hqs_len]) (by omega) hc_len
            hqs_lt' hqs_val hc hc_val hs3lt (l - 1) le_rfl
          dsimp only at hin_res
          refine ⟨hin_res.1, hin_res.2.1, ?_⟩
          rw [hin_res.2.2, hbase_val, hchar', Polynomial.coeff_sub, hsum_coeff, if_pos hl2]
        · rw [if_neg hl2]
          refine ⟨stExt_refl _, hs3lt, ?_⟩
          rw [hbase_val, hchar', Polynomial.coeff_sub, hsum_coeff, if_neg hl2, sub_zero]
      generalize hres_eq : (if l ≥ 2 then
          (List.range (l - 1)).foldl (berkowitzInStep qs (c0 :: cRest) l) (base, s3)
        else (base, s3)) = pres
      have hres_got := hres_inv pres hres_eq.symm
      rcases pres with ⟨rIdx, s4⟩; dsimp only
      dsimp only at hres_got
      rcases hres_got with ⟨hs34_ext, hres_lt, hres_val⟩
      have hs_step : StExt sCur s4 := stExt_trans hs13 hs34_ext
      refine ⟨stExt_trans hsc_ext hs_step, by simp [hout_len, l], ?_, ?_⟩
      · intro idx hidx
        rcases List.mem_append.1 hidx with hidx | hidx
        · exact lt_of_lt_of_le (hout_lt idx hidx) hs_step.length_le
        · rw [List.mem_singleton.1 hidx]; exact hres_lt
      · intro idx0 hidx0
        by_cases hk0 : idx0 < k
        · have hmem : out.getD idx0 0 ∈ out := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          rw [List.getD_append _ _ _ _ (by omega), stVal_of_stExt hs_step x (hout_lt _ hmem)]
          exact hout_val idx0 hk0
        · have heq : idx0 = k := by omega
          subst heq
          rw [List.getD_append_right _ _ _ _ (by omega), hout_len, Nat.sub_self, List.getD_cons_zero]
          exact hres_val
  have hc_all := hcfold (m + 1) le_rfl
  rcases hc_eq : (List.range (m + 1)).foldl cStep ([], st1) with ⟨cTail, st3⟩
  rw [hc_eq] at hc_all; try dsimp only at hc_all
  obtain ⟨hst3_ext, htail_len, _, htail_val⟩ := hc_all
  rw [hq_eq]; dsimp only
  rw [hc_eq]; dsimp only
  refine ⟨by simp [htail_len], ?_⟩
  intro l hl
  cases l with
  | zero =>
    rw [List.getD_cons_zero, Nat.sub_zero, stVal_of_stExt (stExt_trans hst1_ext hst3_ext) x
      (hc c0 List.mem_cons_self)]
    have hc0_eq : c0 = (c0 :: cRest).getD 0 0 := rfl
    rw [hc0_eq, hc_val 0 (by omega), Nat.sub_zero]
    have hchar_eq : (fun i j => M i.succ j.succ) = Msub := rfl
    have hchar' : M.charpoly = (Polynomial.X - Polynomial.C (M 0 0)) * Msub.charpoly -
        ∑ u ∈ Finset.range m, Polynomial.X ^ (m - 1 - u) *
          Polynomial.C (∑ j ∈ Finset.range (u + 1), Msub.charpoly.coeff (m - j) * qFun (u - j)) := by
      simpa only [hchar_eq] using hchar
    change Msub.charpoly.coeff m = M.charpoly.coeff (m + 1)
    rw [hchar', Polynomial.coeff_sub]
    have hcoeff_sum_lemma : ∀ (s : Finset ℕ) (f : ℕ → R[X]) (d : ℕ),
        (∑ u ∈ s, f u).coeff d = ∑ u ∈ s, (f u).coeff d := fun s f d => by
      induction s using Finset.induction with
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
        rw [Matrix.charpoly_natDegree_eq_dim]
        simp
      · rw [not_nontrivial_iff_subsingleton] at hnt
        exact Subsingleton.elim _ _
    rw [hsum0, sub_zero, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, hdeg_le, mul_zero, sub_zero]
  | succ l' =>
    rw [List.getD_cons_succ]
    have hl' : l' < m + 1 := by omega
    exact htail_val l' hl'

private theorem splitMat_struct {n m : ℕ} (M : List (List ℕ)) (z : ℕ) (st : SLPState n)
    (hz : z < st.gates.length)
    (hM_len : M.length = m + 1) (hM_row : ∀ row ∈ M, row.length = m + 1)
    (hM_lt : ∀ row ∈ M, ∀ i ∈ row, i < st.gates.length)
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hz_deg : stDeg st z ≤ d₀)
    (hM_deg : ∀ row ∈ M, ∀ i ∈ row, stDeg st i ≤ d₀) :
    let (a, r, s, M') := splitMat M z
    a < st.gates.length ∧ stDeg st a ≤ d₀ ∧
    r.length = m ∧ (∀ i ∈ r, i < st.gates.length) ∧ (∀ i ∈ r, stDeg st i ≤ d₀) ∧
    s.length = m ∧ (∀ i ∈ s, i < st.gates.length) ∧ (∀ i ∈ s, stDeg st i ≤ d₀) ∧
    M'.length = m ∧ (∀ row ∈ M', row.length = m) ∧
    (∀ row ∈ M', ∀ i ∈ row, i < st.gates.length) ∧
    (∀ row ∈ M', ∀ i ∈ row, stDeg st i ≤ d₀) := by
  rcases M with _ | ⟨row0, rest⟩
  · simp at hM_len
  simp only [splitMat]
  have hrow0_len : row0.length = m + 1 := hM_row row0 List.mem_cons_self
  have hrest_len : rest.length = m := by simpa using hM_len
  have ha_mem : row0.getD 0 z ∈ row0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  refine ⟨hM_lt row0 List.mem_cons_self _ ha_mem, hM_deg row0 List.mem_cons_self _ ha_mem,
    by simp [hrow0_len], ?_, ?_, by simp [hrest_len], ?_, ?_, by simp [hrest_len], ?_, ?_, ?_⟩
  · intro i hi
    exact hM_lt row0 List.mem_cons_self _ (List.mem_of_mem_drop hi)
  · intro i hi
    exact hM_deg row0 List.mem_cons_self _ (List.mem_of_mem_drop hi)
  · intro i hi
    rcases List.mem_map.1 hi with ⟨row, hrow, rfl⟩
    have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
    have hmem : row.getD 0 z ∈ row := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact hM_lt row (List.mem_cons_of_mem _ hrow) _ hmem
  · intro i hi
    rcases List.mem_map.1 hi with ⟨row, hrow, rfl⟩
    have hrl := hM_row row (List.mem_cons_of_mem _ hrow)
    have hmem : row.getD 0 z ∈ row := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact hM_deg row (List.mem_cons_of_mem _ hrow) _ hmem
  · intro row' hrow'
    rcases List.mem_map.1 hrow' with ⟨row, hrow, rfl⟩
    simp [hM_row row (List.mem_cons_of_mem _ hrow)]
  · intro row' hrow' i hi
    rcases List.mem_map.1 hrow' with ⟨row, hrow, rfl⟩
    exact hM_lt row (List.mem_cons_of_mem _ hrow) _ (List.mem_of_mem_drop hi)
  · intro row' hrow' i hi
    rcases List.mem_map.1 hrow' with ⟨row, hrow, rfl⟩
    exact hM_deg row (List.mem_cons_of_mem _ hrow) _ (List.mem_of_mem_drop hi)

private theorem splitMat_eval {n m : ℕ} {R : Type*} [CommRing R]
    (Mat : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (M : List (List ℕ)) (z : ℕ) (st : SLPState n)
    (hM_len : M.length = m + 1) (hM_row : ∀ row ∈ M, row.length = m + 1)
    (x : Fin n → R) (hM_val : ∀ i j : Fin (m + 1), stVal st x ((M.getD i []).getD j 0) = Mat i j) :
    let (a, r, s, M') := splitMat M z
    stVal st x a = Mat 0 0 ∧
    (∀ j : Fin m, stVal st x (r.getD j 0) = Mat 0 j.succ) ∧
    (∀ i : Fin m, stVal st x (s.getD i 0) = Mat i.succ 0) ∧
    (∀ i j : Fin m, stVal st x ((M'.getD i []).getD j 0) = Mat i.succ j.succ) := by
  rcases M with _ | ⟨row0, rest⟩
  · simp at hM_len
  simp only [splitMat]
  have hrow0_len : row0.length = m + 1 := hM_row row0 List.mem_cons_self
  have hrest_len : rest.length = m := by simpa using hM_len
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hM_val 0 0
    have hM_pos : 0 < (row0 :: rest).length := by rw [hM_len]; omega
    simp only [Fin.val_zero] at h ⊢
    rw [List.getD_eq_getElem _ _ hM_pos, List.getElem_cons_zero, List.getD_eq_getElem _ _ (by omega)] at h
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h
  · intro j
    have hj1 : j.1 + 1 < row0.length := by omega
    have hM_pos : 0 < (row0 :: rest).length := by rw [hM_len]; omega
    have h := hM_val 0 j.succ
    simp only [Fin.val_zero, Fin.val_succ] at h ⊢
    rw [List.getD_eq_getElem _ _ hM_pos, List.getElem_cons_zero,
      List.getD_eq_getElem _ _ (by rw [hrow0_len]; exact j.succ.2)] at h
    rw [List.getD_eq_getElem _ _ (by simp [hrow0_len]), List.getElem_drop]
    simpa [Nat.add_comm] using h
  · intro i
    have hi : i.1 < rest.length := by omega
    have hiM : i.1 + 1 < (row0 :: rest).length := by rw [hM_len]; exact i.succ.2
    have hrl : (rest[i.1]'hi).length = m + 1 := hM_row _ (List.mem_cons_of_mem _ (List.getElem_mem hi))
    have h := hM_val i.succ 0
    simp only [Fin.val_zero, Fin.val_succ] at h ⊢
    rw [List.getD_eq_getElem _ _ hiM, List.getD_eq_getElem _ _ (by simp [hrl])] at h
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
      List.getD_eq_getElem _ _ (by omega)]
    exact h
  · intro i j
    have hi : i.1 < rest.length := by omega
    have hiM : i.1 + 1 < (row0 :: rest).length := by rw [hM_len]; exact i.succ.2
    have hrl : (rest[i.1]'hi).length = m + 1 := hM_row _ (List.mem_cons_of_mem _ (List.getElem_mem hi))
    have h := hM_val i.succ j.succ
    simp only [Fin.val_succ] at h ⊢
    rw [List.getD_eq_getElem _ _ hiM, List.getD_eq_getElem _ _ (by simp [hrl])] at h
    have hdrop : (rest.map fun row => row.drop 1).getD i.1 [] = (rest[i.1]'hi).drop 1 := by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
    rw [hdrop, List.getD_eq_getElem _ _ (by simp [hrl]), List.getElem_drop]
    simpa [Nat.add_comm] using h

theorem emitBerkowitzCharPoly_struct {n : ℕ} :
    ∀ (D : ℕ) (M : List (List ℕ)) (st : SLPState n),
      M.length = D → (∀ row ∈ M, row.length = D) →
      (∀ row ∈ M, ∀ i ∈ row, i < st.gates.length) →
      ∀ (d₀ : ℕ), 1 ≤ d₀ → (∀ row ∈ M, ∀ i ∈ row, stDeg st i ≤ d₀) →
      let (out, st') := emitBerkowitzCharPoly D M st
      StExt st st' ∧ out.length = D + 1 ∧
      (∀ idx ∈ out, idx < st'.gates.length) ∧
      st'.gates.length ≤ st.gates.length + (D + 1) ^ 4 * 5 ∧
      (∀ idx ∈ out, stDeg st' idx ≤ (D + 1) ^ 2 * (d₀ + D + 6))
  | 0, M, st, _, _, _, d₀, hd₀, _ => by
    unfold emitBerkowitzCharPoly
    have hce := emitConst_struct 1 st
    generalize h_eq : emitConst 1 st = p0; rcases p0 with ⟨c0, st1⟩; dsimp only
    rw [h_eq] at hce; dsimp only at hce
    obtain ⟨hce, hclt, hclen, hcdeg⟩ := hce
    refine ⟨hce, rfl, ?_, by rw [hclen]; nlinarith, ?_⟩
    · intro idx hidx; rw [List.mem_singleton.1 hidx]; exact hclt
    · intro idx hidx; rw [List.mem_singleton.1 hidx, hcdeg]; nlinarith
  | m + 1, M, st, hM_len, hM_row, hM_lt, d₀, hd₀, hM_deg => by
    unfold emitBerkowitzCharPoly
    have hze := emitConst_struct 0 st
    generalize hz_eq : emitConst 0 st = p0; rcases p0 with ⟨z, st0⟩; dsimp only
    rw [hz_eq] at hze; dsimp only at hze
    obtain ⟨hze, hzlt, hzlen, hzdeg⟩ := hze
    have hM_lt0 : ∀ row ∈ M, ∀ i ∈ row, i < st0.gates.length := fun row hrow i hi =>
      lt_of_lt_of_le (hM_lt row hrow i hi) hze.length_le
    have hM_deg0 : ∀ row ∈ M, ∀ i ∈ row, stDeg st0 i ≤ d₀ := fun row hrow i hi => by
      rw [stDeg_of_stExt hze (hM_lt row hrow i hi)]; exact hM_deg row hrow i hi
    have hsp := splitMat_struct M z st0 hzlt hM_len hM_row hM_lt0 d₀ hd₀ (by rw [hzdeg]; exact hd₀) hM_deg0
    generalize hsp_eq : splitMat M z = psp; rcases psp with ⟨a, r, s, M'⟩; dsimp only
    rw [hsp_eq] at hsp; dsimp only at hsp
    obtain ⟨ha_lt, ha_deg, hr_len, hr_lt, hr_deg, hs_len, hs_lt, hs_deg,
      hM'_len, hM'_row, hM'_lt, hM'_deg⟩ := hsp
    have ih := emitBerkowitzCharPoly_struct m M' st0 hM'_len hM'_row hM'_lt d₀ hd₀ hM'_deg
    generalize hrec_eq : emitBerkowitzCharPoly m M' st0 = prec; rcases prec with ⟨cSub, st1⟩; dsimp only
    rw [hrec_eq] at ih; dsimp only at ih
    obtain ⟨hst1_ext, hcSub_len, hcSub_lt, hst1_len, hcSub_deg⟩ := ih
    have hst01 : StExt st0 st1 := hst1_ext
    have hstep := emitBerkowitzStep_struct a r s M' cSub st1
      (lt_of_lt_of_le ha_lt hst01.length_le)
      (fun i hi => lt_of_lt_of_le (hr_lt i hi) hst01.length_le)
      (fun i hi => lt_of_lt_of_le (hs_lt i hi) hst01.length_le)
      (fun row hrow i hi => lt_of_lt_of_le (hM'_lt row hrow i hi) hst01.length_le)
      hcSub_lt (by omega) (by omega) (by omega)
      (fun row hrow => by rw [hM'_row row hrow, hr_len])
      d₀ ((m + 1) ^ 2 * (d₀ + m + 6)) hd₀ (by nlinarith)
      (by rw [stDeg_of_stExt hst01 ha_lt]; exact ha_deg)
      (fun i hi => by rw [stDeg_of_stExt hst01 (hr_lt i hi)]; exact hr_deg i hi)
      (fun i hi => by rw [stDeg_of_stExt hst01 (hs_lt i hi)]; exact hs_deg i hi)
      (fun row hrow i hi => by
        rw [stDeg_of_stExt hst01 (hM'_lt row hrow i hi)]; exact hM'_deg row hrow i hi)
      hcSub_deg
    generalize hfin_eq : emitBerkowitzStep a r s M' cSub st1 = pfin; rcases pfin with ⟨out, st'⟩; dsimp only
    rw [hfin_eq] at hstep; dsimp only at hstep
    obtain ⟨hst'_ext, hout_len, hout_lt, hst'_len, hout_deg⟩ := hstep
    refine ⟨stExt_trans hze (stExt_trans hst01 hst'_ext), by rw [hout_len, hr_len], hout_lt, ?_, ?_⟩
    · have hm3 : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have hexp : (m + 2) ^ 4 * 5 = (m + 1) ^ 4 * 5 + 20 * (m + 1) ^ 3 +
          30 * (m + 1) ^ 2 + 20 * (m + 1) + 5 := by ring
      have hpow : (m + 1) ^ 4 * 5 + ((m + 1) ^ 3 * 4 + 10) + 1 ≤ (m + 2) ^ 4 * 5 := by omega
      rw [hr_len] at hst'_len
      linarith
    · intro idx hidx
      refine (hout_deg idx hidx).trans ?_
      rw [hr_len]
      have hsq : (m + 1) ^ 2 * (d₀ + m + 6) + (m + 1) * (d₀ + m + 1) + m + 5 ≤
          (m + 2) ^ 2 * (d₀ + (m + 1) + 6) := by
        nlinarith
      exact hsq

theorem emitBerkowitzCharPoly_eval {n : ℕ} {R : Type*} [CommRing R] :
    ∀ (D : ℕ) (Mat : Matrix (Fin D) (Fin D) R) (M : List (List ℕ)) (st : SLPState n),
      M.length = D → (∀ row ∈ M, row.length = D) →
      (∀ row ∈ M, ∀ i ∈ row, i < st.gates.length) →
      (x : Fin n → R) →
      (∀ i j : Fin D, stVal st x ((M.getD i []).getD j 0) = Mat i j) →
      let (out, st') := emitBerkowitzCharPoly D M st
      out.length = D + 1 ∧
      ∀ l : ℕ, l < D + 1 → stVal st' x (out.getD l 0) = Mat.charpoly.coeff (D - l)
  | 0, Mat, _, st, _, _, _, x, _ => by
    unfold emitBerkowitzCharPoly
    refine ⟨rfl, fun l hl => ?_⟩
    have hl0 : l = 0 := by omega
    subst hl0
    rw [List.getD_cons_zero, Nat.sub_zero]
    change stVal (emitConst 1 st).2 x (emitConst 1 st).1 = _
    rw [emitConst_eval, Int.cast_one, Matrix.charpoly, Matrix.det_isEmpty, Polynomial.coeff_one_zero]
  | m + 1, Mat, M, st, hM_len, hM_row, hM_lt, x, hM_val => by
    unfold emitBerkowitzCharPoly
    have hze := emitConst_struct 0 st
    generalize hz_eq : emitConst 0 st = p0; rcases p0 with ⟨z, st0⟩; dsimp only
    rw [hz_eq] at hze; dsimp only at hze
    obtain ⟨hze, hzlt, _, hzdeg⟩ := hze
    let maxDeg : ℕ := (List.range st0.gates.length).foldr (fun i acc => max (stDeg st0 i) acc) 1
    have hmaxDeg_ge : 1 ≤ maxDeg := by
      have hfold : ∀ (l : List ℕ), 1 ≤ l.foldr (fun i acc => max (stDeg st0 i) acc) 1 := fun l => by
        induction l with
        | nil => exact le_rfl
        | cons _ _ ih => exact le_trans ih (le_max_right _ _)
      exact hfold _
    have hmaxDeg_mem : ∀ i < st0.gates.length, stDeg st0 i ≤ maxDeg := by
      intro i hi
      have hmem : ∀ (l : List ℕ), i ∈ l →
          stDeg st0 i ≤ l.foldr (fun j acc => max (stDeg st0 j) acc) 1 := by
        intro l hil
        induction l with
        | nil => simp at hil
        | cons a l ih =>
          rcases List.mem_cons.1 hil with rfl | hil
          · exact le_max_left _ _
          · exact le_trans (ih hil) (le_max_right _ _)
      exact hmem _ (List.mem_range.2 hi)
    have hM_lt0 : ∀ row ∈ M, ∀ i ∈ row, i < st0.gates.length := fun row hrow i hi =>
      lt_of_lt_of_le (hM_lt row hrow i hi) hze.length_le
    have hM_val0 : ∀ i j : Fin (m + 1), stVal st0 x ((M.getD i []).getD j 0) = Mat i j := by
      intro i j
      have hi : (i : ℕ) < M.length := by omega
      have hrl : (M[i.1]'hi).length = m + 1 := hM_row _ (List.getElem_mem hi)
      have hmem : (M.getD i []).getD j 0 ∈ M[i.1]'hi := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      rw [stVal_of_stExt hze x (hM_lt _ (List.getElem_mem hi) _ hmem)]
      exact hM_val i j
    have hsp_s := splitMat_struct M z st0 hzlt hM_len hM_row hM_lt0 maxDeg hmaxDeg_ge
      (hmaxDeg_mem z hzlt) (fun _ hrow i hi => hmaxDeg_mem i (hM_lt0 _ hrow _ hi))
    have hsp_e := splitMat_eval Mat M z st0 hM_len hM_row x hM_val0
    generalize hsp_eq : splitMat M z = psp; rcases psp with ⟨a, r, s, M'⟩; dsimp only
    rw [hsp_eq] at hsp_s hsp_e; dsimp only at hsp_s hsp_e
    obtain ⟨ha_lt, _, hr_len, hr_lt, _, hs_len, hs_lt, _,
      hM'_len, hM'_row, hM'_lt, hM'_deg⟩ := hsp_s
    obtain ⟨ha_val, hr_val, hs_val, hM'_val⟩ := hsp_e
    let Msub : Matrix (Fin m) (Fin m) R := Mat.submatrix Fin.succ Fin.succ
    have ih := emitBerkowitzCharPoly_eval m Msub M' st0 hM'_len hM'_row hM'_lt x hM'_val
    have ih_s := emitBerkowitzCharPoly_struct m M' st0 hM'_len hM'_row hM'_lt maxDeg hmaxDeg_ge hM'_deg
    generalize hrec_eq : emitBerkowitzCharPoly m M' st0 = prec; rcases prec with ⟨cSub, st1⟩; dsimp only
    rw [hrec_eq] at ih ih_s; dsimp only at ih ih_s
    obtain ⟨hst1_ext, hcSub_len, hcSub_lt, _, _⟩ := ih_s
    obtain ⟨_, hcSub_val⟩ := ih
    have hstep := emitBerkowitzStep_eval Mat a r s M' cSub st1
      (lt_of_lt_of_le ha_lt hst1_ext.length_le)
      (fun i hi => lt_of_lt_of_le (hr_lt i hi) hst1_ext.length_le)
      (fun i hi => lt_of_lt_of_le (hs_lt i hi) hst1_ext.length_le)
      (fun row hrow i hi => lt_of_lt_of_le (hM'_lt row hrow i hi) hst1_ext.length_le)
      hcSub_lt hr_len hs_len hM'_len hM'_row hcSub_len x
      (by rw [stVal_of_stExt hst1_ext x ha_lt]; exact ha_val)
      (fun j => by
        have hmem : r.getD j 0 ∈ r := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [stVal_of_stExt hst1_ext x (hr_lt _ hmem)]; exact hr_val j)
      (fun i => by
        have hmem : s.getD i 0 ∈ s := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [stVal_of_stExt hst1_ext x (hs_lt _ hmem)]; exact hs_val i)
      (fun i j => by
        have hi : (i : ℕ) < M'.length := by omega
        have hrl : (M'[i.1]'hi).length = m := hM'_row _ (List.getElem_mem hi)
        have hmem : (M'.getD i []).getD j 0 ∈ M'[i.1]'hi := by
          rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [stVal_of_stExt hst1_ext x (hM'_lt _ (List.getElem_mem hi) _ hmem)]; exact hM'_val i j)
      hcSub_val
    exact hstep

theorem emitBerkowitzDet_struct {n : ℕ} (D : ℕ) (M : List (List ℕ)) (st : SLPState n)
    (hM_len : M.length = D) (hM_row : ∀ row ∈ M, row.length = D)
    (hM_lt : ∀ row ∈ M, ∀ i ∈ row, i < st.gates.length)
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hM_deg : ∀ row ∈ M, ∀ i ∈ row, stDeg st i ≤ d₀) :
    let (detIdx, st') := emitBerkowitzDet D M st
    StExt st st' ∧ detIdx < st'.gates.length ∧
    st'.gates.length ≤ st.gates.length + (D + 1) ^ 4 * 5 + 2 ∧
    stDeg st' detIdx ≤ (D + 1) ^ 2 * (d₀ + D + 6) + 1 := by
  unfold emitBerkowitzDet
  have hcp := emitBerkowitzCharPoly_struct D M st hM_len hM_row hM_lt d₀ hd₀ hM_deg
  generalize hcp_eq : emitBerkowitzCharPoly D M st = pcp; rcases pcp with ⟨coeffs, st1⟩; dsimp only
  rw [hcp_eq] at hcp; dsimp only at hcp
  obtain ⟨hst1_ext, hclen, hclt, hst1_len, hcdeg⟩ := hcp
  have hmem : coeffs.getD D 0 ∈ coeffs := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  split_ifs with heven
  · try dsimp only
    refine ⟨hst1_ext, hclt _ hmem, by omega, (hcdeg _ hmem).trans (by omega)⟩
  · have hze := emitConst_struct 0 st1
    generalize hz_eq : emitConst 0 st1 = pz; rcases pz with ⟨z, st2⟩; dsimp only
    rw [hz_eq] at hze; dsimp only at hze
    obtain ⟨hze, hzlt, hzlen, hzdeg⟩ := hze
    have hse := emitSub_struct z (coeffs.getD D 0) st2
    generalize hs_eq : emitSub z (coeffs.getD D 0) st2 = ps; rcases ps with ⟨res, st3⟩; dsimp only
    rw [hs_eq] at hse; dsimp only at hse
    obtain ⟨hse, hslt, hslen, hsdeg⟩ := hse
    refine ⟨stExt_trans hst1_ext (stExt_trans hze hse), hslt, by omega, ?_⟩
    have hdeg_c : stDeg st2 (coeffs.getD D 0) ≤ (D + 1) ^ 2 * (d₀ + D + 6) := by
      rw [stDeg_of_stExt hze (hclt _ hmem)]
      exact hcdeg _ hmem
    have h1_pos : 1 ≤ (D + 1) ^ 2 * (d₀ + D + 6) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (by omega)
    rw [hsdeg, hzdeg]
    exact Nat.add_le_add_right (max_le h1_pos hdeg_c) 1

theorem emitBerkowitzDet_eval {n : ℕ} {R : Type*} [CommRing R] (D : ℕ)
    (Mat : Matrix (Fin D) (Fin D) R) (M : List (List ℕ)) (st : SLPState n)
    (hM_len : M.length = D) (hM_row : ∀ row ∈ M, row.length = D)
    (hM_lt : ∀ row ∈ M, ∀ i ∈ row, i < st.gates.length)
    (x : Fin n → R) (hM_val : ∀ i j : Fin D, stVal st x ((M.getD i []).getD j 0) = Mat i j) :
    stVal (emitBerkowitzDet D M st).2 x (emitBerkowitzDet D M st).1 = Mat.det := by
  unfold emitBerkowitzDet
  let maxDeg : ℕ := (List.range st.gates.length).foldr (fun i acc => max (stDeg st i) acc) 1
  have hmaxDeg_ge : 1 ≤ maxDeg := by
    have hfold : ∀ (l : List ℕ), 1 ≤ l.foldr (fun i acc => max (stDeg st i) acc) 1 := fun l => by
      induction l with
      | nil => exact le_rfl
      | cons _ _ ih => exact le_trans ih (le_max_right _ _)
    exact hfold _
  have hmaxDeg_mem : ∀ i < st.gates.length, stDeg st i ≤ maxDeg := by
    intro i hi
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
  have hcp_s := emitBerkowitzCharPoly_struct D M st hM_len hM_row hM_lt maxDeg hmaxDeg_ge
    (fun _ hrow i hi => hmaxDeg_mem i (hM_lt _ hrow _ hi))
  have hcp_e := emitBerkowitzCharPoly_eval D Mat M st hM_len hM_row hM_lt x hM_val
  generalize hcp_eq : emitBerkowitzCharPoly D M st = pcp; rcases pcp with ⟨coeffs, st1⟩
  rw [hcp_eq] at hcp_s hcp_e
  obtain ⟨_, hclen, hclt, _, _⟩ := hcp_s
  obtain ⟨_, hcval⟩ := hcp_e
  have h0 : Mat.charpoly.coeff 0 = (-1 : R) ^ D * Mat.det := by
    rw [Matrix.charpoly, Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    have hmat : (Polynomial.evalRingHom (0 : R)).mapMatrix Mat.charmatrix = -Mat := by
      ext i j; by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.diagonal_apply, h]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
  have hcLast : stVal st1 x (coeffs.getD D 0) = (-1 : R) ^ D * Mat.det := by
    have h1 := hcval D (by omega)
    rwa [Nat.sub_self, h0] at h1
  dsimp only
  split_ifs with heven
  · have hD : D = 2 * (D / 2) := by omega
    have hneg1 : (-1 : R) ^ D = 1 := by
      rw [hD, pow_mul]
      simp
    rw [hcLast, hneg1, one_mul]
  · have hD : D = 2 * (D / 2) + 1 := by omega
    have hneg1 : (-1 : R) ^ D = -1 := by
      rw [hD, pow_add, pow_mul, pow_one]
      simp
    rw [emitSub_eval, emitConst_eval, Int.cast_zero, zero_sub]
    have hmem : coeffs.getD D 0 ∈ coeffs := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    obtain ⟨hze, _, _, _⟩ := emitConst_struct 0 st1
    rw [stVal_of_stExt hze x (hclt _ hmem), hcLast, hneg1, neg_one_mul, neg_neg]

/-- Degree upper bound invariant across all gates currently emitted in `st`. -/
def AllDeg {n : ℕ} (st : SLPState n) (B : ℕ) : Prop :=
  ∀ i < st.gates.length, stDeg st i ≤ B

theorem allDeg_mono {n : ℕ} {st : SLPState n} {B₁ B₂ : ℕ} (h : AllDeg st B₁) (hle : B₁ ≤ B₂) :
    AllDeg st B₂ := fun i hi => (h i hi).trans hle

theorem allDeg_emitGate {n : ℕ} (g : SLPGate n) (st : SLPState n) (B : ℕ)
    (hB : AllDeg st B) :
    AllDeg (emitGate g st).2 (max B (g.deg (slpScan (fun es g => g.deg es) st.gates []))) := by
  have hs := stDeg_emitGate g st
  rcases h_eq : emitGate g st with ⟨idx, st'⟩
  rw [h_eq] at hs
  obtain ⟨_, rfl, _, hlen', hprev, hnew⟩ := hs
  intro i hi
  rw [hlen'] at hi
  by_cases hil : i < st.gates.length
  · rw [hprev i hil]; exact le_trans (hB i hil) (le_max_left _ _)
  · have hieq : i = st.gates.length := by omega
    subst hieq
    rw [hnew]
    exact le_max_right _ _

theorem allDeg_emitConst {n : ℕ} (c : ℤ) (st : SLPState n) (B : ℕ) (hB : AllDeg st B) :
    AllDeg (emitConst c st).2 (max B 1) :=
  allDeg_emitGate (.const c) st B hB

theorem allDeg_emitVar {n : ℕ} (v : Fin n) (st : SLPState n) (B : ℕ) (hB : AllDeg st B) :
    AllDeg (emitVar v st).2 (max B 1) :=
  allDeg_emitGate (.var v) st B hB

theorem allDeg_emitAdd {n : ℕ} (j k : ℕ) (st : SLPState n) (B : ℕ) (hB : AllDeg st B)
    (hjk : max (stDeg st j) (stDeg st k) + 1 ≤ B) :
    AllDeg (emitAdd j k st).2 B := by
  have h := allDeg_emitGate (.add j k) st B hB
  refine allDeg_mono h ?_
  change max B (max (stDeg st j) (stDeg st k) + 1) ≤ B
  exact max_le le_rfl hjk

theorem allDeg_emitSub {n : ℕ} (j k : ℕ) (st : SLPState n) (B : ℕ) (hB : AllDeg st B)
    (hjk : max (stDeg st j) (stDeg st k) + 1 ≤ B) :
    AllDeg (emitSub j k st).2 B := by
  have h := allDeg_emitGate (.sub j k) st B hB
  refine allDeg_mono h ?_
  change max B (max (stDeg st j) (stDeg st k) + 1) ≤ B
  exact max_le le_rfl hjk

theorem allDeg_emitMul {n : ℕ} (j k : ℕ) (st : SLPState n) (B : ℕ) (hB : AllDeg st B)
    (hjk : stDeg st j + stDeg st k ≤ B) :
    AllDeg (emitMul j k st).2 B := by
  have h := allDeg_emitGate (.mul j k) st B hB
  refine allDeg_mono h ?_
  change max B (stDeg st j + stDeg st k) ≤ B
  exact max_le le_rfl hjk

theorem slp_deg_le_of_allDeg {n : ℕ} (st : SLPState n) (B : ℕ) (hB : AllDeg st B) :
    (⟨st.gates⟩ : SLP n).deg ≤ B := by
  have hfold : ∀ (l : List ℕ), (∀ a ∈ l, a ≤ B) → l.foldr max 0 ≤ B := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro ha
      simp only [List.foldr_cons]
      exact max_le (ha a List.mem_cons_self) (ih fun b hb => ha b (List.mem_cons_of_mem _ hb))
  refine hfold _ fun a ha => ?_
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨i, hi, rfl⟩
  have hlen : ({ gates := st.gates } : SLP n).degs.length = st.gates.length := by
    unfold SLP.degs
    simpa using length_slpScan (fun es g => g.deg es) st.gates []
  have hi' : i < st.gates.length := by omega
  have hget : ({ gates := st.gates } : SLP n).degs[i]'hi = stDeg st i := by
    unfold SLP.degs stDeg
    rw [List.getD_eq_getElem _ _ (by unfold SLP.degs at hi; exact hi)]
  rw [hget]
  exact hB i hi'

theorem allDeg_emitAdd' {n : ℕ} (j k : ℕ) (st : SLPState n) (B : ℕ) (hB : AllDeg st B)
    (hj : stDeg st j + 1 ≤ B) (hk : stDeg st k + 1 ≤ B) :
    AllDeg (emitAdd j k st).2 B :=
  allDeg_emitAdd j k st B hB (by omega)

theorem allDeg_emitSub' {n : ℕ} (j k : ℕ) (st : SLPState n) (B : ℕ) (hB : AllDeg st B)
    (hj : stDeg st j + 1 ≤ B) (hk : stDeg st k + 1 ≤ B) :
    AllDeg (emitSub j k st).2 B :=
  allDeg_emitSub j k st B hB (by omega)

theorem emitLinearEntry_allDeg {n : ℕ} (e : ℤ × List (ℤ × Fin n)) (st : SLPState n) (B : ℕ)
    (hB : AllDeg st B) :
    AllDeg (emitLinearEntry e st).2 (max B (2 + e.2.length)) := by
  have hfold : ∀ (ts : List (ℤ × Fin n)) (acc : ℕ × SLPState n) (dAcc : ℕ),
      acc.1 < acc.2.gates.length → AllDeg acc.2 (max B (max dAcc 2 + ts.length)) →
      stDeg acc.2 acc.1 ≤ dAcc →
      AllDeg (ts.foldl linearEntryStep acc).2 (max B (max dAcc 2 + ts.length)) := by
    intro ts
    induction ts with
    | nil => intro acc dAcc _ hA _; simpa using hA
    | cons p ts ih =>
      intro acc dAcc hacc hA hd
      have hs := linearEntryStep_struct acc p hacc
      set B' := max B (max dAcc 2 + (p :: ts).length)
      have hB_ge2 : 2 ≤ B' := by simp [B']; omega
      have hcs := emitConst_struct p.1 acc.2
      rcases hc_eq : emitConst p.1 acc.2 with ⟨ca, s1⟩
      rw [hc_eq] at hcs
      have hvs := emitVar_struct p.2 s1
      rcases hv_eq : emitVar p.2 s1 with ⟨xv, s2⟩
      rw [hv_eq] at hvs
      have hms := emitMul_struct ca xv s2
      rcases hm_eq : emitMul ca xv s2 with ⟨pr, s3⟩
      rw [hm_eq] at hms
      have hc := allDeg_emitConst p.1 acc.2 B' (allDeg_mono hA (by simp [B']))
      rw [hc_eq] at hc
      have hc' : AllDeg s1 B' := allDeg_mono hc (max_le le_rfl (by omega))
      have hv := allDeg_emitVar p.2 s1 B' hc'
      rw [hv_eq] at hv
      have hv' : AllDeg s2 B' := allDeg_mono hv (max_le le_rfl (by omega))
      have hmul := allDeg_emitMul ca xv s2 B' hv' (by
        rw [stDeg_of_stExt hvs.1 hcs.2.1, hcs.2.2.2, hvs.2.2.2]; exact hB_ge2)
      rw [hm_eq] at hmul
      have hacc_deg : stDeg s3 acc.1 ≤ dAcc := by
        rw [stDeg_of_stExt (stExt_trans hcs.1 (stExt_trans hvs.1 hms.1)) hacc]
        exact hd
      have hm_deg : stDeg s3 pr = 2 := by
        rw [hms.2.2.2, stDeg_of_stExt hvs.1 hcs.2.1, hcs.2.2.2, hvs.2.2.2]
      have hadd := allDeg_emitAdd' acc.1 pr s3 B' hmul
        (by simp [B'] at *; omega) (by rw [hm_deg]; simp [B']; omega)
      have hadd' : AllDeg (linearEntryStep acc p).2
          (max B (max (max dAcc 2 + 1) 2 + ts.length)) := by
        have hstep : (linearEntryStep acc p).2 = (emitAdd acc.1 pr s3).2 := by
          dsimp only [linearEntryStep]
          rw [hc_eq, hv_eq, hm_eq]
        rw [hstep]
        refine allDeg_mono hadd ?_
        simp only [List.length_cons, B']; omega
      have heqB : max B (max (max dAcc 2 + 1) 2 + ts.length) = B' := by
        simp only [List.length_cons, B']; omega
      have hres := ih (linearEntryStep acc p) (max dAcc 2 + 1) hs.2.1 hadd'
        (hs.2.2.2.trans (by omega))
      rwa [heqB] at hres
  obtain ⟨_, hc0lt, _, hc0deg⟩ := emitConst_struct e.1 st
  have hA0 : AllDeg (emitConst e.1 st).2 (max B (max 1 2 + e.2.length)) := by
    refine allDeg_mono (allDeg_emitConst e.1 st B hB) ?_
    omega
  have res := hfold e.2 (emitConst e.1 st) 1 hc0lt hA0 (by rw [hc0deg])
  refine allDeg_mono res ?_
  have hmax : max 1 2 = 2 := by omega
  rw [hmax]

theorem emitDot_allDeg {n : ℕ} (u v : List ℕ) (st : SLPState n) (B du dv : ℕ)
    (hB : AllDeg st B) (hu : ∀ i ∈ u, i < st.gates.length) (hv : ∀ j ∈ v, j < st.gates.length)
    (hdu : ∀ i ∈ u, stDeg st i ≤ du) (hdv : ∀ j ∈ v, stDeg st j ≤ dv) :
    AllDeg (emitDot u v st).2 (max B (max 1 (du + dv) + (u.zip v).length)) := by
  have hfold : ∀ (ps : List (ℕ × ℕ)) (acc : ℕ × SLPState n) (dAcc : ℕ),
      StExt st acc.2 → acc.1 < acc.2.gates.length →
      (∀ p ∈ ps, p.1 < st.gates.length ∧ p.2 < st.gates.length ∧
        stDeg st p.1 ≤ du ∧ stDeg st p.2 ≤ dv) →
      stDeg acc.2 acc.1 ≤ dAcc →
      AllDeg acc.2 (max B (max dAcc (du + dv) + ps.length)) →
      AllDeg (ps.foldl dotStep acc).2 (max B (max dAcc (du + dv) + ps.length)) := by
    intro ps
    induction ps with
    | nil => intro acc dAcc _ _ _ _ hA; exact hA
    | cons q ps ih =>
      intro acc dAcc hst hacc hps hdeg hA
      have hq := hps q List.mem_cons_self
      have hs := dotStep_struct acc q hacc
      set B' := max B (max dAcc (du + dv) + (q :: ps).length)
      have hq1_deg : stDeg acc.2 q.1 ≤ du := by rw [stDeg_of_stExt hst hq.1]; exact hq.2.2.1
      have hq2_deg : stDeg acc.2 q.2 ≤ dv := by rw [stDeg_of_stExt hst hq.2.1]; exact hq.2.2.2
      have hm_s := emitMul_struct q.1 q.2 acc.2
      rcases hm_eq : emitMul q.1 q.2 acc.2 with ⟨pr, s1⟩
      rw [hm_eq] at hm_s
      have hmul := allDeg_emitMul q.1 q.2 acc.2 B' hA (by simp [B']; omega)
      rw [hm_eq] at hmul
      have hacc_deg : stDeg s1 acc.1 ≤ dAcc := by
        rw [stDeg_of_stExt hm_s.1 hacc]; exact hdeg
      have hm_deg : stDeg s1 pr ≤ du + dv := by
        rw [hm_s.2.2.2]; omega
      have hadd := allDeg_emitAdd' acc.1 pr s1 B' hmul
        (by simp [B']; omega) (by simp [B']; omega)
      have hadd' : AllDeg (dotStep acc q).2
          (max B (max (max dAcc (du + dv) + 1) (du + dv) + ps.length)) := by
        have hstep : (dotStep acc q).2 = (emitAdd acc.1 pr s1).2 := by
          dsimp only [dotStep]
          rw [hm_eq]
        rw [hstep]
        refine allDeg_mono hadd ?_
        simp only [List.length_cons, B']; omega
      have hih := ih (dotStep acc q) (max dAcc (du + dv) + 1) (stExt_trans hst hs.1) hs.2.1
        (fun p hp => hps p (List.mem_cons_of_mem _ hp)) (by
          refine hs.2.2.2.trans ?_; omega) hadd'
      refine allDeg_mono hih ?_
      have hle : max dAcc (du + dv) + 1 ≥ du + dv := by omega
      rw [max_eq_left hle]
      dsimp only [B']
      simp only [List.length_cons]
      omega
  obtain ⟨hze, hzlt, _, hzdeg⟩ := emitConst_struct 0 st
  have hps : ∀ p ∈ u.zip v, p.1 < st.gates.length ∧ p.2 < st.gates.length ∧
      stDeg st p.1 ≤ du ∧ stDeg st p.2 ≤ dv := fun p hp => by
    have h1 := List.of_mem_zip hp
    exact ⟨hu _ h1.1, hv _ h1.2, hdu _ h1.1, hdv _ h1.2⟩
  have hA0 : AllDeg (emitConst 0 st).2 (max B (max 1 (du + dv) + (u.zip v).length)) := by
    refine allDeg_mono (allDeg_emitConst 0 st B hB) ?_; omega
  exact hfold (u.zip v) (emitConst 0 st) 1 hze hzlt hps (by rw [hzdeg]) hA0

theorem emitMatVec_allDeg {n : ℕ} (M : List (List ℕ)) (v : List ℕ) (st : SLPState n)
    (B du dv rowMax : ℕ) (hB : AllDeg st B)
    (hM : ∀ row ∈ M, ∀ i ∈ row, i < st.gates.length)
    (hv : ∀ j ∈ v, j < st.gates.length)
    (hrowLen : ∀ row ∈ M, row.length ≤ rowMax)
    (hdu : ∀ row ∈ M, ∀ i ∈ row, stDeg st i ≤ du)
    (hdv : ∀ j ∈ v, stDeg st j ≤ dv) :
    AllDeg (emitMatVec M v st).2 (max B (max 1 (du + dv) + min rowMax v.length)) := by
  have hfold : ∀ (rows : List (List ℕ)) (acc : List ℕ) (sAcc : SLPState n),
      StExt st sAcc → AllDeg sAcc (max B (max 1 (du + dv) + min rowMax v.length)) →
      (∀ row ∈ rows, ∀ i ∈ row, i < st.gates.length) →
      (∀ row ∈ rows, row.length ≤ rowMax) →
      (∀ row ∈ rows, ∀ i ∈ row, stDeg st i ≤ du) →
      AllDeg (rows.foldl (fun (acc : List ℕ × SLPState n) row =>
        let (d, s1) := emitDot row v acc.2
        (acc.1 ++ [d], s1)) (acc, sAcc)).2 (max B (max 1 (du + dv) + min rowMax v.length)) := by
    intro rows
    induction rows with
    | nil => intro acc sAcc _ hA _ _ _; simpa using hA
    | cons row rows ih =>
      intro acc sAcc hst hA hrows hrl hdr
      simp only [List.foldl_cons]
      have hd := emitDot_allDeg row v sAcc (max B (max 1 (du + dv) + min rowMax v.length)) du dv hA
        (fun i hi => lt_of_lt_of_le (hrows row List.mem_cons_self i hi) hst.length_le)
        (fun j hj => lt_of_lt_of_le (hv j hj) hst.length_le)
        (fun i hi => by
          rw [stDeg_of_stExt hst (hrows row List.mem_cons_self i hi)]
          exact hdr row List.mem_cons_self i hi)
        (fun j hj => by rw [stDeg_of_stExt hst (hv j hj)]; exact hdv j hj)
      have hzip : (row.zip v).length ≤ min rowMax v.length := by
        rw [List.length_zip]; exact min_le_min_right _ (hrl row List.mem_cons_self)
      have hd' : AllDeg (emitDot row v sAcc).2 (max B (max 1 (du + dv) + min rowMax v.length)) :=
        allDeg_mono hd (max_le le_rfl
          (le_trans (Nat.add_le_add_left hzip _) (le_max_right B _)))
      exact ih (acc ++ [(emitDot row v sAcc).1]) (emitDot row v sAcc).2
        (stExt_trans hst (emitDot_ext row v sAcc).1) hd'
        (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
        (fun r hr => hrl r (List.mem_cons_of_mem _ hr))
        (fun r hr => hdr r (List.mem_cons_of_mem _ hr))
  exact hfold M [] st (stExt_refl _)
    (allDeg_mono hB (le_max_left _ _)) hM hrowLen hdu

private theorem berkowitzInStep_allDeg {n : ℕ} (qs cList : List ℕ) (l base : ℕ)
    (s3 st1 st : SLPState n) (B m d₀ dC : ℕ)
    (hs3_st1 : StExt st1 s3) (hst1_st : StExt st st1)
    (hqs_len : qs.length = m) (hl_le : l ≤ m + 1) (hc_len : cList.length = m + 1)
    (hqs_lt : ∀ q ∈ qs, q < st1.gates.length)
    (hqs_deg : ∀ q ∈ qs, stDeg st1 q ≤ (m + 1) * (d₀ + m + 1))
    (hc_lt : ∀ c ∈ cList, c < st.gates.length)
    (hc_deg : ∀ c ∈ cList, stDeg st c ≤ dC)
    (hbase_lt : base < s3.gates.length)
    (hbase_deg : stDeg s3 base ≤ (m + 1) * (d₀ + m + 1) + dC + 1)
    (hs3_B : AllDeg s3 B)
    (hB_ge : dC + (m + 1) * (d₀ + m + 1) + m + 5 ≤ B) :
    ∀ t, t ≤ l - 1 →
      let res := (List.range t).foldl (berkowitzInStep qs cList l) (base, s3)
      StExt s3 res.2 ∧ res.1 < res.2.gates.length ∧
      stDeg res.2 res.1 ≤ (m + 1) * (d₀ + m + 1) + dC + 1 + t ∧
      AllDeg res.2 B := by
  have hm_ge1 : 1 ≤ (m + 1) * (d₀ + m + 1) := by nlinarith
  intro t ht
  induction t with
  | zero =>
    refine ⟨stExt_refl _, hbase_lt, hbase_deg.trans (by omega), hs3_B⟩
  | succ t iht =>
    have iht_res := iht (Nat.le_of_succ_le ht)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hin_eq : (List.range t).foldl (berkowitzInStep qs cList l) (base, s3) = p0
    rcases p0 with ⟨r0, sA0⟩; dsimp only
    rw [hin_eq] at iht_res; dsimp only at iht_res
    obtain ⟨hsA_ext, hr0_lt, hr0_deg, hAB_A0⟩ := iht_res
    dsimp only [berkowitzInStep]
    set qIdx := qs.getD (l - 2 - t) 0
    set cIdx := cList.getD t 0
    have hql : l - 2 - t < qs.length := by omega
    have hq_mem : qIdx ∈ qs := by
      dsimp only [qIdx]; rw [List.getD_eq_getElem _ _ hql]; exact List.getElem_mem hql
    have hcl : t < cList.length := by omega
    have hc_mem : cIdx ∈ cList := by
      dsimp only [cIdx]; rw [List.getD_eq_getElem _ _ hcl]; exact List.getElem_mem hcl
    have hsA0_st1 : StExt st1 sA0 := stExt_trans hs3_st1 hsA_ext
    have hsA0_st : StExt st sA0 := stExt_trans hst1_st hsA0_st1
    have hq_dA : stDeg sA0 qIdx ≤ (m + 1) * (d₀ + m + 1) := by
      rw [stDeg_of_stExt hsA0_st1 (hqs_lt qIdx hq_mem)]; exact hqs_deg qIdx hq_mem
    have hc_dA : stDeg sA0 cIdx ≤ dC := by
      rw [stDeg_of_stExt hsA0_st (hc_lt cIdx hc_mem)]; exact hc_deg cIdx hc_mem
    have hpm_B := allDeg_emitMul qIdx cIdx sA0 B hAB_A0 (by omega)
    have hp := emitMul_struct qIdx cIdx sA0
    generalize hp_eq : emitMul qIdx cIdx sA0 = p1; rcases p1 with ⟨prodIdx, sA⟩; dsimp only
    rw [hp_eq] at hpm_B hp; dsimp only at hpm_B hp
    obtain ⟨hp_ext, _, _, hp_deg⟩ := hp
    have hpm_deg : stDeg sA prodIdx ≤ (m + 1) * (d₀ + m + 1) + dC := by rw [hp_deg]; omega
    have hr0_deg1 : stDeg sA r0 ≤ (m + 1) * (d₀ + m + 1) + dC + 1 + t := by
      rw [stDeg_of_stExt hp_ext hr0_lt]; exact hr0_deg
    have hr0_B : stDeg sA r0 + 1 ≤ B := by
      have ht_le : t + 1 ≤ m := by omega
      calc stDeg sA r0 + 1 ≤ (m + 1) * (d₀ + m + 1) + dC + 1 + t + 1 := Nat.add_le_add_right hr0_deg1 1
        _ ≤ dC + (m + 1) * (d₀ + m + 1) + m + 5 := by omega
        _ ≤ B := hB_ge
    have hpm_B2 : stDeg sA prodIdx + 1 ≤ B := by
      calc stDeg sA prodIdx + 1 ≤ (m + 1) * (d₀ + m + 1) + dC + 1 := Nat.add_le_add_right hpm_deg 1
        _ ≤ dC + (m + 1) * (d₀ + m + 1) + m + 5 := by omega
        _ ≤ B := hB_ge
    have hsub_B : AllDeg (emitSub r0 prodIdx sA).2 B :=
      allDeg_emitSub' r0 prodIdx sA B hpm_B hr0_B hpm_B2
    have hs' := emitSub_struct r0 prodIdx sA
    generalize hs'_eq : emitSub r0 prodIdx sA = p2; rcases p2 with ⟨r1, s4⟩; dsimp only
    rw [hs'_eq] at hsub_B hs'; dsimp only at hsub_B hs'
    obtain ⟨hs_ext, hs_lt, _, hs_deg⟩ := hs'
    refine ⟨stExt_trans hsA_ext (stExt_trans hp_ext hs_ext), hs_lt, ?_, hsub_B⟩
    rw [hs_deg, stDeg_of_stExt hp_ext hr0_lt, hp_deg,
      stDeg_of_stExt hsA0_st1 (hqs_lt qIdx hq_mem),
      stDeg_of_stExt hsA0_st (hc_lt cIdx hc_mem)]
    have hqd := hqs_deg qIdx hq_mem
    have hcd := hc_deg cIdx hc_mem
    set Mbig := (m + 1) * (d₀ + m + 1)
    have h1 : stDeg sA0 r0 ≤ Mbig + dC + 1 + t := hr0_deg
    have h2 : stDeg st1 qIdx + stDeg st cIdx ≤ Mbig + dC := Nat.add_le_add hqd hcd
    omega

private lemma berkowitz_dC_le (dC d₀ m : ℕ) :
    dC + 1 ≤ dC + (m + 1) * (d₀ + m + 1) + m + 5 := by omega

private lemma berkowitz_d0_le (dC d₀ m : ℕ) (hd0 : d₀ ≤ (m + 1) * (d₀ + m + 1)) :
    d₀ + dC + 1 ≤ dC + (m + 1) * (d₀ + m + 1) + m + 5 := by omega

theorem emitBerkowitzStep_allDeg {n : ℕ} (a : ℕ) (r s : List ℕ) (M' : List (List ℕ)) (c : List ℕ)
    (st : SLPState n) (B : ℕ) (ha : a < st.gates.length) (hr : ∀ i ∈ r, i < st.gates.length)
    (hs : ∀ i ∈ s, i < st.gates.length) (hM' : ∀ row ∈ M', ∀ i ∈ row, i < st.gates.length)
    (hc : ∀ i ∈ c, i < st.gates.length) (hc_len : c.length = r.length + 1)
    (hs_len : s.length = r.length) (hM'_len : M'.length = r.length)
    (hM'_row : ∀ row ∈ M', row.length ≤ r.length)
    (d₀ dC : ℕ) (hd₀ : 1 ≤ d₀) (hdC : 1 ≤ dC)
    (hda : stDeg st a ≤ d₀) (hdr : ∀ i ∈ r, stDeg st i ≤ d₀)
    (hds : ∀ i ∈ s, stDeg st i ≤ d₀) (hdM' : ∀ row ∈ M', ∀ i ∈ row, stDeg st i ≤ d₀)
    (hdc : ∀ i ∈ c, stDeg st i ≤ dC)
    (hB : AllDeg st B) (hB_ge : dC + (r.length + 1) * (d₀ + r.length + 1) + r.length + 5 ≤ B) :
    AllDeg (emitBerkowitzStep a r s M' c st).2 B := by
  unfold emitBerkowitzStep
  set m := r.length
  let qStep : List ℕ × List ℕ × SLPState n → ℕ → List ℕ × List ℕ × SLPState n :=
    fun (qs, v, sCur) _ =>
      let (q, s1) := emitDot r v sCur
      let (vNext, s2) := emitMatVec M' v s1
      (q :: qs, vNext, s2)
  have hqfold : ∀ k, k ≤ m →
      let (qsRev, v, s1) := (List.range k).foldl qStep ([], s, st)
      StExt st s1 ∧ qsRev.length = k ∧ v.length = m ∧
      (∀ q ∈ qsRev, q < s1.gates.length) ∧ (∀ i ∈ v, i < s1.gates.length) ∧
      (∀ q ∈ qsRev, stDeg s1 q ≤ (k + 1) * (d₀ + m + 1)) ∧
      (∀ i ∈ v, stDeg s1 i ≤ (k + 1) * (d₀ + m + 1)) ∧ AllDeg s1 B := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨stExt_refl _, rfl, hs_len, by simp, hs, by simp, fun i hi =>
        (hds i hi).trans (by nlinarith), hB⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hcur : (List.range k).foldl qStep ([], s, st) with ⟨qs, v, sCur⟩
      rw [hcur] at ih_res
      obtain ⟨hse, hqlen, hvlen, hqlt, hvlt, hqdeg, hvdeg, hAB⟩ := ih_res
      simp only [qStep]
      have hdot := emitDot_struct r v sCur
        (fun i hi => lt_of_lt_of_le (hr i hi) hse.length_le) hvlt d₀ ((k + 1) * (d₀ + m + 1))
        (fun i hi => by rw [stDeg_of_stExt hse (hr i hi)]; exact hdr i hi) hvdeg
      have hdot_B := emitDot_allDeg r v sCur B d₀ ((k + 1) * (d₀ + m + 1)) hAB
        (fun i hi => lt_of_lt_of_le (hr i hi) hse.length_le) hvlt
        (fun i hi => by rw [stDeg_of_stExt hse (hr i hi)]; exact hdr i hi) hvdeg
      rcases hdot_eq : emitDot r v sCur with ⟨q, s1⟩
      rw [hdot_eq] at hdot hdot_B
      have hB_ge_step : (k + 2) * (d₀ + m + 1) ≤ B := by
        have hk1 : k + 2 ≤ m + 1 := by omega
        have hm1 : d₀ + m + 1 ≤ dC + (m + 1) * (d₀ + m + 1) + m + 5 := by nlinarith
        have hmul_le : (k + 2) * (d₀ + m + 1) ≤ (m + 1) * (d₀ + m + 1) :=
          Nat.mul_le_mul_right _ hk1
        omega
      have hs1_B : AllDeg s1 B := by
        refine allDeg_mono hdot_B (max_le le_rfl ?_)
        have hzip : (r.zip v).length ≤ m := by rw [List.length_zip]; omega
        have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + m + 1) := by nlinarith
        have : d₀ + (k + 1) * (d₀ + m + 1) + (r.zip v).length ≤ (k + 2) * (d₀ + m + 1) := by
          nlinarith
        omega
      have hmv := emitMatVec_struct M' v s1
        (fun row hrow i hi => lt_of_lt_of_le (hM' row hrow i hi) (stExt_trans hse hdot.1).length_le)
        (fun j hj => lt_of_lt_of_le (hvlt j hj) hdot.1.length_le)
        d₀ ((k + 1) * (d₀ + m + 1)) m hM'_row
        (fun row hrow i hi => by
          rw [stDeg_of_stExt (stExt_trans hse hdot.1) (hM' row hrow i hi)]
          exact hdM' row hrow i hi)
        (fun j hj => by rw [stDeg_of_stExt hdot.1 (hvlt j hj)]; exact hvdeg j hj)
      have hmv_B := emitMatVec_allDeg M' v s1 B d₀ ((k + 1) * (d₀ + m + 1)) m hs1_B
        (fun row hrow i hi => lt_of_lt_of_le (hM' row hrow i hi) (stExt_trans hse hdot.1).length_le)
        (fun j hj => lt_of_lt_of_le (hvlt j hj) hdot.1.length_le) hM'_row
        (fun row hrow i hi => by
          rw [stDeg_of_stExt (stExt_trans hse hdot.1) (hM' row hrow i hi)]
          exact hdM' row hrow i hi)
        (fun j hj => by rw [stDeg_of_stExt hdot.1 (hvlt j hj)]; exact hvdeg j hj)
      rcases hmv_eq : emitMatVec M' v s1 with ⟨vNext, s2⟩
      rw [hmv_eq] at hmv hmv_B
      have hs2_B : AllDeg s2 B := by
        refine allDeg_mono hmv_B (max_le le_rfl ?_)
        have hmin : min m v.length ≤ m := min_le_left _ _
        have h1 : 1 ≤ d₀ + (k + 1) * (d₀ + m + 1) := by nlinarith
        have : d₀ + (k + 1) * (d₀ + m + 1) + min m v.length ≤ (k + 2) * (d₀ + m + 1) := by
          nlinarith
        omega
      refine ⟨stExt_trans hse (stExt_trans hdot.1 hmv.1), by simp [hqlen],
        by rw [hmv.2.1, hM'_len], ?_, hmv.2.2.1, ?_, ?_, hs2_B⟩
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · exact lt_of_lt_of_le hdot.2.1 hmv.1.length_le
        · exact lt_of_lt_of_le (hqlt q' hq') (stExt_trans hdot.1 hmv.1).length_le
      · intro q' hq'
        rcases List.mem_cons.1 hq' with rfl | hq'
        · rw [stDeg_of_stExt hmv.1 hdot.2.1]
          refine hdot.2.2.2.trans ?_
          have hzip : (r.zip v).length ≤ m := by rw [List.length_zip]; omega
          set stepD := d₀ + m + 1
          have h1 : 1 ≤ d₀ + (k + 1) * stepD := Nat.le_add_right_of_le hd₀
          rw [max_eq_right h1]
          have h2 : (k + 2) * stepD = (k + 1) * stepD + stepD := by ring
          dsimp only [stepD] at h2 ⊢
          linarith
        · rw [stDeg_of_stExt (stExt_trans hdot.1 hmv.1) (hqlt q' hq')]
          have hle : (k + 1) * (d₀ + m + 1) ≤ (k + 2) * (d₀ + m + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          exact (hqdeg q' hq').trans hle
      · intro i hi
        refine (hmv.2.2.2.2 i hi).trans ?_
        have hmin : min m v.length ≤ m := min_le_left _ _
        set stepD := d₀ + m + 1
        have h1 : 1 ≤ d₀ + (k + 1) * stepD := Nat.le_add_right_of_le hd₀
        rw [max_eq_right h1]
        have h2 : (k + 2) * stepD = (k + 1) * stepD + stepD := by ring
        dsimp only [stepD] at h2 ⊢
        linarith
  have hq_all := hqfold m le_rfl
  rcases hq_eq : (List.range m).foldl qStep ([], s, st) with ⟨qsRev, v_unused, st1⟩
  rw [hq_eq] at hq_all
  obtain ⟨hst1_ext, hqs_len, _, hqs_lt, _, hqs_deg, _, hAB1⟩ := hq_all
  rcases c with _ | ⟨c0, cRest⟩
  · simp at hc_len
  simp only [List.head?_cons]
  set qs := qsRev.reverse
  have hqs_lt' : ∀ q ∈ qs, q < st1.gates.length := fun q hq => hqs_lt q (List.mem_reverse.1 hq)
  have hqs_deg' : ∀ q ∈ qs, stDeg st1 q ≤ (m + 1) * (d₀ + m + 1) := fun q hq =>
    hqs_deg q (List.mem_reverse.1 hq)
  let cStep : List ℕ × SLPState n → ℕ → List ℕ × SLPState n := fun acc idx0 =>
    let l := idx0 + 1
    let sCur := acc.2
    let (t1, s1) := if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur)
      else emitConst 0 sCur
    let (ac, s2) := emitMul a ((c0 :: cRest).getD (l - 1) 0) s1
    let (base, s3) := emitSub t1 ac s2
    let (res, s4) := if l ≥ 2 then
        (List.range (l - 1)).foldl
          (fun (inAcc : ℕ × SLPState n) j =>
            let qIdx := qs.getD (l - 2 - j) 0
            let cIdx := (c0 :: cRest).getD j 0
            let (prodIdx, sA) := emitMul qIdx cIdx inAcc.2
            emitSub inAcc.1 prodIdx sA)
          (base, s3)
      else (base, s3)
    (acc.1 ++ [res], s4)
  have h1_le_B : 1 ≤ B := by
    have : 1 ≤ dC + (r.length + 1) * (d₀ + r.length + 1) + r.length + 5 := by omega
    exact le_trans this hB_ge
  have hcfold : ∀ k, k ≤ m + 1 →
      let (out, stFin) := (List.range k).foldl cStep ([], st1)
      StExt st1 stFin ∧ AllDeg stFin B := by
    intro k hk
    induction k with
    | zero => exact ⟨stExt_refl _, hAB1⟩
    | succ k ih =>
      have ih_res := ih (Nat.le_of_succ_le hk)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases hacc_eq : (List.range k).foldl cStep ([], st1) with ⟨out, sCur⟩
      rw [hacc_eq] at ih_res; dsimp only at ih_res
      obtain ⟨hsc_ext, hABcur⟩ := ih_res
      simp only [cStep, berkowitzInStep_eq]
      set l := k + 1
      have hst_sCur : StExt st sCur := stExt_trans hst1_ext hsc_ext
      have ht1_spec : ∀ p : ℕ × SLPState n,
          p = (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur) else emitConst 0 sCur) →
          StExt sCur p.2 ∧ p.1 < p.2.gates.length ∧
          stDeg p.2 p.1 ≤ dC ∧ AllDeg p.2 B := by
        intro p hp
        subst hp
        by_cases hlt : l < (c0 :: cRest).length
        · rw [if_pos hlt]
          have hmem : (c0 :: cRest).getD l 0 ∈ c0 :: cRest := by
            rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
          refine ⟨stExt_refl _, lt_of_lt_of_le (hc _ hmem) hst_sCur.length_le, ?_, hABcur⟩
          rw [stDeg_of_stExt hst_sCur (hc _ hmem)]; exact hdc _ hmem
        · rw [if_neg hlt]
          have hcs := emitConst_struct 0 sCur
          have hB0 : AllDeg (emitConst 0 sCur).2 B :=
            allDeg_mono (allDeg_emitConst 0 sCur B hABcur) (max_le le_rfl h1_le_B)
          exact ⟨hcs.1, hcs.2.1, by rw [hcs.2.2.2]; exact hdC, hB0⟩
      generalize ht1_eq : (if l < (c0 :: cRest).length then ((c0 :: cRest).getD l 0, sCur)
        else emitConst 0 sCur) = pt1
      have ht1_res := ht1_spec pt1 ht1_eq.symm
      rcases pt1 with ⟨t1, s1⟩; dsimp only
      dsimp only at ht1_res
      obtain ⟨hs1_ext, ht1_lt, ht1_deg, hs1_B⟩ := ht1_res
      have hs1_all : StExt st s1 := stExt_trans hst_sCur hs1_ext
      have hlm1 : l - 1 < (c0 :: cRest).length := by omega
      have hcm1_mem : (c0 :: cRest).getD (l - 1) 0 ∈ (c0 :: cRest) := by
        rw [List.getD_eq_getElem _ _ hlm1]; exact List.getElem_mem hlm1
      have ha_deg1 : stDeg s1 a ≤ d₀ := by rw [stDeg_of_stExt hs1_all ha]; exact hda
      have hc_deg1 : stDeg s1 ((c0 :: cRest).getD (l - 1) 0) ≤ dC := by
        rw [stDeg_of_stExt hs1_all (hc _ hcm1_mem)]; exact hdc _ hcm1_mem
      have h1_le_mul : (m + 1) * (d₀ + m + 1) ≥ d₀ + 1 := by
        calc d₀ + 1 ≤ 1 * (d₀ + m + 1) := by omega
          _ ≤ (m + 1) * (d₀ + m + 1) := Nat.mul_le_mul_right _ (by omega)
      have hd0_le : d₀ ≤ (m + 1) * (d₀ + m + 1) := by omega
      have hs2_B := allDeg_emitMul a ((c0 :: cRest).getD (l - 1) 0) s1 B hs1_B
        (Nat.le_trans (Nat.add_le_add ha_deg1 hc_deg1)
          (Nat.le_trans (Nat.le_succ _) ((berkowitz_d0_le dC d₀ m hd0_le).trans hB_ge)))
      have hmul2 := emitMul_struct a ((c0 :: cRest).getD (l - 1) 0) s1
      generalize hm2_eq : emitMul a ((c0 :: cRest).getD (l - 1) 0) s1 = pm2
      rcases pm2 with ⟨ac, s2⟩; dsimp only
      rw [hm2_eq] at hs2_B hmul2; dsimp only at hs2_B hmul2
      obtain ⟨hs2e, _, _, hs2deg⟩ := hmul2
      have ht1_deg2 : stDeg s2 t1 ≤ dC := by rw [stDeg_of_stExt hs2e ht1_lt]; exact ht1_deg
      have hac_deg2 : stDeg s2 ac ≤ d₀ + dC := by
        rw [hs2deg]; exact Nat.add_le_add ha_deg1 hc_deg1
      have ht1_B : stDeg s2 t1 + 1 ≤ B :=
        (Nat.add_le_add_right ht1_deg2 1).trans ((berkowitz_dC_le dC d₀ m).trans hB_ge)
      have hac_B : stDeg s2 ac + 1 ≤ B :=
        (Nat.add_le_add_right hac_deg2 1).trans ((berkowitz_d0_le dC d₀ m hd0_le).trans hB_ge)
      have hs3_B := allDeg_emitSub' t1 ac s2 B hs2_B ht1_B hac_B
      have hsub3 := emitSub_struct t1 ac s2
      generalize hs3_eq : emitSub t1 ac s2 = ps3; rcases ps3 with ⟨base, s3⟩; dsimp only
      rw [hs3_eq] at hs3_B hsub3; dsimp only at hs3_B hsub3
      obtain ⟨hs3e, hs3lt, _, hs3deg⟩ := hsub3
      have hbase_deg : stDeg s3 base ≤ (m + 1) * (d₀ + m + 1) + dC + 1 := by
        rw [hs3deg]
        exact Nat.add_le_add_right (max_le (ht1_deg2.trans (Nat.le_add_left _ _))
          (hac_deg2.trans (Nat.add_le_add_right hd0_le dC))) 1
      have hs13 : StExt sCur s3 := stExt_trans hs1_ext (stExt_trans hs2e hs3e)
      by_cases hl2 : l ≥ 2
      · simp only [hl2, ↓reduceIte]
        have hl_le : l ≤ m + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ hk)
        have hin_res := berkowitzInStep_allDeg qs (c0 :: cRest) l base s3 st1 st B m d₀ dC
          (stExt_trans hsc_ext hs13) hst1_ext (by simp [qs, hqs_len]) hl_le hc_len
          hqs_lt' hqs_deg' hc hdc hs3lt hbase_deg hs3_B hB_ge (l - 1) le_rfl
        dsimp only at hin_res
        exact ⟨stExt_trans hsc_ext (stExt_trans hs13 hin_res.1), hin_res.2.2.2⟩
      · simp only [hl2, ↓reduceIte]
        exact ⟨stExt_trans hsc_ext hs13, hs3_B⟩
  rw [hq_eq]; dsimp only
  exact (hcfold (m + 1) le_rfl).2

theorem emitBerkowitzCharPoly_allDeg {n : ℕ} :
    ∀ (D : ℕ) (M : List (List ℕ)) (st : SLPState n) (B d₀ : ℕ),
      M.length = D → (∀ row ∈ M, row.length = D) →
      (∀ row ∈ M, ∀ i ∈ row, i < st.gates.length) →
      1 ≤ d₀ → (∀ row ∈ M, ∀ i ∈ row, stDeg st i ≤ d₀) →
      AllDeg st B → (D + 1) ^ 2 * (d₀ + D + 6) ≤ B →
      AllDeg (emitBerkowitzCharPoly D M st).2 B
  | 0, M, st, B, d₀, _, _, _, hd₀, _, hB, hB_ge => by
    unfold emitBerkowitzCharPoly
    refine allDeg_mono (allDeg_emitConst 1 st B hB) (max_le le_rfl ?_)
    nlinarith
  | m + 1, M, st, B, d₀, hM_len, hM_row, hM_lt, hd₀, hM_deg, hB, hB_ge => by
    unfold emitBerkowitzCharPoly
    have hze := emitConst_struct 0 st
    have hB0 : AllDeg (emitConst 0 st).2 B :=
      allDeg_mono (allDeg_emitConst 0 st B hB) (max_le le_rfl (by nlinarith))
    generalize hz_eq : emitConst 0 st = pz; rcases pz with ⟨z, st0⟩; dsimp only
    rw [hz_eq] at hze hB0; dsimp only at hze hB0
    obtain ⟨hze, hzlt, _, hzdeg⟩ := hze
    have hM_lt0 : ∀ row ∈ M, ∀ i ∈ row, i < st0.gates.length := fun row hrow i hi =>
      lt_of_lt_of_le (hM_lt row hrow i hi) hze.length_le
    have hM_deg0 : ∀ row ∈ M, ∀ i ∈ row, stDeg st0 i ≤ d₀ := fun row hrow i hi => by
      rw [stDeg_of_stExt hze (hM_lt row hrow i hi)]; exact hM_deg row hrow i hi
    have hsp := splitMat_struct M z st0 hzlt hM_len hM_row hM_lt0 d₀ hd₀ (by rw [hzdeg]; exact hd₀) hM_deg0
    generalize hsp_eq : splitMat M z = psp; rcases psp with ⟨a, r, s, M'⟩; dsimp only
    rw [hsp_eq] at hsp; dsimp only at hsp
    obtain ⟨ha_lt, ha_deg, hr_len, hr_lt, hr_deg, hs_len, hs_lt, hs_deg,
      hM'_len, hM'_row, hM'_lt, hM'_deg⟩ := hsp
    have hB1 : AllDeg (emitBerkowitzCharPoly m M' st0).2 B :=
      emitBerkowitzCharPoly_allDeg m M' st0 B d₀ hM'_len hM'_row hM'_lt hd₀ hM'_deg hB0
        (by nlinarith)
    have ih := emitBerkowitzCharPoly_struct m M' st0 hM'_len hM'_row hM'_lt d₀ hd₀ hM'_deg
    generalize hrec_eq : emitBerkowitzCharPoly m M' st0 = prec; rcases prec with ⟨cSub, st1⟩; dsimp only
    rw [hrec_eq] at ih hB1; dsimp only at ih hB1
    obtain ⟨hst1_ext, hcSub_len, hcSub_lt, _, hcSub_deg⟩ := ih
    refine emitBerkowitzStep_allDeg a r s M' cSub st1 B
      (lt_of_lt_of_le ha_lt hst1_ext.length_le)
      (fun i hi => lt_of_lt_of_le (hr_lt i hi) hst1_ext.length_le)
      (fun i hi => lt_of_lt_of_le (hs_lt i hi) hst1_ext.length_le)
      (fun row hrow i hi => lt_of_lt_of_le (hM'_lt row hrow i hi) hst1_ext.length_le)
      hcSub_lt (by omega) (by omega) (by omega) (fun row hrow => by rw [hM'_row row hrow, hr_len])
      d₀ ((m + 1) ^ 2 * (d₀ + m + 6)) hd₀ (by nlinarith)
      (by rw [stDeg_of_stExt hst1_ext ha_lt]; exact ha_deg)
      (fun i hi => by rw [stDeg_of_stExt hst1_ext (hr_lt i hi)]; exact hr_deg i hi)
      (fun i hi => by rw [stDeg_of_stExt hst1_ext (hs_lt i hi)]; exact hs_deg i hi)
      (fun row hrow i hi => by
        rw [stDeg_of_stExt hst1_ext (hM'_lt row hrow i hi)]; exact hM'_deg row hrow i hi)
      hcSub_deg hB1 ?_
    rw [hr_len]
    nlinarith

theorem emitBerkowitzDet_allDeg {n : ℕ} (D : ℕ) (M : List (List ℕ)) (st : SLPState n)
    (B d₀ : ℕ) (hM_len : M.length = D) (hM_row : ∀ row ∈ M, row.length = D)
    (hM_lt : ∀ row ∈ M, ∀ i ∈ row, i < st.gates.length) (hd₀ : 1 ≤ d₀)
    (hM_deg : ∀ row ∈ M, ∀ i ∈ row, stDeg st i ≤ d₀)
    (hB : AllDeg st B) (hB_ge : (D + 1) ^ 2 * (d₀ + D + 6) + 1 ≤ B) :
    AllDeg (emitBerkowitzDet D M st).2 B := by
  unfold emitBerkowitzDet
  have hcp := emitBerkowitzCharPoly_struct D M st hM_len hM_row hM_lt d₀ hd₀ hM_deg
  have hB1 := emitBerkowitzCharPoly_allDeg D M st B d₀ hM_len hM_row hM_lt hd₀ hM_deg hB
    (by omega)
  generalize hcp_eq : emitBerkowitzCharPoly D M st = pcp; rcases pcp with ⟨coeffs, st1⟩; dsimp only
  rw [hcp_eq] at hcp hB1; dsimp only at hcp hB1
  obtain ⟨_, hclen, hclt, _, hcdeg⟩ := hcp
  split_ifs
  · exact hB1
  · have hmem : coeffs.getD D 0 ∈ coeffs := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hpos_B : 2 ≤ (D + 1) ^ 2 * (d₀ + D + 6) + 1 := by
      have hsq : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hze := emitConst_struct 0 st1
    have hB2 : AllDeg (emitConst 0 st1).2 B :=
      allDeg_mono (allDeg_emitConst 0 st1 B hB1) (max_le le_rfl (by omega))
    generalize hz_eq : emitConst 0 st1 = pz; rcases pz with ⟨z, st2⟩; try dsimp only
    rw [hz_eq] at hze hB2; dsimp only at hze hB2
    obtain ⟨hze, hzlt, _, hzdeg⟩ := hze
    refine allDeg_emitSub' _ _ _ B hB2 (by rw [hzdeg]; omega) ?_
    rw [stDeg_of_stExt hze (hclt _ hmem)]
    have := hcdeg _ hmem
    omega

/-- Semantic evaluation of `berkowitzLinearDetSLP`: for any commutative ring `R` and any vector
`x : Fin n → R`, `(berkowitzLinearDetSLP D entries).eval x` equals the determinant of the
`D × D` matrix whose `(i, j)` entry evaluates `entries[i][j]`. -/
theorem berkowitzLinearDetSLP_eval {n D : ℕ} {R : Type*} [CommRing R]
    (entries : List (List (ℤ × List (ℤ × Fin n))))
    (hD_rows : entries.length = D) (hD_cols : ∀ row ∈ entries, row.length = D)
    (x : Fin n → R) :
    let evalEntry : (ℤ × List (ℤ × Fin n)) → R := fun e =>
      (e.1 : R) + (e.2.map fun p => (p.1 : R) * x p.2).sum
    let Mat : Matrix (Fin D) (Fin D) R := fun i j =>
      evalEntry ((entries.getD i []).getD j (0, []))
    (berkowitzLinearDetSLP D entries).eval x = Mat.det := by
  intro evalEntry Mat
  unfold berkowitzLinearDetSLP
  let colStep : List ℕ × SLPState n → (ℤ × List (ℤ × Fin n)) → List ℕ × SLPState n :=
    fun colAcc e =>
      let (idx, s') := emitLinearEntry e colAcc.2
      (colAcc.1 ++ [idx], s')
  let rowStep : List (List ℕ) × SLPState n → List (ℤ × List (ℤ × Fin n)) →
      List (List ℕ) × SLPState n := fun rowAcc row =>
    let (rIdxs, s1) := row.foldl colStep ([], rowAcc.2)
    (rowAcc.1 ++ [rIdxs], s1)
  have hcol : ∀ (row : List (ℤ × List (ℤ × Fin n))) (acc : List ℕ) (s0 : SLPState n),
      (∀ i ∈ acc, i < s0.gates.length) →
      let res := row.foldl colStep (acc, s0)
      StExt s0 res.2 ∧ acc <+: res.1 ∧ res.1.length = acc.length + row.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      (∀ k : ℕ, k < row.length →
        stVal res.2 x (res.1.getD (acc.length + k) 0) =
          evalEntry (row.getD k (0, []))) := by
    intro row
    induction row with
    | nil =>
      intro acc s0 hacc
      exact ⟨stExt_refl _, List.prefix_refl _, by simp, hacc, fun _ hk => by simp at hk⟩
    | cons e row ih =>
      intro acc s0 hacc
      simp only [List.foldl_cons, colStep]
      have hes := emitLinearEntry_struct e s0
      have hee := emitLinearEntry_eval e s0 x
      have hacc1 : ∀ i ∈ acc ++ [(emitLinearEntry e s0).1],
          i < (emitLinearEntry e s0).2.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hes.1.length_le
        · rw [List.mem_singleton.1 hi]; exact hes.2.1
      have ih_res := ih (acc ++ [(emitLinearEntry e s0).1]) (emitLinearEntry e s0).2 hacc1
      refine ⟨stExt_trans hes.1 ih_res.1,
        List.IsPrefix.trans (List.prefix_append _ _) ih_res.2.1, ?_, ih_res.2.2.2.1, ?_⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro k hk
        cases k with
        | zero =>
          rw [Nat.add_zero]
          obtain ⟨tail, htail⟩ := ih_res.2.1
          rw [← htail, List.append_assoc, List.getD_append_right _ _ _ _ (le_refl _),
            Nat.sub_self, List.singleton_append, List.getD_cons_zero]
          rw [stVal_of_stExt ih_res.1 x hes.2.1, hee]
          rfl
        | succ k' =>
          have hk' : k' < row.length := by simpa using hk
          have h1 := ih_res.2.2.2.2 k' hk'
          simp only [List.length_append, List.length_singleton] at h1
          have hidx : acc.length + (k' + 1) = acc.length + 1 + k' := by omega
          rw [hidx, h1]
          rfl
  have hrow : ∀ (rows : List (List (ℤ × List (ℤ × Fin n)))) (acc : List (List ℕ)) (s0 : SLPState n),
      (∀ r ∈ acc, ∀ i ∈ r, i < s0.gates.length) →
      (∀ r ∈ rows, r.length = D) →
      let res := rows.foldl rowStep (acc, s0)
      StExt s0 res.2 ∧ acc <+: res.1 ∧ res.1.length = acc.length + rows.length ∧
      (∀ r ∈ res.1, ∀ i ∈ r, i < res.2.gates.length) ∧
      (∀ r ∈ res.1, r.length = D ∨ ∃ r0 ∈ acc, r = r0) ∧
      (∀ i j : ℕ, i < rows.length → j < D →
        stVal res.2 x ((res.1.getD (acc.length + i) []).getD j 0) =
          evalEntry ((rows.getD i []).getD j (0, []))) := by
    intro rows
    induction rows with
    | nil =>
      intro acc s0 hacc _
      exact ⟨stExt_refl _, List.prefix_refl _, by simp, hacc,
        fun r hr => Or.inr ⟨r, hr, rfl⟩, fun _ _ hi => by simp at hi⟩
    | cons row rows ih =>
      intro acc s0 hacc hcols
      simp only [List.foldl_cons, rowStep]
      have hcr := hcol row [] s0 (by simp)
      set rIdxs := (row.foldl colStep ([], s0)).1
      set s1 := (row.foldl colStep ([], s0)).2
      have hacc1 : ∀ r ∈ acc ++ [rIdxs], ∀ i ∈ r, i < s1.gates.length := fun r hr i hi => by
        rcases List.mem_append.1 hr with hr | hr
        · exact lt_of_lt_of_le (hacc r hr i hi) hcr.1.length_le
        · rw [List.mem_singleton.1 hr] at hi; exact hcr.2.2.2.1 i hi
      have ih_res := ih (acc ++ [rIdxs]) s1 hacc1 (fun r hr => hcols r (List.mem_cons_of_mem _ hr))
      refine ⟨stExt_trans hcr.1 ih_res.1,
        List.IsPrefix.trans (List.prefix_append _ _) ih_res.2.1, ?_, ih_res.2.2.2.1, ?_, ?_⟩
      · rw [ih_res.2.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro r hr
        rcases ih_res.2.2.2.2.1 r hr with hD | ⟨r0, hr0, rfl⟩
        · exact Or.inl hD
        · rcases List.mem_append.1 hr0 with hr0 | hr0
          · exact Or.inr ⟨r, hr0, rfl⟩
          · rw [List.mem_singleton.1 hr0]
            exact Or.inl (by rw [hcr.2.2.1, hcols row List.mem_cons_self]; simp)
      · intro i j hi hj
        cases i with
        | zero =>
          rw [Nat.add_zero]
          obtain ⟨tail, htail⟩ := ih_res.2.1
          rw [← htail, List.append_assoc, List.getD_append_right _ _ _ _ (le_refl _),
            Nat.sub_self, List.singleton_append, List.getD_cons_zero]
          have hj_row : j < row.length := by rw [hcols row List.mem_cons_self]; exact hj
          have hj_r : j < rIdxs.length := by rw [hcr.2.2.1]; simpa using hj_row
          have hmem : rIdxs.getD j 0 ∈ rIdxs := by
            rw [List.getD_eq_getElem _ _ hj_r]; exact List.getElem_mem hj_r
          rw [stVal_of_stExt ih_res.1 x (hcr.2.2.2.1 _ hmem)]
          simpa using hcr.2.2.2.2 j hj_row
        | succ i' =>
          have hi' : i' < rows.length := by simpa using hi
          have h1 := ih_res.2.2.2.2.2 i' j hi' hj
          simp only [List.length_append, List.length_singleton] at h1
          have hidx : acc.length + (i' + 1) = acc.length + 1 + i' := by omega
          rw [hidx, h1]
          rfl
  have hmat := hrow entries [] ⟨[]⟩ (by simp) hD_cols
  rcases hmat_eq : entries.foldl rowStep ([], ⟨[]⟩) with ⟨matIdxs, st1⟩
  rw [hmat_eq] at hmat
  obtain ⟨_, _, hmat_len, hmat_lt, hmat_row', hmat_val⟩ := hmat
  have hmat_len' : matIdxs.length = D := by simpa [hD_rows] using hmat_len
  have hmat_row : ∀ r ∈ matIdxs, r.length = D := fun r hr => by
    rcases hmat_row' r hr with hD | ⟨_, hnot, _⟩
    · exact hD
    · simp at hnot
  let maxDeg : ℕ := (List.range st1.gates.length).foldr (fun i acc => max (stDeg st1 i) acc) 1
  have hmaxDeg_ge : 1 ≤ maxDeg := by
    have hfold : ∀ (l : List ℕ), 1 ≤ l.foldr (fun i acc => max (stDeg st1 i) acc) 1 := fun l => by
      induction l with
      | nil => exact le_rfl
      | cons _ _ ih => exact le_trans ih (le_max_right _ _)
    exact hfold _
  have hmaxDeg_mem : ∀ i < st1.gates.length, stDeg st1 i ≤ maxDeg := by
    intro i hi
    have hmem : ∀ (l : List ℕ), i ∈ l →
        stDeg st1 i ≤ l.foldr (fun j acc => max (stDeg st1 j) acc) 1 := by
      intro l hil
      induction l with
      | nil => simp at hil
      | cons a l ih =>
        rcases List.mem_cons.1 hil with rfl | hil
        · exact le_max_left _ _
        · exact le_trans (ih hil) (le_max_right _ _)
    exact hmem _ (List.mem_range.2 hi)
  have hdet_s := emitBerkowitzDet_struct D matIdxs st1 hmat_len' hmat_row hmat_lt maxDeg hmaxDeg_ge
    (fun _ hrow i hi => hmaxDeg_mem i (hmat_lt _ hrow _ hi))
  have hdet_e := emitBerkowitzDet_eval D Mat matIdxs st1 hmat_len' hmat_row hmat_lt x (fun i j => by
    simpa [Mat] using hmat_val i.1 j.1 (by omega) j.2)
  generalize hdet_eq : emitBerkowitzDet D matIdxs st1 = pdet; rcases pdet with ⟨detIdx, st2⟩; dsimp only
  rw [hdet_eq] at hdet_s hdet_e; dsimp only at hdet_s hdet_e
  obtain ⟨_, hdet_lt, _, _⟩ := hdet_s
  have hzc := emitConst_struct 0 st2
  generalize hz_eq : emitConst 0 st2 = pz; rcases pz with ⟨z, st3⟩; try dsimp only
  rw [hz_eq] at hzc; dsimp only at hzc
  obtain ⟨hze, hzlt, _, _⟩ := hzc
  have hsnoc : (⟨(emitAdd detIdx z st3).2.gates⟩ : SLP n).eval x = stVal st3 x detIdx := by
    have hgate : (emitAdd detIdx z st3).2.gates = st3.gates ++ [SLPGate.add detIdx z] := rfl
    rw [hgate]
    refine eval_snoc_add_zero st3 detIdx z x (lt_of_lt_of_le hdet_lt hze.length_le) hzlt ?_
    have hev := emitConst_eval (R := R) 0 st2 x
    rw [hz_eq] at hev; dsimp only at hev
    simpa [stVal] using hev
  try rw [hmat_eq]; try dsimp only
  try rw [hdet_eq]; try dsimp only
  try rw [hz_eq]; try dsimp only
  rw [hsnoc, stVal_of_stExt hze x hdet_lt, hdet_e]

/-- Total constant bit-length of all constants occurring in `entries`. -/
def entryConstBits {n : ℕ} (entries : List (List (ℤ × List (ℤ × Fin n)))) : ℕ :=
  (entries.map fun row =>
    (row.map fun e => bitLen e.1 + (e.2.map fun p => bitLen p.1).sum).sum).sum

private def ConstBitsExt {n : ℕ} (st st' : SLPState n) : Prop :=
  st.gates.length ≤ st'.gates.length ∧
  (st'.gates.map SLPGate.constBits).sum ≤
    (st.gates.map SLPGate.constBits).sum + 2 * (st'.gates.length - st.gates.length)

private lemma constBitsExt_refl {n : ℕ} (st : SLPState n) : ConstBitsExt st st :=
  ⟨le_rfl, by simp⟩

private lemma constBitsExt_trans {n : ℕ} {s1 s2 s3 : SLPState n}
    (h12 : ConstBitsExt s1 s2) (h23 : ConstBitsExt s2 s3) : ConstBitsExt s1 s3 := by
  refine ⟨le_trans h12.1 h23.1, ?_⟩
  have := h12.1; have := h23.1; have := h12.2; have := h23.2
  omega

private lemma constBitsExt_emitGate {n : ℕ} {g : SLPGate n} (hg : g.constBits ≤ 2)
    (st : SLPState n) : ConstBitsExt st (emitGate g st).2 := by
  refine ⟨by simp [emitGate], ?_⟩
  simp [emitGate, List.map_append, List.sum_append]
  omega

private lemma constBits_zero {n : ℕ} : (SLPGate.const (n := n) 0).constBits ≤ 2 := by
  change bitLen 0 ≤ 2; decide

private lemma constBits_one {n : ℕ} : (SLPGate.const (n := n) 1).constBits ≤ 2 := by
  change bitLen 1 ≤ 2; decide

private lemma emitDot_constBits {n : ℕ} (u v : List ℕ) (st : SLPState n) :
    ConstBitsExt st (emitDot u v st).2 := by
  unfold emitDot
  have h0 : ConstBitsExt st (emitConst 0 st).2 := constBitsExt_emitGate constBits_zero st
  have hfold : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × SLPState n),
      ConstBitsExt acc.2 (l.foldl (fun (accIdx, s) (a, b) =>
        let (p, s1) := emitMul a b s; emitAdd accIdx p s1) acc).2 := by
    intro l
    induction l with
    | nil => intro acc; exact constBitsExt_refl _
    | cons p l ih =>
      intro acc
      simp only [List.foldl_cons]
      have hm : ConstBitsExt acc.2 (emitMul p.1 p.2 acc.2).2 :=
        constBitsExt_emitGate (by simp [SLPGate.constBits]) acc.2
      have ha : ConstBitsExt (emitMul p.1 p.2 acc.2).2
          (emitAdd acc.1 (emitMul p.1 p.2 acc.2).1 (emitMul p.1 p.2 acc.2).2).2 :=
        constBitsExt_emitGate (by simp [SLPGate.constBits]) _
      exact constBitsExt_trans (constBitsExt_trans hm ha) (ih _)
  exact constBitsExt_trans h0 (hfold (u.zip v) _)

private lemma emitMatVec_constBits {n : ℕ} (M : List (List ℕ)) (v : List ℕ) (st : SLPState n) :
    ConstBitsExt st (emitMatVec M v st).2 := by
  unfold emitMatVec
  let mvStep : List ℕ × SLPState n → List ℕ → List ℕ × SLPState n := fun acc row =>
    let (d, s1) := emitDot row v acc.2; (acc.1 ++ [d], s1)
  have hfold : ∀ (rows : List (List ℕ)) (acc : List ℕ × SLPState n),
      ConstBitsExt acc.2 (rows.foldl mvStep acc).2 := by
    intro rows
    induction rows with
    | nil => intro acc; exact constBitsExt_refl _
    | cons r rows ih =>
      intro acc
      rw [List.foldl_cons]
      have h1 : ConstBitsExt acc.2 (emitDot r v acc.2).2 := emitDot_constBits r v acc.2
      have h2 : (mvStep acc r).2 = (emitDot r v acc.2).2 := rfl
      exact constBitsExt_trans h1 (h2 ▸ ih (mvStep acc r))
  exact hfold M ([], st)

private lemma emitBerkowitzStep_constBits {n : ℕ} (a : ℕ) (r s : List ℕ)
    (M' : List (List ℕ)) (c : List ℕ) (st : SLPState n) :
    ConstBitsExt st (emitBerkowitzStep a r s M' c st).2 := by
  unfold emitBerkowitzStep
  set qStep : List ℕ × List ℕ × SLPState n → ℕ → List ℕ × List ℕ × SLPState n :=
    fun (qs, v, sCur) _ =>
      let (q, s1) := emitDot r v sCur
      let (vNext, s2) := emitMatVec M' v s1
      (q :: qs, vNext, s2)
  have hq : ∀ (ks : List ℕ) (acc : List ℕ × List ℕ × SLPState n),
      ConstBitsExt acc.2.2 (ks.foldl qStep acc).2.2 := by
    intro ks
    induction ks with
    | nil => intro acc; exact constBitsExt_refl _
    | cons _ ks ih =>
      intro acc
      rw [List.foldl_cons]
      have h1 : ConstBitsExt acc.2.2 (emitDot r acc.2.1 acc.2.2).2 := emitDot_constBits r acc.2.1 acc.2.2
      have h2 : ConstBitsExt (emitDot r acc.2.1 acc.2.2).2
          (emitMatVec M' acc.2.1 (emitDot r acc.2.1 acc.2.2).2).2 :=
        emitMatVec_constBits M' acc.2.1 _
      have h3 : (qStep acc 0).2.2 = (emitMatVec M' acc.2.1 (emitDot r acc.2.1 acc.2.2).2).2 := rfl
      have h4 : ConstBitsExt (qStep acc 0).2.2 (ks.foldl qStep (qStep acc 0)).2.2 := ih (qStep acc 0)
      change ConstBitsExt acc.2.2 (ks.foldl qStep (qStep acc 0)).2.2
      exact constBitsExt_trans (constBitsExt_trans h1 h2) (h3 ▸ h4)
  have hst1 : ConstBitsExt st ((List.range r.length).foldl qStep ([], s, st)).2.2 :=
    hq (List.range r.length) ([], s, st)
  rcases hq_eq : (List.range r.length).foldl qStep ([], s, st) with ⟨qsRev, v_un, st1⟩
  rw [hq_eq] at hst1; dsimp only at hst1
  have hst2 : ConstBitsExt st1 (match c.head? with | some hd => (hd, st1) | none => emitConst 1 st1).2 := by
    cases c.head? with
    | none => exact constBitsExt_emitGate constBits_one st1
    | some _ => exact constBitsExt_refl st1
  rcases hc0_eq : (match c.head? with | some hd => (hd, st1) | none => emitConst 1 st1) with ⟨c0, st2⟩
  rw [hc0_eq] at hst2; dsimp only at hst2
  set qs := qsRev.reverse
  let inStep : ℕ → ℕ × SLPState n → ℕ → ℕ × SLPState n := fun l inAcc j =>
    let qIdx := qs.getD (l - 2 - j) 0
    let cIdx := c.getD j 0
    let (prodIdx, sA) := emitMul qIdx cIdx inAcc.2
    emitSub inAcc.1 prodIdx sA
  have hin2 : ∀ (l : ℕ) (js : List ℕ) (acc : ℕ × SLPState n),
      ConstBitsExt acc.2 (js.foldl (inStep l) acc).2 := by
    intro l js
    induction js with
    | nil => intro acc; exact constBitsExt_refl _
    | cons j js ih =>
      intro acc
      rw [List.foldl_cons]
      have hm : ConstBitsExt acc.2 (emitMul (qs.getD (l - 2 - j) 0) (c.getD j 0) acc.2).2 :=
        constBitsExt_emitGate (by simp [SLPGate.constBits]) acc.2
      generalize hm_eq : emitMul (qs.getD (l - 2 - j) 0) (c.getD j 0) acc.2 = pm
      rcases pm with ⟨prodIdx, sA⟩
      rw [hm_eq] at hm; dsimp only at hm
      have hs : ConstBitsExt sA (emitSub acc.1 prodIdx sA).2 :=
        constBitsExt_emitGate (by simp [SLPGate.constBits]) sA
      have heq : (inStep l acc j).2 = (emitSub acc.1 prodIdx sA).2 := by
        dsimp only [inStep]; rw [hm_eq]
      exact constBitsExt_trans (constBitsExt_trans hm (heq ▸ hs)) (ih (inStep l acc j))
  let cStep : List ℕ × SLPState n → ℕ → List ℕ × SLPState n := fun acc idx0 =>
    let l := idx0 + 1
    let sCur := acc.2
    let (t1, s1) := if l < c.length then (c.getD l 0, sCur) else emitConst 0 sCur
    let (ac, s2) := emitMul a (c.getD (l - 1) 0) s1
    let (base, s3) := emitSub t1 ac s2
    let (res, s4) := if l ≥ 2 then
        (List.range (l - 1)).foldl (inStep l) (base, s3)
      else (base, s3)
    (acc.1 ++ [res], s4)
  have hcfold : ∀ (idxs : List ℕ) (acc : List ℕ × SLPState n),
      ConstBitsExt acc.2 (idxs.foldl cStep acc).2 := by
    intro idxs
    induction idxs with
    | nil => intro acc; exact constBitsExt_refl _
    | cons idx0 idxs ih =>
      intro acc
      rw [List.foldl_cons]
      set l := idx0 + 1
      have hs1 : ConstBitsExt acc.2
          (if l < c.length then (c.getD l 0, acc.2) else emitConst 0 acc.2).2 := by
        split_ifs
        · exact constBitsExt_refl _
        · exact constBitsExt_emitGate constBits_zero acc.2
      generalize h1_eq : (if l < c.length then (c.getD l 0, acc.2) else emitConst 0 acc.2) = p1
      rcases p1 with ⟨t1, s1⟩
      rw [h1_eq] at hs1; dsimp only at hs1
      have hs2 : ConstBitsExt s1 (emitMul a (c.getD (l - 1) 0) s1).2 :=
        constBitsExt_emitGate (by simp [SLPGate.constBits]) s1
      generalize h2_eq : emitMul a (c.getD (l - 1) 0) s1 = p2
      rcases p2 with ⟨ac, s2⟩
      rw [h2_eq] at hs2; dsimp only at hs2
      have hs3 : ConstBitsExt s2 (emitSub t1 ac s2).2 :=
        constBitsExt_emitGate (by simp [SLPGate.constBits]) s2
      generalize h3_eq : emitSub t1 ac s2 = p3
      rcases p3 with ⟨base, s3⟩
      rw [h3_eq] at hs3; dsimp only at hs3
      have hs4 : ConstBitsExt s3
          (if l ≥ 2 then (List.range (l - 1)).foldl (inStep l) (base, s3) else (base, s3)).2 := by
        split_ifs
        · exact hin2 l (List.range (l - 1)) (base, s3)
        · exact constBitsExt_refl _
      have heq : (cStep acc idx0).2 =
          (if l ≥ 2 then (List.range (l - 1)).foldl (inStep l) (base, s3) else (base, s3)).2 := by
        dsimp only [cStep]
        rw [h1_eq]; dsimp only; rw [h2_eq]; dsimp only; rw [h3_eq]
      exact constBitsExt_trans
        (constBitsExt_trans (constBitsExt_trans (constBitsExt_trans hs1 hs2) hs3) (heq ▸ hs4))
        (ih (cStep acc idx0))
  dsimp only
  rw [hq_eq]; dsimp only
  rw [hc0_eq]; dsimp only
  exact constBitsExt_trans (constBitsExt_trans hst1 hst2) (hcfold (List.range (r.length + 1)) ([], st2))

private lemma emitBerkowitzCharPoly_constBits {n : ℕ} :
    ∀ (D : ℕ) (M : List (List ℕ)) (st : SLPState n),
      ConstBitsExt st (emitBerkowitzCharPoly D M st).2
  | 0, _, st => constBitsExt_emitGate constBits_one st
  | m + 1, M, st => by
    unfold emitBerkowitzCharPoly
    have h0 : ConstBitsExt st (emitConst 0 st).2 := constBitsExt_emitGate constBits_zero st
    generalize hz : emitConst 0 st = pz; rcases pz with ⟨z, st0⟩; dsimp only
    rw [hz] at h0; dsimp only at h0
    generalize hsp : splitMat M z = psp; rcases psp with ⟨a, r, s, M'⟩; dsimp only
    have h1 := emitBerkowitzCharPoly_constBits m M' st0
    generalize hcp : emitBerkowitzCharPoly m M' st0 = pcp; rcases pcp with ⟨cSub, st1⟩; dsimp only
    rw [hcp] at h1; dsimp only at h1
    have h2 := emitBerkowitzStep_constBits a r s M' cSub st1
    exact constBitsExt_trans (constBitsExt_trans h0 h1) h2

private lemma emitBerkowitzDet_constBits {n : ℕ} (D : ℕ) (M : List (List ℕ)) (st : SLPState n) :
    ConstBitsExt st (emitBerkowitzDet D M st).2 := by
  unfold emitBerkowitzDet
  have hcp := emitBerkowitzCharPoly_constBits D M st
  split_ifs
  · exact hcp
  · have h0 := constBitsExt_emitGate constBits_zero (emitBerkowitzCharPoly D M st).2
    have hs := constBitsExt_emitGate (n := n)
      (g := .sub (emitConst 0 (emitBerkowitzCharPoly D M st).2).1 ((emitBerkowitzCharPoly D M st).1.getD D 0))
      (by simp [SLPGate.constBits]) (emitConst 0 (emitBerkowitzCharPoly D M st).2).2
    exact constBitsExt_trans (constBitsExt_trans hcp h0) hs

private lemma emitLinearEntry_constBits {n : ℕ} (e : ℤ × List (ℤ × Fin n)) (st : SLPState n) :
    ((emitLinearEntry e st).2.gates.map SLPGate.constBits).sum =
      (st.gates.map SLPGate.constBits).sum + bitLen e.1 + (e.2.map fun p => bitLen p.1).sum := by
  unfold emitLinearEntry
  have h0 : (((emitConst e.1 st).2.gates).map SLPGate.constBits).sum =
      (st.gates.map SLPGate.constBits).sum + bitLen e.1 := by
    simp [emitConst, emitGate, List.map_append, List.sum_append, SLPGate.constBits]
  have hfold : ∀ (l : List (ℤ × Fin n)) (acc : ℕ × SLPState n),
      ((l.foldl (fun (acc : ℕ × SLPState n) (a, v) =>
        let (ca, s1) := emitConst a acc.2
        let (xv, s2) := emitVar v s1
        let (pr, s3) := emitMul ca xv s2
        emitAdd acc.1 pr s3) acc).2.gates.map SLPGate.constBits).sum =
        (acc.2.gates.map SLPGate.constBits).sum + (l.map fun p => bitLen p.1).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p l ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp [emitConst, emitVar, emitMul, emitAdd, emitGate, List.map_append, List.sum_append,
        SLPGate.constBits]
      omega
  rw [hfold, h0]

/-- Gate-count, size, and degree upper bounds for `berkowitzLinearDetSLP`. -/
theorem berkowitzLinearDetSLP_struct {n D maxTerms : ℕ}
    (entries : List (List (ℤ × List (ℤ × Fin n))))
    (hD_rows : entries.length = D) (hD_cols : ∀ row ∈ entries, row.length = D)
    (hTerms : ∀ row ∈ entries, ∀ e ∈ row, e.2.length ≤ maxTerms) :
    (berkowitzLinearDetSLP D entries).gates.length ≤
      (D + 1) ^ 4 * 5 + D ^ 2 * (1 + 4 * maxTerms) + 4 ∧
    (berkowitzLinearDetSLP D entries).size ≤
      3 * ((D + 1) ^ 4 * 5 + 4) + D ^ 2 * (1 + 4 * maxTerms) + entryConstBits entries ∧
    (berkowitzLinearDetSLP D entries).deg ≤ (D + 1) ^ 2 * (2 + maxTerms + D + 6) + 2 := by
  unfold berkowitzLinearDetSLP
  let colStep : List ℕ × SLPState n → (ℤ × List (ℤ × Fin n)) → List ℕ × SLPState n :=
    fun colAcc e =>
      let (idx, s') := emitLinearEntry e colAcc.2
      (colAcc.1 ++ [idx], s')
  let rowStep : List (List ℕ) × SLPState n → List (ℤ × List (ℤ × Fin n)) →
      List (List ℕ) × SLPState n := fun rowAcc row =>
    let (rIdxs, s1) := row.foldl colStep ([], rowAcc.2)
    (rowAcc.1 ++ [rIdxs], s1)
  have hcol : ∀ (row : List (ℤ × List (ℤ × Fin n))) (acc : List ℕ) (s0 : SLPState n),
      (∀ i ∈ acc, i < s0.gates.length) →
      (∀ e ∈ row, e.2.length ≤ maxTerms) →
      AllDeg s0 (2 + maxTerms) →
      (∀ i ∈ acc, stDeg s0 i ≤ 2 + maxTerms) →
      let res := row.foldl colStep (acc, s0)
      StExt s0 res.2 ∧ res.1.length = acc.length + row.length ∧
      (∀ i ∈ res.1, i < res.2.gates.length) ∧
      res.2.gates.length ≤ s0.gates.length + row.length * (1 + 4 * maxTerms) ∧
      AllDeg res.2 (2 + maxTerms) ∧
      (∀ i ∈ res.1, stDeg res.2 i ≤ 2 + maxTerms) := by
    intro row
    induction row with
    | nil =>
      intro acc s0 hacc _ hA hdeg
      exact ⟨stExt_refl _, by simp, hacc, by simp, hA, hdeg⟩
    | cons e row ih =>
      intro acc s0 hacc ht hA hdeg
      simp only [List.foldl_cons, colStep]
      have hes := emitLinearEntry_struct e s0
      have heA := emitLinearEntry_allDeg e s0 (2 + maxTerms) hA
      have heTerms := ht e List.mem_cons_self
      have heA' : AllDeg (emitLinearEntry e s0).2 (2 + maxTerms) :=
        allDeg_mono heA (max_le le_rfl (by omega))
      have hacc1 : ∀ i ∈ acc ++ [(emitLinearEntry e s0).1],
          i < (emitLinearEntry e s0).2.gates.length := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · exact lt_of_lt_of_le (hacc i hi) hes.1.length_le
        · rw [List.mem_singleton.1 hi]; exact hes.2.1
      have hdeg1 : ∀ i ∈ acc ++ [(emitLinearEntry e s0).1],
          stDeg (emitLinearEntry e s0).2 i ≤ 2 + maxTerms := fun i hi => by
        rcases List.mem_append.1 hi with hi | hi
        · rw [stDeg_of_stExt hes.1 (hacc i hi)]; exact hdeg i hi
        · rw [List.mem_singleton.1 hi]; exact hes.2.2.2.trans (by omega)
      have ih_res := ih (acc ++ [(emitLinearEntry e s0).1]) (emitLinearEntry e s0).2
        hacc1 (fun e' he' => ht e' (List.mem_cons_of_mem _ he')) heA' hdeg1
      refine ⟨stExt_trans hes.1 ih_res.1, ?_, ih_res.2.2.1, ?_, ih_res.2.2.2.2.1, ih_res.2.2.2.2.2⟩
      · rw [ih_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have h1 : (emitLinearEntry e s0).2.gates.length ≤ s0.gates.length + (1 + 4 * maxTerms) := by
          rw [hes.2.2.1]; omega
        have h2 := ih_res.2.2.2.1
        set stepSz := 1 + 4 * maxTerms
        have hmul : (e :: row).length * stepSz = stepSz + row.length * stepSz := by
          simp only [List.length_cons, Nat.succ_mul]; ring
        dsimp only [stepSz] at h1 h2 hmul ⊢
        linarith
  have hrow : ∀ (rows : List (List (ℤ × List (ℤ × Fin n)))) (acc : List (List ℕ)) (s0 : SLPState n),
      (∀ r ∈ acc, ∀ i ∈ r, i < s0.gates.length) →
      (∀ r ∈ rows, r.length = D) →
      (∀ r ∈ rows, ∀ e ∈ r, e.2.length ≤ maxTerms) →
      AllDeg s0 (2 + maxTerms) →
      (∀ r ∈ acc, ∀ i ∈ r, stDeg s0 i ≤ 2 + maxTerms) →
      let res := rows.foldl rowStep (acc, s0)
      StExt s0 res.2 ∧ res.1.length = acc.length + rows.length ∧
      (∀ r ∈ res.1, ∀ i ∈ r, i < res.2.gates.length) ∧
      (∀ r ∈ res.1, r.length = D ∨ ∃ r0 ∈ acc, r = r0) ∧
      res.2.gates.length ≤ s0.gates.length + rows.length * D * (1 + 4 * maxTerms) ∧
      AllDeg res.2 (2 + maxTerms) ∧
      (∀ r ∈ res.1, ∀ i ∈ r, stDeg res.2 i ≤ 2 + maxTerms) := by
    intro rows
    induction rows with
    | nil =>
      intro acc s0 hacc _ _ hA hdeg
      exact ⟨stExt_refl _, by simp, hacc, fun r hr => Or.inr ⟨r, hr, rfl⟩, by simp, hA, hdeg⟩
    | cons row rows ih =>
      intro acc s0 hacc hcols hts hA hdeg
      simp only [List.foldl_cons, rowStep]
      have hcr := hcol row [] s0 (by simp) (hts row List.mem_cons_self) hA (by simp)
      set rIdxs := (row.foldl colStep ([], s0)).1
      set s1 := (row.foldl colStep ([], s0)).2
      have hacc1 : ∀ r ∈ acc ++ [rIdxs], ∀ i ∈ r, i < s1.gates.length := fun r hr i hi => by
        rcases List.mem_append.1 hr with hr | hr
        · exact lt_of_lt_of_le (hacc r hr i hi) hcr.1.length_le
        · rw [List.mem_singleton.1 hr] at hi; exact hcr.2.2.1 i hi
      have hdeg1 : ∀ r ∈ acc ++ [rIdxs], ∀ i ∈ r, stDeg s1 i ≤ 2 + maxTerms := fun r hr i hi => by
        rcases List.mem_append.1 hr with hr | hr
        · rw [stDeg_of_stExt hcr.1 (hacc r hr i hi)]; exact hdeg r hr i hi
        · rw [List.mem_singleton.1 hr] at hi; exact hcr.2.2.2.2.2 i hi
      have ih_res := ih (acc ++ [rIdxs]) s1 hacc1
        (fun r hr => hcols r (List.mem_cons_of_mem _ hr))
        (fun r hr => hts r (List.mem_cons_of_mem _ hr))
        hcr.2.2.2.2.1 hdeg1
      refine ⟨stExt_trans hcr.1 ih_res.1, ?_, ih_res.2.2.1, ?_, ?_,
        ih_res.2.2.2.2.2.1, ih_res.2.2.2.2.2.2⟩
      · rw [ih_res.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · intro r hr
        rcases ih_res.2.2.2.1 r hr with hD | ⟨r0, hr0, rfl⟩
        · exact Or.inl hD
        · rcases List.mem_append.1 hr0 with hr0 | hr0
          · exact Or.inr ⟨r, hr0, rfl⟩
          · rw [List.mem_singleton.1 hr0]
            exact Or.inl (by rw [hcr.2.1, hcols row List.mem_cons_self]; simp)
      · have h1 : s1.gates.length ≤ s0.gates.length + D * (1 + 4 * maxTerms) := by
          rw [← hcols row List.mem_cons_self]; exact hcr.2.2.2.1
        have h2 := ih_res.2.2.2.2.1
        set rowSz := D * (1 + 4 * maxTerms)
        have hmul : (row :: rows).length * rowSz = rowSz + rows.length * rowSz := by
          simp only [List.length_cons]; ring
        dsimp only [rowSz] at h1 h2 hmul ⊢
        linarith
  have hA0 : AllDeg (⟨[]⟩ : SLPState n) (2 + maxTerms) := fun i hi => by simp at hi
  have hmat := hrow entries [] ⟨[]⟩ (by simp) hD_cols hTerms hA0 (by simp)
  rcases hmat_eq : entries.foldl rowStep ([], ⟨[]⟩) with ⟨matIdxs, st1⟩
  rw [hmat_eq] at hmat; dsimp only at hmat
  obtain ⟨_, hmat_len, hmat_lt, hmat_row', hst1_len, hA1, hmat_deg⟩ := hmat
  have hmat_len' : matIdxs.length = D := by simpa [hD_rows] using hmat_len
  have hmat_row : ∀ r ∈ matIdxs, r.length = D := fun r hr => by
    rcases hmat_row' r hr with hD | ⟨_, hnot, _⟩
    · exact hD
    · simp at hnot
  have hdet_s := emitBerkowitzDet_struct D matIdxs st1 hmat_len' hmat_row hmat_lt
    (2 + maxTerms) (by omega) hmat_deg
  have h1sq : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hmono_deg : 2 + maxTerms ≤ (D + 1) ^ 2 * (2 + maxTerms + D + 6) + 1 := by
    have : 2 + maxTerms ≤ 1 * (2 + maxTerms + D + 6) := by omega
    nlinarith
  have hdet_A := emitBerkowitzDet_allDeg D matIdxs st1 ((D + 1) ^ 2 * (2 + maxTerms + D + 6) + 1)
    (2 + maxTerms) hmat_len' hmat_row hmat_lt (by omega) hmat_deg
    (allDeg_mono hA1 hmono_deg) le_rfl
  generalize hdet_eq : emitBerkowitzDet D matIdxs st1 = pdet; rcases pdet with ⟨detIdx, st2⟩; dsimp only
  rw [hdet_eq] at hdet_s hdet_A; dsimp only at hdet_s hdet_A
  obtain ⟨_, hdet_lt, hst2_len, hdet_deg⟩ := hdet_s
  have hzc := emitConst_struct 0 st2
  have hB3 : AllDeg (emitConst 0 st2).2 ((D + 1) ^ 2 * (2 + maxTerms + D + 6) + 2) :=
    allDeg_mono (allDeg_emitConst 0 st2 _ hdet_A) (max_le (by omega) (by omega))
  generalize hz_eq : emitConst 0 st2 = pz; rcases pz with ⟨z, st3⟩; try dsimp only
  rw [hz_eq] at hzc hB3; dsimp only at hzc hB3
  obtain ⟨hze, hzlt, hzlen, hzdeg⟩ := hzc
  have had := emitAdd_struct detIdx z st3
  have hB4 : AllDeg (emitAdd detIdx z st3).2 ((D + 1) ^ 2 * (2 + maxTerms + D + 6) + 2) :=
    allDeg_emitAdd' detIdx z st3 _ hB3
      (by rw [stDeg_of_stExt hze hdet_lt]; omega) (by rw [hzdeg]; omega)
  generalize ha_eq : emitAdd detIdx z st3 = pa; rcases pa with ⟨res, st4⟩; try dsimp only
  rw [ha_eq] at had hB4; dsimp only at had hB4
  obtain ⟨_, _, halen, _⟩ := had
  have hst1_le : st1.gates.length ≤ D ^ 2 * (1 + 4 * maxTerms) := by
    rw [hD_rows] at hst1_len
    simpa [Nat.pow_two, Nat.mul_assoc] using hst1_len
  have hcol_bits : ∀ (row : List (ℤ × List (ℤ × Fin n))) (acc : List ℕ) (s0 : SLPState n),
      ((row.foldl colStep (acc, s0)).2.gates.map SLPGate.constBits).sum =
        (s0.gates.map SLPGate.constBits).sum +
          (row.map fun e => bitLen e.1 + (e.2.map fun p => bitLen p.1).sum).sum := by
    intro row
    induction row with
    | nil => intro acc s0; simp
    | cons e row ih =>
      intro acc s0
      simp only [List.foldl_cons, colStep, List.map_cons, List.sum_cons]
      rw [ih, emitLinearEntry_constBits]
      omega
  have hrow_bits : ∀ (rows : List (List (ℤ × List (ℤ × Fin n))))
      (acc : List (List ℕ)) (s0 : SLPState n),
      ((rows.foldl rowStep (acc, s0)).2.gates.map SLPGate.constBits).sum =
        (s0.gates.map SLPGate.constBits).sum + entryConstBits rows := by
    intro rows
    induction rows with
    | nil => intro acc s0; simp [entryConstBits]
    | cons row rows ih =>
      intro acc s0
      simp only [List.foldl_cons, rowStep, entryConstBits, List.map_cons, List.sum_cons]
      rw [ih, hcol_bits]
      simp only [entryConstBits]
      omega
  have hst1_bits : (st1.gates.map SLPGate.constBits).sum = entryConstBits entries := by
    have hb := hrow_bits entries [] ⟨[]⟩
    rw [hmat_eq] at hb
    simpa using hb
  have hdet_bits : ConstBitsExt st1 st2 := by
    have hb := emitBerkowitzDet_constBits D matIdxs st1
    rw [hdet_eq] at hb
    exact hb
  have hst3_bits : ConstBitsExt st2 st3 := by
    have hb : ConstBitsExt st2 (emitConst 0 st2).2 := constBitsExt_emitGate (n := n) constBits_zero st2
    rw [hz_eq] at hb
    exact hb
  have hst4_bits : ConstBitsExt st3 st4 := by
    have hb : ConstBitsExt st3 (emitAdd detIdx z st3).2 :=
      constBitsExt_emitGate (n := n) (g := .add detIdx z) (by simp [SLPGate.constBits]) st3
    rw [ha_eq] at hb
    exact hb
  have htot_bits := constBitsExt_trans hdet_bits (constBitsExt_trans hst3_bits hst4_bits)
  try rw [hmat_eq]; try dsimp only
  try rw [hdet_eq]; try dsimp only
  try rw [hz_eq]; try dsimp only
  try rw [ha_eq]; try dsimp only
  refine ⟨?_, ?_, slp_deg_le_of_allDeg _ _ hB4⟩
  · omega
  · dsimp only [SLP.size]
    have hlen14 := htot_bits.1
    have hsum14 := htot_bits.2
    rw [hst1_bits] at hsum14
    omega

/-- Query-count bound for `berkowitzDetSLPP`. -/
theorem berkowitzDetSLPP_queries (o : GOracle) {n : ℕ} (D : ℕ)
    (entries : List (List (ℤ × List (ℤ × Fin n)))) :
    (berkowitzDetSLPP D entries).queries o =
      D ^ 4 + (entries.map fun row => (row.map fun e => e.2.length + 1).sum).sum + 1 := by
  unfold berkowitzDetSLPP
  rw [Prog.queries_bind, queries_stepsP]
  simp

/-- Cost bound for `berkowitzDetSLPP`. -/
theorem berkowitzDetSLPP_cost (o : GOracle) {K₀ : ℕ}
    (hK₀ : ∀ q : Query, o.cost q ≤ K₀ * (q.size + 2) ^ K₀) {n : ℕ} (D : ℕ)
    (entries : List (List (ℤ × List (ℤ × Fin n)))) :
    (berkowitzDetSLPP D entries).cost o ≤
      (D ^ 4 + (entries.map fun row => (row.map fun e => e.2.length + 1).sum).sum + 1) *
        (K₀ * 3 ^ K₀) := by
  unfold berkowitzDetSLPP
  rw [Prog.cost_bind, Prog.cost_pure', add_zero]
  exact cost_stepsP hK₀ _

/-- Execution result of `berkowitzDetSLPP`. -/
theorem berkowitzDetSLPP_run (o : GOracle) {n : ℕ} (D : ℕ)
    (entries : List (List (ℤ × List (ℤ × Fin n)))) :
    (berkowitzDetSLPP D entries).run o = berkowitzLinearDetSLP D entries := by
  unfold berkowitzDetSLPP
  simp

end DAGSemantics

end DAGProofs


/-! ## Part 2: Characteristic-2 quadratic spaces, transvections, and orthogonal counts -/

section Char2Quad

/-- A characteristic-2 quadratic space `(V, Q, B)` over a field `F` of characteristic `2`. -/
structure Char2QuadSpace (F V : Type*) [Field F] [CharP F 2] [AddCommGroup V] [Module F V] where
  Q : V → F
  B : V → V → F
  polar : ∀ u v, Q (u + v) = Q u + Q v + B u v
  Q_smul : ∀ (a : F) (u : V), Q (a • u) = a ^ 2 * Q u
  B_add_left : ∀ u v w, B (u + v) w = B u w + B v w
  B_smul_left : ∀ (a : F) (u v : V), B (a • u) v = a * B u v
  B_symm : ∀ u v, B u v = B v u

namespace Char2QuadSpace

variable {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
variable (qs : Char2QuadSpace F V)

theorem two_eq_zero (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem B_self (u : V) : qs.B u u = 0 := by
  have h := qs.polar u u
  have hu2 : qs.Q (u + u) = qs.Q ((2 : F) • u) := by
    rw [← two_smul F u]
  rw [CharTwo.two_eq_zero, zero_smul] at hu2
  have h0 : qs.Q 0 = 0 := by
    have := qs.Q_smul 0 0
    simpa using this
  rw [h0] at hu2
  rw [hu2, two_eq_zero (qs.Q u), zero_add] at h
  exact h.symm

theorem B_add_right (u v w : V) : qs.B u (v + w) = qs.B u v + qs.B u w := by
  rw [qs.B_symm, qs.B_add_left, qs.B_symm v u, qs.B_symm w u]

theorem B_smul_right (a : F) (u v : V) : qs.B u (a • v) = a * qs.B u v := by
  rw [qs.B_symm, qs.B_smul_left, qs.B_symm]

/-- Orthogonal transvection `t_w(v) = v + B(v, w) • w` for `w` with `Q(w) = 1`. -/
def transv (w : V) (_hw : qs.Q w = 1) : V →ₗ[F] V where
  toFun v := v + qs.B v w • w
  map_add' u v := by
    simp only [qs.B_add_left, add_smul]
    abel
  map_smul' a v := by
    simp only [qs.B_smul_left, smul_add, smul_smul, RingHom.id_apply]

theorem transv_apply (w : V) (hw : qs.Q w = 1) (v : V) :
    qs.transv w hw v = v + qs.B v w • w := rfl

/-- Transvections preserve `Q`. -/
theorem transv_preserves_Q (w : V) (hw : qs.Q w = 1) (v : V) :
    qs.Q (qs.transv w hw v) = qs.Q v := by
  rw [transv_apply, qs.polar, qs.Q_smul, hw, mul_one, qs.B_smul_right]
  have hsum : qs.B v w ^ 2 + qs.B v w * qs.B v w = 0 := by
    rw [sq]
    exact two_eq_zero _
  calc qs.Q v + qs.B v w ^ 2 + qs.B v w * qs.B v w
      = qs.Q v + (qs.B v w ^ 2 + qs.B v w * qs.B v w) := by ring
    _ = qs.Q v + 0 := by rw [hsum]
    _ = qs.Q v := add_zero _

/-- Every orthogonal transvection is an involution: `t_w(t_w(v)) = v`. -/
theorem transv_involution (w : V) (hw : qs.Q w = 1) (v : V) :
    qs.transv w hw (qs.transv w hw v) = v := by
  simp only [transv_apply, qs.B_add_left, qs.B_smul_left, qs.B_self, mul_zero, add_zero]
  rw [add_assoc, ← add_smul, two_eq_zero, zero_smul, add_zero]

/-- Transvections preserve `B`. -/
theorem transv_preserves_B (w : V) (hw : qs.Q w = 1) (u v : V) :
    qs.B (qs.transv w hw u) (qs.transv w hw v) = qs.B u v := by
  have h1 := qs.polar (qs.transv w hw u) (qs.transv w hw v)
  rw [← map_add, qs.transv_preserves_Q, qs.transv_preserves_Q, qs.transv_preserves_Q,
    qs.polar] at h1
  have h2 := congrArg (· + (qs.Q u + qs.Q v)) h1
  have hz : ∀ x y : F, x + y + (x + y) = 0 := fun x y => two_eq_zero (x + y)
  calc qs.B (qs.transv w hw u) (qs.transv w hw v)
      = qs.Q u + qs.Q v + qs.B (qs.transv w hw u) (qs.transv w hw v) + (qs.Q u + qs.Q v) := by
          rw [add_comm (qs.Q u + qs.Q v) (qs.B _ _), add_assoc, hz, add_zero]
    _ = qs.Q u + qs.Q v + qs.B u v + (qs.Q u + qs.Q v) := h2.symm
    _ = qs.B u v := by
          rw [add_comm (qs.Q u + qs.Q v) (qs.B u v), add_assoc, hz, add_zero]

/-- `O(V, Q)`-equivariance: `g (t_w(v)) = t_{g w}(g v)` for any linear isometry `g`. -/
theorem transv_equivariant (g : V ≃ₗ[F] V) (hgQ : ∀ x, qs.Q (g x) = qs.Q x)
    (w : V) (hw : qs.Q w = 1) (v : V) :
    g (qs.transv w hw v) = qs.transv (g w) (by rw [hgQ, hw]) (g v) := by
  have hgB : ∀ x y, qs.B (g x) (g y) = qs.B x y := fun x y => by
    have hp := qs.polar (g x) (g y)
    rw [← map_add, hgQ, hgQ, hgQ, qs.polar] at hp
    have hadd := congrArg (· + (qs.Q x + qs.Q y)) hp
    have hz : ∀ a b : F, a + b + (a + b) = 0 := fun a b => two_eq_zero (a + b)
    calc qs.B (g x) (g y)
        = (qs.Q x + qs.Q y + qs.B (g x) (g y)) + (qs.Q x + qs.Q y) := by
            rw [add_comm (qs.Q x + qs.Q y) _, add_assoc, hz, add_zero]
      _ = (qs.Q x + qs.Q y + qs.B x y) + (qs.Q x + qs.Q y) := hadd.symm
      _ = qs.B x y := by
            rw [add_comm (qs.Q x + qs.Q y) _, add_assoc, hz, add_zero]
  simp only [transv_apply, map_add, map_smul, hgB]

end Char2QuadSpace

/-! ### Exact orthogonal counts, SRG eigenvalues, and transvection parity on `S` -/

section OrthCounts

/-- Singular projective points `|S| = (q^{m₀} - ε)(q^{m₀ - 1} + ε) / (q - 1)` in `ℤ`. -/
def orthSCard (m₀ q : ℕ) (ε : ℤ) : ℤ :=
  ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) + ε) / ((q : ℤ) - 1)

/-- Non-singular vector count `|N₁| = q^{m₀ - 1} (q^{m₀} - ε)`. -/
def orthN1Card (m₀ q : ℕ) (ε : ℤ) : ℤ :=
  (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ m₀ - ε)

/-- Dimension `D = (q^{2m₀} - 1) / (q^2 - 1)` of `U₁ = 1 ⊕ V₂`. -/
def orthD (m₀ q : ℕ) : ℤ :=
  ((q : ℤ) ^ (2 * m₀) - 1) / ((q : ℤ) ^ 2 - 1)

/-- Dimension `d_S = q (q^{m₀} - ε)(q^{m₀ - 2} + ε) / (q^2 - 1)` of `V_S`. -/
def orthDS (m₀ q : ℕ) (ε : ℤ) : ℤ :=
  (q : ℤ) * ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 2) + ε) / ((q : ℤ) ^ 2 - 1)

/-- Dimension `d₀ = (q^{m₀} - ε)(q^{m₀ - 1} - ε) / (q + 1)` of `W_θ`. -/
def orthD0 (m₀ q : ℕ) (ε : ℤ) : ℤ :=
  ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) - ε) / ((q : ℤ) + 1)

/-- Exact polynomial identity in `ℤ` for `(q - 1) * |S|`:
`(q^m₀ - ε)(q^{m₀-1} + ε)`. -/
theorem orthSCard_mul_sub_one (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (_hm : 1 ≤ m₀) (_hq : 2 ≤ q) :
    orthSCard m₀ q ε * ((q : ℤ) - 1) = ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) + ε) := by
  have hdvd : ((q : ℤ) - 1) ∣ ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) + ε) := by
    have hqmod : (q : ℤ) ≡ (1 : ℤ) [ZMOD ((q : ℤ) - 1)] := by
      rw [Int.modEq_iff_dvd]
      have : (1 : ℤ) - (q : ℤ) = -((q : ℤ) - 1) := by ring
      rw [this]; exact dvd_neg.2 (dvd_refl _)
    rcases hε with rfl | rfl
    · refine dvd_mul_of_dvd_left ?_ _
      have hp : (q : ℤ) ^ m₀ ≡ (1 : ℤ) ^ m₀ [ZMOD ((q : ℤ) - 1)] := hqmod.pow m₀
      rw [one_pow] at hp
      exact Int.modEq_iff_dvd.1 hp.symm
    · refine dvd_mul_of_dvd_right ?_ _
      have hp : (q : ℤ) ^ (m₀ - 1) ≡ (1 : ℤ) ^ (m₀ - 1) [ZMOD ((q : ℤ) - 1)] :=
        hqmod.pow (m₀ - 1)
      rw [one_pow] at hp
      have := Int.modEq_iff_dvd.1 hp.symm
      rw [← sub_eq_add_neg]
      exact this
  unfold orthSCard
  exact Int.ediv_mul_cancel hdvd

/-- Exact divisibility for `orthD0`: `(q + 1) ∣ (q^{m₀} - ε)(q^{m₀-1} - ε)` for `ε ∈ {1, -1}`
and `m₀ ≥ 1`. -/
theorem orthD0_dvd (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hm : 1 ≤ m₀) :
    ((q : ℤ) + 1) ∣ ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) - ε) := by
  have hmod : (q : ℤ) ≡ -1 [ZMOD ((q : ℤ) + 1)] := by
    rw [Int.modEq_iff_dvd]
    have : (-1 : ℤ) - (q : ℤ) = -((q : ℤ) + 1) := by ring
    rw [this]
    exact dvd_neg.2 (dvd_refl _)
  rcases Nat.even_or_odd m₀ with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- m₀ = 2k even: q^{m₀} ≡ 1 (mod q+1), q^{m₀-1} ≡ -1 (mod q+1)
    have hp1 : (q : ℤ) ^ m₀ ≡ 1 [ZMOD ((q : ℤ) + 1)] := by
      rw [hk, ← two_mul, pow_mul]
      have hsq : (q : ℤ) ^ 2 ≡ 1 [ZMOD ((q : ℤ) + 1)] := by
        simpa using hmod.pow 2
      simpa using hsq.pow k
    have hp2 : (q : ℤ) ^ (m₀ - 1) ≡ -1 [ZMOD ((q : ℤ) + 1)] := by
      have hm1 : m₀ - 1 = 2 * (k - 1) + 1 := by omega
      rw [hm1, pow_succ, pow_mul]
      have hsq : (q : ℤ) ^ 2 ≡ 1 [ZMOD ((q : ℤ) + 1)] := by
        simpa using hmod.pow 2
      have h1 : ((q : ℤ) ^ 2) ^ (k - 1) * (q : ℤ) ≡ 1 ^ (k - 1) * (-1) [ZMOD ((q : ℤ) + 1)] :=
        (hsq.pow (k - 1)).mul hmod
      simpa using h1
    rcases hε with rfl | rfl
    · refine dvd_mul_of_dvd_left ?_ _
      exact Int.modEq_iff_dvd.1 hp1.symm
    · refine dvd_mul_of_dvd_right ?_ _
      have := Int.modEq_iff_dvd.1 hp2.symm
      simpa [sub_neg_eq_add] using this
  · -- m₀ = 2k + 1 odd: q^{m₀} ≡ -1 (mod q+1), q^{m₀-1} ≡ 1 (mod q+1)
    have hp1 : (q : ℤ) ^ m₀ ≡ -1 [ZMOD ((q : ℤ) + 1)] := by
      rw [hk, pow_succ, pow_mul]
      have hsq : (q : ℤ) ^ 2 ≡ 1 [ZMOD ((q : ℤ) + 1)] := by
        simpa using hmod.pow 2
      have h1 : ((q : ℤ) ^ 2) ^ k * (q : ℤ) ≡ 1 ^ k * (-1) [ZMOD ((q : ℤ) + 1)] :=
        (hsq.pow k).mul hmod
      simpa using h1
    have hp2 : (q : ℤ) ^ (m₀ - 1) ≡ 1 [ZMOD ((q : ℤ) + 1)] := by
      have hm1 : m₀ - 1 = 2 * k := by omega
      rw [hm1, pow_mul]
      have hsq : (q : ℤ) ^ 2 ≡ 1 [ZMOD ((q : ℤ) + 1)] := by
        simpa using hmod.pow 2
      simpa using hsq.pow k
    rcases hε with rfl | rfl
    · refine dvd_mul_of_dvd_right ?_ _
      exact Int.modEq_iff_dvd.1 hp2.symm
    · refine dvd_mul_of_dvd_left ?_ _
      have := Int.modEq_iff_dvd.1 hp1.symm
      simpa [sub_neg_eq_add] using this

theorem orthD0_mul_add_one (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hm : 1 ≤ m₀) :
    orthD0 m₀ q ε * ((q : ℤ) + 1) = ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) - ε) := by
  unfold orthD0
  exact Int.ediv_mul_cancel (orthD0_dvd m₀ q ε hε hm)

/-- Exact divisibility for `orthD`: `(q^2 - 1) ∣ (q^{2 m₀} - 1)`. -/
theorem orthD_mul_sq_sub_one (m₀ q : ℕ) :
    orthD m₀ q * ((q : ℤ) ^ 2 - 1) = (q : ℤ) ^ (2 * m₀) - 1 := by
  unfold orthD
  have hdvd : ((q : ℤ) ^ 2 - 1) ∣ ((q : ℤ) ^ 2) ^ m₀ - 1 ^ m₀ := sub_dvd_pow_sub_pow _ _ m₀
  rw [← pow_mul, one_pow] at hdvd
  exact Int.ediv_mul_cancel hdvd

/-- Exact divisibility for `orthDS`: `(q^2 - 1) ∣ q (q^{m₀} - ε)(q^{m₀-2} + ε)` for `m₀ ≥ 2`. -/
theorem orthDS_mul_sq_sub_one (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hm : 2 ≤ m₀) :
    orthDS m₀ q ε * ((q : ℤ) ^ 2 - 1) =
      (q : ℤ) * ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 2) + ε) := by
  unfold orthDS
  have hdvd : ((q : ℤ) ^ 2 - 1) ∣ (q : ℤ) * ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 2) + ε) := by
    have hm2 : m₀ = (m₀ - 2) + 2 := by omega
    have hfactor : ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 2) + ε) =
        (q : ℤ) ^ 2 * ((q : ℤ) ^ (m₀ - 2)) ^ 2 - ε ^ 2 +
          ε * ((q : ℤ) ^ 2 - 1) * (q : ℤ) ^ (m₀ - 2) := by
      have hp : (q : ℤ) ^ m₀ = (q : ℤ) ^ 2 * (q : ℤ) ^ (m₀ - 2) := by
        conv_lhs => rw [hm2, pow_add, mul_comm]
      rw [hp]
      ring
    have he2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
    rw [mul_assoc, hfactor, he2]
    have hd1 : ((q : ℤ) ^ 2 - 1) ∣ (q : ℤ) ^ 2 * ((q : ℤ) ^ (m₀ - 2)) ^ 2 - 1 := by
      have hpow : (q : ℤ) ^ 2 * ((q : ℤ) ^ (m₀ - 2)) ^ 2 = ((q : ℤ) ^ 2) ^ (m₀ - 1) := by
        rw [← pow_mul, show (m₀ - 2) * 2 = 2 * (m₀ - 2) by ring, pow_mul, ← pow_succ']
        congr 1; omega
      rw [hpow]
      simpa using sub_dvd_pow_sub_pow ((q : ℤ) ^ 2) 1 (m₀ - 1)
    have hd2 : ((q : ℤ) ^ 2 - 1) ∣ ε * ((q : ℤ) ^ 2 - 1) * (q : ℤ) ^ (m₀ - 2) := by
      rw [mul_assoc, mul_comm ε _, mul_assoc]
      exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (dvd_add hd1 hd2) _
  exact Int.ediv_mul_cancel hdvd

/-- Core identity `D + d_S = |S|` and `2 * d_S + d₀ = |S|` (for `m₀ ≥ 2, q ≥ 2, ε ∈ {1, -1}`). -/
theorem orth_dim_identities (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hm : 2 ≤ m₀) (hq : 2 ≤ q) :
    orthD m₀ q + orthDS m₀ q ε = orthSCard m₀ q ε ∧
      2 * orthDS m₀ q ε + orthD0 m₀ q ε = orthSCard m₀ q ε := by
  have hq2_ne : (q : ℤ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ q := by omega
      nlinarith
    omega
  have hD := orthD_mul_sq_sub_one m₀ q
  have hDS := orthDS_mul_sq_sub_one m₀ q ε hε hm
  have hS := orthSCard_mul_sub_one m₀ q ε hε (by omega) hq
  have hD0 := orthD0_mul_add_one m₀ q ε hε (by omega)
  have he2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hm1 : (q : ℤ) ^ m₀ = (q : ℤ) * (q : ℤ) ^ (m₀ - 1) := by
    rw [← pow_succ', show m₀ - 1 + 1 = m₀ by omega]
  have hm1' : (q : ℤ) ^ (m₀ - 1) = (q : ℤ) * (q : ℤ) ^ (m₀ - 2) := by
    rw [← pow_succ', show m₀ - 2 + 1 = m₀ - 1 by omega]
  have hm2 : (q : ℤ) ^ (2 * m₀) = (q : ℤ) ^ 4 * ((q : ℤ) ^ (m₀ - 2)) ^ 2 := by
    rw [← pow_mul, show (m₀ - 2) * 2 = 2 * m₀ - 4 by omega, ← pow_add,
      show 4 + (2 * m₀ - 4) = 2 * m₀ by omega]
  constructor
  · apply Int.eq_of_mul_eq_mul_right hq2_ne
    rw [add_mul, hD, hDS]
    have hq2f : (q : ℤ) ^ 2 - 1 = ((q : ℤ) - 1) * ((q : ℤ) + 1) := by ring
    rw [hq2f, ← mul_assoc, hS]
    rw [hm1, hm2, hm1']
    set A : ℤ := (q : ℤ) ^ (m₀ - 2)
    rcases hε with rfl | rfl <;> ring
  · apply Int.eq_of_mul_eq_mul_right hq2_ne
    rw [add_mul, mul_assoc, hDS]
    have hq2f : (q : ℤ) ^ 2 - 1 = ((q : ℤ) - 1) * ((q : ℤ) + 1) := by ring
    have hD0' : orthD0 m₀ q ε * ((q : ℤ) ^ 2 - 1) =
        ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) - ε) * ((q : ℤ) - 1) := by
      rw [hq2f, mul_comm ((q : ℤ) - 1) _, ← mul_assoc, hD0]
    rw [hD0', hq2f]
    conv_rhs => rw [← mul_assoc, hS]
    rw [hm1, hm1']
    rcases hε with rfl | rfl <;> ring

/-- Inductive dimension delta `D(m₀) - D(m₀ - 1) = q^{2 m₀ - 2}` for `m₀ ≥ 1, q ≥ 2`. -/
theorem orthD_step (m₀ q : ℕ) (hm : 1 ≤ m₀) (hq : 2 ≤ q) :
    orthD m₀ q - orthD (m₀ - 1) q = (q : ℤ) ^ (2 * m₀ - 2) := by
  have hq2_ne : (q : ℤ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ q := by omega
    nlinarith
  apply Int.eq_of_mul_eq_mul_right hq2_ne
  rw [sub_mul, orthD_mul_sq_sub_one, orthD_mul_sq_sub_one]
  have hexp : 2 * m₀ = (2 * m₀ - 2) + 2 := by omega
  have hexp2 : 2 * (m₀ - 1) = 2 * m₀ - 2 := by omega
  rw [hexp2]
  conv_lhs =>
    lhs
    rw [hexp, pow_add]
  ring

/-- Incidence matrix `M₀ M₀^T` eigenvalue cancellation on `V_S`:
for `a = q^{m₀-1}(q^{m₀-1} - ε)`, `b = q^{m₀-1}(q^{m₀-2} - ε)`, `c = q^{m₀-2}(q^{m₀-1} - ε)`,
and `r_S = ε q^{m₀-1} - 1`, `s₂ = -ε q^{m₀-2} - 1`:
1. `(a - b) + (b - c)(r_S + 1) = 0` (`V_S = ker(M₀^T)`),
2. `(a - b) + (b - c)(s₂ + 1) = (q - 1)(q^{2m₀-3} + q^{2m₀-4})` (`im(M₀) = 1 ⊕ V₂`). -/
theorem incidence_eigenvalues (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hm : 2 ≤ m₀) :
    let a : ℤ := (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) - ε)
    let b : ℤ := (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 2) - ε)
    let c : ℤ := (q : ℤ) ^ (m₀ - 2) * ((q : ℤ) ^ (m₀ - 1) - ε)
    let rS : ℤ := ε * (q : ℤ) ^ (m₀ - 1) - 1
    let s2 : ℤ := -ε * (q : ℤ) ^ (m₀ - 2) - 1
    ((a - b) + (b - c) * (rS + 1) = 0) ∧
    ((a - b) + (b - c) * (s2 + 1) = ((q : ℤ) - 1) * ((q : ℤ) ^ (2 * m₀ - 3) + (q : ℤ) ^ (2 * m₀ - 4))) := by
  intro a b c rS s2
  have he2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hm1 : (q : ℤ) ^ (m₀ - 1) = (q : ℤ) * (q : ℤ) ^ (m₀ - 2) := by
    rw [show m₀ - 1 = (m₀ - 2) + 1 by omega, pow_succ']
  have hm23 : (q : ℤ) ^ (2 * m₀ - 3) = (q : ℤ) * (q : ℤ) ^ (2 * m₀ - 4) := by
    rw [show 2 * m₀ - 3 = (2 * m₀ - 4) + 1 by omega, pow_succ']
  have hm24 : (q : ℤ) ^ (2 * m₀ - 4) = ((q : ℤ) ^ (m₀ - 2)) ^ 2 := by
    rw [← pow_mul, show (m₀ - 2) * 2 = 2 * m₀ - 4 by omega]
  constructor
  · -- (a - b) + (b - c) * (ε q^{m₀-1}) = 0
    have h1 : a - b = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) - (q : ℤ) ^ (m₀ - 2)) := by
      dsimp only [a, b]; ring
    have h2 : b - c = -ε * ((q : ℤ) ^ (m₀ - 1) - (q : ℤ) ^ (m₀ - 2)) := by
      dsimp only [b, c]; ring
    rw [h1, h2, show rS + 1 = ε * (q : ℤ) ^ (m₀ - 1) by ring]
    linear_combination -((q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) - (q : ℤ) ^ (m₀ - 2))) * he2
  · have h1 : a - b = (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) - (q : ℤ) ^ (m₀ - 2)) := by
      dsimp only [a, b]; ring
    have h2 : b - c = -ε * ((q : ℤ) ^ (m₀ - 1) - (q : ℤ) ^ (m₀ - 2)) := by
      dsimp only [b, c]; ring
    rw [h1, h2, show s2 + 1 = -ε * (q : ℤ) ^ (m₀ - 2) by ring, hm23, hm24, hm1]
    linear_combination ((q : ℤ) - 1) * ((q : ℤ) ^ (m₀ - 2)) ^ 2 * he2

/-- Transvection transposition parity on `S` (`M4_Attack_Omega2f_Circuits.md` §2.2):
the number of 2-cycles of `t_{w₀}` on `S` is `q^{m₀ - 1} (q^{m₀ - 1} + ε) / 2`, which is EVEN
whenever `q = 2^f` and either `m₀ ≥ 3` or `(m₀ = 2 ∧ 4 ∣ q)`. Hence `det_{ℂ^S}(t_{w₀}) = +1`. -/
theorem transvection_on_S_even_cycles {m₀ q : ℕ} (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hq2 : 2 ∣ q) (hm : 3 ≤ m₀ ∨ (m₀ = 2 ∧ 4 ∣ q)) :
    (4 : ℤ) ∣ (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε) := by
  have h2z : (2 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 hq2
  rcases hm with hm3 | ⟨rfl, hq4⟩
  · have h4 : (4 : ℤ) ∣ (q : ℤ) ^ (m₀ - 1) := by
      have hm2 : 2 ≤ m₀ - 1 := by omega
      have hsq : (4 : ℤ) ∣ (q : ℤ) ^ 2 := by
        obtain ⟨k, hk⟩ := h2z
        rw [hk]
        exact ⟨k ^ 2, by ring⟩
      have hdvd : (q : ℤ) ^ 2 ∣ (q : ℤ) ^ (m₀ - 1) := by
        rw [show m₀ - 1 = (m₀ - 3) + 2 by omega, pow_add]
        exact dvd_mul_left _ _
      exact dvd_trans hsq hdvd
    exact dvd_mul_of_dvd_left h4 _
  · have h4 : (4 : ℤ) ∣ (q : ℤ) ^ (2 - 1) := by
      simpa using Int.natCast_dvd_natCast.2 hq4
    exact dvd_mul_of_dvd_left h4 _

end OrthCounts

/-! ## Part 3: Symmetric Gelfand pairs, Bose–Mesner idempotents, and `W_θ` Dickson sign -/

section GelfandAndBoseMesner

/-- **Symmetric orbital algebra commutativity**: if two matrices `A, B` are symmetric (`Aᵀ = A`,
`Bᵀ = B`) and their product `A * B` is symmetric (`(A * B)ᵀ = A * B`), then `A * B = B * A`. -/
theorem symm_comm_of_prod_symm {X R : Type*} [Fintype X] [DecidableEq X] [CommSemiring R]
    {A B : Matrix X X R} (hA : Aᵀ = A) (hB : Bᵀ = B) (hAB : (A * B)ᵀ = A * B) :
    A * B = B * A := by
  calc A * B = (A * B)ᵀ := hAB.symm
    _ = Bᵀ * Aᵀ := Matrix.transpose_mul A B
    _ = B * A := by rw [hB, hA]

/-- **Self-dual representation determinant bound (`det_W(g)^2 = 1`)**: if a representation
`ρ : G →* Matrix (Fin D) (Fin D) K` satisfies `∃ M, IsUnit M ∧ ∀ g, M * ρ g * M⁻¹ = (ρ g⁻¹)ᵀ`,
then `(ρ g).det ^ 2 = 1` for all `g : G` (Theorem 1.1(2) of `M4_Attack_Mproj_PSL_PSU.md`). -/
theorem self_dual_det_sq_eq_one {G K : Type*} [Group G] [Field K] {D : ℕ}
    (ρ : G →* Matrix (Fin D) (Fin D) K)
    (hsd : ∃ M : Matrix (Fin D) (Fin D) K, IsUnit M ∧ ∀ g, M * ρ g * M⁻¹ = (ρ g⁻¹)ᵀ)
    (g : G) : (ρ g).det ^ 2 = 1 := by
  obtain ⟨M, hM, hconj⟩ := hsd
  have h1 := congrArg Matrix.det (hconj g)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_isUnit_det M |>.1 hM)
  have hdetM : M.det * M⁻¹.det = 1 := by
    rw [← Matrix.det_mul, hMinv, Matrix.det_one]
  have hlhs : M.det * (ρ g).det * M⁻¹.det = (ρ g).det := by
    calc M.det * (ρ g).det * M⁻¹.det = (ρ g).det * (M.det * M⁻¹.det) := by ring
      _ = (ρ g).det * 1 := by rw [hdetM]
      _ = (ρ g).det := mul_one _
  have hinv : (ρ g).det * (ρ g⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
  rw [hlhs] at h1
  rw [← h1] at hinv
  simpa [sq] using hinv

/-- Odd-order determinant collapse: if `det(g)^2 = 1` and `det(g)^m = 1` with `Odd m`, then
`det(g) = 1` (ruling out untwisted `M_proj` for odd `gcd(d, q+1)` in `PGU_d(q)`). -/
theorem det_eq_one_of_sq_one_of_odd_pow {K : Type*} [Field K] {x : K}
    (hsq : x ^ 2 = 1) {m : ℕ} (hm : Odd m) (hpow : x ^ m = 1) : x = 1 := by
  rcases hm with ⟨k, rfl⟩
  have h2k : x ^ (2 * k) = 1 := by rw [pow_mul, hsq, one_pow]
  rw [pow_add, pow_one, h2k, one_mul] at hpow
  exact hpow

/-- **`O^ε_{2m₀}(2^f)` Dickson sign on `W_θ`** (`M4_Attack_Omega2f_Circuits.md` Theorem 2.1):
In `O^ε_{2m₀}(q)` (`q = 2^f`), `Tr_{W_θ}(t_{w₀}) = (q^{2m₀-2} - 1)/(q + 1)` and
`2 * mult(-1, W_θ) = d₀ - Tr_{W_θ}(t_{w₀})` satisfy
`(q + 1) * mult(-1, W_θ) ≡ 1 (mod 2)`.
Since `q + 1` is odd, `mult(-1, W_θ)` is odd, so `det_{W_θ}(t_{w₀}) = (-1)^{mult(-1, W_θ)} = -1`! -/
theorem wtheta_trace_and_odd_mult (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hq2 : 2 ∣ q) (hm : 3 ≤ m₀ ∨ (m₀ = 2 ∧ 4 ∣ q)) :
    let d0 := orthD0 m₀ q ε
    let trW : ℤ := ((q : ℤ) ^ (2 * m₀ - 2) - 1) / ((q : ℤ) + 1)
    ((q : ℤ) + 1) ∣ ((q : ℤ) ^ (2 * m₀ - 2) - 1) ∧
    (2 : ℤ) ∣ (d0 - trW) ∧
    (((q : ℤ) + 1) * ((d0 - trW) / 2)) % 2 = 1 ∧
    ((d0 - trW) / 2) % 2 = 1 := by
  intro d0 trW
  have hm1 : 1 ≤ m₀ := by omega
  have hm2 : 2 ≤ m₀ := by omega
  have htr_dvd : ((q : ℤ) + 1) ∣ ((q : ℤ) ^ (2 * m₀ - 2) - 1) := by
    have hmod : (q : ℤ) ≡ -1 [ZMOD ((q : ℤ) + 1)] := by
      rw [Int.modEq_iff_dvd]
      have : (-1 : ℤ) - (q : ℤ) = -((q : ℤ) + 1) := by ring
      rw [this]; exact dvd_neg.2 (dvd_refl _)
    have hexp : 2 * m₀ - 2 = 2 * (m₀ - 1) := by omega
    rw [hexp, pow_mul]
    have hsq : ((q : ℤ) ^ 2) ^ (m₀ - 1) ≡ 1 [ZMOD ((q : ℤ) + 1)] := by
      have hs : (q : ℤ) ^ 2 ≡ 1 [ZMOD ((q : ℤ) + 1)] := by simpa using hmod.pow 2
      simpa using hs.pow (m₀ - 1)
    exact Int.modEq_iff_dvd.1 hsq.symm
  have htr_mul : trW * ((q : ℤ) + 1) = (q : ℤ) ^ (2 * m₀ - 2) - 1 :=
    Int.ediv_mul_cancel htr_dvd
  have hd0_mul : d0 * ((q : ℤ) + 1) = ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) - ε) :=
    orthD0_mul_add_one m₀ q ε hε hm1
  have he2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hq2z : (2 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 hq2
  have hprod : ((q : ℤ) + 1) * (d0 - trW) =
      (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) + 2 -
        ε * (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) + 1) := by
    rw [mul_sub, mul_comm ((q : ℤ) + 1) d0, mul_comm ((q : ℤ) + 1) trW, hd0_mul, htr_mul]
    have h2m2 : (q : ℤ) ^ (2 * m₀ - 2) = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) ^ (m₀ - 1) := by
      rw [← pow_add, show (m₀ - 1) + (m₀ - 1) = 2 * m₀ - 2 by omega]
    have hm0 : (q : ℤ) ^ m₀ = (q : ℤ) * (q : ℤ) ^ (m₀ - 1) := by
      rw [← pow_succ', show m₀ - 1 + 1 = m₀ by omega]
    rw [h2m2, hm0]
    rcases hε with rfl | rfl <;> ring
  have h4_2m2 : (4 : ℤ) ∣ (q : ℤ) ^ (2 * m₀ - 2) := by
    have h4sq : (4 : ℤ) ∣ (q : ℤ) ^ 2 := by
      obtain ⟨k, hk⟩ := hq2z; rw [hk]; exact ⟨k ^ 2, by ring⟩
    have hexp : 2 * m₀ - 2 = (2 * m₀ - 4) + 2 := by omega
    rw [hexp, pow_add]
    exact dvd_mul_of_dvd_right h4sq _
  have h4_m1 : (4 : ℤ) ∣ (q : ℤ) ^ (m₀ - 1) := by
    rcases hm with hm3 | ⟨rfl, hq4⟩
    · have h4sq : (4 : ℤ) ∣ (q : ℤ) ^ 2 := by
        obtain ⟨k, hk⟩ := hq2z; rw [hk]; exact ⟨k ^ 2, by ring⟩
      have hexp : m₀ - 1 = (m₀ - 3) + 2 := by omega
      rw [hexp, pow_add]
      exact dvd_mul_of_dvd_right h4sq _
    · simpa using Int.natCast_dvd_natCast.2 hq4
  have h2_prod : (2 : ℤ) ∣ ((q : ℤ) + 1) * (d0 - trW) := by
    rw [hprod]
    have hd1 : (2 : ℤ) ∣ (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) :=
      dvd_mul_of_dvd_left (dvd_trans (by norm_num) h4_2m2) _
    have hd3 : (2 : ℤ) ∣ ε * (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (by norm_num) h4_m1) _) _
    exact dvd_sub (dvd_add hd1 (dvd_refl 2)) hd3
  have hq1_odd : ((q : ℤ) + 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hq2z
    omega
  have hdvd2 : (2 : ℤ) ∣ (d0 - trW) := by
    have hcop : IsCoprime (2 : ℤ) ((q : ℤ) + 1) := by
      obtain ⟨k, hk⟩ := hq2z
      refine ⟨-k, 1, ?_⟩
      rw [hk]; ring
    exact hcop.dvd_of_dvd_mul_left h2_prod
  have h4_half : ((q : ℤ) + 1) * ((d0 - trW) / 2) =
      ((q : ℤ) ^ (2 * m₀ - 2) / 2) * ((q : ℤ) - 1) + 1 -
        ε * ((q : ℤ) ^ (m₀ - 1) / 2) * ((q : ℤ) + 1) := by
    have hmul2 : ((q : ℤ) + 1) * ((d0 - trW) / 2) * 2 =
        (((q : ℤ) ^ (2 * m₀ - 2) / 2) * ((q : ℤ) - 1) + 1 -
          ε * ((q : ℤ) ^ (m₀ - 1) / 2) * ((q : ℤ) + 1)) * 2 := by
      calc ((q : ℤ) + 1) * ((d0 - trW) / 2) * 2
          = ((q : ℤ) + 1) * (((d0 - trW) / 2) * 2) := by ring
        _ = ((q : ℤ) + 1) * (d0 - trW) := by rw [Int.ediv_mul_cancel hdvd2]
        _ = (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) + 2 -
              ε * (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) + 1) := hprod
        _ = (((q : ℤ) ^ (2 * m₀ - 2) / 2) * 2) * ((q : ℤ) - 1) + 2 -
              ε * (((q : ℤ) ^ (m₀ - 1) / 2) * 2) * ((q : ℤ) + 1) := by
            rw [Int.ediv_mul_cancel (dvd_trans (by norm_num) h4_2m2),
              Int.ediv_mul_cancel (dvd_trans (by norm_num) h4_m1)]
        _ = _ := by ring
    exact Int.eq_of_mul_eq_mul_right (by norm_num) hmul2
  have heven1 : (2 : ℤ) ∣ (q : ℤ) ^ (2 * m₀ - 2) / 2 := by
    obtain ⟨t, ht⟩ := h4_2m2
    rw [ht, show (4 : ℤ) * t = (2 * t) * 2 by ring, Int.mul_ediv_cancel _ (by norm_num)]
    exact dvd_mul_right 2 t
  have heven2 : (2 : ℤ) ∣ (q : ℤ) ^ (m₀ - 1) / 2 := by
    obtain ⟨t, ht⟩ := h4_m1
    rw [ht, show (4 : ℤ) * t = (2 * t) * 2 by ring, Int.mul_ediv_cancel _ (by norm_num)]
    exact dvd_mul_right 2 t
  have hmod_lhs : (((q : ℤ) + 1) * ((d0 - trW) / 2)) % 2 = 1 := by
    rw [h4_half]
    obtain ⟨t₁, ht₁⟩ := heven1
    obtain ⟨t₂, ht₂⟩ := heven2
    rw [ht₁, ht₂]
    have hsplit : 2 * t₁ * ((q : ℤ) - 1) + 1 - ε * (2 * t₂) * ((q : ℤ) + 1) =
        2 * (t₁ * ((q : ℤ) - 1) - ε * t₂ * ((q : ℤ) + 1)) + 1 := by ring
    rw [hsplit]
    omega
  refine ⟨htr_dvd, hdvd2, hmod_lhs, ?_⟩
  rw [Int.mul_emod, hq1_odd, one_mul, Int.emod_emod] at hmod_lhs
  exact hmod_lhs

/-- **Trace-based `det_{W_θ}(t_{w₀}) = -1` from involution eigenvalues**:
if an involution `T` (`T * T = 1`) on `ℂ^d₀` has trace `trW` where `2 ∣ (d₀ - trW)` and
`((d₀ - trW)/2) % 2 = 1`, then `(-1)^((d₀ - trW)/2) = -1`. -/
theorem neg_one_pow_toNat_of_mod_two_eq_one {m : ℤ} (hm : 0 ≤ m) (hodd : m % 2 = 1) :
    (-1 : ℂ) ^ m.toNat = -1 := by
  have hnat : m.toNat % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, m.toNat = 2 * k + 1 := ⟨m.toNat / 2, by omega⟩
  rw [hk, pow_add, pow_mul]
  norm_num

/-- `orthD0 m₀ q ε ≥ orthTr` for `m₀ ≥ 2, q ≥ 2, ε ∈ {1, -1}` (nonnegativity of `mult(-1, W_θ)`). -/
theorem orthD0_ge_tr (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hm : 2 ≤ m₀) (hq : 2 ≤ q) :
    ((q : ℤ) ^ (2 * m₀ - 2) - 1) / ((q : ℤ) + 1) ≤ orthD0 m₀ q ε := by
  have hq1_pos : (0 : ℤ) < (q : ℤ) + 1 := by omega
  rw [← Int.mul_le_mul_right hq1_pos]
  have hd0 := orthD0_mul_add_one m₀ q ε hε (by omega)
  have htr_dvd : ((q : ℤ) + 1) ∣ ((q : ℤ) ^ (2 * m₀ - 2) - 1) := by
    have hmod : (q : ℤ) ≡ -1 [ZMOD ((q : ℤ) + 1)] := by
      rw [Int.modEq_iff_dvd]
      have : (-1 : ℤ) - (q : ℤ) = -((q : ℤ) + 1) := by ring
      rw [this]; exact dvd_neg.2 (dvd_refl _)
    rw [show 2 * m₀ - 2 = 2 * (m₀ - 1) by omega, pow_mul]
    have hs : (q : ℤ) ^ 2 ≡ 1 [ZMOD ((q : ℤ) + 1)] := by simpa using hmod.pow 2
    exact Int.modEq_iff_dvd.1 (by simpa using hs.pow (m₀ - 1) : ((q : ℤ) ^ 2) ^ (m₀ - 1) ≡ 1 [ZMOD ((q : ℤ) + 1)]).symm
  rw [hd0, Int.ediv_mul_cancel htr_dvd]
  have hq2m : (q : ℤ) ^ (2 * m₀ - 2) = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) ^ (m₀ - 1) := by
    rw [← pow_add, show (m₀ - 1) + (m₀ - 1) = 2 * m₀ - 2 by omega]
  have hm0 : (q : ℤ) ^ m₀ = (q : ℤ) * (q : ℤ) ^ (m₀ - 1) := by
    rw [← pow_succ', show m₀ - 1 + 1 = m₀ by omega]
  have he2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hqm1_ge_q : (q : ℤ) ≤ (q : ℤ) ^ (m₀ - 1) := le_self_pow₀ (by omega) (by omega)
  have hdiff : ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) - ε) - ((q : ℤ) ^ (2 * m₀ - 2) - 1) =
      (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) + 2 - ε * (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) + 1) := by
    rw [hq2m, hm0]
    rcases hε with rfl | rfl <;> ring
  have hpos : 0 ≤ (q : ℤ) ^ (2 * m₀ - 2) * ((q : ℤ) - 1) + 2 -
      ε * (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) + 1) := by
    rw [hq2m]
    set A : ℤ := (q : ℤ) ^ (m₀ - 1)
    have hq_ge2 : (2 : ℤ) ≤ (q : ℤ) := by omega
    rcases hε with rfl | rfl
    · have hA_ge2 : 2 ≤ A := le_trans hq_ge2 hqm1_ge_q
      rcases eq_or_lt_of_le hq_ge2 with hq2 | hq3
      · rw [← hq2]
        nlinarith
      · have h1 : (q : ℤ) + 1 ≤ A * ((q : ℤ) - 1) := by nlinarith
        nlinarith
    · nlinarith
  linarith

/-- **`PGU_d(q)` `N₁` orbital symmetry algebraic core** (`M4_Attack_Mproj_PSL_PSU.md` Thm 1.1):
over a field `K` (`F_{q^2}`), if `c = h(u, v) = (h(v, u))^q`, setting `α = 1` if `c = 0` and
`α = c * ((c ^ q)⁻¹)` (i.e. `c^{1 - q}`) if `c ≠ 0` gives `α ^ (q + 1) = 1` and `α * c^q = c`.
Hence `h(α v, α v) = 1` and `h(α v, u) = h(u, v)` whenever `x ↦ x^(q^2)` is the identity on `K`. -/
theorem pgu_n1_orbital_swap {K : Type*} [Field K] [DecidableEq K] (q : ℕ)
    (hq2 : ∀ x : K, (x ^ q) ^ q = x) (c : K) :
    let α : K := if c = 0 then 1 else c * (c ^ q)⁻¹
    α ^ (q + 1) = 1 ∧ α * c ^ q = c := by
  intro α
  by_cases hc : c = 0
  · subst hc
    simp only [α, ↓reduceIte, one_pow, one_mul]
    have hqp : q ≠ 0 := by
      intro h0
      subst h0
      have := hq2 0
      simp at this
    simp [zero_pow hqp]
  · simp only [α, hc, ↓reduceIte]
    have hcq : c ^ q ≠ 0 := pow_ne_zero q hc
    constructor
    · rw [mul_pow, inv_pow, ← pow_mul, mul_comm q (q + 1), pow_mul, pow_add, pow_one,
        mul_pow, hq2 c]
      rw [mul_comm (c ^ q) c, mul_inv_cancel₀ (mul_ne_zero hc hcq)]
    · rw [mul_assoc, inv_mul_cancel₀ hcq, mul_one]

/-- **`PGU_d(q)` pseudoreflection cycle parity on `S`** (`M4_Attack_Mproj_PSL_PSU.md` Thm 1.1(3)):
for even `d ≥ 2` and odd `q`, `q^{d-2} * ∑_{j=0}^{d-2} (-q)^j` is odd, so the pseudoreflection
`diag(ζ, 1, ..., 1)` acts on `S` as an odd permutation. -/
theorem pgu_pseudoreflection_S_odd {d q : ℕ} (hd : 2 ≤ d) (hde : Even d) (hq : Odd q) :
    Odd ((q : ℤ) ^ (d - 2) * ∑ j ∈ Finset.range (d - 1), (-(q : ℤ)) ^ j) := by
  have hqz : Odd (q : ℤ) := Int.odd_iff.2 (by obtain ⟨k, rfl⟩ := hq; omega)
  have hpow : Odd ((q : ℤ) ^ (d - 2)) := hqz.pow
  have hsum : Odd (∑ j ∈ Finset.range (d - 1), (-(q : ℤ)) ^ j) := by
    have hterm : ∀ j ∈ Finset.range (d - 1), (-(q : ℤ)) ^ j % 2 = 1 := by
      intro j _
      have ho : Odd ((-(q : ℤ)) ^ j) := hqz.neg.pow
      exact Int.odd_iff.1 ho
    have hmod : (∑ j ∈ Finset.range (d - 1), (-(q : ℤ)) ^ j) % 2 = ((d - 1 : ℕ) : ℤ) % 2 := by
      rw [Finset.sum_int_mod]
      have : ∑ j ∈ Finset.range (d - 1), (-(q : ℤ)) ^ j % 2 =
          ∑ _j ∈ Finset.range (d - 1), (1 : ℤ) :=
        Finset.sum_congr rfl hterm
      rw [this, Finset.sum_const, Finset.card_range, Int.nsmul_eq_mul, mul_one]
    have hd1 : Odd (d - 1) := by
      rcases hde with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by omega
      exact ⟨k - 1, by omega⟩
    rw [Int.odd_iff, hmod]
    obtain ⟨k, hk⟩ := hd1
    omega
  exact hpow.mul hsum

end GelfandAndBoseMesner

end Char2Quad

end GaloisGroups.E2E.Primitive.Omega2fSLP
