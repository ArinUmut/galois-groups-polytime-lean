import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers

/-!
# Computable mod-`p` linear algebra and `NFPoly` evaluation/interpolation helpers

This module implements:
1. `modPRankSolveP` and `modPKernelBasisP`: computable `𝔽_p` Gaussian elimination and
   nullspace basis over `ZMod p`.
2. `qevalCP`, `nfPolyEvalAtP`, `interpQPolyP`, `roundNFPolyP`: computable `NFPoly` evaluation
   at complex dyadic approximations and Lagrange/rounding reconstruction.
-/

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Computable `𝔽_p` Gaussian elimination (`modPRankSolveP`, `modPKernelBasisP`) -/

section ModPLinearAlgebra

/-- Modular exponentiation `a ^ e % p` in `ℕ`. -/
def modPowNat (a e p : ℕ) : ℕ :=
  if p ≤ 1 then 0
  else
    let rec loop (base acc exp : ℕ) : ℕ :=
      if exp = 0 then acc % p
      else
        let acc' := if exp % 2 = 1 then (acc * base) % p else acc
        loop ((base * base) % p) acc' (exp / 2)
    termination_by exp
    loop (a % p) 1 e

/-- Multiplicative inverse modulo prime `p ≥ 2` (`a ^ (p - 2) % p`). -/
def modInvPrime (p a : ℕ) : ℕ :=
  if p ≤ 1 then 0 else modPowNat a (p - 2) p

/-- Scale a row over `ZMod p`. -/
def modPRowScale (p c : ℕ) (r : List ℕ) : List ℕ :=
  r.map fun x => (c * x) % p

/-- Subtract `c * piv` from `r` entrywise modulo `p`. -/
def modPRowSub (p c : ℕ) (r piv : List ℕ) : List ℕ :=
  List.zipWith (fun a b => (a + p - (c * b) % p) % p) r piv

/-- One Gaussian elimination pivot step at column `col` over `ZMod p`. -/
def modPRrefStep (p : ℕ) (st : List (ℕ × List ℕ) × List (List ℕ)) (col : ℕ) :
    List (ℕ × List ℕ) × List (List ℕ) :=
  let pivs := st.1
  let rem := st.2.map (fun r => r.map (· % p))
  match rem.findIdx? (fun r => decide (r.getD col 0 % p ≠ 0)) with
  | none => (pivs, rem)
  | some pivIdx =>
    if h : pivIdx < rem.length then
      let pivRowRaw := rem[pivIdx]
      let rest := rem.eraseIdx pivIdx
      let a := pivRowRaw.getD col 0 % p
      let invA := modInvPrime p a
      let pivRow := modPRowScale p invA pivRowRaw
      let cleared := rest.map fun r =>
        let c := r.getD col 0 % p
        if c = 0 then r else modPRowSub p c r pivRow
      let pivs' := pivs.map fun (pc, pr) =>
        let c := pr.getD col 0 % p
        (pc, if c = 0 then pr else modPRowSub p c pr pivRow)
      (pivs' ++ [(col, pivRow)], cleared)
    else (pivs, rem)

/-- Pure `𝔽_p` linear system solver `rows * x ≡ rhs (mod p)`. -/
def modPRankSolve (p : ℕ) (rows : List (List ℕ)) (rhs : List ℕ) : Option (List ℕ) :=
  if p < 2 then none
  else
    match rows with
    | [] => some []
    | r₀ :: _ =>
      let nVars := r₀.length
      let aug := (List.range rows.length).map fun i =>
        ((rows.getD i []).take nVars).map (· % p) ++ [rhs.getD i 0 % p]
      let (pivs, rem) := (List.range nVars).foldl (modPRrefStep p) ([], aug)
      let inconsistent := rem.any fun r => decide (r.getD nVars 0 % p ≠ 0)
      if inconsistent then none
      else
        let sol := (List.range nVars).map fun j =>
          match pivs.find? (fun pr => decide (pr.1 = j)) with
          | none => 0
          | some (_, pr) => pr.getD nVars 0 % p
        some sol

/-- Computable `𝔽_p` linear system solver `rows * x ≡ rhs (mod p)` (`p` prime).

Uncharged local steps: `modPRrefStep` Gaussian elimination (`O(m · k²)` operations mod `p`),
charged by `stepsLinP ((rows.length + 1) * (rhs.length + 1) * ((rows.headD []).length + 1) ^ 2 * (Nat.size p + 1) + 1)`. -/
def modPRankSolveP (p : ℕ) (rows : List (List ℕ)) (rhs : List ℕ) : GProg (Option (List ℕ)) := do
  let k := (rows.headD []).length
  stepsLinP ((rows.length + 1) * (rhs.length + 1) * (k + 1) ^ 2 * (Nat.size p + 1) + 1)
  pure (modPRankSolve p rows rhs)

/-- Pure `𝔽_p` nullspace basis for `rows * v ≡ 0 (mod p)` over `𝔽_p^{nVars}`. -/
def modPKernelBasis (p nVars : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  if p < 2 then []
  else
    let aug := rows.map fun r => (r.take nVars).map (· % p)
    let (pivs, _) := (List.range nVars).foldl (modPRrefStep p) ([], aug)
    let pivCols := pivs.map Prod.fst
    let freeCols := (List.range nVars).filter fun j => !(j ∈ pivCols)
    freeCols.map fun f =>
      (List.range nVars).map fun j =>
        if j = f then 1 % p
        else
          match pivs.find? (fun pr => decide (pr.1 = j)) with
          | none => 0
          | some (_, pr) => (p - pr.getD f 0 % p) % p

/-- Computable `𝔽_p` nullspace basis for `rows * v ≡ 0 (mod p)`.

Uncharged local steps: `modPRrefStep` Gaussian elimination (`O(m · nVars²)` operations mod `p`),
charged by `stepsLinP ((rows.length + 1) * (nVars + 1) ^ 3 * (Nat.size p + 1) + 1)`. -/
def modPKernelBasisP (p nVars : ℕ) (rows : List (List ℕ)) : GProg (List (List ℕ)) := do
  stepsLinP ((rows.length + 1) * (nVars + 1) ^ 3 * (Nat.size p + 1) + 1)
  pure (modPKernelBasis p nVars rows)

end ModPLinearAlgebra

/-! ## 2. Computable `NFPoly` evaluation and interpolation (`nfPolyEvalAtP`, `interpQPolyP`, `roundNFPolyP`) -/

section NFPolyEvalAndInterp

/-- Pure Horner evaluation of a rational polynomial `cs : List ℚ` at `z : ℚ × ℚ`. -/
def qevalC : List ℚ → ℚ × ℚ → ℚ × ℚ
  | [], _ => (0, 0)
  | c :: cs, z => cadd (c, 0) (cmul z (qevalC cs z))

/-- Horner evaluation of a rational polynomial `cs : List ℚ` at `z : ℚ × ℚ`.

Uncharged local steps: constant-size bookkeeping per coefficient; each coefficient is charged via
`cmulP` and `caddP`. -/
def qevalCP (cs : List ℚ) (z : ℚ × ℚ) : GProg (ℚ × ℚ) :=
  match cs with
  | [] => pure (0, 0)
  | c :: cs => do
    let acc ← qevalCP cs z
    let p ← cmulP z acc
    caddP (c, 0) p

/-- Horner evaluation of `P : NFPoly` at `z : ℚ × ℚ` using `approxNFGenP K prec`.

Uncharged local steps: those of `approxNFGenP`, `qevalCP`, `cmulP`, and `caddP`. -/
def nfPolyEvalAtP (K : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ) : GProg (ℚ × ℚ) := do
  let θ ← approxNFGenP K prec
  let coeffs ← P.mapM fun c => qevalCP c θ
  coeffs.foldrM (fun c acc => do
    let p ← cmulP z acc
    caddP c p) (0, 0)

/-- Interpolate an integer/rational polynomial from approximate complex evaluations `(vs, rs)`.

Uncharged local steps: those of `lagrangeInterpP`, `roundListP`, and dividing by `D`. -/
def interpQPolyP (vs rs : List (ℚ × ℚ)) (D : ℤ) : GProg (List ℚ) := do
  let L ← lagrangeInterpP vs rs
  let zs ← roundListP L
  zs.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)

/-- Reconstruct an `NFPoly` from conjugate evaluations `vs` and coefficient values `rsList`
over `K`, dividing by `D = disc(K.μ)`.

Uncharged local steps: those of `lagrangeInterpP`, `roundListP`, and `qdivP`. -/
def roundNFPolyP (D : ℤ) (vs : List (ℚ × ℚ)) (rsList : List (List (ℚ × ℚ))) : GProg NFPoly :=
  rsList.mapM fun rs => interpQPolyP vs rs D

end NFPolyEvalAndInterp

/-! ### Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.modPRankSolveP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.modPRankSolveP

/-- info: GaloisGroups.E2E.Primitive.modPKernelBasisP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.modPKernelBasisP

/-- info: GaloisGroups.E2E.Primitive.qevalCP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.qevalCP

/-- info: GaloisGroups.E2E.Primitive.nfPolyEvalAtP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.nfPolyEvalAtP

/-- info: GaloisGroups.E2E.Primitive.interpQPolyP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.interpQPolyP

/-- info: GaloisGroups.E2E.Primitive.roundNFPolyP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.roundNFPolyP

end ComputabilityChecks

/-! ## 3. Correctness and cost theorems -/

section SpecsAndCosts

variable {O : GOracle}

/-! ### `modPRankSolveP` and `modPKernelBasisP` -/

/-- Dot product over `ZMod p` of the first `L` entries of two `ℕ` lists. -/
def zmodDot (p L : ℕ) (r x : List ℕ) : ZMod p :=
  ∑ j ∈ Finset.range L, (r.getD j 0 : ZMod p) * (x.getD j 0 : ZMod p)

private lemma list_findIdx?_some_spec {α : Type*} (pred : α → Bool) :
    ∀ (l : List α) (i : ℕ), l.findIdx? pred = some i →
      ∃ h : i < l.length, pred l[i] = true := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    simp only [List.findIdx?_cons] at hi
    cases hp : pred a with
    | true =>
      simp only [hp, ↓reduceIte, Option.some.injEq] at hi
      subst hi
      exact ⟨by simp, hp⟩
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hi
      cases hf : l.findIdx? pred with
      | none => simp [hf] at hi
      | some k =>
        simp only [hf, Option.map_some, Option.some.injEq] at hi
        subst hi
        obtain ⟨hk, hpk⟩ := ih k hf
        exact ⟨Nat.succ_lt_succ hk, hpk⟩

private lemma list_findIdx?_none_spec {α : Type*} (pred : α → Bool) :
    ∀ (l : List α), l.findIdx? pred = none →
      ∀ (i : ℕ) (hi : i < l.length), pred l[i] = false := by
  intro l
  induction l with
  | nil => intro _ i hi; simp at hi
  | cons a l ih =>
    intro hnone i hi
    simp only [List.findIdx?_cons] at hnone
    cases hp : pred a with
    | true => simp [hp] at hnone
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff] at hnone
      cases i with
      | zero => exact hp
      | succ k => exact ih hnone k (by simpa using hi)

private lemma modPowNat_cast (a e p : ℕ) (hp : 2 ≤ p) :
    ((modPowNat a e p : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  have hp1 : ¬ p ≤ 1 := by omega
  unfold modPowNat
  simp only [hp1, ↓reduceIte]
  have hloop : ∀ exp base acc : ℕ,
      ((modPowNat.loop p base acc exp : ℕ) : ZMod p) = (acc : ZMod p) * (base : ZMod p) ^ exp := by
    intro exp
    induction exp using Nat.strong_induction_on with
    | ind exp ih =>
      intro base acc
      unfold modPowNat.loop
      split_ifs with h0 hodd
      · subst h0; simp [ZMod.natCast_mod]
      · have hdiv : exp / 2 < exp := Nat.div_lt_self (by omega) (by omega)
        rw [ih _ hdiv]
        simp only [ZMod.natCast_mod]
        have hexp : exp = 2 * (exp / 2) + 1 := by omega
        calc ((acc * base : ℕ) : ZMod p) * ((base * base : ℕ) : ZMod p) ^ (exp / 2)
            = (acc : ZMod p) * (base : ZMod p) * ((base : ZMod p) ^ 2) ^ (exp / 2) := by
              push_cast; ring
          _ = (acc : ZMod p) * (base : ZMod p) ^ (2 * (exp / 2) + 1) := by
              rw [← pow_mul, pow_add, pow_one]; ring
          _ = (acc : ZMod p) * (base : ZMod p) ^ exp := by rw [← hexp]
      · have hdiv : exp / 2 < exp := Nat.div_lt_self (by omega) (by omega)
        rw [ih _ hdiv]
        simp only [ZMod.natCast_mod]
        have hexp : exp = 2 * (exp / 2) := by omega
        calc (acc : ZMod p) * ((base * base : ℕ) : ZMod p) ^ (exp / 2)
            = (acc : ZMod p) * ((base : ZMod p) ^ 2) ^ (exp / 2) := by push_cast; ring
          _ = (acc : ZMod p) * (base : ZMod p) ^ (2 * (exp / 2)) := by rw [← pow_mul]
          _ = (acc : ZMod p) * (base : ZMod p) ^ exp := by rw [← hexp]
  simpa [ZMod.natCast_mod] using hloop e (a % p) 1

private lemma modInvPrime_mul (p a : ℕ) [Fact p.Prime] (ha : (a : ZMod p) ≠ 0) :
    ((modInvPrime p a : ℕ) : ZMod p) * (a : ZMod p) = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hinv : modInvPrime p a = modPowNat a (p - 2) p := by
    unfold modInvPrime
    have hnot : ¬ p ≤ 1 := by omega
    simp [hnot]
  rw [hinv, modPowNat_cast a (p - 2) p hp2, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one ha

private lemma modPRowScale_getD (p c : ℕ) (r : List ℕ) (j : ℕ) (hj : j < r.length) :
    ((modPRowScale p c r).getD j 0 : ZMod p) = (c : ZMod p) * (r.getD j 0 : ZMod p) := by
  simp only [modPRowScale, List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some,
    Option.getD_some, List.getElem?_eq_getElem hj]
  simp [ZMod.natCast_mod]

private lemma modPRowSub_getD (p c : ℕ) (hp : 0 < p) (r piv : List ℕ) (j : ℕ)
    (hj1 : j < r.length) (hj2 : j < piv.length) :
    ((modPRowSub p c r piv).getD j 0 : ZMod p) =
      (r.getD j 0 : ZMod p) - (c : ZMod p) * (piv.getD j 0 : ZMod p) := by
  have hj_zip : j < (List.zipWith (fun a b => (a + p - (c * b) % p) % p) r piv).length := by
    simp [hj1, hj2]
  rw [modPRowSub, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_zip, List.getElem_zipWith,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some, Option.getD_some]
  have hle : (c * piv[j]) % p ≤ r[j] + p := by
    have := Nat.mod_lt (c * piv[j]) hp
    omega
  rw [ZMod.natCast_mod, Nat.cast_sub hle]
  push_cast
  simp [ZMod.natCast_mod]

private lemma zmodDot_scale (p L c : ℕ) (r x : List ℕ) (hr : r.length = L) :
    zmodDot p L (modPRowScale p c r) x = (c : ZMod p) * zmodDot p L r x := by
  simp only [zmodDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [modPRowScale_getD p c r j (hr ▸ Finset.mem_range.1 hj)]
  ring

private lemma zmodDot_sub (p L c : ℕ) (hp : 0 < p) (r piv x : List ℕ)
    (hr : r.length = L) (hpiv : piv.length = L) :
    zmodDot p L (modPRowSub p c r piv) x = zmodDot p L r x - (c : ZMod p) * zmodDot p L piv x := by
  simp only [zmodDot, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjL : j < L := Finset.mem_range.1 hj
  rw [modPRowSub_getD p c hp r piv j (hr ▸ hjL) (hpiv ▸ hjL)]
  ring

/-- RREF invariant preserved by `modPRrefStep p` at column `col`. -/
private structure RrefInv (p L col : ℕ) (initRows : List (List ℕ))
    (st : List (ℕ × List ℕ) × List (List ℕ)) : Prop where
  rem_len : ∀ r ∈ st.2, r.length = L
  rem_zero : ∀ r ∈ st.2, ∀ c < col, (r.getD c 0 : ZMod p) = 0
  piv_lt_col : ∀ pr ∈ st.1, pr.1 < col
  piv_nodup : (st.1.map Prod.fst).Nodup
  piv_len : ∀ pr ∈ st.1, pr.2.length = L
  piv_diag : ∀ pr ∈ st.1, (pr.2.getD pr.1 0 : ZMod p) = 1
  piv_zero_lt : ∀ pr ∈ st.1, ∀ c < pr.1, (pr.2.getD c 0 : ZMod p) = 0
  piv_zero_piv : ∀ pr ∈ st.1, ∀ pr' ∈ st.1, pr'.1 ≠ pr.1 → (pr.2.getD pr'.1 0 : ZMod p) = 0
  sol_equiv : ∀ x : List ℕ,
    (∀ r ∈ initRows, zmodDot p L r x = 0) ↔
    (∀ r ∈ st.2, zmodDot p L r x = 0) ∧ (∀ pr ∈ st.1, zmodDot p L pr.2 x = 0)

private lemma mem_or_eq_of_eraseIdx {α : Type*} :
    ∀ (l : List α) (k : ℕ) (_hk : k < l.length) {r : α}, r ∈ l → r ∈ l.eraseIdx k ∨ r = l[k]
  | [], _, hk, _, _ => absurd hk (by simp)
  | _ :: l, 0, _, _, hr => by
    rcases List.mem_cons.1 hr with rfl | hr'
    · exact Or.inr rfl
    · exact Or.inl hr'
  | _ :: l, k + 1, hk, _, hr => by
    rcases List.mem_cons.1 hr with rfl | hr'
    · exact Or.inl List.mem_cons_self
    · rcases mem_or_eq_of_eraseIdx l k (by simpa using hk) hr' with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h2

private lemma modPRrefStep_inv (p L col : ℕ) [Fact p.Prime] (hcol : col < L)
    (initRows : List (List ℕ)) (st : List (ℕ × List ℕ) × List (List ℕ))
    (hinv : RrefInv p L col initRows st) :
    RrefInv p L (col + 1) initRows (modPRrefStep p st col) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set pivs := st.1
  set rem := st.2.map fun r => r.map (· % p)
  have hrem_mem : ∀ r ∈ rem, ∃ r₀ ∈ st.2, r = r₀.map (· % p) := fun r hr => by
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    exact ⟨r₀, hr₀, rfl⟩
  have hrem_len : ∀ r ∈ rem, r.length = L := fun r hr => by
    obtain ⟨r₀, hr₀, rfl⟩ := hrem_mem r hr
    simp [hinv.rem_len r₀ hr₀]
  have hrem_dot : ∀ (r₀ x : List ℕ), r₀.length = L →
      zmodDot p L (r₀.map (· % p)) x = zmodDot p L r₀ x := fun r₀ x hr₀ => by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjL : j < L := Finset.mem_range.1 hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (hr₀ ▸ hjL), Option.map_some, Option.getD_some, ZMod.natCast_mod]
  have hrem_zero : ∀ r ∈ rem, ∀ c < col, (r.getD c 0 : ZMod p) = 0 := fun r hr c hc => by
    obtain ⟨r₀, hr₀, rfl⟩ := hrem_mem r hr
    have hlen : c < r₀.length := (hinv.rem_len r₀ hr₀) ▸ (hc.trans hcol)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlen, Option.map_some, Option.getD_some, ZMod.natCast_mod]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] using hinv.rem_zero r₀ hr₀ c hc
  have hrem_equiv : ∀ x, (∀ r ∈ st.2, zmodDot p L r x = 0) ↔ (∀ r ∈ rem, zmodDot p L r x = 0) := by
    intro x
    constructor
    · intro h r hr
      obtain ⟨r₀, hr₀, rfl⟩ := hrem_mem r hr
      rw [hrem_dot r₀ x (hinv.rem_len r₀ hr₀)]
      exact h r₀ hr₀
    · intro h r₀ hr₀
      rw [← hrem_dot r₀ x (hinv.rem_len r₀ hr₀)]
      exact h _ (List.mem_map_of_mem hr₀)
  change RrefInv p L (col + 1) initRows
    (match rem.findIdx? (fun r => decide (r.getD col 0 % p ≠ 0)) with
    | none => (pivs, rem)
    | some pivIdx =>
      if h : pivIdx < rem.length then
        let pivRowRaw := rem[pivIdx]
        let rest := rem.eraseIdx pivIdx
        let a := pivRowRaw.getD col 0 % p
        let invA := modInvPrime p a
        let pivRow := modPRowScale p invA pivRowRaw
        let cleared := rest.map fun r =>
          let c := r.getD col 0 % p
          if c = 0 then r else modPRowSub p c r pivRow
        let pivs' := pivs.map fun (pc, pr) =>
          let c := pr.getD col 0 % p
          (pc, if c = 0 then pr else modPRowSub p c pr pivRow)
        (pivs' ++ [(col, pivRow)], cleared)
      else (pivs, rem))
  cases hfind : rem.findIdx? (fun r => decide (r.getD col 0 % p ≠ 0)) with
  | none =>
    refine ⟨hrem_len, ?_, fun pr hpr => (hinv.piv_lt_col pr hpr).trans (Nat.lt_succ_self _),
      hinv.piv_nodup, hinv.piv_len, hinv.piv_diag, hinv.piv_zero_lt, hinv.piv_zero_piv, fun x => ?_⟩
    · intro r hr c hc
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hceq
      · exact hrem_zero r hr c hc'
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
        have hfalse := list_findIdx?_none_spec _ rem hfind i hi
        simp only [decide_eq_false_iff_not, not_not] at hfalse
        have hmod : (rem[i].getD col 0 : ZMod p) = ((rem[i].getD col 0 % p : ℕ) : ZMod p) := by
          simp [ZMod.natCast_mod]
        rw [hceq, hmod, hfalse, Nat.cast_zero]
    · rw [hinv.sol_equiv x, hrem_equiv x]
  | some pivIdx =>
    obtain ⟨hlt, hpred_true⟩ := list_findIdx?_some_spec _ rem pivIdx hfind
    simp only [hlt, ↓reduceDIte]
    set pivRowRaw := rem[pivIdx]
    set rest := rem.eraseIdx pivIdx
    set a := pivRowRaw.getD col 0 % p
    set invA := modInvPrime p a
    set pivRow := modPRowScale p invA pivRowRaw
    have hpivRaw_len : pivRowRaw.length = L := hrem_len _ (List.getElem_mem _)
    have hpiv_len : pivRow.length = L := by simp [pivRow, modPRowScale, hpivRaw_len]
    have ha_ne : a ≠ 0 := by
      simpa [a, pivRowRaw, decide_eq_true_eq] using hpred_true
    have ha_zmod : (a : ZMod p) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff a p).1 hz
      have halt : a < p := Nat.mod_lt _ hp_pos
      exact ha_ne (Nat.eq_zero_of_dvd_of_lt hdvd halt)
    have hinv_a : (invA : ZMod p) * (pivRowRaw.getD col 0 : ZMod p) = 1 := by
      have hmod : (pivRowRaw.getD col 0 : ZMod p) = (a : ZMod p) := by
        simp [a, ZMod.natCast_mod]
      rw [hmod]
      exact modInvPrime_mul p a ha_zmod
    have hpiv_diag : (pivRow.getD col 0 : ZMod p) = 1 := by
      rw [modPRowScale_getD p invA pivRowRaw col (hpivRaw_len ▸ hcol)]
      exact hinv_a
    have hpiv_zero_lt : ∀ c < col, (pivRow.getD c 0 : ZMod p) = 0 := fun c hc => by
      rw [modPRowScale_getD p invA pivRowRaw c (hpivRaw_len ▸ (hc.trans hcol))]
      rw [hrem_zero pivRowRaw (List.getElem_mem _) c hc, mul_zero]
    set cleared := rest.map fun r =>
      let c := r.getD col 0 % p
      if c = 0 then r else modPRowSub p c r pivRow
    set pivs' := pivs.map fun (pc, pr) =>
      let c := pr.getD col 0 % p
      (pc, if c = 0 then pr else modPRowSub p c pr pivRow)
    have hrest_len : ∀ r ∈ rest, r.length = L := fun r hr =>
      hrem_len r (List.mem_of_mem_eraseIdx hr)
    have hcleared_len : ∀ r ∈ cleared, r.length = L := fun r hr => by
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      have hr₀_len := hrest_len r₀ hr₀
      dsimp only
      split_ifs
      · exact hr₀_len
      · simp [modPRowSub, hr₀_len, hpiv_len]
    refine ⟨hcleared_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr c hc
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      have hr₀_rem := List.mem_of_mem_eraseIdx hr₀
      have hr₀_len := hrem_len r₀ hr₀_rem
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hceq
      · split_ifs
        · exact hrem_zero r₀ hr₀_rem c hc'
        · rw [modPRowSub_getD p _ hp_pos r₀ pivRow c (hr₀_len ▸ (hc'.trans hcol)) (hpiv_len ▸ (hc'.trans hcol))]
          rw [hrem_zero r₀ hr₀_rem c hc', hpiv_zero_lt c hc', mul_zero, sub_zero]
      · split_ifs with hc0
        · rw [hceq, ← ZMod.natCast_mod, hc0, Nat.cast_zero]
        · rw [hceq, modPRowSub_getD p _ hp_pos r₀ pivRow col (hr₀_len ▸ hcol) (hpiv_len ▸ hcol)]
          rw [hpiv_diag, mul_one, ZMod.natCast_mod, sub_self]
    · intro pr hpr
      rcases List.mem_append.1 hpr with hpr | hpr
      · obtain ⟨pr₀, hpr₀, hpe⟩ := List.mem_map.1 hpr
        rw [← hpe]
        exact (hinv.piv_lt_col pr₀ hpr₀).trans (Nat.lt_succ_self _)
      · simp only [List.mem_singleton] at hpr; rw [hpr]; omega
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      have hmap_eq : pivs'.map Prod.fst = pivs.map Prod.fst := by
        simp [pivs', List.map_map, Function.comp_def]
      refine ⟨hmap_eq ▸ hinv.piv_nodup, List.nodup_singleton _, ?_⟩
      intro a' ha' b' hb' heq
      rw [List.mem_singleton] at hb'; subst hb'
      rw [hmap_eq] at ha'
      obtain ⟨pr₀, hpr₀, rfl⟩ := List.mem_map.1 ha'
      have := hinv.piv_lt_col pr₀ hpr₀
      omega
    · intro pr hpr
      rcases List.mem_append.1 hpr with hpr | hpr
      · obtain ⟨⟨pc, pr₀⟩, hpr₀, hpe⟩ := List.mem_map.1 hpr
        have hp_len := hinv.piv_len (pc, pr₀) hpr₀
        rw [← hpe]; dsimp only
        split_ifs
        · exact hp_len
        · simp [modPRowSub, hp_len, hpiv_len]
      · simp only [List.mem_singleton] at hpr; rw [hpr]; exact hpiv_len
    · intro pr hpr
      rcases List.mem_append.1 hpr with hpr | hpr
      · obtain ⟨⟨pc, pr₀⟩, hpr₀, hpe⟩ := List.mem_map.1 hpr
        have hp_len := hinv.piv_len (pc, pr₀) hpr₀
        have hp_lt := hinv.piv_lt_col (pc, pr₀) hpr₀
        rw [← hpe]; dsimp only
        split_ifs
        · exact hinv.piv_diag (pc, pr₀) hpr₀
        · rw [modPRowSub_getD p _ hp_pos pr₀ pivRow pc (hp_len ▸ (hp_lt.trans hcol)) (hpiv_len ▸ (hp_lt.trans hcol))]
          rw [hpiv_zero_lt pc hp_lt, mul_zero, sub_zero]
          exact hinv.piv_diag (pc, pr₀) hpr₀
      · simp only [List.mem_singleton] at hpr; rw [hpr]; exact hpiv_diag
    · intro pr hpr c hc
      rcases List.mem_append.1 hpr with hpr | hpr
      · obtain ⟨⟨pc, pr₀⟩, hpr₀, hpe⟩ := List.mem_map.1 hpr
        have hp_len := hinv.piv_len (pc, pr₀) hpr₀
        have hp_lt := hinv.piv_lt_col (pc, pr₀) hpr₀
        rw [← hpe] at hc ⊢; dsimp only at hc ⊢
        split_ifs
        · exact hinv.piv_zero_lt (pc, pr₀) hpr₀ c hc
        · rw [modPRowSub_getD p _ hp_pos pr₀ pivRow c (hp_len ▸ (hc.trans (hp_lt.trans hcol))) (hpiv_len ▸ (hc.trans (hp_lt.trans hcol)))]
          rw [hinv.piv_zero_lt (pc, pr₀) hpr₀ c hc, hpiv_zero_lt c (hc.trans hp_lt), mul_zero, sub_zero]
      · simp only [List.mem_singleton] at hpr; rw [hpr] at hc ⊢; exact hpiv_zero_lt c hc
    · intro pr hpr pr' hpr' hne
      rcases List.mem_append.1 hpr with hpr | hpr
      · obtain ⟨⟨pc, pr₀⟩, hpr₀, hpe⟩ := List.mem_map.1 hpr
        have hp_len := hinv.piv_len (pc, pr₀) hpr₀
        have hp_lt := hinv.piv_lt_col (pc, pr₀) hpr₀
        rw [← hpe] at hne ⊢; dsimp only at hne ⊢
        rcases List.mem_append.1 hpr' with hpr' | hpr'
        · obtain ⟨⟨pc', pr₀'⟩, hpr₀', hpe'⟩ := List.mem_map.1 hpr'
          have hp'_lt := hinv.piv_lt_col (pc', pr₀') hpr₀'
          rw [← hpe'] at hne ⊢; dsimp only at hne ⊢
          split_ifs
          · exact hinv.piv_zero_piv (pc, pr₀) hpr₀ (pc', pr₀') hpr₀' hne
          · rw [modPRowSub_getD p _ hp_pos pr₀ pivRow pc' (hp_len ▸ (hp'_lt.trans hcol)) (hpiv_len ▸ (hp'_lt.trans hcol))]
            rw [hinv.piv_zero_piv (pc, pr₀) hpr₀ (pc', pr₀') hpr₀' hne, hpiv_zero_lt pc' hp'_lt, mul_zero, sub_zero]
        · simp only [List.mem_singleton] at hpr'
          rw [hpr']; dsimp only
          split_ifs with hc0
          · rw [← ZMod.natCast_mod, hc0, Nat.cast_zero]
          · rw [modPRowSub_getD p _ hp_pos pr₀ pivRow col (hp_len ▸ hcol) (hpiv_len ▸ hcol)]
            rw [hpiv_diag, mul_one, ZMod.natCast_mod, sub_self]
      · simp only [List.mem_singleton] at hpr
        rw [hpr] at hne ⊢; dsimp only at hne ⊢
        rcases List.mem_append.1 hpr' with hpr' | hpr'
        · obtain ⟨⟨pc', pr₀'⟩, hpr₀', hpe'⟩ := List.mem_map.1 hpr'
          have hp'_lt := hinv.piv_lt_col (pc', pr₀') hpr₀'
          rw [← hpe']; dsimp only
          exact hpiv_zero_lt pc' hp'_lt
        · simp only [List.mem_singleton] at hpr'
          rw [hpr'] at hne
          exact absurd rfl hne
    · intro x
      rw [hinv.sol_equiv x, hrem_equiv x]
      have hpiv_dot_equiv : zmodDot p L pivRow x = 0 ↔ zmodDot p L pivRowRaw x = 0 := by
        rw [zmodDot_scale p L invA pivRowRaw x hpivRaw_len]
        have hinv_ne : (invA : ZMod p) ≠ 0 := by
          intro hz
          rw [hz, zero_mul] at hinv_a
          exact one_ne_zero hinv_a.symm
        exact mul_eq_zero_iff_left hinv_ne
      constructor
      · rintro ⟨hrem_all, hpivs_all⟩
        have hpivRaw_zero : zmodDot p L pivRowRaw x = 0 := hrem_all _ (List.getElem_mem _)
        have hpiv_zero : zmodDot p L pivRow x = 0 := hpiv_dot_equiv.2 hpivRaw_zero
        refine ⟨?_, ?_⟩
        · intro r hr
          obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
          have hr₀_rem := List.mem_of_mem_eraseIdx hr₀
          have hr₀_len := hrem_len r₀ hr₀_rem
          dsimp only
          split_ifs
          · exact hrem_all r₀ hr₀_rem
          · rw [zmodDot_sub p L _ hp_pos r₀ pivRow x hr₀_len hpiv_len, hrem_all r₀ hr₀_rem,
              hpiv_zero, mul_zero, sub_zero]
        · intro pr hpr
          rcases List.mem_append.1 hpr with hpr | hpr
          · obtain ⟨⟨pc, pr₀⟩, hpr₀, hpe⟩ := List.mem_map.1 hpr
            have hp_len := hinv.piv_len (pc, pr₀) hpr₀
            rw [← hpe]; dsimp only
            split_ifs
            · exact hpivs_all (pc, pr₀) hpr₀
            · rw [zmodDot_sub p L _ hp_pos pr₀ pivRow x hp_len hpiv_len,
                hpivs_all (pc, pr₀) hpr₀, hpiv_zero, mul_zero, sub_zero]
          · simp only [List.mem_singleton] at hpr; rw [hpr]; exact hpiv_zero
      · rintro ⟨hcleared_all, hpivs'_all⟩
        have hpiv_zero : zmodDot p L pivRow x = 0 :=
          hpivs'_all _ (List.mem_append_right _ (List.mem_singleton_self _))
        have hpivRaw_zero : zmodDot p L pivRowRaw x = 0 := hpiv_dot_equiv.1 hpiv_zero
        refine ⟨?_, ?_⟩
        · intro r hr
          rcases mem_or_eq_of_eraseIdx rem pivIdx hlt hr with hr_rest | rfl
          · have hcm := hcleared_all _ (List.mem_map_of_mem hr_rest)
            have hr_len := hrem_len r hr
            dsimp only at hcm
            split_ifs at hcm
            · exact hcm
            · rw [zmodDot_sub p L _ hp_pos r pivRow x hr_len hpiv_len, hpiv_zero, mul_zero, sub_zero] at hcm
              exact hcm
          · exact hpivRaw_zero
        · intro pr hpr
          have hcm := hpivs'_all _ (List.mem_append_left _ (List.mem_map_of_mem hpr))
          have hp_len := hinv.piv_len pr hpr
          dsimp only at hcm
          split_ifs at hcm
          · exact hcm
          · rw [zmodDot_sub p L _ hp_pos pr.2 pivRow x hp_len hpiv_len, hpiv_zero, mul_zero, sub_zero] at hcm
            exact hcm

private lemma rref_foldl_inv (p L nVars : ℕ) [Fact p.Prime] (hn : nVars ≤ L)
    (initRows : List (List ℕ)) (hlen : ∀ r ∈ initRows, r.length = L) :
    RrefInv p L nVars initRows ((List.range nVars).foldl (modPRrefStep p) ([], initRows)) := by
  have haux : ∀ k, k ≤ nVars →
      RrefInv p L k initRows ((List.range k).foldl (modPRrefStep p) ([], initRows)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨hlen, fun _ _ _ hc => by omega, (fun _ h => by cases h), List.nodup_nil,
        (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h), fun x => ⟨fun h => ⟨h, (fun _ h' => by cases h')⟩, fun h => h.1⟩⟩
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact modPRrefStep_inv p L k (by omega) initRows _ (ih (by omega))
  exact haux nVars le_rfl

theorem modPRankSolveP_spec (O : GOracle) {p : ℕ} [Fact p.Prime]
    {rows : List (List ℕ)} {rhs : List ℕ}
    (hunif : ∀ r ∈ rows, r.length = (rows.headD []).length)
    (hlen_rhs : rows.length ≤ rhs.length) :
    (∀ sol, (modPRankSolveP p rows rhs).run O = some sol →
      sol.length = (rows.headD []).length ∧
      ∀ i : Fin rows.length,
        (∑ j ∈ Finset.range (rows.headD []).length,
          (rows[i].getD j 0 : ZMod p) * (sol.getD j 0 : ZMod p)) = (rhs.getD i.1 0 : ZMod p)) ∧
    ((∃ x : List ℕ, ∀ i : Fin rows.length,
        (∑ j ∈ Finset.range (rows.headD []).length,
          (rows[i].getD j 0 : ZMod p) * (x.getD j 0 : ZMod p)) = (rhs.getD i.1 0 : ZMod p)) →
      ((modPRankSolveP p rows rhs).run O).isSome) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hnot : ¬ p < 2 := by omega
  simp only [modPRankSolveP, Prog.run_bind, Prog.run_pure', modPRankSolve, hnot, ↓reduceIte]
  cases rows with
  | nil =>
    simp only [List.headD_nil, List.length_nil]
    constructor
    · intro sol hsol
      injection hsol with hs
      subst hs
      exact ⟨rfl, fun i => Fin.elim0 i⟩
    · intro _
      simp
  | cons r₀ rs =>
    set rows' := r₀ :: rs
    set nVars := r₀.length
    have hhead : rows'.headD [] = r₀ := rfl
    rw [hhead]
    set aug := (List.range rows'.length).map fun i =>
      ((rows'.getD i []).take nVars).map (· % p) ++ [rhs.getD i 0 % p]
    have haug_len : ∀ r ∈ aug, r.length = nVars + 1 := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      rw [List.mem_range] at hi
      have hrow_len : (rows'.getD i []).length = nVars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
          hunif _ (List.getElem_mem _), hhead]
      have hmin : min nVars (rows'.getD i []).length = nVars := by
        rw [hrow_len]; exact min_self _
      simp only [List.length_append, List.length_map, List.length_take, List.length_singleton, hmin]
    have hinv := rref_foldl_inv p (nVars + 1) nVars (Nat.le_succ _) aug haug_len
    set res := (List.range nVars).foldl (modPRrefStep p) ([], aug)
    set pivs := res.1
    set rem := res.2
    let xPad : List ℕ → List ℕ := fun x => (List.range nVars).map fun j => x.getD j 0
    have hxPad_len : ∀ x, (xPad x).length = nVars := fun x => by simp [xPad]
    have hp_neg1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have hp1 : 1 ≤ p := by omega
      rw [Nat.cast_sub hp1, ZMod.natCast_self, zero_sub, Nat.cast_one]
    have haug_dot : ∀ (x : List ℕ) (i : ℕ) (hi : i < rows'.length),
        zmodDot p (nVars + 1) (aug[i]'(by simp [aug, hi])) (xPad x ++ [p - 1]) =
        (∑ j ∈ Finset.range nVars, (rows'[i].getD j 0 : ZMod p) * (x.getD j 0 : ZMod p)) -
          (rhs.getD i 0 : ZMod p) := by
      intro x i hi
      simp only [zmodDot, Finset.sum_range_succ]
      have hsum1 : ∑ j ∈ Finset.range nVars,
          ((aug[i]'(by simp [aug, hi])).getD j 0 : ZMod p) * ((xPad x ++ [p - 1]).getD j 0 : ZMod p) =
          ∑ j ∈ Finset.range nVars, (rows'[i].getD j 0 : ZMod p) * (x.getD j 0 : ZMod p) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < nVars := Finset.mem_range.1 hj
        have hr_len : rows'[i].length = nVars := by
          rw [hunif rows'[i] (List.getElem_mem _), hhead]
        have haug_j : ((aug[i]'(by simp [aug, hi])).getD j 0 : ZMod p) = (rows'[i].getD j 0 : ZMod p) := by
          simp only [aug, List.getElem_map, List.getElem_range]
          have htake : (((rows'.getD i []).take nVars).map (· % p)).length = nVars := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hr_len]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem (hr_len ▸ hj_lt), List.getElem?_take_of_lt hj_lt,
            ZMod.natCast_mod]
        have hx_j : ((xPad x ++ [p - 1]).getD j 0 : ZMod p) = (x.getD j 0 : ZMod p) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hxPad_len]; exact hj_lt)]
          simp [xPad, List.getElem?_map, List.getElem?_range hj_lt]
        rw [haug_j, hx_j]
      have hlast_aug : ((aug[i]'(by simp [aug, hi])).getD nVars 0 : ZMod p) = (rhs.getD i 0 : ZMod p) := by
        have hr_len : rows'[i].length = nVars := by
          rw [hunif rows'[i] (List.getElem_mem _), hhead]
        have htake : (((rows'.getD i []).take nVars).map (· % p)).length = nVars := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hr_len]
        simp only [aug, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), htake, Nat.sub_self]
        simp [ZMod.natCast_mod]
      have hlast_x : ((xPad x ++ [p - 1]).getD nVars 0 : ZMod p) = -1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hxPad_len]), hxPad_len, Nat.sub_self]
        simpa using hp_neg1
      rw [hsum1, hlast_aug, hlast_x]
      ring
    have hall_dot_equiv : ∀ x : List ℕ,
        (∀ r ∈ aug, zmodDot p (nVars + 1) r (xPad x ++ [p - 1]) = 0) ↔
        (∀ i : Fin rows'.length,
          (∑ j ∈ Finset.range nVars, (rows'[i].getD j 0 : ZMod p) * (x.getD j 0 : ZMod p)) =
            (rhs.getD i.1 0 : ZMod p)) := by
      intro x
      constructor
      · intro h i
        have := h _ (List.getElem_mem (l := aug) (n := i.1) (by simp [aug]))
        rw [haug_dot x i.1 i.2, sub_eq_zero] at this
        exact this
      · intro h r hr
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
        rw [List.mem_range] at hi
        have := h ⟨i, hi⟩
        have hdot := haug_dot x i hi
        simp only [aug, List.getElem_map, List.getElem_range] at hdot
        rw [hdot, sub_eq_zero]
        exact this
    constructor
    · intro sol hsol
      dsimp only [rows'] at hsol
      split_ifs at hsol with hinc
      injection hsol with hs
      subst hs
      refine ⟨by simp, ?_⟩
      set sol0 := (List.range nVars).map fun j =>
        match pivs.find? (fun pr => decide (pr.1 = j)) with
        | none => 0
        | some (_, pr) => pr.getD nVars 0 % p
      have hsol_len : sol0.length = nVars := by simp [sol0]
      have hsol_pad : xPad sol0 = sol0 := by
        refine List.ext_getElem (by simp [xPad, hsol_len]) fun j hj1 hj2 => ?_
        simp only [xPad, List.getElem_map, List.getElem_range]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
      have hrem_z : ∀ r ∈ rem, zmodDot p (nVars + 1) r (xPad sol0 ++ [p - 1]) = 0 := by
        intro r hr
        simp only [zmodDot, Finset.sum_range_succ]
        have h1 : ∑ j ∈ Finset.range nVars,
            (r.getD j 0 : ZMod p) * ((xPad sol0 ++ [p - 1]).getD j 0 : ZMod p) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [hinv.rem_zero r hr j (Finset.mem_range.1 hj), zero_mul]
        have h2 : (r.getD nVars 0 : ZMod p) = 0 := by
          have hfalse : ¬ (r.getD nVars 0 % p ≠ 0) := by
            intro hne
            apply hinc
            exact List.any_eq_true.2 ⟨r, hr, by simpa using hne⟩
          push Not at hfalse
          rw [← ZMod.natCast_mod, hfalse, Nat.cast_zero]
        rw [h1, h2, zero_mul, add_zero]
      have hpivs_z : ∀ pr ∈ pivs, zmodDot p (nVars + 1) pr.2 (xPad sol0 ++ [p - 1]) = 0 := by
        intro ⟨pc, pr⟩ hpr
        have hpc_lt : pc < nVars := hinv.piv_lt_col (pc, pr) hpr
        have hfind : pivs.find? (fun p' => decide (p'.1 = pc)) = some (pc, pr) := by
          cases hf : pivs.find? (fun p' => decide (p'.1 = pc)) with
          | none =>
            have := List.find?_eq_none.1 hf (pc, pr) hpr
            simp at this
          | some q =>
            have hq_mem : q ∈ pivs := List.mem_of_find?_eq_some hf
            have hq_pred : q.1 = pc := by simpa using List.find?_some hf
            have hq_eq : q = (pc, pr) := by
              obtain ⟨i1, hi1, hq1⟩ := List.mem_iff_getElem.1 hq_mem
              obtain ⟨i2, hi2, hq2⟩ := List.mem_iff_getElem.1 hpr
              have hi1' : i1 < (pivs.map Prod.fst).length := by simp [hi1]
              have hi2' : i2 < (pivs.map Prod.fst).length := by simp [hi2]
              have hi12 : i1 = i2 :=
                (hinv.piv_nodup.getElem_inj_iff (i := i1) (j := i2) (hi := hi1') (hj := hi2')).1 (by
                  rw [List.getElem_map, List.getElem_map, hq1, hq2, hq_pred])
              subst hi12
              exact hq1.symm.trans hq2
            rw [hq_eq]
        simp only [zmodDot, Finset.sum_range_succ]
        have hsum_single : ∑ j ∈ Finset.range nVars,
            (pr.getD j 0 : ZMod p) * ((xPad sol0 ++ [p - 1]).getD j 0 : ZMod p) =
            (pr.getD nVars 0 : ZMod p) := by
          rw [Finset.sum_eq_single pc]
          · rw [hinv.piv_diag (pc, pr) hpr, one_mul, hsol_pad]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hsol_len]; exact hpc_lt)]
            simp [sol0, List.getElem?_map, List.getElem?_range hpc_lt, hfind, ZMod.natCast_mod]
          · intro j hj hne
            have hj_lt : j < nVars := Finset.mem_range.1 hj
            rw [hsol_pad]
            rw [List.getD_eq_getElem?_getD (l := sol0 ++ [p - 1]),
              List.getElem?_append_left (by rw [hsol_len]; exact hj_lt),
              List.getElem?_eq_getElem (by rw [hsol_len]; exact hj_lt), Option.getD_some]
            simp only [sol0, List.getElem_map, List.getElem_range]
            cases hf : pivs.find? (fun p' => decide (p'.1 = j)) with
            | none => simp
            | some q =>
              have hq_mem : q ∈ pivs := List.mem_of_find?_eq_some hf
              have hq_pred : q.1 = j := by simpa using List.find?_some hf
              have hzero : (pr.getD q.1 0 : ZMod p) = 0 := hinv.piv_zero_piv (pc, pr) hpr q hq_mem (hq_pred ▸ hne)
              rw [hq_pred] at hzero
              rw [hzero, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_range.2 hpc_lt) hnot
        have hlast_x : ((xPad sol0 ++ [p - 1]).getD nVars 0 : ZMod p) = -1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hxPad_len]), hxPad_len, Nat.sub_self]
          simpa using hp_neg1
        rw [hsum_single, hlast_x]
        ring
      exact (hall_dot_equiv sol0).1 ((hinv.sol_equiv (xPad sol0 ++ [p - 1])).2 ⟨hrem_z, hpivs_z⟩)
    · rintro ⟨x, hx⟩
      have hrem_z : ∀ r ∈ rem, zmodDot p (nVars + 1) r (xPad x ++ [p - 1]) = 0 :=
        ((hinv.sol_equiv (xPad x ++ [p - 1])).1 ((hall_dot_equiv x).2 hx)).1
      have hnot_inc : (rem.any fun r => decide (r.getD nVars 0 % p ≠ 0)) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨r, hr, hne⟩ := List.any_eq_true.1 htrue
        simp only [decide_eq_true_eq] at hne
        have hr_z := hrem_z r hr
        simp only [zmodDot, Finset.sum_range_succ] at hr_z
        have hsum0 : ∑ j ∈ Finset.range nVars,
            (r.getD j 0 : ZMod p) * ((xPad x ++ [p - 1]).getD j 0 : ZMod p) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hinv.rem_zero r hr j (Finset.mem_range.1 hj), zero_mul]
        have hlast_x : ((xPad x ++ [p - 1]).getD nVars 0 : ZMod p) = -1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hxPad_len]), hxPad_len, Nat.sub_self]
          simpa using hp_neg1
        rw [hsum0, zero_add, hlast_x, mul_neg_one, neg_eq_zero] at hr_z
        have hdvd := (ZMod.natCast_eq_zero_iff (r.getD nVars 0) p).1 hr_z
        exact hne (Nat.dvd_iff_mod_eq_zero.1 hdvd)
      dsimp only [rows']
      change (if (rem.any fun r => decide (r.getD nVars 0 % p ≠ 0)) = true then none
        else some _).isSome = true
      rw [hnot_inc]
      simp

theorem cost_modPRankSolveP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (p : ℕ) (rows : List (List ℕ)) (rhs : List ℕ),
      (modPRankSolveP p rows rhs).cost O ≤
        K * (rows.length + rhs.length + (rows.headD []).length + Nat.size p + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  refine ⟨K₀ * 3 ^ K₀ + 6, fun p rows rhs => ?_⟩
  simp only [modPRankSolveP, Prog.cost_bind]
  have hpure0 : (pure (modPRankSolve p rows rhs) : GProg (Option (List ℕ))).cost O = 0 := by simp
  rw [hpure0, add_zero]
  set N := rows.length + rhs.length + (rows.headD []).length + Nat.size p + 2
  have hN1 : 1 ≤ N := by omega
  have h1 : (rows.length + 1) * (rhs.length + 1) * ((rows.headD []).length + 1) ^ 2 * (Nat.size p + 1) + 1 ≤
      N ^ 5 := by
    have ha : rows.length + 1 ≤ N := by omega
    have hb : rhs.length + 1 ≤ N := by omega
    have hc : (rows.headD []).length + 1 ≤ N := by omega
    have hd : Nat.size p + 1 ≤ N - 1 := by omega
    have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
    calc (rows.length + 1) * (rhs.length + 1) * ((rows.headD []).length + 1) ^ 2 * (Nat.size p + 1) + 1
        ≤ N * N * N ^ 2 * (N - 1) + 1 := by gcongr
      _ = N ^ 4 * (N - 1) + 1 := by ring
      _ ≤ N ^ 4 * (N - 1) + N ^ 4 := Nat.add_le_add_left hN4 _
      _ = N ^ 4 * (N - 1 + 1) := by ring
      _ = N ^ 5 := by rw [Nat.sub_add_cancel hN1]; ring
  have h5 : 5 ≤ K₀ * 3 ^ K₀ + 6 := by omega
  calc (stepsLinP ((rows.length + 1) * (rhs.length + 1) * ((rows.headD []).length + 1) ^ 2 * (Nat.size p + 1) + 1)).cost O
      ≤ ((rows.length + 1) * (rhs.length + 1) * ((rows.headD []).length + 1) ^ 2 * (Nat.size p + 1) + 1) *
          (K₀ * 3 ^ K₀) := (cost_stepsLinP_le O _).trans (Nat.mul_le_mul_left _ hstep)
    _ ≤ N ^ 5 * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ h1
    _ ≤ N ^ (K₀ * 3 ^ K₀ + 6) * (K₀ * 3 ^ K₀ + 6) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hN1 h5) (by omega)
    _ = (K₀ * 3 ^ K₀ + 6) * N ^ (K₀ * 3 ^ K₀ + 6) := by ring

theorem modPKernelBasisP_spec (O : GOracle) {p nVars : ℕ} [Fact p.Prime]
    {rows : List (List ℕ)} (hunif : ∀ r ∈ rows, nVars ≤ r.length) :
    let basis := (modPKernelBasisP p nVars rows).run O
    (∀ v ∈ basis, v.length = nVars ∧
      ∀ r ∈ rows, (∑ j ∈ Finset.range nVars, (r.getD j 0 : ZMod p) * (v.getD j 0 : ZMod p)) = 0) ∧
    (∀ i₁ i₂ : Fin basis.length, i₁ ≠ i₂ →
      ∃ f : Fin nVars, (basis[i₁].getD f.1 0 : ZMod p) = 1 ∧ (basis[i₂].getD f.1 0 : ZMod p) = 0) ∧
    (∀ w : List ℕ,
      (∀ r ∈ rows, (∑ j ∈ Finset.range nVars, (r.getD j 0 : ZMod p) * (w.getD j 0 : ZMod p)) = 0) →
      ∃ cs : Fin basis.length → ZMod p, ∀ j : Fin nVars,
        (w.getD j.1 0 : ZMod p) = ∑ i : Fin basis.length, cs i * (basis[i].getD j.1 0 : ZMod p)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hnot : ¬ p < 2 := by omega
  intro basis
  set aug := rows.map fun r => (r.take nVars).map (· % p)
  have haug_len : ∀ r ∈ aug, r.length = nVars := fun r hr => by
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    simp only [List.length_map, List.length_take]
    exact min_eq_left (hunif r₀ hr₀)
  have hinv := rref_foldl_inv p nVars nVars le_rfl aug haug_len
  set res := (List.range nVars).foldl (modPRrefStep p) ([], aug)
  set pivs := res.1
  set rem := res.2
  set pivCols := pivs.map Prod.fst
  set freeCols := (List.range nVars).filter fun j => !(j ∈ pivCols)
  have haug_dot : ∀ (r₀ x : List ℕ), r₀ ∈ rows →
      zmodDot p nVars ((r₀.take nVars).map (· % p)) x =
      ∑ j ∈ Finset.range nVars, (r₀.getD j 0 : ZMod p) * (x.getD j 0 : ZMod p) := by
    intro r₀ x hr₀
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < nVars := Finset.mem_range.1 hj
    have hr_lt : j < r₀.length := hj_lt.trans_le (hunif r₀ hr₀)
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hj_lt,
      List.getElem?_eq_getElem hr_lt, ZMod.natCast_mod]
  let mkVec : ℕ → List ℕ := fun f =>
    (List.range nVars).map fun j =>
      if j = f then 1 % p
      else
        match pivs.find? (fun pr => decide (pr.1 = j)) with
        | none => 0
        | some (_, pr) => (p - pr.getD f 0 % p) % p
  have hmkVec_len : ∀ f, (mkVec f).length = nVars := fun f => by simp [mkVec]
  have hmkVec_get : ∀ f j, j < nVars → (mkVec f).getD j 0 =
      if j = f then 1 % p else
      match pivs.find? (fun pr => decide (pr.1 = j)) with
      | none => 0 | some (_, pr) => (p - pr.getD f 0 % p) % p := fun f j hj => by
    simp [mkVec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  have hfind_piv : ∀ pr ∈ pivs, pivs.find? (fun q => decide (q.1 = pr.1)) = some pr := by
    intro pr hpr
    cases hf : pivs.find? (fun q => decide (q.1 = pr.1)) with
    | none => exact absurd (List.find?_eq_none.1 hf pr hpr) (by simp)
    | some q =>
      have hq_mem : q ∈ pivs := List.mem_of_find?_eq_some hf
      have hq_pred : q.1 = pr.1 := by simpa using List.find?_some hf
      obtain ⟨i1, hi1, hq1⟩ := List.mem_iff_getElem.1 hq_mem
      obtain ⟨i2, hi2, hq2⟩ := List.mem_iff_getElem.1 hpr
      have hi1' : i1 < (pivs.map Prod.fst).length := by simp [hi1]
      have hi2' : i2 < (pivs.map Prod.fst).length := by simp [hi2]
      have hi12 : i1 = i2 :=
        (hinv.piv_nodup.getElem_inj_iff (i := i1) (j := i2) (hi := hi1') (hj := hi2')).1 (by
          rw [List.getElem_map, List.getElem_map, hq1, hq2, hq_pred])
      subst hi12
      exact congrArg some (hq1.symm.trans hq2)
  have hfree_not_piv : ∀ f ∈ freeCols, ∀ pr ∈ pivs, pr.1 ≠ f := by
    intro f hf pr hpr heq
    simp only [freeCols, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hf
    exact hf.2 (heq ▸ List.mem_map_of_mem hpr)
  have hbasis_eq : basis = freeCols.map mkVec := by
    simp only [basis, modPKernelBasisP, Prog.run_bind, Prog.run_pure', modPKernelBasis, hnot, ↓reduceIte]
    rfl
  suffices hgen : ∀ (bs : List (List ℕ)), bs = freeCols.map mkVec →
      (∀ v ∈ bs, v.length = nVars ∧
        ∀ r ∈ rows, (∑ j ∈ Finset.range nVars, (r.getD j 0 : ZMod p) * (v.getD j 0 : ZMod p)) = 0) ∧
      (∀ i₁ i₂ : Fin bs.length, i₁ ≠ i₂ →
        ∃ f : Fin nVars, (bs[i₁].getD f.1 0 : ZMod p) = 1 ∧ (bs[i₂].getD f.1 0 : ZMod p) = 0) ∧
      (∀ w : List ℕ,
        (∀ r ∈ rows, (∑ j ∈ Finset.range nVars, (r.getD j 0 : ZMod p) * (w.getD j 0 : ZMod p)) = 0) →
        ∃ cs : Fin bs.length → ZMod p, ∀ j : Fin nVars,
          (w.getD j.1 0 : ZMod p) = ∑ i : Fin bs.length, cs i * (bs[i].getD j.1 0 : ZMod p)) from
    hgen basis hbasis_eq
  rintro bs rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hv
    have hf_lt : f < nVars := by
      simp only [freeCols, List.mem_filter, List.mem_range] at hf
      exact hf.1
    refine ⟨hmkVec_len f, fun r hr => ?_⟩
    rw [← haug_dot r (mkVec f) hr]
    refine ((hinv.sol_equiv (mkVec f)).2 ⟨?_, ?_⟩) ((r.take nVars).map (· % p)) (List.mem_map_of_mem hr)
    · intro r' hr'
      exact Finset.sum_eq_zero fun j hj => by rw [hinv.rem_zero r' hr' j (Finset.mem_range.1 hj), zero_mul]
    · rintro ⟨pc, pr⟩ hpr
      have hpc_lt : pc < nVars := hinv.piv_lt_col (pc, pr) hpr
      have hne_pcf : pc ≠ f := hfree_not_piv f hf (pc, pr) hpr
      have hsum : zmodDot p nVars pr (mkVec f) =
          (pr.getD pc 0 : ZMod p) * ((mkVec f).getD pc 0 : ZMod p) +
          (pr.getD f 0 : ZMod p) * ((mkVec f).getD f 0 : ZMod p) := by
        unfold zmodDot
        rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 hpc_lt)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hne_pcf.symm, Finset.mem_range.2 hf_lt⟩)]
        have hrest0 : ∑ j ∈ ((Finset.range nVars).erase pc).erase f,
            (pr.getD j 0 : ZMod p) * ((mkVec f).getD j 0 : ZMod p) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hj
          rw [hmkVec_get f j hj.2.2]
          simp only [hj.1, ↓reduceIte]
          cases hfj : pivs.find? (fun q => decide (q.1 = j)) with
          | none => simp
          | some q =>
            have hq_mem : q ∈ pivs := List.mem_of_find?_eq_some hfj
            have hq_pred : q.1 = j := by simpa using List.find?_some hfj
            have hz0 : (pr.getD j 0 : ZMod p) = 0 := by
              simpa [← hq_pred] using hinv.piv_zero_piv (pc, pr) hpr q hq_mem (hq_pred ▸ hj.2.1)
            rw [hz0, zero_mul]
        rw [hrest0, zero_add, add_comm]
      rw [hsum, hinv.piv_diag (pc, pr) hpr, one_mul]
      rw [hmkVec_get f pc hpc_lt]
      simp only [hne_pcf, ↓reduceIte, hfind_piv (pc, pr) hpr]
      rw [hmkVec_get f f hf_lt]
      simp only [↓reduceIte]
      have hmod_le : pr.getD f 0 % p ≤ p := (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
      simp only [ZMod.natCast_mod, Nat.cast_one, mul_one, Nat.cast_sub hmod_le, ZMod.natCast_self, zero_sub]
      ring
  · intro i₁ i₂ hne
    have hlen_fc : (freeCols.map mkVec).length = freeCols.length := List.length_map _
    set f₁ := freeCols[i₁.1]'(hlen_fc ▸ i₁.2)
    set f₂ := freeCols[i₂.1]'(hlen_fc ▸ i₂.2)
    have hf1_mem : f₁ ∈ freeCols := List.getElem_mem _
    have hf1_lt : f₁ < nVars := by
      simp only [freeCols, List.mem_filter, List.mem_range] at hf1_mem
      exact hf1_mem.1
    have hfc_nd : freeCols.Nodup := List.nodup_range.filter _
    have hf12 : f₁ ≠ f₂ := fun heq => hne (Fin.ext (hfc_nd.getElem_inj_iff.1 heq))
    have hf2_not_piv : ∀ q ∈ pivs, q.1 ≠ f₁ := hfree_not_piv f₁ hf1_mem
    refine ⟨⟨f₁, hf1_lt⟩, ?_, ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_map]
      rw [hmkVec_get freeCols[i₁.1] freeCols[i₁.1] hf1_lt]
      simp [ZMod.natCast_mod]
    · simp only [Fin.getElem_fin, List.getElem_map]
      rw [hmkVec_get freeCols[i₂.1] f₁ hf1_lt]
      have hf21 : f₁ ≠ freeCols[i₂.1] := hf12
      simp only [hf21, ↓reduceIte]
      cases hf : pivs.find? (fun q => decide (q.1 = f₁)) with
      | none => simp
      | some q => exact absurd (by simpa using List.find?_some hf) (hf2_not_piv q (List.mem_of_find?_eq_some hf))
  · intro w hw
    have hw_aug : ∀ r ∈ aug, zmodDot p nVars r w = 0 := by
      intro r hr
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      rw [haug_dot r₀ w hr₀]
      exact hw r₀ hr₀
    have hw_pivs := ((hinv.sol_equiv w).1 hw_aug).2
    have hlen_fc : (freeCols.map mkVec).length = freeCols.length := List.length_map _
    refine ⟨fun i => (w.getD (freeCols[i.1]'(hlen_fc ▸ i.2)) 0 : ZMod p), fun j => ?_⟩
    have hfc_nd : freeCols.Nodup := List.nodup_range.filter _
    have hsum_toFinset : ∀ (l : List ℕ) (hnd : l.Nodup) (g : ℕ → ZMod p),
        (∑ i : Fin l.length, g l[i]) = ∑ f ∈ l.toFinset, g f := by
      intro l
      induction l with
      | nil => intro _ g; simp
      | cons a l ih =>
        intro hnd g
        rw [List.nodup_cons] at hnd
        rw [show (∑ i : Fin (a :: l).length, g (a :: l)[i]) =
            ∑ i : Fin (l.length + 1), g (a :: l)[i.1] from rfl]
        rw [Fin.sum_univ_succ, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
        simpa using ih hnd.2 g
    by_cases hj_piv : j.1 ∈ pivCols
    · obtain ⟨pr, hpr, hpc⟩ := List.mem_map.1 hj_piv
      have hdot := hw_pivs pr hpr
      have hj_find : pivs.find? (fun q => decide (q.1 = j.1)) = some pr := hpc ▸ hfind_piv pr hpr
      have hsum_piv : zmodDot p nVars pr.2 w = (w.getD j.1 0 : ZMod p) +
          ∑ f ∈ freeCols.toFinset, (pr.2.getD f 0 : ZMod p) * (w.getD f 0 : ZMod p) := by
        have hunion : Finset.range nVars = pivCols.toFinset ∪ freeCols.toFinset := by
          ext c
          simp only [Finset.mem_union, List.mem_toFinset, freeCols, List.mem_filter, List.mem_range,
            Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · intro hc
            rw [Finset.mem_range] at hc
            by_cases hcp : c ∈ pivCols <;> [exact Or.inl hcp; exact Or.inr ⟨hc, hcp⟩]
          · rintro (hc | ⟨hc, _⟩)
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
              exact Finset.mem_range.2 (hinv.piv_lt_col q hq)
            · exact Finset.mem_range.2 hc
        unfold zmodDot
        rw [hunion, Finset.sum_union (Finset.disjoint_left.2 fun c hc1 hc2 => by
          simp only [List.mem_toFinset, freeCols, List.mem_filter, List.mem_range,
            Bool.not_eq_true', decide_eq_false_iff_not] at hc2
          exact hc2.2 (List.mem_toFinset.1 hc1))]
        have hpiv_sum : ∑ c ∈ pivCols.toFinset, (pr.2.getD c 0 : ZMod p) * (w.getD c 0 : ZMod p) =
            (w.getD j.1 0 : ZMod p) := by
          rw [Finset.sum_eq_single j.1]
          · rw [← hpc, hinv.piv_diag pr hpr, one_mul]
          · intro c hc hne
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
            rw [hinv.piv_zero_piv pr hpr q hq (hpc ▸ hne), zero_mul]
          · intro hnot'; exact absurd (List.mem_toFinset.2 hj_piv) hnot'
        rw [hpiv_sum]
      have hw_j : (w.getD j.1 0 : ZMod p) = - ∑ f ∈ freeCols.toFinset, (pr.2.getD f 0 : ZMod p) * (w.getD f 0 : ZMod p) :=
        eq_neg_of_add_eq_zero_left (hsum_piv ▸ hdot)
      rw [hw_j]
      have hrhs : ∑ i : Fin (freeCols.map mkVec).length,
          (w.getD (freeCols[i.1]'(hlen_fc ▸ i.2)) 0 : ZMod p) * ((freeCols.map mkVec)[i].getD j.1 0 : ZMod p) =
          ∑ f ∈ freeCols.toFinset, (w.getD f 0 : ZMod p) * (-(pr.2.getD f 0 : ZMod p)) := by
        have hsum1 : ∑ i : Fin (freeCols.map mkVec).length,
            (w.getD (freeCols[i.1]'(hlen_fc ▸ i.2)) 0 : ZMod p) * ((freeCols.map mkVec)[i].getD j.1 0 : ZMod p) =
            ∑ i : Fin freeCols.length, (w.getD freeCols[i] 0 : ZMod p) * ((mkVec freeCols[i]).getD j.1 0 : ZMod p) :=
          Fintype.sum_equiv (finCongr hlen_fc) _ _ fun i => by simp
        rw [hsum1]
        have hpt : (∑ i : Fin freeCols.length,
            (w.getD freeCols[i] 0 : ZMod p) * ((mkVec freeCols[i]).getD j.1 0 : ZMod p)) =
            ∑ i : Fin freeCols.length,
              (w.getD freeCols[i] 0 : ZMod p) * (-(pr.2.getD freeCols[i] 0 : ZMod p)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hk_mem : freeCols[i.1] ∈ freeCols := List.getElem_mem _
          have hne_jf' : j.1 ≠ freeCols[i.1] := fun heq => by
            have := heq ▸ hj_piv
            simp only [freeCols, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hk_mem
            exact hk_mem.2 this
          rw [hmkVec_get _ j.1 j.2]
          simp only [Fin.getElem_fin, hne_jf', ↓reduceIte, hj_find]
          have hmod_le : pr.2.getD freeCols[i.1] 0 % p ≤ p :=
            (Nat.mod_lt _ (Fact.out : p.Prime).pos).le
          rw [ZMod.natCast_mod, Nat.cast_sub hmod_le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
        rw [hpt, hsum_toFinset freeCols hfc_nd fun f => (w.getD f 0 : ZMod p) * (-(pr.2.getD f 0 : ZMod p))]
      rw [hrhs, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => by ring
    · have hj_free : j.1 ∈ freeCols := by simp [freeCols, j.2, hj_piv]
      obtain ⟨k, hk, hfk⟩ := List.mem_iff_getElem.1 hj_free
      have hsum1 : ∑ i : Fin (freeCols.map mkVec).length,
          (w.getD (freeCols[i.1]'(hlen_fc ▸ i.2)) 0 : ZMod p) * ((freeCols.map mkVec)[i].getD j.1 0 : ZMod p) =
          ∑ i : Fin freeCols.length, (w.getD freeCols[i] 0 : ZMod p) * ((mkVec freeCols[i]).getD j.1 0 : ZMod p) :=
        Fintype.sum_equiv (finCongr hlen_fc) _ _ fun i => by simp
      rw [hsum1, Finset.sum_eq_single ⟨k, hk⟩]
      · have hfk' : freeCols[(⟨k, hk⟩ : Fin freeCols.length)] = j.1 := hfk
        rw [hfk', hmkVec_get j.1 j.1 j.2]
        simp [ZMod.natCast_mod]
      · intro i _ hne
        have hne_f : j.1 ≠ freeCols[i.1] := fun heq =>
          hne (Fin.ext (hfc_nd.getElem_inj_iff.1 (heq.symm.trans hfk.symm)))
        rw [hmkVec_get freeCols[i] j.1 j.2]
        simp only [Fin.getElem_fin, hne_f, ↓reduceIte]
        cases hf : pivs.find? (fun q => decide (q.1 = j.1)) with
        | none => simp
        | some q =>
          have hq_mem : q ∈ pivs := List.mem_of_find?_eq_some hf
          have hq_pred : q.1 = j.1 := by simpa using List.find?_some hf
          exact absurd (hq_pred ▸ List.mem_map_of_mem hq_mem) hj_piv
      · intro hnot'; exact absurd (Finset.mem_univ _) hnot'

theorem cost_modPKernelBasisP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (p nVars : ℕ) (rows : List (List ℕ)),
      (modPKernelBasisP p nVars rows).cost O ≤
        K * (rows.length + nVars + Nat.size p + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  refine ⟨K₀ * 3 ^ K₀ + 6, fun p nVars rows => ?_⟩
  simp only [modPKernelBasisP, Prog.cost_bind]
  have hpure0 : (pure (modPKernelBasis p nVars rows) : GProg (List (List ℕ))).cost O = 0 := by simp
  rw [hpure0, add_zero]
  set N := rows.length + nVars + Nat.size p + 2
  have hN1 : 1 ≤ N := by omega
  have h1 : (rows.length + 1) * (nVars + 1) ^ 3 * (Nat.size p + 1) + 1 ≤ N ^ 5 := by
    have ha : rows.length + 1 ≤ N := by omega
    have hb : nVars + 1 ≤ N := by omega
    have hc : Nat.size p + 1 ≤ N - 1 := by omega
    have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
    calc (rows.length + 1) * (nVars + 1) ^ 3 * (Nat.size p + 1) + 1
        ≤ N * N ^ 3 * (N - 1) + 1 := by gcongr
      _ = N ^ 4 * (N - 1) + 1 := by ring
      _ ≤ N ^ 4 * (N - 1) + N ^ 4 := Nat.add_le_add_left hN4 _
      _ = N ^ 4 * (N - 1 + 1) := by ring
      _ = N ^ 5 := by rw [Nat.sub_add_cancel hN1]; ring
  have h5 : 5 ≤ K₀ * 3 ^ K₀ + 6 := by omega
  calc (stepsLinP ((rows.length + 1) * (nVars + 1) ^ 3 * (Nat.size p + 1) + 1)).cost O
      ≤ ((rows.length + 1) * (nVars + 1) ^ 3 * (Nat.size p + 1) + 1) * (K₀ * 3 ^ K₀) :=
        (cost_stepsLinP_le O _).trans (Nat.mul_le_mul_left _ hstep)
    _ ≤ N ^ 5 * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ h1
    _ ≤ N ^ (K₀ * 3 ^ K₀ + 6) * (K₀ * 3 ^ K₀ + 6) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hN1 h5) (by omega)
    _ = (K₀ * 3 ^ K₀ + 6) * N ^ (K₀ * 3 ^ K₀ + 6) := by ring

/-! ### `nfPolyEvalAtP`, `interpQPolyP`, `roundNFPolyP` -/

private lemma ratSize_pos (q : ℚ) : 1 ≤ ratSize q := by
  simp only [ratSize, bitLen]
  omega

private lemma length_le_listSize (cs : List ℚ) : cs.length ≤ listSize cs := by
  induction cs with
  | nil => simp [listSize]
  | cons a l ih =>
    have ha := ratSize_pos a
    simp only [List.length_cons, listSize, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma ratSize_mem_le_listSize {q : ℚ} {cs : List ℚ} (hq : q ∈ cs) :
    ratSize q ≤ listSize cs := by
  have := List.le_sum_of_mem (List.mem_map_of_mem hq (f := ratSize))
  simp only [listSize]
  omega

private lemma listSize_pos (cs : List ℚ) : 1 ≤ listSize cs := by
  simp only [listSize]; omega

private lemma length_le_nfPolySize (P : NFPoly) : P.length ≤ P.size := by
  induction P with
  | nil => simp [NFPoly.size]
  | cons a l ih =>
    have ha := listSize_pos a
    simp only [List.length_cons, NFPoly.size, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma listSize_mem_le_nfPolySize {c : List ℚ} {P : NFPoly} (hc : c ∈ P) :
    listSize c ≤ P.size := by
  have := List.le_sum_of_mem (List.mem_map_of_mem hc (f := listSize))
  simp only [NFPoly.size]
  omega

private lemma flatten_length_le_nfPolySize (P : NFPoly) : P.flatten.length ≤ P.size := by
  induction P with
  | nil => simp [NFPoly.size]
  | cons a l ih =>
    have ha := length_le_listSize a
    simp only [List.flatten_cons, List.length_append, NFPoly.size, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem toC_qevalC (cs : List ℚ) (z : ℚ × ℚ) :
    toC (qevalC cs z) = aeval (toC z) (listToPoly cs) := by
  induction cs with
  | nil =>
    simp only [qevalC, listToPoly, toC, map_zero]
    apply Complex.ext <;> simp
  | cons c cs ih =>
    simp only [qevalC, listToPoly, toC_cadd, toC_cmul, ih, map_add, map_mul, aeval_C, aeval_X]
    apply Complex.ext <;> simp [toC]

theorem run_qevalCP {O : GOracle} (hO : Level0Spec O) (cs : List ℚ) (z : ℚ × ℚ) :
    (qevalCP cs z).run O = qevalC cs z := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [qevalCP, Prog.run_bind, ih, run_cmulP hO, run_caddP hO, qevalC]

private lemma cSmall_qevalC {D W : ℕ} {z : ℚ × ℚ} (hz : CSmall D 1 W z) :
    ∀ (cs : List ℚ), (∀ c ∈ cs, CSmall D 1 W (c, 0)) →
      CSmall D (cs.length + 1) ((cs.length + 1) * (W + 2)) (qevalC cs z)
  | [], _ => ⟨small_zero _ _ _, small_zero _ _ _⟩
  | c :: cs, hcs => by
    have ih := cSmall_qevalC hz cs fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hc := hcs c List.mem_cons_self
    have hp := hz.cmul ih
    have hm_le : max (W + (cs.length + 1) * (W + 2) + 1) W + 1 ≤ (cs.length + 2) * (W + 2) := by
      have : (cs.length + 2) * (W + 2) = (cs.length + 1) * (W + 2) + W + 2 := by ring
      have : max (W + (cs.length + 1) * (W + 2) + 1) W ≤ (cs.length + 1) * (W + 2) + W + 1 :=
        max_le (by omega) (by omega)
      omega
    have h1 := hc.mono (Nat.le_add_right 1 (cs.length + 1))
      (le_max_right (W + (cs.length + 1) * (W + 2) + 1) W)
    have h2 := hp.mono le_rfl (le_max_left (W + (cs.length + 1) * (W + 2) + 1) W)
    simpa [qevalC, List.length_cons, Nat.add_assoc] using (h1.cadd h2).mono (by omega) hm_le

private lemma allQ_qevalCP (hO : Level0Spec O) {D W d : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ d)
    {z : ℚ × ℚ} (hz : CSmall D 1 W z) :
    ∀ (cs : List ℚ), (∀ c ∈ cs, CSmall D 1 W (c, 0)) →
      (qevalCP cs z).AllQ O fun q =>
        q.size ≤ 20 * (cs.length + 1) * (W + 2 * d + 8) := by
  intro cs hcs
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    have hc := hcs c List.mem_cons_self
    have ih_q := ih fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have ih_cs := cSmall_qevalC hz cs fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hp_cs := hz.cmul ih_cs
    have hmul_q := allQ_cmulP hO hD hDd hz ih_cs
    simp only [qevalCP, allQ_bind, run_qevalCP hO, run_cmulP hO]
    refine ⟨allQ_mono O (fun q hq => ?_) _ ih_q,
      allQ_mono O (fun q hq => ?_) _ hmul_q,
      allQ_mono O (fun q hq => ?_) _ (allQ_caddP hO hD hDd
        (hc.mono (by omega) (le_max_right (W + (cs.length + 1) * (W + 2) + 1) W))
        (hp_cs.mono le_rfl (le_max_left (W + (cs.length + 1) * (W + 2) + 1) W)))⟩
    · simp only [List.length_cons]
      refine hq.trans ?_
      gcongr; omega
    · simp only [List.length_cons]
      refine hq.trans ?_
      have h1 : W + (cs.length + 1) * (W + 2) + 2 * ((1 + (cs.length + 1)) * d) + 4 ≤
          (cs.length + 2) * (W + 2 * d + 8) := by
        have hW2 : W ≤ W + 2 := Nat.le_add_right W 2
        have hcs1 : W + (cs.length + 1) * (W + 2) ≤ (cs.length + 2) * (W + 2) := by
          calc W + (cs.length + 1) * (W + 2)
              ≤ (W + 2) + (cs.length + 1) * (W + 2) := Nat.add_le_add_right hW2 _
            _ = (cs.length + 2) * (W + 2) := by ring
        have h2d : 2 * ((1 + (cs.length + 1)) * d) = (cs.length + 2) * (2 * d) := by ring
        have h4 : 4 ≤ (cs.length + 2) * 4 := Nat.le_mul_of_pos_left _ (by omega)
        calc W + (cs.length + 1) * (W + 2) + 2 * ((1 + (cs.length + 1)) * d) + 4
            ≤ (cs.length + 2) * (W + 2) + (cs.length + 2) * (2 * d) + (cs.length + 2) * 4 :=
              Nat.add_le_add (Nat.add_le_add hcs1 (le_of_eq h2d)) h4
          _ ≤ (cs.length + 2) * (W + 2 * d + 8) := by
              have hm : W + 2 + 2 * d + 4 ≤ W + 2 * d + 8 := by omega
              calc (cs.length + 2) * (W + 2) + (cs.length + 2) * (2 * d) + (cs.length + 2) * 4
                  = (cs.length + 2) * (W + 2 + 2 * d + 4) := by ring
                _ ≤ (cs.length + 2) * (W + 2 * d + 8) := Nat.mul_le_mul_left _ hm
      calc 2 * (W + (cs.length + 1) * (W + 2) + 2 * ((1 + (cs.length + 1)) * d) + 4)
          ≤ 2 * ((cs.length + 2) * (W + 2 * d + 8)) := Nat.mul_le_mul_left 2 h1
        _ ≤ 20 * (cs.length + 1 + 1) * (W + 2 * d + 8) := by
            have hle : 2 * (cs.length + 2) ≤ 20 * (cs.length + 1 + 1) := by omega
            calc 2 * ((cs.length + 2) * (W + 2 * d + 8))
                = (2 * (cs.length + 2)) * (W + 2 * d + 8) := by ring
              _ ≤ (20 * (cs.length + 1 + 1)) * (W + 2 * d + 8) := Nat.mul_le_mul_right _ hle
              _ = 20 * (cs.length + 1 + 1) * (W + 2 * d + 8) := by ring
    · simp only [List.length_cons]
      rw [max_eq_left (by omega)] at hq
      refine hq.trans ?_
      have h1 : W + (cs.length + 1) * (W + 2) + 1 ≤ (cs.length + 2) * (W + 2) := by
        calc W + (cs.length + 1) * (W + 2) + 1
            ≤ (W + 2) + (cs.length + 1) * (W + 2) := by omega
          _ = (cs.length + 2) * (W + 2) := by ring
      have h2d : 2 * ((1 + (cs.length + 1)) * d) ≤ 4 * (cs.length + 2) * d := by
        calc 2 * ((1 + (cs.length + 1)) * d)
            = 2 * (cs.length + 2) * d := by ring
          _ ≤ 4 * (cs.length + 2) * d := by gcongr; omega
      have h4 : 4 ≤ 4 * (cs.length + 2) := by omega
      calc 2 * (W + (cs.length + 1) * (W + 2) + 1 + 2 * ((1 + (cs.length + 1)) * d) + 4)
          ≤ 2 * ((cs.length + 2) * (W + 2) + 4 * (cs.length + 2) * d + 4 * (cs.length + 2)) :=
            Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add h1 h2d) h4)
        _ = 2 * ((cs.length + 2) * (W + 4 * d + 6)) := by ring
        _ ≤ 2 * ((cs.length + 2) * (2 * (W + 2 * d + 8))) := by
            gcongr; omega
        _ ≤ 20 * (cs.length + 1 + 1) * (W + 2 * d + 8) := by
            calc 2 * ((cs.length + 2) * (2 * (W + 2 * d + 8)))
                = (4 * (cs.length + 2)) * (W + 2 * d + 8) := by ring
              _ ≤ (20 * (cs.length + 1 + 1)) * (W + 2 * d + 8) := by gcongr; omega
              _ = 20 * (cs.length + 1 + 1) * (W + 2 * d + 8) := by ring

theorem cost_qevalCP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (cs : List ℚ) (z : ℚ × ℚ),
      (qevalCP cs z).cost O ≤ K * (listSize cs + approxSize z + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hq_gen : ∀ (l : List ℚ) (z : ℚ × ℚ), (qevalCP l z).queries O = 8 * l.length := by
    intro l z
    induction l with
    | nil => simp [qevalCP]
    | cons c l ih =>
      rw [qevalCP]
      simp only [Prog.queries_bind, queries_cmulP, queries_caddP, List.length_cons]
      rw [ih]
      omega
  refine ⟨8 * K₀ * 200 ^ K₀ + 2 * K₀ + 8, fun cs z => ?_⟩
  set W := listSize cs + approxSize z + 2
  set ls : List (ℚ × ℚ) := z :: cs.map fun c => (c, 0)
  have hls_sz : ∀ w ∈ ls, approxSize w ≤ W := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · omega
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
      have hc_sz : ratSize c ≤ listSize cs := ratSize_mem_le_listSize hc
      have h0 : ratSize 0 = 3 := by decide
      have hz_ge : 2 ≤ approxSize z := by simp only [approxSize, ratSize, bitLen]; omega
      simp only [approxSize]
      rw [h0]
      omega
  have hD_pos : 0 < listDen ls := listDen_pos ls
  have hD_le : listDen ls ≤ 2 ^ (2 * ls.length * W) := listDen_le ls hls_sz
  have hz_cs : CSmall (listDen ls) 1 W z := cSmall_of_mem_listDen ls hls_sz List.mem_cons_self
  have hcs_cs : ∀ c ∈ cs, CSmall (listDen ls) 1 W (c, 0) := fun c hc =>
    cSmall_of_mem_listDen ls hls_sz (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
  have hallQ := allQ_qevalCP hO hD_pos hD_le hz_cs cs hcs_cs
  have hq : (qevalCP cs z).queries O = 8 * cs.length := hq_gen cs z
  have hcs_len : cs.length ≤ listSize cs := length_le_listSize cs
  have hls_len : ls.length ≤ W := by simp [ls]; omega
  have hcost := (cost_le_of_allQ_size O hK₀ _ hallQ).trans (Nat.mul_le_mul_right _ (by rw [hq]))
  have hbound : 20 * (cs.length + 1) * (W + 2 * (2 * ls.length * W) + 8) + 2 ≤ 200 * W ^ 3 := by
    have hcs_w : cs.length + 1 ≤ W := by omega
    have hW1 : 1 ≤ W := by omega
    have hW2 : 2 ≤ W := by omega
    have hsq1 : W + 8 ≤ 5 * W ^ 2 := by nlinarith
    have hsq2 : 4 * ls.length * W ≤ 4 * W ^ 2 := by nlinarith
    have hsum_w : W + 2 * (2 * ls.length * W) + 8 ≤ 9 * W ^ 2 := by
      calc W + 2 * (2 * ls.length * W) + 8
          = (W + 8) + 4 * ls.length * W := by ring
        _ ≤ 5 * W ^ 2 + 4 * W ^ 2 := Nat.add_le_add hsq1 hsq2
        _ = 9 * W ^ 2 := by ring
    have hcube1 : 20 * (cs.length + 1) * (W + 2 * (2 * ls.length * W) + 8) ≤ 180 * W ^ 3 := by
      calc 20 * (cs.length + 1) * (W + 2 * (2 * ls.length * W) + 8)
          ≤ 20 * W * (9 * W ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 20 hcs_w) hsum_w
        _ = 180 * W ^ 3 := by ring
    have h1cube : 1 ≤ W ^ 3 := Nat.one_le_pow 3 W hW1
    omega
  have hW1 : 1 ≤ W := by omega
  set K := 8 * K₀ * 200 ^ K₀ + 2 * K₀ + 8
  have hk_exp : 3 * K₀ + 1 ≤ K := by
    have : 1 ≤ 200 ^ K₀ := Nat.one_le_pow _ _ (by omega)
    dsimp only [K]
    nlinarith
  have hk_coef : 8 * K₀ * 200 ^ K₀ ≤ K := by omega
  calc (qevalCP cs z).cost O
      ≤ 8 * cs.length * (K₀ * (20 * (cs.length + 1) * (W + 2 * (2 * ls.length * W) + 8) + 2) ^ K₀) := hcost
    _ ≤ 8 * cs.length * (K₀ * (200 * W ^ 3) ^ K₀) := by gcongr
    _ ≤ 8 * W * (K₀ * (200 ^ K₀ * (W ^ 3) ^ K₀)) := by
        rw [mul_pow]; gcongr; omega
    _ = 8 * K₀ * 200 ^ K₀ * W ^ (3 * K₀ + 1) := by rw [← pow_mul]; ring
    _ ≤ K * W ^ K := Nat.mul_le_mul hk_coef (Nat.pow_le_pow_right hW1 hk_exp)

private lemma cSmall_foldr_eval {D W : ℕ} {z : ℚ × ℚ} (hz : CSmall D 1 W z) :
    ∀ (cs : List (ℚ × ℚ)), (∀ c ∈ cs, CSmall D 1 W c) →
      CSmall D (cs.length + 1) ((cs.length + 1) * (W + 2))
        (cs.foldr (fun c acc => cadd c (cmul z acc)) (0, 0))
  | [], _ => ⟨small_zero _ _ _, small_zero _ _ _⟩
  | c :: cs, hcs => by
    have ih := cSmall_foldr_eval hz cs fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hc := hcs c List.mem_cons_self
    have hp := hz.cmul ih
    have hm_le : max (W + (cs.length + 1) * (W + 2) + 1) W + 1 ≤ (cs.length + 2) * (W + 2) := by
      have : (cs.length + 2) * (W + 2) = (cs.length + 1) * (W + 2) + W + 2 := by ring
      have : max (W + (cs.length + 1) * (W + 2) + 1) W ≤ (cs.length + 1) * (W + 2) + W + 1 :=
        max_le (by omega) (by omega)
      omega
    have h1 := hc.mono (Nat.le_add_right 1 (cs.length + 1))
      (le_max_right (W + (cs.length + 1) * (W + 2) + 1) W)
    have h2 := hp.mono le_rfl (le_max_left (W + (cs.length + 1) * (W + 2) + 1) W)
    simpa [List.foldr_cons, List.length_cons, Nat.add_assoc] using (h1.cadd h2).mono (by omega) hm_le

private lemma run_foldr_eval (hO : Level0Spec O) (z : ℚ × ℚ) (cs : List (ℚ × ℚ)) :
    (cs.foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).run O =
      cs.foldr (fun c acc => cadd c (cmul z acc)) (0, 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldrM_cons, Prog.run_bind, ih, run_cmulP hO, run_caddP hO, List.foldr_cons]

theorem nfPolyEvalAtP_spec {O : GOracle} (hO : Level0Spec O) (K_nf : NFData) (P : NFPoly)
    (z : ℚ × ℚ) (prec : ℕ) :
    let θ := (approxNFGenP K_nf prec).run O
    toC ((nfPolyEvalAtP K_nf P z prec).run O) =
      ((P.map fun c => aeval (toC θ) (listToPoly c)).foldr (fun c acc => c + toC z * acc) 0) := by
  intro θ
  simp only [nfPolyEvalAtP, Prog.run_bind]
  have hcoeffs : (P.mapM fun c => qevalCP c θ).run O = P.map fun c => qevalC c θ := by
    rw [Prog.run_mapM]
    congr 1; funext c; exact run_qevalCP hO c θ
  rw [hcoeffs, run_foldr_eval hO z]
  have hfold : ∀ (l : List (List ℚ)),
      toC ((l.map fun c => qevalC c θ).foldr (fun c acc => cadd c (cmul z acc)) (0, 0)) =
      (l.map fun c => aeval (toC θ) (listToPoly c)).foldr (fun c acc => c + toC z * acc) 0 := by
    intro l
    induction l with
    | nil => simp [toC]; apply Complex.ext <;> simp
    | cons c l ih =>
      simp only [List.map_cons, List.foldr_cons, toC_cadd, toC_cmul, ih, toC_qevalC]
  exact hfold P

theorem cost_nfPolyEvalAtP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (K_nf : NFData) (P : NFPoly) (z : ℚ × ℚ) (prec : ℕ),
      (nfPolyEvalAtP K_nf P z prec).cost O ≤
        K * (K_nf.size + P.size + approxSize z + prec + 2) ^ K := by
  obtain ⟨Ka, hKa⟩ := approxNFGen_size_cost hO hA
  obtain ⟨Kq, hKq⟩ := cost_qevalCP hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  set C := max (max Ka Kq) K₀ + 2
  refine ⟨10 * C * (200 * (C + 2)) ^ C + C ^ 2 + 12 * C + 12, fun K_nf P z prec => ?_⟩
  set X := K_nf.size + P.size + approxSize z + prec + 2
  have hX1 : 1 ≤ X := by omega
  simp only [nfPolyEvalAtP, Prog.cost_bind]
  set θ := (approxNFGenP K_nf prec).run O
  have hθ := hKa K_nf prec
  have hθ_sz : approxSize θ ≤ C * X ^ C := by
    have hpow : (K_nf.size + prec + 2) ^ Ka ≤ X ^ C :=
      (Nat.pow_le_pow_left (by omega) Ka).trans (Nat.pow_le_pow_right hX1 (by omega))
    have hKaC : Ka ≤ C := (le_max_left Ka Kq).trans ((le_max_left _ K₀).trans (by omega))
    exact hθ.1.trans (Nat.mul_le_mul hKaC hpow)
  have h1 : (approxNFGenP K_nf prec).cost O ≤ C * X ^ C := by
    have hpow : (K_nf.size + prec + 2) ^ Ka ≤ X ^ C :=
      (Nat.pow_le_pow_left (by omega) Ka).trans (Nat.pow_le_pow_right hX1 (by omega))
    have hKaC : Ka ≤ C := (le_max_left Ka Kq).trans ((le_max_left _ K₀).trans (by omega))
    exact hθ.2.trans (Nat.mul_le_mul hKaC hpow)
  have hP_len : P.length ≤ P.size := length_le_nfPolySize P
  have hP_mem : ∀ c ∈ P, listSize c ≤ P.size := fun _ hc => listSize_mem_le_nfPolySize hc
  have h2 : (P.mapM fun c => qevalCP c θ).cost O ≤ P.length * (C * (P.size + C * X ^ C + 2) ^ C) := by
    refine (cost_mapM_le O (fun c => qevalCP c θ) P fun c hc => ?_).trans (le_rfl)
    refine (hKq c θ).trans ?_
    have hKqC : Kq ≤ C := (le_max_right Ka Kq).trans ((le_max_left _ K₀).trans (by omega))
    have hcsz := hP_mem c hc
    have hpow := (Nat.pow_le_pow_left (by omega : listSize c + approxSize θ + 2 ≤ P.size + C * X ^ C + 2) Kq).trans
      (Nat.pow_le_pow_right (by omega) hKqC)
    exact Nat.mul_le_mul hKqC hpow
  set ls : List (ℚ × ℚ) := z :: θ :: P.flatten.map fun q => (q, 0)
  set Wls := C * X ^ C + P.size + approxSize z + 2
  have hls_sz : ∀ w ∈ ls, approxSize w ≤ Wls := fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · omega
    · rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
        have hq_sz : ratSize q ≤ P.size := by
          rw [List.mem_flatten] at hq
          obtain ⟨c, hc, hqc⟩ := hq
          have hcs := hP_mem c hc
          have hqc' : ratSize q ≤ listSize c := ratSize_mem_le_listSize hqc
          omega
        have h0 : ratSize 0 = 3 := by decide
        have hz_ge : 2 ≤ approxSize z := by simp only [approxSize, ratSize, bitLen]; omega
        simp only [approxSize]
        rw [h0]
        omega
  have hD_pos : 0 < listDen ls := listDen_pos ls
  have hD_le : listDen ls ≤ 2 ^ (2 * ls.length * Wls) := listDen_le ls hls_sz
  have hz_cs : CSmall (listDen ls) 1 Wls z := cSmall_of_mem_listDen ls hls_sz List.mem_cons_self
  have hθ_cs : CSmall (listDen ls) 1 Wls θ :=
    cSmall_of_mem_listDen ls hls_sz (List.mem_cons_of_mem _ List.mem_cons_self)
  have hq_cs : ∀ c ∈ P, ∀ q ∈ c, CSmall (listDen ls) 1 Wls (q, 0) := fun c hc q hq =>
    cSmall_of_mem_listDen ls hls_sz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_flatten.2 ⟨c, hc, hq⟩))))
  have hcoeffs_run : (P.mapM fun c => qevalCP c θ).run O = P.map fun c => qevalC c θ := by
    rw [Prog.run_mapM]; congr 1; funext c; exact run_qevalCP hO c θ
  rw [hcoeffs_run]
  set coeffs := P.map fun c => qevalC c θ
  have hcs_coeff : ∀ c ∈ coeffs, CSmall (listDen ls) (P.size + 1) ((P.size + 1) * (Wls + 2)) c := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    have hps := hP_mem p hp
    have hplen : p.length ≤ P.size := (length_le_listSize p).trans hps
    exact (cSmall_qevalC hθ_cs p (hq_cs p hp)).mono (by omega) (Nat.mul_le_mul_right _ (by omega))
  set Wc := (P.size + 1) * (Wls + 2)
  have hWls_le : Wls ≤ Wc :=
    (Nat.le_add_right Wls 2).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hz_wc : CSmall (listDen ls) 1 Wc z := hz_cs.mono le_rfl hWls_le
  have hfold_cs : ∀ (l : List (ℚ × ℚ)), (∀ c ∈ l, CSmall (listDen ls) (P.size + 1) Wc c) →
      CSmall (listDen ls) (l.length * (P.size + 2) + 1) (l.length * (Wc + 2) + 1)
        (l.foldr (fun c acc => cadd c (cmul z acc)) (0, 0)) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨small_zero _ _ _, small_zero _ _ _⟩
    | cons a l ih =>
      intro hl
      have ihl := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have ha := hl a List.mem_cons_self
      have hp := hz_wc.cmul ihl
      have hlen1 : (a :: l).length = l.length + 1 := rfl
      let r := max (P.size + 1) (1 + (l.length * (P.size + 2) + 1))
      let w := Wc + (l.length * (Wc + 2) + 1) + 1
      have h1 : CSmall (listDen ls) r w a := ha.mono (le_max_left _ _) (by omega : Wc ≤ w)
      have h2 : CSmall (listDen ls) r w
          (cmul z (l.foldr (fun c acc => cadd c (cmul z acc)) (0, 0))) :=
        hp.mono (le_max_right _ _) le_rfl
      have hr_le : r ≤ (a :: l).length * (P.size + 2) + 1 := by
        have hlen_pos : 1 ≤ l.length + 1 := by omega
        have hP : P.size + 2 ≤ (l.length + 1) * (P.size + 2) := by
          calc P.size + 2 = 1 * (P.size + 2) := (one_mul _).symm
            _ ≤ (l.length + 1) * (P.size + 2) := Nat.mul_le_mul_right _ hlen_pos
        dsimp only [r]
        rw [hlen1, Nat.succ_mul]
        omega
      have hm_le : w + 1 ≤ (a :: l).length * (Wc + 2) + 1 := by
        have hlen_pos : 1 ≤ l.length + 1 := by omega
        have hW : Wc + 2 ≤ (l.length + 1) * (Wc + 2) := by
          calc Wc + 2 = 1 * (Wc + 2) := (one_mul _).symm
            _ ≤ (l.length + 1) * (Wc + 2) := Nat.mul_le_mul_right _ hlen_pos
        dsimp only [w]
        rw [hlen1, Nat.succ_mul]
        omega
      simpa only [List.foldr_cons] using (h1.cadd h2).mono hr_le hm_le
  have hfold_allQ : ∀ (l : List (ℚ × ℚ)), (∀ c ∈ l, CSmall (listDen ls) (P.size + 1) Wc c) →
      (l.foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).AllQ O fun q =>
        q.size ≤ 20 * (l.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a l ih =>
      intro hl
      have ihl_q := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have ihl_cs := hfold_cs l fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have ha := hl a List.mem_cons_self
      have hp_cs := hz_wc.cmul ihl_cs
      have ha_rank : P.size + 1 ≤ (l.length + 1) * (P.size + 2) + 1 := by
        have h1pos : 1 ≤ l.length + 1 := by omega
        calc P.size + 1 ≤ 1 * (P.size + 2) := by rw [one_mul]; omega
          _ ≤ (l.length + 1) * (P.size + 2) := Nat.mul_le_mul_right _ h1pos
          _ ≤ (l.length + 1) * (P.size + 2) + 1 := Nat.le_add_right _ _
      have hp_rank : 1 + (l.length * (P.size + 2) + 1) ≤ (l.length + 1) * (P.size + 2) + 1 := by
        rw [Nat.succ_mul]; omega
      simp only [List.foldrM_cons, allQ_bind, run_foldr_eval hO, run_cmulP hO]
      refine ⟨allQ_mono O (fun q hq => ?_) _ ihl_q,
        allQ_mono O (fun q hq => ?_) _ (allQ_cmulP hO hD_pos hD_le hz_wc ihl_cs),
        allQ_mono O (fun q hq => ?_) _ (allQ_caddP hO hD_pos hD_le
          (ha.mono ha_rank (le_max_right _ _))
          (hp_cs.mono hp_rank (le_max_left _ _)))⟩
      · simp only [List.length_cons]
        refine hq.trans ?_
        gcongr; omega
      · simp only [List.length_cons]
        have hlen_l1 : 1 + (l.length * (P.size + 2) + 1) ≤ (l.length + 1) * (P.size + 2) := by
          rw [Nat.succ_mul]; omega
        have h1_w : Wc + (l.length * (Wc + 2) + 1) + 1 ≤ (l.length + 2) * (Wc + 2) := by
          rw [show l.length + 2 = 2 + l.length from by omega, Nat.add_mul]; omega
        have hP2 : 1 ≤ P.size + 2 := by omega
        have hl1 : 1 ≤ l.length + 2 := by omega
        calc q.size
            ≤ 2 * (Wc + (l.length * (Wc + 2) + 1) + 2 * ((1 + (l.length * (P.size + 2) + 1)) * (2 * ls.length * Wls)) + 4) := hq
          _ ≤ 2 * ((l.length + 2) * (Wc + 2) + 2 * (((l.length + 1) * (P.size + 2)) * (2 * ls.length * Wls)) + 4) := by
              gcongr; omega
          _ ≤ 2 * ((l.length + 2) * (P.size + 2) * Wc + (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) +
                (l.length + 2) * (P.size + 2) * 8) := by
              have hA : (l.length + 2) * (Wc + 2) ≤ (l.length + 2) * (P.size + 2) * Wc + 2 * (l.length + 2) := by
                calc (l.length + 2) * (Wc + 2) = (l.length + 2) * 1 * Wc + 2 * (l.length + 2) := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * Wc + 2 * (l.length + 2) := by gcongr
              have hB : 2 * (((l.length + 1) * (P.size + 2)) * (2 * ls.length * Wls)) ≤
                  (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) := by
                calc 2 * (((l.length + 1) * (P.size + 2)) * (2 * ls.length * Wls))
                    = (l.length + 1) * (P.size + 2) * (2 * (2 * ls.length * Wls)) := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) := by gcongr; omega
              have hC : 2 * (l.length + 2) + 4 ≤ (l.length + 2) * (P.size + 2) * 8 := by
                calc 2 * (l.length + 2) + 4 ≤ 2 * (l.length + 2) + 4 * (l.length + 2) := by gcongr; omega
                  _ = (l.length + 2) * 1 * 6 := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * 8 := by gcongr; omega
              omega
          _ ≤ 20 * (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by
              have hfact : (l.length + 2) * (P.size + 2) * Wc +
                  (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) +
                  (l.length + 2) * (P.size + 2) * 8 =
                  (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by ring
              rw [hfact]
              calc 2 * ((l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8))
                  ≤ 20 * ((l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8)) :=
                    Nat.mul_le_mul_right _ (by omega)
                _ = 20 * (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by ring
      · rw [max_eq_left (by omega)] at hq
        simp only [List.length_cons]
        have hlen_l1 : (l.length + 1) * (P.size + 2) + 1 ≤ (l.length + 2) * (P.size + 2) := by
          have h1' : (l.length + 1) * (P.size + 2) + 1 ≤ (l.length + 1) * (P.size + 2) + (P.size + 2) := by omega
          calc (l.length + 1) * (P.size + 2) + 1
              ≤ (l.length + 1) * (P.size + 2) + (P.size + 2) := h1'
            _ = (l.length + 2) * (P.size + 2) := by ring
        have h1_w : Wc + (l.length * (Wc + 2) + 1) + 1 ≤ (l.length + 2) * (Wc + 2) := by
          rw [show l.length + 2 = 2 + l.length from by omega, Nat.add_mul]; omega
        have hP2 : 1 ≤ P.size + 2 := by omega
        calc q.size
            ≤ 2 * (Wc + (l.length * (Wc + 2) + 1) + 1 + 2 * (((l.length + 1) * (P.size + 2) + 1) * (2 * ls.length * Wls)) + 4) := hq
          _ ≤ 2 * ((l.length + 2) * (Wc + 2) + 2 * (((l.length + 2) * (P.size + 2)) * (2 * ls.length * Wls)) + 4) := by
              gcongr
          _ ≤ 2 * ((l.length + 2) * (P.size + 2) * Wc + (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) +
                (l.length + 2) * (P.size + 2) * 8) := by
              have hA : (l.length + 2) * (Wc + 2) ≤ (l.length + 2) * (P.size + 2) * Wc + 2 * (l.length + 2) := by
                calc (l.length + 2) * (Wc + 2) = (l.length + 2) * 1 * Wc + 2 * (l.length + 2) := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * Wc + 2 * (l.length + 2) := by gcongr
              have hB : 2 * (((l.length + 2) * (P.size + 2)) * (2 * ls.length * Wls)) =
                  (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) := by ring
              have hC : 2 * (l.length + 2) + 4 ≤ (l.length + 2) * (P.size + 2) * 8 := by
                calc 2 * (l.length + 2) + 4 ≤ 2 * (l.length + 2) + 4 * (l.length + 2) := by gcongr; omega
                  _ = (l.length + 2) * 1 * 6 := by ring
                  _ ≤ (l.length + 2) * (P.size + 2) * 8 := by gcongr; omega
              omega
          _ ≤ 20 * (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by
              have hfact : (l.length + 2) * (P.size + 2) * Wc +
                  (l.length + 2) * (P.size + 2) * (2 * (2 * ls.length * Wls)) +
                  (l.length + 2) * (P.size + 2) * 8 =
                  (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by ring
              rw [hfact]
              calc 2 * ((l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8))
                  ≤ 20 * ((l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8)) :=
                    Nat.mul_le_mul_right _ (by omega)
                _ = 20 * (l.length + 1 + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) := by ring
  have hfold_q : ∀ (l : List (ℚ × ℚ)),
      (l.foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).queries O = 8 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.foldrM_cons, ih, queries_cmulP, queries_caddP]; omega
  have h3_allQ := hfold_allQ coeffs hcs_coeff
  have hls_len : ls.length ≤ P.size + 2 := by
    have hflat_len : P.flatten.length ≤ P.size := flatten_length_le_nfPolySize P
    have hls_eq : ls.length = P.flatten.length + 2 := by
      simp only [ls, List.length_cons, List.length_map]
    omega
  have hcoeffs_len : coeffs.length = P.length := List.length_map _
  have h3 := (cost_le_of_allQ_size O hK₀ _ h3_allQ).trans
    (Nat.mul_le_mul_right _ (by rw [hfold_q, hcoeffs_len]))
  have hWls_X : Wls ≤ (C + 2) * X ^ C := by
    have hpx : P.size + approxSize z + 2 ≤ X := by omega
    have hxx : X ≤ X ^ C := Nat.le_self_pow (by omega) X
    calc Wls = C * X ^ C + (P.size + approxSize z + 2) := by dsimp only [Wls]; ring
      _ ≤ C * X ^ C + X := Nat.add_le_add_left hpx _
      _ ≤ C * X ^ C + X ^ C := Nat.add_le_add_left hxx _
      _ = (C + 1) * X ^ C := by ring
      _ ≤ (C + 2) * X ^ C := by gcongr; omega
  have hWc_X : Wc ≤ 2 * (C + 2) * X ^ (C + 1) := by
    have h1' : P.size + 1 ≤ X := by omega
    have h2' : Wls + 2 ≤ 2 * (C + 2) * X ^ C := by
      have h1x : 1 ≤ X ^ C := Nat.one_le_pow _ _ hX1
      have h2le : 2 ≤ (C + 2) * X ^ C := by
        calc 2 ≤ 2 * 1 := by omega
          _ ≤ (C + 2) * X ^ C := by gcongr; omega
      calc Wls + 2 ≤ (C + 2) * X ^ C + (C + 2) * X ^ C := Nat.add_le_add hWls_X h2le
        _ = 2 * (C + 2) * X ^ C := by ring
    calc Wc = (P.size + 1) * (Wls + 2) := rfl
      _ ≤ X * (2 * (C + 2) * X ^ C) := Nat.mul_le_mul h1' h2'
      _ = 2 * (C + 2) * X ^ (C + 1) := by ring
  have hsz_fold : 20 * (coeffs.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) + 2 ≤
      200 * (C + 2) * X ^ (C + 3) := by
    have ha : coeffs.length + 1 ≤ X := by rw [hcoeffs_len]; omega
    have hb : P.size + 2 ≤ X := by omega
    have hc : ls.length ≤ X := by omega
    have hd : 1 ≤ X ^ (C + 1) := Nat.one_le_pow _ _ hX1
    have he : 4 * ls.length * Wls ≤ 4 * (C + 2) * X ^ (C + 1) := by
      calc 4 * ls.length * Wls ≤ 4 * X * ((C + 2) * X ^ C) := by gcongr
        _ = 4 * (C + 2) * X ^ (C + 1) := by ring
    have hf : Wc + 2 * (2 * ls.length * Wls) + 8 ≤ 9 * (C + 2) * X ^ (C + 1) := by
      have h8 : 8 ≤ 3 * (C + 2) * X ^ (C + 1) := by
        calc 8 ≤ 3 * 4 * 1 := by omega
          _ ≤ 3 * (C + 2) * X ^ (C + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) hd
      calc Wc + 2 * (2 * ls.length * Wls) + 8
          = Wc + 4 * ls.length * Wls + 8 := by ring
        _ ≤ 2 * (C + 2) * X ^ (C + 1) + 4 * (C + 2) * X ^ (C + 1) + 3 * (C + 2) * X ^ (C + 1) :=
            Nat.add_le_add (Nat.add_le_add hWc_X he) h8
        _ = 9 * (C + 2) * X ^ (C + 1) := by ring
    have h2le : 2 ≤ 20 * (C + 2) * X ^ (C + 3) := by
      have h2C : 2 ≤ C + 2 := by omega
      have h1x : 1 ≤ X ^ (C + 3) := Nat.one_le_pow _ _ hX1
      calc 2 ≤ 20 * 2 * 1 := by omega
        _ ≤ 20 * (C + 2) * X ^ (C + 3) := by gcongr
    calc 20 * (coeffs.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) + 2
        ≤ 20 * X * X * (9 * (C + 2) * X ^ (C + 1)) + 2 := by gcongr
      _ = 180 * (C + 2) * X ^ (C + 3) + 2 := by ring
      _ ≤ 180 * (C + 2) * X ^ (C + 3) + 20 * (C + 2) * X ^ (C + 3) := Nat.add_le_add_left h2le _
      _ = 200 * (C + 2) * X ^ (C + 3) := by ring
  have hK₀C : K₀ ≤ C := by dsimp only [C]; omega
  have h2_fin : (P.mapM fun c => qevalCP c θ).cost O ≤
      C * (2 * C) ^ C * X ^ (C ^ 2 + 1) := by
    refine h2.trans ?_
    have hP_X : P.length ≤ X := by omega
    have hpow_base : P.size + C * X ^ C + 2 ≤ 2 * C * X ^ C := by
      have hps2 : P.size + 2 ≤ X := by omega
      have hxx : X ≤ X ^ C := Nat.le_self_pow (by omega) X
      have hc1 : 1 ≤ C := by omega
      have hxc : X ^ C ≤ C * X ^ C := Nat.le_mul_of_pos_left _ hc1
      have hsum : P.size + C * X ^ C + 2 ≤ C * X ^ C + C * X ^ C := by
        calc P.size + C * X ^ C + 2 = (P.size + 2) + C * X ^ C := by ring
          _ ≤ X + C * X ^ C := Nat.add_le_add_right hps2 _
          _ ≤ C * X ^ C + C * X ^ C := Nat.add_le_add_right (hxx.trans hxc) _
      generalize hXC : X ^ C = XC at hsum ⊢
      calc P.size + C * XC + 2 ≤ C * XC + C * XC := hsum
        _ = 2 * C * XC := by ring
    have hexp : C * C + 1 = C ^ 2 + 1 := by ring
    have hmul1 : P.length * (C * (P.size + C * X ^ C + 2) ^ C) ≤ X * (C * (2 * C * X ^ C) ^ C) := by
      gcongr
    refine hmul1.trans_eq ?_
    rw [mul_pow, ← pow_mul]
    have hsucc : X * (C * ((2 * C) ^ C * X ^ (C * C))) = C * (2 * C) ^ C * (X * X ^ (C * C)) := by
      generalize (2 * C) ^ C = CC
      generalize X ^ (C * C) = XCC
      ring
    rw [hsucc, ← pow_succ', hexp]
  have h3_fin : ((P.map fun c => qevalC c θ).foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).cost O ≤
      8 * C * (200 * (C + 2)) ^ C * X ^ (C ^ 2 + 3 * C + 1) := by
    refine h3.trans ?_
    have hP_X : P.length ≤ X := by omega
    have h1x : 1 ≤ (200 * (C + 2) * X ^ (C + 3)) := Nat.mul_pos (by omega) (Nat.pow_pos hX1)
    have hpow_K : (20 * (coeffs.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) + 2) ^ K₀ ≤
        (200 * (C + 2) * X ^ (C + 3)) ^ C :=
      (Nat.pow_le_pow_left hsz_fold K₀).trans (Nat.pow_le_pow_right h1x hK₀C)
    have hexp : (C + 3) * C + 1 = C ^ 2 + 3 * C + 1 := by ring
    have hmul1 : 8 * P.length * (K₀ * (20 * (coeffs.length + 1) * (P.size + 2) * (Wc + 2 * (2 * ls.length * Wls) + 8) + 2) ^ K₀) ≤
        8 * X * (C * (200 * (C + 2) * X ^ (C + 3)) ^ C) := by
      gcongr
    refine hmul1.trans_eq ?_
    rw [mul_pow, ← pow_mul]
    have hsucc : 8 * X * (C * ((200 * (C + 2)) ^ C * X ^ ((C + 3) * C))) =
        8 * C * (200 * (C + 2)) ^ C * (X * X ^ ((C + 3) * C)) := by
      generalize (200 * (C + 2)) ^ C = BC
      generalize X ^ ((C + 3) * C) = XCC
      ring
    rw [hsucc, ← pow_succ', hexp]
  set K := 10 * C * (200 * (C + 2)) ^ C + C ^ 2 + 12 * C + 12
  have h2C_le : 2 * C ≤ 200 * (C + 2) := by omega
  have h2C_pow : (2 * C) ^ C ≤ (200 * (C + 2)) ^ C := Nat.pow_le_pow_left h2C_le C
  have he1 : C ≤ C ^ 2 + 3 * C + 1 := by omega
  have he2 : C ^ 2 + 1 ≤ C ^ 2 + 3 * C + 1 := by omega
  have he3 : C ^ 2 + 3 * C + 1 ≤ K := by
    dsimp only [K]
    omega
  have hp1 : X ^ C ≤ X ^ K := Nat.pow_le_pow_right hX1 (he1.trans he3)
  have hp2 : X ^ (C ^ 2 + 1) ≤ X ^ K := Nat.pow_le_pow_right hX1 (he2.trans he3)
  have hp3 : X ^ (C ^ 2 + 3 * C + 1) ≤ X ^ K := Nat.pow_le_pow_right hX1 he3
  have h123 : (approxNFGenP K_nf prec).cost O + ((P.mapM fun c => qevalCP c θ).cost O +
      ((P.map fun c => qevalC c θ).foldrM (fun c acc => do let p ← cmulP z acc; caddP c p) (0, 0)).cost O) ≤
      C * X ^ C + (C * (2 * C) ^ C * X ^ (C ^ 2 + 1) +
        8 * C * (200 * (C + 2)) ^ C * X ^ (C ^ 2 + 3 * C + 1)) :=
    Nat.add_le_add h1 (Nat.add_le_add h2_fin h3_fin)
  have h910 : 9 * C * (200 * (C + 2)) ^ C ≤ 10 * C * (200 * (C + 2)) ^ C :=
    Nat.mul_le_mul_right _ (by gcongr; omega)
  have hcoef_le : C + 9 * C * (200 * (C + 2)) ^ C ≤ K := by dsimp only [K]; omega
  have hpow_sum : C * X ^ C + (C * (2 * C) ^ C * X ^ (C ^ 2 + 1) +
      8 * C * (200 * (C + 2)) ^ C * X ^ (C ^ 2 + 3 * C + 1)) ≤
      C * X ^ K + (C * (200 * (C + 2)) ^ C * X ^ K +
        8 * C * (200 * (C + 2)) ^ C * X ^ K) :=
    Nat.add_le_add (Nat.mul_le_mul_left C hp1)
      (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left C h2C_pow) hp2)
        (Nat.mul_le_mul_left _ hp3))
  calc _
      ≤ C * X ^ C + (C * (2 * C) ^ C * X ^ (C ^ 2 + 1) +
          8 * C * (200 * (C + 2)) ^ C * X ^ (C ^ 2 + 3 * C + 1)) := h123
    _ ≤ C * X ^ K + (C * (200 * (C + 2)) ^ C * X ^ K +
          8 * C * (200 * (C + 2)) ^ C * X ^ K) := hpow_sum
    _ = (C + 9 * C * (200 * (C + 2)) ^ C) * X ^ K := by
        generalize (X ^ K) = XK
        ring
    _ ≤ K * X ^ K := Nat.mul_le_mul_right _ hcoef_le

theorem cost_interpQPolyP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (vs rs : List (ℚ × ℚ)) (D : ℤ) (W : ℕ),
      (∀ v ∈ vs, approxSize v ≤ W) → (∀ r ∈ rs, approxSize r ≤ W) →
      (interpQPolyP vs rs D).cost O ≤
        K * (vs.length + rs.length + W + bitLen D + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := lagrangeInterpP_cost hO
  obtain ⟨K₀, hK₀⟩ := hO.cost
  set C := max Kl K₀ + 2
  refine ⟨2 * C * (4 * C) ^ C + C ^ 2 + 10 * C + 10, fun vs rs D W hvs hrs => ?_⟩
  simp only [interpQPolyP, Prog.cost_bind]
  set N := vs.length + rs.length + W + bitLen D + 2
  have hN1 : 1 ≤ N := by omega
  have hM : vs.length + rs.length + W + 2 ≤ N := by omega
  have h1 := hKl vs rs W hvs hrs
  set L := (lagrangeInterpP vs rs).run O
  have hL_run : L = lagrangeInterp vs rs := by
    simpa [L] using run_lagrangeInterpP hO vs rs
  have hL_len : L.length ≤ vs.length := hL_run ▸ length_lagrangeInterp_le vs rs
  have hL_sz : ∀ z ∈ L, approxSize z ≤ C * N ^ C := fun z hz => by
    have hKlC : Kl ≤ C := (le_max_left Kl K₀).trans (by omega)
    exact (h1.1 z hz).trans (Nat.mul_le_mul hKlC ((Nat.pow_le_pow_left hM Kl).trans (Nat.pow_le_pow_right hN1 hKlC)))
  have hc1 : (lagrangeInterpP vs rs).cost O ≤ C * N ^ C := by
    have hKlC : Kl ≤ C := (le_max_left Kl K₀).trans (by omega)
    exact h1.2.trans (Nat.mul_le_mul hKlC ((Nat.pow_le_pow_left hM Kl).trans (Nat.pow_le_pow_right hN1 hKlC)))
  have hc2 : (roundListP L).cost O ≤ L.length * (K₀ * (C * N ^ C + 2) ^ K₀) := by
    refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [roundListP, allQ_mapM]
      intro z hz
      have hzs := hL_sz z hz
      unfold approxSize at hzs
      change Query.size (.prim (.qround z.1)) ≤ C * N ^ C ∧ True
      exact ⟨by simp only [Query.size, PrimOp.size]; omega, trivial⟩
    · rw [queries_roundListP]
  set zs := (roundListP L).run O
  have hzs_def : zs = L.map fun z => round z.1 := run_roundListP hO L
  have hzs_len : zs.length ≤ vs.length := by rw [hzs_def, List.length_map]; exact hL_len
  have hzs_bits : ∀ u ∈ zs, bitLen u ≤ C * N ^ C + 1 := fun u hu => by
    rw [hzs_def, List.mem_map] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    have hzs := hL_sz z hz
    unfold approxSize at hzs
    exact (bitLen_round_le z.1).trans (by omega)
  have hc3 : (zs.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)).cost O ≤
      zs.length * (K₀ * (C * N ^ C + bitLen D + 10) ^ K₀) := by
    refine (cost_mapM_le O (fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)) zs fun u hu => ?_).trans (le_rfl)
    refine (cost_le_of_allQ_size O hK₀ _ (S := C * N ^ C + bitLen D + 8) ?_).trans ?_
    · rw [allQ_qdivP]
      simp only [Query.size, PrimOp.size, ratSize_intCast]
      have hu_sz := hzs_bits u hu
      omega
    · simp only [queries_qdivP, one_mul]
      gcongr
  have hC1 : 1 ≤ C := by omega
  have hC_pow : C * N ^ C + bitLen D + 10 ≤ 4 * C * N ^ C := by
    have hbitN : bitLen D ≤ N := by omega
    have hN_le : N ≤ C * N ^ C := (Nat.le_mul_of_pos_left _ hC1).trans (Nat.mul_le_mul_left C (Nat.le_self_pow (by omega) N))
    have hN3 : 3 ≤ N := by
      have hbd : 1 ≤ bitLen D := by simp [bitLen]
      dsimp only [N]; omega
    have h18 : 10 ≤ C * N ^ C := by
      calc 10 ≤ 2 * 3 ^ 2 := by omega
        _ ≤ C * N ^ 2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hN3 2)
        _ ≤ C * N ^ C := Nat.mul_le_mul_left C (Nat.pow_le_pow_right hN1 (by omega))
    have h4eq : 4 * C * N ^ C = 4 * (C * N ^ C) := by ring
    rw [h4eq]
    omega
  have hK₀C : K₀ ≤ C := (le_max_right Kl K₀).trans (by omega)
  have hpow2 : (C * N ^ C + 2) ^ K₀ ≤ (4 * C * N ^ C) ^ C :=
    (Nat.pow_le_pow_left (by omega) K₀).trans (Nat.pow_le_pow_right (by omega) hK₀C)
  have hpow3 : (C * N ^ C + bitLen D + 10) ^ K₀ ≤ (4 * C * N ^ C) ^ C :=
    (Nat.pow_le_pow_left hC_pow K₀).trans (Nat.pow_le_pow_right (by omega) hK₀C)
  have h4c : (4 * C * N ^ C) ^ C = (4 * C) ^ C * N ^ (C ^ 2) := by
    have hexp : C * C = C ^ 2 := by ring
    rw [mul_pow, ← pow_mul, hexp]
  set K := 2 * C * (4 * C) ^ C + C ^ 2 + 10 * C + 10
  have he1 : C ≤ C ^ 2 + 1 := by nlinarith
  have he2 : C ^ 2 + 1 ≤ K := by
    have : 1 ≤ (4 * C) ^ C := Nat.one_le_pow _ _ (by omega)
    dsimp only [K]
    nlinarith
  have hp1 : N ^ C ≤ N ^ K := Nat.pow_le_pow_right hN1 (he1.trans he2)
  have hp2 : N ^ (C ^ 2 + 1) ≤ N ^ K := Nat.pow_le_pow_right hN1 he2
  have hL_N : L.length ≤ N := by omega
  have hzs_N : zs.length ≤ N := by omega
  have hC_pos : 1 ≤ (4 * C) ^ C := Nat.one_le_pow _ _ (by omega)
  have hc123 : (lagrangeInterpP vs rs).cost O +
      ((roundListP L).cost O + (zs.mapM fun (z : ℤ) => qdivP (z : ℚ) (D : ℚ)).cost O) ≤
      C * N ^ C + (L.length * (K₀ * (C * N ^ C + 2) ^ K₀) +
        zs.length * (K₀ * (C * N ^ C + bitLen D + 10) ^ K₀)) :=
    Nat.add_le_add hc1 (Nat.add_le_add hc2 hc3)
  have hKcoef : 2 * C * (4 * C) ^ C + C ≤ K := by dsimp only [K]; omega
  calc _
      ≤ C * N ^ C + (L.length * (K₀ * (C * N ^ C + 2) ^ K₀) +
          zs.length * (K₀ * (C * N ^ C + bitLen D + 10) ^ K₀)) := hc123
    _ ≤ C * N ^ C + (N * (C * ((4 * C) ^ C * N ^ (C ^ 2))) +
          N * (C * ((4 * C) ^ C * N ^ (C ^ 2)))) := by
        rw [← h4c]
        gcongr
    _ = C * N ^ C + 2 * C * (4 * C) ^ C * N ^ (C ^ 2 + 1) := by
        have hsucc : N * (C * ((4 * C) ^ C * N ^ (C ^ 2))) = C * (4 * C) ^ C * (N * N ^ (C ^ 2)) := by ring
        rw [hsucc, ← pow_succ']
        ring
    _ ≤ C * N ^ K + 2 * C * (4 * C) ^ C * N ^ K := by gcongr
    _ = (2 * C * (4 * C) ^ C + C) * N ^ K := by
        generalize (N ^ K) = NK
        ring
    _ ≤ K * N ^ K := Nat.mul_le_mul_right _ hKcoef

theorem cost_roundNFPolyP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (D : ℤ) (vs : List (ℚ × ℚ)) (rsList : List (List (ℚ × ℚ))) (W : ℕ),
      (∀ v ∈ vs, approxSize v ≤ W) → (∀ rs ∈ rsList, ∀ r ∈ rs, approxSize r ≤ W) →
      (roundNFPolyP D vs rsList).cost O ≤
        K * (vs.length + rsList.length + (rsList.map List.length).sum + W + bitLen D + 2) ^ K := by
  obtain ⟨Ki, hKi⟩ := cost_interpQPolyP hO
  refine ⟨Ki + 2, fun D vs rsList W hvs hrs => ?_⟩
  set N := vs.length + rsList.length + (rsList.map List.length).sum + W + bitLen D + 2
  have hN1 : 1 ≤ N := by omega
  simp only [roundNFPolyP]
  refine (cost_mapM_le (C := Ki * N ^ Ki) O (fun rs => interpQPolyP vs rs D) rsList fun rs hrs_mem => ?_).trans ?_
  · refine (hKi vs rs D W hvs (hrs rs hrs_mem)).trans ?_
    have hrs_len : rs.length ≤ (rsList.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hrs_mem)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) Ki)
  · have hrl : rsList.length ≤ N := by omega
    calc rsList.length * (Ki * N ^ Ki) ≤ N * (Ki * N ^ Ki) := Nat.mul_le_mul_right _ hrl
      _ = Ki * N ^ (Ki + 1) := by ring
      _ ≤ (Ki + 2) * N ^ (Ki + 2) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

end SpecsAndCosts

end GaloisGroups.E2E.Primitive
