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

/-! ### Computability checks (`#assert_computable`) -/

section ComputabilityChecks

/-- info: GaloisGroups.E2E.Primitive.modPRankSolveP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.modPRankSolveP

/-- info: GaloisGroups.E2E.Primitive.modPKernelBasisP is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.modPKernelBasisP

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

end SpecsAndCosts

end GaloisGroups.E2E.Primitive
