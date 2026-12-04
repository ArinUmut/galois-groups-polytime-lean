import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Interface.Contracts2
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.PhaseC_HA.SharedK0

/-!
# Definitions and Specifications for `F3.cl` Tensor (`b ≥ 2`) Recognition

Provides the computable arithmetic, `ZMod p` / `𝔽_Q` linear algebra primitives, output data
structures (`C2FQFieldData`, `C2XType`, `C2PolarData`, `F3ClBGe2Model`), subfamily predicates
(`IsF3ClBGe2Gal`, `IsF3ClBGe2QRHFreeGal`), the index inequality `c2_n1_index_lt_n`, and the
soundness specification `F3ClBGe2Model.Valid`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable arithmetic, `ZMod p` and `𝔽_Q` linear algebra, and model types -/

/-- Prime-power factorization: if `n = p^e` with `p` prime and `1 ≤ e`, returns `some (p, e)`. -/
def c2FactorPrimePower (n : ℕ) : Option (ℕ × ℕ) :=
  if 2 ≤ n then
    let rec findDiv : ℕ → ℕ → ℕ
      | 0, _ => n
      | fuel + 1, d =>
        if d * d > n then n
        else if n % d == 0 then d
        else findDiv fuel (d + 1)
    let p := findDiv n 2
    if Nat.Prime p then
      let rec divPow : ℕ → ℕ → ℕ → Option ℕ
        | 0, _, _ => none
        | _ + 1, 1, e => some e
        | fuel + 1, m, e => if m % p == 0 then divPow fuel (m / p) (e + 1) else none
      (divPow n n 0).map fun e => (p, e)
    else none
  else none

/-- All positive divisors of `e` (`1 ≤ d ≤ e`). -/
def c2Divisors (e : ℕ) : List ℕ :=
  ((List.range e).map (· + 1)).filter fun d => e % d == 0

/-- Check whether `m` is an exact power `p ^ k` (`2 ≤ p`, `1 ≤ m`), returning `some k`. -/
def c2LogExact (p m : ℕ) : Option ℕ :=
  if m == 0 || p < 2 then none
  else
    let rec go : ℕ → ℕ → ℕ → Option ℕ
      | 0, _, _ => none
      | _ + 1, 1, k => some k
      | fuel + 1, cur, k => if cur % p == 0 then go fuel (cur / p) (k + 1) else none
    go (m + 1) m 0

/-- Build `Perm (Fin n)` from `f : Fin n → Fin n` by verifying bijectivity via an inverse table. -/
def c2PermOfFun (n : ℕ) (f : Fin n → Fin n) : Option (Perm (Fin n)) :=
  let invArr : Array (Option (Fin n)) :=
    (List.finRange n).foldl (fun arr x => arr.set! (f x).1 (some x)) (Array.replicate n none)
  if (List.finRange n).all fun y => (invArr.getD y.1 none).isSome then
    let inv : Fin n → Fin n := fun y => (invArr.getD y.1 none).getD y
    if (List.finRange n).all fun x => decide (inv (f x) = x && f (inv x) = x) then
      some (permOfTables n f inv)
    else none
  else none

/-- Modular inverse in `ZMod p` via Fermat's little theorem `a ^ (p - 2)`. -/
@[inline] def c2ZModInv (p : ℕ) (a : ZMod p) : ZMod p := a ^ (p - 2)

/-- Single column elimination step for `c2RrefZMod`. -/
def c2RrefZModStep (p d : ℕ) (st : ℕ × List (Fin d) × List (Fin d → ZMod p)) (col : Fin d) :
    ℕ × List (Fin d) × List (Fin d → ZMod p) :=
  let indexed := st.2.2.mapIdx fun i row => (i, row)
  match indexed.find? fun pr => st.1 ≤ pr.1 && pr.2 col != 0 with
  | none => st
  | some (pivIdx, pivRow) =>
    let inv := c2ZModInv p (pivRow col)
    let normRow : Fin d → ZMod p := fun c => pivRow c * inv
    let swapped := st.2.2.mapIdx fun i row =>
      if i == st.1 then normRow
      else if i == pivIdx then st.2.2.getD st.1 (fun _ => 0)
      else row
    let cleared := swapped.mapIdx fun i row =>
      if i == st.1 then row
      else
        let fac := row col
        if fac == 0 then row else fun c => row c - fac * normRow c
    (st.1 + 1, st.2.1 ++ [col], cleared)

/-- Gaussian elimination over `ZMod p` on an `m × d` matrix `rows`: `(rank, pivots, rref)`. -/
def c2RrefZMod (p d : ℕ) (rows : List (Fin d → ZMod p)) :
    ℕ × List (Fin d) × List (Fin d → ZMod p) :=
  (List.finRange d).foldl (c2RrefZModStep p d) (0, [], rows)

/-- Rank of a list of row vectors in `Fin d → ZMod p`. -/
def c2RankZMod (p d : ℕ) (rows : List (Fin d → ZMod p)) : ℕ :=
  (c2RrefZMod p d rows).1

/-- Nullspace basis of an `m × d` matrix over `ZMod p`. -/
def c2NullspaceZMod (p d : ℕ) (rows : List (Fin d → ZMod p)) : List (Fin d → ZMod p) :=
  let (r, pivs, rref) := c2RrefZMod p d rows
  let freeCols := (List.finRange d).filter fun c => !(pivs.any (· == c))
  freeCols.map fun fc => fun c =>
    if c == fc then (1 : ZMod p)
    else
      match (List.range r).find? fun i =>
          pivs.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
      | none => 0
      | some rowIdx => -(rref.getD rowIdx (fun _ => 0) fc)

/-- Gaussian elimination step for `c2DetZMod`. -/
def c2DetZModStep (p d : ℕ) : List (Fin d) → List (Fin d → ZMod p) → ZMod p → ZMod p
  | [], _, acc => acc
  | col :: cols, mat0, acc =>
    let indexed := mat0.mapIdx fun i row => (i, row)
    match indexed.find? fun pr => pr.2 col != 0 with
    | none => 0
    | some (pivIdx, pivRow) =>
      let acc1 := if pivIdx == 0 then acc else -acc
      let pivVal := pivRow col
      let acc2 := acc1 * pivVal
      let inv := c2ZModInv p pivVal
      let rest := (mat0.mapIdx fun i row => (i, row)).filterMap fun (i, row) =>
        if i == pivIdx then none
        else
          let fac := row col * inv
          some (fun c => row c - fac * pivRow c)
      c2DetZModStep p d cols rest acc2

/-- Determinant of a `d × d` matrix over `ZMod p` via Gaussian elimination. -/
def c2DetZMod (p d : ℕ) (mat : Fin d → Fin d → ZMod p) : ZMod p :=
  c2DetZModStep p d (List.finRange d) ((List.finRange d).map mat) 1

/-- Express `v : Fin d → ZMod p` in a linearly independent `basis` (`none` if outside span). -/
def c2CoordsInBasisZMod (p d : ℕ) (basis : List (Fin d → ZMod p)) (v : Fin d → ZMod p) :
    Option (List (ZMod p)) :=
  let k := basis.length
  let augRows : List (Fin (k + 1) → ZMod p) :=
    (List.finRange d).map fun col => fun j =>
      if j.1 < k then basis.getD j.1 (fun _ => 0) col else v col
  let (r, pivs, rref) := c2RrefZMod p (k + 1) augRows
  if r != k || pivs.any (fun c => c.1 == k) then none
  else
    let lastCol : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    some ((List.range k).map fun i => rref.getD i (fun _ => 0) lastCol)

/-- Greedily extract an `𝔽_p`-basis from a list of vectors in `Fin d → ZMod p`. -/
def c2ExtractBasisZMod (p d : ℕ) (vecs : List (Fin d → ZMod p)) : List (Fin d → ZMod p) :=
  (vecs.foldl
    (fun (st : List (Fin d → ZMod p) × ℕ) v =>
      let r' := c2RankZMod p d (st.1 ++ [v])
      if r' == st.2 + 1 then (st.1 ++ [v], r') else st)
    ([], 0)).1

/-- Recovered `𝔽_Q` algebra data on `Fin dQ → ZMod p`. -/
structure C2FQFieldData (p dQ : ℕ) where
  mulTable : Fin dQ → Fin dQ → (Fin dQ → ZMod p)
  oneVec : Fin dQ → ZMod p

/-- Zero-vector test in `Fin dQ → ZMod p`. -/
@[inline] def c2IsZeroQ {p dQ : ℕ} (x : Fin dQ → ZMod p) : Bool :=
  (List.finRange dQ).all fun k => x k == 0

/-- Multiplication in the recovered `𝔽_Q` algebra `(Fin dQ → ZMod p)`. -/
def c2FQMul {p dQ : ℕ} (F : C2FQFieldData p dQ) (x y : Fin dQ → ZMod p) : Fin dQ → ZMod p :=
  fun k => ∑ i : Fin dQ, ∑ j : Fin dQ, x i * y j * F.mulTable i j k

/-- Repeated-squaring exponentiation in `C2FQFieldData p dQ`. -/
def c2FQPow {p dQ : ℕ} (F : C2FQFieldData p dQ) (x : Fin dQ → ZMod p) (m : ℕ) :
    Fin dQ → ZMod p :=
  let rec loop : ℕ → ℕ → (Fin dQ → ZMod p) → (Fin dQ → ZMod p) → (Fin dQ → ZMod p)
    | 0, _, _, acc => acc
    | _ + 1, 0, _, acc => acc
    | fuel + 1, n, base, acc =>
      let acc' := if n % 2 == 1 then c2FQMul F acc base else acc
      loop fuel (n / 2) (c2FQMul F base base) acc'
  loop (m + 1) m x F.oneVec

/-- Multiplicative inverse in `𝔽_Q` via `x ^ (p ^ dQ - 2)`. -/
@[inline] def c2FQInv {p dQ : ℕ} (F : C2FQFieldData p dQ) (x : Fin dQ → ZMod p) :
    Fin dQ → ZMod p :=
  c2FQPow F x (p ^ dQ - 2)

/-- Iterate Frobenius `x ↦ x ^ p` in `C2FQFieldData p dQ` `k` times. -/
def c2FQFrob {p dQ : ℕ} (F : C2FQFieldData p dQ) : (Fin dQ → ZMod p) → ℕ → Fin dQ → ZMod p
  | x, 0 => x
  | x, k + 1 => c2FQFrob F (c2FQPow F x p) k

/-- `𝔽_p`-basis of `{x ∈ 𝔽_Q : x ^ (p ^ f₀) = x}` inside `C2FQFieldData p dQ`. -/
def c2FQSubBasis (p dQ f₀ : ℕ) (F : C2FQFieldData p dQ) : List (Fin dQ → ZMod p) :=
  let basis : Fin dQ → (Fin dQ → ZMod p) := fun i j => if j == i then 1 else 0
  c2NullspaceZMod p dQ ((List.finRange dQ).map fun k i => c2FQFrob F (basis i) f₀ k - basis i k)

/-- Trace `Tr_{A/𝔽_p}(x)` of left multiplication by `x` in `C2FQFieldData p dQ`. -/
def c2FQTrace {p dQ : ℕ} (F : C2FQFieldData p dQ) (x : Fin dQ → ZMod p) : ZMod p :=
  ∑ i : Fin dQ,
    let ei : Fin dQ → ZMod p := fun j => if j == i then 1 else 0
    c2FQMul F x ei i

/-- Deterministic Trace–Frobenius test verifying that `C2FQFieldData p dQ` is `𝔽_{p ^ dQ}`. -/
def c2FQCheckField (p dQ : ℕ) (_hdQ : 1 ≤ dQ) (F : C2FQFieldData p dQ) : Bool :=
  let basis : Fin dQ → (Fin dQ → ZMod p) := fun i j => if j == i then 1 else 0
  let okOne := (List.finRange dQ).all fun i =>
    let bi := basis i
    let p1 := c2FQMul F F.oneVec bi
    let p2 := c2FQMul F bi F.oneVec
    (List.finRange dQ).all fun k => p1 k == bi k && p2 k == bi k
  let okComm := (List.finRange dQ).all fun i =>
    (List.finRange dQ).all fun j =>
      let ij := F.mulTable i j
      let ji := F.mulTable j i
      (List.finRange dQ).all fun k => ij k == ji k
  let okAssoc := (List.finRange dQ).all fun i =>
    (List.finRange dQ).all fun j =>
      (List.finRange dQ).all fun m =>
        let lhs := c2FQMul F (F.mulTable i j) (basis m)
        let rhs := c2FQMul F (basis i) (F.mulTable j m)
        (List.finRange dQ).all fun k => lhs k == rhs k
  let trMat : Fin dQ → Fin dQ → ZMod p := fun i j => c2FQTrace F (F.mulTable i j)
  let okTr := c2DetZMod p dQ trMat != 0
  let frobMinusIdRows : List (Fin dQ → ZMod p) :=
    (List.finRange dQ).map fun k i => c2FQPow F (basis i) p k - basis i k
  let okFrob := c2RankZMod p dQ frobMinusIdRows == dQ - 1
  okOne && okComm && okAssoc && okTr && okFrob

/-- Single column elimination step for `c2FQRref`. -/
def c2FQRrefStep {p dQ : ℕ} (F : C2FQFieldData p dQ) (d : ℕ)
    (st : ℕ × List (Fin d) × List (Fin d → Fin dQ → ZMod p)) (col : Fin d) :
    ℕ × List (Fin d) × List (Fin d → Fin dQ → ZMod p) :=
  let indexed := st.2.2.mapIdx fun i row => (i, row)
  match indexed.find? fun pr => st.1 ≤ pr.1 && !(c2IsZeroQ (pr.2 col)) with
  | none => st
  | some (pivIdx, pivRow) =>
    let inv := c2FQInv F (pivRow col)
    let normRow : Fin d → Fin dQ → ZMod p := fun c => c2FQMul F (pivRow c) inv
    let swapped := st.2.2.mapIdx fun i row =>
      if i == st.1 then normRow
      else if i == pivIdx then st.2.2.getD st.1 (fun _ _ => 0)
      else row
    let cleared := swapped.mapIdx fun i row =>
      if i == st.1 then row
      else
        let fac := row col
        if c2IsZeroQ fac then row
        else fun c =>
          let prod := c2FQMul F fac (normRow c)
          fun k => row c k - prod k
    (st.1 + 1, st.2.1 ++ [col], cleared)

/-- Gaussian elimination over `𝔽_Q` (`C2FQFieldData p dQ`) on an `m × d` matrix `rows`. -/
def c2FQRref {p dQ : ℕ} (F : C2FQFieldData p dQ) (d : ℕ)
    (rows : List (Fin d → Fin dQ → ZMod p)) :
    ℕ × List (Fin d) × List (Fin d → Fin dQ → ZMod p) :=
  (List.finRange d).foldl (c2FQRrefStep F d) (0, [], rows)

/-- Nullspace basis over `𝔽_Q` (`C2FQFieldData p dQ`). -/
def c2FQNullspace {p dQ : ℕ} (F : C2FQFieldData p dQ) (d : ℕ)
    (rows : List (Fin d → Fin dQ → ZMod p)) : List (Fin d → Fin dQ → ZMod p) :=
  let (r, pivs, rref) := c2FQRref F d rows
  let freeCols := (List.finRange d).filter fun c => !(pivs.any (· == c))
  freeCols.map fun fc => fun c =>
    if c == fc then F.oneVec
    else
      match (List.range r).find? fun i =>
          pivs.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
      | none => fun _ => 0
      | some rowIdx => fun k => -(rref.getD rowIdx (fun _ _ => 0) fc k)

/-- Gaussian elimination step for `c2FQDet`. -/
def c2FQDetStep {p dQ : ℕ} (F : C2FQFieldData p dQ) (d : ℕ) :
    List (Fin d) → List (Fin d → Fin dQ → ZMod p) → (Fin dQ → ZMod p) → (Fin dQ → ZMod p)
  | [], _, acc => acc
  | col :: cols, mat0, acc =>
    let indexed := mat0.mapIdx fun i row => (i, row)
    match indexed.find? fun pr => !(c2IsZeroQ (pr.2 col)) with
    | none => fun _ => 0
    | some (pivIdx, pivRow) =>
      let acc1 : Fin dQ → ZMod p := if pivIdx == 0 then acc else fun k => -(acc k)
      let pivVal := pivRow col
      let acc2 := c2FQMul F acc1 pivVal
      let inv := c2FQInv F pivVal
      let rest := (mat0.mapIdx fun i row => (i, row)).filterMap fun (i, row) =>
        if i == pivIdx then none
        else
          let fac := c2FQMul F (row col) inv
          some fun c k => row c k - c2FQMul F fac (pivRow c) k
      c2FQDetStep F d cols rest acc2

/-- Determinant of a `d × d` matrix over `𝔽_Q`. -/
def c2FQDet {p dQ : ℕ} (F : C2FQFieldData p dQ) (d : ℕ)
    (mat : Fin d → Fin d → Fin dQ → ZMod p) : Fin dQ → ZMod p :=
  c2FQDetStep F d (List.finRange d) ((List.finRange d).map mat) F.oneVec

/-- Classical type on the tensor factor `A'` (`SL`, `Sp`, `SU`, or `Ω`). -/
inductive C2XType : Type
  | sl | sp | su | orth
  deriving DecidableEq, Repr

/-- Recovered polar form payload on `A'` (`Fin a₀ → Fin a₀ → Fin dQ → ZMod p`). -/
structure C2PolarData (p dQ a₀ : ℕ) where
  xType : C2XType
  spB : Option (Fin a₀ → Fin a₀ → (Fin dQ → ZMod p))
  suH : Option (Fin a₀ → Fin a₀ → (Fin dQ → ZMod p))
  omegaQ : Option (Fin a₀ → Fin a₀ → (Fin dQ → ZMod p))

/-- Output model produced by `Theorem C.2` Steps 1–2 (`f3ClBGe2RecogP`), anchored at `src0 := 0`. -/
structure F3ClBGe2Model (n : ℕ) where
  p : ℕ
  e : ℕ
  hp : 2 ≤ p
  hn : n = p ^ e
  f₀ : ℕ
  k : ℕ
  dQ : ℕ
  hdQpos : 1 ≤ dQ
  a₀ : ℕ
  b : ℕ
  hdQ : dQ = k * f₀
  he : e = dQ * a₀ * b
  hb : 2 ≤ b
  hbka : b ≤ k * a₀
  hf0 : 1 ≤ f₀
  hk1 : 1 ≤ k
  vecIdx : Fin n → Fin e → ZMod p
  idxVec : (Fin e → ZMod p) → Fin n
  fqData : C2FQFieldData p dQ
  toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p
  polar : C2PolarData p dQ a₀
  saQPoints : List (List (Fin n))
  saBigPoints : List (List (Fin n))
  hRes : ℤ[X]
  aRes : List (ℚ × ℚ)
  transGens : List (Perm (Fin n))

section ComputabilityDefs
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FactorPrimePower
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2Divisors
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2LogExact
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2PermOfFun
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2RrefZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2NullspaceZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2DetZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2CoordsInBasisZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2ExtractBasisZMod
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQMul
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQPow
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQFrob
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQSubBasis
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQCheckField
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQRref
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQNullspace
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.c2FQDet
end ComputabilityDefs

/-! ### Section 2: Elementary soundness/completeness lemmas for arithmetic and `c2PermOfFun` -/

theorem c2Divisors_mem_iff {e d : ℕ} : d ∈ c2Divisors e ↔ 1 ≤ d ∧ d ≤ e ∧ d ∣ e := by
  simp only [c2Divisors, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hmod⟩
    exact ⟨by omega, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
  · rintro ⟨h1, hle, hdvd⟩
    exact ⟨⟨d - 1, by omega, by omega⟩, Nat.mod_eq_zero_of_dvd hdvd⟩

theorem c2Divisors_length_le (e : ℕ) : (c2Divisors e).length ≤ e :=
  (List.length_filter_le _ _).trans (by simp)

private theorem c2FactorPrimePower_divPow_sound (p : ℕ) :
    ∀ fuel m acc e, c2FactorPrimePower.divPow p fuel m acc = some e →
      m * p ^ acc = p ^ e ∧ acc ≤ e
  | 0, _, _, _, h => by simp [c2FactorPrimePower.divPow] at h
  | _ + 1, 1, acc, e, h => by
    simp only [c2FactorPrimePower.divPow, Option.some.injEq] at h
    subst h; exact ⟨one_mul _, le_rfl⟩
  | fuel + 1, 0, acc, e, h => by
    simp only [c2FactorPrimePower.divPow, Nat.zero_mod, beq_self_eq_true, ↓reduceIte,
      Nat.zero_div] at h
    obtain ⟨hm, hle⟩ := c2FactorPrimePower_divPow_sound p fuel 0 (acc + 1) e h
    rw [zero_mul] at hm ⊢
    exact ⟨hm, by omega⟩
  | fuel + 1, m + 2, acc, e, h => by
    simp only [c2FactorPrimePower.divPow, beq_iff_eq] at h
    by_cases hmod : (m + 2) % p = 0
    · rw [ite_eq_left hmod] at h
      obtain ⟨hm, hle⟩ := c2FactorPrimePower_divPow_sound p fuel ((m + 2) / p) (acc + 1) e h
      have hdiv : (m + 2) / p * p = m + 2 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      refine ⟨?_, by omega⟩
      calc (m + 2) * p ^ acc = ((m + 2) / p * p) * p ^ acc := by rw [hdiv]
        _ = (m + 2) / p * p ^ (acc + 1) := by rw [pow_succ']; ring
        _ = p ^ e := hm
    · rw [ite_eq_right hmod] at h; cases h

theorem c2FactorPrimePower_sound {n p e : ℕ} (h : c2FactorPrimePower n = some (p, e)) :
    Nat.Prime p ∧ n = p ^ e ∧ 1 ≤ e := by
  unfold c2FactorPrimePower at h
  by_cases hn2 : 2 ≤ n
  · rw [ite_eq_left hn2] at h; dsimp only at h
    by_cases hp : Nat.Prime (c2FactorPrimePower.findDiv n n 2)
    · rw [ite_eq_left hp] at h
      rcases Option.map_eq_some_iff.1 h with ⟨e', he', hpair⟩
      obtain ⟨hpeq, heeq⟩ := Prod.mk.inj hpair
      subst hpeq; subst heeq
      obtain ⟨heq, _⟩ := c2FactorPrimePower_divPow_sound _ n n 0 e' he'
      simp only [pow_zero, mul_one] at heq
      have he1 : 1 ≤ e' := by
        rcases Nat.eq_zero_or_pos e' with rfl | hpos
        · simp at heq; omega
        · exact hpos
      exact ⟨hp, heq, he1⟩
    · rw [ite_eq_right hp] at h; cases h
  · rw [ite_eq_right hn2] at h; cases h

private theorem c2FactorPrimePower_findDiv_eq {n p : ℕ} (hn_pos : 0 < n) (hp : Nat.Prime p)
    (hdvd : p ∣ n) (hmin : ∀ q, 2 ≤ q → q < p → ¬ q ∣ n) :
    ∀ fuel d, 2 ≤ d → d ≤ p → p - d < fuel → c2FactorPrimePower.findDiv n fuel d = p
  | 0, d, _, _, hlt => by omega
  | fuel + 1, d, hd2, hdp, hlt => by
    unfold c2FactorPrimePower.findDiv
    by_cases hsq : d * d > n
    · rw [ite_eq_left hsq]
      rcases eq_or_lt_of_le (Nat.le_of_dvd hn_pos hdvd) with rfl | hltp
      · rfl
      · exfalso
        have hpn : n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
        have hq : 2 ≤ n / p := by
          rcases Nat.lt_or_ge (n / p) 2 with hlt2 | hge2
          · interval_cases hnp : n / p <;> omega
          · exact hge2
        by_cases hlt' : n / p < p
        · exact hmin (n / p) hq hlt' ⟨p, by rw [mul_comm]; exact hpn⟩
        · have h1 : p * p ≤ p * (n / p) := Nat.mul_le_mul_left p (by omega)
          have h2 : d * d ≤ p * p := Nat.mul_le_mul hdp hdp
          omega
    · rw [ite_eq_right hsq]
      by_cases hdeq : d = p
      · subst hdeq; simp [Nat.mod_eq_zero_of_dvd hdvd]
      · have hndvd : n % d ≠ 0 := fun hm => hmin d hd2 (by omega) (Nat.dvd_of_mod_eq_zero hm)
        simp only [beq_iff_eq, hndvd, ↓reduceIte]
        exact c2FactorPrimePower_findDiv_eq hn_pos hp hdvd hmin fuel (d + 1) (by omega) (by omega) (by omega)

private theorem c2FactorPrimePower_divPow_pow {p : ℕ} (hp : Nat.Prime p) :
    ∀ fuel k acc, k < fuel → c2FactorPrimePower.divPow p fuel (p ^ k) acc = some (acc + k)
  | 0, _, _, h => by omega
  | fuel + 1, 0, acc, _ => by simp [c2FactorPrimePower.divPow]
  | fuel + 1, k + 1, acc, h => by
    have hge2 : 2 ≤ p ^ (k + 1) :=
      le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero k) p)
    have hmod : p ^ (k + 1) % p = 0 := by rw [pow_succ, Nat.mul_mod_left]
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    obtain ⟨m', hval⟩ : ∃ m', p ^ (k + 1) = m' + 2 := ⟨p ^ (k + 1) - 2, by omega⟩
    have hstep : c2FactorPrimePower.divPow p (fuel + 1) (m' + 2) acc =
        if (m' + 2) % p == 0 then c2FactorPrimePower.divPow p fuel ((m' + 2) / p) (acc + 1) else none := rfl
    rw [hval, hstep, ← hval]
    simp only [beq_iff_eq, hmod, ↓reduceIte, hdiv]
    rw [c2FactorPrimePower_divPow_pow hp fuel k (acc + 1) (by omega)]
    congr 1; omega

theorem c2FactorPrimePower_complete {n p e : ℕ} (hp : Nat.Prime p) (hn : n = p ^ e) (he : 1 ≤ e) :
    c2FactorPrimePower n = some (p, e) := by
  have hn2 : 2 ≤ n := by
    rw [hn]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hdvd : p ∣ n := by rw [hn]; exact dvd_pow_self p (by omega)
  have hmin : ∀ q, 2 ≤ q → q < p → ¬ q ∣ n := fun q hq2 hqp hqn => by
    rw [hn] at hqn
    obtain ⟨r, hrp, hrq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have hrn : r ∣ p ^ e := dvd_trans hrq hqn
    have hrpeq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hp).1 (hrp.dvd_of_dvd_pow hrn)
    have hle : r ≤ q := Nat.le_of_dvd (by omega) hrq
    omega
  have hp_lt_n : p - 2 < n := by
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hdvd
    have := hp.two_le; omega
  have he_lt_n : e < n := by
    rw [hn]; exact lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2)) (Nat.pow_le_pow_left hp.two_le e)
  unfold c2FactorPrimePower
  rw [ite_eq_left hn2]; dsimp only
  have hfd : c2FactorPrimePower.findDiv n n 2 = p :=
    c2FactorPrimePower_findDiv_eq (by omega) hp hdvd hmin n 2 le_rfl hp.two_le hp_lt_n
  rw [hfd, ite_eq_left hp, hn]
  rw [c2FactorPrimePower_divPow_pow hp (p ^ e) e 0 (hn ▸ he_lt_n)]
  simp

private theorem c2LogExact_go_sound (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel m acc k, c2LogExact.go p fuel m acc = some k → m * p ^ acc = p ^ k
  | 0, _, _, _, h => by simp [c2LogExact.go] at h
  | _ + 1, 1, acc, k, h => by
    simp only [c2LogExact.go, Option.some.injEq] at h; subst h; exact one_mul _
  | fuel + 1, 0, acc, k, h => by
    simp only [c2LogExact.go, Nat.zero_mod, beq_self_eq_true, ↓reduceIte, Nat.zero_div] at h
    have := c2LogExact_go_sound p hp fuel 0 (acc + 1) k h
    simpa using this
  | fuel + 1, m + 2, acc, k, h => by
    simp only [c2LogExact.go, beq_iff_eq] at h
    by_cases hmod : (m + 2) % p = 0
    · rw [ite_eq_left hmod] at h
      have ih := c2LogExact_go_sound p hp fuel ((m + 2) / p) (acc + 1) k h
      have hdiv : (m + 2) / p * p = m + 2 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
      calc (m + 2) * p ^ acc = ((m + 2) / p * p) * p ^ acc := by rw [hdiv]
        _ = (m + 2) / p * p ^ (acc + 1) := by rw [pow_succ']; ring
        _ = p ^ k := ih
    · rw [ite_eq_right hmod] at h; cases h

theorem c2LogExact_sound {p m k : ℕ} (h : c2LogExact p m = some k) : 2 ≤ p ∧ m = p ^ k := by
  unfold c2LogExact at h
  by_cases hbad : (m == 0 || decide (p < 2)) = true
  · rw [ite_eq_left hbad] at h; cases h
  · rw [ite_eq_right hbad] at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad
    have hpow := c2LogExact_go_sound p hbad.2 (m + 1) m 0 k h
    rw [pow_zero, mul_one] at hpow
    exact ⟨hbad.2, hpow⟩

private theorem c2LogExact_go_pow {p : ℕ} (hp : 2 ≤ p) :
    ∀ fuel k acc, k < fuel → c2LogExact.go p fuel (p ^ k) acc = some (acc + k)
  | 0, _, _, h => by omega
  | fuel + 1, 0, acc, _ => by simp [c2LogExact.go]
  | fuel + 1, k + 1, acc, h => by
    have hge2 : 2 ≤ p ^ (k + 1) := le_trans hp (Nat.le_self_pow (Nat.succ_ne_zero k) p)
    have hmod : p ^ (k + 1) % p = 0 := by rw [pow_succ, Nat.mul_mod_left]
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
    obtain ⟨m', hval⟩ : ∃ m', p ^ (k + 1) = m' + 2 := ⟨p ^ (k + 1) - 2, by omega⟩
    have hstep : c2LogExact.go p (fuel + 1) (m' + 2) acc =
        if (m' + 2) % p == 0 then c2LogExact.go p fuel ((m' + 2) / p) (acc + 1) else none := rfl
    rw [hval, hstep, ← hval]
    simp only [beq_iff_eq, hmod, ↓reduceIte, hdiv]
    rw [c2LogExact_go_pow hp fuel k (acc + 1) (by omega)]
    congr 1; omega

theorem c2LogExact_complete {p k : ℕ} (hp : 2 ≤ p) : c2LogExact p (p ^ k) = some k := by
  have hpos : 0 < p ^ k := Nat.pow_pos (by omega)
  have hlt : k < p ^ k + 1 :=
    lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2)) (Nat.le_succ_of_le (Nat.pow_le_pow_left hp k))
  unfold c2LogExact
  have hcond : (p ^ k == 0 || decide (p < 2)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_lt]
    exact ⟨by omega, hp⟩
  rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
  simpa using c2LogExact_go_pow hp (p ^ k + 1) k 0 hlt

theorem c2PermOfFun_sound {n : ℕ} {f : Fin n → Fin n} {π : Perm (Fin n)}
    (h : c2PermOfFun n f = some π) : ∀ x, π x = f x := by
  unfold c2PermOfFun at h
  dsimp only at h
  by_cases h1 : ((List.finRange n).all fun y =>
      (((List.finRange n).foldl (fun arr x => arr.set! (f x).1 (some x))
        (Array.replicate n none)).getD y.1 none).isSome) = true
  · rw [ite_eq_left h1] at h
    by_cases h2 : ((List.finRange n).all fun x => decide (
        ((((List.finRange n).foldl (fun arr x => arr.set! (f x).1 (some x))
          (Array.replicate n none)).getD (f x).1 none).getD (f x)) = x &&
        f ((((List.finRange n).foldl (fun arr x => arr.set! (f x).1 (some x))
          (Array.replicate n none)).getD x.1 none).getD x) = x)) = true
    · rw [ite_eq_left h2] at h
      obtain rfl := Option.some.inj h
      intro x
      refine permOfTables_apply (fun i => ?_) (fun i => ?_) x
      · have hi := List.all_eq_true.1 h2 i (List.mem_finRange i)
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hi; exact hi.1
      · have hi := List.all_eq_true.1 h2 i (List.mem_finRange i)
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hi; exact hi.2
    · rw [ite_eq_right h2] at h; cases h
  · rw [ite_eq_right h1] at h; cases h

theorem c2PermOfFun_complete {n : ℕ} {f : Fin n → Fin n} (hf : Function.Bijective f) :
    ∃ π : Perm (Fin n), c2PermOfFun n f = some π ∧ ∀ x, π x = f x := by
  have hset_getD : ∀ (arr : Array (Option (Fin n))) (a y : Fin n), arr.size = n →
      (arr.set! (f a).1 (some a)).getD y.1 none =
        if y = f a then some a else arr.getD y.1 none := by
    intro arr a y hsz
    have hfa : (f a).1 < arr.size := hsz.symm ▸ (f a).2
    have hy : y.1 < arr.size := hsz.symm ▸ y.2
    have hsz' : (arr.set! (f a).1 (some a)).size = n := by simp [hsz]
    have hy' : y.1 < (arr.set! (f a).1 (some a)).size := hsz'.symm ▸ y.2
    simp only [Array.getD, Array.set!, Array.setIfInBounds, hfa, ↓reduceDIte, Array.size_set, hy]
    by_cases hyeq : y = f a
    · subst hyeq; simp
    · have hne : (f a).1 ≠ y.1 := fun h => hyeq (Fin.ext h.symm)
      rw [ite_eq_right hyeq]
      exact Array.getElem_set_ne hfa hy hne
  let invArr : Array (Option (Fin n)) :=
    (List.finRange n).foldl (fun arr x => arr.set! (f x).1 (some x)) (Array.replicate n none)
  have hpres : ∀ (a : Fin n) (l' : List (Fin n)) (arr : Array (Option (Fin n))), arr.size = n →
      arr.getD (f a).1 none = some a →
      (l'.foldl (fun arr x => arr.set! (f x).1 (some x)) arr).getD (f a).1 none = some a := by
    intro a l'; induction l' with
    | nil => intro _ _ ha; exact ha
    | cons b l' ihl =>
      intro arr hsz ha
      refine ihl (arr.set! (f b).1 (some b)) (by simp [hsz]) ?_
      rw [hset_getD arr b (f a) hsz]
      split_ifs with hba
      · rw [hf.1 hba]
      · exact ha
  have hfold : ∀ (l : List (Fin n)) (init : Array (Option (Fin n))), init.size = n →
      ∀ x ∈ l, (l.foldl (fun arr z => arr.set! (f z).1 (some z)) init).getD (f x).1 none = some x := by
    intro l; induction l with
    | nil => intro _ _ _ h; cases h
    | cons a l ih =>
      intro init hsz x hx
      rw [List.foldl_cons]
      rcases List.mem_cons.1 hx with rfl | hxl
      · exact hpres x l (init.set! (f x).1 (some x)) (by simp [hsz]) (by rw [hset_getD init x (f x) hsz]; simp)
      · exact ih (init.set! (f a).1 (some a)) (by simp [hsz]) x hxl
  have hmem_all : ∀ x : Fin n, invArr.getD (f x).1 none = some x := fun x =>
    hfold (List.finRange n) (Array.replicate n none) (by simp) x (List.mem_finRange x)
  have h1 : (List.finRange n).all (fun y => (invArr.getD y.1 none).isSome) = true := by
    rw [List.all_eq_true]; intro y _
    obtain ⟨x, rfl⟩ := hf.2 y
    rw [hmem_all x]; rfl
  let inv : Fin n → Fin n := fun y => (invArr.getD y.1 none).getD y
  have hinv_f : ∀ x, inv (f x) = x := fun x => by
    change (invArr.getD (f x).1 none).getD (f x) = x
    rw [hmem_all x]; rfl
  have hf_inv : ∀ y, f (inv y) = y := fun y => by
    obtain ⟨x, rfl⟩ := hf.2 y
    rw [hinv_f]
  have h2 : (List.finRange n).all (fun x => decide (inv (f x) = x && f (inv x) = x)) = true := by
    rw [List.all_eq_true]; intro x _; simp [hinv_f x, hf_inv x]
  refine ⟨permOfTables n f inv, ?_, fun x => permOfTables_apply hinv_f hf_inv x⟩
  unfold c2PermOfFun
  change (if (List.finRange n).all (fun y => (invArr.getD y.1 none).isSome) = true then
    if (List.finRange n).all (fun x => decide (inv (f x) = x && f (inv x) = x)) = true then
      some (permOfTables n f inv) else none else none) = some (permOfTables n f inv)
  rw [h1, h2]; simp

/-! ### Section 3: Noncomputable predicates, `c2_n1_index_lt_n`, and `F3ClBGe2Model.Valid` -/

noncomputable section

/-- The `b ≥ 2` `F3.cl` tensor subfamily (`SL`, `Sp`, `SU`, `Ω`, all Hering `C₃`, all `W_B`, `|G| > n^8`). -/
def IsF3ClBGe2Gal (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  f.Monic ∧ Irreducible f ∧ IsPrimitiveGal f ∧
  IsAffineType (GalLab f ℓ) ∧ f.natDegree ^ 8 < Nat.card (GalLab f ℓ) ∧
  ∃ (p e : ℕ) (_ : Fact p.Prime) (f₀ k a₀ b : ℕ),
    1 ≤ f₀ ∧ 1 ≤ k ∧ 2 ≤ b ∧ b ≤ k * a₀ ∧ f.natDegree = p ^ e ∧ e = (k * f₀) * a₀ * b ∧
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module (GaloisField p f₀) A)
      (_ : Module (GaloisField p (k * f₀)) A)
      (_ : Algebra (GaloisField p f₀) (GaloisField p (k * f₀)))
      (_ : IsScalarTower (GaloisField p f₀) (GaloisField p (k * f₀)) A)
      (_ : AddCommGroup B) (_ : Module (GaloisField p f₀) B)
      (φ : Fin f.natDegree ≃ (Fin e → ZMod p))
      (ι : (Fin e → ZMod p) ≃+ TensorProduct (GaloisField p f₀) A B),
      Module.finrank (GaloisField p (k * f₀)) A = a₀ ∧
      Module.finrank (GaloisField p f₀) B = b ∧
      let G' := (GalLab f ℓ).map (permCongrHom φ).toMonoidHom
      let G₀ := MulAction.stabilizer G' (0 : Fin e → ZMod p)
      let G'' := (G₀.map G'.subtype).map (permCongrHom ι.toEquiv).toMonoidHom
      (∀ v : Fin e → ZMod p, Equiv.addLeft v ∈ G') ∧
      G'' ≤ GammaL (GaloisField p f₀) (TensorProduct (GaloisField p f₀) A B) ∧
      (∀ g ∈ G'', ∃ (σ : GaloisField p (k * f₀) ≃+* GaloisField p (k * f₀))
          (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
          (gA : Perm A) (gB : Perm B),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p (k * f₀)) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p (k * f₀)) c)) ∧
        (∀ x y, gA (x + y) = gA x + gA y) ∧ (∀ (c : GaloisField p (k * f₀)) x, gA (c • x) = σ c • gA x) ∧
        (∀ x y, gB (x + y) = gB x + gB y) ∧ (∀ (c : GaloisField p f₀) x, gB (c • x) = σB c • gB x) ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) ∧
      ∃ (Y_B : Subgroup (Perm B)),
        Y_B ≤ GammaL (GaloisField p f₀) B ∧
        (∀ W : Submodule (GaloisField p f₀) B, (∀ y ∈ Y_B, y '' (W : Set B) = (W : Set B)) → W = ⊥ ∨ W = ⊤) ∧
        (∀ g ∈ G'', ∃ (gA : Perm A) (gB : Perm B), gB ∈ Y_B ∧
          ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) ∧
      ∃ (X : Subgroup (Perm A)) (eA : A ≃ₗ[GaloisField p (k * f₀)] (Fin a₀ → GaloisField p (k * f₀))),
        IsClassicalMatrixGroup p (k * f₀) a₀ (X.map (permCongrHom eA.toEquiv).toMonoidHom) ∧
        ∃ Xtilde : Subgroup (Perm (TensorProduct (GaloisField p f₀) A B)),
          Xtilde ≤ G'' ∧ (Xtilde.subgroupOf G'').Normal ∧
          ∃ ψ : X →* Xtilde, Function.Bijective ψ ∧
            ∀ (x : X) (u : A) (w : B), (ψ x : Perm _) (u ⊗ₜ[GaloisField p f₀] w) =
              ((x : Perm A) u) ⊗ₜ[GaloisField p f₀] w

/-- The QRH-free `b ≥ 2` `F3.cl` tensor subfamily (identical to `IsF3ClBGe2Gal` for Steps 1–2
recognition over `ℚ`). -/
def IsF3ClBGe2QRHFreeGal (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsF3ClBGe2Gal f ℓ

theorem isF3ClBGe2Gal_of_qrhFree {f : ℤ[X]} {ℓ : Labelling f}
    (h : IsF3ClBGe2QRHFreeGal f ℓ) : IsF3ClBGe2Gal f ℓ := h

/-- Index bound `[N₁ : X ⊗ 1] < n`:
`4 * dQ * Q^2 * q^(b^2) * (Q^(b-1) * q^b * b!) < Q^(a₀ * b)` whenever `2 ≤ p`, `1 ≤ dQ`,
`Q = p^dQ`, `q ≤ Q`, `2 ≤ b`, and `6 * b ≤ a₀`. -/
theorem c2_n1_index_lt_n {p dQ Q q a₀ b : ℕ} (hp : 2 ≤ p) (hdQ : 1 ≤ dQ) (hQ : Q = p ^ dQ)
    (hq : q ≤ Q) (hb : 2 ≤ b) (ha : 6 * b ≤ a₀) :
    4 * dQ * Q ^ 2 * q ^ (b ^ 2) * (Q ^ (b - 1) * q ^ b * Nat.factorial b) < Q ^ (a₀ * b) := by
  have hQpow : 2 ^ dQ ≤ Q := by rw [hQ]; exact Nat.pow_le_pow_left hp dQ
  have hQ2 : 2 ≤ Q := le_trans (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hdQ) hQpow
  have h4dQ : 4 * dQ ≤ Q ^ 3 := by
    have h4 : 4 ≤ Q ^ 2 := by nlinarith
    calc 4 * dQ ≤ Q ^ 2 * Q := Nat.mul_le_mul h4 (le_trans (Nat.lt_pow_self (by norm_num)).le hQpow)
      _ = Q ^ 3 := by ring
  have hfac : Nat.factorial b ≤ Q ^ (b ^ 2) := by
    calc Nat.factorial b ≤ b ^ b := Nat.factorial_le_pow b
      _ ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left (Nat.lt_pow_self (by norm_num)).le b
      _ = 2 ^ (b ^ 2) := by rw [← pow_mul]; ring_nf
      _ ≤ Q ^ (b ^ 2) := Nat.pow_le_pow_left hQ2 _
  have hA : 4 * dQ * Q ^ 2 ≤ Q ^ 5 := by
    calc 4 * dQ * Q ^ 2 ≤ Q ^ 3 * Q ^ 2 := Nat.mul_le_mul_right _ h4dQ
      _ = Q ^ 5 := by ring
  have hB : Q ^ (b - 1) * q ^ b ≤ Q ^ (2 * b - 1) := by
    calc Q ^ (b - 1) * q ^ b ≤ Q ^ (b - 1) * Q ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
      _ = Q ^ (2 * b - 1) := by rw [← pow_add]; congr 1; omega
  have hC : Q ^ (b - 1) * q ^ b * Nat.factorial b ≤ Q ^ (b ^ 2 + 2 * b - 1) := by
    calc Q ^ (b - 1) * q ^ b * Nat.factorial b ≤ Q ^ (2 * b - 1) * Q ^ (b ^ 2) := Nat.mul_le_mul hB hfac
      _ = Q ^ (b ^ 2 + 2 * b - 1) := by rw [← pow_add]; congr 1; omega
  have hprod : 4 * dQ * Q ^ 2 * q ^ (b ^ 2) * (Q ^ (b - 1) * q ^ b * Nat.factorial b) ≤
      Q ^ (2 * b ^ 2 + 2 * b + 4) := by
    calc 4 * dQ * Q ^ 2 * q ^ (b ^ 2) * (Q ^ (b - 1) * q ^ b * Nat.factorial b)
        ≤ Q ^ 5 * Q ^ (b ^ 2) * Q ^ (b ^ 2 + 2 * b - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hq _)) hC
      _ = Q ^ (5 + b ^ 2 + (b ^ 2 + 2 * b - 1)) := by rw [← pow_add, ← pow_add]
      _ = Q ^ (2 * b ^ 2 + 2 * b + 4) := by
          congr 1; have hsub : 1 ≤ b ^ 2 + 2 * b := by nlinarith
          zify [hsub]; ring
  have hexp : 2 * b ^ 2 + 2 * b + 4 < a₀ * b := by
    have h6b : 6 * b ^ 2 ≤ a₀ * b := by nlinarith
    have hb2 : 4 ≤ b ^ 2 := by nlinarith
    nlinarith
  exact lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) hexp)

/-- Soundness specification `M.Valid f a ℓ` of the recovered `F3ClBGe2Model` over `ℚ`. -/
def F3ClBGe2Model.Valid (f : ℤ[X]) (_a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (M : F3ClBGe2Model f.natDegree) : Prop :=
  let G := GalLab f ℓ
  let src0 : Fin f.natDegree := ⟨0, by rw [M.hn]; exact Nat.pow_pos (Nat.lt_of_lt_of_le (by omega) M.hp)⟩
  let G₀ := MulAction.stabilizer G src0
  let V_sub := Subgroup.closure (M.transGens.toFinset : Set (Perm (Fin f.natDegree)))
  1 ≤ M.f₀ ∧ 1 ≤ M.k ∧ M.b ≤ M.k * M.a₀ ∧ 6 * M.b ≤ M.a₀ ∧ 14 ≤ M.a₀ ∧
  f.natDegree ^ 8 < Nat.card G ∧
  (∀ x, M.idxVec (M.vecIdx x) = x) ∧ (∀ v, M.vecIdx (M.idxVec v) = v) ∧
  M.vecIdx src0 = 0 ∧
  V_sub ≤ G ∧ (V_sub.subgroupOf G).Normal ∧ Nat.card V_sub = f.natDegree ∧
  (∀ t ∈ M.transGens, ∀ x, M.vecIdx (t x) = M.vecIdx x + M.vecIdx (t src0)) ∧
  (∀ g ∈ G, ∀ u v : Fin M.e → ZMod M.p,
    M.vecIdx (g (M.idxVec (u + v))) =
      M.vecIdx (g (M.idxVec u)) + M.vecIdx (g (M.idxVec v)) - M.vecIdx (g (M.idxVec 0))) ∧
  c2FQCheckField M.p M.dQ M.hdQpos M.fqData = true ∧
  M.hRes.Monic ∧ (fQ M.hRes).Separable ∧ Irreducible M.hRes ∧ IsPrimitiveGal M.hRes ∧
  M.hRes.natDegree = M.saBigPoints.length ∧
  ∃ (_ : Fact M.p.Prime)
    (eF : (Fin M.dQ → ZMod M.p) ≃ GaloisField M.p M.dQ)
    (alg : Algebra (GaloisField M.p M.f₀) (GaloisField M.p M.dQ)),
    letI := alg
    eF (fun _ => 0) = 0 ∧ eF M.fqData.oneVec = 1 ∧
    (∀ x y, eF (fun t => x t + y t) = eF x + eF y) ∧
    (∀ x y, eF (c2FQMul M.fqData x y) = eF x * eF y) ∧
    (∀ x : GaloisField M.p M.dQ,
      x ∈ Set.range (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ)) ↔
        x ^ (M.p ^ M.f₀) = x) ∧
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module (GaloisField M.p M.f₀) A)
      (_ : Module (GaloisField M.p M.dQ) A)
      (_ : IsScalarTower (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) A)
      (_ : AddCommGroup B) (_ : Module (GaloisField M.p M.f₀) B)
      (φ : Fin f.natDegree ≃ (Fin M.e → ZMod M.p))
      (ι : (Fin M.e → ZMod M.p) ≃+ TensorProduct (GaloisField M.p M.f₀) A B)
      (eA : A ≃ₗ[GaloisField M.p M.dQ] (Fin M.a₀ → GaloisField M.p M.dQ))
      (eB : B ≃ₗ[GaloisField M.p M.f₀] (Fin M.b → GaloisField M.p M.f₀)),
      (∀ x, φ x = M.vecIdx x) ∧ (∀ v, φ.symm v = M.idxVec v) ∧
      (∀ x, ι (M.vecIdx x) = ∑ i : Fin M.a₀, ∑ m : Fin M.b,
        (eA.symm (Pi.single i (eF (M.toTensor x i m)))) ⊗ₜ[GaloisField M.p M.f₀]
          (eB.symm (Pi.single m 1))) ∧
      Module.finrank (GaloisField M.p M.dQ) A = M.a₀ ∧
      Module.finrank (GaloisField M.p M.f₀) B = M.b ∧
      let G₀' := ((G₀.map G.subtype).map (permCongrHom φ).toMonoidHom).map (permCongrHom ι.toEquiv).toMonoidHom
      G₀' ≤ GammaL (GaloisField M.p M.f₀) (TensorProduct (GaloisField M.p M.f₀) A B) ∧
      (∀ g ∈ G₀', ∃ (σ : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ)
          (σB : GaloisField M.p M.f₀ ≃+* GaloisField M.p M.f₀)
          (gA : Perm A) (gB : Perm B),
        (∀ c, algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) (σB c) =
          σ (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : GaloisField M.p M.dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : GaloisField M.p M.f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w) ∧
      ∃ X : Subgroup (Perm A),
        IsClassicalMatrixGroup M.p M.dQ M.a₀ (X.map (permCongrHom eA.toEquiv).toMonoidHom) ∧
        (match M.polar.xType with
         | .sl => X.map (permCongrHom eA.toEquiv).toMonoidHom =
             SLV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)
         | .sp => ∃ Bmat, M.polar.spB = some Bmat ∧
             ∃ Bform : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ),
               Bform.IsAlt ∧ Bform.Nondegenerate ∧
               (∀ u v, Bform u v = ∑ i : Fin M.a₀, ∑ j : Fin M.a₀, u i * eF (Bmat i j) * v j) ∧
               X.map (permCongrHom eA.toEquiv).toMonoidHom =
                 Sp (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Bform ∧
               (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B),
                 (eA.toEquiv.permCongr gA) ∈ GammaSp (GaloisField M.p M.dQ) _ Bform ∧
                 ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w)
         | .su => ∃ Hmat, M.polar.suH = some Hmat ∧
             ∃ (f_u : ℕ) (σ : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ),
               M.dQ = 2 * f_u ∧ σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧
               (∀ x, σ x = x ^ (M.p ^ f_u)) ∧
               let H : (Fin M.a₀ → GaloisField M.p M.dQ) → (Fin M.a₀ → GaloisField M.p M.dQ) →
                   GaloisField M.p M.dQ :=
                 fun u v => ∑ i : Fin M.a₀, ∑ j : Fin M.a₀, σ (u i) * eF (Hmat i j) * v j
               IsHermitianForm σ H ∧
               X.map (permCongrHom eA.toEquiv).toMonoidHom =
                 SUV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) H ∧
               (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B),
                 (eA.toEquiv.permCongr gA) ∈ GammaUV (GaloisField M.p M.dQ) _ H ∧
                 ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w)
         | .orth => ∃ Qmat, M.polar.omegaQ = some Qmat ∧
             ∃ Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ),
               (QuadraticMap.polarBilin Q).Nondegenerate ∧
               (∀ u, Q u = ∑ i : Fin M.a₀, ∑ j : Fin M.a₀,
                 if i.1 ≤ j.1 then eF (Qmat i j) * u i * u j else 0) ∧
               X.map (permCongrHom eA.toEquiv).toMonoidHom =
                 OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ∧
               (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B),
                 (eA.toEquiv.permCongr gA) ∈ GammaOV (GaloisField M.p M.dQ) _ Q ∧
                 ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w)) ∧
        ∃ Xtilde : Subgroup (Perm (TensorProduct (GaloisField M.p M.f₀) A B)),
          Xtilde ≤ G₀' ∧ (Xtilde.subgroupOf G₀').Normal ∧
          ∃ ψ : X →* Xtilde, Function.Bijective ψ ∧
            ∀ (x : X) (u : A) (w : B), (ψ x : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) =
              ((x : Perm A) u) ⊗ₜ[GaloisField M.p M.f₀] w

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
