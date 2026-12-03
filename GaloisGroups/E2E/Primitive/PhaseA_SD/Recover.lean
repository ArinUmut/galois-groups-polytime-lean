import Mathlib
import GaloisGroups.E2E.Primitive.PhaseA_SD.Geometry
import GaloisGroups.E2E.Primitive.PolyTools

/-!
# Computable Simple Diagonal (`SD`) Geometry & Group Table Recovery

Provides the computable recovery program `sdRelRecoverP` (usable both over `ℚ` in `PhaseA_SD` and
over relative number fields `F₁` in `PhaseA_TW_HC_CD` regime `CD-2`):

1. Mixed-radix encoding `encodeVec` / `decodeVec` between `(Fin (k - 1) → Fin t)` and `Fin m`
   for `t ^ (k - 1) = m`.
2. Candidate `(t, k)` enumeration (`sdCandidates m`), weight-1 graph construction
   (`sdFilterAdjs`, `buildAdjArr`, `buildNbrsArr`), common-neighbor lines (`lineFromAdj`), and
   unique fourth rectangle corner (`sqFromNbrs`).
3. Pure recovery (`sdTryRecoverPure`): line deduplication at `x₀ = 0`, Hamming-weight rectangle
   transport (`phiAxes`), axis alignment along `L₀` (`align`), and multiplication table recovery
   (`mulT` via `sd_mult_table_recovery_right`).
4. Deterministic verification (`checkGroupTable`, `checkSimpleGroup`, `checkBij`, `checkAdjMatch`)
   and `sdRelRecoverP : ℕ → List GraphData → GProg (Option (SDRecovery m))` with soundness,
   completeness, and polynomial cost bounds.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Pure & Computable Recovery Pipeline (outside `noncomputable section`) -/

section SDRecoverComputable

/-- Wrapper type carrying the recovered finite group `(Fin t, mulT, 0)` without typeclass
diamonds on `Fin t`. -/
@[ext] structure SDCarrier (t : ℕ) where
  val : Fin t
  deriving DecidableEq, Repr

instance instFintypeSDCarrier (t : ℕ) : Fintype (SDCarrier t) :=
  Fintype.ofEquiv (Fin t)
    { toFun := SDCarrier.mk
      invFun := SDCarrier.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

/-- Mixed-radix base-`t` encoding of `Fin d → Fin t` into `ℕ`. -/
def encodeVec (t : ℕ) : (d : ℕ) → (Fin d → Fin t) → ℕ
  | 0, _ => 0
  | d + 1, v => (v 0).1 + t * encodeVec t d (Fin.tail v)

/-- Mixed-radix base-`t` decoding of `ℕ` into `Fin d → Fin t`. -/
def decodeVec (t : ℕ) (ht : 0 < t) : (d : ℕ) → ℕ → (Fin d → Fin t)
  | 0, _ => Fin.elim0
  | d + 1, n => Fin.cons ⟨n % t, Nat.mod_lt n ht⟩ (decodeVec t ht d (n / t))

theorem encodeVec_lt (t : ℕ) (ht : 0 < t) :
    ∀ (d : ℕ) (v : Fin d → Fin t), encodeVec t d v < t ^ d
  | 0, _ => by simp [encodeVec]
  | d + 1, v => by
    simp only [encodeVec]
    have h0 : (v 0).1 < t := (v 0).2
    have ih := encodeVec_lt t ht d (Fin.tail v)
    rw [pow_succ']
    nlinarith

/-- Encode `v : Fin (k - 1) → Fin t` into `Fin m` given `t ^ (k - 1) = m`. -/
def encodeFin (t k m : ℕ) (ht : 0 < t) (hm : t ^ (k - 1) = m)
    (v : Fin (k - 1) → Fin t) : Fin m :=
  ⟨encodeVec t (k - 1) v, hm ▸ encodeVec_lt t ht (k - 1) v⟩

/-- Decode `x : Fin m` into `Fin (k - 1) → Fin t`. -/
def decodeFin (t k m : ℕ) (ht : 0 < t) (x : Fin m) : Fin (k - 1) → Fin t :=
  decodeVec t ht (k - 1) x.1

/-- Hamming weight (number of nonzero coordinates) of `v : Fin d → Fin t`. -/
def vecWeight (t d : ℕ) (ht : 0 < t) (v : Fin d → Fin t) : ℕ :=
  (List.finRange d).countP fun j => decide (v j ≠ ⟨0, ht⟩)

/-- Candidate `(t, k)` pairs with `5 ≤ k ≤ Nat.log 2 m + 1`, `60 ≤ t`, `2 * t < k`, `t ^ (k - 1) = m`. -/
def sdCandidates (m : ℕ) : List (ℕ × ℕ) :=
  let ks := (List.range (Nat.log 2 m + 2)).filter fun k => decide (5 ≤ k)
  ks.flatMap fun k =>
    let ts := (List.range (k / 2 + 1)).filter fun t =>
      decide (60 ≤ t ∧ 2 * t < k ∧ t ^ (k - 1) = m)
    ts.map fun t => (t, k)

/-- Extract adjacency predicates of graphs on `m` vertices whose degree at `0` is `≤ k * (t - 1)`. -/
def sdFilterAdjs (m k t : ℕ) (graphs : List GraphData) : List (Fin m → Fin m → Bool) :=
  graphs.filterMap fun Γ =>
    if hN : Γ.N = m then
      if hm0 : 0 < m then
        let deg0 := (List.finRange m).countP fun v => Γ.adj ⟨0, hN.symm ▸ hm0⟩ (finCongr hN.symm v)
        if deg0 ≤ k * (t - 1) then
          some (fun i j => Γ.adj (finCongr hN.symm i) (finCongr hN.symm j))
        else none
      else none
    else none

/-- Symmetrized irreflexive union adjacency predicate from `adjs`. -/
def sdUnionAdj (m : ℕ) (adjs : List (Fin m → Fin m → Bool)) (i j : Fin m) : Bool :=
  !decide (i = j) && adjs.any fun adj => adj i j || adj j i

/-- Materialize `sdUnionAdj m adjs` into a flat `Array Bool` of length `m * m`. -/
def buildAdjArr (m : ℕ) (hm : 0 < m) (adjs : List (Fin m → Fin m → Bool)) : Array Bool :=
  ((List.finRange (m * m)).map fun idx =>
    sdUnionAdj m adjs ⟨idx.1 / m, Nat.div_lt_of_lt_mul idx.2⟩ ⟨idx.1 % m, Nat.mod_lt idx.1 hm⟩).toArray

/-- Materialize neighbor lists into an `Array (List (Fin m))` of length `m`. -/
def buildNbrsArr (m : ℕ) (adj : Fin m → Fin m → Bool) : Array (List (Fin m)) :=
  ((List.finRange m).map fun i => (List.finRange m).filter (adj i)).toArray

/-- Common-neighbor line `L(x, u) = {x, u} ∪ (N(x) ∩ N(u))` sorted by `Fin.val`. -/
def lineFromAdj (m : ℕ) (adj : Fin m → Fin m → Bool) (x u : Fin m) : List (Fin m) :=
  (List.finRange m).filter fun y => y == x || y == u || (adj x y && adj u y)

/-- Unique fourth rectangle corner `sq(base; y, z)` in `adj` (`O(deg(y))` via `nbrs y`). -/
def sqFromNbrs {m : ℕ} (adj : Fin m → Fin m → Bool) (nbrs : Fin m → List (Fin m))
    (base y z : Fin m) : Option (Fin m) :=
  match (nbrs y).filter fun w => w != base && adj z w with
  | [w] => some w
  | _ => none

/-- Single-step update in Hamming-weight rectangle transport. -/
def fillWeightStep (m k t : ℕ) (ht : 0 < t) (hk : 5 ≤ k) (hm : t ^ (k - 1) = m)
    (adj : Fin m → Fin m → Bool) (nbrs : Fin m → List (Fin m))
    (x₀ : Fin m) (linePts : Fin k → Fin t → Fin m) (w : ℕ)
    (acc : Option (Array (Fin m))) (idx : Fin m) : Option (Array (Fin m)) :=
  match acc with
  | none => none
  | some arr =>
    let v := decodeFin t k m ht idx
    if vecWeight t (k - 1) ht v ≠ w then
      some arr
    else if w = 0 then
      some (arr.set! idx.1 x₀)
    else if w = 1 then
      match (List.finRange (k - 1)).find? fun j => v j != ⟨0, ht⟩ with
      | none => none
      | some j =>
        let j' : Fin k := ⟨j.1 + 1, by omega⟩
        some (arr.set! idx.1 (linePts j' (v j)))
    else
      let nz := (List.finRange (k - 1)).filter fun j => v j != ⟨0, ht⟩
      match nz with
      | j₁ :: j₂ :: _ =>
        let idxBase := encodeFin t k m ht hm fun j =>
          if j = j₁ ∨ j = j₂ then ⟨0, ht⟩ else v j
        let idx1 := encodeFin t k m ht hm fun j =>
          if j = j₂ then ⟨0, ht⟩ else v j
        let idx2 := encodeFin t k m ht hm fun j =>
          if j = j₁ then ⟨0, ht⟩ else v j
        let base := arr.getD idxBase.1 x₀
        let p1 := arr.getD idx1.1 x₀
        let p2 := arr.getD idx2.1 x₀
        match sqFromNbrs adj nbrs base p1 p2 with
        | none => none
        | some pt => some (arr.set! idx.1 pt)
      | _ => none

/-- Build `phiAxesArr : Array (Fin m)` across Hamming weights `w = 0, ..., k - 1`. -/
def buildPhiAxesArr (m k t : ℕ) (ht : 0 < t) (hk : 5 ≤ k) (hm : t ^ (k - 1) = m)
    (adj : Fin m → Fin m → Bool) (nbrs : Fin m → List (Fin m))
    (x₀ : Fin m) (linePts : Fin k → Fin t → Fin m) : Option (Array (Fin m)) :=
  (List.range k).foldl (fun acc w =>
    match acc with
    | none => none
    | some arr => (List.finRange m).foldl
        (fillWeightStep m k t ht hk hm adj nbrs x₀ linePts w) (some arr))
    (some (Array.replicate m x₀))

/-- Invert a bijective `arr : Array (Fin m)` of size `m` into `invArr : Array (Fin m)`. -/
def invertFinArr (m : ℕ) (x₀ : Fin m) (arr : Array (Fin m)) : Array (Fin m) :=
  (List.finRange m).foldl (fun inv idx => inv.set! (arr.getD idx.1 x₀).1 idx)
    (Array.replicate m x₀)

/-- Compute inverse of every element of `Fin t` in `mulT` (`0` on failure). -/
def computeInvArr (t : ℕ) (ht : 0 < t) (mulT : Fin t → Fin t → Fin t) : Array (Fin t) :=
  let e0 : Fin t := ⟨0, ht⟩
  ((List.finRange t).map fun a =>
    ((List.finRange t).find? fun b => mulT a b == e0 && mulT b a == e0).getD e0).toArray

/-- Check group axioms for `(Fin t, mulT, invT)` with identity `0`. -/
def checkGroupTable (t : ℕ) (ht : 0 < t) (mulT : Fin t → Fin t → Fin t)
    (invT : Fin t → Fin t) : Bool :=
  let e0 : Fin t := ⟨0, ht⟩
  let okId := (List.finRange t).all fun a => mulT e0 a == a && mulT a e0 == a
  let okAssoc := (List.finRange t).all fun a =>
    (List.finRange t).all fun b =>
      (List.finRange t).all fun c => mulT (mulT a b) c == mulT a (mulT b c)
  let okInv := (List.finRange t).all fun a => mulT (invT a) a == e0 && mulT a (invT a) == e0
  let okNonab := (List.finRange t).any fun a =>
    (List.finRange t).any fun b => mulT a b != mulT b a
  okId && okAssoc && okInv && okNonab

/-- Add `z` to `(seen, all, newF)` if not yet marked in `seen`. -/
def pushIfUnseen {t : ℕ} (z : Fin t)
    (st : Array Bool × List (Fin t) × List (Fin t)) :
    Array Bool × List (Fin t) × List (Fin t) :=
  if st.1.getD z.1 false then st
  else (st.1.set! z.1 true, z :: st.2.1, z :: st.2.2)

/-- BFS normal closure of `{x}` in `(Fin t, mulT, invT)` (`fuel = t` rounds). -/
def bfsNormalClosure (t : ℕ) (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t) :
    ℕ → List (Fin t) → List (Fin t) → Array Bool → List (Fin t)
  | 0, _, all, _ => all
  | fuel + 1, [], all, _ => all
  | fuel + 1, frontier, all, seen =>
    let st0 : Array Bool × List (Fin t) × List (Fin t) := (seen, all, [])
    let st1 := frontier.foldl (fun st a =>
      let st' := (List.finRange t).foldl (fun st g =>
        pushIfUnseen (mulT (mulT g a) (invT g)) st) st
      let curAll := st'.2.1
      curAll.foldl (fun st b =>
        pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st)) st') st0
    if st1.2.1.length == t then st1.2.1
    else bfsNormalClosure t mulT invT fuel st1.2.2 st1.2.1 st1.1

/-- Check `checkGroupTable` and that every `x ≠ 0` has normal closure equal to all `Fin t`. -/
def checkSimpleGroup (t : ℕ) (ht : 0 < t) (mulT : Fin t → Fin t → Fin t)
    (invT : Fin t → Fin t) : Bool :=
  if !checkGroupTable t ht mulT invT then false
  else
    let e0 : Fin t := ⟨0, ht⟩
    (List.finRange t).all fun x =>
      if x == e0 then true
      else
        let seen0 := ((Array.replicate t false).set! e0.1 true).set! x.1 true
        let res := bfsNormalClosure t mulT invT t [x] [x, e0] seen0
        res.length == t

/-- Check that `phiArr` and `invArr` are mutually inverse arrays of size `m`. -/
def checkBij (m : ℕ) (hm : 0 < m) (phiArr invArr : Array (Fin m)) : Bool :=
  let x₀ : Fin m := ⟨0, hm⟩
  phiArr.size == m && invArr.size == m &&
    (List.finRange m).all fun x =>
      phiArr.getD (invArr.getD x.1 x₀).1 x₀ == x &&
      invArr.getD (phiArr.getD x.1 x₀).1 x₀ == x

/-- Check weight-1 adjacency on normalized vectors `(Fin (k - 1) → Fin t)` for `(mulT, invT)`. -/
def sdAdjVec {k t : ℕ} (hk : 2 ≤ k) (ht : 0 < t)
    (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (v₁ v₂ : Fin (k - 1) → Fin t) : Bool :=
  let diff := (List.finRange (k - 1)).countP fun j => decide (v₁ j ≠ v₂ j)
  if diff == 0 then false
  else if diff == 1 then true
  else
    let j0 : Fin (k - 1) := ⟨0, by omega⟩
    let c := mulT (invT (v₁ j0)) (v₂ j0)
    c != ⟨0, ht⟩ && (List.finRange (k - 1)).all fun j => mulT (v₁ j) c == v₂ j

/-- Check that `adj` matches `sdAdjVec` across all pairs `(x, y) ∈ Fin m × Fin m`. -/
def checkAdjMatch (m k t : ℕ) (hk : 2 ≤ k) (ht : 0 < t) (hm : t ^ (k - 1) = m)
    (invArr : Array (Fin m)) (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (adj : Fin m → Fin m → Bool) : Bool :=
  let x₀ : Fin m := ⟨0, hm ▸ Nat.pow_pos ht⟩
  (List.finRange m).all fun x =>
    let vx := decodeFin t k m ht (invArr.getD x.1 x₀)
    (List.finRange m).all fun y =>
      let vy := decodeFin t k m ht (invArr.getD y.1 x₀)
      adj x y == sdAdjVec hk ht mulT invT vx vy

/-- Recovered Simple Diagonal (`SD`) coordinate and group structure on `Fin m`. -/
structure SDRecovery (m : ℕ) where
  t : ℕ
  k : ℕ
  ht : 60 ≤ t
  hk : 5 ≤ k
  h2tk : 2 * t < k
  hm : t ^ (k - 1) = m
  mulArr : Array (Fin t)
  invArrT : Array (Fin t)
  phiArr : Array (Fin m)
  phiInvArr : Array (Fin m)
namespace SDRecovery

def mulT {m : ℕ} (rec : SDRecovery m) (a b : Fin rec.t) : Fin rec.t :=
  rec.mulArr.getD (a.1 * rec.t + b.1) ⟨0, by have := rec.ht; omega⟩

def invT {m : ℕ} (rec : SDRecovery m) (a : Fin rec.t) : Fin rec.t :=
  rec.invArrT.getD a.1 ⟨0, by have := rec.ht; omega⟩

def phi {m : ℕ} (rec : SDRecovery m) (v : Fin (rec.k - 1) → Fin rec.t) : Fin m :=
  let x₀ : Fin m := ⟨0, rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)⟩
  rec.phiArr.getD (encodeFin rec.t rec.k m (by have := rec.ht; omega) rec.hm v).1 x₀

def phiInv {m : ℕ} (rec : SDRecovery m) (x : Fin m) : Fin (rec.k - 1) → Fin rec.t :=
  let x₀ : Fin m := ⟨0, rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)⟩
  decodeFin rec.t rec.k m (by have := rec.ht; omega) (rec.phiInvArr.getD x.1 x₀)

end SDRecovery

/-- Try recovering `SDRecovery m` from candidate `(t, k)` and materialized `(adj, nbrs)`. -/
def sdTryRecoverPure (m k t : ℕ) (ht : 60 ≤ t) (hk : 5 ≤ k) (h2tk : 2 * t < k)
    (hm : t ^ (k - 1) = m) (adj : Fin m → Fin m → Bool) (nbrs : Fin m → List (Fin m)) :
    Option (SDRecovery m) :=
  let ht0 : 0 < t := by omega
  let hm0 : 0 < m := hm ▸ Nat.pow_pos ht0
  let x₀ : Fin m := ⟨0, hm0⟩
  let uList := nbrs x₀
  if uList.length ≠ k * (t - 1) then none
  else
    let lines0 := dedupFirst (uList.map (lineFromAdj m adj x₀))
    if hlen : lines0.length ≠ k then none
    else if !lines0.all (fun L => L.length == t && x₀ ∈ L) then none
    else
      let linePts : Fin k → Fin t → Fin m := fun j a =>
        let L := lines0.get ⟨j.1, by omega⟩
        let pts := x₀ :: L.filter (· != x₀)
        pts.getD a.1 x₀
      match buildPhiAxesArr m k t ht0 hk hm adj nbrs x₀ linePts with
      | none => none
      | some phiAxesArr =>
        let invAxesArr := invertFinArr m x₀ phiAxesArr
        if !checkBij m hm0 phiAxesArr invAxesArr then none
        else
          let alignFn : Fin (k - 1) → Fin t → Fin t := fun j a =>
            let qa := linePts ⟨0, by omega⟩ a
            let va := decodeFin t k m ht0 (invAxesArr.getD qa.1 x₀)
            va j
          let phiArr : Array (Fin m) :=
            ((List.finRange m).map fun idx =>
              let w := decodeFin t k m ht0 idx
              let v := fun j => alignFn j (w j)
              phiAxesArr.getD (encodeFin t k m ht0 hm v).1 x₀).toArray
          let phiInvArr := invertFinArr m x₀ phiArr
          if !checkBij m hm0 phiArr phiInvArr then none
          else
            let phiInvFn : Fin m → Fin (k - 1) → Fin t := fun x =>
              decodeFin t k m ht0 (phiInvArr.getD x.1 x₀)
            let j0 : Fin (k - 1) := ⟨0, by omega⟩
            let j1 : Fin (k - 1) := ⟨1, by omega⟩
            let j2 : Fin (k - 1) := ⟨2, by omega⟩
            let e0 : Fin t := ⟨0, ht0⟩
            let mulT : Fin t → Fin t → Fin t := fun b a =>
              if b == e0 then a
              else if a == e0 then b
              else
                let y := phiArr.getD (encodeFin t k m ht0 hm fun j => if j == j0 then b else e0).1 x₀
                let linesY := dedupFirst ((nbrs y).map (lineFromAdj m adj y))
                match linesY.find? fun L => L.any fun z =>
                    let vz := phiInvFn z
                    vz j1 == vz j2 && vz j1 != e0 with
                | none => e0
                | some L =>
                  match L.find? fun z => phiInvFn z j1 == a with
                  | none => e0
                  | some z => phiInvFn z j0
            let mulArr : Array (Fin t) :=
              ((List.finRange (t * t)).map fun idx =>
                mulT ⟨idx.1 / t, Nat.div_lt_of_lt_mul idx.2⟩ ⟨idx.1 % t, Nat.mod_lt idx.1 ht0⟩).toArray
            let mulT' : Fin t → Fin t → Fin t := fun a b => mulArr.getD (a.1 * t + b.1) e0
            let invArrT := computeInvArr t ht0 mulT'
            let invT' : Fin t → Fin t := fun a => invArrT.getD a.1 e0
            if !checkSimpleGroup t ht0 mulT' invT' then none
            else if !checkAdjMatch m k t (by omega) ht0 hm phiInvArr mulT' invT' adj then none
            else some ⟨t, k, ht, hk, h2tk, hm, mulArr, invArrT, phiArr, phiInvArr⟩

/-- Recover an `SDRecovery m` from symmetrized 2-orbital graphs `graphs` on `Fin m`
(usable both over `ℚ` in `PhaseA_SD` and over `F₁` in `PhaseA_TW_HC_CD` regime `CD-2`).

Uncharged local steps:
* `sdCandidates m`: enumerating `O((log m)^2)` pairs `(t, k)` (`60 ≤ t`, `2t < k`, `t^(k-1) = m`);
* `sdFilterAdjs`, `buildAdjArr`, `buildNbrsArr`: `O(|graphs| · m^2)` graph materialization;
* `sdTryRecoverPure`: line extraction, Hamming-weight transport, alignment, `mulT` recovery,
  `checkSimpleGroup`, `checkBij`, and `checkAdjMatch` (`O(m^2 log m)`), all charged via
  `stepsLinP` per candidate `(t, k)`. -/
def sdRelRecoverP (m : ℕ) (graphs : List GraphData) : GProg (Option (SDRecovery m)) :=
  (sdCandidates m).foldlM (fun acc (t, k) =>
    match acc with
    | some _ => pure acc
    | none =>
      if h : 60 ≤ t ∧ 5 ≤ k ∧ 2 * t < k ∧ t ^ (k - 1) = m then do
        let hm0 : 0 < m := h.2.2.2 ▸ Nat.pow_pos (by omega)
        stepsLinP (graphs.length * (m * m + 1) + m * m * (k + 1) + t ^ 4 + 1)
        let adjs := sdFilterAdjs m k t graphs
        let adjArr := buildAdjArr m hm0 adjs
        let adj : Fin m → Fin m → Bool := fun i j => adjArr.getD (i.1 * m + j.1) false
        let nbrsArr := buildNbrsArr m adj
        let nbrs : Fin m → List (Fin m) := fun i => nbrsArr.getD i.1 []
        pure (sdTryRecoverPure m k t h.1 h.2.1 h.2.2.1 h.2.2.2 adj nbrs)
      else pure none) none

section ComputabilityChecks

#assert_computable encodeVec decodeVec encodeFin decodeFin vecWeight sdCandidates
  sdFilterAdjs sdUnionAdj buildAdjArr buildNbrsArr lineFromAdj sqFromNbrs
  fillWeightStep buildPhiAxesArr invertFinArr computeInvArr checkGroupTable
  pushIfUnseen bfsNormalClosure checkSimpleGroup checkBij sdAdjVec checkAdjMatch
  sdTryRecoverPure sdRelRecoverP

end ComputabilityChecks

end SDRecoverComputable

noncomputable section

/-! ## 2. Vector Encoding, Array Materialization, and Group Soundness -/

section VectorAndArrayLemmas

theorem decodeVec_encodeVec (t : ℕ) (ht : 0 < t) :
    ∀ (d : ℕ) (v : Fin d → Fin t), decodeVec t ht d (encodeVec t d v) = v
  | 0, v => by ext i; exact Fin.elim0 i
  | d + 1, v => by
    simp only [encodeVec, decodeVec]
    have h0 : (v 0).1 < t := (v 0).2
    have hmod : ((v 0).1 + t * encodeVec t d (Fin.tail v)) % t = (v 0).1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : ((v 0).1 + t * encodeVec t d (Fin.tail v)) / t = encodeVec t d (Fin.tail v) := by
      rw [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt h0, zero_add]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [hmod]
    · intro j
      simp only [Fin.cons_succ, hdiv, decodeVec_encodeVec t ht d (Fin.tail v)]
      rfl

theorem encodeVec_decodeVec (t : ℕ) (ht : 0 < t) :
    ∀ (d n : ℕ), n < t ^ d → encodeVec t d (decodeVec t ht d n) = n
  | 0, n, hn => by simp at hn; subst hn; rfl
  | d + 1, n, hn => by
    simp only [decodeVec, encodeVec, Fin.cons_zero, Fin.tail_cons]
    have hdiv : n / t < t ^ d := by
      rw [pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul hn
    rw [encodeVec_decodeVec t ht d (n / t) hdiv]
    exact Nat.mod_add_div n t

theorem encodeFin_bij (t k m : ℕ) (ht : 0 < t) (hm : t ^ (k - 1) = m) :
    Function.Bijective (encodeFin t k m ht hm) := by
  refine ⟨fun v₁ v₂ h => ?_, fun x => ?_⟩
  · have hv : encodeVec t (k - 1) v₁ = encodeVec t (k - 1) v₂ := congrArg Fin.val h
    have h1 := decodeVec_encodeVec t ht (k - 1) v₁
    have h2 := decodeVec_encodeVec t ht (k - 1) v₂
    rw [hv] at h1
    exact h1.symm.trans h2
  · refine ⟨decodeFin t k m ht x, Fin.ext ?_⟩
    exact encodeVec_decodeVec t ht (k - 1) x.1 (hm ▸ x.2)

theorem decodeFin_encodeFin (t k m : ℕ) (ht : 0 < t) (hm : t ^ (k - 1) = m)
    (v : Fin (k - 1) → Fin t) :
    decodeFin t k m ht (encodeFin t k m ht hm v) = v :=
  decodeVec_encodeVec t ht (k - 1) v

theorem encodeFin_decodeFin (t k m : ℕ) (ht : 0 < t) (hm : t ^ (k - 1) = m) (x : Fin m) :
    encodeFin t k m ht hm (decodeFin t k m ht x) = x :=
  Fin.ext (encodeVec_decodeVec t ht (k - 1) x.1 (hm ▸ x.2))

theorem array_getD_eq_getElem_of_lt {α : Type*} (a : Array α) (d : α) {i : ℕ} (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem array_getD_set!_self {α : Type*} (a : Array α) (d v : α) {i : ℕ}
    (hi : i < a.size) :
    (a.set! i v).getD i d = v := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.set!, Array.setIfInBounds, hi]
  rw [array_getD_eq_getElem_of_lt _ _ (hsz ▸ hi)]
  simp [Array.set!, Array.setIfInBounds, hi]

private theorem array_getD_set!_ne {α : Type*} (a : Array α) (d v : α) {i j : ℕ}
    (hi : i < a.size) (hj : j < a.size) (hne : i ≠ j) :
    (a.set! i v).getD j d = a.getD j d := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.set!, Array.setIfInBounds, hi]
  rw [array_getD_eq_getElem_of_lt _ _ (hsz ▸ hj), array_getD_eq_getElem_of_lt _ _ hj]
  simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte, Array.getElem_set, hne, ↓reduceIte]

theorem buildAdjArr_size (m : ℕ) (hm : 0 < m) (adjs : List (Fin m → Fin m → Bool)) :
    (buildAdjArr m hm adjs).size = m * m := by
  simp [buildAdjArr]

theorem buildAdjArr_getD (m : ℕ) (hm : 0 < m) (adjs : List (Fin m → Fin m → Bool))
    (i j : Fin m) :
    (buildAdjArr m hm adjs).getD (i.1 * m + j.1) false = sdUnionAdj m adjs i j := by
  have hlt : i.1 * m + j.1 < m * m := by
    have hi : i.1 ≤ m - 1 := Nat.le_pred_of_lt i.2
    calc i.1 * m + j.1 < i.1 * m + m := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
  have hsz : (buildAdjArr m hm adjs).size = m * m := buildAdjArr_size m hm adjs
  rw [array_getD_eq_getElem_of_lt _ _ (by omega)]
  simp only [buildAdjArr, List.getElem_toArray, List.getElem_map, List.getElem_finRange]
  have hdiv : (i.1 * m + j.1) / m = i.1 := by
    rw [Nat.add_comm (i.1 * m) j.1, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
  have hmod : (i.1 * m + j.1) % m = j.1 := by
    rw [Nat.add_comm (i.1 * m) j.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  exact congrArg₂ (sdUnionAdj m adjs) (Fin.ext hdiv) (Fin.ext hmod)

theorem buildNbrsArr_size (m : ℕ) (adj : Fin m → Fin m → Bool) :
    (buildNbrsArr m adj).size = m := by
  simp [buildNbrsArr]

theorem mem_buildNbrsArr_getD {m : ℕ} (adj : Fin m → Fin m → Bool) (i j : Fin m) :
    j ∈ (buildNbrsArr m adj).getD i.1 [] ↔ adj i j = true := by
  rw [array_getD_eq_getElem_of_lt _ _ (by rw [buildNbrsArr_size]; exact i.2)]
  simp [buildNbrsArr]

theorem nodup_buildNbrsArr_getD {m : ℕ} (adj : Fin m → Fin m → Bool) (i : Fin m) :
    ((buildNbrsArr m adj).getD i.1 []).Nodup := by
  rw [array_getD_eq_getElem_of_lt _ _ (by rw [buildNbrsArr_size]; exact i.2)]
  simp only [buildNbrsArr, List.getElem_toArray, List.getElem_map, List.getElem_finRange]
  exact (List.nodup_finRange m).filter _

theorem mem_lineFromAdj {m : ℕ} (adj : Fin m → Fin m → Bool) (x u y : Fin m) :
    y ∈ lineFromAdj m adj x u ↔ y = x ∨ y = u ∨ (adj x y = true ∧ adj u y = true) := by
  simp [lineFromAdj, Bool.or_eq_true, Bool.and_eq_true, or_assoc]

theorem nodup_lineFromAdj {m : ℕ} (adj : Fin m → Fin m → Bool) (x u : Fin m) :
    (lineFromAdj m adj x u).Nodup :=
  (List.nodup_finRange m).filter _

end VectorAndArrayLemmas

/-! ## 3. Soundness of `SDRecovery` and `sdRelRecoverP` -/

section RecoverSoundness

private theorem foldl_invertFinArr_aux {m : ℕ} (x₀ : Fin m) (arr : Array (Fin m))
    (l : List (Fin m)) (hl : l.Nodup) (inv : Array (Fin m)) (hsz : inv.size = m)
    (hinj : ∀ j₁ ∈ l, ∀ j₂ ∈ l, arr.getD j₁.1 x₀ = arr.getD j₂.1 x₀ → j₁ = j₂) :
    let res := l.foldl (fun inv idx => inv.set! (arr.getD idx.1 x₀).1 idx) inv
    res.size = m ∧
    (∀ i ∈ l, res.getD (arr.getD i.1 x₀).1 x₀ = i) ∧
    (∀ y : Fin m, (∀ j ∈ l, arr.getD j.1 x₀ ≠ y) → res.getD y.1 x₀ = inv.getD y.1 x₀) := by
  induction l generalizing inv with
  | nil =>
    refine ⟨hsz, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    have ha_not : a ∉ t := (List.nodup_cons.1 hl).1
    have ht_nd : t.Nodup := (List.nodup_cons.1 hl).2
    let inv' := inv.set! (arr.getD a.1 x₀).1 a
    have hsz' : inv'.size = m := by simp [inv', hsz]
    have hinj' : ∀ j₁ ∈ t, ∀ j₂ ∈ t, arr.getD j₁.1 x₀ = arr.getD j₂.1 x₀ → j₁ = j₂ :=
      fun j₁ hj₁ j₂ hj₂ => hinj j₁ (List.mem_cons_of_mem a hj₁) j₂ (List.mem_cons_of_mem a hj₂)
    obtain ⟨h1, h2, h3⟩ := ih ht_nd inv' hsz' hinj'
    refine ⟨h1, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi_t
      · rw [h3 (arr.getD i.1 x₀)]
        · have hlt : (arr.getD i.1 x₀).1 < inv.size := by rw [hsz]; exact (arr.getD i.1 x₀).2
          exact array_getD_set!_self inv x₀ i hlt
        · intro j hj heq
          exact ha_not ((hinj j (List.mem_cons_of_mem i hj) i List.mem_cons_self heq) ▸ hj)
      · exact h2 i hi_t
    · intro y hy
      rw [h3 y (fun j hj => hy j (List.mem_cons_of_mem a hj))]
      have hne : (arr.getD a.1 x₀).1 ≠ y.1 := fun h =>
        hy a List.mem_cons_self (Fin.ext h)
      have hlt1 : (arr.getD a.1 x₀).1 < inv.size := by rw [hsz]; exact (arr.getD a.1 x₀).2
      have hlt2 : y.1 < inv.size := by rw [hsz]; exact y.2
      exact array_getD_set!_ne inv x₀ a hlt1 hlt2 hne

theorem invertFinArr_spec {m : ℕ} (x₀ : Fin m) (arr : Array (Fin m))
    (hinj : Function.Injective fun i : Fin m => arr.getD i.1 x₀) :
    (invertFinArr m x₀ arr).size = m ∧
    ∀ i : Fin m, (invertFinArr m x₀ arr).getD (arr.getD i.1 x₀).1 x₀ = i := by
  have h := foldl_invertFinArr_aux x₀ arr (List.finRange m) (List.nodup_finRange m)
    (Array.replicate m x₀) (by simp) (fun j₁ _ j₂ _ h => hinj h)
  exact ⟨h.1, fun i => h.2.1 i (List.mem_finRange i)⟩

theorem checkBij_spec {m : ℕ} (hm : 0 < m) {phiArr invArr : Array (Fin m)}
    (h : checkBij m hm phiArr invArr = true) :
    let x₀ : Fin m := ⟨0, hm⟩
    phiArr.size = m ∧ invArr.size = m ∧
    (∀ x : Fin m, phiArr.getD (invArr.getD x.1 x₀).1 x₀ = x ∧
                 invArr.getD (phiArr.getD x.1 x₀).1 x₀ = x) := by
  simp only [checkBij, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun x => h.2 x (List.mem_finRange x)⟩

/-- Construct `Group (SDCarrier t)` from verified `checkGroupTable`. -/
def sdGroupOfTable (t : ℕ) (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) : Group (SDCarrier t) := by
  have hchk' := hchk
  simp only [checkGroupTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    bne_iff_ne] at hchk'
  obtain ⟨⟨⟨hid, hassoc⟩, hinv⟩, _⟩ := hchk'
  exact
    { mul := fun a b => ⟨mulT a.1 b.1⟩
      mul_assoc := fun a b c => SDCarrier.ext
        (hassoc a.1 (List.mem_finRange _) b.1 (List.mem_finRange _) c.1 (List.mem_finRange _))
      one := ⟨⟨0, ht0⟩⟩
      one_mul := fun a => SDCarrier.ext (hid a.1 (List.mem_finRange _)).1
      mul_one := fun a => SDCarrier.ext (hid a.1 (List.mem_finRange _)).2
      inv := fun a => ⟨invT a.1⟩
      inv_mul_cancel := fun a => SDCarrier.ext (hinv a.1 (List.mem_finRange _)).1 }

theorem checkGroupTable_nonab (t : ℕ) (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t)
    (invT : Fin t → Fin t) (hchk : checkGroupTable t ht0 mulT invT = true) :
    ∃ a b : Fin t, mulT a b ≠ mulT b a := by
  simp only [checkGroupTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    bne_iff_ne] at hchk
  obtain ⟨⟨⟨-, -⟩, -⟩, a, _, b, _, hab⟩ := hchk
  exact ⟨a, b, hab⟩

private theorem pushIfUnseen_inv {t : ℕ} (ht0 : 0 < t) (mulT : Fin t → Fin t → Fin t)
    (invT : Fin t → Fin t) (hchk : checkGroupTable t ht0 mulT invT = true) :
    letI := sdGroupOfTable t ht0 mulT invT hchk
    ∀ (N : Subgroup (SDCarrier t)) (z : Fin t), SDCarrier.mk z ∈ N →
      ∀ (st : Array Bool × List (Fin t) × List (Fin t)),
        st.1.size = t → st.2.1.Nodup →
        (∀ w : Fin t, st.1.getD w.1 false = true ↔ w ∈ st.2.1) →
        (∀ w ∈ st.2.1, SDCarrier.mk w ∈ N) →
        let st' := pushIfUnseen z st
        st'.1.size = t ∧
        st'.2.1.Nodup ∧
        (∀ w : Fin t, st'.1.getD w.1 false = true ↔ w ∈ st'.2.1) ∧
        (∀ w ∈ st'.2.1, SDCarrier.mk w ∈ N) := by
  letI := sdGroupOfTable t ht0 mulT invT hchk
  intro N z hz st hsz hnd hseen hN
  unfold pushIfUnseen
  split_ifs with hget
  · exact ⟨hsz, hnd, hseen, hN⟩
  · have hz_not : z ∉ st.2.1 := fun hm => hget ((hseen z).2 hm)
    refine ⟨by simp [hsz], List.nodup_cons.2 ⟨hz_not, hnd⟩, fun w => ?_, fun w hw => ?_⟩
    · simp only [List.mem_cons]
      have hltz : z.1 < st.1.size := Nat.lt_of_lt_of_eq z.2 hsz.symm
      by_cases hwz : w = z
      · rw [hwz, array_getD_set!_self st.1 false true hltz]
        simp
      · have hne : z.1 ≠ w.1 := fun h => hwz (Fin.ext h.symm)
        have hltw : w.1 < st.1.size := Nat.lt_of_lt_of_eq w.2 hsz.symm
        have hgetw : (st.1.set! z.1 true).getD w.1 false = st.1.getD w.1 false :=
          array_getD_set!_ne st.1 false true hltz hltw hne
        rw [hgetw, hseen w]
        exact ⟨Or.inr, fun h => h.elim (fun he => absurd he hwz) id⟩
    · rcases List.mem_cons.1 hw with rfl | hw'
      · exact hz
      · exact hN w hw'

private theorem bfsNormalClosure_inv {t : ℕ} (ht0 : 0 < t)
    (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true) :
    letI := sdGroupOfTable t ht0 mulT invT hchk
    ∀ (N : Subgroup (SDCarrier t)), N.Normal →
      ∀ fuel frontier all seen,
        seen.size = t →
        all.Nodup →
        (∀ w : Fin t, seen.getD w.1 false = true ↔ w ∈ all) →
        (∀ w ∈ all, SDCarrier.mk w ∈ N) →
        (∀ w ∈ frontier, SDCarrier.mk w ∈ N) →
        let res := bfsNormalClosure t mulT invT fuel frontier all seen
        res.Nodup ∧ (∀ w ∈ res, SDCarrier.mk w ∈ N) := by
  letI := sdGroupOfTable t ht0 mulT invT hchk
  intro N hNorm fuel
  induction fuel with
  | zero =>
    intro frontier all seen _ hnd _ hN _
    exact ⟨hnd, hN⟩
  | succ fuel ih =>
    intro frontier all seen hsz hnd hseen hN hFr
    cases frontier with
    | nil => exact ⟨hnd, hN⟩
    | cons a0 as =>
      simp only [bfsNormalClosure]
      let Inv (st : Array Bool × List (Fin t) × List (Fin t)) : Prop :=
        st.1.size = t ∧ st.2.1.Nodup ∧ (∀ w : Fin t, st.1.getD w.1 false = true ↔ w ∈ st.2.1) ∧
        (∀ w ∈ st.2.1, SDCarrier.mk w ∈ N) ∧ (∀ w ∈ st.2.2, SDCarrier.mk w ∈ N)
      have hpush : ∀ z : Fin t, SDCarrier.mk z ∈ N → ∀ st, Inv st → Inv (pushIfUnseen z st) := by
        intro z hz st hst
        obtain ⟨h1, h2, h3, h4, h5⟩ := hst
        have hp := pushIfUnseen_inv ht0 mulT invT hchk N z hz st h1 h2 h3 h4
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, fun w hw => ?_⟩
        unfold pushIfUnseen at hw
        split_ifs at hw
        · exact h5 w hw
        · rcases List.mem_cons.1 hw with rfl | hw'
          · exact hz
          · exact h5 w hw'
      have hstep : ∀ st, Inv st → ∀ a ∈ (a0 :: as),
          Inv (let st' := (List.finRange t).foldl (fun st g =>
                pushIfUnseen (mulT (mulT g a) (invT g)) st) st
              let curAll := st'.2.1
              curAll.foldl (fun st b =>
                pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st)) st') := by
        intro st hst a ha
        have haN : SDCarrier.mk a ∈ N := hFr a ha
        have hst' : Inv ((List.finRange t).foldl (fun st g =>
              pushIfUnseen (mulT (mulT g a) (invT g)) st) st) := by
          refine List.foldlRecOn (motive := Inv) (List.finRange t) _ hst fun st1 hst1 g _ => ?_
          refine hpush (mulT (mulT g a) (invT g)) ?_ st1 hst1
          have hc : (⟨g⟩ : SDCarrier t) * ⟨a⟩ * (⟨g⟩ : SDCarrier t)⁻¹ ∈ N :=
            hNorm.conj_mem _ haN _
          exact hc
        refine List.foldlRecOn (motive := Inv) _ _ hst' fun st1 hst1 b hb => ?_
        have hbN : SDCarrier.mk b ∈ N := hst'.2.2.2.1 b hb
        refine hpush _ (N.mul_mem hbN haN) _ (hpush _ (N.mul_mem haN hbN) _ hst1)
      have hst1 : Inv ((a0 :: as).foldl (fun st a =>
            let st' := (List.finRange t).foldl (fun st g =>
              pushIfUnseen (mulT (mulT g a) (invT g)) st) st
            let curAll := st'.2.1
            curAll.foldl (fun st b =>
              pushIfUnseen (mulT b a) (pushIfUnseen (mulT a b) st)) st') (seen, all, [])) :=
        List.foldlRecOn _ _ ⟨hsz, hnd, hseen, hN, fun _ h => absurd h List.not_mem_nil⟩ hstep
      split_ifs
      · exact ⟨hst1.2.1, hst1.2.2.2.1⟩
      · exact ih _ _ _ hst1.1 hst1.2.1 hst1.2.2.1 hst1.2.2.2.1 hst1.2.2.2.2

theorem checkSimpleGroup_spec {t : ℕ} (ht0 : 0 < t)
    {mulT : Fin t → Fin t → Fin t} {invT : Fin t → Fin t}
    (hchk : checkSimpleGroup t ht0 mulT invT = true) :
    ∃ htab : checkGroupTable t ht0 mulT invT = true,
      let _ := sdGroupOfTable t ht0 mulT invT htab
      IsSimpleGroup (SDCarrier t) ∧ ∃ a b : SDCarrier t, a * b ≠ b * a := by
  have htab : checkGroupTable t ht0 mulT invT = true := by
    by_contra h
    simp [checkSimpleGroup, h] at hchk
  refine ⟨htab, ?_⟩
  letI := sdGroupOfTable t ht0 mulT invT htab
  obtain ⟨a, b, hab⟩ := checkGroupTable_nonab t ht0 mulT invT htab
  have hnonab : ∃ a b : SDCarrier t, a * b ≠ b * a :=
    ⟨⟨a⟩, ⟨b⟩, fun h => hab (congrArg SDCarrier.val h)⟩
  have hnt : Nontrivial (SDCarrier t) :=
    ⟨⟨⟨a⟩, ⟨b⟩, fun h => hab (congrArg SDCarrier.val (show (⟨a⟩ : SDCarrier t) * ⟨b⟩ = ⟨b⟩ * ⟨a⟩ by rw [h]))⟩⟩
  refine ⟨⟨fun N hNorm => ?_⟩, hnonab⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ x : SDCarrier t, x ∈ N ∧ x ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hbot (eq_bot_iff.2 fun y hy => hall y hy)
    obtain ⟨x, hxN, hxne⟩ := hex
    have hsim := hchk
    simp only [checkSimpleGroup, htab, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true] at hsim
    have hxf : x.1 ∈ List.finRange t := List.mem_finRange x.1
    have hrx := hsim x.1 hxf
    have hxne0 : x.1 ≠ ⟨0, ht0⟩ := fun h => hxne (SDCarrier.ext h)
    simp only [beq_iff_eq, hxne0, ↓reduceIte] at hrx
    let e0 : Fin t := ⟨0, ht0⟩
    let seen0 := ((Array.replicate t false).set! e0.1 true).set! x.1 true
    have hseen0_sz : seen0.size = t := by simp [seen0]
    have hseen0_get : ∀ w : Fin t, seen0.getD w.1 false = true ↔ w ∈ [x.1, e0] := by
      intro w
      let s0 := Array.replicate t false
      have hs0 : s0.size = t := by simp [s0]
      let s1 := s0.set! e0.1 true
      have hs1 : s1.size = t := by simp [s1, hs0]
      have hs0_w : w.1 < s0.size := Nat.lt_of_lt_of_eq w.2 hs0.symm
      have hs0_e0 : e0.1 < s0.size := Nat.lt_of_lt_of_eq e0.2 hs0.symm
      have hs1_x : x.1.1 < s1.size := Nat.lt_of_lt_of_eq x.1.2 hs1.symm
      have hs1_w : w.1 < s1.size := Nat.lt_of_lt_of_eq w.2 hs1.symm
      simp only [List.mem_cons]
      by_cases hwx : w = x.1
      · rw [hwx]
        change (s1.set! x.1.1 true).getD x.1.1 false = true ↔ _
        rw [array_getD_set!_self s1 false true hs1_x]
        simp
      · have hne1 : x.1.1 ≠ w.1 := fun h => hwx (Fin.ext h.symm)
        have hg1 : seen0.getD w.1 false = s1.getD w.1 false :=
          array_getD_set!_ne s1 false true hs1_x hs1_w hne1
        rw [hg1]
        by_cases hwe : w = e0
        · rw [hwe]
          change (s0.set! e0.1 true).getD e0.1 false = true ↔ _
          rw [array_getD_set!_self s0 false true hs0_e0]
          simp [hwx]
        · have hne2 : e0.1 ≠ w.1 := fun h => hwe (Fin.ext h.symm)
          have hg2 : s1.getD w.1 false = s0.getD w.1 false :=
            array_getD_set!_ne s0 false true hs0_e0 hs0_w hne2
          rw [hg2]
          simp [s0, Array.getD, hs0_w, hwx, hwe]
    have hx_ne_e0 : x.1 ≠ e0 := hxne0
    have hres := bfsNormalClosure_inv ht0 mulT invT htab N hNorm t [x.1] [x.1, e0] seen0
      hseen0_sz (by simp [hx_ne_e0]) hseen0_get
      (fun w hw => by
        rcases List.mem_cons.1 hw with rfl | hw'
        · exact hxN
        · rw [List.mem_singleton.1 hw']; exact N.one_mem)
      (fun w hw => by rw [List.mem_singleton.1 hw]; exact hxN)
    have hlen : (bfsNormalClosure t mulT invT t [x.1] [x.1, e0] seen0).length = t := by
      simpa [seen0, e0] using hrx
    rw [eq_top_iff]
    intro y _
    have hcard_univ : (bfsNormalClosure t mulT invT t [x.1] [x.1, e0] seen0).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hres.1, hlen, Fintype.card_fin]
    have hy_mem : y.1 ∈ bfsNormalClosure t mulT invT t [x.1] [x.1, e0] seen0 := by
      rw [← List.mem_toFinset, hcard_univ]; exact Finset.mem_univ _
    exact hres.2 y.1 hy_mem

theorem sdAdjVec_iff_sdAdj {k t : ℕ} (hk : 3 ≤ k) (ht0 : 0 < t)
    (mulT : Fin t → Fin t → Fin t) (invT : Fin t → Fin t)
    (hchk : checkGroupTable t ht0 mulT invT = true)
    (vx vy : Fin (k - 1) → Fin t) :
    letI := sdGroupOfTable t ht0 mulT invT hchk
    let vx' : Fin (k - 1) → SDCarrier t := fun j => ⟨vx j⟩
    let vy' : Fin (k - 1) → SDCarrier t := fun j => ⟨vy j⟩
    sdAdjVec (by omega) ht0 mulT invT vx vy = true ↔
      sdAdj ((diagSpaceEquiv (SDCarrier t) k (by omega)).symm vx')
            ((diagSpaceEquiv (SDCarrier t) k (by omega)).symm vy') := by
  letI := sdGroupOfTable t ht0 mulT invT hchk
  intro vx' vy'
  let q1 := (diagSpaceEquiv (SDCarrier t) k (by omega)).symm vx'
  let q2 := (diagSpaceEquiv (SDCarrier t) k (by omega)).symm vy'
  change sdAdjVec (by omega) ht0 mulT invT vx vy = true ↔ sdAdj q1 q2
  let diff := (List.finRange (k - 1)).countP fun j => decide (vx j ≠ vy j)
  have hdiff0 : diff = 0 ↔ vx = vy := by
    simp only [diff, List.countP_eq_zero, List.mem_finRange, true_imp_iff, decide_eq_true_eq, not_not]
    exact ⟨fun h => funext h, fun h j => congrFun h j⟩
  have hq_eq : q1 = q2 ↔ vx = vy := by
    constructor
    · intro h
      have h' := congrArg (diagSpaceEquiv (SDCarrier t) k (by omega)) h
      simp only [q1, q2, Equiv.apply_symm_apply] at h'
      funext j; exact congrArg SDCarrier.val (congrFun h' j)
    · intro h; subst h; rfl
  by_cases heq : vx = vy
  · have hd0 : (List.finRange (k - 1)).countP (fun j => decide (vx j ≠ vy j)) = 0 := hdiff0.2 heq
    have h1 : q1 = q2 := hq_eq.2 heq
    simp only [sdAdjVec, hd0, beq_self_eq_true, ↓reduceIte, h1, sdAdj_irrefl, Bool.false_eq_true]
  · have hqne : q1 ≠ q2 := fun h => heq (hq_eq.1 h)
    have hdne0 : diff ≠ 0 := fun h => heq (hdiff0.1 h)
    by_cases hd1 : diff = 1
    · have hex : ∃! j : Fin (k - 1), vx j ≠ vy j := by
        have hc : ((List.finRange (k - 1)).filter fun j => decide (vx j ≠ vy j)).length = 1 := by
          rw [← List.countP_eq_length_filter]; exact hd1
        obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 hc
        refine ⟨j, ?_, fun j' hj' => ?_⟩
        · have hm := List.mem_filter.mp (hj ▸ List.mem_cons_self)
          exact of_decide_eq_true hm.2
        · have hm : j' ∈ [j] := hj ▸ List.mem_filter.2 ⟨List.mem_finRange j', decide_eq_true hj'⟩
          exact List.mem_singleton.1 hm
      obtain ⟨j, hjne, hjuniq⟩ := hex
      have hline : q2 ∈ sdLine q1 ⟨j.1 + 1, by omega⟩ := by
        change (⟦fun u => if h : u.1 = 0 then (1 : SDCarrier t) else vy' ⟨u.1 - 1, by omega⟩⟧ :
            DiagSpace (SDCarrier t) k) ∈
          sdLine (⟦fun u => if h : u.1 = 0 then (1 : SDCarrier t) else vx' ⟨u.1 - 1, by omega⟩⟧)
            ⟨j.1 + 1, by omega⟩
        rw [sdLine_mk]
        refine ⟨(vx' j)⁻¹ * vy' j, ?_⟩
        congr 1; funext u
        by_cases hu0 : u.1 = 0
        · simp [hu0, coordElem, show u ≠ ⟨j.1 + 1, by omega⟩ from fun h => by simp [h] at hu0]
        · by_cases huj : u = ⟨j.1 + 1, by omega⟩
          · subst huj
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel, Fin.eta, coordElem_apply_self]
            exact (mul_inv_cancel_left (vx' j) (vy' j)).symm
          · have hu_pos : 0 < u.1 := Nat.pos_of_ne_zero hu0
            have hju : (⟨u.1 - 1, by omega⟩ : Fin (k - 1)) ≠ j := fun h =>
              huj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; show u.1 = j.1 + 1; omega))
            have hvy_eq : vx ⟨u.1 - 1, by omega⟩ = vy ⟨u.1 - 1, by omega⟩ := by
              by_contra hc; exact hju (hjuniq _ hc)
            simp [hu0, huj, coordElem, vx', vy', hvy_eq]
      have h0f : ((List.finRange (k - 1)).countP (fun j => decide (vx j ≠ vy j)) == 0) = false :=
        beq_false_of_ne hdne0
      have h1t : ((List.finRange (k - 1)).countP (fun j => decide (vx j ≠ vy j)) == 1) = true :=
        beq_iff_eq.2 hd1
      simp only [sdAdjVec, h0f, h1t, Bool.false_eq_true, ↓reduceIte, true_iff]
      exact ⟨hqne, ⟨j.1 + 1, by omega⟩, hline⟩
    · have hline_iff : ∀ j : Fin (k - 1), q2 ∉ sdLine q1 ⟨j.1 + 1, by omega⟩ := by
        intro j hm
        change (⟦fun u => if h : u.1 = 0 then (1 : SDCarrier t) else vy' ⟨u.1 - 1, by omega⟩⟧ :
            DiagSpace (SDCarrier t) k) ∈
          sdLine (⟦fun u => if h : u.1 = 0 then (1 : SDCarrier t) else vx' ⟨u.1 - 1, by omega⟩⟧)
            ⟨j.1 + 1, by omega⟩ at hm
        rw [sdLine_mk] at hm
        obtain ⟨c, hc⟩ := hm
        rw [diagSpace_mk_eq_mk_iff] at hc
        obtain ⟨d, hd⟩ := hc
        have hd0 : d = 1 := by
          have h0 := hd ⟨0, by omega⟩
          simpa [coordElem] using h0.symm
        have hother : ∀ i : Fin (k - 1), i ≠ j → vx i = vy i := by
          intro i hij
          have hi := hd ⟨i.1 + 1, by omega⟩
          have hne : (⟨i.1 + 1, by omega⟩ : Fin k) ≠ ⟨j.1 + 1, by omega⟩ := fun h =>
            hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, Fin.eta, coordElem_apply_ne hne, mul_one, hd0] at hi
          exact congrArg SDCarrier.val hi
        have hsub : ((List.finRange (k - 1)).filter fun i => decide (vx i ≠ vy i)).toFinset ⊆ {j} := by
          intro i hi
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
          by_contra hij
          rw [Finset.mem_singleton] at hij
          exact hi.2 (hother i hij)
        have hc_le : ((List.finRange (k - 1)).filter fun i => decide (vx i ≠ vy i)).length ≤ 1 := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          exact (Finset.card_le_card hsub).trans (by simp)
        rw [← List.countP_eq_length_filter] at hc_le
        omega
      let j0 : Fin (k - 1) := ⟨0, by omega⟩
      let c := mulT (invT (vx j0)) (vy j0)
      have hc_eq : (⟨c⟩ : SDCarrier t) = (vx' j0)⁻¹ * vy' j0 := rfl
      have h0f : ((List.finRange (k - 1)).countP (fun j => decide (vx j ≠ vy j)) == 0) = false :=
        beq_false_of_ne hdne0
      have h1f : ((List.finRange (k - 1)).countP (fun j => decide (vx j ≠ vy j)) == 1) = false :=
        beq_false_of_ne hd1
      simp only [sdAdjVec, h0f, h1f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
        beq_iff_eq, List.all_eq_true, List.mem_finRange, true_imp_iff]
      constructor
      · rintro ⟨hc0, hall⟩
        refine ⟨hqne, ⟨0, by omega⟩, ?_⟩
        change (⟦fun u => if h : u.1 = 0 then (1 : SDCarrier t) else vy' ⟨u.1 - 1, by omega⟩⟧ :
            DiagSpace (SDCarrier t) k) ∈
          sdLine (⟦fun u => if h : u.1 = 0 then (1 : SDCarrier t) else vx' ⟨u.1 - 1, by omega⟩⟧)
            ⟨0, by omega⟩
        rw [sdLine_mk]
        refine ⟨((⟨c⟩ : SDCarrier t))⁻¹, Quotient.sound ?_⟩
        change QuotientGroup.leftRel (diagSub (SDCarrier t) k) _ _
        rw [QuotientGroup.leftRel_apply]
        refine ⟨(⟨c⟩ : SDCarrier t)⁻¹, funext fun u => ?_⟩
        simp only [Pi.mul_apply, Pi.inv_apply]
        by_cases hu0 : u.1 = 0
        · have hu_eq : u = ⟨0, by omega⟩ := Fin.ext hu0
          simp [hu_eq, coordElem]
        · have hu_ne : u ≠ ⟨0, by omega⟩ := fun h => hu0 (congrArg Fin.val h)
          simp only [hu0, ↓reduceDIte, coordElem_apply_ne hu_ne, mul_one]
          have hvu : vy' ⟨u.1 - 1, by omega⟩ = vx' ⟨u.1 - 1, by omega⟩ * ⟨c⟩ :=
            SDCarrier.ext (hall ⟨u.1 - 1, by omega⟩).symm
          rw [hvu]; group
      · rintro ⟨-, i, hi⟩
        have hi0 : i = ⟨0, by omega⟩ := by
          by_contra hne0
          have hgt : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
          exact hline_iff ⟨i.1 - 1, by omega⟩ (by
            have hie : (⟨(i.1 - 1) + 1, by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
            rwa [hie])
        subst hi0
        change (⟦fun u => if h : u.1 = 0 then (1 : SDCarrier t) else vy' ⟨u.1 - 1, by omega⟩⟧ :
            DiagSpace (SDCarrier t) k) ∈
          sdLine (⟦fun u => if h : u.1 = 0 then (1 : SDCarrier t) else vx' ⟨u.1 - 1, by omega⟩⟧)
            ⟨0, by omega⟩ at hi
        rw [sdLine_mk] at hi
        obtain ⟨c₀, hc₀⟩ := hi
        rw [diagSpace_mk_eq_mk_iff] at hc₀
        obtain ⟨d, hd⟩ := hc₀
        have hall' : ∀ j : Fin (k - 1), vx' j = vy' j * d := fun j => by
          have hj := hd ⟨j.1 + 1, by omega⟩
          have hne : (⟨j.1 + 1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
          simpa [hne, coordElem] using hj
        have hd_inv : (⟨c⟩ : SDCarrier t) = d⁻¹ := by
          rw [hc_eq, hall' j0]
          group
        have hc_ne1 : (⟨c⟩ : SDCarrier t) ≠ 1 := by
          intro h1
          have hd1' : d = 1 := by
            have : d⁻¹ = 1 := hd_inv.symm.trans h1
            simpa using congrArg Inv.inv this
          apply heq
          funext j
          have hj' : vx' j = vy' j := by simpa [hd1'] using hall' j
          exact congrArg SDCarrier.val hj'
        refine ⟨fun h => hc_ne1 (SDCarrier.ext h), fun j => ?_⟩
        exact congrArg SDCarrier.val (show vx' j * ⟨c⟩ = vy' j by
          rw [hall' j, hd_inv, mul_inv_cancel_right])

/-- Equivalence `Fin m ≃ (Fin (rec.k - 1) → Fin rec.t)` from verified `checkBij`. -/
def SDRecovery.vecEquiv {m : ℕ} (rec : SDRecovery m)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega))
      rec.phiArr rec.phiInvArr = true) :
    Fin m ≃ (Fin (rec.k - 1) → Fin rec.t) where
  toFun := rec.phiInv
  invFun := rec.phi
  left_inv x := by
    have ht0 : 0 < rec.t := by have := rec.ht; omega
    have hm0 : 0 < m := rec.hm ▸ Nat.pow_pos ht0
    have hb := (checkBij_spec hm0 hbij).2.2 x
    simp only [SDRecovery.phi, SDRecovery.phiInv, encodeFin_decodeFin]
    exact hb.1
  right_inv v := by
    have ht0 : 0 < rec.t := by have := rec.ht; omega
    have hm0 : 0 < m := rec.hm ▸ Nat.pow_pos ht0
    have hb := (checkBij_spec hm0 hbij).2.2 (encodeFin rec.t rec.k m ht0 rec.hm v)
    simp only [SDRecovery.phi, SDRecovery.phiInv]
    rw [hb.2, decodeFin_encodeFin]

/-- Equivalence `Fin m ≃ DiagSpace (SDCarrier rec.t) rec.k` under `sdGroupOfTable`. -/
def SDRecovery.diagEquiv {m : ℕ} (rec : SDRecovery m)
    (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
    (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega))
      rec.phiArr rec.phiInvArr = true) :
    letI := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
    Fin m ≃ DiagSpace (SDCarrier rec.t) rec.k :=
  letI := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
  (rec.vecEquiv hbij).trans
    ({ toFun := fun v j => SDCarrier.mk (v j)
       invFun := fun v j => (v j).val
       left_inv := fun _ => rfl
       right_inv := fun _ => funext fun _ => rfl } :
      (Fin (rec.k - 1) → Fin rec.t) ≃ (Fin (rec.k - 1) → SDCarrier rec.t)) |>.trans
    (diagSpaceEquiv (SDCarrier rec.t) rec.k (by have := rec.hk; omega)).symm

/-- Predicate asserting all deterministic recovery checks pass against `adj`. -/
structure SDRecovery.Valid {m : ℕ} (rec : SDRecovery m) (adj : Fin m → Fin m → Bool) : Prop where
  simple : checkSimpleGroup rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true
  bij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega)) rec.phiArr rec.phiInvArr = true
  adjMatch : checkAdjMatch m rec.k rec.t (by have := rec.hk; omega)
    (by have := rec.ht; omega) rec.hm rec.phiInvArr rec.mulT rec.invT adj = true

/-- Any permutation of `DiagSpace T k` preserving `sdAdj` preserves coordinate lines,
hence lies in `sdTop T k` (`5 ≤ k`, `Nontrivial T`). -/
theorem mem_sdTop_of_preserves_sdAdj {T : Type*} [Group T] [Nontrivial T] {k : ℕ} (hk : 5 ≤ k)
    (σ : Perm (DiagSpace T k))
    (hadj : ∀ q₁ q₂ : DiagSpace T k, sdAdj (σ q₁) (σ q₂) ↔ sdAdj q₁ q₂) :
    σ ∈ sdTop T k := by
  refine sd_aut_lines_eq_sdTop hk σ fun q i => ?_
  obtain ⟨c, hc⟩ := exists_ne (1 : T)
  induction q using Quotient.inductionOn with
  | h x =>
    let q₂ : DiagSpace T k := ⟦fun u => x u * coordElem i c u⟧
    have hq₂_line : q₂ ∈ sdLine (⟦x⟧ : DiagSpace T k) i := by
      rw [sdLine_mk]; exact ⟨c, rfl⟩
    have hq₂_ne : (⟦x⟧ : DiagSpace T k) ≠ q₂ := by
      intro heq
      rw [diagSpace_mk_eq_mk_iff] at heq
      obtain ⟨d, hd⟩ := heq
      let u0 : Fin k := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hu0 : u0 ≠ i := fun h => by
        have := congrArg Fin.val h
        simp only [u0] at this
        split_ifs at this <;> omega
      have h1 := hd u0
      have hi := hd i
      simp only [coordElem_apply_ne hu0, mul_one] at h1
      simp only [coordElem_apply_self] at hi
      have hd1 : d = 1 := mul_left_cancel (a := x u0) (by simpa using h1.symm)
      exact hc (mul_left_cancel (a := x i) (by simpa [hd1] using hi))
    have hadj12 : sdAdj (σ ⟦x⟧) (σ q₂) := (hadj _ _).2 ⟨hq₂_ne, i, hq₂_line⟩
    obtain ⟨hσne, j, hj⟩ := hadj12
    refine ⟨j, ?_⟩
    rw [sdLine_eq_commonNeighbors hk hq₂_ne hq₂_line,
        sdLine_eq_commonNeighbors hk hσne hj]
    ext w
    simp only [Set.mem_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, (rfl | rfl) | ⟨hz1, hz2⟩, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨(hadj _ _).2 hz1, (hadj _ _).2 hz2⟩
    · rintro ((rfl | rfl) | ⟨hw1, hw2⟩)
      · exact ⟨⟦x⟧, Or.inl (Or.inl rfl), rfl⟩
      · exact ⟨q₂, Or.inl (Or.inr rfl), rfl⟩
      · refine ⟨σ⁻¹ w, Or.inr ⟨(hadj _ _).1 ?_, (hadj _ _).1 ?_⟩, σ.apply_symm_apply w⟩
        · simpa [σ.apply_symm_apply] using hw1
        · simpa [σ.apply_symm_apply] using hw2

private theorem sdTryRecoverPure_valid {m k t : ℕ} (ht : 60 ≤ t) (hk : 5 ≤ k) (h2tk : 2 * t < k)
    (hm : t ^ (k - 1) = m) (adj : Fin m → Fin m → Bool) (nbrs : Fin m → List (Fin m))
    {rec : SDRecovery m}
    (h : sdTryRecoverPure m k t ht hk h2tk hm adj nbrs = some rec) :
    rec.t = t ∧ rec.k = k ∧ rec.Valid adj := by
  unfold sdTryRecoverPure at h
  extract_lets ht0 hm0 x₀ uList lines0 at h
  by_cases h1 : uList.length ≠ k * (t - 1)
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : lines0.length ≠ k
  · rw [dif_pos h2] at h; cases h
  rw [dif_neg h2] at h
  by_cases h3 : (!lines0.all fun L => L.length == t && decide (x₀ ∈ L)) = true
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  extract_lets linePts at h
  cases h4 : buildPhiAxesArr m k t ht0 hk hm adj nbrs x₀ linePts with
  | none =>
    rw [h4] at h
    dsimp -zeta only at h
    cases h
  | some phiAxesArr =>
    rw [h4] at h
    dsimp -zeta only at h
    extract_lets invAxesArr alignFn phiArr phiInvArr phiInvFn mulT mulArr mulT' invArrT invT' at h
    by_cases h5 : (!checkBij m hm0 phiAxesArr invAxesArr) = true
    · rw [if_pos h5] at h; cases h
    rw [if_neg h5] at h
    by_cases h6 : (!checkBij m hm0 phiArr phiInvArr) = true
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h7 : (!checkSimpleGroup t ht0 mulT' invT') = true
    · rw [if_pos h7] at h; cases h
    rw [if_neg h7] at h
    by_cases h8 : (!checkAdjMatch m k t (by omega) ht0 hm phiInvArr mulT' invT' adj) = true
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    injection h with hrec
    subst hrec
    have h6' : checkBij m hm0 phiArr phiInvArr = true := by simpa using h6
    have h7' : checkSimpleGroup t ht0 mulT' invT' = true := by simpa using h7
    have h8' : checkAdjMatch m k t (by omega) ht0 hm phiInvArr mulT' invT' adj = true := by
      simpa using h8
    refine ⟨rfl, rfl, ?_⟩
    exact
      { simple := h7'
        bij := h6'
        adjMatch := h8' }

private theorem foldlM_sdRelRecoverP_run (O : GOracle) (m : ℕ) (graphs : List GraphData)
    (cands : List (ℕ × ℕ)) (acc0 : Option (SDRecovery m)) {rec : SDRecovery m} :
    let step : Option (SDRecovery m) → ℕ × ℕ → GProg (Option (SDRecovery m)) := fun acc tk =>
      match acc with
      | some _ => pure acc
      | none =>
        if h : 60 ≤ tk.1 ∧ 5 ≤ tk.2 ∧ 2 * tk.1 < tk.2 ∧ tk.1 ^ (tk.2 - 1) = m then do
          let hm0 : 0 < m := Nat.lt_of_lt_of_eq (Nat.pow_pos (by omega)) h.2.2.2
          stepsLinP (graphs.length * (m * m + 1) + m * m * (tk.2 + 1) + tk.1 ^ 4 + 1)
          let adjs := sdFilterAdjs m tk.2 tk.1 graphs
          let adjArr := buildAdjArr m hm0 adjs
          let adj : Fin m → Fin m → Bool := fun i j => adjArr.getD (i.1 * m + j.1) false
          let nbrsArr := buildNbrsArr m adj
          let nbrs : Fin m → List (Fin m) := fun i => nbrsArr.getD i.1 []
          pure (sdTryRecoverPure m tk.2 tk.1 h.1 h.2.1 h.2.2.1 h.2.2.2 adj nbrs)
        else pure none
    (cands.foldlM step acc0).run O = some rec →
      (acc0 = some rec) ∨
      ∃ tk ∈ cands, ∃ h : 60 ≤ tk.1 ∧ 5 ≤ tk.2 ∧ 2 * tk.1 < tk.2 ∧ tk.1 ^ (tk.2 - 1) = m,
        let hm0 : 0 < m := Nat.lt_of_lt_of_eq (Nat.pow_pos (by omega)) h.2.2.2
        let adjs := sdFilterAdjs m tk.2 tk.1 graphs
        let adjArr := buildAdjArr m hm0 adjs
        let adj : Fin m → Fin m → Bool := fun i j => adjArr.getD (i.1 * m + j.1) false
        let nbrsArr := buildNbrsArr m adj
        let nbrs : Fin m → List (Fin m) := fun i => nbrsArr.getD i.1 []
        sdTryRecoverPure m tk.2 tk.1 h.1 h.2.1 h.2.2.1 h.2.2.2 adj nbrs = some rec := by
  intro step hrun
  induction cands generalizing acc0 with
  | nil => exact Or.inl (Option.some.inj (by simpa using hrun))
  | cons tk rest ih =>
    rw [List.foldlM_cons, Prog.run_bind] at hrun
    rcases ih _ hrun with hacc | ⟨tk', hmem, h', htry⟩
    · cases acc0 with
      | some a0 =>
        simp only [step, Prog.run_pure'] at hacc
        exact Or.inl hacc
      | none =>
        simp only [step] at hacc
        split_ifs at hacc with h
        · simp only [Prog.run_bind, Prog.run_pure'] at hacc
          exact Or.inr ⟨tk, List.mem_cons_self, h, hacc⟩
        · simp at hacc
    · exact Or.inr ⟨tk', List.mem_cons_of_mem tk hmem, h', htry⟩

/-- **Soundness of `sdRelRecoverP`**: whenever `sdRelRecoverP m graphs` returns `some rec`,
`(SDCarrier rec.t, rec.instGroup)` is a finite nonabelian simple group of order `rec.t ≥ 60`,
`rec.k ≥ 5`, `2 * rec.t < rec.k`, `rec.t ^ (rec.k - 1) = m`, `rec` gives an equivalence
`ι : Fin m ≃ DiagSpace (SDCarrier rec.t) rec.k` matching the union adjacency `sdUnionAdj`,
and every permutation subgroup leaving `graphs` invariant maps into `sdTop (SDCarrier rec.t) rec.k`. -/
theorem sdRelRecoverP_sound (O : GOracle) (m : ℕ) (graphs : List GraphData)
    {rec : SDRecovery m} (hrun : (sdRelRecoverP m graphs).run O = some rec) :
    ∃ (htab : checkGroupTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT = true)
      (hbij : checkBij m (rec.hm ▸ Nat.pow_pos (by have := rec.ht; omega))
        rec.phiArr rec.phiInvArr = true),
      letI := sdGroupOfTable rec.t (by have := rec.ht; omega) rec.mulT rec.invT htab
      let ι := rec.diagEquiv htab hbij
      IsSimpleGroup (SDCarrier rec.t) ∧
      (∃ a b : SDCarrier rec.t, a * b ≠ b * a) ∧
      Nat.card (SDCarrier rec.t) = rec.t ∧
      (∀ x y : Fin m, sdAdj (ι x) (ι y) ↔
        sdUnionAdj m (sdFilterAdjs m rec.k rec.t graphs) x y = true) ∧
      (∀ G : Subgroup (Perm (Fin m)),
        (∀ Γ ∈ graphs, ∀ hN : Γ.N = m, ∀ g ∈ G, ∀ i j : Fin m,
          Γ.adj (finCongr hN.symm (g i)) (finCongr hN.symm (g j)) =
            Γ.adj (finCongr hN.symm i) (finCongr hN.symm j)) →
        G.map (permCongrHom ι).toMonoidHom ≤ sdTop (SDCarrier rec.t) rec.k) := by
  rcases foldlM_sdRelRecoverP_run O m graphs (sdCandidates m) none hrun with hnil | ⟨⟨t, k⟩, _, h, htry⟩
  · cases hnil
  obtain ⟨rfl, rfl, hvalid⟩ := sdTryRecoverPure_valid h.1 h.2.1 h.2.2.1 h.2.2.2 _ _ htry
  have ht0 : 0 < rec.t := by have := rec.ht; omega
  have hm0 : 0 < m := rec.hm ▸ Nat.pow_pos ht0
  obtain ⟨htab, hsimp, hnonab⟩ := checkSimpleGroup_spec ht0 hvalid.simple
  refine ⟨htab, hvalid.bij, hsimp, hnonab, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_congr
      { toFun := SDCarrier.val
        invFun := SDCarrier.mk
        left_inv := fun ⟨_⟩ => rfl
        right_inv := fun _ => rfl }, Fintype.card_fin]
  · intro x y
    letI := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
    have hadjM := hvalid.adjMatch
    simp only [checkAdjMatch, List.all_eq_true, beq_iff_eq] at hadjM
    have hxy := hadjM x (List.mem_finRange x) y (List.mem_finRange y)
    have hbuild : (buildAdjArr m hm0 (sdFilterAdjs m rec.k rec.t graphs)).getD (x.1 * m + y.1) false =
        sdUnionAdj m (sdFilterAdjs m rec.k rec.t graphs) x y :=
      buildAdjArr_getD m hm0 (sdFilterAdjs m rec.k rec.t graphs) x y
    rw [hbuild] at hxy
    have htrue : sdAdjVec (by have := rec.hk; omega) ht0 rec.mulT rec.invT (rec.phiInv x) (rec.phiInv y) = true ↔
        sdUnionAdj m (sdFilterAdjs m rec.k rec.t graphs) x y = true := by
      change sdAdjVec (by have := rec.hk; omega) ht0 rec.mulT rec.invT
          (decodeFin rec.t rec.k m ht0 (rec.phiInvArr.getD x.1 ⟨0, hm0⟩))
          (decodeFin rec.t rec.k m ht0 (rec.phiInvArr.getD y.1 ⟨0, hm0⟩)) = true ↔ _
      rw [← hxy]
    exact (sdAdjVec_iff_sdAdj (by have := rec.hk; omega) ht0 rec.mulT rec.invT htab
      (rec.phiInv x) (rec.phiInv y)).symm.trans htrue
  · intro G hGinv
    letI := sdGroupOfTable rec.t ht0 rec.mulT rec.invT htab
    let ι := rec.diagEquiv htab hvalid.bij
    have hadj_iff : ∀ x y : Fin m, sdAdj (ι x) (ι y) ↔
        sdUnionAdj m (sdFilterAdjs m rec.k rec.t graphs) x y = true := by
      intro x y
      have hadjM := hvalid.adjMatch
      simp only [checkAdjMatch, List.all_eq_true, beq_iff_eq] at hadjM
      have hxy := hadjM x (List.mem_finRange x) y (List.mem_finRange y)
      rw [buildAdjArr_getD] at hxy
      have htrue : sdAdjVec (by have := rec.hk; omega) ht0 rec.mulT rec.invT (rec.phiInv x) (rec.phiInv y) = true ↔
          sdUnionAdj m (sdFilterAdjs m rec.k rec.t graphs) x y = true := by
        change sdAdjVec (by have := rec.hk; omega) ht0 rec.mulT rec.invT
            (decodeFin rec.t rec.k m ht0 (rec.phiInvArr.getD x.1 ⟨0, hm0⟩))
            (decodeFin rec.t rec.k m ht0 (rec.phiInvArr.getD y.1 ⟨0, hm0⟩)) = true ↔ _
        rw [← hxy]
      exact (sdAdjVec_iff_sdAdj (by have := rec.hk; omega) ht0 rec.mulT rec.invT htab
        (rec.phiInv x) (rec.phiInv y)).symm.trans htrue
    have hnt : Nontrivial (SDCarrier rec.t) := by
      obtain ⟨a, b, hab⟩ := hnonab
      exact ⟨⟨a, b, fun h => hab (by rw [h])⟩⟩
    rintro σ ⟨g, hg, rfl⟩
    refine mem_sdTop_of_preserves_sdAdj rec.hk _ fun q₁ q₂ => ?_
    obtain ⟨x₁, rfl⟩ := ι.surjective q₁
    obtain ⟨x₂, rfl⟩ := ι.surjective q₂
    have hσ (x : Fin m) : ((permCongrHom ι).toMonoidHom g) (ι x) = ι (g x) := by
      dsimp [permCongrHom]
      simp
    rw [hσ x₁, hσ x₂, hadj_iff, hadj_iff]
    simp only [sdUnionAdj, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, Bool.or_eq_true, g.injective.eq_iff]
    refine and_congr_right fun _ => exists_congr fun adj => and_congr_right fun hadj => ?_
    simp only [sdFilterAdjs, List.mem_filterMap] at hadj
    obtain ⟨Γ, hΓ, hΓf⟩ := hadj
    split_ifs at hΓf with hN h0
    injection hΓf with hadj_eq
    have h1 : adj (g x₁) (g x₂) = adj x₁ x₂ := by
      have := hGinv Γ hΓ hN g hg x₁ x₂
      simpa [← hadj_eq] using this
    have h2 : adj (g x₂) (g x₁) = adj x₂ x₁ := by
      have := hGinv Γ hΓ hN g hg x₂ x₁
      simpa [← hadj_eq] using this
    rw [h1, h2]

end RecoverSoundness

/-! ## 4. Shared BFS Invariants, Graph Spec, and Cost Bound -/

section RecoverBFSHelpers

/-- Graph input specification for `sdRelRecoverP` (satisfied by `symOrbitalGraphsP` over `ℚ`
and by `F₁`-orbital graphs in `PhaseA_TW_HC_CD` regime `CD-2`). -/
def SDGraphSpec (m : ℕ) (G : Subgroup (Perm (Fin m))) (graphs : List GraphData) : Prop :=
  (∀ Γ ∈ graphs,
    ∃ hN : Γ.N = m,
      (∀ i j : Fin Γ.N, Γ.adj i j = Γ.adj j i) ∧
      (∀ i : Fin Γ.N, Γ.adj i i = false) ∧
      (∀ g ∈ G, ∀ i j : Fin m,
        Γ.adj (finCongr hN.symm (g i)) (finCongr hN.symm (g j)) =
          Γ.adj (finCongr hN.symm i) (finCongr hN.symm j)) ∧
      (∃ x₀ : Fin 2 ↪ Fin m, ∀ i j : Fin m,
        Γ.adj (finCongr hN.symm i) (finCongr hN.symm j) = true ↔
          (∃ π ∈ G, π (x₀ 0) = i ∧ π (x₀ 1) = j) ∨
          (∃ π ∈ G, π (x₀ 0) = j ∧ π (x₀ 1) = i))) ∧
  (∀ x₀ : Fin 2 ↪ Fin m, ∃ Γ ∈ graphs,
    ∃ hN : Γ.N = m,
      (∀ i j : Fin Γ.N, Γ.adj i j = Γ.adj j i) ∧
      (∀ i : Fin Γ.N, Γ.adj i i = false) ∧
      ∀ i j : Fin m,
        Γ.adj (finCongr hN.symm i) (finCongr hN.symm j) = true ↔
          (∃ π ∈ G, π (x₀ 0) = i ∧ π (x₀ 1) = j) ∨
          (∃ π ∈ G, π (x₀ 0) = j ∧ π (x₀ 1) = i))

theorem pushIfUnseen_complete_inv {t : ℕ} (z : Fin t)
    (st : Array Bool × List (Fin t) × List (Fin t))
    (hsz : st.1.size = t) (hnd : st.2.1.Nodup)
    (hseen : ∀ w : Fin t, st.1.getD w.1 false = true ↔ w ∈ st.2.1)
    (hfr_sub : ∀ w ∈ st.2.2, w ∈ st.2.1) :
    let st' := pushIfUnseen z st
    st'.1.size = t ∧ st'.2.1.Nodup ∧
    (∀ w : Fin t, st'.1.getD w.1 false = true ↔ w ∈ st'.2.1) ∧
    (z ∈ st'.2.1) ∧
    (∀ w ∈ st.2.1, w ∈ st'.2.1) ∧
    (∀ w ∈ st'.2.2, w ∈ st'.2.1) ∧
    (∀ w ∈ st'.2.1, w ∈ st.2.1 ∨ w ∈ st'.2.2) ∧
    (∀ w ∈ st.2.2, w ∈ st'.2.2) := by
  unfold pushIfUnseen
  split_ifs with hget
  · have hz : z ∈ st.2.1 := (hseen z).1 hget
    exact ⟨hsz, hnd, hseen, hz, fun _ h => h, hfr_sub, fun _ h => Or.inl h, fun _ h => h⟩
  · have hz_not : z ∉ st.2.1 := fun hm => hget ((hseen z).2 hm)
    have hltz : z.1 < st.1.size := Nat.lt_of_lt_of_eq z.2 hsz.symm
    refine ⟨by simp [hsz], List.nodup_cons.2 ⟨hz_not, hnd⟩, fun w => ?_,
      List.mem_cons_self, fun _ h => List.mem_cons_of_mem z h, fun w hw => ?_,
      fun w hw => ?_, fun _ h => List.mem_cons_of_mem z h⟩
    · by_cases hwz : w = z
      · rw [hwz, array_getD_set!_self st.1 false true hltz]
        simp
      · have hne : z.1 ≠ w.1 := fun h => hwz (Fin.ext h.symm)
        have hltw : w.1 < st.1.size := Nat.lt_of_lt_of_eq w.2 hsz.symm
        rw [array_getD_set!_ne st.1 false true hltz hltw hne, hseen w]
        simp [hwz]
    · rcases List.mem_cons.1 hw with rfl | hw'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (hfr_sub w hw')
    · rcases List.mem_cons.1 hw with rfl | hw'
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hw'

theorem foldl_mem_all {α β γ : Type*} (Inv : (γ × List β × List β) → Prop) (l : List α)
    (f : (γ × List β × List β) → α → (γ × List β × List β)) (s : γ × List β × List β)
    (hf : ∀ x s, Inv s → Inv (f s x) ∧ ∀ w ∈ s.2.1, w ∈ (f s x).2.1)
    (hs : Inv s) :
    Inv (l.foldl f s) ∧ (∀ w ∈ s.2.1, w ∈ (l.foldl f s).2.1) := by
  induction l generalizing s with
  | nil => exact ⟨hs, fun _ h => h⟩
  | cons y ys ih =>
    have hy := hf y s hs
    have htail := ih (f s y) hy.1
    exact ⟨htail.1, fun w hw => htail.2 w (hy.2 w hw)⟩

theorem foldl_step_mem {α β γ : Type*} (Inv : (γ × List β × List β) → Prop) (l : List α)
    (f : (γ × List β × List β) → α → (γ × List β × List β)) (s : γ × List β × List β)
    (hf : ∀ x s, Inv s → Inv (f s x) ∧ ∀ w ∈ s.2.1, w ∈ (f s x).2.1)
    (hs : Inv s) {x : α} (hx : x ∈ l) {w : β}
    (hw : ∀ s', Inv s' → w ∈ (f s' x).2.1) :
    w ∈ (l.foldl f s).2.1 := by
  induction l generalizing s with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact (foldl_mem_all Inv ys f (f s x) hf (hf x s hs).1).2 w (hw s hs)
    · exact ih (f s y) (hf y s hs).1 hx'

end RecoverBFSHelpers

section RecoverCost

private theorem sdCandidates_length_le (m : ℕ) :
    (sdCandidates m).length ≤ (Nat.log 2 m + 2) * (Nat.log 2 m + 2) := by
  unfold sdCandidates
  have h1 : ∀ l : List ℕ, (∀ k ∈ l, k ≤ Nat.log 2 m + 1) →
      (l.flatMap fun k =>
        ((List.range (k / 2 + 1)).filter fun t =>
          decide (60 ≤ t ∧ 2 * t < k ∧ t ^ (k - 1) = m)).map fun t => (t, k)).length ≤
      l.length * (Nat.log 2 m + 2) := by
    intro l hl
    induction l with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have hk := hl k List.mem_cons_self
      have hts : ((List.range (k / 2 + 1)).filter fun t =>
          decide (60 ≤ t ∧ 2 * t < k ∧ t ^ (k - 1) = m)).length ≤ Nat.log 2 m + 2 := by
        calc ((List.range (k / 2 + 1)).filter _).length
            ≤ (List.range (k / 2 + 1)).length := List.length_filter_le _ _
          _ = k / 2 + 1 := List.length_range
          _ ≤ k + 1 := by omega
          _ ≤ Nat.log 2 m + 2 := by omega
      have ih' := ih (fun k' hk' => hl k' (List.mem_cons_of_mem k hk'))
      have hmul : (ks.length + 1) * (Nat.log 2 m + 2) =
          ks.length * (Nat.log 2 m + 2) + (Nat.log 2 m + 2) := Nat.succ_mul _ _
      omega
  have hfilt : ((List.range (Nat.log 2 m + 2)).filter fun k => decide (5 ≤ k)).length ≤
      Nat.log 2 m + 2 := by
    calc ((List.range (Nat.log 2 m + 2)).filter _).length
        ≤ (List.range (Nat.log 2 m + 2)).length := List.length_filter_le _ _
      _ = Nat.log 2 m + 2 := List.length_range
  have hle := h1 ((List.range (Nat.log 2 m + 2)).filter fun k => decide (5 ≤ k)) (fun k hk => by
    rw [List.mem_filter, List.mem_range] at hk; omega)
  exact hle.trans (Nat.mul_le_mul_right _ hfilt)

private theorem sdCandidates_mem_le {m t k : ℕ} (h : (t, k) ∈ sdCandidates m) :
    k ≤ Nat.log 2 m + 1 ∧ t ≤ k := by
  simp only [sdCandidates, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨k', ⟨hk', _⟩, t', ⟨ht', _, h2tk, _⟩, rfl, rfl⟩ := h
  omega

/-- **Polynomial oracle cost of `sdRelRecoverP`**: at most `K * (m + graphs.length + 2) ^ K`
under `Level0Spec O`. -/
theorem sdRelRecoverP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (m : ℕ) (graphs : List GraphData),
      (sdRelRecoverP m graphs).cost O ≤ K * (m + graphs.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Cstep := K₀ * 3 ^ K₀
  refine ⟨4 + 4 * Cstep + 6, fun m graphs => ?_⟩
  let step : Option (SDRecovery m) → ℕ × ℕ → GProg (Option (SDRecovery m)) := fun acc tk =>
    match acc with
    | some _ => pure acc
    | none =>
      if h : 60 ≤ tk.1 ∧ 5 ≤ tk.2 ∧ 2 * tk.1 < tk.2 ∧ tk.1 ^ (tk.2 - 1) = m then do
        let hm0 : 0 < m := h.2.2.2 ▸ Nat.pow_pos (by omega)
        stepsLinP (graphs.length * (m * m + 1) + m * m * (tk.2 + 1) + tk.1 ^ 4 + 1)
        let adjs := sdFilterAdjs m tk.2 tk.1 graphs
        let adjArr := buildAdjArr m hm0 adjs
        let adj : Fin m → Fin m → Bool := fun i j => adjArr.getD (i.1 * m + j.1) false
        let nbrsArr := buildNbrsArr m adj
        let nbrs : Fin m → List (Fin m) := fun i => nbrsArr.getD i.1 []
        pure (sdTryRecoverPure m tk.2 tk.1 h.1 h.2.1 h.2.2.1 h.2.2.2 adj nbrs)
      else pure none
  let X := m + graphs.length + 2
  have hlog_le : Nat.log 2 m + 2 ≤ X := by
    have := Nat.log_le_self 2 m
    omega
  have hc_step : ∀ acc, ∀ tk ∈ sdCandidates m,
      (step acc tk).cost O ≤ 4 * X ^ 4 * Cstep := by
    intro acc ⟨t, k⟩ htk
    obtain ⟨hk_le, ht_le⟩ := sdCandidates_mem_le htk
    have hk_X : k + 1 ≤ X := by omega
    have ht_X : t ≤ X := by omega
    have hm_X : m + 2 ≤ X := by omega
    have hX2 : 2 ≤ X := by omega
    cases acc with
    | some _ => simp [step]
    | none =>
      simp only [step]
      split_ifs with h
      · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right Cstep ?_)
        have hX3 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h1 : graphs.length * (m * m + 1) ≤ X ^ 4 := by
          have hg : graphs.length ≤ X := by omega
          have hm1 : m * m + 1 ≤ X ^ 2 := by nlinarith
          calc graphs.length * (m * m + 1)
              ≤ X * X ^ 2 := Nat.mul_le_mul hg hm1
            _ = X ^ 3 := by ring
            _ ≤ X ^ 4 := hX3
        have h2 : m * m * (k + 1) ≤ X ^ 4 := by
          have hm2 : m * m ≤ X ^ 2 := by nlinarith
          calc m * m * (k + 1)
              ≤ X ^ 2 * X := Nat.mul_le_mul hm2 hk_X
            _ = X ^ 3 := by ring
            _ ≤ X ^ 4 := hX3
        have h3 : t ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left ht_X 4
        have h4 : 1 ≤ X ^ 4 := Nat.one_le_pow 4 X (by omega)
        omega
      · simp
  have hfold := Prog.cost_foldlM_le (l := sdCandidates m) (f := step) (O := O)
    (c := 4 * X ^ 4 * Cstep) (s := none) (h := fun s tk htk => hc_step s tk htk)
  have hlen : (sdCandidates m).length ≤ X ^ 2 := by
    refine (sdCandidates_length_le m).trans ?_
    have : Nat.log 2 m + 2 ≤ X := by have := Nat.log_le_self 2 m; omega
    nlinarith
  calc (sdRelRecoverP m graphs).cost O
      ≤ (sdCandidates m).length * (4 * X ^ 4 * Cstep) := hfold
    _ ≤ X ^ 2 * (4 * X ^ 4 * Cstep) := Nat.mul_le_mul_right _ hlen
    _ = (4 * Cstep) * X ^ 6 := by ring
    _ ≤ (4 + 4 * Cstep + 6) * X ^ (4 + 4 * Cstep + 6) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

end RecoverCost

end

end GaloisGroups.E2E.Primitive
