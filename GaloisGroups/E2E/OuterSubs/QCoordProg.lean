import GaloisGroups.E2E.OuterSubs.QCoordFinal
import GaloisGroups.E2E.OuterSubs.Y2CoordAux
import GaloisGroups.E2E.OuterSubs.CoordComp
import GaloisGroups.E2E.Interface.Computable

/-!
# Family (Q): the computable coordinatization

The program `coordFastQ` runs the polynomial reconstruction of the (Q) coordinatization:

* the dimension `d` is recovered from the number `n` of labels (`findQDim`);
* `QCoordBasis.gsBasis` produces the two symplectic families of differences on the complex and on
  the residue side;
* the Gram matrices of the two families are the same symplectic form; `Y2Coord.findIsom2`
  computes the isometry `T` between them;
* `qc`, `qr` are the point-set indicators of the two coordinate maps, `D = qc o T + qr` is the
  quadratic defect, and `u₀` is its pairing vector;
* `T' w = T (w + BD Gc w u₀ * u₀)` is the transvection correction;
* the label search inverts the complex coordinate map, and `permOfFun` turns the resulting
  injective self-map into a permutation.

Uncharged local work, with `n` labels and `m = 2d`: `findQDim` is `O(log n)` arithmetic;
`gsBasis` is `O(n^2 m^3)`; the Gram matrices are `m^2` pairings; `findIsom2` is `O(n^2 m^4)`;
the coordinate maps are `2m` pairings per label; the defect is `n` image tests per point; the
label search is `n` searches over `Fin n` of an `m`-vector comparison.  The total is a fixed
polynomial in `n`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg
open QBil QF2

/-- The two model cardinalities `2^(d-1)(2^d + 1)` and `2^(d-1)(2^d - 1)`. -/
def qplus (k : ℕ) : ℕ := 2 ^ (k - 1) * (2 ^ k + 1)

def qminus (k : ℕ) : ℕ := 2 ^ (k - 1) * (2 ^ k - 1)

/-- **The dimension of the `(Q)` model, recovered from the number of labels.**  The search range is
`Nat.log 2 n + 3`; on the model cardinalities `2^(d-1) (2^d ± 1)` it returns `d`. -/
def findQDim (n : ℕ) : ℕ :=
  (List.range (Nat.log 2 n + 3)).find? (fun d =>
    decide (1 ≤ d) && (decide (qplus d = n) || decide (qminus d = n))) |>.getD 0

/-- The Gram matrix of a family of differences. -/
def gramQ {n : ℕ} (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n)
    (m : ℕ) (b : Fin m → Fin n × Fin n) : Fin m → Fin m → ZMod 2 :=
  fun i j => pqB (QF2.bf cp o) (b i) (b j)

/-- The coordinate vector of a label: the pairings with the (partner-indexed) differences. -/
def ccOf {n : ℕ} (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n)
    (d : ℕ) (b : Fin (2 * d) → Fin n × Fin n) (x : Fin n) : Fin (2 * d) → ZMod 2 :=
  fun i => pqB (QF2.bf cp o) (x, o) (b (QCoordBasis.pairSwap d i))

/-- The label search: the first label whose coordinate vector is `v`. -/
def labelQ {n : ℕ} [NeZero n] {m : ℕ} (cc : Fin n → Fin m → ZMod 2) : (Fin m → ZMod 2) → Fin n :=
  fun v => ((List.finRange n).find? (fun y => decide (cc y = v))).getD dflt

/-- **The `(Q)` coordinate search.** -/
def coordFastQ {n : ℕ} [NeZero n] (O3 R3 : List (List (Finset (Fin n))))
    (outT3 resT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 resT4 : List (List (Fin 4 ↪ Fin n))) : Option (Perm (Fin n)) :=
  let d := findQDim n
  let o : Fin n := dflt
  let cpC := complB outT3 outT4
  let cpR := complB resT3 resT4
  match QCoordBasis.gsBasis cpC o d, QCoordBasis.gsBasis cpR o d with
  | some bC, some bR =>
    let m := 2 * d
    let Gc := gramQ cpC o m bC
    let Gr := gramQ cpR o m bR
    match Y2Coord.findIsom2 m Gc Gr with
    | some T =>
      let ccC := ccOf cpC o d bC
      let ccR := ccOf cpR o d bR
      let qc : (Fin m → ZMod 2) → ZMod 2 :=
        fun v => if ∃ x : Fin n, ccC x = v then 0 else 1
      let qr : (Fin m → ZMod 2) → ZMod 2 :=
        fun w => if ∃ x : Fin n, ccR x = w then 0 else 1
      let D : (Fin m → ZMod 2) → ZMod 2 := fun w => qc (T w) + qr w
      let u₀ : Fin m → ZMod 2 :=
        fun i => D (fun k => if k = QCoordBasis.pairSwap d i then 1 else 0)
      let T' : (Fin m → ZMod 2) → (Fin m → ZMod 2) :=
        fun w => T (w + BD Gc w u₀ • u₀)
      some (permOfFun fun x => labelQ ccC (T' (ccR x)))
    | none => none
  | _, _ => none

end GaloisGroups.E2E.OuterSubs
