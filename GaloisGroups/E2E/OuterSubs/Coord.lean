import GaloisGroups.E2E.OuterSubs.Model
import GaloisGroups.E2E.OuterSubs.SetBlocksDef
import GaloisGroups.E2E.OuterSubs.CoordFastPDef
import GaloisGroups.E2E.OuterSubs.CoordFastAffDef
import GaloisGroups.E2E.Geometry.YAffine
import GaloisGroups.E2E.NumberTheoryProg.P12Search
import GaloisGroups.E2E.Core.TupleOrb
import GaloisGroups.E2E.Core.SymSLP

/-!
# Residue orbit blocks and block comparison

`residueBlocksT t n p m c R F` evaluates the integer resolvent factors `F` at the residue tuple
values `R_{x0} + c R_{x1} + ...` in `F_p[x]/(m)` and returns the residue orbit blocks of the
injective `t`-tuples. `structureOK`/`structureOKT` are the block-by-block inclusion tests used by
the residue reduction.

Uncharged local work: the Horner evaluations (`|F| * |tupleList t n| * |H|` multiplications modulo
`m`) and the block comparisons; the charged subroutines are `tupleOrbP`/`candsP`/`symPolySLPP`/
`factorQP`. The coordinatization program itself is in `CoordMain.lean`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {n : ℕ}

/-! ### Comparing block structures -/

/-- The image of a tuple block under `ι`. -/
def mapBlock (ι : Equiv.Perm (Fin n)) (B : List (Fin 3 ↪ Fin n)) : List (Fin 3 ↪ Fin n) :=
  B.map fun x => x.trans ι.toEmbedding

/-- `ι` carries the residue block structure to the complex one (block-by-block inclusion, which is
an equality for bijections and equal block sizes). -/
def structureOK (out : List (List (Fin 3 ↪ Fin n))) (res : List (List (Fin 3 ↪ Fin n)))
    (ι : Equiv.Perm (Fin n)) : Bool :=
  res.all fun B => out.any fun B' => (mapBlock ι B).all fun x => decide (x ∈ B')

/-- The image of a `t`-tuple block under `ι`. -/
def mapBlockT (t n : ℕ) (ι : Equiv.Perm (Fin n)) (B : List (Fin t ↪ Fin n)) :
    List (Fin t ↪ Fin n) :=
  B.map fun x => x.trans ι.toEmbedding

/-- `ι` carries the `t`-tuple residue block structure to the complex one. -/
def structureOKT (t n : ℕ) (out res : List (List (Fin t ↪ Fin n)))
    (ι : Equiv.Perm (Fin n)) : Bool :=
  res.all fun B => out.any fun B' => (mapBlockT t n ι B).all fun x => decide (x ∈ B')

/-! ### The residue orbit structure -/

/-- The value `R_{x₀} + c R_{x₁} + c² R_{x₂}` in `𝔽_p[x]/(m)`, constant term first. -/
def tupleValMod (p : ℕ) (mB : List ℤ) (c : ℕ) (R : List ℤ[X]) (x : Fin 3 ↪ Fin n) : List ℤ :=
  let Rc := R.map coeffs
  remLE p mB (padd (padd (Rc.getD (x 0) [])
    (pscale (c : ℤ) (Rc.getD (x 1) [])))
    (pscale ((c : ℤ) ^ 2) (Rc.getD (x 2) [])))

/-- Horner evaluation of the polynomial with coefficients `H` (constant term first) at `x` in
`𝔽_p[x]/(m)`, constant term first. -/
def evalModAux (p : ℕ) (mB x : List ℤ) : List ℤ → List ℤ
  | [] => ([] : List ℤ)
  | a :: l => remLE p mB (padd (pmul (evalModAux p mB x l) x) ([a] : List ℤ))

/-- `evalMod` on coefficients in constant-term-first order. -/
def evalMod (p : ℕ) (mB x H : List ℤ) : List ℤ :=
  evalModAux p mB x H

/-- The index of the first resolvent factor vanishing at the tuple value. -/
def orbIndex (p : ℕ) (mB : List ℤ) (c : ℕ) (R : List ℤ[X]) (Hs : List ℤ[X])
    (x : Fin 3 ↪ Fin n) : ℕ :=
  let θ := tupleValMod p mB c R x
  let Hc := Hs.map coeffs
  ((List.range Hs.length).find? fun j =>
    eqMod p mB (evalMod p mB θ (Hc.getD j [])) []).getD 0

/-- The residue orbit blocks of the injective `3`-tuples, from the integer factors `Hs`. -/
def residueBlocks (n : ℕ) (p : ℕ) (mB : List ℤ) (c : ℕ) (R : List ℤ[X]) (Hs : List ℤ[X]) :
    List (List (Fin 3 ↪ Fin n)) :=
  (List.range Hs.length).filterMap fun j =>
    let B := (tupleList 3 n).filter fun x => orbIndex p mB c R Hs x == j
    if B.isEmpty then none else some B

/-! ### The residue orbit structure in arbitrary tuple length -/

/-- The value `Σ_i c^i R_{x i}` in `𝔽_p[x]/(m)`, constant term first. -/
def tupleValModT (t n : ℕ) (p : ℕ) (mB : List ℤ) (c : ℕ) (R : List ℤ[X])
    (x : Fin t ↪ Fin n) : List ℤ :=
  let Rc := R.map coeffs
  remLE p mB ((List.ofFn fun i : Fin t =>
    pscale ((c : ℤ) ^ (i : ℕ)) (Rc.getD (x i) [])).foldl padd [])

/-- The index of the first resolvent factor vanishing at a `t`-tuple value. -/
def orbIndexT (t n : ℕ) (p : ℕ) (mB : List ℤ) (c : ℕ) (R : List ℤ[X]) (Hs : List ℤ[X])
    (x : Fin t ↪ Fin n) : ℕ :=
  let θ := tupleValModT t n p mB c R x
  let Hc := Hs.map coeffs
  ((List.range Hs.length).find? fun j =>
    eqMod p mB (evalMod p mB θ (Hc.getD j [])) []).getD 0

/-- The residue orbit blocks of the injective `t`-tuples, from the integer factors `Hs`. -/
def residueBlocksT (t n : ℕ) (p : ℕ) (mB : List ℤ) (c : ℕ) (R : List ℤ[X])
    (Hs : List ℤ[X]) : List (List (Fin t ↪ Fin n)) :=
  (List.range Hs.length).filterMap fun j =>
    let B := (tupleList t n).filter fun x => orbIndexT t n p mB c R Hs x == j
    if B.isEmpty then none else some B

end GaloisGroups.E2E.OuterSubs
