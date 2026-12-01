import GaloisGroups.E2E.OuterSubs.Coord
import GaloisGroups.E2E.OuterSubs.CoordFastAffDef
import GaloisGroups.E2E.OuterSubs.CoordFastPDef
import GaloisGroups.E2E.OuterSubs.CoordYFast
import GaloisGroups.E2E.OuterSubs.CoordFastY2
import GaloisGroups.E2E.OuterSubs.QCoordProg
import GaloisGroups.E2E.Geometry.YAffine

/-!
# The coordinatization program

`coordMain` computes the two complex orbit structures, the two separating constants and resolvents,
checks separability modulo `p`, and dispatches on the geometry to the polynomial coordinate search
of the detected family. The module is separate from `Coord.lean` because the branch programs import
the orbit-set machinery (`OrbitSets`), which in turn imports the residue evaluation definitions of
`Coord.lean`; keeping `coordMain` here avoids the import cycle.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {n : ℕ}

/-- The affine branch test: collinear triples exist, there is no projective line, and the
symplectic candidate search of the affine branch finds no perpendicular orbit. This is the
family `(L)` test of the recognition program (`compAff_L`, `compY_correct`).

Uncharged local work: `cstarNEB` is `O(n^3)` evaluations of `lineB`; `foundT` scans the at most
`|out3| ≤ n^3` block heads, and each `passY` is `O(k)` affine-closure computations plus a form
evaluation on `O(n^2)` pairs, hence a fixed polynomial in `n`. -/
def affOnlyB {n : ℕ} [NeZero n] (out3 : List (List (Finset (Fin n)))) : Bool :=
  cstarNEB out3 && !(vyB (lineB out3)) && !(foundT out3 (affK out3) (dflt : Fin n)).isSome

/-- **The answer at a separable prime**: the polynomial coordinate search of the family detected by
the orbit data.

* `C_* ≠ ∅` and a projective line: `coordFastP` (family (P));
* `C_* ≠ ∅`, no projective line, a perpendicular orbit exists: `coordFastY` (family (Y));
* `C_* ≠ ∅`, no projective line, no perpendicular orbit: `coordFastAff` (family (L));
* `C_* = ∅` and `n` a power of two: `coordFastY2` (family (Y2) with `q = 2`);
* otherwise coordFastQ (family (Q)). -/
def coordAnswer {n : ℕ} [NeZero n] (out3 : List (List (Fin 3 ↪ Fin n)))
    (res3 : List (List (Fin 3 ↪ Fin n))) (out4 : List (List (Fin 4 ↪ Fin n)))
    (res4 : List (List (Fin 4 ↪ Fin n))) : Option (Equiv.Perm (Fin n)) :=
  if cstarNEB (setBlocks3 out3) then
    if vyB (lineB (setBlocks3 out3)) then
      coordFastP (setBlocks3 out3) (setBlocks3 res3)
    else if (foundT (setBlocks3 out3) (affK (setBlocks3 out3)) (dflt : Fin n)).isSome then
      coordFastY (setBlocks3 out3) (setBlocks3 res3)
    else
      coordFastAff (setBlocks3 out3) (setBlocks3 res3)
  else if isPow2 n then
    coordFastY2 (setBlocks3 out3) (setBlocks3 res3) out3 res3 out4 res4
  else
    coordFastQ (setBlocks3 out3) (setBlocks3 res3) out3 res3 out4 res4

/-- **The coordinatization program**: the residue orbit structures of `R` on `3`- and `4`-tuples,
from the integer resolvents of the tuple expressions.

At a separable prime the program reads the geometry from the 3-set orbits and computes the
coordinate matching with the polynomial search of the detected family: `coordFastP` (P),
`coordFastY` (Y), `coordFastAff` (L), `coordFastY2` (Y2) and `coordFastQ` (Q). No branch
enumerates permutations, group elements or words.

Uncharged local steps: `tupleOrbP` and `candsP` are polynomial in `inSize f a` and the tuple length
(their own contracts); `residueBlocksT` scans `|F| * |tupleList t n|` tuples; `setBlocks3` is
`O(n^3)`; the branch searches are fixed polynomials in `n` (see their docstrings: greedy frames, the
base-line table isomorphism, the affine closures, the memoized `(Y2)` rounds, the symplectic form
reconstruction and the `(Q)` basis/isometry search); `symPolySLPP` and `factorQP` are charged
subroutines. -/
def coordMain (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : OuterModel f.natDegree) (p : ℕ) (m : ℤ[X])
    (R : List ℤ[X]) : GProg (Option (Equiv.Perm (Fin f.natDegree))) :=
  if hn : f.natDegree = 0 then pure none
  else
    (do
      let out3 ← tupleOrbP f a 3
      let cands3 ← candsP f a 3
      let out4 ← tupleOrbP f a 4
      let cands4 ← candsP f a 4
      match cands3.find? (fun q => q.2), cands4.find? (fun q => q.2) with
      | some q3, some q4 => do
        let E3 := (tupleList 3 f.natDegree).map (tupleSLP q3.1)
        let R3c ← symPolySLPP f a E3
        let F3 ← factorQP R3c
        let E4 := (tupleList 4 f.natDegree).map (tupleSLP q4.1)
        let R4c ← symPolySLPP f a E4
        let F4 ← factorQP R4c
        if sepModB (coeffs R3c) p && sepModB (coeffs R4c) p then
          pure (@coordAnswer f.natDegree ⟨hn⟩ out3
            (residueBlocksT 3 f.natDegree p (modBE p m) q3.1 R F3) out4
            (residueBlocksT 4 f.natDegree p (modBE p m) q4.1 R F4))
        else pure none
      | _, _ => pure none)

end GaloisGroups.E2E.OuterSubs
