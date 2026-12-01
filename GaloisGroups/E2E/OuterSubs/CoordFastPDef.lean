import GaloisGroups.E2E.OuterSubs.CoordComp
import GaloisGroups.E2E.Geometry.Dispatch
import GaloisGroups.E2E.Geometry.CompLine
import GaloisGroups.E2E.Geometry.CompFrame
import GaloisGroups.E2E.Geometry.CompFrameC
import GaloisGroups.E2E.Geometry.CompP2

/-!
# The polynomial projective coordinate search: definition

`coordFastP O3 R3` derives the line relations from the 3-set orbit partitions, computes the greedy
frames, searches for a table isomorphism of the two base lines, and composes the two
coordinatizations. It replaces the `n!` permutation search on the projective branch.

Uncharged local work: `lineB` is `O(n^4)`, `gFrame` is `O(n^3)` per frame point, `findTableIso` is
`O(n^4)`, `coordComp` is `O(n^2 (k+3)^2)`; the total is a fixed polynomial in `n`. The module is
separate from the proof module `CoordFastP` so that the coordinatization program can import the
definition without the recognition imports of the proof.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **The polynomial projective coordinate search.** -/
def coordFastP {n : ℕ} [NeZero n] (O3 R3 : List (List (Finset (Fin n)))) :
    Option (Perm (Fin n)) :=
  let Lc := lineB O3
  let Lr := lineB R3
  let k := projK O3
  let Fc := gFrame Lc k
  let Fr := gFrame Lr k
  (findTableIso (baseList Lr Fr) (baseList Lc Fc)
      (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
      (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc)).map
    fun φ => coordComp Lc Lr Fc Fr φ

end GaloisGroups.E2E.OuterSubs
