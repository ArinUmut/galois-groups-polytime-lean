import GaloisGroups.E2E.OuterSubs.CoordComp2
import GaloisGroups.E2E.OuterSubs.CoordCompAff
import GaloisGroups.E2E.Geometry.CompAff4
import GaloisGroups.E2E.Geometry.CompAff2
import GaloisGroups.E2E.Geometry.CompFrame
import GaloisGroups.E2E.Geometry.CompLine
import GaloisGroups.E2E.Geometry.CompHat
import GaloisGroups.E2E.Geometry.Dispatch

/-!
# The polynomial affine coordinate search

`coordFastAff` replaces the `n!` permutation search on the affine branches: it derives the line
relations, the greedy frame sequence, the two affine closures, the base-line table isomorphism
(across the two closure types) and the composed point permutation.

Uncharged local work: `lineB` is `O(n^4)`, `gseq`/`affFrame` are `O(n^3)` per frame point,
`findTableIso2` is `O(q^4)` with `q ≤ n`, and `coordCompAff` is `O(n^2 (k+2))`; the total is a fixed
polynomial in `n`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- **The polynomial affine coordinate search.** -/
def coordFastAff {n : ℕ} [NeZero n] (O3 R3 : List (List (Finset (Fin n)))) :
    Option (Perm (Fin n)) :=
  let Lc := lineB O3
  let Lr := lineB R3
  let k := affK O3
  let bsc := gseq Lc
  let bsr := gseq Lr
  (findTableIso2 (baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (baseList (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (addP (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (mulP (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (zeroP (affFrame Lr bsr k)) (oneP (affFrame Lr bsr k))
      (addP (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (mulP (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (zeroP (affFrame Lc bsc k)) (oneP (affFrame Lc bsc k))).map
    fun φ => coordCompAff (k := k) Lc Lr bsc bsr φ

end GaloisGroups.E2E.OuterSubs
