import GaloisGroups.E2E.OuterSubs.CoordFastPDef
import GaloisGroups.E2E.OuterSubs.SetBlocks
import GaloisGroups.E2E.OuterSubs.LineIsoMul

/-!
# The polynomial projective coordinate search

`coordFastP` replaces the `n!` permutation search on the projective branch: it derives the 3-set
orbits, the line relations, the greedy frames, the base-line table isomorphism and the composed
point permutation.

Uncharged local work: `setBlocks3` and `lineB` are `O(n^3)`/`O(n^4)` table operations, `gFrame` is
`O(n^3)` per frame point, `findTableIso` is `O(n^4)`, `coordComp` is `O(n^2 (k+3)^2)`; the total is
a fixed polynomial in `n`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **The projective A-clause for the output of coordFastP.** Given the PData structures for
the two computed frames and the residue line isomorphism, the output permutation satisfies the
family clause. -/
theorem coordFastP_mem_famP {f : ℤ[X]} [NeZero f.natDegree] {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    (lit : Literature) (hfam : FamPData (GalLab f ℓ) gS gA)
    {K : Type} [Field K]
    {O3 R3 : List (List (Finset (Fin f.natDegree)))}
    {σc σr : Fin f.natDegree → K}
    {ιc ιr : Fin f.natDegree ≃ ℙ K (Fin (projK O3 + 3) → K)}
    (Dc : PData (lineB O3) (gFrame (lineB O3) (projK O3)) σc ιc)
    (Dr : PData (lineB R3) (gFrame (lineB R3) (projK O3)) σr ιr)
    {φ : Fin f.natDegree → Fin f.natDegree}
    (hφfind : findTableIso (baseList (lineB R3) (gFrame (lineB R3) (projK O3)))
      (baseList (lineB O3) (gFrame (lineB O3) (projK O3)))
      (addP (lineB R3) (gFrame (lineB R3) (projK O3)))
      (mulP (lineB R3) (gFrame (lineB R3) (projK O3)))
      (zeroP (gFrame (lineB R3) (projK O3))) (oneP (gFrame (lineB R3) (projK O3)))
      (addP (lineB O3) (gFrame (lineB O3) (projK O3)))
      (mulP (lineB O3) (gFrame (lineB O3) (projK O3)))
      (zeroP (gFrame (lineB O3) (projK O3))) (oneP (gFrame (lineB O3) (projK O3))) = some φ)
    (hφ : ∀ x, x ∈ baseList (lineB R3) (gFrame (lineB R3) (projK O3)) → σc (φ x) = σr x)
    (hφbase : ∀ x, x ∈ baseList (lineB R3) (gFrame (lineB R3) (projK O3)) →
      φ x ∈ baseList (lineB O3) (gFrame (lineB O3) (projK O3)))
    {ρ : Perm (Fin f.natDegree)}
    (hLc : LR (lineB O3) = lineRel (GalLab f ℓ))
    (hιc : IsLineIso (LR (lineB O3)) OnLine ιc)
    (hιr : IsLineIso (LR (lineB R3)) OnLine ιr)
    (hρ : IsLineIso (LR (lineB R3)) (LR (lineB O3)) ρ) :
    coordComp (lineB O3) (lineB R3) (gFrame (lineB O3) (projK O3))
      (gFrame (lineB R3) (projK O3)) φ * ρ.symm ∈ genGroup gA := by
  apply coordComp_mem_famP lit hfam hLc hιc hιr hρ
  intro x
  have hcomp := coordComp_proj_eq Dc Dr hφ hφbase x
  have := congrArg ιc.symm hcomp
  simpa using this

end GaloisGroups.E2E.OuterSubs
