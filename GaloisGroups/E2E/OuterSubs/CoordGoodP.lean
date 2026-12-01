import GaloisGroups.E2E.OuterSubs.CoordFastP
import GaloisGroups.E2E.OuterSubs.TableIsoMatch

/-!
# The projective A-clause for `coordFastP` at a good prime

The inputs are the two `PData` structures for the computed frames, the table-search output `φ`
with its intertwining, the identification of the complex line structure with the family one, the
two coordinate line isomorphisms, and the residue line isomorphism. The conclusion is that the
`coordFastP` output is a family element after multiplication by `ρ⁻¹`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **The projective A-clause for `coordFastP` at a good prime.** -/
theorem coordFastP_spec_good_P {f : ℤ[X]} [NeZero f.natDegree] {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    (lit : Literature) (hfam : FamPData (GalLab f ℓ) gS gA)
    {O3 R3 : List (List (Finset (Fin f.natDegree)))}
    {K : Type} [Field K]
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
    ∃ ιp, coordFastP O3 R3 = some ιp ∧ ιp * ρ.symm ∈ genGroup gA := by
  classical
  refine ⟨coordComp (lineB O3) (lineB R3) (gFrame (lineB O3) (projK O3))
    (gFrame (lineB R3) (projK O3)) φ, ?_, ?_⟩
  · simp only [coordFastP, hφfind, Option.map_some]
  · exact coordFastP_mem_famP lit hfam Dc Dr hφfind hφ hφbase hLc hιc hιr hρ

end GaloisGroups.E2E.OuterSubs
