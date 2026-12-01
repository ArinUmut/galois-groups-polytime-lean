import GaloisGroups.E2E.OuterSubs.CoordGoodP
import GaloisGroups.E2E.OuterSubs.PDataLine

/-!
# Existence of the projective `coordFastP` output at a good prime

From the complex and residue line isomorphisms we build the two `PData` structures
(`exists_pdata_line`), run the table search (`findTableIso_exists_of_pdata`), match the complex
table map to the search output (`matchTableMap_isTableIso`), rebuild the complex `PData`
(`pdata_of_table`), and conclude the A-clause with `coordFastP_spec_good_P`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **`coordFastP` succeeds and satisfies the projective A-clause at a good prime.** -/
theorem coordFastP_exists_good_P {f : ℤ[X]} [NeZero f.natDegree] {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    (lit : Literature) (hfam : FamPData (GalLab f ℓ) gS gA)
    {O3 R3 : List (List (Finset (Fin f.natDegree)))}
    {K : Type} [Field K] [Finite K] [Fintype K]
    {ψc : Fin f.natDegree ≃ ℙ K (Fin (projK O3 + 3) → K)}
    (hψc : IsLineIso (LR (lineB O3)) OnLine ψc)
    {ψr : Fin f.natDegree ≃ ℙ K (Fin (projK O3 + 3) → K)}
    (hψr : IsLineIso (LR (lineB R3)) OnLine ψr)
    {ρ : Perm (Fin f.natDegree)}
    (hLc : LR (lineB O3) = lineRel (GalLab f ℓ))
    (hρ : IsLineIso (LR (lineB R3)) (LR (lineB O3)) ρ) :
    ∃ ιp, coordFastP O3 R3 = some ιp ∧ ιp * ρ.symm ∈ genGroup gA := by
  classical
  -- complex PData
  have hfrC : IsFrame (LR (lineB O3)) (gFrame (lineB O3) (projK O3)).e
      (gFrame (lineB O3) (projK O3)).u :=
    isFrame_greedy (Lb := lineB O3) (k := projK O3) hψc
  have hyfC : ThirdPts (LR (lineB O3)) (gFrame (lineB O3) (projK O3)).e
      (gFrame (lineB O3) (projK O3)).yf :=
    thirdPts_yfC (Lb := lineB O3) (k := projK O3) hψc
  obtain ⟨σc, ιc, Dc, hιc, -, -⟩ :=
    exists_pdata_line (Lb := lineB O3) (F := gFrame (lineB O3) (projK O3))
      (k := projK O3) hψc hfrC hyfC
  -- residue PData
  have hfrR : IsFrame (LR (lineB R3)) (gFrame (lineB R3) (projK O3)).e
      (gFrame (lineB R3) (projK O3)).u :=
    isFrame_greedy (Lb := lineB R3) (k := projK O3) hψr
  have hyfR : ThirdPts (LR (lineB R3)) (gFrame (lineB R3) (projK O3)).e
      (gFrame (lineB R3) (projK O3)).yf :=
    thirdPts_yfC (Lb := lineB R3) (k := projK O3) hψr
  obtain ⟨σr, ιr, Dr, hιr, -, -⟩ :=
    exists_pdata_line (Lb := lineB R3) (F := gFrame (lineB R3) (projK O3))
      (k := projK O3) hψr hfrR hyfR
  -- the table search
  obtain ⟨φ, hφfind, hφiso⟩ := findTableIso_exists_of_pdata Dc Dr
  -- the matched complex table map and the rebuilt complex PData
  have hσ' := matchTableMap_isTableIso Dc Dr hφiso
  obtain ⟨ιc', Dc', -, -⟩ :=
    pdata_of_table (Lb := lineB O3) (F := gFrame (lineB O3) (projK O3))
      (k := projK O3) ψc hψc hfrC hyfC hσ'
  have hιc' : IsLineIso (LR (lineB O3)) OnLine ιc' := pdata_isLineIso hψc Dc' hfrC hyfC
  -- the intertwining and membership
  have hφ' : ∀ x, x ∈ baseList (lineB R3) (gFrame (lineB R3) (projK O3)) →
      matchTableMap Dc Dr hφiso (φ x) = σr x :=
    fun x hx => matchTableMap_apply Dc Dr hφiso hx
  have hφbase : ∀ x, x ∈ baseList (lineB R3) (gFrame (lineB R3) (projK O3)) →
      φ x ∈ baseList (lineB O3) (gFrame (lineB O3) (projK O3)) :=
    fun x hx => (hφiso.2.2 x hx x hx).1.1.1
  exact coordFastP_spec_good_P lit hfam Dc' Dr hφfind hφ' hφbase hLc hιc' hιr hρ

end GaloisGroups.E2E.OuterSubs
