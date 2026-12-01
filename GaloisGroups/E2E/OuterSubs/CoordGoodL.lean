import GaloisGroups.E2E.OuterSubs.AffineTwist
import GaloisGroups.E2E.OuterSubs.CoordFastAffDef
import GaloisGroups.E2E.OuterSubs.ResidueLineIso
import GaloisGroups.E2E.Geometry.CompAff8
import GaloisGroups.E2E.Geometry.DispatchCorrect1

/-!
# The affine good-prime A-clause for `coordFastAff`

At a good prime of family (L) the two affine closures give `PData` structures (`exists_adata`), the
two-line table search succeeds (`findTableIso2_exists_of_pdata`), the twist between the two table
maps is a field automorphism, and the composed coordinatization satisfies the A-clause
(`coordCompAff_mem_of_lineIso_twist`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **`coordFastAff` satisfies the affine A-clause at a good prime.** -/
theorem coordFastAff_exists_good_L {f : ℤ[X]} [NeZero f.natDegree] {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    {p e a₀ : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha : 3 ≤ a₀)
    (hK : 3 ≤ Nat.card (GaloisField p e))
    {ι : Fin f.natDegree ≃ (Fin a₀ → GaloisField p e)}
    (hS : ASL (GaloisField p e) (Fin a₀ → GaloisField p e) ≤ tr ι (GalLab f ℓ))
    (hA : tr ι (GalLab f ℓ) ≤ AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    (hgenA : genGroup gA = tr ι.symm (AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e)))
    (lit : Literature)
    {O3 R3 : List (List (Finset (Fin f.natDegree)))}
    (hk : affK O3 + 2 = a₀)
    (hLc : LR (lineB O3) = lineRel (GalLab f ℓ))
    (hιc : IsLineIso (LR (lineB O3)) (AffOnLine (K := GaloisField p e)) ι)
    {ρ : Perm (Fin f.natDegree)}
    (hρ : IsLineIso (LR (lineB R3)) (LR (lineB O3)) ρ) :
    ∃ ιp, coordFastAff O3 R3 = some ιp ∧ ιp * ρ.symm ∈ genGroup gA := by
  classical
  haveI : Finite (GaloisField p e) := inferInstance
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hk' : a₀ = affK O3 + 2 := hk.symm
  subst a₀
  have h3 : ∃ μ : GaloisField p e, μ ≠ 0 ∧ μ ≠ 1 := exists_three_of_card hK
  have hιr : IsLineIso (LR (lineB R3)) (AffOnLine (K := GaloisField p e)) (ρ.trans ι) :=
    hρ.trans hιc
  -- the two affine coordinate data
  obtain ⟨σc, ιpc, Dc, ρc, αc, hαc, hcoc, h0c, haxc⟩ :=
    exists_adata (lineB O3) (gseq (lineB O3)) (K := GaloisField p e) (k := affK O3) (ι := ι) h3
      hιc (gseq_aff_indep (lineB O3) h3 hιc (affK O3 + 2) le_rfl)
  obtain ⟨σr, ιpr, Dr, ρr, αr, hαr, hcor, h0r, haxr⟩ :=
    exists_adata (lineB R3) (gseq (lineB R3)) (K := GaloisField p e) (k := affK O3)
      (ι := ρ.trans ι) h3 hιr (gseq_aff_indep (lineB R3) h3 hιr (affK O3 + 2) le_rfl)
  -- the table search
  obtain ⟨φ, hfind, hφiso⟩ := findTableIso2_exists_of_pdata Dc Dr
  refine ⟨coordCompAff (k := affK O3) (lineB O3) (lineB R3) (gseq (lineB O3))
    (gseq (lineB R3)) φ, ?_, ?_⟩
  · -- the run of `coordFastAff`
    unfold coordFastAff
    dsimp only
    rw [hfind]
    rfl
  · -- the A-clause
    have hκc : ∀ x, ((ι.trans αc).trans (vmap ρc (affK O3 + 2))) x =
        sva σc (acoord (k := affK O3) (lineB O3) (gseq (lineB O3)) x) :=
      fun x => (hcoc x).symm
    have hκr : ∀ x, (((ρ.trans ι).trans αr).trans (vmap ρr (affK O3 + 2))) x =
        sva σr (acoord (k := affK O3) (lineB R3) (gseq (lineB R3)) x) :=
      fun x => (hcor x).symm
    have hκc_iso : IsLineIso (LR (lineB O3)) (AffOnLine (K := GaloisField p e))
        ((ι.trans αc).trans (vmap ρc (affK O3 + 2))) :=
      (hιc.trans (AGL_isLineIso hαc)).trans (isLineIso_vmap ρc)
    have hκr_iso : IsLineIso (LR (lineB R3)) (AffOnLine (K := GaloisField p e))
        (((ρ.trans ι).trans αr).trans (vmap ρr (affK O3 + 2))) :=
      (hιr.trans (AGL_isLineIso hαr)).trans (isLineIso_vmap ρr)
    have hιp : ∀ x, coordCompAff (k := affK O3) (lineB O3) (lineB R3)
        (gseq (lineB O3)) (gseq (lineB R3)) φ x =
        ((ι.trans αc).trans (vmap ρc (affK O3 + 2))).symm
          (vmap (twistEquiv Dc Dr hφiso) (affK O3 + 2)
            ((((ρ.trans ι).trans αr).trans (vmap ρr (affK O3 + 2))) x)) := by
      intro x
      have h := coordCompAff_eq_twist Dc Dr hφiso hκc hκr x
      rw [← h]
      exact (Equiv.symm_apply_apply _ _).symm
    have hι : IsLineIso (lineRel (GalLab f ℓ)) (AffOnLine (K := GaloisField p e)) ι :=
      hLc ▸ hιc
    exact coordCompAff_mem_of_lineIso_twist (gS := gS) (k := affK O3) (by omega) hK lit hLc hι hgenA
      hκc_iso hκr_iso hρ (twistEquiv Dc Dr hφiso) hιp

end GaloisGroups.E2E.OuterSubs
