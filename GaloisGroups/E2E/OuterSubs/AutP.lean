import GaloisGroups.E2E.OuterSubs.OrbitSets
import GaloisGroups.E2E.Geometry.WP5Bridge

/-!
# (D), family (P): automorphisms of the orbit partition of triples lie in `PΓL`

`PreservesTupleOrbits 3 G a` gives the `G`-orbit partition of `3`-sets (`orbit3_map_iff`), hence
preserves `C_*` (`cstar_map_iff`) and the line relation `lineRel G` (`isLineIso_self`). In family (P)
the lines read off `C_*` are the projective lines (`isLineIso_P`, from `cstar_iff_P`), so
`ψ.permCongr a` is a collineation of `PG(d-1, q)`, and the fundamental theorem of projective geometry
(`hFTPG`) puts it in `PΓL_d(q)`.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **(D), family (P).** -/
theorem autP (hFTPG : FTPGProjective) : AutP hFTPG := by
  intro p e d n hp he hd G ψ hS hA a hpres
  haveI := hp
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hpres' : PreservesTupleOrbits' 3 G a := (preservesTupleOrbits_iff 3 G a).1 hpres
  have hlin : IsLineIso (Ω := Fin n) (Ω' := Fin n) (lineRel G) (lineRel G) a :=
    isLineIso_self hpres'
  have hP : IsLineIso (Ω := Fin n) (lineRel G) OnLine ψ :=
    isLineIso_P pslTransNoncollinear hd ψ hS hA
  have hcol : ∀ x y z : ℙ (GaloisField p e) (Fin d → GaloisField p e),
      OnLine x y z ↔ OnLine (ψ.permCongr a x) (ψ.permCongr a y) (ψ.permCongr a z) := by
    intro x y z
    obtain ⟨x', rfl⟩ := ψ.surjective x
    obtain ⟨y', rfl⟩ := ψ.surjective y
    obtain ⟨z', rfl⟩ := ψ.surjective z
    have h1 : ψ.permCongr a (ψ x') = ψ (a x') := by
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have h2 : ψ.permCongr a (ψ y') = ψ (a y') := by
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have h3 : ψ.permCongr a (ψ z') = ψ (a z') := by
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [h1, h2, h3]
    by_cases hxy : x' = y'
    · subst hxy
      rw [onLine_self_iff, onLine_self_iff, ψ.injective.eq_iff, ψ.injective.eq_iff,
        a.injective.eq_iff]
    · have haxy : a x' ≠ a y' := fun e => hxy (a.injective e)
      exact (hP x' y' z' hxy).symm.trans
        ((hlin x' y' z' hxy).trans (hP (a x') (a y') (a z') haxy))
  exact hFTPG (GaloisField p e) d hd (ψ.permCongr a) hcol

end GaloisGroups.E2E.OuterSubs
