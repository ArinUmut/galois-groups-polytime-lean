import GaloisGroups.E2E.OuterSubs.OrbitSets
import GaloisGroups.E2E.Geometry.WP5Bridge

/-!
# (D), family (L): automorphisms of the orbit partition of triples lie in `AΓL`

`PreservesTupleOrbits 3 G a` gives the `G`-orbit partition of `3`-sets (`orbit3_map_iff`), hence
preserves `C_*` (`cstar_map_iff`) and the line relation `lineRel G` (`isLineIso_self`). In family (L)
the lines read off `C_*` are the affine lines (`cstar_iff_L`, hence `isLineIso_aff`), so
`ψ.permCongr a` is a collineation of `AG(a, q)`, and the fundamental theorem of affine geometry
(`hFTPGA`) puts it in `AΓL_a(q)`.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- **(D), family (L).** -/
theorem autL (hFTPGA : FTPGAffine) : AutL hFTPGA := by
  intro p e a₀ n hp he ha hK G ψ hS hA a hpres
  haveI := hp
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hpres' : PreservesTupleOrbits' 3 G a := (preservesTupleOrbits_iff 3 G a).1 hpres
  have hlin : IsLineIso (Ω := Fin n) (Ω' := Fin n) (lineRel G) (lineRel G) a :=
    isLineIso_self hpres'
  have hι : IsLineIso (Ω := Fin n) (lineRel G) (AffOnLine (K := GaloisField p e)) ψ :=
    isLineIso_aff ψ fun x y z hxy hxz hyz =>
      cstar_iff_L slTransIndepPairs ha ψ hS hA hxy hxz hyz
  have hcol : ∀ x y z : Fin a₀ → GaloisField p e,
      x ≠ y → (AffOnLine (K := GaloisField p e) x y z ↔
        AffOnLine (K := GaloisField p e) (ψ.permCongr a x) (ψ.permCongr a y) (ψ.permCongr a z)) := by
    intro x y z hxy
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
    have hxy' : x' ≠ y' := fun e => hxy (by rw [e])
    have haxy : a x' ≠ a y' := fun e => hxy' (a.injective e)
    exact (hι x' y' z' hxy').symm.trans
      ((hlin x' y' z' hxy').trans (hι (a x') (a y') (a z') haxy))
  refine hFTPGA (GaloisField p e) a₀ (by omega) ?_ (ψ.permCongr a) hcol
  rw [Fintype.card_eq_nat_card]
  exact hK

end GaloisGroups.E2E.OuterSubs
