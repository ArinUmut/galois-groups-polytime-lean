import GaloisGroups.E2E.OuterSubs.AffUpgrade
import GaloisGroups.E2E.OuterSubs.AutY2
import GaloisGroups.E2E.Geometry.CollinearFam

/-!
# (D), family (Y): automorphisms of the orbit partition of triples and quadruples lie in `AΓSp`

For `q ≥ 3` the lines read off `C_*` are the affine lines (`cstar_iff_Y`), so the orbit partition of
`3`-tuples gives the affine structure (`isLineIso_aff`) and the fundamental theorem of affine geometry
(`hFTPGA`) puts `ψ.permCongr a` in `AΓL`; the upgrade to `AΓSp` is `agammaSp_of_orbits`. For `q = 2`
the statement is `autY2`.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

variable {Ω Ω' : Type} [Fintype Ω] [DecidableEq Ω]

/-- A permutation preserving the `3`-tuple orbit structure of `G` carries the affine lines preserved
by `ψ` to the affine lines preserved by `ψ.permCongr a`. -/
theorem lineIso_permCongr {G : Subgroup (Perm Ω)} {a : Perm Ω}
    (h : PreservesTupleOrbits' 3 G a) {L' : Ω' → Ω' → Ω' → Prop} {ψ : Ω ≃ Ω'}
    (hψ : IsLineIso (lineRel G) L' ψ) (hlin : IsLineIso (Ω := Ω) (Ω' := Ω) (lineRel G) (lineRel G) a) :
    ∀ x y z : Ω', x ≠ y → (L' x y z ↔ L' (ψ.permCongr a x) (ψ.permCongr a y) (ψ.permCongr a z)) := by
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
  exact (hψ x' y' z' hxy').symm.trans
    ((hlin x' y' z' hxy').trans (hψ (a x') (a y') (a z') haxy))

/-- **(D), family (Y).** -/
theorem autY (hFTPGA : FTPGAffine) (hW : WittSymplectic) : AutY hFTPGA hW := by
  intro p e m n hp he hm B hBa hBn G ψ hS hA a h3 h4
  classical
  haveI := hp
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  by_cases h2 : Nat.card (GaloisField p e) = 2
  · exact autY2 hW p e m n he hm h2 B hBa hBn G ψ hS hA a h3 h4
  · have hK3 : 3 ≤ Nat.card (GaloisField p e) := by
      have h1 : 2 ≤ Nat.card (GaloisField p e) := Finite.one_lt_card
      omega
    have h3' : PreservesTupleOrbits' 3 G a := (preservesTupleOrbits_iff 3 G a).1 h3
    have hlin : IsLineIso (Ω := Fin n) (Ω' := Fin n) (lineRel G) (lineRel G) a :=
      isLineIso_self h3'
    have hψ : IsLineIso (Ω := Fin n) (lineRel G) (AffOnLine (K := GaloisField p e)) ψ :=
      isLineIso_aff ψ fun x y z hxy hxz hyz =>
        cstar_iff_Y (spTransPairs_of_witt hW) hm hBa hBn ψ hS hA hxy hxz hyz
    have hcol := lineIso_permCongr h3' hψ hlin
    have hπA : ψ.permCongr a ∈ AGammaL (GaloisField p e) (Fin m → GaloisField p e) := by
      refine hFTPGA (GaloisField p e) m (by omega) ?_ (ψ.permCongr a) hcol
      rw [Fintype.card_eq_nat_card]
      exact hK3
    have hpres3 : PreservesTupleOrbits' 3 (tr ψ G) (ψ.permCongr a) := preservesTupleOrbits_tr h3' ψ
    exact agammaSp_of_orbits hW hBa hBn hS hA hπA hpres3

end GaloisGroups.E2E.OuterSubs
