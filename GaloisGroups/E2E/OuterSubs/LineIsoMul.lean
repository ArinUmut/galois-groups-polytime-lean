import GaloisGroups.E2E.OuterSubs.CoordCompSpec
import GaloisGroups.E2E.OuterSubs.LineIsoA

/-!
# The composed map preserves the complex line relation

If `ιp = ιc⁻¹ ∘ ιr` and both `ιc`, `ιr` are line isomorphisms to the model, while `ρ` carries
the residue line relation to the complex one, then `ιp * ρ⁻¹` preserves the complex line relation.
This is the last algebraic step before the projective A-clause (`lineIso_mem_famP`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **`ιp * ρ⁻¹` preserves the complex lines.** -/
theorem lineIso_mul_inv {n k : ℕ} {K : Type} [Field K]
    {Lc Lr : Fin n → Fin n → Fin n → Bool}
    {ιc ιr : Fin n ≃ ℙ K (Fin (k + 3) → K)} {ιp ρ : Perm (Fin n)}
    (hιc : IsLineIso (LR Lc) OnLine ιc) (hιr : IsLineIso (LR Lr) OnLine ιr)
    (hρ : IsLineIso (LR Lr) (LR Lc) ρ)
    (hιp : ∀ x, ιp x = ιc.symm (ιr x)) :
    ∀ x y z, x ≠ y →
      (LR Lc x y z ↔ LR Lc ((ιp * ρ.symm) x) ((ιp * ρ.symm) y) ((ιp * ρ.symm) z)) := by
  intro x y z hxy
  let e : Fin n ≃ Fin n := ρ.symm.trans (ιr.trans ιc.symm)
  have he : IsLineIso (LR Lc) (LR Lc) e :=
    hρ.symm.trans (hιr.trans hιc.symm)
  have h1 := he x y z hxy
  have hx : (ιp * ρ.symm) x = e x := by
    simp only [Equiv.Perm.mul_apply, hιp, e, Equiv.trans_apply]
  have hy : (ιp * ρ.symm) y = e y := by
    simp only [Equiv.Perm.mul_apply, hιp, e, Equiv.trans_apply]
  have hz : (ιp * ρ.symm) z = e z := by
    simp only [Equiv.Perm.mul_apply, hιp, e, Equiv.trans_apply]
  rw [hx, hy, hz]
  exact h1

/-- **The projective A-clause for the computed coordinatization.** Assembling the line-isomorphism
properties and the family data: `ιp * ρ⁻¹ ∈ genGroup gA`. -/
theorem coordComp_mem_famP {f : ℤ[X]} {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    (lit : Literature) (hfam : FamPData (GalLab f ℓ) gS gA)
    {k : ℕ} {K : Type} [Field K]
    {Lc Lr : Fin f.natDegree → Fin f.natDegree → Fin f.natDegree → Bool}
    {ιc ιr : Fin f.natDegree ≃ ℙ K (Fin (k + 3) → K)}
    {ιp ρ : Perm (Fin f.natDegree)}
    (hLc : LR Lc = lineRel (GalLab f ℓ))
    (hιc : IsLineIso (LR Lc) OnLine ιc) (hιr : IsLineIso (LR Lr) OnLine ιr)
    (hρ : IsLineIso (LR Lr) (LR Lc) ρ)
    (hιp : ∀ x, ιp x = ιc.symm (ιr x)) :
    ιp * ρ.symm ∈ genGroup gA := by
  apply lineIso_mem_famP lit hfam
  intro x y z hxy
  have h := lineIso_mul_inv hιc hιr hρ hιp x y z hxy
  rw [hLc] at h
  exact h

end GaloisGroups.E2E.OuterSubs
