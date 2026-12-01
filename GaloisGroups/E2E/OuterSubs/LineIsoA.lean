import GaloisGroups.E2E.Geometry.LinearSpace
import GaloisGroups.E2E.Interface.Literature
import GaloisGroups.E2E.Geometry.WP5Bridge
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Line automorphisms are projective

If `ψ` identifies a line structure `L` with the projective model and `a` preserves `L`, then the
conjugate `ψ ∘ a ∘ ψ⁻¹` preserves `OnLine`; the fundamental theorem of projective geometry
(`Literature.ftpgProjective`) puts it in `PΓL`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **A line automorphism conjugated to the model is projective.** -/
theorem permCongr_mem_pgammaL {K : Type} [Field K] [Fintype K] {d : ℕ} (hd : 3 ≤ d)
    (lit : Literature) {Ω : Type} {L : Ω → Ω → Ω → Prop}
    {ψ : Ω ≃ ℙ K (Fin d → K)} (hψ : IsLineIso L OnLine ψ) {a : Perm Ω}
    (ha : ∀ x y z, x ≠ y → (L x y z ↔ L (a x) (a y) (a z))) :
    ψ.permCongr a ∈ PGammaL K (Fin d → K) := by
  classical
  apply lit.ftpgProjective K d hd
  intro x y z
  by_cases hxy : x = y
  · subst hxy
    rw [onLine_self_iff, onLine_self_iff]
    constructor
    · intro h
      rw [h]
    · intro h
      have h1 : ψ (a (ψ.symm z)) = ψ (a (ψ.symm x)) := h
      have h2 := ψ.injective h1
      have h3 := a.injective h2
      exact ψ.symm.injective h3
  · have hxy' : a (ψ.symm x) ≠ a (ψ.symm y) := by
      intro h
      exact hxy (ψ.symm.injective (a.injective h))
    calc OnLine x y z ↔ L (ψ.symm x) (ψ.symm y) (ψ.symm z) := by
          have h := (hψ (ψ.symm x) (ψ.symm y) (ψ.symm z) (by simpa using hxy)).symm
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
          exact h
      _ ↔ L (a (ψ.symm x)) (a (ψ.symm y)) (a (ψ.symm z)) :=
          ha (ψ.symm x) (ψ.symm y) (ψ.symm z) (by simpa using hxy)
      _ ↔ OnLine (ψ (a (ψ.symm x))) (ψ (a (ψ.symm y))) (ψ (a (ψ.symm z))) :=
          hψ (a (ψ.symm x)) (a (ψ.symm y)) (a (ψ.symm z)) hxy'
      _ ↔ OnLine (ψ.permCongr a x) (ψ.permCongr a y) (ψ.permCongr a z) := by
          simp [Equiv.permCongr_apply]

/-- **A line automorphism of the complex structure lies in the family group.** -/
theorem lineIso_mem_famP {f : ℤ[X]} {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    (lit : Literature) (hfam : FamPData (GalLab f ℓ) gS gA)
    {a : Perm (Fin f.natDegree)}
    (ha : ∀ x y z, x ≠ y →
      (lineRel (GalLab f ℓ) x y z ↔ lineRel (GalLab f ℓ) (a x) (a y) (a z))) :
    a ∈ genGroup gA := by
  obtain ⟨p, e, d, hp, he, hd, ψ, hS, hA, -, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hψ : IsLineIso (lineRel (GalLab f ℓ)) OnLine ψ :=
    isLineIso_P pslTransNoncollinear hd ψ hS hA
  have hPG : ψ.permCongr a ∈ PGammaL (GaloisField p e) (Fin d → GaloisField p e) :=
    permCongr_mem_pgammaL hd lit hψ ha
  rw [hgenA, mem_tr]
  simpa using hPG

end GaloisGroups.E2E.OuterSubs
