import GaloisGroups.E2E.OuterSubs.LineIsoMul
import GaloisGroups.E2E.Geometry.CompAff8
import GaloisGroups.E2E.Geometry.AffCoord

/-!
# Affine A-clause algebra

The affine analogues of `LineIsoA`/`LineIsoMul`:

* `permCongr_mem_agammaL`: a permutation of an affine point set that preserves the affine lines,
  conjugated by a line isomorphism to `AG(m, K)`, lies in `AΓL_m(K)` (fundamental theorem of affine
  geometry);
* `permCongr_transport`/`tr_symm_eq_of_lineIso`: `tr κ.symm AΓL` is independent of the affine
  coordinate map `κ`;
* `coordCompAff_mem_of_lineIso`: the affine A-clause for a composed coordinatization
  `ιp = κc⁻¹ ∘ κr`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **A line automorphism of the affine model is affine semilinear.** -/
theorem permCongr_mem_agammaL {K : Type} [Field K] [Fintype K] {m : ℕ} (hm : 2 ≤ m)
    (h3 : 3 ≤ Fintype.card K) (lit : Literature) {Ω : Type} {L : Ω → Ω → Ω → Prop}
    {ι : Ω ≃ (Fin m → K)} (hι : IsLineIso L (AffOnLine (K := K)) ι) {a : Perm Ω}
    (ha : ∀ x y z, x ≠ y → (L x y z ↔ L (a x) (a y) (a z))) :
    ι.permCongr a ∈ AGammaL K (Fin m → K) := by
  classical
  refine lit.ftpgAffine K m hm h3 (ι.permCongr a) ?_
  intro x y z hxy
  have hxy' : ι.symm x ≠ ι.symm y := fun h => hxy (ι.symm.injective h)
  have haxy : a (ι.symm x) ≠ a (ι.symm y) := fun h => hxy' (a.injective h)
  calc AffOnLine x y z ↔ L (ι.symm x) (ι.symm y) (ι.symm z) := by
        have h := (hι (ι.symm x) (ι.symm y) (ι.symm z) hxy').symm
        simpa using h
    _ ↔ L (a (ι.symm x)) (a (ι.symm y)) (a (ι.symm z)) := ha _ _ _ hxy'
    _ ↔ AffOnLine (ι (a (ι.symm x))) (ι (a (ι.symm y))) (ι (a (ι.symm z))) :=
        hι _ _ _ haxy
    _ ↔ AffOnLine (ι.permCongr a x) (ι.permCongr a y) (ι.permCongr a z) := by
        simp [Equiv.permCongr_apply]

/-- **A line automorphism of the affine model is affine semilinear** (no conjugation). -/
theorem lineAut_mem_agammaL {K : Type} [Field K] [Fintype K] {m : ℕ} (hm : 2 ≤ m)
    (h3 : 3 ≤ Fintype.card K) (lit : Literature) (g : Perm (Fin m → K))
    (hg : ∀ x y z, x ≠ y → (AffOnLine (K := K) x y z ↔
      AffOnLine (K := K) (g x) (g y) (g z))) :
    g ∈ AGammaL K (Fin m → K) :=
  lit.ftpgAffine K m hm h3 g hg

/-- **Change of the affine coordinate map.** If `ι` and `ιc` are two coordinate maps of the same
line structure to `AG(m, K)`, then membership of `ιc.permCongr π` in `AΓL` is equivalent to
membership of `ι.permCongr π`. -/
theorem permCongr_iff_of_lineIso {n m : ℕ} {K : Type} [Field K] [Fintype K] (hm : 2 ≤ m)
    (h3 : 3 ≤ Fintype.card K) (lit : Literature) {L : Fin n → Fin n → Fin n → Prop}
    {ι ιc : Fin n ≃ (Fin m → K)}
    (hι : IsLineIso L (AffOnLine (K := K)) ι)
    (hιc : IsLineIso L (AffOnLine (K := K)) ιc) {π : Perm (Fin n)} :
    ιc.permCongr π ∈ AGammaL K (Fin m → K) ↔
      ι.permCongr π ∈ AGammaL K (Fin m → K) := by
  classical
  set A : Subgroup (Perm (Fin m → K)) := AGammaL K (Fin m → K) with hA
  -- `g = ι * ιc⁻¹` is a line automorphism of the model, hence in `A`
  have hg_iso : IsLineIso (AffOnLine (K := K)) (AffOnLine (K := K)) (ιc.symm.trans ι) :=
    hιc.symm.trans hι
  have hg : (ιc.symm.trans ι) ∈ A :=
    lineAut_mem_agammaL hm h3 lit (ιc.symm.trans ι)
      (fun x y z hxy => hg_iso x y z hxy)
  have hconj : ∀ y : Perm (Fin m → K),
      y ∈ A → (ιc.symm.trans ι) * y * (ιc.symm.trans ι)⁻¹ ∈ A := by
    intro y hy
    exact A.mul_mem (A.mul_mem hg hy) (A.inv_mem hg)
  have hconj' : ∀ y : Perm (Fin m → K),
      y ∈ A → (ιc.symm.trans ι)⁻¹ * y * (ιc.symm.trans ι) ∈ A := by
    intro y hy
    exact A.mul_mem (A.mul_mem (A.inv_mem hg) hy) hg
  have hkey : ι.permCongr π =
      (ιc.symm.trans ι) * (ιc.permCongr π) * (ιc.symm.trans ι)⁻¹ := by
    ext x
    simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.trans_apply]
  constructor
  · intro h
    rw [hkey]
    exact hconj _ h
  · intro h
    have hinv : ιc.permCongr π =
        (ιc.symm.trans ι)⁻¹ * (ι.permCongr π) * (ιc.symm.trans ι) := by
      ext x
      simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.trans_apply]
    rw [hinv]
    exact hconj' _ h

/-- **The conjugate `tr κ.symm AΓL` does not depend on the affine coordinate map.** -/
theorem tr_symm_eq_of_lineIso {n m : ℕ} {K : Type} [Field K] [Fintype K] (hm : 2 ≤ m)
    (h3 : 3 ≤ Fintype.card K) (lit : Literature) {L : Fin n → Fin n → Fin n → Prop}
    {ι ιc : Fin n ≃ (Fin m → K)}
    (hι : IsLineIso L (AffOnLine (K := K)) ι)
    (hιc : IsLineIso L (AffOnLine (K := K)) ιc) :
    tr ιc.symm (AGammaL K (Fin m → K)) = tr ι.symm (AGammaL K (Fin m → K)) := by
  ext π
  rw [mem_tr, mem_tr]
  exact permCongr_iff_of_lineIso hm h3 lit hι hιc

/-- **The composed map preserves the complex affine lines.** If `ιp = κc⁻¹ ∘ κr`, both `κ` are
line isomorphisms to the affine model, and `ρ` carries the residue lines to the complex ones, then
`ιp * ρ⁻¹` preserves the complex line relation. -/
theorem lineIso_mul_inv_aff {n k : ℕ} {K : Type} [Field K]
    {Lc Lr : Fin n → Fin n → Fin n → Bool}
    {κc κr : Fin n ≃ (Fin (k + 2) → K)} {ιp ρ : Perm (Fin n)}
    (hκc : IsLineIso (LR Lc) (AffOnLine (K := K)) κc)
    (hκr : IsLineIso (LR Lr) (AffOnLine (K := K)) κr)
    (hρ : IsLineIso (LR Lr) (LR Lc) ρ)
    (hιp : ∀ x, ιp x = κc.symm (κr x)) :
    ∀ x y z, x ≠ y →
      (LR Lc x y z ↔ LR Lc ((ιp * ρ.symm) x) ((ιp * ρ.symm) y) ((ιp * ρ.symm) z)) := by
  intro x y z hxy
  let e : Fin n ≃ Fin n := ρ.symm.trans (κr.trans κc.symm)
  have he : IsLineIso (LR Lc) (LR Lc) e :=
    hρ.symm.trans (hκr.trans hκc.symm)
  have h1 := he x y z hxy
  have hx : (ιp * ρ.symm) x = e x := by
    simp only [Equiv.Perm.mul_apply, hιp, e, Equiv.trans_apply]
  have hy : (ιp * ρ.symm) y = e y := by
    simp only [Equiv.Perm.mul_apply, hιp, e, Equiv.trans_apply]
  have hz : (ιp * ρ.symm) z = e z := by
    simp only [Equiv.Perm.mul_apply, hιp, e, Equiv.trans_apply]
  rw [hx, hy, hz]
  exact h1

/-- **The affine A-clause for a composed coordinatization.** With the identification `ι` of the
points with `AG(k + 2, K)` and `genGroup gA = tr ι.symm AΓL`, the composed map `ιp = κc⁻¹ ∘ κr`
satisfies `ιp * ρ⁻¹ ∈ genGroup gA`. -/
theorem coordCompAff_mem_of_lineIso {f : ℤ[X]} {ℓ : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))} {k : ℕ} {K : Type} [Field K] [Fintype K]
    {Lc Lr : Fin f.natDegree → Fin f.natDegree → Fin f.natDegree → Bool}
    {ι κc κr : Fin f.natDegree ≃ (Fin (k + 2) → K)} {ιp ρ : Perm (Fin f.natDegree)}
    (hm : 2 ≤ k + 2) (h3 : 3 ≤ Fintype.card K) (lit : Literature)
    (hLc : LR Lc = lineRel (GalLab f ℓ))
    (hι : IsLineIso (lineRel (GalLab f ℓ)) (AffOnLine (K := K)) ι)
    (hgenA : genGroup gA = tr ι.symm (AGammaL K (Fin (k + 2) → K)))
    (hκc : IsLineIso (LR Lc) (AffOnLine (K := K)) κc)
    (hκr : IsLineIso (LR Lr) (AffOnLine (K := K)) κr)
    (hρ : IsLineIso (LR Lr) (LR Lc) ρ)
    (hιp : ∀ x, ιp x = κc.symm (κr x)) :
    ιp * ρ.symm ∈ genGroup gA := by
  classical
  -- the conjugate of `ιp * ρ⁻¹` is affine
  have hLc' : IsLineIso (lineRel (GalLab f ℓ)) (AffOnLine (K := K)) κc := hLc ▸ hκc
  have hline : ∀ x y z, x ≠ y →
      (LR Lc x y z ↔ LR Lc ((ιp * ρ.symm) x) ((ιp * ρ.symm) y) ((ιp * ρ.symm) z)) :=
    lineIso_mul_inv_aff hκc hκr hρ hιp
  have hline' : ∀ x y z, x ≠ y →
      (lineRel (GalLab f ℓ) x y z ↔
        lineRel (GalLab f ℓ) ((ιp * ρ.symm) x) ((ιp * ρ.symm) y) ((ιp * ρ.symm) z)) := by
    intro x y z hxy
    rw [← hLc]
    exact hline x y z hxy
  have hmem : κc.permCongr (ιp * ρ.symm) ∈ AGammaL K (Fin (k + 2) → K) :=
    permCongr_mem_agammaL hm h3 lit hLc' hline'
  -- change the coordinate map from `κc` to `ι`
  have htr : tr κc.symm (AGammaL K (Fin (k + 2) → K)) =
      tr ι.symm (AGammaL K (Fin (k + 2) → K)) :=
    tr_symm_eq_of_lineIso hm h3 lit hι hLc'
  rw [hgenA, ← htr, mem_tr]
  simpa using hmem

end GaloisGroups.E2E.OuterSubs
