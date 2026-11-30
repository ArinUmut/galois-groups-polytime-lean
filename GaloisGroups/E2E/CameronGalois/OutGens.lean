import Mathlib
import GaloisGroups.E2E.CameronGalois.StructProg

/-!
# The output of the Cameron branch generates `G` (Lemma 3.6 (b), inventory C.16)

`galLab_eq_genGroup_outGens`: if `A_m^r ≤ pull G` and `gU` generates `Gal(U)` on the labels
`j ↦ u_{e(j)}`, the list `outGens S U gU` (images through `ι` of the lifts `liftSign` of the
generators and of the 3-cycles in each coordinate) generates `G`.
-/

namespace GaloisGroups

open Polynomial Equiv E2E

variable {f : ℤ[X]} (ℓ : E2E.Labelling f) {Γ : SimpleGraph (Fin f.natDegree)}
  (S : ProductStructure Γ) (hinj : Function.Injective S.toPerm)
  (hle : galPermGroup (E2E.fQ f) ℂ ℓ ≤ S.toPerm.range)
  {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (E2E.fQ f) ℂ ℓ S c₀))
  (hc₁ : Function.Injective (etaOf (E2E.fQ f) ℂ ℓ S c₀ c₁))
  {U : ℤ[X]} (l : ℤ)
  (hU : U.map (Int.castRingHom ℂ) = ∏ j, (X - C (E2E.exprVal ℓ (uFun S c₀ c₁ l j))))
  (hv : Function.Injective fun j => E2E.exprVal ℓ (uFun S c₀ c₁ l j))

theorem permCongr_uHom (s : SWr S.r) :
    Equiv.permCongr (uEnumU ℓ S l hU) (uHom ℓ S l hU s) = SWr.symHom S.r s := by
  ext z : 1
  simp [Equiv.permCongr_apply, uHom_apply, SWr.symHom_apply]

include hinj hle hc₀ hc₁ hv in
theorem signHom_liftSign_eq (hsep : (E2E.fQ f).Separable) (hm : 2 ≤ S.m)
    {π : Perm (Fin U.natDegree)} (hπ : π ∈ E2E.GalLab U (uLab ℓ S l hU hv)) :
    Wr.signHom S.m S.r (liftSign S.m (Equiv.permCongr (uEnumU ℓ S l hU) π)) =
      Wr.signHom S.m S.r (liftU ℓ S l hU π) := by
  have h := uHom_signHom_liftU ℓ S hinj hle hc₀ hc₁ l hU hv hsep hπ
  conv_lhs => rw [← h, permCongr_uHom]
  exact signHom_liftSign hm _

include hinj hle hc₀ hc₁ hv in
theorem liftSign_mem (hsep : (E2E.fQ f).Separable) (hm : 2 ≤ S.m)
    (hbase : Wr.altBase S.m S.r ≤ S.pull (galPermGroup (E2E.fQ f) ℂ ℓ))
    {π : Perm (Fin U.natDegree)} (hπ : π ∈ E2E.GalLab U (uLab ℓ S l hU hv)) :
    liftSign S.m (Equiv.permCongr (uEnumU ℓ S l hU) π) ∈
      S.pull (galPermGroup (E2E.fQ f) ℂ ℓ) := by
  set w := liftU ℓ S l hU π
  set w' := liftSign S.m (Equiv.permCongr (uEnumU ℓ S l hU) π)
  have hw := liftU_mem ℓ S l hU π
  have hk : w⁻¹ * w' ∈ Wr.altBase S.m S.r := by
    rw [← Wr.ker_signHom, MonoidHom.mem_ker, map_mul, map_inv,
      signHom_liftSign_eq ℓ S hinj hle hc₀ hc₁ l hU hv hsep hm hπ, inv_mul_cancel]
  have := Subgroup.mul_mem _ hw (hbase hk)
  rwa [mul_inv_cancel_left] at this

include hinj hle hc₀ hc₁ hv in
/-- **The output of `structProg` generates `G`.** -/
theorem galLab_eq_genGroup_outGens (hsep : (E2E.fQ f).Separable) (hm : 2 ≤ S.m)
    (hbase : Wr.altBase S.m S.r ≤ S.pull (galPermGroup (E2E.fQ f) ℂ ℓ))
    (gU : List (Perm (Fin U.natDegree))) (hgU : E2E.genGroup gU = E2E.GalLab U (uLab ℓ S l hU hv)) :
    E2E.genGroup (outGens S U gU) = E2E.GalLab f ℓ := by
  have hmem : ∀ π ∈ gU, π ∈ E2E.GalLab U (uLab ℓ S l hU hv) := fun π hπ =>
    hgU ▸ Subgroup.subset_closure hπ
  set S' : Set (Wr S.m S.r) :=
    {w | ∃ π ∈ gU, w = liftSign S.m (Equiv.permCongr (uEnumU ℓ S l hU) π)}
  set D := coordSetting (E2E.fQ f) ℂ ℓ S hinj hle hc₀ hc₁
  have hDG : D.G = S.pull (galPermGroup (E2E.fQ f) ℂ ℓ) := coordSetting_G _ _ _ _ _ _ _ _
  have hS : S' ⊆ D.G := by
    rintro _ ⟨π, hπ, rfl⟩
    rw [hDG]
    exact liftSign_mem ℓ S hinj hle hc₀ hc₁ l hU hv hsep hm hbase (hmem π hπ)
  have himg : Wr.signHom S.m S.r '' S' =
      Wr.signHom S.m S.r '' {w | ∃ π ∈ gU, w = liftU ℓ S l hU π} := by
    ext s
    constructor
    · rintro ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
      exact ⟨_, ⟨π, hπ, rfl⟩,
        (signHom_liftSign_eq ℓ S hinj hle hc₀ hc₁ l hU hv hsep hm (hmem π hπ)).symm⟩
    · rintro ⟨_, ⟨π, hπ, rfl⟩, rfl⟩
      exact ⟨_, ⟨π, hπ, rfl⟩, signHom_liftSign_eq ℓ S hinj hle hc₀ hc₁ l hU hv hsep hm (hmem π hπ)⟩
  have hgen : Subgroup.closure (Wr.signHom S.m S.r '' S') = D.G.map (Wr.signHom S.m S.r) := by
    rw [himg, hDG]
    exact closure_signHom_liftU ℓ S hinj hle hc₀ hc₁ l hU hv hsep gU hgU
  have hG := D.G_eq_closure (hDG ▸ hbase) hS hgen
  rw [hDG] at hG
  have hset : {g | g ∈ outGens S U gU} = S.toPerm '' (S' ∪ threeCycles S.m S.r) := by
    unfold outGens
    rw [dif_pos (natDegree_of_prod hU)]
    ext g
    simp only [Set.mem_setOf_eq, List.mem_map, List.mem_append, Set.mem_image, Set.mem_union,
      mem_threeCycleList]
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · obtain ⟨π, hπ, rfl⟩ := hw
        exact ⟨_, Or.inl ⟨π, hπ, rfl⟩, rfl⟩
      · exact ⟨w, Or.inr hw, rfl⟩
    · rintro ⟨w, hw | hw, rfl⟩
      · obtain ⟨π, hπ, rfl⟩ := hw
        exact ⟨_, Or.inl ⟨π, hπ, rfl⟩, rfl⟩
      · exact ⟨w, Or.inr hw, rfl⟩
  unfold E2E.genGroup
  rw [hset, ← MonoidHom.map_closure, threeCycles, ← hG]
  exact Subgroup.map_comap_eq_self hle

end GaloisGroups
