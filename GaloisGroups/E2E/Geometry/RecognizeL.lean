import GaloisGroups.E2E.Geometry.AffCoord

/-!
# Proposition 4.8, case (L)

* `tr_vmap_ASL`, `tr_vmap_AGammaL`: a field isomorphism carries `ASL`, `AΓL` to `ASL`, `AΓL`;
* `tr_ASL_of_AGL`, `tr_AGammaL_of_AGL`: `AGL` normalizes `ASL` and `AΓL`;
* `exists_affFrame`: affine frames of the closure exist;
* `recogL`, `recogL_correct`: in family (L) the recognition returns `S = ι⁻¹ ASL_a(K) ι ≤ G` and
  `A = ι⁻¹ AΓL_a(K) ι ≥ G` (Lemma 4.6 identifies the lines read off `C_*` with the affine lines, and
  the affine case of Lemma 4.7 the computed coordinates with `ι` up to `AGL` and a field isomorphism).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

section AffTransport

variable {K K' : Type*} [Field K] [Field K'] (ρ : K ≃+* K') (d : ℕ)

theorem vmap_add (v w : Fin d → K) : vmap ρ d (v + w) = vmap ρ d v + vmap ρ d w :=
  funext fun i => by simp

theorem vmap_symm_add (v w : Fin d → K') :
    (vmap ρ d).symm (v + w) = (vmap ρ d).symm v + (vmap ρ d).symm w :=
  funext fun i => by simp

theorem tr_vmap_affineImage_le (S : Subgroup (Perm (Fin d → K))) (S' : Subgroup (Perm (Fin d → K')))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) (hS' : ∀ g ∈ S', ∀ x y, g (x + y) = g x + g y)
    (h : ∀ g ∈ S, vconj ρ d g ∈ S') :
    tr (vmap ρ d) (affineImage S hS) ≤ affineImage S' hS' := by
  rintro π' ⟨π, ⟨g, hg, b, hb⟩, rfl⟩
  refine ⟨vconj ρ d g, h g hg, vmap ρ d b, fun w => ?_⟩
  change vmap ρ d (π ((vmap ρ d).symm w)) = vmap ρ d (g ((vmap ρ d).symm w)) + vmap ρ d b
  rw [hb, vmap_add]

theorem tr_vmap_affineImage (S : Subgroup (Perm (Fin d → K))) (S' : Subgroup (Perm (Fin d → K')))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) (hS' : ∀ g ∈ S', ∀ x y, g (x + y) = g x + g y)
    (h : ∀ g ∈ S, vconj ρ d g ∈ S') (h' : ∀ g ∈ S', vconj ρ.symm d g ∈ S) :
    tr (vmap ρ d) (affineImage S hS) = affineImage S' hS' := by
  apply le_antisymm (tr_vmap_affineImage_le ρ d S S' hS hS' h)
  rw [le_tr_iff]
  exact tr_vmap_affineImage_le ρ.symm d S' S hS' hS h'

theorem tr_vmap_ASL : tr (vmap ρ d) (ASL K (Fin d → K)) = ASL K' (Fin d → K') :=
  tr_vmap_affineImage ρ d _ _ _ _ (fun _ hg => vconj_mem_SLV ρ d hg)
    (fun _ hg => vconj_mem_SLV ρ.symm d hg)

theorem tr_vmap_AGammaL : tr (vmap ρ d) (AGammaL K (Fin d → K)) = AGammaL K' (Fin d → K') :=
  tr_vmap_affineImage ρ d _ _ _ _ (fun _ hg => vconj_mem_GammaL ρ d hg)
    (fun _ hg => vconj_mem_GammaL ρ.symm d hg)

end AffTransport

section AffNormal

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem AGL_le_AGammaL : AGL K V ≤ AGammaL K V :=
  affineImage_mono _ _ (GLV_le_GammaL K V)

theorem tr_AGammaL_of_AGL {α : Perm V} (hα : α ∈ AGL K V) : tr α (AGammaL K V) = AGammaL K V :=
  tr_self_of_mem (AGL_le_AGammaL hα)

theorem tr_ASL_le_of_AGL {α : Perm V} (hα : α ∈ AGL K V) : tr α (ASL K V) ≤ ASL K V := by
  obtain ⟨g, ⟨Lg, rfl⟩, b, hb⟩ := hα
  rintro π ⟨h, ⟨s, ⟨Ls, hLs, rfl⟩, c, hc⟩, rfl⟩
  refine ⟨linearToPerm K V (Lg.symm.trans (Ls.trans Lg)), ⟨Lg.symm.trans (Ls.trans Lg), ?_, rfl⟩,
    Lg (Ls (Lg.symm (-b))) + Lg c + b, fun y => ?_⟩
  · have hLs' : LinearEquiv.det Ls = 1 := hLs
    show LinearEquiv.det (Lg.symm.trans (Ls.trans Lg)) = 1
    have e : Lg.symm.trans (Ls.trans Lg) = Lg * Ls * Lg⁻¹ := rfl
    rw [e, map_mul, map_mul, hLs', mul_one, map_inv, mul_inv_cancel]
  · have hαinv : ∀ z, (Equiv.permCongr (Equiv.refl V) 1 : Perm V) z = z := fun z => rfl
    change (Equiv.permCongr α h) y = _
    have hα' : ∀ z, α z = Lg z + b := hb
    have hαs : ∀ z, α.symm z = Lg.symm (z - b) := by
      intro z
      apply α.injective
      rw [Equiv.apply_symm_apply, hα', LinearEquiv.apply_symm_apply, sub_add_cancel]
    have hlp : ∀ (L : V ≃ₗ[K] V) z, linearToPerm K V L z = L z := fun _ _ => rfl
    rw [Equiv.permCongr_apply, hc, hα', hαs]
    simp only [hlp, LinearEquiv.trans_apply, sub_eq_add_neg, LinearEquiv.map_add]
    abel

theorem tr_ASL_of_AGL {α : Perm V} (hα : α ∈ AGL K V) : tr α (ASL K V) = ASL K V := by
  apply le_antisymm (tr_ASL_le_of_AGL hα)
  rw [le_tr_iff]
  exact tr_ASL_le_of_AGL ((AGL K V).inv_mem hα)

end AffNormal

end GaloisGroups.E2E.Geometry
