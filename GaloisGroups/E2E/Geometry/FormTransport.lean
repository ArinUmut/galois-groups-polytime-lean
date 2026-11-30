import GaloisGroups.E2E.Geometry.FormLemmas
import GaloisGroups.E2E.Geometry.RecognizeL

/-!
# Transport of alternating forms and of `Sp`, `ΓSp` (Proposition 4.8, family (Y))

* `formComp B M = B ∘ (M⁻¹ × M⁻¹)` and `tr M (Sp B) = Sp (formComp B M)`, `tr M (ΓSp B) = ΓSp (…)`
  for `M ∈ GL(V)` (`tr_lin_Sp`, `tr_lin_GammaSp`);
* `tr_affine_conj`: an affine map `x ↦ M x + b` carries `V ⋊ S` to `V ⋊ M S M⁻¹`;
* `formMap ρ B = ρ ∘ B ∘ (ρ⁻¹ × ρ⁻¹)` for a field isomorphism `ρ`, and the corresponding transports
  `tr_vmap_ASp`, `tr_vmap_AGammaSp`;
* both constructions preserve `IsAlt` and `Nondegenerate`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

section Lin

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `B ∘ (M⁻¹ × M⁻¹)`. -/
def formComp (B : LinearMap.BilinForm K V) (M : V ≃ₗ[K] V) : LinearMap.BilinForm K V :=
  B.comp (M.symm : V →ₗ[K] V) (M.symm : V →ₗ[K] V)

@[simp] theorem formComp_apply (B : LinearMap.BilinForm K V) (M : V ≃ₗ[K] V) (x y : V) :
    formComp B M x y = B (M.symm x) (M.symm y) := rfl

theorem formComp_isAlt {B : LinearMap.BilinForm K V} (hB : B.IsAlt) (M : V ≃ₗ[K] V) :
    (formComp B M).IsAlt := fun x => hB _

theorem formComp_nondegenerate {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (M : V ≃ₗ[K] V) : (formComp B M).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have : M.symm x = 0 := hB.1 _ fun z => by simpa using hx (M z)
    simpa using this
  · have : M.symm y = 0 := hB.2 _ fun z => by simpa using hy (M z)
    simpa using this

theorem lin_conj_apply (M : V ≃ₗ[K] V) (g : Perm V) (x : V) :
    (linearToPerm K V M).permCongr g x = M (g (M.symm x)) := rfl

theorem tr_lin_Sp_le (B : LinearMap.BilinForm K V) (M : V ≃ₗ[K] V) :
    tr (linearToPerm K V M) (Sp K V B) ≤ Sp K V (formComp B M) := by
  rintro π ⟨g, ⟨L, hL, rfl⟩, rfl⟩
  refine ⟨M.symm.trans (L.trans M), fun x y => ?_, rfl⟩
  simp only [formComp_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact hL _ _

theorem tr_lin_Sp (B : LinearMap.BilinForm K V) (M : V ≃ₗ[K] V) :
    tr (linearToPerm K V M) (Sp K V B) = Sp K V (formComp B M) := by
  apply le_antisymm (tr_lin_Sp_le B M)
  rw [le_tr_iff]
  have h := tr_lin_Sp_le (formComp B M) M.symm
  have he : formComp (formComp B M) M.symm = B := by ext x y; simp
  rw [he] at h
  exact h

theorem tr_lin_GammaSp_le (B : LinearMap.BilinForm K V) (M : V ≃ₗ[K] V) :
    tr (linearToPerm K V M) (GammaSp K V B) ≤ GammaSp K V (formComp B M) := by
  rintro π ⟨g, ⟨σ, c, hc, ha, hs, hb⟩, rfl⟩
  refine ⟨σ, c, hc, fun x y => ?_, fun a x => ?_, fun x y => ?_⟩
  · change M (g (M.symm (x + y))) = M (g (M.symm x)) + M (g (M.symm y))
    rw [map_add, ha, map_add]
  · change M (g (M.symm (a • x))) = σ a • M (g (M.symm x))
    rw [map_smul, hs, map_smul]
  · change B (M.symm (M (g (M.symm x)))) (M.symm (M (g (M.symm y)))) =
      c * σ (B (M.symm x) (M.symm y))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hb]

theorem tr_lin_GammaSp (B : LinearMap.BilinForm K V) (M : V ≃ₗ[K] V) :
    tr (linearToPerm K V M) (GammaSp K V B) = GammaSp K V (formComp B M) := by
  apply le_antisymm (tr_lin_GammaSp_le B M)
  rw [le_tr_iff]
  have h := tr_lin_GammaSp_le (formComp B M) M.symm
  have he : formComp (formComp B M) M.symm = B := by ext x y; simp
  rw [he] at h
  exact h

/-- An affine map `x ↦ M x + b` carries `V ⋊ S` to `V ⋊ M S M⁻¹`. -/
theorem tr_affine_conj_le (M : V ≃ₗ[K] V) (b : V) (S : Subgroup (Perm V))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) :
    tr (Equiv.addRight b * linearToPerm K V M) (affineImage S hS) ≤
      affineImage (tr (linearToPerm K V M) S) (tr_add (ι := M.toAddEquiv) hS) := by
  rintro π ⟨h, ⟨g, hg, c, hc⟩, rfl⟩
  refine ⟨(linearToPerm K V M).permCongr g, permCongr_mem_tr hg,
    M (g (M.symm (-b))) + M c + b, fun y => ?_⟩
  have hgadd := hS g hg
  have hα : ∀ z, (Equiv.addRight b * linearToPerm K V M) z = M z + b := fun z => rfl
  have hαs : ∀ z, (Equiv.addRight b * linearToPerm K V M).symm z = M.symm (z - b) := by
    intro z
    apply (Equiv.addRight b * linearToPerm K V M).injective
    rw [Equiv.apply_symm_apply, hα, LinearEquiv.apply_symm_apply, sub_add_cancel]
  change (Equiv.addRight b * linearToPerm K V M).permCongr h y = _
  rw [Equiv.permCongr_apply, hc, hα, hαs, lin_conj_apply,
    show M.symm (y - b) = M.symm y + M.symm (-b) by rw [sub_eq_add_neg, map_add], hgadd,
    map_add, map_add]
  abel

theorem tr_affine_conj (M : V ≃ₗ[K] V) (b : V) (S : Subgroup (Perm V))
    (hS : ∀ g ∈ S, ∀ x y, g (x + y) = g x + g y) :
    tr (Equiv.addRight b * linearToPerm K V M) (affineImage S hS) =
      affineImage (tr (linearToPerm K V M) S) (tr_add (ι := M.toAddEquiv) hS) := by
  apply le_antisymm (tr_affine_conj_le M b S hS)
  rw [le_tr_iff]
  rintro π ⟨h, ⟨g, hg, c, hc⟩, rfl⟩
  have hgadd := tr_add (ι := M.toAddEquiv) hS g hg
  have hα : ∀ z, (Equiv.addRight b * linearToPerm K V M) z = M z + b := fun z => rfl
  have hαs : ∀ z, (Equiv.addRight b * linearToPerm K V M).symm z = M.symm (z - b) := by
    intro z
    apply (Equiv.addRight b * linearToPerm K V M).injective
    rw [Equiv.apply_symm_apply, hα, LinearEquiv.apply_symm_apply, sub_add_cancel]
  obtain ⟨g₀, hg₀, hgg₀⟩ := exists_of_mem_tr hg
  have hgg₀' : ∀ z, g (M z) = M (g₀ z) := hgg₀
  change (Equiv.addRight b * linearToPerm K V M).symm.permCongr h ∈ affineImage S hS
  refine ⟨g₀, hg₀, M.symm (c - b + g b), fun x => ?_⟩
  rw [Equiv.permCongr_apply, Equiv.symm_symm, hα, hc, hαs, hgadd, hgg₀']
  apply M.injective
  rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.apply_symm_apply]
  abel

end Lin

section FieldMap

variable {K K' : Type*} [Field K] [Field K'] (ρ : K ≃+* K') {d : ℕ}

/-- `ρ ∘ B ∘ (ρ⁻¹ × ρ⁻¹)`. -/
def formMap (B : LinearMap.BilinForm K (Fin d → K)) : LinearMap.BilinForm K' (Fin d → K') :=
  LinearMap.mk₂ K' (fun v w => ρ (B ((vmap ρ d).symm v) ((vmap ρ d).symm w)))
    (fun v v' w => by rw [vmap_symm_add, map_add, LinearMap.add_apply, map_add])
    (fun c v w => by
      rw [show (vmap ρ d).symm (c • v) = ρ.symm c • (vmap ρ d).symm v from funext fun i => by simp,
        map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply,
        smul_eq_mul])
    (fun v w w' => by rw [vmap_symm_add, map_add, map_add])
    (fun c v w => by
      rw [show (vmap ρ d).symm (c • w) = ρ.symm c • (vmap ρ d).symm w from funext fun i => by simp,
        map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, smul_eq_mul])

@[simp] theorem formMap_apply (B : LinearMap.BilinForm K (Fin d → K)) (v w : Fin d → K') :
    formMap ρ B v w = ρ (B ((vmap ρ d).symm v) ((vmap ρ d).symm w)) := rfl

theorem formMap_isAlt {B : LinearMap.BilinForm K (Fin d → K)} (hB : B.IsAlt) :
    (formMap ρ B).IsAlt := fun x => by simp [hB _]

theorem formMap_nondegenerate {B : LinearMap.BilinForm K (Fin d → K)} (hB : B.Nondegenerate) :
    (formMap ρ B).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have : (vmap ρ d).symm x = 0 := hB.1 _ fun z => by
      have := hx (vmap ρ d z)
      simp only [formMap_apply, Equiv.symm_apply_apply] at this
      exact (map_eq_zero_iff ρ ρ.injective).1 this
    funext i
    have := congrFun this i
    simpa using this
  · have : (vmap ρ d).symm y = 0 := hB.2 _ fun z => by
      have := hy (vmap ρ d z)
      simp only [formMap_apply, Equiv.symm_apply_apply] at this
      exact (map_eq_zero_iff ρ ρ.injective).1 this
    funext i
    have := congrFun this i
    simpa using this

theorem vconj_mem_Sp {B : LinearMap.BilinForm K (Fin d → K)} {g : Perm (Fin d → K)}
    (hg : g ∈ Sp K (Fin d → K) B) : vconj ρ d g ∈ Sp K' (Fin d → K') (formMap ρ B) := by
  obtain ⟨L, hL, rfl⟩ := hg
  refine ⟨lconj ρ d L, fun x y => ?_, rfl⟩
  change ρ (B ((vmap ρ d).symm (vmap ρ d (L _))) ((vmap ρ d).symm (vmap ρ d (L _)))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact congrArg ρ (hL _ _)

theorem vconj_mem_GammaSp {B : LinearMap.BilinForm K (Fin d → K)} {g : Perm (Fin d → K)}
    (hg : g ∈ GammaSp K (Fin d → K) B) :
    vconj ρ d g ∈ GammaSp K' (Fin d → K') (formMap ρ B) := by
  obtain ⟨σ, c, hc, ha, hs, hb⟩ := hg
  obtain ⟨σ', ha', hs'⟩ := vconj_mem_GammaL ρ d (g := g) ⟨σ, ha, hs⟩
  refine ⟨(ρ.symm.trans σ).trans ρ, ρ c, by simpa using hc, ?_, ?_, fun x y => ?_⟩
  · intro x y
    simp only [vconj_apply]
    rw [vmap_symm_add, ha, vmap_add]
  · intro a x
    simp only [vconj_apply]
    rw [show (vmap ρ d).symm (a • x) = ρ.symm a • (vmap ρ d).symm x from
      funext fun i => by simp, hs]
    funext i; simp
  · simp only [formMap_apply, vconj_apply, Equiv.symm_apply_apply, hb, map_mul,
      RingEquiv.trans_apply, RingEquiv.symm_apply_apply]

theorem tr_vmap_ASp (B : LinearMap.BilinForm K (Fin d → K)) :
    tr (vmap ρ d) (ASp K B) = ASp K' (formMap ρ B) := by
  unfold ASp
  refine tr_vmap_affineImage ρ d _ _ _ _ (fun _ hg => vconj_mem_Sp ρ hg) (fun g hg => ?_)
  have := vconj_mem_Sp ρ.symm hg
  have hv : ∀ v : Fin d → K, (vmap ρ d).symm ((vmap ρ.symm d).symm v) = v := fun v =>
    funext fun i => by rw [vmap_symm_apply, vmap_symm_apply, RingEquiv.symm_symm,
      RingEquiv.symm_apply_apply]
  have he : formMap ρ.symm (formMap ρ B) = B := LinearMap.ext₂ fun v w => by
    simp only [formMap_apply, hv, RingEquiv.symm_apply_apply]
  rwa [he] at this

theorem tr_vmap_AGammaSp (B : LinearMap.BilinForm K (Fin d → K)) :
    tr (vmap ρ d) (AGammaSp K B) = AGammaSp K' (formMap ρ B) := by
  unfold AGammaSp
  refine tr_vmap_affineImage ρ d _ _ _ _ (fun _ hg => vconj_mem_GammaSp ρ hg) (fun g hg => ?_)
  have := vconj_mem_GammaSp ρ.symm hg
  have hv : ∀ v : Fin d → K, (vmap ρ d).symm ((vmap ρ.symm d).symm v) = v := fun v =>
    funext fun i => by rw [vmap_symm_apply, vmap_symm_apply, RingEquiv.symm_symm,
      RingEquiv.symm_apply_apply]
  have he : formMap ρ.symm (formMap ρ B) = B := LinearMap.ext₂ fun v w => by
    simp only [formMap_apply, hv, RingEquiv.symm_apply_apply]
  rwa [he] at this

end FieldMap

end GaloisGroups.E2E.Geometry
