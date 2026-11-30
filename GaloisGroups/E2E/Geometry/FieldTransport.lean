import GaloisGroups.E2E.Geometry.CoordAlg

/-!
# Transport along field isomorphisms

For a ring isomorphism `ρ : K ≃+* K'` of fields:

* `vmap ρ : K^d ≃ K'^d` (coordinatewise) and `pmap ρ : ℙ(K^d) ≃ ℙ(K'^d)`, `[v] ↦ [ρ ∘ v]`;
* `pmap ρ` preserves lines (`isLineIso_pmap`);
* `tr (pmap ρ) (PSL_d(K)) = PSL_d(K')` and `tr (pmap ρ) (PΓL_d(K)) = PΓL_d(K')` (`tr_pmap_PSL`,
  `tr_pmap_PGammaL`). For `PSL` this uses `det (ρ M) = ρ (det M)`.

Together with `coord_complete` this identifies the groups `PSL`, `PΓL` defined from the computed
coordinates (over any field isomorphic to the von Staudt field) with those of the given geometry.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

section VMap

variable {K K' : Type*} [Field K] [Field K'] (ρ : K ≃+* K') (d : ℕ)

/-- `ρ` applied coordinatewise, as a `ρ`-semilinear map. -/
def vlin : (Fin d → K) →ₛₗ[(ρ : K →+* K')] (Fin d → K') where
  toFun v i := ρ (v i)
  map_add' v w := funext fun i => map_add ρ _ _
  map_smul' c v := funext fun i => map_mul ρ _ _

theorem vlin_injective : Function.Injective (vlin ρ d) := fun v w h =>
  funext fun i => ρ.injective (congrFun h i)

/-- `ρ` applied coordinatewise. -/
def vmap : (Fin d → K) ≃ (Fin d → K') := Equiv.piCongrRight fun _ => ρ.toEquiv

@[simp] theorem vmap_apply (v : Fin d → K) (i : Fin d) : vmap ρ d v i = ρ (v i) := rfl

@[simp] theorem vmap_symm_apply (v : Fin d → K') (i : Fin d) : (vmap ρ d).symm v i = ρ.symm (v i) :=
  rfl

theorem vmap_ne_zero {v : Fin d → K} (hv : v ≠ 0) : vmap ρ d v ≠ 0 := by
  intro h
  apply hv
  funext i
  have := congrFun h i
  simpa using this

/-- `[v] ↦ [ρ ∘ v]`. -/
noncomputable def pmap : ℙ K (Fin d → K) ≃ ℙ K' (Fin d → K') where
  toFun := map (vlin ρ d) (vlin_injective ρ d)
  invFun := map (vlin ρ.symm d) (vlin_injective ρ.symm d)
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      rw [map_mk, map_mk]
      congr 1
      funext i
      simp [vlin]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      rw [map_mk, map_mk]
      congr 1
      funext i
      simp [vlin]

theorem pmap_mk (v : Fin d → K) (hv : v ≠ 0) :
    pmap ρ d (mk K v hv) = mk K' (vmap ρ d v) (vmap_ne_zero ρ d hv) :=
  map_mk (vlin ρ d) (vlin_injective ρ d) v hv

theorem pmap_symm (v : Fin d → K') (hv : v ≠ 0) :
    (pmap ρ d).symm (mk K' v hv) = pmap ρ.symm d (mk K' v hv) := rfl

end VMap

section Lines

variable {K K' : Type*} [Field K] [Field K'] (ρ : K ≃+* K') (d : ℕ)

theorem onLine_pmap {a b c : ℙ K (Fin d → K)} (h : OnLine a b c) :
    OnLine (pmap ρ d a) (pmap ρ d b) (pmap ρ d c) := by
  induction a using Projectivization.ind with | h va ha =>
  induction b using Projectivization.ind with | h vb hb =>
  induction c using Projectivization.ind with | h vc hc =>
  rw [pmap_mk, pmap_mk, pmap_mk, onLine_mk_iff]
  rw [onLine_mk_iff] at h
  obtain ⟨s, t, hst⟩ := h
  refine ⟨ρ s, ρ t, funext fun i => ?_⟩
  have := congrFun hst i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  simp [← this, map_add, map_mul]

theorem isLineIso_pmap : IsLineIso OnLine OnLine (pmap ρ d) := by
  intro a b c _
  refine ⟨onLine_pmap ρ d, fun h => ?_⟩
  have := onLine_pmap ρ.symm d h
  have e : ∀ p, pmap ρ.symm d (pmap ρ d p) = p := (pmap ρ d).left_inv
  rwa [e, e, e] at this

end Lines

section Groups

variable {K K' : Type*} [Field K] [Field K'] (ρ : K ≃+* K') (d : ℕ)

/-- Conjugating a permutation of `K^d` by `vmap ρ`. -/
def vconj (g : Perm (Fin d → K)) : Perm (Fin d → K') := (vmap ρ d).permCongr g

theorem vconj_apply (g : Perm (Fin d → K)) (w : Fin d → K') :
    vconj ρ d g w = vmap ρ d (g ((vmap ρ d).symm w)) := rfl

theorem vconj_mem_GammaL {g : Perm (Fin d → K)} (hg : g ∈ GammaL K (Fin d → K)) :
    vconj ρ d g ∈ GammaL K' (Fin d → K') := by
  obtain ⟨σ, hadd, hsmul⟩ := hg
  refine ⟨(ρ.symm.trans σ).trans ρ, fun x y => ?_, fun c x => ?_⟩
  · simp only [vconj_apply]
    rw [show (vmap ρ d).symm (x + y) = (vmap ρ d).symm x + (vmap ρ d).symm y from
      funext fun i => by simp, hadd]
    funext i; simp
  · simp only [vconj_apply]
    rw [show (vmap ρ d).symm (c • x) = ρ.symm c • (vmap ρ d).symm x from
      funext fun i => by simp, hsmul]
    funext i; simp

/-- The linear map `vmap ρ ∘ L ∘ vmap ρ⁻¹`. -/
noncomputable def lconj (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) : (Fin d → K') ≃ₗ[K'] (Fin d → K') where
  toFun w := vmap ρ d (L ((vmap ρ d).symm w))
  invFun w := vmap ρ d (L.symm ((vmap ρ d).symm w))
  map_add' x y := by
    rw [show (vmap ρ d).symm (x + y) = (vmap ρ d).symm x + (vmap ρ d).symm y from
      funext fun i => by simp, map_add]
    funext i; simp
  map_smul' c x := by
    rw [show (vmap ρ d).symm (c • x) = ρ.symm c • (vmap ρ d).symm x from
      funext fun i => by simp, map_smul]
    funext i; simp
  left_inv w := by simp
  right_inv w := by simp

theorem lconj_toMatrix (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) :
    LinearMap.toMatrix' (lconj ρ d L : (Fin d → K') →ₗ[K'] (Fin d → K')) =
      (LinearMap.toMatrix' (L : (Fin d → K) →ₗ[K] (Fin d → K))).map ρ := by
  ext i j
  simp only [LinearMap.toMatrix'_apply, Matrix.map_apply, LinearEquiv.coe_coe]
  change vmap ρ d (L ((vmap ρ d).symm (Pi.single j 1))) i = ρ (L (Pi.single j 1) i)
  have h1 : (vmap ρ d).symm (Pi.single j (1 : K')) = Pi.single j (1 : K) := by
    funext l
    by_cases h : l = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [vmap_apply, h1]

theorem det_lconj (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) :
    ((LinearEquiv.det (lconj ρ d L) : K'ˣ) : K') = ρ (LinearEquiv.det L : Kˣ) := by
  rw [LinearEquiv.coe_det, LinearEquiv.coe_det, ← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix',
    lconj_toMatrix]
  rw [show ρ (LinearMap.toMatrix' (L : (Fin d → K) →ₗ[K] (Fin d → K))).det =
    (ρ : K →+* K') (LinearMap.toMatrix' (L : (Fin d → K) →ₗ[K] (Fin d → K))).det from rfl,
    RingHom.map_det]
  rfl

theorem vconj_mem_SLV {g : Perm (Fin d → K)} (hg : g ∈ SLV K (Fin d → K)) :
    vconj ρ d g ∈ SLV K' (Fin d → K') := by
  obtain ⟨L, hL, rfl⟩ := hg
  refine ⟨lconj ρ d L, ?_, rfl⟩
  have hL' : LinearEquiv.det L = 1 := hL
  show LinearEquiv.det (lconj ρ d L) = 1
  apply Units.ext
  rw [det_lconj, hL']
  simp

theorem pmap_conj_proj {S : Subgroup (Perm (Fin d → K))} {h0 : ∀ g ∈ S, g 0 = 0}
    {π : Perm (ℙ K (Fin d → K))} {g : Perm (Fin d → K)}
    (hπ : ∀ (v : Fin d → K) (hv : v ≠ 0), ∃ hv' : g v ≠ 0, π (mk K v hv) = mk K (g v) hv')
    (w : Fin d → K') (hw : w ≠ 0) :
    ∃ hw' : vconj ρ d g w ≠ 0,
      (pmap ρ d).permCongr π (mk K' w hw) = mk K' (vconj ρ d g w) hw' := by
  have hw1 : (vmap ρ d).symm w ≠ 0 := vmap_ne_zero ρ.symm d hw
  obtain ⟨hv', e⟩ := hπ _ hw1
  refine ⟨vmap_ne_zero ρ d hv', ?_⟩
  rw [Equiv.permCongr_apply, pmap_symm, pmap_mk]
  change pmap ρ d (π (mk K ((vmap ρ d).symm w) _)) = _
  rw [e, pmap_mk]
  rfl

theorem tr_pmap_le (S : Subgroup (Perm (Fin d → K))) (S' : Subgroup (Perm (Fin d → K')))
    (h0 : ∀ g ∈ S, g 0 = 0) (h0' : ∀ g ∈ S', g 0 = 0) (hS : ∀ g ∈ S, vconj ρ d g ∈ S') :
    tr (pmap ρ d) (projImage K (Fin d → K) S h0) ≤ projImage K' (Fin d → K') S' h0' := by
  intro π' hπ'
  obtain ⟨π, ⟨g, hg, hπ⟩, rfl⟩ := hπ'
  exact ⟨vconj ρ d g, hS g hg, fun w hw => pmap_conj_proj ρ d (h0 := h0) hπ w hw⟩

theorem vconj_symm (g : Perm (Fin d → K)) : vconj ρ.symm d (vconj ρ d g) = g := by
  ext v i
  have h : (vmap ρ d).symm ((vmap ρ.symm d).symm v) = v := funext fun l => by simp
  simp only [vconj_apply, h]
  simp

theorem tr_pmap_symm (G : Subgroup (Perm (ℙ K' (Fin d → K')))) :
    tr (pmap ρ.symm d) G = tr (pmap ρ d).symm G := rfl

theorem tr_pmap_eq (S : Subgroup (Perm (Fin d → K))) (S' : Subgroup (Perm (Fin d → K')))
    (h0 : ∀ g ∈ S, g 0 = 0) (h0' : ∀ g ∈ S', g 0 = 0) (hS : ∀ g ∈ S, vconj ρ d g ∈ S')
    (hS' : ∀ g ∈ S', vconj ρ.symm d g ∈ S) :
    tr (pmap ρ d) (projImage K (Fin d → K) S h0) = projImage K' (Fin d → K') S' h0' := by
  apply le_antisymm (tr_pmap_le ρ d S S' h0 h0' hS)
  rw [le_tr_iff]
  exact tr_pmap_le ρ.symm d S' S h0' h0 hS'

theorem tr_pmap_PSL : tr (pmap ρ d) (PSL K (Fin d → K)) = PSL K' (Fin d → K') :=
  tr_pmap_eq ρ d _ _ _ _ (fun _ hg => vconj_mem_SLV ρ d hg) (fun _ hg => vconj_mem_SLV ρ.symm d hg)

theorem tr_pmap_PGammaL : tr (pmap ρ d) (PGammaL K (Fin d → K)) = PGammaL K' (Fin d → K') :=
  tr_pmap_eq ρ d _ _ _ _ (fun _ hg => vconj_mem_GammaL ρ d hg)
    (fun _ hg => vconj_mem_GammaL ρ.symm d hg)

end Groups

end GaloisGroups.E2E.Geometry
