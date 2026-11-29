import Mathlib
import GaloisGroups.E2E.Interface.ClassicalDefs
import GaloisGroups.E2E.Classical.Orders

/-!
# The action on hyperplanes (WP-5; Proposition 4.5, inventory D.10)

On `V = K^d`, a point `[v]` corresponds to the hyperplane `v^⊥ = ker (v ⬝ ·)` (`phi`, a bijection
`ℙ K V ≃ Hyp K V`). A semilinear `g` maps `v^⊥` to `(h v)^⊥` whenever `h v ⬝ g w = σ(v ⬝ w)` for all
`v, w` (`IsDualPair g h`); for `g = L ∘ σ̂` one takes `h = L^{-T} ∘ σ̂`, which lies in `SL` when `g`
does (`exists_dual_SLV`, `exists_dual_GammaL`). The relation is symmetric, so:

* `hyperplane_action_iso`: under `ψ = phi⁻¹`, `PSL_d(K)` on hyperplanes is `PSL_d(K)` on points
  and `PΓL_d(K)` on hyperplanes is `PΓL_d(K)` on points (the inverse-transpose argument at the end of
  the proof of Proposition 4.5).
-/

noncomputable section

namespace GaloisGroups.E2E

open Equiv Matrix

open scoped LinearAlgebra.Projectivization

variable {K : Type*} [Field K] {d : ℕ}

/-! ### Points and hyperplanes -/

/-- The functional `w ↦ v ⬝ w`. -/
def dotL (v : Fin d → K) : (Fin d → K) →ₗ[K] K where
  toFun w := v ⬝ᵥ w
  map_add' x y := dotProduct_add v x y
  map_smul' c w := dotProduct_smul c v w

theorem dotL_apply (v w : Fin d → K) : dotL v w = v ⬝ᵥ w := rfl

theorem eq_zero_of_dot {v : Fin d → K} (h : ∀ w, v ⬝ᵥ w = 0) : v = 0 :=
  funext fun i => by simpa [dotProduct_single] using h (Pi.single i 1)

theorem dotL_ne_zero {v : Fin d → K} (hv : v ≠ 0) : dotL v ≠ 0 := fun h =>
  hv (eq_zero_of_dot fun w => LinearMap.congr_fun h w)

theorem finrank_quot_ker {f : (Fin d → K) →ₗ[K] K} (hf : f ≠ 0) :
    Module.finrank K ((Fin d → K) ⧸ LinearMap.ker f) = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun c =>
    ⟨(c / f w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
  rw [f.quotKerEquivRange.finrank_eq, hrange, finrank_top, Module.finrank_self]

/-- The hyperplane `v^⊥`. -/
def hypOf (v : Fin d → K) (hv : v ≠ 0) : Hyp K (Fin d → K) :=
  ⟨LinearMap.ker (dotL v), finrank_quot_ker (dotL_ne_zero hv)⟩

theorem ker_dotL_smul {c : K} (hc : c ≠ 0) (v : Fin d → K) :
    LinearMap.ker (dotL (c • v)) = LinearMap.ker (dotL v) := by
  ext w
  simp [LinearMap.mem_ker, dotL_apply, smul_dotProduct, hc]

/-- `[v] ↦ v^⊥`. -/
def phi : ℙ K (Fin d → K) → Hyp K (Fin d → K) :=
  Projectivization.lift (fun v => hypOf v.1 v.2) fun a b t h => Subtype.ext (by
    have ht : t ≠ 0 := by
      rintro rfl
      exact a.2 (by rw [h, zero_smul])
    change LinearMap.ker (dotL a.1) = LinearMap.ker (dotL b.1)
    rw [h, ker_dotL_smul ht])

theorem phi_mk (v : Fin d → K) (hv : v ≠ 0) :
    phi (Projectivization.mk K v hv) = hypOf v hv := rfl

/-- Every functional is `v ⬝ ·`. -/
theorem eq_dotL (f : (Fin d → K) →ₗ[K] K) : f = dotL (fun i => f (Pi.single i 1)) :=
  (Pi.basisFun K (Fin d)).ext fun i => by simp [dotL_apply, dotProduct_single]

/-- Equal hyperplanes come from proportional vectors. -/
theorem exists_smul_of_ker_eq {v v' : Fin d → K} (hv : v ≠ 0)
    (h : LinearMap.ker (dotL v) = LinearMap.ker (dotL v')) : ∃ c : K, v' = c • v := by
  obtain ⟨w, hw⟩ : ∃ w, v ⬝ᵥ w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (eq_zero_of_dot hall)
  refine ⟨(v' ⬝ᵥ w) / (v ⬝ᵥ w), ?_⟩
  have key : ∀ x, v' ⬝ᵥ x = ((v' ⬝ᵥ w) / (v ⬝ᵥ w)) * (v ⬝ᵥ x) := fun x => by
    have hmem : x - ((v ⬝ᵥ x) / (v ⬝ᵥ w)) • w ∈ LinearMap.ker (dotL v) := by
      rw [LinearMap.mem_ker, dotL_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        div_mul_cancel₀ _ hw, sub_self]
    rw [h, LinearMap.mem_ker, dotL_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_eq_zero] at hmem
    rw [hmem]
    field_simp
  have : v' - ((v' ⬝ᵥ w) / (v ⬝ᵥ w)) • v = 0 := eq_zero_of_dot fun x => by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, key, sub_self]
  exact sub_eq_zero.1 this

theorem phi_injective : Function.Injective (phi (K := K) (d := d)) := by
  intro x y hxy
  induction x using Projectivization.ind with
  | h v hv =>
  induction y using Projectivization.ind with
  | h v' hv' =>
  have hker : LinearMap.ker (dotL v) = LinearMap.ker (dotL v') := congrArg Subtype.val hxy
  obtain ⟨c, hc⟩ := exists_smul_of_ker_eq hv hker
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv' (by rw [hc, zero_smul])
  exact ((Projectivization.mk_eq_mk_iff K _ _ hv hv').2 ⟨(Units.mk0 c hc0)⁻¹, by
    rw [hc, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]⟩)

theorem phi_surjective : Function.Surjective (phi (K := K) (d := d)) := by
  rintro ⟨W, hW⟩
  let e : ((Fin d → K) ⧸ W) ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (hW.trans (Module.finrank_self K).symm)
  let f : (Fin d → K) →ₗ[K] K := e.toLinearMap.comp W.mkQ
  have hker : LinearMap.ker f = W := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  have hf : f ≠ 0 := by
    intro h0
    have htop : W = ⊤ := by rw [← hker, h0, LinearMap.ker_zero]
    subst htop
    have : Module.finrank K ((Fin d → K) ⧸ (⊤ : Submodule K (Fin d → K))) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  set v : Fin d → K := fun i => f (Pi.single i 1)
  have hfv : f = dotL v := eq_dotL f
  have hv : v ≠ 0 := fun h0 => hf (by rw [hfv, h0]; ext; simp [dotL_apply])
  refine ⟨Projectivization.mk K v hv, Subtype.ext ?_⟩
  rw [phi_mk]
  change LinearMap.ker (dotL v) = W
  rw [← hfv, hker]

/-- `ℙ K V ≃ Hyp K V`, `[v] ↦ v^⊥`. -/
def phiEquiv (K : Type*) [Field K] (d : ℕ) : ℙ K (Fin d → K) ≃ Hyp K (Fin d → K) :=
  Equiv.ofBijective phi ⟨phi_injective, phi_surjective⟩

/-! ### Dual pairs -/

/-- `h` is dual to `g`: `h v ⬝ g w = σ(v ⬝ w)` for a field automorphism `σ`. -/
def IsDualPair (g h : Perm (Fin d → K)) : Prop :=
  ∃ σ : K ≃+* K, ∀ v w, h v ⬝ᵥ g w = σ (v ⬝ᵥ w)

theorem IsDualPair.symm {g h : Perm (Fin d → K)} (hgh : IsDualPair g h) : IsDualPair h g := by
  obtain ⟨σ, hσ⟩ := hgh
  exact ⟨σ, fun v w => by rw [dotProduct_comm, hσ, dotProduct_comm]⟩

/-- A dual pair maps `v^⊥` onto `(h v)^⊥`. -/
theorem image_ker_dotL {g h : Perm (Fin d → K)} (hgh : IsDualPair g h) (v : Fin d → K) :
    g '' (LinearMap.ker (dotL v) : Set (Fin d → K)) = LinearMap.ker (dotL (h v)) := by
  obtain ⟨σ, hσ⟩ := hgh
  ext y
  obtain ⟨w, rfl⟩ := g.surjective y
  simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, dotL_apply]
  constructor
  · rintro ⟨w', hw', hw'w⟩
    rw [← hw'w, hσ, hw', map_zero]
  · intro h0
    refine ⟨w, ?_, rfl⟩
    rw [hσ] at h0
    exact σ.injective (h0.trans (map_zero σ).symm)

theorem apply_ne_zero_perm {h : Perm (Fin d → K)} (h0 : h 0 = 0) {v : Fin d → K} (hv : v ≠ 0) :
    h v ≠ 0 := fun hz => hv (h.injective (hz.trans h0.symm))

/-! ### Existence of duals -/

/-- The inverse transpose: `L' v ⬝ L w = v ⬝ w`, and `det L' = 1` when `det L = 1`. -/
theorem exists_inverse_transpose (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) :
    ∃ L' : (Fin d → K) ≃ₗ[K] (Fin d → K), (∀ v w, L' v ⬝ᵥ L w = v ⬝ᵥ w) ∧
      (LinearEquiv.det L = 1 → LinearEquiv.det L' = 1) := by
  set M := LinearMap.toMatrix' (L : (Fin d → K) →ₗ[K] (Fin d → K))
  set M' := LinearMap.toMatrix' (L.symm : (Fin d → K) →ₗ[K] (Fin d → K))
  have hMM' : M * M' = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun x => L.apply_symm_apply x
  have hM'M : M' * M = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun x => L.symm_apply_apply x
  let L' : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M'ᵀ) (Matrix.toLin' Mᵀ)
      (by rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, hMM', Matrix.transpose_one,
        Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, hM'M, Matrix.transpose_one,
        Matrix.toLin'_one])
  have hL : ∀ w, L w = M *ᵥ w := fun w => by
    have := LinearMap.congr_fun (Matrix.toLin'_toMatrix' (L : (Fin d → K) →ₗ[K] (Fin d → K))) w
    rw [Matrix.toLin'_apply] at this
    exact this.symm
  refine ⟨L', fun v w => ?_, fun hdet => ?_⟩
  · change (Matrix.toLin' M'ᵀ) v ⬝ᵥ L w = v ⬝ᵥ w
    rw [Matrix.toLin'_apply, hL, mulVec_transpose, dotProduct_mulVec, vecMul_vecMul, hM'M,
      vecMul_one]
  · rw [← Units.val_inj, LinearEquiv.coe_det, Units.val_one]
    change LinearMap.det (Matrix.toLin' M'ᵀ) = 1
    rw [LinearMap.det_toLin', Matrix.det_transpose, LinearMap.det_toMatrix']
    have : LinearEquiv.det L.symm = 1 := by
      change LinearEquiv.det L⁻¹ = 1
      rw [map_inv, hdet, inv_one]
    rw [← LinearEquiv.coe_det, this, Units.val_one]

theorem exists_dual_SLV {g : Perm (Fin d → K)} (hg : g ∈ SLV K (Fin d → K)) :
    ∃ h ∈ SLV K (Fin d → K), IsDualPair g h := by
  obtain ⟨L, hL, rfl⟩ := hg
  rw [SetLike.mem_coe, MonoidHom.mem_ker] at hL
  obtain ⟨L', hdual, hdet⟩ := exists_inverse_transpose L
  exact ⟨linearToPerm K _ L', ⟨L', by rw [SetLike.mem_coe, MonoidHom.mem_ker]; exact hdet hL, rfl⟩,
    RingEquiv.refl K, fun v w => hdual v w⟩

theorem coordAut_dot (σ : RingAut K) (v w : Fin d → K) :
    coordAut d σ v ⬝ᵥ coordAut d σ w = σ (v ⬝ᵥ w) := by
  change ∑ i, σ (v i) * σ (w i) = σ (∑ i, v i * w i)
  rw [map_sum]
  simp only [map_mul]

theorem exists_dual_GammaL [NeZero d] {g : Perm (Fin d → K)} (hg : g ∈ GammaL K (Fin d → K)) :
    ∃ h ∈ GammaL K (Fin d → K), IsDualPair g h := by
  have : Nontrivial (Fin d → K) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
    infer_instance
  set g' : GammaL K (Fin d → K) := ⟨g, hg⟩
  set σ := gammaSigma K _ g'
  let c : GammaL K (Fin d → K) := ⟨coordAut d σ, coordAut_mem d σ⟩
  have hc : gammaSigma K _ c = σ :=
    sigma_unique (gammaSigma_spec c) fun a x => funext fun i => map_mul σ a (x i)
  have hk : g' * c⁻¹ ∈ (gammaSigma K _).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hc, mul_inv_cancel]
  obtain ⟨L, hL⟩ := (mem_ker_gammaSigma _).1 hk
  have hgL : g = linearToPerm K _ L * coordAut d σ := by
    rw [hL]
    change g = g * (coordAut d σ)⁻¹ * coordAut d σ
    group
  obtain ⟨L', hdual, -⟩ := exists_inverse_transpose L
  refine ⟨linearToPerm K _ L' * coordAut d σ,
    (GammaL K _).mul_mem (GLV_le_GammaL K _ ⟨L', rfl⟩) (coordAut_mem d σ), σ, fun v w => ?_⟩
  rw [hgL]
  change L' (coordAut d σ v) ⬝ᵥ L (coordAut d σ w) = σ (v ⬝ᵥ w)
  rw [hdual, coordAut_dot]

/-! ### The isomorphism of the two actions -/

theorem hypOf_dual {g h : Perm (Fin d → K)} (hgh : IsDualPair g h) (h0 : h 0 = 0)
    (v : Fin d → K) (hv : v ≠ 0) (π : Perm (Hyp K (Fin d → K)))
    (hπ : ∀ W : Hyp K (Fin d → K), ((π W).1 : Set (Fin d → K)) = g '' (W.1 : Set (Fin d → K))) :
    π (hypOf v hv) = hypOf (h v) (apply_ne_zero_perm h0 hv) :=
  Subtype.ext (SetLike.coe_injective ((hπ _).trans (image_ker_dotL hgh v)))

/-- Under `ψ = phi⁻¹`, the group induced on hyperplanes by `S ≤ ΓL(K^d)` is the group induced on
points, provided `S` contains a dual of each of its elements. -/
theorem map_hypImage_eq (S : Subgroup (Perm (Fin d → K)))
    (hdual : ∀ g ∈ S, ∃ h ∈ S, IsDualPair g h) (h0 : ∀ g ∈ S, g 0 = 0) :
    (hypImage K _ S).map (permCongrHom (phiEquiv K d).symm).toMonoidHom = projImage K _ S h0 := by
  ext π'
  constructor
  · rintro ⟨π, ⟨g, hg, hπ⟩, rfl⟩
    obtain ⟨h, hh, hgh⟩ := hdual g hg
    refine ⟨h, hh, fun v hv => ⟨apply_ne_zero_perm (h0 h hh) hv, ?_⟩⟩
    change (phiEquiv K d).symm (π ((phiEquiv K d).symm.symm (Projectivization.mk K v hv))) = _
    rw [Equiv.symm_symm]
    change (phiEquiv K d).symm (π (hypOf v hv)) = _
    rw [hypOf_dual hgh (h0 h hh) v hv π hπ]
    exact (phiEquiv K d).symm_apply_apply (Projectivization.mk K (h v) _)
  · rintro ⟨h, hh, hπ'⟩
    obtain ⟨k, hk, hhk⟩ := hdual h hh
    refine ⟨(permCongrHom (phiEquiv K d).symm).symm π', ⟨k, hk, fun W => ?_⟩, ?_⟩
    · obtain ⟨p, rfl⟩ := phi_surjective W
      induction p using Projectivization.ind with
      | h v hv =>
      obtain ⟨hv', e⟩ := hπ' v hv
      change (((phiEquiv K d) (π' ((phiEquiv K d).symm (phi (Projectivization.mk K v hv)))) :
        Hyp K (Fin d → K)).1 : Set (Fin d → K)) = _
      have e2 : (phiEquiv K d).symm (phi (Projectivization.mk K v hv)) =
          Projectivization.mk K v hv := (phiEquiv K d).symm_apply_apply (Projectivization.mk K v hv)
      rw [e2, e]
      change ((hypOf (h v) hv').1 : Set (Fin d → K)) = k '' ((hypOf v hv).1 : Set (Fin d → K))
      exact (image_ker_dotL hhk.symm v).symm
    · exact (permCongrHom (phiEquiv K d).symm).apply_symm_apply π'

/-- **The action on hyperplanes** (Proposition 4.5): with `ψ : Hyp K V ≃ ℙ K V` the inverse of
`[v] ↦ v^⊥`, `ψ PSL_d(K)^{hyp} ψ⁻¹ = PSL_d(K)` and `ψ PΓL_d(K)^{hyp} ψ⁻¹ = PΓL_d(K)`. -/
theorem hyperplane_action_iso [NeZero d] :
    ∃ ψ : Hyp K (Fin d → K) ≃ ℙ K (Fin d → K),
      (PSLhyp K (Fin d → K)).map (permCongrHom ψ).toMonoidHom = PSL K (Fin d → K) ∧
      (PGammaLhyp K (Fin d → K)).map (permCongrHom ψ).toMonoidHom = PGammaL K (Fin d → K) :=
  ⟨(phiEquiv K d).symm,
    map_hypImage_eq _ (fun _ hg => exists_dual_SLV hg) _,
    map_hypImage_eq _ (fun _ hg => exists_dual_GammaL hg) _⟩

end GaloisGroups.E2E

end
