import GaloisGroups.E2E.Geometry.AffineModel
import GaloisGroups.E2E.Geometry.RecognizeP

/-!
# Lemma 4.7, affine case: coordinates of `AG(k + 2, q)`, `q ≥ 3`

The algorithm forms the closure `Hat L o`, chooses an affine frame (`IsAffFrame`: `e 0` a point of
`Ω`, the `e j`, `j ≠ 0`, directions), third points and a table isomorphism `σ` of the base line, and
reads the affine coordinates `affMap x = (σ (coordWith (inl x) j))_{j ≠ 0}`.

`affMap_eq`: if `(Ω, L) ≅ AG(k + 2, K)` by `ι`, `|K| ≥ 3`, then for every such choice
`affMap = ρ ∘ α ∘ ι` for a field isomorphism `ρ` and an affine bijection `α ∈ AGL(K^{k+2})`. The
reason is that the collineation `g` of `coord_complete` maps the frame's directions to points at
infinity, so it preserves the hyperplane at infinity and acts on the affine points as an affine map.
Frames of this kind exist (`exists_affFrame`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

section RingEquivTable

variable {Ω : Type} {L : Ω → Ω → Ω → Prop} {K : Type*} [Field K] {k : ℕ}

theorem onBase_iff' {ψ' : Ω ≃ ℙ K (Fin (k + 3) → K)} (hψ' : IsLineIso L OnLine ψ')
    {e : Fin (k + 3) → Ω} (hE : ∀ i, ψ' (e i) = stdE K k i) (z : Ω) :
    OnBase L e z ↔ ∃ t, z = ψ'.symm (stdP K k t) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (hψ'.onJ _ _ _).1 h1
    rw [hE, hE, onJ_proj_iff] at h1'
    have h2' : ψ' z ≠ stdE K k (i1 k) := by rw [← hE]; exact ψ'.injective.ne h2
    obtain ⟨t, ht⟩ := onBase_std.1 ⟨h1', h2'⟩
    exact ⟨t, by rw [← ht, Equiv.symm_apply_apply]⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨h1, h2⟩ := onBase_std.2 ⟨t, rfl⟩
    refine ⟨(hψ'.onJ _ _ _).2 ?_, fun h => h2 ?_⟩
    · rw [hE, hE, Equiv.apply_symm_apply, onJ_proj_iff]
      exact h1
    · rw [← hE, ← h, Equiv.apply_symm_apply]

/-- A table isomorphism composed with the coordinate bijection of `coord_complete` is a field
isomorphism. -/
theorem exists_ringEquiv_of_tableIso {ψ' : Ω ≃ ℙ K (Fin (k + 3) → K)}
    (hψ' : IsLineIso L OnLine ψ') {e u : Fin (k + 3) → Ω} (hE : ∀ i, ψ' (e i) = stdE K k i)
    (hadd : ∀ s t, vsAdd L e u (ψ'.symm (stdP K k s)) (ψ'.symm (stdP K k t)) =
      ψ'.symm (stdP K k (s + t)))
    (hmul : ∀ s t, vsMul L e u (ψ'.symm (stdP K k s)) (ψ'.symm (stdP K k t)) =
      ψ'.symm (stdP K k (s * t)))
    {F₀ : Type} [Field F₀] {σ : Ω → F₀} (hσ : IsTableIso L e u σ) :
    ∃ ρ : K ≃+* F₀, ∀ t, σ (ψ'.symm (stdP K k t)) = ρ t := by
  set τ : K → Ω := fun t => ψ'.symm (stdP K k t)
  have hτB : ∀ t, OnBase L e (τ t) := fun t => (onBase_iff' hψ' hE _).2 ⟨t, rfl⟩
  have hτinj : Function.Injective τ := fun s t h => stdP_injective (ψ'.symm.injective h)
  have hρbij : Function.Bijective (σ ∘ τ) := by
    constructor
    · intro s t h
      exact hτinj (hσ.bij.injOn (hτB s) (hτB t) h)
    · intro c
      obtain ⟨z, hz, hzc⟩ := hσ.bij.surjOn (Set.mem_univ c)
      obtain ⟨t, rfl⟩ := (onBase_iff' hψ' hE z).1 hz
      exact ⟨t, hzc⟩
  refine ⟨{ Equiv.ofBijective _ hρbij with
      map_mul' := fun s t => by
        show σ (ψ'.symm (stdP K k (s * t))) = σ (ψ'.symm (stdP K k s)) * σ (ψ'.symm (stdP K k t))
        rw [← hmul, hσ.mul _ _ (hτB s) (hτB t)]
      map_add' := fun s t => by
        show σ (ψ'.symm (stdP K k (s + t))) = σ (ψ'.symm (stdP K k s)) + σ (ψ'.symm (stdP K k t))
        rw [← hadd, hσ.add _ _ (hτB s) (hτB t)] }, fun t => rfl⟩

end RingEquivTable

section Hyperplane

variable {K : Type*} [Field K] {k : ℕ}

theorem i0_eq_zero : i0 k = 0 := Fin.ext (by simp [i0])

theorem ev_i0_eq : ev K k (i0 k) = Fin.cons 1 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ev, i0_eq_zero]
  · simp [ev, i0_eq_zero, Fin.succ_ne_zero]

/-- A linear automorphism mapping the hyperplane `x_0 = 0` into itself maps it onto itself. -/
theorem preserves_hyp_symm (g : (Fin (k + 3) → K) ≃ₗ[K] (Fin (k + 3) → K))
    (hg : ∀ v : Fin (k + 3) → K, v 0 = 0 → g v 0 = 0) :
    ∀ w : Fin (k + 3) → K, w 0 = 0 → g.symm w 0 = 0 := by
  let H : Submodule K (Fin (k + 3) → K) := LinearMap.ker (LinearMap.proj 0)
  have hmem : ∀ v, v ∈ H ↔ v 0 = 0 := fun v => by simp [H]
  have hmaps : ∀ v ∈ H, (g : (Fin (k + 3) → K) →ₗ[K] (Fin (k + 3) → K)) v ∈ H :=
    fun v hv => (hmem _).2 (hg v ((hmem v).1 hv))
  let gH : H →ₗ[K] H := (g : (Fin (k + 3) → K) →ₗ[K] (Fin (k + 3) → K)).restrict hmaps
  have hinj : Function.Injective gH := fun a b h =>
    Subtype.ext (g.injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective gH := LinearMap.injective_iff_surjective.1 hinj
  intro w hw
  obtain ⟨v, hv⟩ := hsurj ⟨w, (hmem w).2 hw⟩
  have : g v.1 = w := congrArg Subtype.val hv
  rw [← this, LinearEquiv.symm_apply_apply]
  exact (hmem _).1 v.2

end Hyperplane

section Affine

variable {Ω : Type} {L : Ω → Ω → Ω → Prop} {k : ℕ}

/-- An affine frame of the closure: `e 0` a point of `Ω`, the other `e j` directions. -/
def IsAffFrame (L : Ω → Ω → Ω → Prop) (o : Ω) (e u : Fin (k + 3) → Hat L o) : Prop :=
  IsFrame (LHat L o) e u ∧ (∃ x, e (i0 k) = .inl x) ∧ ∀ j, j ≠ i0 k → ∃ S, e j = .inr S

/-- The computed affine coordinates. -/
noncomputable def affMap (L : Ω → Ω → Ω → Prop) (o : Ω) (e u : Fin (k + 3) → Hat L o)
    (yf : Hat L o → Hat L o) {F₀ : Type} [Field F₀] (σ : Hat L o → F₀) (x : Ω) :
    Fin (k + 2) → F₀ :=
  fun j => σ (coordWith (LHat L o) e u yf (.inl x) j.succ)

theorem not_inl_mem_H0 {o : Ω} {e : Fin (k + 3) → Hat L o}
    (he : ∀ j, j ≠ i0 k → ∃ S, e j = .inr S) (x : Ω) : (Sum.inl x : Hat L o) ∉ H0 (LHat L o) e := by
  have hcl : IsClosedL (LHat L o) (Set.range Sum.inr) := by
    rintro _ ⟨S, rfl⟩ _ ⟨S', rfl⟩ z hz
    rcases hz with rfl | rfl | ⟨-, hz⟩
    · exact ⟨S, rfl⟩
    · exact ⟨S', rfl⟩
    · rcases z with c | S''
      · exact absurd hz (by simp [LHat])
      · exact ⟨S'', rfl⟩
  have hsub : e '' {i | i ≠ i0 k} ⊆ Set.range Sum.inr := by
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨S, hS⟩ := he j hj
    exact ⟨S, hS.symm⟩
  intro hx
  obtain ⟨S, hS⟩ := spanL_min hsub hcl hx
  exact Sum.inr_ne_inl hS

variable {K : Type} [Field K]

/-- **Lemma 4.7, affine case.** For every affine frame, choice of third points and table
isomorphism, the computed affine coordinates are `ρ ∘ α ∘ ι` with `α ∈ AGL(K^{k+2})`. -/
theorem affMap_eq (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) (ι : Ω ≃ (Fin (k + 2) → K))
    (hι : IsLineIso L (AffOnLine (K := K)) ι) (o : Ω) {e u : Fin (k + 3) → Hat L o}
    (hfr : IsAffFrame L o e u) {yf : Hat L o → Hat L o} (hyf : ThirdPts (LHat L o) e yf)
    {F₀ : Type} [Field F₀] {σ : Hat L o → F₀} (hσ : IsTableIso (LHat L o) e u σ) :
    ∃ ρ : K ≃+* F₀, ∃ α ∈ AGL K (Fin (k + 2) → K),
      ∀ x, affMap L o e u yf σ x = vmap ρ (k + 2) (α (ι x)) := by
  set Φ : Hat L o ≃ ℙ K (Fin (k + 3) → K) := (hι.hatMap o).trans (psiHat (o := ι o)) with hΦdef
  have hΦ : IsLineIso (LHat L o) OnLine Φ := (hι.isLineIso_hat o).trans (isLineIso_psiHat h3)
  obtain ⟨ψ', hψ', ⟨g, hg⟩, hE, hU, hadd, hmul, hcoord⟩ := coord_complete Φ hΦ hfr.1 hyf
  obtain ⟨ρ, hρ⟩ := exists_ringEquiv_of_tableIso hψ' hE hadd hmul hσ
  have hΦψ : ∀ z, Φ z = projPerm g (ψ' z) := fun z => by rw [hg]; simp
  -- `g` maps the hyperplane `x_0 = 0` into itself
  have hgE : ∀ j, j ≠ i0 k → g (ev K k j) 0 = 0 := by
    intro j hj
    obtain ⟨S, hS⟩ := hfr.2.2 j hj
    have h1 := hΦψ (e j)
    rw [hE, stdE, projPerm_mk, hS] at h1
    have h2 : Φ (Sum.inr S) = mk K (Fin.cons 0 (dirVec (hι.dirMap o S)))
        (cons_zero_ne_zero (dirVec_ne_zero _)) := rfl
    rw [h2, mk_eq_mk_iff'] at h1
    obtain ⟨c, hc⟩ := h1
    have h0 := congrFun hc 0
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exfalso
      rw [h, zero_smul] at hc
      exact cons_zero_ne_zero (dirVec_ne_zero _) hc.symm
    · exact h
  have hgH : ∀ v : Fin (k + 3) → K, v 0 = 0 → g v 0 = 0 := by
    intro v hv
    have hv0 : v (i0 k) = 0 := by rw [i0_eq_zero]; exact hv
    rw [eq_sum_erase v (i0 k), hv0, zero_smul, zero_add, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i hi => by rw [hgE i (Finset.ne_of_mem_erase hi), mul_zero]
  have hgsH := preserves_hyp_symm g hgH
  set l : K := g.symm (Fin.cons 1 0) 0 with hl
  have hl0 : l ≠ 0 := by
    intro h
    have h' := hgH (g.symm (Fin.cons 1 0)) h
    rw [LinearEquiv.apply_symm_apply] at h'
    simp at h'
  -- the linear part
  let M0 : (Fin (k + 2) → K) →ₗ[K] (Fin (k + 2) → K) :=
    { toFun := fun v => l⁻¹ • Fin.tail (g.symm (Fin.cons 0 v))
      map_add' := fun v w => by
        rw [show (Fin.cons 0 (v + w) : Fin (k + 3) → K) = Fin.cons 0 v + Fin.cons 0 w by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp, map_add]
        ext j; simp [Fin.tail, mul_add]
      map_smul' := fun c v => by
        rw [show (Fin.cons 0 (c • v) : Fin (k + 3) → K) = c • Fin.cons 0 v by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp, map_smul]
        ext j; simp [Fin.tail]; ring }
  have hM0inj : Function.Injective M0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : Fin.tail (g.symm (Fin.cons 0 v)) = 0 := by
      have := congrArg (fun w => l • w) hv
      simpa [M0, smul_smul, mul_inv_cancel₀ hl0] using this
    have h2 : g.symm (Fin.cons 0 v) = 0 := by
      rw [← Fin.cons_self_tail (g.symm (Fin.cons 0 v)), h1, hgsH _ (by simp)]
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    have h3 : (Fin.cons 0 v : Fin (k + 3) → K) = 0 := by
      have := congrArg g h2
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this
    funext j
    have := congrFun h3 j.succ
    simpa using this
  let M : (Fin (k + 2) → K) ≃ₗ[K] (Fin (k + 2) → K) :=
    LinearEquiv.ofBijective M0 ⟨hM0inj, LinearMap.injective_iff_surjective.1 hM0inj⟩
  set b : Fin (k + 2) → K := l⁻¹ • Fin.tail (g.symm (Fin.cons 1 0)) - M (ι o) with hb
  refine ⟨ρ, Equiv.addRight b * linearToPerm K _ M, (AGL K _).mul_mem
    (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ ⟨M, rfl⟩), fun x => ?_⟩
  obtain ⟨c, hc, hcx, hci⟩ := hcoord (.inl x)
  have hnot := not_inl_mem_H0 hfr.2.2 x
  -- the `0`-th coordinate is `1`
  have hc0 : c (i0 k) = 1 := by
    have h1 := hci (i0 k)
    unfold coordWith at h1
    rw [if_neg hnot, if_pos rfl] at h1
    have h2 : u (i1 k) = ψ'.symm (stdP K k 1) := by
      rw [Equiv.eq_symm_apply, hU, stdU1]; rfl
    rw [h2] at h1
    exact (stdP_injective (ψ'.symm.injective h1)).symm
  -- `c = l⁻¹ g⁻¹ [1 : ι x - ι o]`
  have hψx : ψ' (Sum.inl x) = mk K (g.symm (Fin.cons 1 (ι x - ι o))) (by
      simpa using cons_one_ne_zero (ι x - ι o)) := by
    have : ψ' (Sum.inl x) = (projPerm g).symm (Φ (Sum.inl x)) := by rw [hΦψ]; simp
    rw [this, projPerm_symm, show Φ (Sum.inl x) = mk K (Fin.cons 1 (ι x - ι o))
      (cons_one_ne_zero _) from rfl, projPerm_mk]
  rw [hψx, mk_eq_mk_iff'] at hcx
  obtain ⟨a, ha⟩ := hcx
  have hsplit : g.symm (Fin.cons 1 (ι x - ι o)) =
      g.symm (Fin.cons 1 0) + g.symm (Fin.cons 0 (ι x - ι o)) := by
    rw [← map_add]; congr 1
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have ha' : a = l⁻¹ := by
    have := congrFun ha (i0 k)
    rw [hc0, i0_eq_zero, hsplit, Pi.smul_apply, Pi.add_apply,
      hgsH (Fin.cons 0 (ι x - ι o)) (by simp), add_zero,
      ← hl, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this
  funext j
  unfold affMap
  rw [hci, hρ, vmap_apply]
  congr 1
  have hα : (Equiv.addRight b * linearToPerm K _ M) (ι x) = M (ι x) + b := rfl
  have hM : ∀ v, M v = l⁻¹ • Fin.tail (g.symm (Fin.cons 0 v)) := fun v => rfl
  have hlin : g.symm (Fin.cons 0 (ι x - ι o)) =
      g.symm (Fin.cons 0 (ι x)) - g.symm (Fin.cons 0 (ι o)) := by
    rw [← map_sub g.symm (Fin.cons 0 (ι x)) (Fin.cons 0 (ι o))]; congr 1
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [← ha, ha', hsplit, hα, hlin]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hb, hM, Fin.tail]
  ring
end Affine

end GaloisGroups.E2E.Geometry
