import GaloisGroups.E2E.Geometry.AffCoord

/-!
# Affine coordinates: the frame points go to the axes (affine step)

`affMap_axis` is `affMap_eq` for frames with `e 0 = inl o`, with the additional information that the
affine bijection `α` maps the origin `ι o` to `0` and the points of the line through `o` in the
direction `e (j + 1)` onto the `j`-th coordinate axis.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

section Affine

variable {Ω : Type} {L : Ω → Ω → Ω → Prop} {k : ℕ}

variable {K : Type} [Field K]
/-- **Lemma 4.7, affine case.** For every affine frame, choice of third points and table
isomorphism, the computed affine coordinates are `ρ ∘ α ∘ ι` with `α ∈ AGL(K^{k+2})`. -/
theorem affMap_axis (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) (ι : Ω ≃ (Fin (k + 2) → K))
    (hι : IsLineIso L (AffOnLine (K := K)) ι) (o : Ω) {e u : Fin (k + 3) → Hat L o}
    (hfr : IsAffFrame L o e u) (he0 : e (i0 k) = Sum.inl o) {yf : Hat L o → Hat L o} (hyf : ThirdPts (LHat L o) e yf)
    {F₀ : Type} [Field F₀] {σ : Hat L o → F₀} (hσ : IsTableIso (LHat L o) e u σ) :
    ∃ ρ : K ≃+* F₀, ∃ α ∈ AGL K (Fin (k + 2) → K),
      (∀ x, affMap L o e u yf σ x = vmap ρ (k + 2) (α (ι x))) ∧ α (ι o) = 0 ∧
      ∀ (j : Fin (k + 2)) (S : DirO L o), e j.succ = Sum.inr S → ∀ x ∈ S.1,
        ∃ c : K, α (ι x) = c • (Pi.single j 1 : Fin (k + 2) → K) := by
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
  have hMv : ∀ v, M v = l⁻¹ • Fin.tail (g.symm (Fin.cons 0 v)) := fun v => rfl
  have hΦg : ∀ j : Fin (k + 3), Φ (e j) = mk K (g (ev K k j)) (g.map_ne_zero_iff.2 (ev_ne_zero K k j)) := by
    intro j
    rw [hΦψ, hE, stdE, projPerm_mk]
  have hevtail : ∀ j : Fin (k + 2), Fin.tail (ev K k j.succ) = (Pi.single j 1 : Fin (k + 2) → K) := by
    intro j
    ext i
    simp [Fin.tail, ev, Pi.single_apply, Fin.succ_inj]
  -- the origin goes to `0`
  have hαo : M (ι o) + b = 0 := by
    have h0 := hΦg (i0 k)
    rw [he0] at h0
    have h1 : Φ (Sum.inl o) = mk K (Fin.cons 1 (ι o - ι o)) (cons_one_ne_zero _) := rfl
    rw [h1] at h0
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h0
    rw [sub_self] at ha
    have hsymm : g.symm (Fin.cons 1 0) = a • ev K k (i0 k) := by
      rw [LinearEquiv.symm_apply_eq, map_smul]; exact ha.symm
    rw [hb, add_sub_cancel, hsymm, ev_i0_eq]
    ext i
    simp [Fin.tail]
  -- the directions of the frame go to the axes
  have haxis : ∀ (j : Fin (k + 2)) (S : DirO L o), e j.succ = Sum.inr S → ∀ x ∈ S.1,
      ∃ c : K, (Equiv.addRight b * linearToPerm K _ M) (ι x) = c • (Pi.single j 1 : Fin (k + 2) → K) := by
    intro j S hS x hx
    have h0 := hΦg j.succ
    rw [hS] at h0
    have h1 : Φ (Sum.inr S) = mk K (Fin.cons 0 (dirVec (hι.dirMap o S)))
        (cons_zero_ne_zero (dirVec_ne_zero _)) := rfl
    rw [h1] at h0
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h0
    have hsymm : g.symm (Fin.cons 0 (dirVec (hι.dirMap o S))) = a • ev K k j.succ := by
      rw [LinearEquiv.symm_apply_eq, map_smul]; exact ha.symm
    have hMd : M (dirVec (hι.dirMap o S)) = (l⁻¹ * a) • (Pi.single j 1 : Fin (k + 2) → K) := by
      rw [hMv, hsymm]
      have : Fin.tail (a • ev K k j.succ) = a • (Pi.single j 1 : Fin (k + 2) → K) := by
        rw [← hevtail j]; rfl
      rw [this, smul_smul]
    have hxS : ι x ∈ (hι.dirMap o S).1 := ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := (mem_dir_iff _ (ι x)).1 hxS
    refine ⟨t * (l⁻¹ * a), ?_⟩
    show M (ι x) + b = _
    rw [ht, map_add, map_smul, hMd, smul_smul]
    calc M (ι o) + ((t * (l⁻¹ * a)) • (Pi.single j 1 : Fin (k + 2) → K)) + b
        = (t * (l⁻¹ * a)) • (Pi.single j 1 : Fin (k + 2) → K) + (M (ι o) + b) := by abel
      _ = _ := by rw [hαo, add_zero]
  refine ⟨ρ, Equiv.addRight b * linearToPerm K _ M, (AGL K _).mul_mem
    (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ ⟨M, rfl⟩), fun x => ?_, hαo,
    haxis⟩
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
