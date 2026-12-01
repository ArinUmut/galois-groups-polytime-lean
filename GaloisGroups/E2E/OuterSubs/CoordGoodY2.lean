import GaloisGroups.E2E.OuterSubs.CoordFastY2

/-!
# Family (Y2): the coordinatization clause

The target statement of the `(Y2)` branch, in the abstract form used by the dispatcher: given the
complex and residue orbit partitions (3-sets, 3-tuples, 4-tuples) of the groups `GalLab f ℓ` and
`GalLab f ℓ'`, the program `coordFastY2` returns a permutation `ιp` with `ιp * relab ℓ ℓ'` in
`genGroup gA = tr ι⁻¹ (Sp(V,B))`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry GaloisGroups.E2E.NumberTheoryProg

open scoped LinearAlgebra.Projectivization

/-- **`(Y2)`: the coordinatization at a good prime.** -/
theorem coordFastY2_exists_good {f : ℤ[X]} [NeZero f.natDegree] {ℓ ℓ' : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    {p e m : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hm : 4 ≤ m)
    (hK : Nat.card (GaloisField p e) = 2)
    {B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    {ι : Fin f.natDegree ≃ (Fin m → GaloisField p e)}
    (hS : ASp (GaloisField p e) B ≤ tr ι (GalLab f ℓ))
    (hA : tr ι (GalLab f ℓ) ≤ AGammaSp (GaloisField p e) B)
    (hgenA : genGroup gA = tr ι.symm (AGammaSp (GaloisField p e) B))
    (lit : Literature)
    {O3 R3 : List (List (Finset (Fin f.natDegree)))}
    {outT3 resT3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    {outT4 resT4 : List (List (Fin 4 ↪ Fin f.natDegree))}
    (hO3 : OrbitOK (GalLab f ℓ) O3) (hR3 : OrbitOK (GalLab f ℓ') R3)
    (houtT3 : TupOK 3 (GalLab f ℓ) outT3) (houtT4 : TupOK 4 (GalLab f ℓ) outT4)
    (hresT3 : TupOK 3 (GalLab f ℓ') resT3) (hresT4 : TupOK 4 (GalLab f ℓ') resT4) :
    ∃ ιp : Perm (Fin f.natDegree),
      coordFastY2 O3 R3 outT3 resT3 outT4 resT4 = some ιp ∧
        ιp * relab ℓ ℓ' ∈ genGroup gA := by
  classical
  have hFintype : Fintype (GaloisField p e) := Fintype.ofFinite _
  -- (1) the group is `ASp`
  have hG : tr ι (GalLab f ℓ) = ASp (GaloisField p e) B :=
    le_antisymm (hA.trans (AGammaSp_eq_ASp_two hK B).le) hS
  have hgen : genGroup gA = tr ι.symm (ASp (GaloisField p e) B) := by
    rw [hgenA, AGammaSp_eq_ASp_two hK B]
  -- (2) `n = 2^m`
  have hn : f.natDegree = 2 ^ m := by
    have h1 := Nat.card_congr ι
    rw [Nat.card_fin, Nat.card_fun, hK, Nat.card_fin] at h1
    exact h1
  have hlog : Nat.log 2 f.natDegree = m := by
    rw [hn, Nat.log_pow (by norm_num : 1 < 2)]
  -- (3) the ring equivalence with `𝔽₂`
  have hcard : Fintype.card (GaloisField p e) = Fintype.card (ZMod 2) := by
    rw [← Nat.card_eq_fintype_card, hK]; simp
  let ρ : GaloisField p e ≃+* ZMod 2 := FiniteField.ringEquivOfCardEq hcard
  let ι₀ : Fin f.natDegree ≃ (Fin m → ZMod 2) := ι.trans (vmap ρ m)
  let B₀ : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2) := formMap ρ B
  have hB₀a : B₀.IsAlt := formMap_isAlt ρ hBa
  have hB₀n : B₀.Nondegenerate := formMap_nondegenerate ρ hBn
  have hG₀ : tr ι₀ (GalLab f ℓ) = ASp (ZMod 2) B₀ := by
    show tr (ι.trans (vmap ρ m)) (GalLab f ℓ) = ASp (ZMod 2) B₀
    rw [← tr_trans, hG, tr_vmap_ASp]
  -- (4) the residue side
  set ρ' : Perm (Fin f.natDegree) := relab ℓ ℓ' with hρ'def
  let ρi : Perm (Fin f.natDegree) := ρ'⁻¹
  let ι₀' : Fin f.natDegree ≃ (Fin m → ZMod 2) := ρi.trans ι₀
  have hgal : GalLab f ℓ' = tr ρ' (GalLab f ℓ) := by
    rw [galLab_eq_conjSub, hρ'def, conjSub_eq_tr]
  have hcomp : ρ'.trans ι₀' = ι₀ := by
    refine Equiv.ext fun x => ?_
    show ι₀' (ρ' x) = ι₀ x
    show ι₀ (ρi (ρ' x)) = ι₀ x
    rw [show ρi (ρ' x) = x from Equiv.symm_apply_apply ρ' x]
  have hG₀' : tr ι₀' (GalLab f ℓ') = ASp (ZMod 2) B₀ := by
    rw [hgal]
    show tr (ρi.trans ι₀) (tr ρ' (GalLab f ℓ)) = ASp (ZMod 2) B₀
    rw [tr_trans ρ' (ρi.trans ι₀) (GalLab f ℓ), hcomp, hG₀]
  -- (5) the completion relations
  have hSp : SpTransPairs := spTransPairs_of_witt lit.wittSymplectic
  have hcp_c : ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (complB outT3 outT4 x y z w = true ↔ ι₀ w = ι₀ x + ι₀ y + ι₀ z) :=
    hcp2 (G := GalLab f ℓ) (ι := ι₀) (B := B₀) (tupOK_bridge.2 houtT3)
      (tupOK_bridge.2 houtT4) hB₀a hB₀n hG₀
  have hcp_r : ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (complB resT3 resT4 x y z w = true ↔ ι₀' w = ι₀' x + ι₀' y + ι₀' z) :=
    hcp2 (G := GalLab f ℓ') (ι := ι₀') (B := B₀) (tupOK_bridge.2 hresT3)
      (tupOK_bridge.2 hresT4) hB₀a hB₀n hG₀'
  -- (6) the searches succeed
  have hS₀ : ASp (ZMod 2) B₀ ≤ tr ι₀ (GalLab f ℓ) := hG₀ ▸ le_rfl
  have hA₀ : tr ι₀ (GalLab f ℓ) ≤ AGammaSp (ZMod 2) B₀ := by
    rw [hG₀, AGammaSp_eq_ASp_two card_zmod2]
  have hS₀' : ASp (ZMod 2) B₀ ≤ tr ι₀' (GalLab f ℓ') := hG₀' ▸ le_rfl
  have hA₀' : tr ι₀' (GalLab f ℓ') ≤ AGammaSp (ZMod 2) B₀ := by
    rw [hG₀', AGammaSp_eq_ASp_two card_zmod2]
  obtain ⟨Tc, hTc_mem, hTc_card, hTc_chk⟩ :=
    comp2_complete (G := GalLab f ℓ) (ι := ι₀) (B := B₀) (outT3 := outT3) (outT4 := outT4)
      (outS := O3) hSp hO3 (tupOK_bridge.2 houtT3) (tupOK_bridge.2 houtT4) hm hB₀a hB₀n
      hS₀ hA₀ (dflt : Fin f.natDegree)
  obtain ⟨Tc, hTc⟩ := y2Head3_isSome hTc_mem hTc_card hTc_chk
  obtain ⟨-, hTc_card', hTc_chk'⟩ := y2Head3_spec hTc
  obtain ⟨Tr, hTr_mem, hTr_card, hTr_chk⟩ :=
    comp2_complete (G := GalLab f ℓ') (ι := ι₀') (B := B₀) (outT3 := resT3) (outT4 := resT4)
      (outS := R3) hSp hR3 (tupOK_bridge.2 hresT3) (tupOK_bridge.2 hresT4) hm hB₀a hB₀n
      hS₀' hA₀' (dflt : Fin f.natDegree)
  obtain ⟨Tr, hTr⟩ := y2Head3_isSome hTr_mem hTr_card hTr_chk
  obtain ⟨-, hTr_card', hTr_chk'⟩ := y2Head3_spec hTr
  -- (7) the coordinate packages
  obtain ⟨Pc⟩ := exists_coordPack2 (cp := complB outT3 outT4) (o := (dflt : Fin f.natDegree))
    (ι := ι₀) hcp_c
  obtain ⟨Pr⟩ := exists_coordPack2 (cp := complB resT3 resT4) (o := (dflt : Fin f.natDegree))
    (ι := ι₀') hcp_r
  -- (8) the Gram forms are the reconstructed forms
  have hBDc : BD (gramM (complB outT3 outT4) (dflt : Fin f.natDegree) m O3 Tc) =
      formComp B₀ Pc.M :=
    BD_gramM_eq_formComp (B := B₀) (ι := ι₀) hSp hO3 hm hB₀a hB₀n hS₀ hA₀
      (dflt : Fin f.natDegree) hTc_card' hTc_chk' Pc
  have hBDr : BD (gramM (complB resT3 resT4) (dflt : Fin f.natDegree) m R3 Tr) =
      formComp B₀ Pr.M :=
    BD_gramM_eq_formComp (B := B₀) (ι := ι₀') hSp hR3 hm hB₀a hB₀n hS₀' hA₀'
      (dflt : Fin f.natDegree) hTr_card' hTr_chk' Pr
  have hGcn : (BD (gramM (complB outT3 outT4) (dflt : Fin f.natDegree) m O3 Tc)).Nondegenerate := by
    rw [hBDc]; exact formComp_nondegenerate hB₀n Pc.M
  have hGrn : (BD (gramM (complB resT3 resT4) (dflt : Fin f.natDegree) m R3 Tr)).Nondegenerate := by
    rw [hBDr]; exact formComp_nondegenerate hB₀n Pr.M
  -- (9) the isometry
  obtain ⟨T, hT⟩ := Y2Coord.findIsom2_isSome hGcn hGrn
  obtain ⟨hTiso, hTbij, hTadd, hTsmul⟩ := Y2Coord.findIsom2_spec hT hGcn hGrn
  let Tlin : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := T, map_add' := hTadd, map_smul' := hTsmul }
  let Teq : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := LinearEquiv.ofBijective Tlin hTbij
  have hTeq_apply : ∀ u, Teq u = T u := fun _ => rfl
  let lam : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) := (Pr.M.trans Teq).trans Pc.M.symm
  have hlam_apply : ∀ u, lam u = Pc.M.symm (T (Pr.M u)) := fun _ => rfl
  have hlam_iso : ∀ u w, B₀ (lam u) (lam w) = B₀ u w := by
    intro u w
    rw [hlam_apply, hlam_apply]
    have h1 : B₀ (Pc.M.symm (T (Pr.M u))) (Pc.M.symm (T (Pr.M w))) =
        BD (gramM (complB outT3 outT4) (dflt : Fin f.natDegree) m O3 Tc)
          (T (Pr.M u)) (T (Pr.M w)) := by
      rw [hBDc]; rfl
    rw [h1, hTiso, hBDr]
    simp [formComp_apply]
  -- (10) the affine map
  set b : Fin m → ZMod 2 := ι₀ (dflt : Fin f.natDegree) - lam (ι₀ (ρi (dflt : Fin f.natDegree)))
    with hb
  set Φ : Perm (Fin m → ZMod 2) :=
    Equiv.addRight b * linearToPerm (ZMod 2) (Fin m → ZMod 2) lam with hΦ
  have hΦ_apply : ∀ v, Φ v = lam v + b := fun _ => rfl
  have hΦ_mem : Φ ∈ ASp (ZMod 2) B₀ := by
    refine ⟨linearToPerm (ZMod 2) (Fin m → ZMod 2) lam, ?_, b, fun v => rfl⟩
    exact ⟨lam, hlam_iso, rfl⟩
  -- (11) the output permutation
  have hcc_label : ∀ w : Fin m → ZMod 2,
      coordsY2 (complB outT3 outT4) (dflt : Fin f.natDegree) m
        (labelOf2 (complB outT3 outT4) (dflt : Fin f.natDegree) m w) = w := by
    intro w
    obtain ⟨y, rfl⟩ := cc_surjective Pc w
    rw [labelOf2_cc Pc y]
    rfl
  have hinj : Function.Injective (fun x => labelOf2 (complB outT3 outT4) (dflt : Fin f.natDegree) m
      (T (cc (complB resT3 resT4) (dflt : Fin f.natDegree) m x))) := by
    intro x y hxy
    have h2 := congrArg (coordsY2 (complB outT3 outT4) (dflt : Fin f.natDegree) m) hxy
    rw [hcc_label, hcc_label] at h2
    exact cc_injective Pr (hTbij.1 h2)
  set ιp : Perm (Fin f.natDegree) := permOfFun (fun x => labelOf2 (complB outT3 outT4)
    (dflt : Fin f.natDegree) m
    (T (cc (complB resT3 resT4) (dflt : Fin f.natDegree) m x))) with hιp
  have hιp_apply : ∀ x, ιp x = labelOf2 (complB outT3 outT4) (dflt : Fin f.natDegree) m
      (T (cc (complB resT3 resT4) (dflt : Fin f.natDegree) m x)) :=
    fun x => permOfFun_apply hinj x
  -- (12) the key computation
  have hkey : ∀ x, ι₀ (ιp (ρ' x)) = Φ (ι₀ x) := by
    intro x
    have h1 : coordsY2 (complB outT3 outT4) (dflt : Fin f.natDegree) m (ιp (ρ' x)) =
        T (coordsY2 (complB resT3 resT4) (dflt : Fin f.natDegree) m (ρ' x)) := by
      rw [hιp_apply (ρ' x)]
      change coordsY2 (complB outT3 outT4) (dflt : Fin f.natDegree) m
        (labelOf2 (complB outT3 outT4) (dflt : Fin f.natDegree) m
          (T (coordsY2 (complB resT3 resT4) (dflt : Fin f.natDegree) m (ρ' x)))) = _
      rw [hcc_label]
    have h2 : Pc.M (ι₀ (ιp (ρ' x)) - ι₀ (dflt : Fin f.natDegree)) =
        T (Pr.M (ι₀' (ρ' x) - ι₀' (dflt : Fin f.natDegree))) := by
      rw [← Pc.hco (ιp (ρ' x)), h1, Pr.hco (ρ' x)]
    have h3 : ι₀ (ιp (ρ' x)) - ι₀ (dflt : Fin f.natDegree) =
        lam (ι₀' (ρ' x) - ι₀' (dflt : Fin f.natDegree)) := by
      have hh := congrArg Pc.M.symm h2
      simp only [LinearEquiv.symm_apply_apply] at hh
      exact hh
    have h4 : ι₀' (ρ' x) = ι₀ x := by
      show ι₀ (ρi (ρ' x)) = ι₀ x
      rw [show ρi (ρ' x) = x from Equiv.symm_apply_apply ρ' x]
    rw [h4] at h3
    have h5 : ι₀' (dflt : Fin f.natDegree) = ι₀ (ρi (dflt : Fin f.natDegree)) := rfl
    rw [h5, map_sub] at h3
    rw [hΦ_apply, hb]
    have h3' : ι₀ (ιp (ρ' x)) = ι₀ (dflt : Fin f.natDegree) +
        (lam (ι₀ x) - lam (ι₀ (ρi (dflt : Fin f.natDegree)))) := by
      rw [← h3]; abel
    rw [h3']
    abel
  -- (13) the permutation is in the group
  have hΨ_mem : ιp * ρ' ∈ tr ι₀.symm (ASp (ZMod 2) B₀) := by
    rw [mem_tr, Equiv.symm_symm]
    have hperm : ι₀.permCongr (ιp * ρ') = Φ := by
      refine Equiv.ext fun v => ?_
      rw [Equiv.permCongr_apply]
      have := hkey (ι₀.symm v)
      simpa [Equiv.Perm.mul_apply] using this
    rw [hperm]
    exact hΦ_mem
  have htr : tr ι₀.symm (ASp (ZMod 2) B₀) = tr ι.symm (ASp (GaloisField p e) B) := by
    have h1 : ι₀.symm = (vmap ρ m).symm.trans ι.symm := rfl
    rw [h1, ← tr_trans (vmap ρ m).symm ι.symm (ASp (ZMod 2) B₀),
      show ASp (ZMod 2) B₀ = tr (vmap ρ m) (ASp (GaloisField p e) B) from (tr_vmap_ASp ρ B).symm,
      tr_symm_tr]
  refine ⟨ιp, ?_, ?_⟩
  · rw [coordFastY2_fast_eq_slow]
    unfold coordFastY2Slow
    dsimp only
    rw [hlog, hTc, hTr]
    dsimp only
    rw [hT]
  · rw [hgen, ← htr]
    exact hΨ_mem

end GaloisGroups.E2E.OuterSubs
