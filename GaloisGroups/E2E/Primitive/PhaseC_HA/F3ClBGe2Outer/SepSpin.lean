import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.SepMult

/-!
# Spinor `E_spin` Lemmas (`PhaseC_HA/F3ClBGe2Outer/SepSpin.lean`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section
section SepSpin

variable {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}

private lemma eval_varSLP {n : ℕ} {R : Type*} [CommRing R] (v : Fin n) (x : Fin n → R) :
    (varSLP v).eval x = x v := by
  simp [varSLP, SLP.eval, SLP.values, slpScan, SLPGate.eval]

private lemma prod_X_add_C_natDegree_le {R : Type*} [CommRing R] (cs : List R) :
    (cs.map fun c => Polynomial.X + Polynomial.C c).prod.natDegree ≤ cs.length := by
  induction cs with
  | nil => simp
  | cons c t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hx : (Polynomial.X : Polynomial R).natDegree ≤ 1 := Polynomial.natDegree_X_le
    have hc : (Polynomial.C c).natDegree = 0 := Polynomial.natDegree_C c
    have hxc : (Polynomial.X + Polynomial.C c).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le Polynomial.X (Polynomial.C c)).trans (by omega)
    exact (Polynomial.natDegree_mul_le).trans (by omega)

/-! ### Section 5: Spinor `E_spin` (`s1Pts` for even `a₀`, `c2DeltaProjVdmSLP` for odd `a₀`) -/

set_option maxHeartbeats 600000 in
lemma c2_Espin_even_props [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (hp2 : M.p ≠ 2)
    (hxt : M.polar.xType = .orth) (ha_even : M.a₀ % 2 = 0)
    {Qmat : Fin M.a₀ → Fin M.a₀ → (Fin M.dQ → ZMod M.p)}
    {Qform : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hQ_some : M.polar.omegaQ = some Qmat) (hQnd : (QuadraticMap.polarBilin Qform).Nondegenerate)
    (hQeq : ∀ u, Qform u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0)
    {e₀ w₀ : Fin M.a₀ → GaloisField M.p M.dQ} {he0 : Qform e₀ ≠ 0} {hw0 : Qform w₀ ≠ 0}
    (he0_Q : Qform e₀ = 1) (hw0_nsq : ¬ IsSquare (Qform w₀))
    {gSO : Perm (Fin f.natDegree)}
    (hgSO_tmul : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Qform e₀ he0 (reflV Qform w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w) :
    let Q := M.p ^ M.dQ
    let w0 := stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩
    let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)
    let s1Pts := ((allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
      evalQuadMat C.ops M.a₀ qMat u == C.ops.one).map fun u =>
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)
    let dSLP := vdmSubsetSLP (s1Pts.map varSLP) ((List.finRange f.natDegree).take s1Pts.length)
    s1Pts.length ≤ f.natDegree ∧ s1Pts.Nodup ∧
    (∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, dSLP.eval (x ∘ ⇑s) = dSLP.eval x) ∧
    (∀ x : Fin f.natDegree → ℂ, dSLP.eval (x ∘ ⇑gSO) = -dSLP.eval x) ∧
    (∀ y : Fin f.natDegree → ℂ, Function.Injective y → dSLP.eval y ≠ 0) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  intro Q w0 qMat s1Pts dSLP
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  have hw0_nz : ∃ m, C.ρ (w0 m) ≠ 0 := ⟨⟨0, by have := M.hb; omega⟩, by simp [w0, stdBasisVecQ, C.hT.2.1]⟩
  have hofA_inj : Function.Injective fun u : Fin M.a₀ → Fin Q =>
      c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i) := c2_ofA_inj C hw0_nz
  have hs1_len : s1Pts.length ≤ f.natDegree := (c2_lines_len_le C (ζ := C.ops.zero)).2.2 qMat
  have hs1_nd : s1Pts.Nodup :=
    ((allVecsListQ_nodup (List.nodup_finRange Q) M.a₀).filter _).map hofA_inj
  have hQ_eval : ∀ u, Qform (vecOf C.ρ u) = C.ρ (evalQuadMat C.ops M.a₀ qMat u) := fun u => by
    rw [evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, hQeq, quadFormOfMat]
    simp only [QuadraticMap.coe_mk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp only [qMat, C2Ctx.ρ, Equiv.trans_apply, Equiv.symm_apply_apply, vecOf]; ring
    · rfl
  have hs1_iff : ∀ z, z ∈ s1Pts ↔ ∃ v : V, Qform v = 1 ∧ z = c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (C.ρ.symm (v i)) := by
    intro z; simp only [s1Pts, List.mem_map, List.mem_filter, mem_allVecsListQ, List.mem_finRange,
      implies_true, true_and, beq_iff_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨vecOf C.ρ u, by rw [hQ_eval, hu, C.hT.2.1], ?_⟩
      congr 1; ext i m; simp [vecOf]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i => C.ρ.symm (v i), C.ρ.injective ?_, rfl⟩
      have hvec : vecOf C.ρ (fun i => C.ρ.symm (v i)) = v := funext fun i => by simp [vecOf]
      rw [← hQ_eval, hvec, C.hT.2.1, hv]
  let S₁ : Finset V := Finset.univ.filter fun v => Qform v = 1
  have hS₁ : ∀ v, v ∈ S₁ ↔ Qform v = 1 := fun v => by simp [S₁]
  let ofV : V → Fin f.natDegree := fun v => c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (C.ρ.symm (v i))
  have hofV_inj : Function.Injective ofV := fun v₁ v₂ h => by
    have := hofA_inj h; ext i; exact C.ρ.symm.injective (congrFun this i)
  let eS : Fin s1Pts.length ≃ S₁ :=
    { toFun := fun i =>
        let z := s1Pts[i.1]'i.2
        have hz : ∃ v, Qform v = 1 ∧ z = ofV v := (hs1_iff z).1 (List.getElem_mem i.2)
        ⟨Classical.choose hz, (hS₁ _).2 (Classical.choose_spec hz).1⟩
      invFun := fun v =>
        have hz : ofV v.1 ∈ s1Pts := (hs1_iff _).2 ⟨v.1, (hS₁ v.1).1 v.2, rfl⟩
        let k := Classical.choose (List.mem_iff_getElem.1 hz)
        ⟨k, (Classical.choose_spec (List.mem_iff_getElem.1 hz)).1⟩
      left_inv := fun i => by
        dsimp only; ext
        have hz : ∃ v, Qform v = 1 ∧ s1Pts[i.1]'i.2 = ofV v := (hs1_iff _).1 (List.getElem_mem i.2)
        have hveq : ofV (Classical.choose hz) = s1Pts[i.1]'i.2 := (Classical.choose_spec hz).2.symm
        have hz2 : ofV (Classical.choose hz) ∈ s1Pts := (hs1_iff _).2 ⟨_, (Classical.choose_spec hz).1, rfl⟩
        have hspec := Classical.choose_spec (List.mem_iff_getElem.1 hz2)
        exact hs1_nd.getElem_inj_iff.1 (hspec.2.trans hveq)
      right_inv := fun v => by
        dsimp only; ext j
        have hz : ofV v.1 ∈ s1Pts := (hs1_iff _).2 ⟨v.1, (hS₁ v.1).1 v.2, rfl⟩
        have hspec := Classical.choose_spec (List.mem_iff_getElem.1 hz)
        have hz' : ∃ v', Qform v' = 1 ∧ s1Pts[Classical.choose (List.mem_iff_getElem.1 hz)]'hspec.1 = ofV v' :=
          (hs1_iff _).1 (List.getElem_mem hspec.1)
        exact congrFun (hofV_inj ((Classical.choose_spec hz').2.symm.trans hspec.2)) j }
  have heS_ofV : ∀ i : Fin s1Pts.length, ofV (eS i).1 = s1Pts[i.1]'i.2 := fun i => by
    dsimp only [eS]
    have hz := (hs1_iff (s1Pts[i.1]'i.2)).1 (List.getElem_mem i.2)
    exact (Classical.choose_spec hz).2.symm
  let actS : GOV K V Qform →* Perm S₁ :=
    { toFun := fun g =>
        { toFun := fun v => ⟨g.1 v.1, (hS₁ _).2 (by obtain ⟨L, hL, hQL⟩ := g.2; rw [hL]; change Qform (L v.1) = 1; rw [hQL]; exact (hS₁ v.1).1 v.2)⟩
          invFun := fun v => ⟨g.1.symm v.1, (hS₁ _).2 (by obtain ⟨L, hL, hQL⟩ := g.2; have h := hQL (L.symm v.1); simp only [LinearEquiv.apply_symm_apply] at h; rw [show (g.1.symm : Perm V) = L.symm.toEquiv from by rw [hL]; rfl]; change Qform (L.symm v.1) = 1; rw [← h]; exact (hS₁ v.1).1 v.2)⟩
          left_inv := fun v => Subtype.ext (g.1.symm_apply_apply v.1)
          right_inv := fun v => Subtype.ext (g.1.apply_symm_apply v.1) }
      map_one' := Equiv.ext fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl }
  have hrelabel_vdm : ∀ (π : Perm (Fin f.natDegree)) (gG : GOV K V Qform),
      (∀ v : V, π (ofV v) = ofV (gG.1 v)) →
      ∀ x : Fin f.natDegree → ℂ, dSLP.eval (x ∘ ⇑π) = (Perm.sign (eS.symm.permCongr (actS gG)) : ℂ) * dSLP.eval x := by
    intro π gG hact x
    let idxs := (List.finRange f.natDegree).take s1Pts.length
    let pts := s1Pts.map varSLP
    let σ : Perm (Fin idxs.length) := (finCongr (by simp [idxs, hs1_len])).symm.permCongr (eS.symm.permCongr (actS gG))
    let πp : Perm (Fin f.natDegree) :=
      { toFun := fun i => if hi : i.1 < s1Pts.length then
            ⟨((eS.symm.permCongr (actS gG)) ⟨i.1, hi⟩).1, lt_of_lt_of_le ((eS.symm.permCongr (actS gG)) ⟨i.1, hi⟩).2 hs1_len⟩
          else i
        invFun := fun i => if hi : i.1 < s1Pts.length then
            ⟨((eS.symm.permCongr (actS gG))⁻¹ ⟨i.1, hi⟩).1, lt_of_lt_of_le ((eS.symm.permCongr (actS gG))⁻¹ ⟨i.1, hi⟩).2 hs1_len⟩
          else i
        left_inv := fun i => by
          dsimp only
          by_cases hi1 : i.1 < s1Pts.length
          · have h2 := ((eS.symm.permCongr (actS gG)) ⟨i.1, hi1⟩).2
            simp only [hi1, h2, ↓reduceDIte]
            apply Fin.ext; dsimp only; simp only [Fin.eta]
            exact congrArg Fin.val (Equiv.symm_apply_apply (eS.symm.permCongr (actS gG)) ⟨i.1, hi1⟩)
          · simp only [hi1, ↓reduceDIte]
        right_inv := fun i => by
          dsimp only
          by_cases hi1 : i.1 < s1Pts.length
          · have h2 := ((eS.symm.permCongr (actS gG))⁻¹ ⟨i.1, hi1⟩).2
            simp only [hi1, h2, ↓reduceDIte]
            apply Fin.ext; dsimp only; simp only [Fin.eta]
            exact congrArg Fin.val (Equiv.apply_symm_apply (eS.symm.permCongr (actS gG)) ⟨i.1, hi1⟩)
          · simp only [hi1, ↓reduceDIte] }
    have hπp_lt : ∀ i (hi : i.1 < s1Pts.length), (πp i).1 = ((eS.symm.permCongr (actS gG)) ⟨i.1, hi⟩).1 :=
      fun i hi => by dsimp only [πp, Equiv.coe_fn_mk]; simp [hi]
    have hπp_ge : ∀ i, ¬ i.1 < s1Pts.length → πp i = i :=
      fun i hi => by dsimp only [πp, Equiv.coe_fn_mk]; simp [hi]
    have hpts : ∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x := by
      intro i
      by_cases hi : i.1 < s1Pts.length
      · have h2 := hπp_lt i hi
        have hi' : (πp i).1 < s1Pts.length := by
          rw [h2]; exact ((eS.symm.permCongr (actS gG)) ⟨i.1, hi⟩).2
        have hl1 : i.1 < pts.length := by rw [List.length_map]; exact hi
        have hl2 : (πp i).1 < pts.length := by rw [List.length_map]; exact hi'
        rw [List.getD_eq_getElem _ _ hl1, List.getD_eq_getElem _ _ hl2]
        dsimp only [pts]; simp only [List.getElem_map, eval_varSLP]
        congr 1
        have h1 : s1Pts[i.1]'hi = ofV (eS ⟨i.1, hi⟩).1 := (heS_ofV ⟨i.1, hi⟩).symm
        have h3 := heS_ofV ((eS.symm.permCongr (actS gG)) ⟨i.1, hi⟩)
        have hπ_fin : (⟨(πp i).1, hi'⟩ : Fin s1Pts.length) = (eS.symm.permCongr (actS gG)) ⟨i.1, hi⟩ :=
          Fin.ext h2
        have hs_eq := congrArg (fun idx : Fin s1Pts.length => s1Pts[idx.1]'idx.2) hπ_fin
        dsimp only at hs_eq
        have h_rhs : s1Pts[(πp i).1]'hi' = ofV ((actS gG) (eS ⟨i.1, hi⟩)).1 := by
          rw [hs_eq, ← h3]
          simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        have hact_g : ((actS gG) (eS ⟨i.1, hi⟩)).1 = gG.1 (eS ⟨i.1, hi⟩).1 := rfl
        rw [h1, hact (eS ⟨i.1, hi⟩).1, h_rhs, hact_g]
      · rw [hπp_ge i hi]
        have hnone1 : pts[i.1]? = none := List.getElem?_eq_none (by rw [List.length_map]; omega)
        simp [List.getD, hnone1, SLP.eval, SLP.values]
    have hidx : ∀ i : Fin idxs.length, πp idxs[i] = idxs[σ i] := by
      intro i
      have hi_len : idxs.length = s1Pts.length := by simp [idxs, hs1_len]
      have hi_s : i.1 < s1Pts.length := hi_len ▸ i.2
      have hidxs_i : idxs[i].1 = i.1 := by simp [idxs]
      have hidxs_fin : idxs[i] = ⟨i.1, lt_of_lt_of_le hi_s hs1_len⟩ := Fin.ext hidxs_i
      have hσ_i : (idxs[σ i]).1 = ((eS.symm.permCongr (actS gG)) ⟨i.1, hi_s⟩).1 := by
        simp [idxs, σ, Equiv.permCongr_apply]; rfl
      ext
      rw [hidxs_fin, hπp_lt ⟨i.1, lt_of_lt_of_le hi_s hs1_len⟩ hi_s, hσ_i]
    have hsign_eq : Perm.sign σ = Perm.sign (eS.symm.permCongr (actS gG)) :=
      Equiv.Perm.sign_permCongr _ _
    have hmain := vdmSubsetSLP_relabel_sign pts idxs x π πp σ hpts hidx
    have hcomp : (x ∘ ⇑π) = fun k => x (π k) := rfl
    dsimp only [dSLP]
    rw [hcomp]
    exact hmain.trans (by rw [hsign_eq])
  have hofV_tmul : ∀ v : V, C.ι (M.vecIdx (ofV v)) =
      C.eA.symm v ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (Pi.single ⟨0, by have := M.hb; omega⟩ 1) := fun v => by
    dsimp only [ofV]; rw [c2_ofA_w0_tmul C]; congr 2; ext i; simp [vecOf]
  refine ⟨hs1_len, hs1_nd, fun s hs x => ?_, fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨fA, hfA_X, _, _, hs_ofA⟩ := c2_S0_apply_ofA C hs
    have hpol := C.hXpol
    have hfA_Om : fA ∈ OmegaV K V Qform := by
      have hX_om : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom = OmegaV K V Qform := by
        rw [hxt] at hpol
        obtain ⟨Qm, hQ', Qf, _, hQe', hom, _⟩ := hpol
        obtain rfl : Qm = Qmat := Option.some.inj (hQ'.symm.trans hQ_some)
        have hQf_eq : Qf = Qform := QuadraticMap.ext fun u => (hQe' u).trans (hQeq u).symm
        rw [hQf_eq] at hom; exact hom
      exact hX_om ▸ hfA_X
    let gG : GOV K V Qform := ⟨fA, OmegaV_le_GOV Qform hfA_Om⟩
    have hact_s : ∀ v : V, s (ofV v) = ofV (gG.1 v) := fun v => by
      dsimp only [ofV]
      have hw0_eq : ∀ m, C.ρ (w0 m) = @algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) _ _ C.alg
          (@Pi.single (Fin M.b) (fun _ => GaloisField M.p M.f₀) _ _ ⟨0, by have := M.hb; omega⟩ (1 : GaloisField M.p M.f₀) m) := by
        intro m; dsimp only [w0, stdBasisVecQ]
        split_ifs with hm
        · have hm' : m = ⟨0, by have := M.hb; omega⟩ := beq_iff_eq.1 hm
          subst hm'; simp [C.hT.2.1]
        · have hm' : m ≠ ⟨0, by have := M.hb; omega⟩ := fun h => hm (beq_iff_eq.2 h)
          simp [hm', C.hT.1]
      have hvec : vecOf C.ρ (fun i => C.ρ.symm (v i)) = v := funext fun i => by simp [vecOf]
      exact (hs_ofA w0 _ hw0_eq (fun i => C.ρ.symm (v i))).trans (congrArg (c2FromTensorQ M C.eT)
        (funext₂ fun i m => congrArg (C.ops.mul (w0 m)) (congrArg C.ρ.symm (by rw [hvec]))))
    have hsign1 := omegaV_act_sign_one
      (actS.comp (Subgroup.inclusion (inf_le_left : SOV K V Qform ≤ GOV K V Qform))) hfA_Om
    change Perm.sign (actS gG) = 1 at hsign1
    rw [hrelabel_vdm s gG hact_s x, Equiv.Perm.sign_permCongr, hsign1]
    simp
  · let gG : GOV K V Qform := ⟨(reflV Qform e₀ he0).toEquiv * (reflV Qform w₀ hw0).toEquiv,
      (GOV K V Qform).mul_mem ⟨reflV Qform e₀ he0, rfl, reflV_Q Qform e₀ he0⟩
        ⟨reflV Qform w₀ hw0, rfl, reflV_Q Qform w₀ hw0⟩⟩
    have hact_gSO : ∀ v : V, gSO (ofV v) = ofV (gG.1 v) := fun v => by
      apply C.φ.injective; apply C.ι.injective; rw [C.hφ, C.hφ]
      rw [hgSO_tmul (ofV v) v _ (hofV_tmul v), hofV_tmul]; rfl
    rw [hrelabel_vdm gSO gG hact_gSO x, Equiv.Perm.sign_permCongr]
    let σe := actS ⟨(reflV Qform e₀ he0).toEquiv, ⟨reflV Qform e₀ he0, rfl, reflV_Q Qform e₀ he0⟩⟩
    let σw := actS ⟨(reflV Qform w₀ hw0).toEquiv, ⟨reflV Qform w₀ hw0, rfl, reflV_Q Qform w₀ hw0⟩⟩
    have hmul : actS gG = σe * σw := Equiv.ext fun v => Subtype.ext rfl
    rw [hmul, orthOdd_parity_even C.hdQ1 rfl hp2 (by have := C.hV.2.2.2.2.1; omega) ha_even
      Qform hQnd he0_Q hw0 hw0_nsq hS₁ (fun _ => rfl) (fun _ => rfl)]
    simp
  · apply vdmSubsetSLP_ne_zero
    intro i j hij
    have hi : i.1 < s1Pts.length := (lt_min_iff.1 (by simpa using i.2)).1
    have hj : j.1 < s1Pts.length := (lt_min_iff.1 (by simpa using j.2)).1
    have hi' : ((List.finRange f.natDegree).take s1Pts.length)[i].1 = i.1 := by simp
    have hj' : ((List.finRange f.natDegree).take s1Pts.length)[j].1 = j.1 := by simp
    dsimp only at hij
    rw [List.getD_eq_getElem _ _ (by simp [hi', hi]), List.getD_eq_getElem _ _ (by simp [hj', hj])] at hij
    simp only [List.getElem_map, eval_varSLP] at hij
    have hval := hy hij
    simp only [hi', hj'] at hval
    exact Fin.ext (hs1_nd.getElem_inj_iff.1 hval)

set_option maxHeartbeats 600000 in
lemma c2_Espin_odd_props [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (hp2 : M.p ≠ 2)
    (hxt : M.polar.xType = .orth) (ha_odd : M.a₀ % 2 = 1)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x)
    {Qmat : Fin M.a₀ → Fin M.a₀ → (Fin M.dQ → ZMod M.p)}
    {Qform : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hQ_some : M.polar.omegaQ = some Qmat) (hQnd : (QuadraticMap.polarBilin Qform).Nondegenerate)
    (hQeq : ∀ u, Qform u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0)
    {e₀ w₀ : Fin M.a₀ → GaloisField M.p M.dQ} {he0 : Qform e₀ ≠ 0} {hw0 : Qform w₀ ≠ 0}
    (he0_Q : Qform e₀ = 1) (hw0_nsq : ¬ IsSquare (Qform w₀))
    {gSO : Perm (Fin f.natDegree)}
    (hgSO_tmul : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Qform e₀ he0 (reflV Qform w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w) :
    let Q := M.p ^ M.dQ
    let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)
    let sLines := c2SingLinesPV C.eT M C.ops qMat ζ
    sLines.length ≤ f.natDegree ∧
    (∀ u₀ : ℕ, ∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ,
      (c2DeltaProjVdmSLP u₀ sLines).eval (x ∘ ⇑s) = (c2DeltaProjVdmSLP u₀ sLines).eval x) ∧
    (∀ u₀ : ℕ, ∀ x : Fin f.natDegree → ℂ,
      (c2DeltaProjVdmSLP u₀ sLines).eval (x ∘ ⇑gSO) = -(c2DeltaProjVdmSLP u₀ sLines).eval x) ∧
    (∀ (shifts : List (Perm (Fin f.natDegree))) (x : Fin f.natDegree → ℂ), Function.Injective x →
      ∃ u₀ ∈ List.range (shifts.length * sLines.length * sLines.length * Q + 1),
        ∀ c ∈ shifts, (c2DeltaProjVdmSLP u₀ sLines).eval (x ∘ ⇑c) ≠ 0) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  intro Q qMat sLines
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  let w0 := stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩
  have hw0_nz : ∃ m, C.ρ (w0 m) ≠ 0 := ⟨⟨0, by have := M.hb; omega⟩, by simp [w0, stdBasisVecQ, C.hT.2.1]⟩
  have hofA_inj : Function.Injective fun u : Fin M.a₀ → Fin Q =>
      c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i) := c2_ofA_inj C hw0_nz
  let ofV : V → Fin f.natDegree := fun v => c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (C.ρ.symm (v i))
  have hofV_inj : Function.Injective ofV := fun v₁ v₂ h => by
    have := hofA_inj h; ext i; exact C.ρ.symm.injective (congrFun this i)
  have hofV_tmul : ∀ v : V, C.ι (M.vecIdx (ofV v)) =
      C.eA.symm v ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (Pi.single ⟨0, by have := M.hb; omega⟩ 1) := fun v => by
    dsimp only [ofV]; rw [c2_ofA_w0_tmul C]; congr 2; ext i; simp [vecOf]
  have hs_len : sLines.length ≤ f.natDegree := (c2_lines_len_le C (ζ := ζ)).2.1 qMat
  have hQ_eval : ∀ u, Qform (vecOf C.ρ u) = C.ρ (evalQuadMat C.ops M.a₀ qMat u) := fun u => by
    rw [evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, hQeq, quadFormOfMat]
    simp only [QuadraticMap.coe_mk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp only [qMat, C2Ctx.ρ, Equiv.trans_apply, Equiv.symm_apply_apply, vecOf]; ring
    · rfl
  let singReps := (allNormVecsListQ C.ops (List.finRange Q) M.a₀).filter fun v =>
    evalQuadMat C.ops M.a₀ qMat v == C.ops.zero
  have hsing_nd : singReps.Nodup :=
    (allNormVecsListQ_nodup (List.nodup_finRange Q) C.h01 M.a₀).filter _
  have hQ2 : 2 ≤ Q := le_trans (Fact.out : M.p.Prime).two_le (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hcardK : Fintype.card K = Q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (by have := C.hdQ1; omega)]
  have hordζ : (C.ρ ζ) ^ (Q - 1) = 1 := by
    rw [← hcardK]; exact FiniteField.pow_card_sub_one_eq_one _ hζ0
  have hζ_pow_inj : ∀ k₁ k₂ : ℕ, k₁ < Q - 1 → k₂ < Q - 1 → (C.ρ ζ) ^ k₁ = (C.ρ ζ) ^ k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk1 hk2 heq
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ hk2 hk1 heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have h1 : (C.ρ ζ) ^ (k₂ - k₁) = 1 := mul_left_cancel₀ (pow_ne_zero k₁ hζ0) (by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq])
    have hdvd := primGen_dvd_of_pow_eq_one C.hdQ1 rfl hζ0 hζ (by ext; simpa using h1)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    omega
  have hsing_spec : ∀ v ∈ singReps, vecOf C.ρ v ≠ 0 ∧ Qform (vecOf C.ρ v) = 0 := fun v hv => by
    rw [List.mem_filter] at hv
    obtain ⟨j₀, _, hj₀, _⟩ := (mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01 v).1 hv.1
    refine ⟨fun h => (one_ne_zero : (1 : K) ≠ 0) (by have := congrFun h j₀; simp [vecOf, hj₀, C.hT.2.1] at this), ?_⟩
    rw [hQ_eval, beq_iff_eq.1 hv.2, C.hT.1]
  have hsing_uniq : ∀ v : V, v ≠ 0 → Qform v = 0 →
      ∃! sp ∈ singReps, ∃ c : K, c ≠ 0 ∧ v = c • vecOf C.ρ sp := by
    intro v hv0 hvQ
    have hexN : ∃ j : ℕ, ∃ h : j < M.a₀, v ⟨j, h⟩ ≠ 0 :=
      let ⟨j, hj⟩ := Function.ne_iff.1 hv0; ⟨j.1, j.2, hj⟩
    let j₀ : Fin M.a₀ := ⟨Nat.find hexN, (Nat.find_spec hexN).1⟩
    have hj₀_lt : ∀ j < j₀, v j = 0 := fun j hj => by_contra fun h => Nat.find_min hexN hj ⟨j.2, h⟩
    have hj₀_ne : v j₀ ≠ 0 := (Nat.find_spec hexN).2
    let c := v j₀
    let sp : Fin M.a₀ → Fin Q := fun i => C.ρ.symm (c⁻¹ * v i)
    have hsp_vec : vecOf C.ρ sp = c⁻¹ • v := funext fun i => by simp [vecOf, sp]; rfl
    have hsp_mem : sp ∈ singReps := by
      rw [List.mem_filter]; refine ⟨(mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01 sp).2 ?_, ?_⟩
      · refine ⟨j₀, fun j hj => C.ρ.injective ?_, C.ρ.injective ?_, fun _ => List.mem_finRange _⟩
        · simp [sp, hj₀_lt j hj, C.hT.1]
        · simp [sp, C.hT.2.1, inv_mul_cancel₀ hj₀_ne, c]
      · rw [beq_iff_eq]; apply C.ρ.injective; rw [← hQ_eval, hsp_vec, Qform.map_smul, smul_eq_mul, hvQ, mul_zero, C.hT.1]
    refine ⟨sp, ⟨hsp_mem, c, hj₀_ne, by rw [hsp_vec, smul_smul, mul_inv_cancel₀ hj₀_ne, one_smul]⟩, ?_⟩
    rintro sp' ⟨hsp', c', hc'0, heq'⟩
    have hsp'_norm := (mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01 sp').1 (List.mem_filter.1 hsp').1
    obtain ⟨j₁, hj₁_lt, hj₁_one, _⟩ := hsp'_norm
    have hj_eq : j₀ = j₁ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := congrFun heq' j₀; simp only [Pi.smul_apply, smul_eq_mul] at h
        have h0 : C.ρ (sp' j₀) = 0 := by rw [hj₁_lt j₀ hlt, C.hT.1]
        change c = c' * C.ρ (sp' j₀) at h; rw [h0, mul_zero] at h; exact hj₀_ne h
      · have h := congrFun heq' j₁; simp only [Pi.smul_apply, smul_eq_mul] at h
        have h0 : v j₁ = 0 := hj₀_lt j₁ hgt
        have h1 : C.ρ (sp' j₁) = 1 := by rw [hj₁_one, C.hT.2.1]
        change v j₁ = c' * C.ρ (sp' j₁) at h; rw [h0, h1, mul_one] at h; exact hc'0 h.symm
    subst hj_eq
    have hc_eq : c = c' := by
      have h := congrFun heq' j₀; simp only [Pi.smul_apply, smul_eq_mul] at h
      have h1 : C.ρ (sp' j₀) = 1 := by rw [hj₁_one, C.hT.2.1]
      change c = c' * C.ρ (sp' j₀) at h; rwa [h1, mul_one] at h
    subst hc_eq
    refine funext fun i => C.ρ.injective ?_
    have h := congrFun heq' i; simp only [Pi.smul_apply, smul_eq_mul] at h
    simpa [sp] using (eq_inv_mul_iff_mul_eq₀ hj₀_ne).2 (mul_comm c (C.ρ (sp' i)) ▸ h.symm)
  have hsLines_len : ∀ L ∈ sLines, L.length = Q - 1 ∧ L.Nodup := fun L hL => by
    unfold sLines c2SingLinesPV at hL
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hL
    have hv_nz : vecOf C.ρ v ≠ 0 := (hsing_spec v hv).1
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv_nz
    refine ⟨by dsimp only [Q]; simp, List.nodup_range.map_on fun k₁ hk1 k₂ hk2 heq => ?_⟩
    have h1 := congrArg C.ρ (congrFun (hofA_inj heq) j₀)
    simp only [vScale, C.hT.2.2.2.2.1, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1] at h1
    exact hζ_pow_inj k₁ k₂ (List.mem_range.1 hk1) (List.mem_range.1 hk2)
      (mul_right_cancel₀ hj₀ h1)
  have hsLines_eq : sLines = singReps.map fun v => (List.range (Q - 1)).map fun k =>
      c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ k) v i) := rfl
  have hsLines_disj : ∀ a b : Fin sLines.length, a ≠ b → ∃ p ∈ sLines[a.1]'a.2, p ∉ sLines[b.1]'b.2 := fun a b hab => by
    have ha_len : a.1 < singReps.length := by simpa [sLines, c2SingLinesPV] using a.2
    have hb_len : b.1 < singReps.length := by simpa [sLines, c2SingLinesPV] using b.2
    let va := singReps[a.1]'ha_len; let vb := singReps[b.1]'hb_len
    have hva_spec := hsing_spec va (List.getElem_mem ha_len)
    have hvb_spec := hsing_spec vb (List.getElem_mem hb_len)
    have h0lt : 0 < Q - 1 := by omega
    let p0 := ofV (vecOf C.ρ va)
    have hp0_mem : p0 ∈ sLines[a.1]'a.2 := by
      have ha_eq : sLines[a.1]'a.2 = (List.range (Q - 1)).map fun k =>
          c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ k) va i) := by
        simp only [hsLines_eq, List.getElem_map]; rfl
      rw [ha_eq]; refine List.mem_map.2 ⟨0, List.mem_range.2 h0lt, ?_⟩
      refine congrArg (c2FromTensorQ M C.eT) (funext₂ fun i m => congrArg (C.ops.mul (w0 m)) ?_)
      exact C.ρ.injective (by simp [vScale, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, vecOf])
    refine ⟨p0, hp0_mem, fun hmem => ?_⟩
    have hb_eq : sLines[b.1]'b.2 = (List.range (Q - 1)).map fun k =>
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ k) vb i) := by
      simp only [hsLines_eq, List.getElem_map]; rfl
    rw [hb_eq] at hmem
    obtain ⟨k, _, hk_eq⟩ := List.mem_map.1 hmem
    have hveq : vecOf C.ρ va = (C.ρ ζ ^ k) • vecOf C.ρ vb := by
      apply hofV_inj
      refine hk_eq.symm.trans ?_
      exact congrArg (c2FromTensorQ M C.eT) (funext₂ fun i m => congrArg (C.ops.mul (w0 m))
        (C.ρ.injective (by simp [vScale, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, vecOf])))
    have hu_eq := (hsing_uniq (vecOf C.ρ va) hva_spec.1 hva_spec.2).unique
      ⟨List.getElem_mem ha_len, 1, one_ne_zero, (one_smul _ _).symm⟩
      ⟨List.getElem_mem hb_len, C.ρ ζ ^ k, pow_ne_zero _ hζ0, hveq⟩
    exact hab (Fin.ext (hsing_nd.getElem_inj_iff.1 hu_eq))
  let sVec : Fin sLines.length → V := fun a =>
    vecOf C.ρ (singReps[a.1]'(by simpa [sLines, c2SingLinesPV] using a.2))
  have hsVec_spec : ∀ a, sVec a ≠ 0 ∧ Qform (sVec a) = 0 := fun a =>
    hsing_spec _ (List.getElem_mem _)
  haveI : Nontrivial V := ⟨⟨Pi.single ⟨0, by have := C.hV.2.2.2.2.1; omega⟩ 1, 0,
    fun h => (one_ne_zero : (1 : K) ≠ 0) (by
      have h0 := congrFun h ⟨0, by have := C.hV.2.2.2.2.1; omega⟩
      simp only [Pi.single_eq_same, Pi.zero_apply] at h0
      exact h0)⟩⟩
  have hstep : ∀ (g : GOV K V Qform) (a : Fin sLines.length),
      ∃! b : Fin sLines.length, ∃ c : K, c ≠ 0 ∧ g.1 (sVec a) = c • sVec b := fun g a => by
    have hg_ne : g.1 (sVec a) ≠ 0 :=
      GammaL_apply_ne_zero (g := ⟨g.1, (GOV_le_GammaOV Qform g.2).1⟩) (hsVec_spec a).1
    have hg_Q : Qform (g.1 (sVec a)) = 0 := by
      obtain ⟨L, hL, hQL⟩ := g.2; rw [hL]; change Qform (L (sVec a)) = 0; rw [hQL, (hsVec_spec a).2]
    obtain ⟨sp, ⟨hsp, c, hc0, heq⟩, huniq⟩ := hsing_uniq (g.1 (sVec a)) hg_ne hg_Q
    obtain ⟨b, hb, hsp_eq⟩ := List.getElem_of_mem hsp
    refine ⟨⟨b, by simpa [sLines, c2SingLinesPV] using hb⟩, ⟨c, hc0, ?_⟩, ?_⟩
    · dsimp only [sVec]; rw [hsp_eq]; exact heq
    · rintro b' ⟨c', hc'0, heq'⟩
      have hsp' := huniq (singReps[b'.1]'(by simpa [sLines, c2SingLinesPV] using b'.2))
        ⟨List.getElem_mem _, c', hc'0, heq'⟩
      exact Fin.ext (hsing_nd.getElem_inj_iff.1 (hsp'.trans hsp_eq.symm))
  let πFun : GOV K V Qform → Fin sLines.length → Fin sLines.length :=
    fun g a => Classical.choose (hstep g a).exists
  have hπ_ex : ∀ g a, ∃ c : K, c ≠ 0 ∧ g.1 (sVec a) = c • sVec (πFun g a) :=
    fun g a => Classical.choose_spec (hstep g a).exists
  have hπ_bij : ∀ g : GOV K V Qform, Function.Bijective (πFun g) := fun g =>
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a₁ a₂ ha => by
      obtain ⟨c₁, hc1, h1⟩ := hπ_ex g a₁; obtain ⟨c₂, hc2, h2⟩ := hπ_ex g a₂
      rw [ha] at h1
      have hsmul : ∀ (L : V ≃ₗ[K] V) (k : K) (v : V), L (k • v) = k • L v := fun L k v => L.map_smul k v
      obtain ⟨L, hL, _⟩ := g.2
      have hlin : g.1 (sVec a₁) = g.1 ((c₁ * c₂⁻¹) • sVec a₂) := by
        rw [h1, show (g.1 : Perm V) = L.toEquiv from hL, LinearEquiv.coe_toEquiv, L.map_smul,
          ← LinearEquiv.coe_toEquiv, ← hL, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hc2, mul_one]
      have ha_eq := (hsing_uniq (sVec a₁) (hsVec_spec a₁).1 (hsVec_spec a₁).2).unique
        ⟨List.getElem_mem _, 1, one_ne_zero, (one_smul _ _).symm⟩
        ⟨List.getElem_mem _, c₁ * c₂⁻¹, mul_ne_zero hc1 (inv_ne_zero hc2), g.1.injective hlin⟩
      exact Fin.ext (hsing_nd.getElem_inj_iff.1 ha_eq), rfl⟩
  let actSing : GOV K V Qform →* Perm (Fin sLines.length) :=
    { toFun := fun g => Equiv.ofBijective (πFun g) (hπ_bij g)
      map_one' := Equiv.ext fun a => by
        exact ((hstep 1 a).unique (hπ_ex 1 a) ⟨1, one_ne_zero, by simp⟩)
      map_mul' := fun g₁ g₂ => Equiv.ext fun a => by
        obtain ⟨c₂, hc2, h2⟩ := hπ_ex g₂ a
        obtain ⟨c₁, hc1, h1⟩ := hπ_ex g₁ (πFun g₂ a)
        obtain ⟨L₁, hL1, _⟩ := g₁.2
        have h12 : (g₁ * g₂).1 (sVec a) = (c₂ * c₁) • sVec (πFun g₁ (πFun g₂ a)) := by
          change g₁.1 (g₂.1 (sVec a)) = _
          rw [h2, show (g₁.1 : Perm V) = L₁.toEquiv from hL1, LinearEquiv.coe_toEquiv, L₁.map_smul,
            ← LinearEquiv.coe_toEquiv, ← hL1, h1, smul_smul]
        exact ((hstep (g₁ * g₂) a).unique (hπ_ex (g₁ * g₂) a) ⟨c₂ * c₁, mul_ne_zero hc2 hc1, h12⟩) }
  have hsLines_pt_mem : ∀ (a : Fin sLines.length) (k : ℕ), k < Q - 1 →
      ofV ((C.ρ ζ ^ k) • sVec a) ∈ sLines[a.1]'a.2 := fun a k hk => by
    have ha_len : a.1 < singReps.length := by simpa [sLines, c2SingLinesPV] using a.2
    have ha_eq : sLines[a.1]'a.2 = (List.range (Q - 1)).map fun j =>
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ j) (singReps[a.1]'ha_len) i) := by
      simp only [hsLines_eq, List.getElem_map]
    rw [ha_eq]; refine List.mem_map.2 ⟨k, List.mem_range.2 hk, ?_⟩
    exact congrArg (c2FromTensorQ M C.eT) (funext₂ fun i m => congrArg (C.ops.mul (w0 m))
      (C.ρ.injective (by simp [sVec, vScale, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, C.hT.2.2.2.2.1]; rfl)))
  have hsLines_mem_iff : ∀ (a : Fin sLines.length) (z : Fin f.natDegree),
      z ∈ sLines[a.1]'a.2 ↔ ∃ k < Q - 1, z = ofV ((C.ρ ζ ^ k) • sVec a) := fun a z => by
    have ha_len : a.1 < singReps.length := by simpa [sLines, c2SingLinesPV] using a.2
    have ha_eq : sLines[a.1]'a.2 = (List.range (Q - 1)).map fun j =>
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ j) (singReps[a.1]'ha_len) i) := by
      simp only [hsLines_eq, List.getElem_map]
    rw [ha_eq, List.mem_map]; constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, List.mem_range.1 hk, ?_⟩
      exact congrArg (c2FromTensorQ M C.eT) (funext₂ fun i m => congrArg (C.ops.mul (w0 m))
        (C.ρ.injective (by simp [sVec, vScale, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, C.hT.2.2.2.2.1]; rfl)))
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k, List.mem_range.2 hk, ?_⟩
      exact congrArg (c2FromTensorQ M C.eT) (funext₂ fun i m => congrArg (C.ops.mul (w0 m))
        (C.ρ.injective (by simp [sVec, vScale, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, C.hT.2.2.2.2.1]; rfl)))
  have hrelabel_vdm : ∀ (u₀ : ℕ) (π : Perm (Fin f.natDegree)) (gG : GOV K V Qform),
      (∀ v : V, π (ofV v) = ofV (gG.1 v)) →
      ∀ x : Fin f.natDegree → ℂ,
        (c2DeltaProjVdmSLP u₀ sLines).eval (x ∘ ⇑π) =
          (Perm.sign (actSing gG) : ℂ) * (c2DeltaProjVdmSLP u₀ sLines).eval x := by
    intro u₀ π gG hact x
    let idxs := (List.finRange f.natDegree).take sLines.length
    let pSLPs := sLines.map fun L => (lineProdExpr u₀ L).toSLP
    let σ : Perm (Fin idxs.length) := (finCongr (by simp [idxs, hs_len])).symm.permCongr (actSing gG)
    let πp : Perm (Fin f.natDegree) :=
      { toFun := fun i => if hi : i.1 < sLines.length then
            ⟨(actSing gG ⟨i.1, hi⟩).1, lt_of_lt_of_le (actSing gG ⟨i.1, hi⟩).2 hs_len⟩
          else i
        invFun := fun i => if hi : i.1 < sLines.length then
            ⟨((actSing gG)⁻¹ ⟨i.1, hi⟩).1, lt_of_lt_of_le ((actSing gG)⁻¹ ⟨i.1, hi⟩).2 hs_len⟩
          else i
        left_inv := fun i => by
          dsimp only
          by_cases hi1 : i.1 < sLines.length
          · have h2 := (actSing gG ⟨i.1, hi1⟩).2
            simp only [hi1, h2, ↓reduceDIte]
            apply Fin.ext; dsimp only; simp only [Fin.eta]
            exact congrArg Fin.val (Equiv.symm_apply_apply (actSing gG) ⟨i.1, hi1⟩)
          · simp only [hi1, ↓reduceDIte]
        right_inv := fun i => by
          dsimp only
          by_cases hi1 : i.1 < sLines.length
          · have h2 := ((actSing gG)⁻¹ ⟨i.1, hi1⟩).2
            simp only [hi1, h2, ↓reduceDIte]
            apply Fin.ext; dsimp only; simp only [Fin.eta]
            exact congrArg Fin.val (Equiv.apply_symm_apply (actSing gG) ⟨i.1, hi1⟩)
          · simp only [hi1, ↓reduceDIte] }
    have hline_perm : ∀ a : Fin sLines.length, ((sLines[a.1]'a.2).map ⇑π).Perm (sLines[(actSing gG a).1]'(actSing gG a).2) := by
      intro a
      have hnd1 : ((sLines[a.1]'a.2).map ⇑π).Nodup := (hsLines_len _ (List.getElem_mem a.2)).2.map π.injective
      have hnd2 : (sLines[(actSing gG a).1]'(actSing gG a).2).Nodup :=
        (hsLines_len _ (List.getElem_mem (actSing gG a).2)).2
      refine (List.perm_iff_count.2 ?_)
      have hsub : ∀ z, z ∈ (sLines[a.1]'a.2).map ⇑π ↔ z ∈ sLines[(actSing gG a).1]'(actSing gG a).2 := by
        intro z; rw [List.mem_map]; constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨k, _, rfl⟩ := (hsLines_mem_iff a w).1 hw
          rw [hact]
          obtain ⟨L, hL, _⟩ := gG.2
          obtain ⟨c, hc0, hca⟩ := hπ_ex gG a
          have hLmul : gG.1 ((C.ρ ζ ^ k) • sVec a) = ((C.ρ ζ ^ k) * c) • sVec (πFun gG a) := by
            rw [show (gG.1 : Perm V) = L.toEquiv from hL, LinearEquiv.coe_toEquiv, L.map_smul,
              ← LinearEquiv.coe_toEquiv, ← hL, hca, smul_smul]
          obtain ⟨k', hk', hk'eq⟩ := hζ (C.ρ ζ ^ k * c) (mul_ne_zero (pow_ne_zero _ hζ0) hc0)
          rw [hLmul, ← hk'eq]
          exact hsLines_pt_mem (actSing gG a) k' hk'
        · intro hz
          obtain ⟨k', hk', rfl⟩ := (hsLines_mem_iff (actSing gG a) z).1 hz
          obtain ⟨L, hL, _⟩ := gG.2
          obtain ⟨c, hc0, hca⟩ := hπ_ex gG a
          obtain ⟨m, hm, hmeq⟩ := hζ ((C.ρ ζ ^ k') * c⁻¹) (mul_ne_zero (pow_ne_zero _ hζ0) (inv_ne_zero hc0))
          refine ⟨ofV ((C.ρ ζ ^ m) • sVec a), hsLines_pt_mem a m hm, ?_⟩
          rw [hact]
          have hLmul : gG.1 ((C.ρ ζ ^ m) • sVec a) = (C.ρ ζ ^ k') • sVec (actSing gG a) := by
            rw [show (gG.1 : Perm V) = L.toEquiv from hL, LinearEquiv.coe_toEquiv, L.map_smul,
              ← LinearEquiv.coe_toEquiv, ← hL, hca, smul_smul, hmeq, mul_assoc, inv_mul_cancel₀ hc0, mul_one]; rfl
          rw [hLmul]
      exact fun z => by
        by_cases hz : z ∈ sLines[(actSing gG a).1]'(actSing gG a).2
        · rw [List.count_eq_one_of_mem hnd1 ((hsub z).2 hz), List.count_eq_one_of_mem hnd2 hz]
        · rw [List.count_eq_zero.2 (mt (hsub z).1 hz), List.count_eq_zero.2 hz]
    have hπp_lt : ∀ i (hi : i.1 < sLines.length), (πp i).1 = (actSing gG ⟨i.1, hi⟩).1 :=
      fun i hi => by dsimp only [πp, Equiv.coe_fn_mk]; simp [hi]
    have hπp_ge : ∀ i, ¬ i.1 < sLines.length → πp i = i :=
      fun i hi => by dsimp only [πp, Equiv.coe_fn_mk]; simp [hi]
    have hpts : ∀ i : Fin f.natDegree, (pSLPs.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) =
        (pSLPs.getD (πp i).1 ⟨[]⟩).eval x := by
      intro i
      by_cases hi : i.1 < sLines.length
      · have hpi_eq := hπp_lt i hi
        have hi' : (πp i).1 < sLines.length := by rw [hpi_eq]; exact (actSing gG ⟨i.1, hi⟩).2
        have hl1 : i.1 < pSLPs.length := by rw [List.length_map]; exact hi
        have hl2 : (πp i).1 < pSLPs.length := by rw [List.length_map]; exact hi'
        rw [List.getD_eq_getElem _ _ hl1, List.getD_eq_getElem _ _ hl2]
        dsimp only [pSLPs]; rw [List.getElem_map, List.getElem_map]
        simp only [SExpr.eval_toSLP, eval_lineProdExpr]
        have hmap_eq : (sLines[i.1]'hi).map (fun v => (u₀ : ℂ) + x (π v)) =
            ((sLines[i.1]'hi).map ⇑π).map (fun v => (u₀ : ℂ) + x v) := by
          rw [List.map_map]; rfl
        rw [hmap_eq]
        have hpi_fin : (⟨(πp i).1, hi'⟩ : Fin sLines.length) = actSing gG ⟨i.1, hi⟩ := Fin.ext hpi_eq
        have hs_eq := congrArg (fun idx : Fin sLines.length => sLines[idx.1]'idx.2) hpi_fin
        dsimp only at hs_eq
        rw [hs_eq]
        exact ((hline_perm ⟨i.1, hi⟩).map (fun v => (u₀ : ℂ) + x v)).prod_eq
      · rw [hπp_ge i hi]
        have hnone1 : pSLPs[i.1]? = none := List.getElem?_eq_none (by rw [List.length_map]; omega)
        simp [List.getD, hnone1, SLP.eval, SLP.values]
    have hidx : ∀ i : Fin idxs.length, πp idxs[i] = idxs[σ i] := by
      intro i
      have hi_len : idxs.length = sLines.length := by simp [idxs, hs_len]
      have hi_s : i.1 < sLines.length := hi_len ▸ i.2
      have hidxs_i : idxs[i].1 = i.1 := by simp [idxs]
      have hσ_i : (idxs[σ i]).1 = (actSing gG ⟨i.1, hi_s⟩).1 := by simp [idxs, σ, Equiv.permCongr_apply]; rfl
      ext
      rw [hπp_lt (idxs[i]) (hidxs_i ▸ hi_s), hσ_i]; congr 2; exact Fin.ext hidxs_i
    have hmain := vdmSubsetSLP_relabel_sign pSLPs idxs x π πp σ hpts hidx
    dsimp only [pSLPs, idxs] at hmain
    rw [show (x ∘ ⇑π) = fun k => x (π k) from rfl]
    dsimp only [c2DeltaProjVdmSLP]
    rw [hmain, Equiv.Perm.sign_permCongr]
  refine ⟨hs_len, fun u₀ s hs x => ?_, fun u₀ x => ?_, fun shifts x hinj => ?_⟩
  · obtain ⟨fA, hfA_X, _, _, hs_ofA⟩ := c2_S0_apply_ofA C hs
    have hpol := C.hXpol; rw [hxt] at hpol; dsimp only at hpol
    obtain ⟨Qm, hQ', Qf, _, hQe', hom, _⟩ := hpol
    obtain rfl : Qm = Qmat := Option.some.inj (hQ'.symm.trans hQ_some)
    have hQf_eq : Qf = Qform := QuadraticMap.ext fun u => (hQe' u).trans (hQeq u).symm
    rw [hQf_eq] at hom
    have hfA_Om : fA ∈ OmegaV K V Qform := hom ▸ hfA_X
    let gG : GOV K V Qform := ⟨fA, OmegaV_le_GOV Qform hfA_Om⟩
    have hact_s : ∀ v : V, s (ofV v) = ofV (gG.1 v) := fun v => by
      dsimp only [ofV]
      have hw0_eq : ∀ m, C.ρ (w0 m) = @algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) _ _ C.alg
          (@Pi.single (Fin M.b) (fun _ => GaloisField M.p M.f₀) _ _ ⟨0, by have := M.hb; omega⟩ (1 : GaloisField M.p M.f₀) m) := by
        intro m; dsimp only [w0, stdBasisVecQ]
        split_ifs with hm
        · have hm' : m = ⟨0, by have := M.hb; omega⟩ := beq_iff_eq.1 hm
          subst hm'; simp [C.hT.2.1]
        · have hm' : m ≠ ⟨0, by have := M.hb; omega⟩ := fun h => hm (beq_iff_eq.2 h)
          simp [hm', C.hT.1]
      have hvec : vecOf C.ρ (fun i => C.ρ.symm (v i)) = v := funext fun i => by simp [vecOf]
      exact (hs_ofA w0 _ hw0_eq (fun i => C.ρ.symm (v i))).trans (congrArg (c2FromTensorQ M C.eT)
        (funext₂ fun i m => congrArg (C.ops.mul (w0 m)) (congrArg C.ρ.symm (by rw [hvec]))))
    have hsign1 : Perm.sign (actSing gG) = 1 := omegaV_act_sign_one
      (actSing.comp (Subgroup.inclusion (inf_le_left : SOV K V Qform ≤ GOV K V Qform))) hfA_Om
    rw [hrelabel_vdm u₀ s gG hact_s x, hsign1]
    simp
  · let gG : GOV K V Qform := ⟨(reflV Qform e₀ he0).toEquiv * (reflV Qform w₀ hw0).toEquiv,
      (GOV K V Qform).mul_mem ⟨reflV Qform e₀ he0, rfl, reflV_Q Qform e₀ he0⟩
        ⟨reflV Qform w₀ hw0, rfl, reflV_Q Qform w₀ hw0⟩⟩
    have hact_gSO : ∀ v : V, gSO (ofV v) = ofV (gG.1 v) := fun v => by
      apply C.φ.injective; apply C.ι.injective; rw [C.hφ, C.hφ]
      exact (hgSO_tmul (ofV v) v _ (hofV_tmul v)).trans (by rw [hofV_tmul]; rfl)
    rw [hrelabel_vdm u₀ gSO gG hact_gSO x]
    let σe := actSing ⟨(reflV Qform e₀ he0).toEquiv, ⟨reflV Qform e₀ he0, rfl, reflV_Q Qform e₀ he0⟩⟩
    let σw := actSing ⟨(reflV Qform w₀ hw0).toEquiv, ⟨reflV Qform w₀ hw0, rfl, reflV_Q Qform w₀ hw0⟩⟩
    have hmul : actSing gG = σe * σw :=
      map_mul actSing
        (⟨(reflV Qform e₀ he0).toEquiv, ⟨reflV Qform e₀ he0, rfl, reflV_Q Qform e₀ he0⟩⟩ : GOV K V Qform)
        (⟨(reflV Qform w₀ hw0).toEquiv, ⟨reflV Qform w₀ hw0, rfl, reflV_Q Qform w₀ hw0⟩⟩ : GOV K V Qform)
    let sVecL : List V := List.ofFn sVec
    have hsVecL_len : sVecL.length = sLines.length := List.length_ofFn
    let eL : Fin sLines.length ≃ Fin sVecL.length := finCongr hsVecL_len.symm
    have hsVecL_eq : ∀ i : Fin sVecL.length, sVecL[i.1]'i.2 = sVec (eL.symm i) := fun i => by
      simp [sVecL, eL]; rfl
    have hpt_iff : ∀ (g : GOV K V Qform) (a : Fin sVecL.length),
        ∃ c : K, g.1 (sVecL[a.1]'a.2) = c • sVecL[((eL.permCongr (actSing g)) a).1]'((eL.permCongr (actSing g)) a).2 := by
      intro g a
      obtain ⟨c, _, hca⟩ := hπ_ex g (eL.symm a)
      refine ⟨c, ?_⟩
      rw [hsVecL_eq a, hsVecL_eq ((eL.permCongr (actSing g)) a)]
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      exact hca
    have hparL : Perm.sign (eL.permCongr σe * eL.permCongr σw) = -1 := by
      refine orthOdd_parity_odd C.hdQ1 rfl hp2 (by have := C.hV.2.2.2.2.1; omega) ha_odd Qform hQnd he0_Q hw0 hw0_nsq
        (sLines := sVecL)
        (fun v hv => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
          exact hsVec_spec i)
        (fun v hv0 hvQ => by
          obtain ⟨sp, ⟨hsp, c, hc0, heq⟩, _⟩ := hsing_uniq v hv0 hvQ
          obtain ⟨b, hb, hsp_eq⟩ := List.getElem_of_mem hsp
          have hb' : b < sVecL.length := by simpa [hsVecL_len, sLines, c2SingLinesPV] using hb
          have heq' : v = c • sVec ⟨b, by simpa [sLines, c2SingLinesPV] using hb⟩ := by
            simpa [sVec, hsp_eq] using heq
          refine ⟨⟨b, hb'⟩, ⟨c, hc0, ?_⟩, fun y hy => ?_⟩
          · rw [hsVecL_eq ⟨b, hb'⟩]
            exact heq'
          · rcases hy with ⟨cy, hcy, hy⟩
            rw [hsVecL_eq y] at hy
            have hy_eq := (hsing_uniq v hv0 hvQ).unique
              ⟨List.getElem_mem _, cy, hcy, hy⟩
              ⟨hsp, c, hc0, heq⟩
            have hy_b : singReps[(eL.symm y).1]'(by simpa [sLines, c2SingLinesPV] using (eL.symm y).2) = singReps[b]'hb :=
              hy_eq.trans hsp_eq.symm
            exact Fin.ext (hsing_nd.getElem_inj_iff.1 hy_b))
        (σe := eL.permCongr σe) (σw := eL.permCongr σw)
        (fun a => hpt_iff ⟨(reflV Qform e₀ he0).toEquiv, ⟨reflV Qform e₀ he0, rfl, reflV_Q Qform e₀ he0⟩⟩ a)
        (fun a => hpt_iff ⟨(reflV Qform w₀ hw0).toEquiv, ⟨reflV Qform w₀ hw0, rfl, reflV_Q Qform w₀ hw0⟩⟩ a)
    have hpar : Perm.sign (σe * σw) = -1 := by
      have hconj : eL.permCongr σe * eL.permCongr σw = eL.permCongr (σe * σw) :=
        (map_mul (Equiv.permCongrHom eL) σe σw).symm
      rw [hconj, Equiv.Perm.sign_permCongr] at hparL
      exact hparL
    rw [hmul, hpar]
    simp
  · let lp (c : Perm (Fin f.natDegree)) (a : Fin sLines.length) : Polynomial ℂ :=
      ((sLines[a.1]'a.2).map fun v => Polynomial.X + Polynomial.C (x (c v))).prod
    have hlp_ev : ∀ c a (u : ℕ), (lp c a).eval (u : ℂ) =
        ((sLines[a.1]'a.2).map fun v => (u : ℂ) + x (c v)).prod := fun c a u => by
      dsimp only [lp]; induction sLines[a.1]'a.2 with
      | nil => simp
      | cons v L ih => simp [ih]
    have hlp_deg : ∀ c a, (lp c a).natDegree ≤ Q := fun c a => by
      calc (lp c a).natDegree
          ≤ (sLines[a.1]'a.2).length := by
              dsimp only [lp]
              rw [show ((sLines[a.1]'a.2).map fun v => Polynomial.X + Polynomial.C (x (c v))) =
                  ((sLines[a.1]'a.2).map fun v => x (c v)).map fun z => Polynomial.X + Polynomial.C z by
                rw [List.map_map]; rfl]
              exact (prod_X_add_C_natDegree_le ((sLines[a.1]'a.2).map fun v => x (c v))).trans (by simp)
        _ ≤ Q := (hsLines_len _ (List.getElem_mem a.2)).1.le.trans (Nat.sub_le _ _)
    have hlp_ne : ∀ c (a b : Fin sLines.length), a ≠ b → lp c a - lp c b ≠ 0 := fun c a b hab h0 => by
      obtain ⟨p, hpa, hpb⟩ := hsLines_disj a b hab
      have hr : (lp c a).IsRoot (-x (c p)) := by
        dsimp only [lp]; rw [Polynomial.IsRoot.def, Polynomial.eval_list_prod]
        exact List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, hpa, rfl⟩, by simp⟩)
      have hnr : ¬ (lp c b).IsRoot (-x (c p)) := by
        dsimp only [lp]; rw [Polynomial.IsRoot.def, Polynomial.eval_list_prod]
        intro hz
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 hz)
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hq
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, neg_add_eq_zero] at hqeq
        have hpeq : p = p' := c.injective (hinj hqeq)
        subst hpeq; exact hpb hp'
      have hsub := congrArg (fun f : Polynomial ℂ => f.eval (-x (c p))) h0
      rw [Polynomial.eval_sub, Polynomial.eval_zero, hr, zero_sub, neg_eq_zero] at hsub
      exact hnr hsub
    let badU : Finset ℕ := (Finset.univ : Finset (Fin shifts.length × Fin sLines.length × Fin sLines.length)).biUnion fun t =>
      if hlt : t.2.1 < t.2.2 then
        (Finset.range (shifts.length * sLines.length * sLines.length * Q + 1)).filter fun u : ℕ =>
          (lp (shifts[t.1.1]'t.1.2) t.2.1 - lp (shifts[t.1.1]'t.1.2) t.2.2).IsRoot (u : ℂ)
      else ∅
    have hbad_card : badU.card ≤ shifts.length * sLines.length * sLines.length * Q := by
      calc badU.card ≤ ∑ t : Fin shifts.length × Fin sLines.length × Fin sLines.length,
            (if hlt : t.2.1 < t.2.2 then
              ((Finset.range (shifts.length * sLines.length * sLines.length * Q + 1)).filter fun u : ℕ =>
                (lp (shifts[t.1.1]'t.1.2) t.2.1 - lp (shifts[t.1.1]'t.1.2) t.2.2).IsRoot (u : ℂ)).card else 0) := by
              refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_); split_ifs <;> simp
        _ ≤ ∑ _ : Fin shifts.length × Fin sLines.length × Fin sLines.length, Q := Finset.sum_le_sum fun t _ => by
            split_ifs with hlt
            · have hinj_nat : Function.Injective (fun u : ℕ => (u : ℂ)) := Nat.cast_injective
              let S : Finset ℕ := (Finset.range (shifts.length * sLines.length * sLines.length * Q + 1)).filter fun u : ℕ =>
                (lp (shifts[t.1.1]'t.1.2) t.2.1 - lp (shifts[t.1.1]'t.1.2) t.2.2).IsRoot (u : ℂ)
              have himg : S.image (fun u : ℕ => (u : ℂ)) ⊆
                  (lp (shifts[t.1.1]'t.1.2) t.2.1 - lp (shifts[t.1.1]'t.1.2) t.2.2).roots.toFinset := by
                intro z hz; rcases Finset.mem_image.1 hz with ⟨u, hu, rfl⟩
                rw [Multiset.mem_toFinset, Polynomial.mem_roots (hlp_ne _ _ _ hlt.ne)]
                exact (Finset.mem_filter.1 hu).2
              calc S.card = (S.image (fun u : ℕ => (u : ℂ))).card := (Finset.card_image_of_injective _ hinj_nat).symm
                _ ≤ (lp (shifts[t.1.1]'t.1.2) t.2.1 - lp (shifts[t.1.1]'t.1.2) t.2.2).roots.toFinset.card := Finset.card_le_card himg
                _ ≤ (lp (shifts[t.1.1]'t.1.2) t.2.1 - lp (shifts[t.1.1]'t.1.2) t.2.2).natDegree :=
                      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
                _ ≤ Q := (Polynomial.natDegree_sub_le _ _).trans (max_le (hlp_deg _ _) (hlp_deg _ _))
            · exact Nat.zero_le _
        _ = shifts.length * sLines.length * sLines.length * Q := by simp [mul_assoc]
    have hex_u : ∃ u₀ ∈ Finset.range (shifts.length * sLines.length * sLines.length * Q + 1), u₀ ∉ badU := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show Finset.range (shifts.length * sLines.length * sLines.length * Q + 1) ⊆ badU from hall)
      rw [Finset.card_range] at hle; omega
    obtain ⟨u₀, hu₀_rng, hu₀_nbad⟩ := hex_u
    refine ⟨u₀, List.mem_range.2 (Finset.mem_range.1 hu₀_rng), fun c hc => ?_⟩
    obtain ⟨ic, hic, rfl⟩ := List.getElem_of_mem hc
    dsimp only [c2DeltaProjVdmSLP]
    apply vdmSubsetSLP_ne_zero
    intro a b hab
    by_contra ha_ne
    have ha_s : a.1 < sLines.length := (lt_min_iff.1 (by simpa using a.2)).1
    have hb_s : b.1 < sLines.length := (lt_min_iff.1 (by simpa using b.2)).1
    let a' : Fin sLines.length := ⟨a.1, ha_s⟩
    let b' : Fin sLines.length := ⟨b.1, hb_s⟩
    have ha'_ne : a' ≠ b' := fun h => ha_ne (Fin.ext (@congrArg (Fin sLines.length) ℕ _ _ Fin.val h))
    have hidx_a : ((List.finRange f.natDegree).take sLines.length)[a].1 = a.1 := by simp
    have hidx_b : ((List.finRange f.natDegree).take sLines.length)[b].1 = b.1 := by simp
    dsimp only at hab
    rw [List.getD_eq_getElem _ _ (by simp [ha_s]), List.getD_eq_getElem _ _ (by simp [hb_s])] at hab
    simp only [List.getElem_map, SExpr.eval_toSLP, eval_lineProdExpr] at hab
    have heq_a : sLines[((List.finRange f.natDegree).take sLines.length)[a].1]'(by simp [ha_s]) =
        sLines[a'.1]'a'.2 := by simp [a']
    have heq_b : sLines[((List.finRange f.natDegree).take sLines.length)[b].1]'(by simp [hb_s]) =
        sLines[b'.1]'b'.2 := by simp [b']
    rw [heq_a, heq_b] at hab
    dsimp only [Function.comp_apply] at hab
    rw [← hlp_ev (shifts[ic]'hic) a' u₀, ← hlp_ev (shifts[ic]'hic) b' u₀] at hab
    clear heq_a heq_b hidx_a hidx_b
    rcases lt_trichotomy a' b' with hlt | heq | hgt
    · apply hu₀_nbad
      rw [Finset.mem_biUnion]
      refine ⟨(⟨ic, hic⟩, a', b'), Finset.mem_univ _, ?_⟩
      simp only [hlt, ↓reduceDIte]
      exact Finset.mem_filter.2 ⟨hu₀_rng, by simp [Polynomial.IsRoot.def, hab]⟩
    · exact absurd heq ha'_ne
    · apply hu₀_nbad
      rw [Finset.mem_biUnion]
      refine ⟨(⟨ic, hic⟩, b', a'), Finset.mem_univ _, ?_⟩
      simp only [hgt, ↓reduceDIte]
      exact Finset.mem_filter.2 ⟨hu₀_rng, by simp [Polynomial.IsRoot.def, hab.symm]⟩

end SepSpin
end
end GaloisGroups.E2E.Primitive.PhaseC_HA
