/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO6MinusG0

/-!
# Exact Artin–Schreier Pullback Identity (`r₂₁ = -(q + 1) y_star(w₀')`) for `O⁻_6(2^f)`

Proves the `-(q + 1)` Schur pullback identity `o6m_r21_exact` directly on `mProjKSNMatrix` via:
1. the anisotropic square-root equivalence `o6mAnisoEquiv` between `(F× × N₁')` and `{u ∈ V' | Q'(u) ≠ 0}`;
2. explicit evaluation of `(M(e_{v₁}) *ᵥ liftWTheta y_star)|_{S_out}`;
3. Fourier inversion of `-q • (phi0Mat d *ᵥ y_u) = o6mPullbackG`;
4. Artin–Schreier fiber summation `o4m_A0_y_eq` and `o4m_Ak_y_eq_zero`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups GaloisGroups.E2E.Primitive.OuterShared

section PullbackIdentity

private lemma o6m_transv_act_vec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length)
    (s₀ : Fin inp.sReps.length) :
    ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧
      sVecAt inp (HypSplitData.ksnTransvAct inp w₀ s₀) =
        c • (sVecAt inp s₀ +
          (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B
            (sVecAt inp s₀) (n1VecAt inp w₀) • n1VecAt inp w₀) := by
  obtain ⟨c, hc, hvec⟩ := (projEqB_iff hv.hops hF _ _).1 (hv.transvAct_proj w₀ s₀)
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  have hwQ1 : evalQuadF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w₀] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem w₀.2)
  have htw := transvF2q_eq hv.hops hF (enumN1Vecs inp.ops inp.qMat)[w₀] inp.sReps[s₀] hwQ1
  have hwQ := (n1Equiv hv hF w₀).2
  have htw_apply := (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).transv_apply
    (n1VecAt inp w₀) hwQ (sVecAt inp s₀)
  refine ⟨c, hc, ?_⟩
  have hvec' : sVecAt inp (HypSplitData.ksnTransvAct inp w₀ s₀) =
      c • (fun i => (⟨transvF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w₀]
        inp.sReps[s₀] i⟩ : F2qCarrier inp.ops)) := by
    convert hvec using 1
    rfl
  change (fun i => (⟨transvF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w₀]
    inp.sReps[s₀] i⟩ : F2qCarrier inp.ops)) = _ at htw
  rw [hvec', htw]
  exact congrArg (c • ·) htw_apply

private lemma o6m_asTrace_sum_nonzero {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (k : F) :
    (∑ c : {c : F // c ≠ 0},
      ((charTwoSign (asTrace F) (c.1 * k) : ℤ) : ℂ)) =
      if k = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  have hall : (∑ c : F, ((charTwoSign (asTrace F) (c * k) : ℤ) : ℂ)) =
      if k = 0 then (Fintype.card F : ℂ) else 0 := by
    by_cases hk : k = 0
    · subst hk
      simp [charTwoSign, map_zero]
    · let hbij : F ≃ F :=
        { toFun := fun c => c * k
          invFun := fun x => x * k⁻¹
          left_inv := fun c => by dsimp only; rw [mul_assoc, mul_inv_cancel₀ hk, mul_one]
          right_inv := fun x => by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hk, mul_one] }
      rw [Fintype.sum_equiv hbij (fun c => ((charTwoSign (asTrace F) (c * k) : ℤ) : ℂ))
        (fun x => ((charTwoSign (asTrace F) x : ℤ) : ℂ)) (fun _ => rfl),
        if_neg hk]
      obtain ⟨d, hd⟩ := asTrace_surjective (F := F) 1
      have hd_ne : asTrace F d ≠ 0 := by rw [hd]; exact one_ne_zero
      have hshift : (∑ x : F, ((charTwoSign (asTrace F) x : ℤ) : ℂ)) =
          ((charTwoSign (asTrace F) d : ℤ) : ℂ) *
            ∑ x : F, ((charTwoSign (asTrace F) x : ℤ) : ℂ) := by
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv (Equiv.addLeft d)
          (fun x => ((charTwoSign (asTrace F) (d + x) : ℤ) : ℂ))
          (fun x => ((charTwoSign (asTrace F) x : ℤ) : ℂ)) fun _ => rfl).symm.trans ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        have htr : asTrace F (d + x) = asTrace F d + asTrace F x := map_add (asTrace F) d x
        change ((charTwoSign (asTrace F) (d + x) : ℤ) : ℂ) =
          ((charTwoSign (asTrace F) d : ℤ) : ℂ) * ((charTwoSign (asTrace F) x : ℤ) : ℂ)
        simp only [charTwoSign, htr]
        have hx_val : asTrace F x = 0 ∨ asTrace F x = 1 := by
          generalize asTrace F x = z
          fin_cases z
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hx_val with hx0 | hx1
        · simp [hd, hx0]
        · simp [hd, hx1]; decide
      have hneg1 : ((charTwoSign (asTrace F) d : ℤ) : ℂ) = -1 := by
        simp [charTwoSign, hd_ne]
      rw [hneg1, neg_one_mul] at hshift
      have h2 : (2 : ℂ) * ∑ x : F, ((charTwoSign (asTrace F) x : ℤ) : ℂ) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have hsplit : (∑ c : F, ((charTwoSign (asTrace F) (c * k) : ℤ) : ℂ)) =
      ((charTwoSign (asTrace F) (0 * k) : ℤ) : ℂ) +
        ∑ c : {c : F // c ≠ 0}, ((charTwoSign (asTrace F) (c.1 * k) : ℤ) : ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F))]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun c => by simp [Finset.mem_erase])
      _ _ fun _ => rfl
  rw [zero_mul, show ((charTwoSign (asTrace F) (0 : F) : ℤ) : ℂ) = 1 by
    simp [charTwoSign, map_zero]] at hsplit
  rw [hall] at hsplit
  by_cases hk : k = 0
  · rw [if_pos hk] at hsplit ⊢; linear_combination -hsplit
  · rw [if_neg hk] at hsplit ⊢; linear_combination -hsplit

private noncomputable def o6mAnisoEquiv {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    {c : F2qCarrier inp.ops // c ≠ 0} × Fin (enumN1Vecs inp.ops d.inp'.qMat).length ≃
      {u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q u ≠ 0} where
  toFun p := ⟨p.1.1 • d.n1VecAt' p.2, by
    have hq1 : d.qs'.Q (d.n1VecAt' p.2) = 1 := (d.n1Equiv' hm3 p.2).2
    rw [d.qs'.Q_smul, hq1, mul_one]
    exact pow_ne_zero 2 p.1.2⟩
  invFun u :=
    let F := F2qCarrier inp.ops
    let a := (o6mSqEquiv F).symm (d.qs'.Q u.1)
    let ha : a ≠ 0 := mt (o6mSqEquiv_symm_eq_zero_iff (d.qs'.Q u.1)).1 u.2
    let w := (d.n1Equiv' hm3).symm ⟨a⁻¹ • u.1, by
      rw [d.qs'.Q_smul, inv_pow, o6mSqEquiv_symm_sq, inv_mul_cancel₀ u.2]⟩
    (⟨a, ha⟩, w)
  left_inv p := by
    rcases p with ⟨⟨c, hc⟩, w'⟩
    have hq1 : d.qs'.Q (d.n1VecAt' w') = 1 := (d.n1Equiv' hm3 w').2
    have hq : d.qs'.Q (c • d.n1VecAt' w') = c ^ 2 := by
      rw [d.qs'.Q_smul, hq1, mul_one]
    have ha : (o6mSqEquiv (F2qCarrier inp.ops)).symm (d.qs'.Q (c • d.n1VecAt' w')) = c := by
      rw [hq]; exact (o6mSqEquiv (F2qCarrier inp.ops)).symm_apply_apply c
    refine Prod.ext (Subtype.ext ha) ?_
    apply (d.n1Equiv' hm3).injective
    apply Subtype.ext
    change d.n1VecAt' ((d.n1Equiv' hm3).symm _) = d.n1VecAt' w'
    have hq_nz : d.qs'.Q (c • d.n1VecAt' w') ≠ 0 := by rw [hq]; exact pow_ne_zero 2 hc
    let a := (o6mSqEquiv (F2qCarrier inp.ops)).symm (d.qs'.Q (c • d.n1VecAt' w'))
    have hvec : (d.n1Equiv' hm3 ((d.n1Equiv' hm3).symm ⟨a⁻¹ • (c • d.n1VecAt' w'), by
        rw [d.qs'.Q_smul, inv_pow, o6mSqEquiv_symm_sq, inv_mul_cancel₀ hq_nz]⟩)).1 =
        a⁻¹ • (c • d.n1VecAt' w') :=
      congrArg Subtype.val ((d.n1Equiv' hm3).apply_symm_apply _)
    change d.n1VecAt' ((d.n1Equiv' hm3).symm _) = _ at hvec
    rw [hvec, show a = c from ha, smul_smul, inv_mul_cancel₀ hc, one_smul]
  right_inv u := by
    apply Subtype.ext
    dsimp only
    set a := (o6mSqEquiv (F2qCarrier inp.ops)).symm (d.qs'.Q u.1)
    have ha : a ≠ 0 := mt (o6mSqEquiv_symm_eq_zero_iff (d.qs'.Q u.1)).1 u.2
    have hw : (d.n1Equiv' hm3 ((d.n1Equiv' hm3).symm ⟨a⁻¹ • u.1,
        by rw [d.qs'.Q_smul, inv_pow, o6mSqEquiv_symm_sq, inv_mul_cancel₀ u.2]⟩)).1 = a⁻¹ • u.1 :=
      congrArg Subtype.val ((d.n1Equiv' hm3).apply_symm_apply _)
    change d.n1VecAt' _ = a⁻¹ • u.1 at hw
    rw [hw, smul_smul, mul_inv_cancel₀ ha, one_smul]

private noncomputable def o6mPullbackG {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (y_star : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) : ℂ :=
  if hQ : d.qs'.Q u = 0 then 0 else y_star ((o6mAnisoEquiv hv hF d hm3).symm ⟨u, hQ⟩).2

private lemma o6mPullbackG_aniso {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hm3 : 3 ≤ inp.m₀)
    (y_star : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (c : {c : F2qCarrier inp.ops // c ≠ 0})
    (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    o6mPullbackG hv.toValidOrth2fQuad d hm3 y_star
      (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3 (c, w')).1 = y_star w' := by
  have hQ : d.qs'.Q (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3 (c, w')).1 ≠ 0 :=
    (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3 (c, w')).2
  dsimp only [o6mPullbackG]
  rw [dif_neg hQ]
  have hsymm : (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3).symm
      ⟨(o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3 (c, w')).1, hQ⟩ = (c, w') :=
    (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3).symm_apply_apply (c, w')
  rw [hsymm]

private lemma o6m_mProj_v1_liftWTheta_sOut {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (y_star : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (hy_star : y_star ∈ LinearMap.range (eThetaCMat d.inp' α).toLin')
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    let ev₁ : Fin inp.sReps.length → ℂ := fun s => if s = d.sOutPoint 0 then 1 else 0
    (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ d.liftWTheta (by omega) y_star)
      (d.sOutPoint u) = o6mPullbackG hv.toValidOrth2fQuad d (by omega) y_star u := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  let hv' := o6m_hv' d hm3
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  have hsum_y : ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length, y_star w' = 0 :=
    o6m_eTheta_row_sum_zero hv' hF' hp₀ hα hy_star
  simp only [Matrix.mulVec, dotProduct, mProjKSNOp]
  have hinl : ∀ p : {b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      d.n1HypEquiv hm3_le (.inl p) = d.n1OutVec p.1 p.2 := fun _ => rfl
  have hinr : ∀ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      d.n1HypEquiv hm3_le (.inr p) = d.n1PerpVec hm3_le p.1 p.2 := fun _ => rfl
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3_le) _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp_rw [hinl, hinr]
  have hout0 : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      (if HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2) (d.sOutPoint u) =
          d.sOutPoint 0 then (1 : ℂ) else 0) *
        d.liftWTheta hm3_le y_star (d.n1OutVec p.1 p.2)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [d.liftWTheta_out, mul_zero]
  rw [hout0, zero_add, Fintype.sum_prod_type]
  have hperp_iff : ∀ (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length),
      HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le a w') (d.sOutPoint u) = d.sOutPoint 0 ↔
        u = a • d.n1VecAt' w' := fun a w' => by
    obtain ⟨c_act, hc_act, hact⟩ :=
      o6m_transv_act_vec hv.toValidOrth2fQuad hF (d.n1PerpVec hm3_le a w') (d.sOutPoint u)
    rcases d.sOutPoint_prop u with ⟨lam_u, hlu, hvu⟩
    rcases d.sOutPoint_prop 0 with ⟨lam_0, hl0, hv0⟩
    have hQ0 : d.qs'.Q (0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) = 0 := o6m_Q_zero d.qs'
    have hvec_act : sVecAt inp (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le a w') (d.sOutPoint u)) =
        (c_act * lam_u) • d.hypUnsplit
          (d.qs'.Q u + (a + d.qs'.B u (d.n1VecAt' w')) * a, 1,
            u + (a + d.qs'.B u (d.n1VecAt' w')) • d.n1VecAt' w') := by
      rw [hact, hvu, d.n1PerpVec_vec, d.qs.B_smul_left, d.hypUnsplit_B]
      simp only [mul_zero, zero_add, mul_one]
      have hsum : d.hypUnsplit (d.qs'.Q u, 1, u) +
          (a + d.qs'.B u (d.n1VecAt' w')) • d.hypUnsplit (a, 0, d.n1VecAt' w') =
          d.hypUnsplit (d.qs'.Q u + (a + d.qs'.B u (d.n1VecAt' w')) * a, 1,
            u + (a + d.qs'.B u (d.n1VecAt' w')) • d.n1VecAt' w') := by
        change d.hypSplit.symm (d.qs'.Q u, 1, u) + _ • d.hypSplit.symm (a, 0, d.n1VecAt' w') = _
        rw [← map_smul d.hypSplit.symm, ← map_add d.hypSplit.symm]
        change d.hypSplit.symm ((d.qs'.Q u, 1, u) +
            (a + d.qs'.B u (d.n1VecAt' w')) • (a, 0, d.n1VecAt' w')) =
          d.hypSplit.symm (d.qs'.Q u + (a + d.qs'.B u (d.n1VecAt' w')) * a, 1,
            u + (a + d.qs'.B u (d.n1VecAt' w')) • d.n1VecAt' w')
        congr 1
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [mul_comm, mul_zero]
      rw [smul_add, smul_smul, smul_smul, ← mul_assoc c_act lam_u _,
        ← smul_smul (c_act * lam_u) _ _, ← smul_add, hsum]
    constructor
    · intro h
      have hs0 := congrArg (sVecAt inp) h
      rw [hvec_act, hv0, hQ0] at hs0
      have hs1 : d.hypUnsplit (lam_0⁻¹ * (c_act * lam_u) *
          (d.qs'.Q u + (a + d.qs'.B u (d.n1VecAt' w')) * a),
          lam_0⁻¹ * (c_act * lam_u) * 1,
          (lam_0⁻¹ * (c_act * lam_u)) • (u + (a + d.qs'.B u (d.n1VecAt' w')) • d.n1VecAt' w')) =
          d.hypUnsplit (0, 1, 0) := by
        rw [← d.hypUnsplit_smul]
        change (lam_0⁻¹ * (c_act * lam_u)) • d.hypUnsplit _ = d.hypUnsplit (0, 1, 0)
        have h' := congrArg (lam_0⁻¹ • ·) hs0
        simp only [smul_smul, inv_mul_cancel₀ hl0, one_smul] at h'
        exact h'
      have hinj := d.hypUnsplit_inj hs1
      have hcoeff_ne : lam_0⁻¹ * (c_act * lam_u) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hl0) (mul_ne_zero hc_act hlu)
      have hu_eq : u = (a + d.qs'.B u (d.n1VecAt' w')) • d.n1VecAt' w' := by
        have h0 := (smul_eq_zero.1 hinj.2.2).resolve_left hcoeff_ne
        funext k; have hk := congrFun h0 k
        dsimp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
        calc u k = (u k + (a + d.qs'.B u (d.n1VecAt' w')) * d.n1VecAt' w' k) +
              (a + d.qs'.B u (d.n1VecAt' w')) * d.n1VecAt' w' k := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = 0 + (a + d.qs'.B u (d.n1VecAt' w')) * d.n1VecAt' w' k := by rw [hk]
          _ = _ := zero_add _
      have hBu : d.qs'.B u (d.n1VecAt' w') = 0 := by
        rw [hu_eq, d.qs'.B_smul_left, d.qs'.B_self, mul_zero]
      rwa [hBu, add_zero] at hu_eq
    · intro hu
      have hBu : d.qs'.B u (d.n1VecAt' w') = 0 := by
        rw [hu, d.qs'.B_smul_left, d.qs'.B_self, mul_zero]
      have hq1 : d.qs'.Q (d.n1VecAt' w') = 1 := (d.n1Equiv' hm3_le w').2
      have hQu : d.qs'.Q u = a ^ 2 := by rw [hu, d.qs'.Q_smul, hq1, mul_one]
      have hvec_0 : sVecAt inp (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le a w') (d.sOutPoint u)) =
          ((c_act * lam_u) * lam_0⁻¹) • sVecAt inp (d.sOutPoint 0) := by
        have h0_vec : (a • d.n1VecAt' w') + (a • d.n1VecAt' w') = 0 :=
          funext fun _ => CharTwo.add_self_eq_zero _
        rw [hvec_act, hBu, add_zero, hQu, ← sq, CharTwo.add_self_eq_zero, hu,
          h0_vec, hv0, hQ0, smul_smul, mul_assoc (c_act * lam_u) lam_0⁻¹ lam_0,
          inv_mul_cancel₀ hl0, mul_one]
      exact sVecAt_prop_inj hv.toValidOrth2fQuad hF
        (mul_ne_zero (mul_ne_zero hc_act hlu) (inv_ne_zero hl0)) hvec_0
  have hterm : ∀ (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length),
      (if HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le a w') (d.sOutPoint u) = d.sOutPoint 0
        then (1 : ℂ) else 0) * d.liftWTheta hm3_le y_star (d.n1PerpVec hm3_le a w') =
        if u = a • d.n1VecAt' w' then y_star w' else 0 := fun a w' => by
    rw [d.liftWTheta_perp]
    by_cases h : u = a • d.n1VecAt' w'
    · rw [if_pos ((hperp_iff a w').2 h), one_mul, if_pos h]
    · rw [if_neg (mt (hperp_iff a w').1 h), zero_mul, if_neg h]
  simp_rw [hterm]
  by_cases hQ0 : d.qs'.Q u = 0
  · dsimp only [o6mPullbackG]; rw [dif_pos hQ0]
    by_cases hu0 : u = 0
    · subst hu0
      have h0 : ∀ (a : F2qCarrier inp.ops) w',
          ((0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) = a • d.n1VecAt' w') ↔
          a = 0 := fun a w' => by
        constructor
        · intro h
          by_contra ha
          have h1 : d.qs'.Q (0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) =
              d.qs'.Q (a • d.n1VecAt' w') := congrArg d.qs'.Q h
          have hq1 : d.qs'.Q (d.n1VecAt' w') = 1 := (d.n1Equiv' hm3_le w').2
          rw [o6m_Q_zero, d.qs'.Q_smul a (d.n1VecAt' w'), hq1, mul_one] at h1
          exact (pow_ne_zero 2 ha) h1.symm
        · intro ha; subst ha; simp
      rw [Finset.sum_eq_single (0 : F2qCarrier inp.ops)
        (fun a _ ha => Finset.sum_eq_zero fun w' _ => if_neg (mt (h0 a w').1 ha))
        (fun h => absurd (Finset.mem_univ _) h)]
      simpa [zero_smul] using hsum_y
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun w' _ => ?_
      rw [if_neg]
      intro hu_eq
      have hq1 : d.qs'.Q (d.n1VecAt' w') = 1 := (d.n1Equiv' hm3_le w').2
      have hq : d.qs'.Q u = a ^ 2 := by rw [hu_eq, d.qs'.Q_smul, hq1, mul_one]
      rw [hQ0] at hq
      have ha0 : a = 0 := o6m_sq_eq_zero hq.symm
      rw [ha0, zero_smul] at hu_eq
      exact hu0 hu_eq
  · dsimp only [o6mPullbackG]; rw [dif_neg hQ0]
    let p := (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le).symm ⟨u, hQ0⟩
    have hp_eq : u = p.1.1 • d.n1VecAt' p.2 :=
      congrArg Subtype.val ((o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le).apply_symm_apply ⟨u, hQ0⟩).symm
    have huniq : ∀ a w', u = a • d.n1VecAt' w' → a = p.1.1 ∧ w' = p.2 := fun a w' h => by
      have ha0 : a ≠ 0 := fun ha => hQ0 (by rw [h, ha, zero_smul, o6m_Q_zero])
      have heq : (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le (⟨a, ha0⟩, w')) = ⟨u, hQ0⟩ :=
        Subtype.ext h.symm
      have hinv := congrArg (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le).symm heq
      rw [(o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le).symm_apply_apply] at hinv
      exact ⟨congrArg (fun q => q.1.1) hinv, congrArg Prod.snd hinv⟩
    rw [Finset.sum_eq_single p.1.1
      (fun a _ ha => Finset.sum_eq_zero fun w' _ => if_neg fun h => ha (huniq a w' h).1)
      (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single p.2
        (fun w' _ hw' => if_neg fun h => hw' (huniq p.1.1 w' h).2)
        (fun h => absurd (Finset.mem_univ _) h),
      if_pos hp_eq]

private lemma o6m_chiV_dot_pullbackG_zero {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (y_star : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (hy_star : y_star ∈ LinearMap.range (eThetaCMat d.inp' α).toLin')
    {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (ha : a = 0 ∨ d.qs'.Q a = 0) :
    chiV' d a ⬝ᵥ o6mPullbackG hv.toValidOrth2fQuad d (by omega) y_star = 0 := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  let hv' := o6m_hv' d hm3
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  have hm2 : d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  have hsum_y : ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length, y_star w' = 0 :=
    o6m_eTheta_row_sum_zero hv' hF' hp₀ hα hy_star
  have hsub : chiV' d a ⬝ᵥ o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star =
      ∑ p : {c : F2qCarrier inp.ops // c ≠ 0} × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        chiV' d a (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le p).1 * y_star p.2 := by
    simp only [dotProduct]
    rw [← Fintype.sum_equiv (Equiv.sumCompl (fun u => d.qs'.Q u ≠ 0)) _ _ (fun _ => rfl),
      Fintype.sum_sum_type]
    simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
    have h0 : ∑ u : {u // ¬ d.qs'.Q u ≠ 0},
        chiV' d a u.1 * o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1 = 0 :=
      Finset.sum_eq_zero fun ⟨u, hu⟩ _ => by
        rw [not_not] at hu; dsimp only [o6mPullbackG]; rw [dif_pos hu, mul_zero]
    rw [h0, add_zero]
    refine (Fintype.sum_equiv (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le)
      (fun p => chiV' d a (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le p).1 * y_star p.2)
      (fun u => chiV' d a u.1 * o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1)
      fun p => by rw [o6mPullbackG_aniso hv hF d hm3_le y_star p.1 p.2]).symm
  rw [hsub, Fintype.sum_prod_type, Finset.sum_comm]
  have hchi0 : ∀ u, chiV' d (0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) u = 1 := fun u => by
    simp [chiV', o6m_B_zero_left, map_zero, charTwoSign]
  rcases ha with rfl | haQ
  · simp_rw [hchi0, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      hsum_y, mul_zero]
  · by_cases ha0 : a = 0
    · subst ha0
      simp_rw [hchi0, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
        hsum_y, mul_zero]
    · obtain ⟨lam, hlam, hsa⟩ := (d.sRepOfVec' hm3_le a ha0 haQ).2
      let s_a := (d.sRepOfVec' hm3_le a ha0 haQ).1
      have hinner : ∀ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          (∑ c : {c : F2qCarrier inp.ops // c ≠ 0},
            chiV' d a (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le (c, w')).1 * y_star w') =
          (if d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') = 0 then (inp.q : ℂ) else 0) * y_star w' -
            y_star w' := fun w' => by
        rw [← Finset.sum_mul]
        have hterm : ∀ c : {c : F2qCarrier inp.ops // c ≠ 0},
            chiV' d a (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le (c, w')).1 =
              ((charTwoSign (asTrace (F2qCarrier inp.ops))
                (c.1 * d.qs'.B a (d.n1VecAt' w')) : ℤ) : ℂ) := fun c => by
          change ((charTwoSign (asTrace (F2qCarrier inp.ops))
            (d.qs'.B a (c.1 • d.n1VecAt' w')) : ℤ) : ℂ) = _
          rw [d.qs'.B_smul_right, mul_comm c.1]
        have hcardF : Fintype.card (F2qCarrier inp.ops) = inp.q := by
          convert f2qCarrier_card inp.ops
        have hsum_c : (∑ c : {c : F2qCarrier inp.ops // c ≠ 0},
            chiV' d a (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le (c, w')).1) =
            if d.qs'.B a (d.n1VecAt' w') = 0 then (inp.q : ℂ) - 1 else -1 := by
          simp_rw [hterm]
          have htr := o6m_asTrace_sum_nonzero (F := F2qCarrier inp.ops)
            (d.qs'.B a (d.n1VecAt' w'))
          have hcardF' : (Fintype.card (F2qCarrier inp.ops) : ℂ) = inp.q := by
            exact_mod_cast hcardF
          rw [hcardF'] at htr
          convert htr
        rw [hsum_c]
        have hBa : d.qs'.B a (d.n1VecAt' w') = 0 ↔
            d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') = 0 := by
          have ha_eq : d.sVecAt' s_a = lam • a := hsa
          rw [ha_eq, d.qs'.B_smul_left]
          exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left hlam⟩
        by_cases hb : d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') = 0
        · rw [if_pos (hBa.2 hb), if_pos hb]; ring
        · rw [if_neg (mt hBa.1 hb), if_neg hb]; ring
      simp_rw [hinner, Finset.sum_sub_distrib, hsum_y, sub_zero]
      have hdot_fib : (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          (if d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') = 0 then (inp.q : ℂ) else 0) * y_star w') =
          (inp.q : ℂ) * (vFiber' d.inp' s_a s_a ⬝ᵥ y_star) := by
        dsimp only [dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        have hfix : HypSplitData.ksnTransvAct d.inp' w' s_a = s_a ↔
            d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') = 0 := by
          obtain ⟨c₀, hc₀, hvec'⟩ := o6m_transv_act_vec hv' hF' w' s_a
          let c : F2qCarrier inp.ops := c₀
          have hc : c ≠ 0 := hc₀
          change d.sVecAt' (HypSplitData.ksnTransvAct d.inp' w' s_a) =
              c • (d.sVecAt' s_a + d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') • d.n1VecAt' w') at hvec'
          constructor
          · intro h
            have hs_eq := congrArg d.sVecAt' h
            rw [hvec'] at hs_eq
            have h1 : d.sVecAt' s_a = c • (d.sVecAt' s_a +
                d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') • d.n1VecAt' w') := hs_eq.symm
            by_contra hB_ne
            have hw_mem : (d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') * c) • d.n1VecAt' w' =
                (1 + c) • d.sVecAt' s_a := by
              funext k
              have hk := congrFun h1 k
              dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
              have h2 : (2 : F2qCarrier inp.ops) = 0 := by
                rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
              calc d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') * c * d.n1VecAt' w' k
                  = c * (d.sVecAt' s_a k + d.qs'.B (d.sVecAt' s_a) (d.n1VecAt' w') * d.n1VecAt' w' k) +
                      c * d.sVecAt' s_a k := by ring_nf; rw [h2]; ring
                _ = d.sVecAt' s_a k + c * d.sVecAt' s_a k := by rw [← hk]
                _ = (1 + c) * d.sVecAt' s_a k := by ring
            have hQ_eq := congrArg d.qs'.Q hw_mem
            have hq1 : d.qs'.Q (d.n1VecAt' w') = 1 := (d.n1Equiv' hm3_le w').2
            rw [d.qs'.Q_smul, d.qs'.Q_smul, hq1, d.sVecAt'_Q hm3_le s_a, mul_one, mul_zero] at hQ_eq
            exact (mul_ne_zero hB_ne hc) (o6m_sq_eq_zero hQ_eq)
          · intro hB
            rw [hB, zero_smul, add_zero] at hvec'
            exact d.sVecAt'_prop_inj hm3_le hc hvec'
        dsimp only [vFiber', dotProduct]
        simp_rw [hfix]
        split_ifs <;> ring
      have hfib_zero : vFiber' d.inp' s_a s_a ⬝ᵥ y_star = 0 := by
        obtain ⟨u', rfl⟩ := hy_star
        have heig : eThetaCMat d.inp' α *ᵥ (eThetaCMat d.inp' α *ᵥ u') =
            ((inp.q : ℂ) * ((inp.q : ℂ) + 1)) • (eThetaCMat d.inp' α *ᵥ u') := by
          have hsq := eThetaCMat_sq_eq hv' hp₀ hα
          have hpow : (d.inp'.q : ℂ) ^ (d.inp'.m₀ - 1) = (inp.q : ℂ) := by
            rw [hm2, pow_one]; rfl
          rw [hpow] at hsq
          rw [Matrix.mulVec_mulVec, hsq, Matrix.smul_mulVec]; rfl
        have hq_ne : (inp.q : ℂ) * ((inp.q : ℂ) + 1) ≠ 0 := by
          have hq2 : (2 : ℂ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
          positivity
        have hswap : vFiber' d.inp' s_a s_a ⬝ᵥ (eThetaCMat d.inp' α *ᵥ (eThetaCMat d.inp' α *ᵥ u')) =
            uVec' d.inp' α s_a s_a ⬝ᵥ (eThetaCMat d.inp' α *ᵥ u') := by
          calc vFiber' d.inp' s_a s_a ⬝ᵥ (eThetaCMat d.inp' α *ᵥ (eThetaCMat d.inp' α *ᵥ u'))
              = ((eThetaCMat d.inp' α)ᵀ *ᵥ vFiber' d.inp' s_a s_a) ⬝ᵥ (eThetaCMat d.inp' α *ᵥ u') :=
                  o6m_dot_mulVec_comm _ _ _
            _ = uVec' d.inp' α s_a s_a ⬝ᵥ (eThetaCMat d.inp' α *ᵥ u') := by
                  rw [eThetaCMat_symm hv' hp₀ hα]; rfl
        rw [heig, dotProduct_smul, smul_eq_mul, uVec'_self_eq_zero hv' hF' hm2 hε hp₀ hα s_a,
          zero_dotProduct] at hswap
        exact (mul_eq_zero.1 hswap).resolve_left hq_ne
      rw [hdot_fib, hfib_zero, mul_zero]

private lemma o6m_r21_quad_roots {F : Type*} [Field F] [CharP F 2] [Fintype F]
    {k : F} (hk : k ≠ 0) :
    (∀ c : {c : F // c ≠ 0}, k = c.1 + c.1⁻¹ → asTrace F k⁻¹ = 0) ∧
    (asTrace F k⁻¹ = 0 →
      ∃ c₁ c₂ : {c : F // c ≠ 0}, c₁ ≠ c₂ ∧
        ∀ c : {c : F // c ≠ 0}, k = c.1 + c.1⁻¹ ↔ c = c₁ ∨ c = c₂) := by
  have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  constructor
  · intro ⟨c, hc⟩ hkc
    let t := c * k⁻¹
    have ht : t ^ 2 + t = k⁻¹ ^ 2 := by
      have h1 : c ^ 2 + 1 = k * c := by
        have hm := congrArg (· * c) hkc
        dsimp only at hm
        rw [add_mul, inv_mul_cancel₀ hc] at hm
        calc c ^ 2 + 1 = c * c + 1 := by ring
          _ = k * c := hm.symm
      calc t ^ 2 + t = (c ^ 2 + k * c) * k⁻¹ ^ 2 := by
            have hck : c * k⁻¹ = k * c * k⁻¹ ^ 2 := by field_simp [hk]
            dsimp only [t]; rw [mul_pow, hck, ← add_mul]
        _ = (c ^ 2 + 1 + k * c + 1) * k⁻¹ ^ 2 := by
            have : c ^ 2 + 1 + k * c + 1 = c ^ 2 + k * c + (1 + 1) := by ring
            rw [this, CharTwo.add_self_eq_zero, add_zero]
        _ = (k * c + k * c + 1) * k⁻¹ ^ 2 := by rw [h1]
        _ = (0 + 1) * k⁻¹ ^ 2 := by rw [CharTwo.add_self_eq_zero]
        _ = k⁻¹ ^ 2 := by rw [zero_add, one_mul]
    have htr2 : asTrace F (k⁻¹ ^ 2) = 0 := (asTrace_eq_zero_iff (x := k⁻¹ ^ 2)).2 ⟨t, ht⟩
    rwa [asTrace_sq] at htr2
  · intro htr
    have htr2 : asTrace F (k⁻¹ ^ 2) = 0 := by rw [asTrace_sq]; exact htr
    obtain ⟨t, ht⟩ := (asTrace_eq_zero_iff (x := k⁻¹ ^ 2)).1 htr2
    have hneq0_1 : k * t ≠ 0 := fun h0 => by
      have ht0 : t = 0 := (mul_eq_zero.1 h0).resolve_left hk
      rw [ht0] at ht
      have h0' : (0 : F) = k⁻¹ ^ 2 := by simpa using ht
      exact pow_ne_zero 2 (inv_ne_zero hk) h0'.symm
    have hneq0_2 : k * (t + 1) ≠ 0 := fun h0 => by
      have ht1 : t + 1 = 0 := (mul_eq_zero.1 h0).resolve_left hk
      have ht1' : t = 1 := by
        calc t = (t + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = 1 := by rw [ht1, zero_add]
      rw [ht1'] at ht
      have h0' : (0 : F) = k⁻¹ ^ 2 := by simpa [CharTwo.add_self_eq_zero] using ht
      exact pow_ne_zero 2 (inv_ne_zero hk) h0'.symm
    let c₁ : {c : F // c ≠ 0} := ⟨k * t, hneq0_1⟩
    let c₂ : {c : F // c ≠ 0} := ⟨k * (t + 1), hneq0_2⟩
    refine ⟨c₁, c₂, ?_, ?_⟩
    · intro h
      have hv := congrArg Subtype.val h
      change k * t = k * (t + 1) at hv
      have h0 : k * 1 = 0 := by
        calc k * 1 = k * t + k * (t + 1) := by
              rw [mul_add, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          _ = k * t + k * t := by rw [hv]
          _ = 0 := CharTwo.add_self_eq_zero _
      rw [mul_one] at h0; exact hk h0
    · intro c
      have hprod : c₁.1 * c₂.1 = 1 := by
        change k * t * (k * (t + 1)) = 1
        calc k * t * (k * (t + 1)) = k ^ 2 * (t ^ 2 + t) := by ring
          _ = k ^ 2 * k⁻¹ ^ 2 := by rw [ht]
          _ = (k * k⁻¹) ^ 2 := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hk, one_pow]
      have hsum : c₁.1 + c₂.1 = k := by
        change k * t + k * (t + 1) = k
        rw [mul_add, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      constructor
      · intro hkc
        have hmul0 : (c.1 + c₁.1) * (c.1 + c₂.1) = 0 := by
          have hc_sq : c.1 ^ 2 + k * c.1 + 1 = 0 := by
            have hm := congrArg (· * c.1) hkc
            rw [add_mul, inv_mul_cancel₀ c.2] at hm
            calc c.1 ^ 2 + k * c.1 + 1 = (c.1 * c.1 + 1) + k * c.1 := by ring
              _ = k * c.1 + k * c.1 := by rw [← hm]
              _ = 0 := CharTwo.add_self_eq_zero _
          calc (c.1 + c₁.1) * (c.1 + c₂.1)
              = c.1 ^ 2 + (c₁.1 + c₂.1) * c.1 + c₁.1 * c₂.1 := by ring
            _ = c.1 ^ 2 + k * c.1 + 1 := by rw [hsum, hprod]
            _ = 0 := hc_sq
        rcases mul_eq_zero.1 hmul0 with h1 | h2'
        · left; ext; calc c.1 = (c.1 + c₁.1) + c₁.1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = c₁.1 := by rw [h1, zero_add]
        · right; ext; calc c.1 = (c.1 + c₂.1) + c₂.1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = c₂.1 := by rw [h2', zero_add]
      · rintro (rfl | rfl)
        · have hc₁_inv : c₁.1⁻¹ = c₂.1 := inv_eq_of_mul_eq_one_right hprod
          rw [hc₁_inv, hsum]
        · have hc₂_inv : c₂.1⁻¹ = c₁.1 := inv_eq_of_mul_eq_one_left hprod
          rw [hc₂_inv, add_comm c₂.1 c₁.1, hsum]

private lemma o6m_pullbackG_sum_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (y_star : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (hy_star : y_star ∈ LinearMap.range (eThetaCMat d.inp' α).toLin')
    (w₀' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    let hm3_le : 3 ≤ inp.m₀ := by omega
    let wStar := d.n1VecAt' w₀'
    (∑ u : {u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops //
        u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0},
      o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1) = ((inp.q : ℂ) - 1) * y_star w₀' := by
  intro hm3_le wStar
  let hv' := o6m_hv' d hm3
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  have hm2 : d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  have hwQ : d.qs'.Q wStar = 1 := (d.n1Equiv' hm3_le w₀').2
  have hsub_aniso : (∑ u : {u // u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0},
        o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1) =
      ∑ p : {c : F2qCarrier inp.ops // c ≠ 0} × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        if p.1.1 • d.n1VecAt' p.2 ≠ wStar ∧
            d.qs'.Q (p.1.1 • d.n1VecAt' p.2 + wStar) = 0
        then y_star p.2 else 0 := by
    let S₁ := {u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops //
        (u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0) ∧ d.qs'.Q u ≠ 0}
    have h1 : (∑ u : {u // u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0},
          o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1) =
        ∑ u : S₁, o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1 := by
      have hzer : ∀ u : {u // u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0},
          (if d.qs'.Q u.1 ≠ 0 then o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1 else 0) =
            o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1 := fun u => by
        by_cases hQ : d.qs'.Q u.1 = 0
        · rw [if_neg (not_not.2 hQ)]; dsimp only [o6mPullbackG]; rw [dif_pos hQ]
        · rw [if_pos hQ]
      have h1_step : (∑ u : {u // u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0},
            o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1) =
          ∑ u : {u // u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0},
            if d.qs'.Q u.1 ≠ 0 then o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1 else 0 :=
        Finset.sum_congr rfl fun u _ => (hzer u).symm
      rw [h1_step, ← Finset.sum_filter, ← Finset.sum_coe_sort]
      refine Fintype.sum_equiv
        { toFun := fun u => ⟨u.1.1, u.1.2, (Finset.mem_filter.1 u.2).2⟩
          invFun := fun u => ⟨⟨u.1, u.2.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, u.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => rfl
    have h2 : (∑ p : {c : F2qCarrier inp.ops // c ≠ 0} × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          if p.1.1 • d.n1VecAt' p.2 ≠ wStar ∧
              d.qs'.Q (p.1.1 • d.n1VecAt' p.2 + wStar) = 0
          then y_star p.2 else 0) =
        ∑ p : {p : {c : F2qCarrier inp.ops // c ≠ 0} × Fin (enumN1Vecs inp.ops d.inp'.qMat).length //
            p.1.1 • d.n1VecAt' p.2 ≠ wStar ∧ d.qs'.Q (p.1.1 • d.n1VecAt' p.2 + wStar) = 0},
          y_star p.1.2 := by
      have h2_step : (∑ p : {c : F2qCarrier inp.ops // c ≠ 0} × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
            if p.1.1 • d.n1VecAt' p.2 ≠ wStar ∧
                d.qs'.Q (p.1.1 • d.n1VecAt' p.2 + wStar) = 0
            then y_star p.2 else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : {c : F2qCarrier inp.ops // c ≠ 0} ×
              Fin (enumN1Vecs inp.ops d.inp'.qMat).length =>
                p.1.1 • d.n1VecAt' p.2 ≠ wStar ∧ d.qs'.Q (p.1.1 • d.n1VecAt' p.2 + wStar) = 0),
            y_star p.2 := (Finset.sum_filter _ _).symm
      rw [h2_step, ← Finset.sum_coe_sort]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
    rw [h1, h2]
    let eAniso : {u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops //
        (u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0) ∧ d.qs'.Q u ≠ 0} ≃
        {p : {c : F2qCarrier inp.ops // c ≠ 0} × Fin (enumN1Vecs inp.ops d.inp'.qMat).length //
          p.1.1 • d.n1VecAt' p.2 ≠ wStar ∧ d.qs'.Q (p.1.1 • d.n1VecAt' p.2 + wStar) = 0} :=
      { toFun := fun u => ⟨(o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le).symm ⟨u.1, u.2.2⟩,
          by
            have happ := congrArg Subtype.val
              ((o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le).apply_symm_apply ⟨u.1, u.2.2⟩)
            change _ • d.n1VecAt' _ = u.1 at happ
            rw [happ]; exact u.2.1⟩
        invFun := fun p => ⟨(o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le p.1).1,
          p.2, (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le p.1).2⟩
        left_inv := fun u => by
          have happ := congrArg (fun x : {x // d.qs'.Q x ≠ 0} => x.1)
            ((o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le).apply_symm_apply ⟨u.1, u.2.2⟩)
          exact Subtype.ext happ
        right_inv := fun p => Subtype.ext
          ((o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le).symm_apply_apply p.1) }
    refine Fintype.sum_equiv eAniso _ _ fun u => ?_
    dsimp only [o6mPullbackG, eAniso]; rw [dif_neg u.2.2]; rfl
  rw [hsub_aniso, Fintype.sum_prod_type, Finset.sum_comm]
  have hcond : ∀ (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) (c : {c : F2qCarrier inp.ops // c ≠ 0}),
      (c.1 • d.n1VecAt' w' ≠ wStar ∧ d.qs'.Q (c.1 • d.n1VecAt' w' + wStar) = 0) ↔
        ((c.1 ≠ 1 ∨ w' ≠ w₀') ∧ d.qs'.B (d.n1VecAt' w') wStar = c.1 + c.1⁻¹) := fun w' c => by
    have hne_iff : c.1 • d.n1VecAt' w' ≠ wStar ↔ (c.1 ≠ 1 ∨ w' ≠ w₀') := by
      rw [ne_eq, ne_eq, ne_eq, ← not_and_or, not_iff_not]
      constructor
      · intro h
        have hq1 : d.qs'.Q (d.n1VecAt' w') = 1 := (d.n1Equiv' hm3_le w').2
        have hQ : d.qs'.Q (c.1 • d.n1VecAt' w') = d.qs'.Q wStar := congrArg d.qs'.Q h
        rw [d.qs'.Q_smul, hq1, hwQ, mul_one] at hQ
        have hc1 : c.1 = 1 := by
          have h0 : (c.1 + 1) ^ 2 = 0 := by
            have h2 : (2 : F2qCarrier inp.ops) = 0 := by
              rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
            calc (c.1 + 1) ^ 2 = c.1 ^ 2 + 2 * c.1 + 1 := by ring
              _ = 1 + 0 * c.1 + 1 := by rw [hQ, h2]
              _ = 0 := by rw [zero_mul, add_zero, CharTwo.add_self_eq_zero]
          have h1 := o6m_sq_eq_zero h0
          calc c.1 = (c.1 + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = 1 := by rw [h1, zero_add]
        refine ⟨hc1, (d.n1Equiv' hm3_le).injective (Subtype.ext ?_)⟩
        change d.n1VecAt' w' = d.n1VecAt' w₀'
        rwa [hc1, one_smul] at h
      · rintro ⟨hc1, rfl⟩; rw [hc1, one_smul]
    have hQ_iff : d.qs'.Q (c.1 • d.n1VecAt' w' + wStar) = 0 ↔
        d.qs'.B (d.n1VecAt' w') wStar = c.1 + c.1⁻¹ := by
      have hq1 : d.qs'.Q (d.n1VecAt' w') = 1 := (d.n1Equiv' hm3_le w').2
      rw [d.qs'.polar, d.qs'.Q_smul, hq1, hwQ, mul_one, d.qs'.B_smul_left]
      have h2 : (2 : F2qCarrier inp.ops) = 0 := by
        rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
      constructor
      · intro h
        have hm := congrArg (c.1⁻¹ * ·) h
        rw [mul_zero, mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ c.2, one_mul, mul_one,
          show c.1⁻¹ * c.1 ^ 2 = c.1 by rw [sq, ← mul_assoc, inv_mul_cancel₀ c.2, one_mul]] at hm
        calc d.qs'.B (d.n1VecAt' w') wStar
            = (c.1 + c.1⁻¹ + d.qs'.B (d.n1VecAt' w') wStar) + (c.1 + c.1⁻¹) := by
                ring_nf; rw [h2]; ring
          _ = 0 + (c.1 + c.1⁻¹) := by rw [hm]
          _ = c.1 + c.1⁻¹ := zero_add _
      · intro h
        rw [h, mul_add, mul_inv_cancel₀ c.2, ← sq]
        ring_nf; rw [h2]; ring
    exact and_congr hne_iff hQ_iff
  have hsum_w' : ∀ w', (∑ c : {c : F2qCarrier inp.ops // c ≠ 0},
        if c.1 • d.n1VecAt' w' ≠ wStar ∧ d.qs'.Q (c.1 • d.n1VecAt' w' + wStar) = 0
        then y_star w' else 0) =
      if d.qs'.B (d.n1VecAt' w') wStar = 0 then
        (if w' ≠ w₀' then y_star w' else 0)
      else if asTrace (F2qCarrier inp.ops) (d.qs'.B (d.n1VecAt' w') wStar)⁻¹ = 0 then
        2 * y_star w'
      else 0 := fun w' => by
    simp_rw [hcond]
    by_cases hk : d.qs'.B (d.n1VecAt' w') wStar = 0
    · rw [if_pos hk]
      have hc1_uniq : ∀ c : {c : F2qCarrier inp.ops // c ≠ 0},
          (0 : F2qCarrier inp.ops) = c.1 + c.1⁻¹ ↔ c.1 = 1 := fun c => by
        constructor
        · intro h
          have hc2 : c.1 ^ 2 = 1 := by
            have hm := congrArg (c.1 * ·) h
            rw [mul_zero, mul_add, mul_inv_cancel₀ c.2, ← sq] at hm
            calc c.1 ^ 2 = (c.1 ^ 2 + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = 0 + 1 := by rw [← hm]
              _ = 1 := zero_add 1
          have h0 : (c.1 + 1) ^ 2 = 0 := by
            have h2 : (2 : F2qCarrier inp.ops) = 0 := by
              rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
            calc (c.1 + 1) ^ 2 = c.1 ^ 2 + 2 * c.1 + 1 := by ring
              _ = 1 + 0 * c.1 + 1 := by rw [hc2, h2]
              _ = 0 := by rw [zero_mul, add_zero, CharTwo.add_self_eq_zero]
          have h1 := o6m_sq_eq_zero h0
          calc c.1 = (c.1 + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = 1 := by rw [h1, zero_add]
        · intro hc1; rw [hc1, inv_one, CharTwo.add_self_eq_zero]
      rw [hk]; simp_rw [hc1_uniq]
      let oneC : {c : F2qCarrier inp.ops // c ≠ 0} := ⟨1, one_ne_zero⟩
      rw [Finset.sum_eq_single oneC
        (fun c _ hc => if_neg fun h => hc (Subtype.ext h.2))
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [oneC]
    · rw [if_neg hk]
      by_cases htr : asTrace (F2qCarrier inp.ops) (d.qs'.B (d.n1VecAt' w') wStar)⁻¹ = 0
      · rw [if_pos htr]
        obtain ⟨c₁, c₂, hc12, hiff⟩ := (o6m_r21_quad_roots hk).2 htr
        have hne_or : ∀ c : {c : F2qCarrier inp.ops // c ≠ 0},
            ((c.1 ≠ 1 ∨ w' ≠ w₀') ∧ d.qs'.B (d.n1VecAt' w') wStar = c.1 + c.1⁻¹) ↔
              (c = c₁ ∨ c = c₂) := fun c => by
          constructor
          · exact fun h => (hiff c).1 h.2
          · intro hc
            refine ⟨?_, (hiff c).2 hc⟩
            right; intro hw_eq; apply hk
            rw [hw_eq]; exact d.qs'.B_self _
        simp_rw [hne_or]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁), if_pos (Or.inl rfl),
          ← Finset.add_sum_erase (Finset.univ.erase c₁) _ (Finset.mem_erase.2 ⟨hc12.symm, Finset.mem_univ c₂⟩),
          if_pos (Or.inr rfl)]
        have h0 : ∑ c ∈ (Finset.univ.erase c₁).erase c₂,
            (if c = c₁ ∨ c = c₂ then y_star w' else 0) = 0 :=
          Finset.sum_eq_zero fun c hc => by
            rw [if_neg (by
              push Not
              exact ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1, (Finset.mem_erase.1 hc).1⟩)]
        rw [h0, add_zero]; ring
      · rw [if_neg htr]
        exact Finset.sum_eq_zero fun c _ =>
          if_neg fun h => htr ((o6m_r21_quad_roots hk).1 c h.2)
  simp_rw [hsum_w']
  have hsplit_k : (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        if d.qs'.B (d.n1VecAt' w') wStar = 0 then
          (if w' ≠ w₀' then y_star w' else 0)
        else if asTrace (F2qCarrier inp.ops) (d.qs'.B (d.n1VecAt' w') wStar)⁻¹ = 0 then
          2 * y_star w'
        else 0) =
      (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        if w' ≠ w₀' ∧ d.qs'.B wStar (d.n1VecAt' w') = 0 then y_star w' else 0) +
      (2 : ℂ) * ∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp.ops => k ≠ 0 ∧ asTrace _ k⁻¹ = 0),
        ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          if d.qs'.B wStar (d.n1VecAt' w') = k then y_star w' else 0 := by
    have hpart1 : (∑ w', if d.qs'.B (d.n1VecAt' w') wStar = 0 then
          (if w' ≠ w₀' then y_star w' else 0) else 0) =
        ∑ w', if w' ≠ w₀' ∧ d.qs'.B wStar (d.n1VecAt' w') = 0 then y_star w' else 0 :=
      Finset.sum_congr rfl fun w' _ => by
        rw [d.qs'.B_symm (d.n1VecAt' w') wStar]
        split_ifs <;> simp_all
    have hpart2 : (∑ w', if d.qs'.B (d.n1VecAt' w') wStar = 0 then 0 else
          if asTrace (F2qCarrier inp.ops) (d.qs'.B (d.n1VecAt' w') wStar)⁻¹ = 0 then
            2 * y_star w' else 0) =
        (2 : ℂ) * ∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp.ops => k ≠ 0 ∧ asTrace _ k⁻¹ = 0),
          ∑ w', if d.qs'.B wStar (d.n1VecAt' w') = k then y_star w' else 0 := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [d.qs'.B_symm (d.n1VecAt' w') wStar]
      by_cases hk : d.qs'.B wStar (d.n1VecAt' w') = 0
      · rw [if_pos hk]
        symm; exact Finset.sum_eq_zero fun k hk_mem => by
          have hk_ne : k ≠ 0 := (Finset.mem_filter.1 hk_mem).2.1
          rw [if_neg (fun h => hk_ne (h.symm.trans hk)), mul_zero]
      · rw [if_neg hk]
        by_cases htr : asTrace (F2qCarrier inp.ops) (d.qs'.B wStar (d.n1VecAt' w'))⁻¹ = 0
        · rw [if_pos htr]
          rw [Finset.sum_eq_single (d.qs'.B wStar (d.n1VecAt' w'))]
          · rw [if_pos rfl]
          · intro k _ hk_eq
            rw [if_neg hk_eq.symm, mul_zero]
          · intro hmem; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, htr⟩) hmem
        · rw [if_neg htr]
          symm; exact Finset.sum_eq_zero fun k hk_mem => by
            have htr_k := (Finset.mem_filter.1 hk_mem).2.2
            rw [if_neg (fun h => htr (by rw [h]; exact htr_k)), mul_zero]
    rw [← hpart1, ← hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w' _ => by split_ifs <;> ring
  have hA0_term : (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        if w' ≠ w₀' ∧ d.qs'.B wStar (d.n1VecAt' w') = 0 then y_star w' else 0) =
      ((inp.q : ℂ) - 1) * y_star w₀' := by
    have h0 := o4m_A0_y_eq hv' hF' hm2 hε hp₀ hα hy_star w₀'
    change (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        if w' ≠ w₀' ∧ d.qs'.B wStar (d.n1VecAt' w') = 0 then y_star w' else 0) =
      ((inp.q : ℂ) - 1) * y_star w₀' at h0
    exact h0
  have hAk_term : ∀ k ∈ Finset.univ.filter (fun k : F2qCarrier inp.ops => k ≠ 0 ∧ asTrace _ k⁻¹ = 0),
      (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        if d.qs'.B wStar (d.n1VecAt' w') = k then y_star w' else 0) = 0 := fun k hk => by
    have hk_p := (Finset.mem_filter.1 hk).2
    have h0 := o4m_Ak_y_eq_zero hv' hF' hm2 hε hp₀ hα hy_star w₀' hk_p.1 hk_p.2
    change (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        if d.qs'.B wStar (d.n1VecAt' w') = k then y_star w' else 0) = 0 at h0
    exact h0
  rw [hsplit_k, hA0_term, Finset.sum_eq_zero hAk_term, mul_zero, add_zero]

private lemma o6m_delta_mem_vSubspace {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα) (hB_d : B.d = d)
    (hRow_span : Submodule.span ℂ (Set.range (Sum.elim B.bTop B.bBot)) =
      LinearMap.ker (instPSMat inp).toLin')
    (y_star : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (hy_star : y_star ∈ LinearMap.range (eThetaCMat d.inp' α).toLin')
    (u₁ : Fin inp.sReps.length → ℂ)
    (hu₁_top : ∀ i, B.bTop i ⬝ᵥ u₁ =
      B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
        (fun s => if s = d.sOutPoint 0 then 1 else 0) *ᵥ d.liftWTheta (by omega) y_star))
    (hu₁_bot : ∀ r, B.bBot r ⬝ᵥ u₁ = 0) :
    (mProjKSNOp (HypSplitData.ksnTransvAct inp)
      (fun s => if s = d.sOutPoint 0 then 1 else 0) *ᵥ d.liftWTheta (by omega) y_star - u₁) ∈
      vSubspace inp := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  let ev₁ : Fin inp.sReps.length → ℂ := fun s => if s = d.sOutPoint 0 then 1 else 0
  let y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ := d.liftWTheta hm3_le y_star
  let z₁ := mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y
  refine o6m_orth_ker_PS_mem_vSubspace hv fun v hv_ker => ?_
  rw [← hRow_span, Submodule.mem_span_range_iff_exists_fun] at hv_ker
  obtain ⟨c, rfl⟩ := hv_ker
  rw [Fintype.sum_sum_type]
  have htop0 : ∀ i, (z₁ - u₁) ⬝ᵥ B.bTop i = 0 := fun i => by
    rw [dotProduct_comm, dotProduct_sub, hu₁_top i, sub_self]
  have hbot0 : ∀ r, (z₁ - u₁) ⬝ᵥ B.bBot r = 0 := fun r => by
    rw [dotProduct_comm, dotProduct_sub, hu₁_bot r, sub_zero]
    refine Fin.cases ?_ (fun k => ?_) r
    · have hb0 : B.bBot 0 = phi0Vec hv hF d := by
        have h0 : B.bBot 0 = phi0Vec hv hF B.d := by
          rw [B.hbBot_def]; simp only [Fin.cases_zero]
        rw [h0, hB_d]
      rw [hb0]
      exact phi0Vec_dot_M_any_liftWTheta_eq_zero hv hF d hm3 hε hp₀ hα hy_star ev₁
    · have hbk : ∃ v2, B.bBot k.succ = d.liftVS hm3_le v2 := by
        refine ⟨by rw [← hB_d]; exact B.v2Basis k, ?_⟩
        rw [B.hbBot_def]; simp only [Fin.cases_succ]
        cases hB_d; rfl
      obtain ⟨v2, hv2_eq⟩ := hbk
      rw [hv2_eq]
      exact liftVS_dot_M_sOut_liftWTheta_eq_zero hv hF d hm3_le v2 y_star 0
  dsimp only [z₁, y, ev₁] at htop0 hbot0
  simp only [Sum.elim_inl, Sum.elim_inr, dotProduct_add, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, htop0, hbot0, mul_zero, Finset.sum_const_zero, add_zero]

theorem o6m_r21_exact {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length)
    (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα)
    (hB : B = buildO6mKSNBlock inp hv hF hm3 hε hp₀ hα d p₀) (hB_d : B.d = d)
    (y_star : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (hy_star : y_star ∈ LinearMap.range (eThetaCMat d.inp' α).toLin')
    (w₀' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    let wStar := d.n1VecAt' w₀'
    let y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ := d.liftWTheta (by omega) y_star
    let ev₁ : Fin inp.sReps.length → ℂ := fun s => if s = d.sOutPoint 0 then 1 else 0
    let ev₂ : Fin inp.sReps.length → ℂ := fun s => if s = d.sOutPoint wStar then 1 else 0
    let c₂ : Fin (inp.q ^ 4) → ℂ := fun l => B.bBot 0 ⬝ᵥ B.colLeft l ev₂
    let h₁ : Fin (inp.q ^ 4) → ℂ := fun i =>
      B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y)
    c₂ ⬝ᵥ (B.A₀inv *ᵥ h₁) = -((inp.q : ℂ) + 1) * y_star w₀' := by
  intro wStar y ev₁ ev₂ c₂ h₁
  have hm3_le : 3 ≤ inp.m₀ := by omega
  let hv' := o6m_hv' d hm3
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  have hm2 : d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  have hwQ : d.qs'.Q wStar = 1 := (d.n1Equiv' hm3_le w₀').2
  obtain ⟨hRow_ind, hRow_span⟩ := o6m_bRow_span_ker_PS hv hF hm3 hε hp₀ hα d p₀ B hB
  obtain ⟨eColLeft, VS_mat, hwLeft_mem, hVS_mem, _, _, _, _, hcolLeft_eq⟩ :=
    o6m_wCol_span_eTheta hv hF hm3 hε hp₀ hα d p₀ B hB hB_d
  let sOutInd : Fin inp.sReps.length → ℂ := fun s => if d.sOutPred s then 1 else 0
  let sOutIndB : Fin inp.sReps.length → ℂ := fun s => if B.d.sOutPred s then 1 else 0
  have hsOut_eq : sOutIndB = sOutInd := by subst hB_d; rfl
  let αv := B.A₀inv *ᵥ h₁
  let u₁ : Fin inp.sReps.length → ℂ := ∑ l : Fin (inp.q ^ 4), αv l • B.colLeft l sOutInd
  let y_u : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ :=
    ∑ a, αv (eColLeft (.inl a)) • B.wLeft a
  let z_u : Fin inp.sReps.length → ℂ :=
    ∑ b, αv (eColLeft (.inr b)) • (fun s => VS_mat b s)
  have hy_u_mem : y_u ∈ LinearMap.range (eThetaCMat inp α).toLin' :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hwLeft_mem a)
  have hz_u_mem : z_u ∈ vSubspace inp :=
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hVS_mem b)
  have hu₁_eq : u₁ = mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ y_u +
      (fun s => sOutInd s * z_u s) := by
    ext s
    dsimp only [u₁]
    rw [← Fintype.sum_equiv eColLeft _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    congr 1
    · simp only [y_u, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcolLeft_eq (eColLeft (.inl a)) sOutInd, eColLeft.symm_apply_apply]
    · simp only [z_u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hcolLeft_eq (eColLeft (.inr b)) sOutInd, eColLeft.symm_apply_apply]
      dsimp only; ring
  have hc₂_eq : c₂ ⬝ᵥ αv = phi0Vec hv hF d ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ y_u) := by
    have h1 : c₂ ⬝ᵥ αv = B.bBot 0 ⬝ᵥ ∑ l : Fin (inp.q ^ 4), αv l • B.colLeft l ev₂ := by
      rw [dotProduct_sum]
      simp only [c₂, dotProduct_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1, ← Fintype.sum_equiv eColLeft _ _ (fun _ => rfl), Fintype.sum_sum_type]
    have hbot0 : B.bBot 0 = phi0Vec hv hF d := by
      have h0 : B.bBot 0 = phi0Vec hv hF B.d := by rw [B.hbBot_def]; simp
      rw [h0, hB_d]
    have hleft : ∑ a, αv (eColLeft (.inl a)) • B.colLeft (eColLeft (.inl a)) ev₂ =
        mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ y_u := by
      ext s
      simp only [y_u, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcolLeft_eq (eColLeft (.inl a)) ev₂, eColLeft.symm_apply_apply]
    have hright : B.bBot 0 ⬝ᵥ ∑ b, αv (eColLeft (.inr b)) • B.colLeft (eColLeft (.inr b)) ev₂ = 0 := by
      rw [dotProduct_sum]
      exact Finset.sum_eq_zero fun b _ => by
        rw [dotProduct_smul, smul_eq_mul]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => ?_)
        rw [hcolLeft_eq (eColLeft (.inr b)) ev₂, eColLeft.symm_apply_apply]
        dsimp only [ev₂]
        by_cases hs : s = d.sOutPoint wStar
        · subst hs; rw [hbot0, phi0Vec_out hv hF d, zero_mul]
        · rw [if_neg hs, zero_mul, mul_zero]
    rw [dotProduct_add, hright, add_zero, hleft, hbot0]
  let z₁ := mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y
  let δ := z₁ - u₁
  have hδ_mem : δ ∈ vSubspace inp := by
    refine o6m_delta_mem_vSubspace hv hF hm3 hε hp₀ hα d B hB_d hRow_span y_star hy_star u₁ ?_ ?_
    · intro i
      calc B.bTop i ⬝ᵥ u₁
          = ∑ l, αv l * (B.bTop i ⬝ᵥ B.colLeft l sOutInd) := by
              rw [dotProduct_sum]
              exact Finset.sum_congr rfl fun l _ => by rw [dotProduct_smul, smul_eq_mul]
        _ = (B.A₀ *ᵥ αv) i := by
              simp only [Matrix.mulVec, dotProduct]
              exact Finset.sum_congr rfl fun l _ => by
                have hA0_col : B.bTop i ⬝ᵥ B.colLeft l sOutInd = B.A₀ i l := by
                  rw [← hsOut_eq]; exact (B.hA₀_def i l).symm
                rw [← dotProduct, hA0_col, mul_comm]
        _ = h₁ i := by dsimp only [αv]; rw [Matrix.mulVec_mulVec, B.hA₀r, Matrix.one_mulVec]
    · intro r
      rw [dotProduct_sum]
      exact Finset.sum_eq_zero fun l _ => by
        rw [dotProduct_smul, smul_eq_mul, ← hsOut_eq, B.hcolLeft_sOut_bot r l, mul_zero]
  let z_tot := z_u + δ
  have hz_tot_mem : z_tot ∈ vSubspace inp := Submodule.add_mem _ hz_u_mem hδ_mem
  have hphi0_u_eq : phi0Mat d *ᵥ y_u = -((inp.q : ℂ)⁻¹ • o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star) := by
    have hdiff0 : (inp.q : ℂ) • (phi0Mat d *ᵥ y_u) + o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star = 0 := by
      refine fourier_eq_zero_of_all d hm3_le fun a => ?_
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases ha : a = 0 ∨ d.qs'.Q a = 0
      · rw [phi0_eTheta_range_fourier_vanish d hm3_le hp₀ hα hy_u_mem ha,
          o6m_chiV_dot_pullbackG_zero hv hF d hm3 hε hp₀ hα y_star hy_star ha, mul_zero, add_zero]
      · push Not at ha
        have hdot_z : chiV' d a ⬝ᵥ (fun u => z_tot (d.sOutPoint u)) = 0 := by
          have h1 := congrArg (fun f : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ =>
              chiV' d a ⬝ᵥ f) (funext fun u => congrFun hz_tot_mem.2 (d.sOutPoint u))
          rw [fourier_adjSMat_sOut_eq d hm3_le ha.2 z_tot] at h1
          have hrhs : (chiV' d a ⬝ᵥ fun u => (rSC inp • z_tot) (d.sOutPoint u)) =
              rSC inp * (chiV' d a ⬝ᵥ fun u => z_tot (d.sOutPoint u)) := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ => by ring
          rw [hrhs] at h1
          have ha0 : a ≠ 0 := fun h => ha.2 (by rw [h, o6m_Q_zero])
          have hne_eig : cQ0Eig d a - 1 - rSC inp ≠ 0 := by
            simp only [cQ0Eig, if_neg ha0, if_neg ha.2, rSC, hm3, hε]
            have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
            have hneZ : -(-1 : ℤ) * (inp.q : ℤ) ^ (3 - 2) - 1 -
                ((-1 : ℤ) * (inp.q : ℤ) ^ (3 - 1) - 1) ≠ 0 := by
              simp only [Nat.reduceSub, pow_one]; nlinarith
            exact_mod_cast hneZ
          exact (mul_eq_zero.1 (show (cQ0Eig d a - 1 - rSC inp) * _ = 0 by linear_combination h1)).resolve_left hne_eig
        have h_sOut_eq : o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star =
            -(cQ0Mat d *ᵥ (phi0Mat d *ᵥ y_u)) + (fun u => z_tot (d.sOutPoint u)) := by
          ext u
          rw [← o6m_mProj_v1_liftWTheta_sOut hv hF d hm3 hp₀ hα y_star hy_star u]
          have hz_eq : z₁ (d.sOutPoint u) = u₁ (d.sOutPoint u) + δ (d.sOutPoint u) := by
            dsimp only [δ]; simp
          change z₁ (d.sOutPoint u) = _
          rw [hz_eq, hu₁_eq]
          simp only [Pi.add_apply, Pi.neg_apply, z_tot]
          rw [mProjKSNOp_sOut_sOut d hm3_le hp₀ hα hy_u_mem u]
          dsimp only [sOutInd]; rw [if_pos (d.sOutPoint_sOutPred u), one_mul]
          ring
        have hdot_eq := congrArg (chiV' d a ⬝ᵥ ·) h_sOut_eq
        rw [dotProduct_add, dotProduct_neg, hdot_z, add_zero, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, cQ0Mat_symm, cQ0Mat_mulVec_chiV' d hm3_le a,
          smul_dotProduct, smul_eq_mul] at hdot_eq
        have heig_q : cQ0Eig d a = (inp.q : ℂ) := by
          have ha0 : a ≠ 0 := fun h => ha.2 (by rw [h, o6m_Q_zero])
          simp only [cQ0Eig, if_neg ha0, if_neg ha.2, hm3, hε]
          push_cast; ring
        rw [heig_q] at hdot_eq
        linear_combination hdot_eq
    have hq_ne : (inp.q : ℂ) ≠ 0 := by exact_mod_cast (by have := hv.hq_ge2; omega : inp.q ≠ 0)
    have hneg : (inp.q : ℂ) • (phi0Mat d *ᵥ y_u) = -o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star :=
      eq_neg_of_add_eq_zero_left hdiff0
    have hmul := congrArg ((inp.q : ℂ)⁻¹ • ·) hneg
    rwa [smul_smul, inv_mul_cancel₀ hq_ne, one_smul, smul_neg] at hmul
  have hA : phi0Vec hv hF d ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ y_u) =
      ((inp.q : ℂ) ^ 2 + 1) * (phi0Mat d *ᵥ y_u) wStar +
        ∑ u : {u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops //
            u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0},
          (phi0Mat d *ᵥ y_u) u.1 := by
    simp only [dotProduct, Matrix.mulVec, mProjKSNOp]
    simp_rw [Finset.mul_sum]
    have hinl : ∀ p : {b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
        d.n1HypEquiv hm3_le (.inl p) = d.n1OutVec p.1 p.2 := fun _ => rfl
    have hinr : ∀ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        d.n1HypEquiv hm3_le (.inr p) = d.n1PerpVec hm3_le p.1 p.2 := fun _ => rfl
    rw [Finset.sum_comm, ← Fintype.sum_equiv (d.n1HypEquiv hm3_le) _ _ (fun _ => rfl),
      Fintype.sum_sum_type]
    simp_rw [hinl, hinr]
    have hperp0 : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        ∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
          (ev₂ (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2) s) *
            y_u (d.n1PerpVec hm3_le p.1 p.2))) = 0 :=
      Finset.sum_eq_zero fun p _ => by
        have h_eq : (∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
            (ev₂ (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2) s) *
              y_u (d.n1PerpVec hm3_le p.1 p.2))) =
            phi0Vec hv hF d (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2)
              (d.sOutPoint wStar)) * y_u (d.n1PerpVec hm3_le p.1 p.2) := by
          rw [Finset.sum_eq_single (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2)
              (d.sOutPoint wStar))]
          · dsimp only [ev₂]
            rw [ksnTransvAct_invol hv hF, if_pos rfl, one_mul]
          · intro s _ hs
            have hne : HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2) s ≠
                d.sOutPoint wStar := fun h => hs (by rw [← h, ksnTransvAct_invol hv hF])
            dsimp only [ev₂]; rw [if_neg hne, zero_mul, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h_eq]
        have hp_out : d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2)
            (d.sOutPoint wStar)) := (d.transvAct_sOut_out hm3_le wStar).2 p.1 p.2
        have hpt : HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3_le p.1 p.2) (d.sOutPoint wStar) =
            d.sOutPoint (d.sOutEquiv ⟨_, hp_out⟩) :=
          (congrArg Subtype.val (d.sOutEquiv.symm_apply_apply ⟨_, hp_out⟩)).symm
        rw [hpt, phi0Vec_out hv hF d, zero_mul]
    rw [hperp0, add_zero, Fintype.sum_prod_type, Finset.sum_comm]
    have hstep_out : ∀ (b : {b : F2qCarrier inp.ops // b ≠ 0})
        (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
        (∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
          (ev₂ (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) s) * y_u (d.n1OutVec b u))) =
        (if u = wStar then (inp.q : ℂ) ^ 2 + 1
         else if d.qs'.Q (u + wStar) = 0 then 1 else 0) * y_u (d.n1OutVec b u) := by
      intro b u
      have h_eq : (∑ s : Fin inp.sReps.length, phi0Vec hv hF d s *
          (ev₂ (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) s) * y_u (d.n1OutVec b u))) =
          phi0Vec hv hF d (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint wStar)) *
            y_u (d.n1OutVec b u) := by
        rw [Finset.sum_eq_single (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint wStar))]
        · dsimp only [ev₂]; rw [ksnTransvAct_invol hv hF, if_pos rfl, one_mul]
        · intro s _ hs
          have hne : HypSplitData.ksnTransvAct inp (d.n1OutVec b u) s ≠ d.sOutPoint wStar :=
            fun h => hs (by rw [← h, ksnTransvAct_invol hv hF])
          dsimp only [ev₂]; rw [if_neg hne, zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h_eq]
      congr 1
      by_cases hQ_uw : d.qs'.Q (u + wStar) = 0
      · obtain ⟨c, hc, hact⟩ :=
          o6m_transv_act_vec hv.toValidOrth2fQuad hF (d.n1OutVec b u) (d.sOutPoint wStar)
        rcases d.sOutPoint_prop wStar with ⟨lam, hlam, hv2⟩
        have hB_vn : d.qs.B (sVecAt inp (d.sOutPoint wStar)) (n1VecAt inp (d.n1OutVec b u)) =
            lam * b.1⁻¹ := by
          rw [hv2, d.n1OutVec_vec, d.qs.B_smul_left, d.hypUnsplit_B, d.qs'.B_smul_right,
            hwQ, one_mul, mul_one]
          have hpol := d.qs'.polar u wStar
          rw [hwQ] at hpol
          have hB_eq : d.qs'.B wStar u = d.qs'.Q u + 1 := by
            rw [d.qs'.B_symm]
            have h2 : (2 : F2qCarrier inp.ops) = 0 := by
              rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
            calc d.qs'.B u wStar = (d.qs'.Q u + 1 + d.qs'.B u wStar) + (d.qs'.Q u + 1) := by
                  ring_nf; rw [h2]; ring
              _ = 0 + (d.qs'.Q u + 1) := by rw [← hpol, hQ_uw]
              _ = d.qs'.Q u + 1 := zero_add _
          rw [hB_eq]
          have h2 : (2 : F2qCarrier inp.ops) = 0 := by
            rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          have hb_calc : (b.1 + (b.1⁻¹ + b.1 * d.qs'.Q u) + b.1 * (d.qs'.Q u + 1)) = b.1⁻¹ := by
            ring_nf; rw [h2]; ring
          rw [hb_calc]
        have htw_apply : sVecAt inp (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint wStar)) =
            (c * lam) • d.hypUnsplit (1 + (b.1⁻¹) ^ 2 + d.qs'.Q u, 0, wStar + u) := by
          rw [hact, hB_vn, hv2, hwQ, d.n1OutVec_vec]
          have hsum : lam • d.hypUnsplit (1, 1, wStar) +
              (lam * b.1⁻¹) • d.hypUnsplit (b.1⁻¹ + b.1 * d.qs'.Q u, b.1, b.1 • u) =
              lam • d.hypUnsplit (1 + (b.1⁻¹) ^ 2 + d.qs'.Q u, 0, wStar + u) := by
            change lam • d.hypSplit.symm (1, 1, wStar) +
                (lam * b.1⁻¹) • d.hypSplit.symm (b.1⁻¹ + b.1 * d.qs'.Q u, b.1, b.1 • u) =
                lam • d.hypSplit.symm _
            rw [mul_smul, ← smul_add, ← map_smul d.hypSplit.symm, ← map_add d.hypSplit.symm]
            congr 2; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
              rw [mul_add, ← sq, ← mul_assoc b.1⁻¹ b.1, inv_mul_cancel₀ b.2, one_mul, add_assoc]
            · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
                inv_mul_cancel₀ b.2, CharTwo.add_self_eq_zero]
            · simp only [Prod.snd_add, Prod.smul_snd, smul_smul, inv_mul_cancel₀ b.2, one_smul]
          rw [hsum, smul_smul]
        by_cases huw : u = wStar
        · rw [if_pos huw]
          have hwu0 : wStar + u = 0 := by rw [huw]; exact funext fun k => CharTwo.add_self_eq_zero _
          have h1Qu : 1 + (b.1⁻¹) ^ 2 + d.qs'.Q u = (b.1⁻¹) ^ 2 := by
            rw [huw, hwQ]; calc 1 + (b.1⁻¹) ^ 2 + 1 = (1 + 1) + (b.1⁻¹) ^ 2 := by ring
              _ = (b.1⁻¹) ^ 2 := by rw [CharTwo.add_self_eq_zero, zero_add]
          rw [hwu0, h1Qu] at htw_apply
          have he1_eq : HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint wStar) = ⟨d.ie, d.hie⟩ := by
            apply sVecAt_prop_inj hv.toValidOrth2fQuad hF
              (mul_ne_zero (mul_ne_zero hc hlam) (pow_ne_zero 2 (inv_ne_zero b.2)))
            change sVecAt inp _ = _ • d.e₁
            have he1 : d.e₁ = d.hypUnsplit (1, 0, 0) := by
              simp [HypSplitData.hypUnsplit, one_smul, zero_smul, add_zero, map_zero]
            have hsc := (d.hypUnsplit_smul ((b.1⁻¹) ^ 2) 1 0 (0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)).symm
            rw [mul_one, mul_zero, smul_zero] at hsc
            rw [htw_apply, he1, hsc, smul_smul]
          rw [he1_eq, phi0Vec_e1]
        · rw [if_neg huw, if_pos hQ_uw]
          have hwu_ne : wStar + u ≠ 0 := fun h0 => huw (by
            funext k; have hk := congrFun h0 k
            dsimp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
            calc u k = wStar k + (wStar k + u k) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
              _ = wStar k + 0 := by rw [hk]
              _ = wStar k := add_zero _)
          have hwu_Q : d.qs'.Q (wStar + u) = 0 := by rwa [add_comm]
          let s' := (d.sRepOfVec' hm3_le (wStar + u) hwu_ne hwu_Q).1
          obtain ⟨lam', hlam', hs'⟩ := (d.sRepOfVec' hm3_le (wStar + u) hwu_ne hwu_Q).2
          have hcone_pt : ∃ cc, HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint wStar) =
              d.sConePoint hm3_le cc s' := by
            let cc := lam' * (1 + (b.1⁻¹) ^ 2 + d.qs'.Q u)
            refine ⟨cc, ?_⟩
            obtain ⟨l_c, hl_c, hvc⟩ := d.sConePoint_prop hm3_le cc s'
            refine sVecAt_prop_inj hv.toValidOrth2fQuad hF
              (mul_ne_zero (mul_ne_zero hc hlam) (mul_ne_zero (inv_ne_zero hlam') (inv_ne_zero hl_c))) ?_
            have hsmul1 := d.hypUnsplit_smul lam' (1 + (b.1⁻¹) ^ 2 + d.qs'.Q u) 0 (wStar + u)
            rw [mul_zero] at hsmul1
            have hsmul2 := d.hypUnsplit_smul l_c cc 0 (d.sVecAt' s')
            rw [mul_zero] at hsmul2
            calc sVecAt inp (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint wStar))
                = (c * lam) • d.hypUnsplit (1 + (b.1⁻¹) ^ 2 + d.qs'.Q u, 0, wStar + u) := htw_apply
              _ = ((c * lam) * lam'⁻¹) • (lam' • d.hypUnsplit (1 + (b.1⁻¹) ^ 2 + d.qs'.Q u, 0, wStar + u)) := by
                    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hlam', mul_one]
              _ = ((c * lam) * lam'⁻¹) • d.hypUnsplit (cc, 0, lam' • (wStar + u)) := by rw [hsmul1]
              _ = (c * lam * lam'⁻¹ * l_c⁻¹) • (l_c • d.hypUnsplit (cc, 0, d.sVecAt' s')) := by
                    rw [hs', smul_smul, mul_assoc (c * lam * lam'⁻¹), inv_mul_cancel₀ hl_c, mul_one]
              _ = (c * lam * lam'⁻¹ * l_c⁻¹) • sVecAt inp (d.sConePoint hm3_le cc s') := by rw [hvc]
              _ = _ := by rw [mul_assoc (c * lam) lam'⁻¹ l_c⁻¹]
          obtain ⟨cc, hcc⟩ := hcone_pt
          rw [hcc, phi0Vec_cone]
      · have h0_w : wStar + wStar = 0 := funext fun _ => CharTwo.add_self_eq_zero _
        have huw : u ≠ wStar := fun h => hQ_uw (by rw [h, h0_w, o6m_Q_zero])
        rw [if_neg huw, if_neg hQ_uw]
        have hp_out : d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint wStar)) :=
          ((d.transvAct_sOut_out hm3_le wStar).1 b u).2 hQ_uw
        have hpt : HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint wStar) =
            d.sOutPoint (d.sOutEquiv ⟨_, hp_out⟩) :=
          (congrArg Subtype.val (d.sOutEquiv.symm_apply_apply ⟨_, hp_out⟩)).symm
        rw [hpt, phi0Vec_out hv hF d]
    simp_rw [hstep_out, ← Finset.mul_sum]
    have hphi_eq : ∀ u, (∑ b : {b : F2qCarrier inp.ops // b ≠ 0}, y_u (d.n1OutVec b u)) =
        (phi0Mat d *ᵥ y_u) u := fun u => (phi0Mat_mulVec_apply d y_u u).symm
    simp_rw [hphi_eq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ wStar), if_pos rfl]
    congr 1
    have hfilt : (Finset.univ.erase wStar).filter (fun u => d.qs'.Q (u + wStar) = 0) =
        (Finset.univ.filter fun u => u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0) := by
      ext u; simp [Finset.mem_erase, and_comm]
    have hsum_f : (∑ u ∈ Finset.univ.erase wStar,
        (if u = wStar then (inp.q : ℂ) ^ 2 + 1 else if d.qs'.Q (u + wStar) = 0 then 1 else 0) *
          (phi0Mat d *ᵥ y_u) u) =
        ∑ u ∈ Finset.univ.filter (fun u => u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0),
          (phi0Mat d *ᵥ y_u) u := by
      have hterm_eq : ∀ u ∈ Finset.univ.erase wStar,
          (if u = wStar then (inp.q : ℂ) ^ 2 + 1 else if d.qs'.Q (u + wStar) = 0 then 1 else 0) *
            (phi0Mat d *ᵥ y_u) u =
          if d.qs'.Q (u + wStar) = 0 then (phi0Mat d *ᵥ y_u) u else 0 := fun u hu => by
        have huw : u ≠ wStar := (Finset.mem_erase.1 hu).1
        rw [if_neg huw]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter, hfilt]
    rw [hsum_f, ← Finset.sum_coe_sort (Finset.univ.filter fun u => u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
  have hG_sum : (∑ u : {u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops //
        u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0},
      o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star u.1) = ((inp.q : ℂ) - 1) * y_star w₀' :=
    o6m_pullbackG_sum_eq hv hF d hm3 hε hp₀ hα y_star hy_star w₀'
  have hwStar_g : o6mPullbackG hv.toValidOrth2fQuad d hm3_le y_star wStar = y_star w₀' := by
    let c1 : {c : F2qCarrier inp.ops // c ≠ 0} := ⟨1, one_ne_zero⟩
    have hw_eq : (o6mAnisoEquiv hv.toValidOrth2fQuad hF d hm3_le (c1, w₀')).1 = wStar := by
      change (1 : F2qCarrier inp.ops) • d.n1VecAt' w₀' = d.n1VecAt' w₀'; exact one_smul _ _
    rw [← hw_eq]
    exact o6mPullbackG_aniso hv hF d hm3_le y_star c1 w₀'
  have hphi_wStar : (phi0Mat d *ᵥ y_u) wStar = -(inp.q : ℂ)⁻¹ * y_star w₀' := by
    rw [hphi0_u_eq, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hwStar_g]; ring
  have hphi_sum : (∑ u : {u // u ≠ wStar ∧ d.qs'.Q (u + wStar) = 0}, (phi0Mat d *ᵥ y_u) u.1) =
      -(inp.q : ℂ)⁻¹ * (((inp.q : ℂ) - 1) * y_star w₀') := by
    simp_rw [hphi0_u_eq, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hG_sum]; ring
  have hq0 : (inp.q : ℂ) ≠ 0 := by exact_mod_cast (by have := hv.hq_ge2; omega : inp.q ≠ 0)
  rw [hc₂_eq, hA, hphi_wStar, hphi_sum]
  field_simp [hq0]
  ring

end PullbackIdentity

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
