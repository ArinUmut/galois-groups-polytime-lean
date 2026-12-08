/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO4PlusKernel

/-!
# Concrete O⁺_4(2^f) Base Non-Vanishing (m₀ = 2, ε = 1) for mProjKSNMatrix

Part 2b of O⁺_4(2^f) base non-vanishing: kernel identification o4p_ker_Mproj_1SOut
and o4p_mProjKSNMatrix_nonvanishing_of.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups GaloisGroups.E2E.Primitive.OuterShared

section O4pKernelAndDet

private noncomputable def o4pIndOut {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) : Fin inp.sReps.length → ℂ :=
  fun s => if d.sOutPred s then 1 else 0

private lemma o4p_b1_mulVec_eq_zero_iff {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    (hm2 : inp.m₀ = 2) (hε : inp.ε = 1) (w : Fin inp.sReps.length → ℂ) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    mProjB1Mat (K := ℂ) (d₀ + dS) inp.sReps.length (buildB1Block inp) *ᵥ w = 0 ↔
      w ∈ LinearMap.range (o4pPSMat inp).toLin' := by
  intro d₀ dS
  let B1 := buildB1Block inp
  let VS := buildVSBlock inp
  let B₁Mat := mProjB1Mat (K := ℂ) (d₀ + dS) inp.sReps.length B1
  obtain ⟨hB1_len, hVS_len, hB1_lin, hB1_span, hVS_lin, hVS_span⟩ := hv.b1_vs_srg_spec
  have hsymm := o4p_PSMat_symm hv hm2 hε
  have hB1_mem : ∀ i : Fin (d₀ + dS), B₁Mat i ∈ LinearMap.ker (o4pPSMat inp).toLin' := fun i => by
    have hi : i.1 < B1.length := by rw [hB1_len]; exact i.2
    have hrow : B₁Mat i = fun j : Fin inp.sReps.length =>
        ((B1[i.1]'hi |>.getD j.1 0 : ℤ) : ℂ) := by
      ext j
      simp only [B₁Mat, mProjB1Mat, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, Option.getD_some]
    have hB1_sp : (toLin' (o4pPSMat inp)).ker =
        Submodule.span ℂ (Set.range fun (i : Fin B1.length) (j : Fin inp.sReps.length) =>
          ((B1[i].getD j.1 0 : ℤ) : ℂ)) := hB1_span.symm
    change B₁Mat i ∈ (toLin' (o4pPSMat inp)).ker
    rw [hB1_sp, hrow]
    exact Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩
  have hle : LinearMap.range (o4pPSMat inp).toLin' ≤ LinearMap.ker B₁Mat.toLin' := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change (B₁Mat *ᵥ (o4pPSMat inp *ᵥ x)) i = 0
    have hdot : (B₁Mat *ᵥ (o4pPSMat inp *ᵥ x)) i = (o4pPSMat inp *ᵥ B₁Mat i) ⬝ᵥ x := by
      calc (B₁Mat *ᵥ (o4pPSMat inp *ᵥ x)) i
          = B₁Mat i ⬝ᵥ (o4pPSMat inp *ᵥ x) := rfl
        _ = (B₁Mat i ᵥ* o4pPSMat inp) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
        _ = ((o4pPSMat inp)ᵀ *ᵥ B₁Mat i) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
        _ = (o4pPSMat inp *ᵥ B₁Mat i) ⬝ᵥ x := by rw [hsymm]
    have h0 : o4pPSMat inp *ᵥ B₁Mat i = 0 := LinearMap.mem_ker.1 (hB1_mem i)
    rw [hdot, h0, zero_dotProduct]
  have hB1_row_lin : LinearIndependent ℂ (fun i : Fin (d₀ + dS) => B₁Mat i) := by
    have hcomp : (fun i : Fin (d₀ + dS) => B₁Mat i) =
        (fun i : Fin B1.length => fun j : Fin inp.sReps.length => ((B1[i].getD j.1 0 : ℤ) : ℂ)) ∘
          (Fin.cast hB1_len.symm) := by
      ext i j
      have hi : i.1 < B1.length := by rw [hB1_len]; exact i.2
      simp [B₁Mat, mProjB1Mat, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi]
    rw [hcomp]
    exact hB1_lin.comp _ (Fin.cast_injective _)
  have hrank_T : Module.finrank ℂ (LinearMap.range B₁Matᵀ.toLin') = d₀ + dS := by
    have hsp : LinearMap.range B₁Matᵀ.toLin' = Submodule.span ℂ (Set.range fun i : Fin (d₀ + dS) => B₁Mat i) := by
      ext v
      simp only [LinearMap.mem_range, Matrix.toLin'_apply, Submodule.mem_span_range_iff_exists_fun]
      constructor <;> rintro ⟨c, rfl⟩ <;> exact ⟨c, by ext s; simp [Matrix.mulVec, dotProduct, mul_comm]⟩
    rw [hsp, finrank_span_eq_card hB1_row_lin, Fintype.card_fin]
  have hrank_toLin' : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ),
      M.rank = Module.finrank ℂ (LinearMap.range M.toLin') := fun {m n} M => by
    rw [Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin n)),
      Matrix.toLin_eq_toLin']
  have hrank_B1 : Module.finrank ℂ (LinearMap.range B₁Mat.toLin') = d₀ + dS := by
    rw [← hrank_toLin' B₁Mat, ← Matrix.rank_transpose B₁Mat, hrank_toLin' B₁Matᵀ, hrank_T]
  have hker_dim : Module.finrank ℂ (LinearMap.ker B₁Mat.toLin') = dS := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B₁Mat.toLin'
    have hcard : Fintype.card (Fin inp.sReps.length) = (inp.q + 1) ^ 2 := by
      rw [Fintype.card_fin, o4p_sCard_eq hv hm2 hε]
    obtain ⟨kerDim, hkerEq⟩ : ∃ k, k = Module.finrank ℂ (LinearMap.ker B₁Mat.toLin') := ⟨_, rfl⟩
    have hrn' : d₀ + dS + kerDim = (inp.q + 1) ^ 2 := by
      rw [hrank_B1, Module.finrank_pi, hcard, ← hkerEq] at hrn
      exact hrn
    have hd0 : d₀ = (inp.q - 1) ^ 2 := by
      dsimp only [d₀]; rw [hm2, hε, o4p_orthD0 inp.q (by have := hv.hq_ge2; omega)]
    have hdS : dS = 2 * inp.q := by
      dsimp only [dS]; rw [hm2, hε, o4p_orthDS inp.q hv.hq_ge2]
    have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
    have hrn'' : (inp.q - 1) ^ 2 + 2 * inp.q + kerDim = (inp.q + 1) ^ 2 := by
      rw [← hd0, ← hdS]; exact hrn'
    rw [← hkerEq, hdS]
    zify [hq1] at hrn'' ⊢
    linarith [show ((inp.q : ℤ) - 1) ^ 2 + 2 * (inp.q : ℤ) + 2 * (inp.q : ℤ) =
      ((inp.q : ℤ) + 1) ^ 2 by ring]
  have hrng_dim : Module.finrank ℂ (LinearMap.range (o4pPSMat inp).toLin') = dS := by
    have hsp : LinearMap.range (o4pPSMat inp).toLin' =
        Submodule.span ℂ (Set.range fun (i : Fin VS.length) (j : Fin inp.sReps.length) =>
          ((VS[i].getD j.1 0 : ℤ) : ℂ)) := by
      dsimp only [o4pPSMat]; exact hVS_span.symm
    rw [hsp, finrank_span_eq_card hVS_lin, Fintype.card_fin, hVS_len]
  have heq : LinearMap.range (o4pPSMat inp).toLin' = LinearMap.ker B₁Mat.toLin' :=
    Submodule.eq_of_le_of_finrank_eq hle (hrng_dim.trans hker_dim.symm)
  change w ∈ LinearMap.ker B₁Mat.toLin' ↔ _
  rw [← heq]

private noncomputable def o4p_n1_equiv {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    Fin (enumN1Vecs inp.ops inp.qMat).length ≃
      {w : Fin (enumN1Vecs inp.ops inp.qMat).length // (d.hypSplit (n1VecAt inp w)).2.1 = 0} ⊕
      ({b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)) where
  toFun w :=
    let pw := d.hypSplit (n1VecAt inp w)
    if hb : pw.2.1 = 0 then .inl ⟨w, hb⟩
    else .inr (⟨pw.2.1, hb⟩, pw.2.1⁻¹ • pw.2.2)
  invFun x := match x with
    | .inl w => w.1
    | .inr (b, u) => d.n1OutVec b u
  left_inv w := by
    dsimp only
    split_ifs with hb
    · rfl
    · apply (n1Equiv hv.toValidOrth2fQuad hF).injective
      apply Subtype.ext
      change n1VecAt inp (d.n1OutVec ⟨_, hb⟩ _) = n1VecAt inp w
      rw [d.n1OutVec_vec]
      let pw := d.hypSplit (n1VecAt inp w)
      have hpw : n1VecAt inp w = d.hypUnsplit (pw.1, pw.2.1, pw.2.2) :=
        (d.hypSplit.symm_apply_apply _).symm
      have hwQ : pw.1 * pw.2.1 + d.qs'.Q pw.2.2 = 1 := by
        rw [← d.hypUnsplit_Q, ← hpw]; exact (n1Equiv hv.toValidOrth2fQuad hF w).2
      have hu_smul : pw.2.1 • (pw.2.1⁻¹ • pw.2.2) = pw.2.2 := by
        rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
      have hfst : pw.2.1⁻¹ + pw.2.1 * d.qs'.Q (pw.2.1⁻¹ • pw.2.2) = pw.1 := by
        rw [d.qs'.Q_smul]
        have hQ2 : pw.1 * pw.2.1 = 1 + d.qs'.Q pw.2.2 := by
          have h := congrArg (· + d.qs'.Q pw.2.2) hwQ
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h
          exact h
        calc pw.2.1⁻¹ + pw.2.1 * ((pw.2.1⁻¹) ^ 2 * d.qs'.Q pw.2.2)
            = pw.2.1⁻¹ + (pw.2.1 * pw.2.1⁻¹) * pw.2.1⁻¹ * d.qs'.Q pw.2.2 := by ring
          _ = pw.2.1⁻¹ * (1 + d.qs'.Q pw.2.2) := by rw [mul_inv_cancel₀ hb]; ring
          _ = pw.2.1⁻¹ * (pw.1 * pw.2.1) := by rw [hQ2]
          _ = pw.1 := by rw [mul_comm pw.1, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
      rw [hu_smul, hfst, ← hpw]
  right_inv x := match x with
    | .inl ⟨w, hb⟩ => by simp [hb]
    | .inr (b, u) => by
      dsimp only
      have hp : d.hypSplit (n1VecAt inp (d.n1OutVec b u)) =
          (b.1⁻¹ + b.1 * d.qs'.Q u, b.1, b.1 • u) := by
        rw [d.n1OutVec_vec]
        exact d.hypSplit.apply_symm_apply _
      have hb_ne : (d.hypSplit (n1VecAt inp (d.n1OutVec b u))).2.1 ≠ 0 := by
        rw [hp]; exact b.2
      rw [dif_neg hb_ne]
      simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.ext_iff]
      rw [hp]
      simp [smul_smul, inv_mul_cancel₀ b.2]

private lemma o4p_transvAct_sOut_out {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (z : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
    (b : {b : F2qCarrier inp.ops // b ≠ 0})
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint z)) ↔
      d.qs'.Q (u + z) ≠ 0 := by
  rcases d.sOutPoint_prop z with ⟨lam, hlam, hsz⟩
  rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, hsz,
    d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one, d.n1OutVec_vec, d.qs.B_smul_left,
    d.hypUnsplit_B, d.hypUnsplit_B_e₁, d.qs'.B_smul_right, mul_one]
  have hQ_uz : d.qs'.Q (u + z) = d.qs'.Q u + d.qs'.Q z + d.qs'.B u z := d.qs'.polar u z
  have hbinv : (b.1⁻¹ + b.1 * d.qs'.Q u) * 1 * b.1 = 1 + b.1 ^ 2 * d.qs'.Q u := by
    field_simp [b.2]
  have hcalc : lam + lam * (d.qs'.Q z * b.1 + (b.1⁻¹ + b.1 * d.qs'.Q u) +
        b.1 * d.qs'.B z u) * b.1 =
      lam * b.1 ^ 2 * (d.qs'.Q u + d.qs'.Q z + d.qs'.B u z) := by
    rw [d.qs'.B_symm z u]
    calc lam + lam * (d.qs'.Q z * b.1 + (b.1⁻¹ + b.1 * d.qs'.Q u) + b.1 * d.qs'.B u z) * b.1
        = lam * (1 + b.1 * d.qs'.Q z * b.1 + (b.1⁻¹ + b.1 * d.qs'.Q u) * 1 * b.1 +
            b.1 ^ 2 * d.qs'.B u z) := by ring
      _ = lam * (1 + (1 + b.1 ^ 2 * d.qs'.Q u) + b.1 ^ 2 * d.qs'.Q z +
            b.1 ^ 2 * d.qs'.B u z) := by rw [hbinv]; ring
      _ = lam * ((1 + 1) + b.1 ^ 2 * (d.qs'.Q u + d.qs'.Q z + d.qs'.B u z)) := by ring
      _ = lam * b.1 ^ 2 * (d.qs'.Q u + d.qs'.Q z + d.qs'.B u z) := by
          rw [CharTwo.add_self_eq_zero, zero_add]; ring
  rw [hcalc, ← hQ_uz, ne_eq, mul_eq_zero, mul_eq_zero]
  simp [hlam, pow_eq_zero_iff, b.2]

private lemma o4p_mProjKSNOp_sOut_apply {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
    (z : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (mProjKSNOp (HypSplitData.ksnTransvAct inp) (o4pIndOut hv hF d) *ᵥ y) (d.sOutPoint z) =
      (∑ w : {w : Fin (enumN1Vecs inp.ops inp.qMat).length // (d.hypSplit (n1VecAt inp w)).2.1 = 0}, y w.1) +
        ∑ u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
          if d.qs'.Q (u + z) ≠ 0 then (phi0Mat d *ᵥ y) u else 0 := by
  let eN1 := o4p_n1_equiv hv hF d
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv eN1.symm _ _ fun _ => rfl, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    have hpred : d.sOutPred (HypSplitData.ksnTransvAct inp w.1 (d.sOutPoint z)) := by
      rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right]
      have hBe : d.qs.B d.e₁ (n1VecAt inp w.1) = 0 := by
        let pw := d.hypSplit (n1VecAt inp w.1)
        have hpw : n1VecAt inp w.1 = d.hypUnsplit (pw.1, pw.2.1, pw.2.2) :=
          (d.hypSplit.symm_apply_apply _).symm
        rw [hpw, d.hypUnsplit_B_e₁]; exact w.2
      rw [hBe, mul_zero, add_zero]
      exact d.sOutPoint_sOutPred z
    simp [o4pIndOut, mProjKSNOp, eN1, o4p_n1_equiv, hpred]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [phi0Mat_mulVec_apply]
    by_cases hQ : d.qs'.Q (u + z) ≠ 0
    · rw [if_pos hQ]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hpred := (o4p_transvAct_sOut_out hv hF d z b u).2 hQ
      simp [o4pIndOut, mProjKSNOp, eN1, o4p_n1_equiv, hpred]
    · rw [if_neg hQ]
      exact Finset.sum_eq_zero fun b _ => by
        have hpred : ¬ d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint z)) := by
          rw [o4p_transvAct_sOut_out hv hF d z b u]; exact hQ
        simp [o4pIndOut, mProjKSNOp, eN1, o4p_n1_equiv, hpred]

private lemma o4p_phi0_dot_M_sOut_eq_zero {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin') :
    o4pPhi0 hv hF cd ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) (o4pIndOut hv hF d) *ᵥ y) = 0 := by
  have he1 : o4pPhi0 hv hF cd ⟨d.ie, d.hie⟩ = ((inp.q : ℂ) - 1) ^ 2 := by
    have heq : cd.sEquiv4 ⟨d.ie, d.hie⟩ = .inl () := by rw [← cd.hsEquiv4_e1, cd.sEquiv4.apply_symm_apply]
    simp [o4pPhi0, heq]
  have hcone : ∀ c i, o4pPhi0 hv hF cd (cd.conePt c i) = -((inp.q : ℂ) - 1) := fun c i => by
    have heq : cd.sEquiv4 (cd.conePt c i) = .inr (.inl (c, i)) := by
      rw [← cd.hsEquiv4_cone c i, cd.sEquiv4.apply_symm_apply]
    simp [o4pPhi0, heq]
  have hout : ∀ a b, o4pPhi0 hv hF cd (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = 0 := fun a b => by
    have heq : cd.sEquiv4 (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = .inr (.inr (a, b)) := by
      rw [← cd.hsEquiv4_out a b, cd.sEquiv4.apply_symm_apply]
    simp [o4pPhi0, heq]
  rw [dotProduct, ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1]
  simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, he1, hcone, hout, zero_mul, Finset.sum_const_zero,
    add_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two, Matrix.mulVec, dotProduct, mProjKSNOp]
  let eN1 := o4p_n1_equiv hv hF d
  have he1_sum : (∑ w, o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w ⟨d.ie, d.hie⟩) * y w) =
      ∑ u, (phi0Mat d *ᵥ y) u := by
    rw [← Fintype.sum_equiv eN1.symm
      (fun x => match x with
        | .inl w => o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w.1 ⟨d.ie, d.hie⟩) * y w.1
        | .inr (b, u) => o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) ⟨d.ie, d.hie⟩) * y (d.n1OutVec b u))
      (fun w => o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w ⟨d.ie, d.hie⟩) * y w)
      (fun x => by cases x <;> rfl), Fintype.sum_sum_type]
    have hperp : (∑ w : {w // (d.hypSplit (n1VecAt inp w)).2.1 = 0},
        o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w.1 ⟨d.ie, d.hie⟩) * y w.1) = 0 :=
      Finset.sum_eq_zero fun w _ => by
        have hn : ¬ d.sOutPred (HypSplitData.ksnTransvAct inp w.1 ⟨d.ie, d.hie⟩) := by
          rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, d.qs.B_self, zero_add]
          let pw := d.hypSplit (n1VecAt inp w.1)
          have hpw : n1VecAt inp w.1 = d.hypUnsplit (pw.1, pw.2.1, pw.2.2) :=
            (d.hypSplit.symm_apply_apply _).symm
          have hBe : d.qs.B d.e₁ (n1VecAt inp w.1) = 0 := by
            rw [hpw, d.hypUnsplit_B_e₁]; exact w.2
          rw [hBe, mul_zero]; exact not_not.2 rfl
        simp [o4pIndOut, hn]
    rw [hperp, zero_add, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [phi0Mat_mulVec_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hp : d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) ⟨d.ie, d.hie⟩) := by
      rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, d.qs.B_self, zero_add,
        d.n1OutVec_vec]
      change d.qs.B d.e₁ (d.hypUnsplit _) * d.qs.B d.e₁ (d.hypUnsplit _) ≠ 0
      rw [d.hypUnsplit_B_e₁]; exact mul_ne_zero b.2 b.2
    simp [o4pIndOut, eN1, o4p_n1_equiv, hp]
  have hcone_sum : ∀ i : Fin 2, (∑ c : F2qCarrier inp.ops, -((inp.q : ℂ) - 1) *
      ∑ w, o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w (cd.conePt c i)) * y w) =
      -((inp.q : ℂ) - 1) ^ 2 * ∑ u, (phi0Mat d *ᵥ y) u := fun i => by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ w, (∑ c : F2qCarrier inp.ops, o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w (cd.conePt c i)) * y w) =
        if (d.hypSplit (n1VecAt inp w)).2.1 = 0 then 0 else ((inp.q : ℂ) - 1) * y w := fun w => by
      by_cases hb : (d.hypSplit (n1VecAt inp w)).2.1 = 0
      · rw [if_pos hb]
        exact Finset.sum_eq_zero fun c _ => by
          have hn : ¬ d.sOutPred (HypSplitData.ksnTransvAct inp w (cd.conePt c i)) := by
            rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right]
            rcases cd.hconePt_prop c i with ⟨lam, _, hvc⟩
            have hBe1 : d.qs.B d.e₁ (sVecAt inp (cd.conePt c i)) = 0 := by
              rw [hvc, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
            let pw := d.hypSplit (n1VecAt inp w)
            have hpw : n1VecAt inp w = d.hypUnsplit (pw.1, pw.2.1, pw.2.2) :=
              (d.hypSplit.symm_apply_apply _).symm
            have hBe2 : d.qs.B d.e₁ (n1VecAt inp w) = 0 := by
              rw [hpw, d.hypUnsplit_B_e₁]; exact hb
            rw [hBe1, hBe2, mul_zero, add_zero]; exact not_not.2 rfl
          simp [o4pIndOut, hn]
      · rw [if_neg hb]
        let b : {b : F2qCarrier inp.ops // b ≠ 0} := ⟨_, hb⟩
        let u := b.1⁻¹ • (d.hypSplit (n1VecAt inp w)).2.2
        have hw_eq : w = d.n1OutVec b u := by
          have h := eN1.left_inv w
          dsimp only [eN1, o4p_n1_equiv] at h
          rw [dif_neg hb] at h
          exact h.symm
        have hpred_iff : ∀ c, d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (cd.conePt c i)) ↔
            c ≠ d.qs'.B u (if i = 0 then cd.e₂ else cd.f₂) := fun c => by
          rcases cd.hconePt_prop c i with ⟨lam, hlam, hsc⟩
          rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, hsc, d.qs.B_smul_right,
            d.hypUnsplit_B_e₁, mul_zero, zero_add, d.n1OutVec_vec, d.qs.B_smul_left,
            d.hypUnsplit_B, d.hypUnsplit_B_e₁]
          conv_lhs =>
            rw [d.qs'.B_smul_right, d.qs'.B_symm (if i = 0 then cd.e₂ else cd.f₂) u]
            simp only [mul_zero, add_zero, zero_add]
          have hcalc : lam * (c * b.1 + b.1 * d.qs'.B u (if i = 0 then cd.e₂ else cd.f₂)) * b.1 =
              (lam * b.1 ^ 2) * (c + d.qs'.B u (if i = 0 then cd.e₂ else cd.f₂)) := by ring
          rw [hcalc]
          simp [hlam, b.2, o4p_add_eq_zero_iff]
        rw [hw_eq]
        have hsum_c : (∑ c : F2qCarrier inp.ops,
            o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp (d.n1OutVec b u) (cd.conePt c i))) = (inp.q : ℂ) - 1 := by
          have hcard : (Finset.univ.filter fun c : F2qCarrier inp.ops =>
              c ≠ d.qs'.B u (if i = 0 then cd.e₂ else cd.f₂)).card = inp.q - 1 := by
            rw [show (Finset.univ.filter fun c : F2qCarrier inp.ops =>
                c ≠ d.qs'.B u (if i = 0 then cd.e₂ else cd.f₂)) =
                Finset.univ.erase (d.qs'.B u (if i = 0 then cd.e₂ else cd.f₂)) from by
              ext c; simp]
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, f2qCarrier_card]
          simp_rw [o4pIndOut, hpred_iff]
          rw [Finset.sum_boole, hcard, Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
        rw [← Finset.sum_mul, hsum_c]
    simp_rw [hinner]
    have hsum_w : (∑ w, if (d.hypSplit (n1VecAt inp w)).2.1 = 0 then (0 : ℂ) else ((inp.q : ℂ) - 1) * y w) =
        ((inp.q : ℂ) - 1) * ∑ u, (phi0Mat d *ᵥ y) u := by
      rw [← Fintype.sum_equiv eN1.symm
        (fun x => match x with
          | .inl w => if (d.hypSplit (n1VecAt inp w.1)).2.1 = 0 then (0 : ℂ) else ((inp.q : ℂ) - 1) * y w.1
          | .inr (b, u) => if (d.hypSplit (n1VecAt inp (d.n1OutVec b u))).2.1 = 0 then (0 : ℂ)
            else ((inp.q : ℂ) - 1) * y (d.n1OutVec b u))
        (fun w => if (d.hypSplit (n1VecAt inp w)).2.1 = 0 then (0 : ℂ) else ((inp.q : ℂ) - 1) * y w)
        (fun x => by cases x <;> rfl), Fintype.sum_sum_type]
      have hperp0 : (∑ w : {w // (d.hypSplit (n1VecAt inp w)).2.1 = 0},
          if (d.hypSplit (n1VecAt inp w.1)).2.1 = 0 then (0 : ℂ) else ((inp.q : ℂ) - 1) * y w.1) = 0 :=
        Finset.sum_eq_zero fun w _ => if_pos w.2
      rw [hperp0, zero_add, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [phi0Mat_mulVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb_ne : (d.hypSplit (n1VecAt inp (d.n1OutVec b u))).2.1 ≠ 0 := by
        rw [d.n1OutVec_vec]
        exact (congrArg (fun p => p.2.1) (d.hypSplit.apply_symm_apply _)).symm ▸ b.2
      dsimp only
      rw [if_neg hb_ne]
    rw [hsum_w]; ring
  rw [show ((inp.q : ℂ) - 1) ^ 2 * ∑ w, o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w ⟨d.ie, d.hie⟩) * y w =
      ((inp.q : ℂ) - 1) ^ 2 * ∑ u, (phi0Mat d *ᵥ y) u from by rw [he1_sum]]
  have hsum_cone : (∑ x : F2qCarrier inp.ops, (-(↑inp.q - 1) *
      ∑ w, o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w (cd.conePt x 0)) * y w +
      -(↑inp.q - 1) * ∑ w, o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w (cd.conePt x 1)) * y w)) =
      (∑ x, -(↑inp.q - 1) * ∑ w, o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w (cd.conePt x 0)) * y w) +
      (∑ x, -(↑inp.q - 1) * ∑ w, o4pIndOut hv hF d (HypSplitData.ksnTransvAct inp w (cd.conePt x 1)) * y w) :=
    Finset.sum_add_distrib
  rw [hsum_cone, hcone_sum 0, hcone_sum 1]
  have hzero : (∑ u, (phi0Mat d *ᵥ y) u) = 0 := by
    have hv0 := o4p_phi0_eTheta_range_fourier_vanish hv hF cd hp₀ hα hy (a := 0) (Or.inl rfl)
    have hB0 : ∀ u, d.qs'.B 0 u = 0 := fun u => by
      rw [show (0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) = (0 : F2qCarrier inp.ops) • 0 from
        (zero_smul _ _).symm, d.qs'.B_smul_left, zero_mul]
    simpa [dotProduct, chiV', hB0, charTwoSign_zero] using hv0
  rw [hzero]; ring

private lemma o4p_wTheta_mat_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    (α : ℂ) (a : Fin (orthD0 inp.m₀ inp.q inp.ε).toNat)
    (u : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
    let p₀ := smallestOddPrimeDiv (inp.q + 1)
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    ∀ (ha : a.1 < Wθ.length),
      mProjKSNWθMat (cycPsi p₀).length d₀ (enumN1Vecs inp.ops inp.qMat).length Wθ α a u =
        polyEvalC (((Wθ[a.1]'ha).getD u.1 []).map fun z : ℤ => (z : ℚ)) α := by
  intro Wθ p₀ d₀ ha
  have hW_len : ∀ row ∈ Wθ, ∀ p ∈ row, p.length ≤ (cycPsi p₀).length := by
    intro row hrow p hp
    have hE := buildEThetaInt_eq_some hv.toValidOrth2fQuad
    rcases Option.isSome_iff_exists.1 (buildEThetaInt_isSome hv.toValidOrth2fQuad) with ⟨E, hE_eq⟩
    have hW_eq : Wθ = (selectIndepRowDataCyc (cycPsi p₀ ++ [1]) E.length E).map
        (List.map (padPoly (p₀ - 1))) := by
      have h1 : buildWThetaBlock inp = some ((selectIndepRowDataCyc (cycPsi p₀ ++ [1]) E.length E).map
          (List.map (padPoly (p₀ - 1)))) := by
        unfold buildWThetaBlock; rw [hE_eq]
      exact Option.some.inj ((Option.some_get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)).trans h1)
    rw [hW_eq, List.mem_map] at hrow
    obtain ⟨r₀, _, rfl⟩ := hrow
    rw [List.mem_map] at hp
    obtain ⟨p₀', _, rfl⟩ := hp
    simp [padPoly, cycPsi]
  have hlen : ((Wθ[a.1]'ha).getD u.1 []).length ≤ (cycPsi p₀).length := by
    by_cases hu : u.1 < (Wθ[a.1]'ha).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
      exact hW_len _ (List.getElem_mem ha) _ (List.getElem_mem hu)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none, List.length_nil]
      exact Nat.zero_le _
  have hget : Wθ.getD a.1 [] = Wθ[a.1]'ha := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
  dsimp only [mProjKSNWθMat]
  simp_rw [hget]
  exact polyEvalC_eq_sum_fin ((Wθ[a.1]'ha).getD u.1 []) (cycPsi p₀).length hlen α

private lemma o4p_M_mulVec {d₀ dS S N₁ : ℕ} (f : Fin N₁ → Fin S → Fin S)
    (B₁Mat : Matrix (Fin (d₀ + dS)) (Fin S) ℂ) (WθMat : Matrix (Fin d₀) (Fin N₁) ℂ)
    (VSMat : Matrix (Fin dS) (Fin S) ℂ) (v_x : Fin S → ℂ) (x : Fin (d₀ + dS) → ℂ) :
    mProjKSNMatrix f B₁Mat WθMat VSMat v_x *ᵥ x =
      B₁Mat *ᵥ (mProjKSNOp f v_x *ᵥ (WθMatᵀ *ᵥ fun i => x (finSumFinEquiv (.inl i))) +
        Matrix.diagonal v_x *ᵥ (VSMatᵀ *ᵥ fun j => x (finSumFinEquiv (.inr j)))) := by
  ext r
  simp only [mProjKSNMatrix, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Fintype.sum_equiv finSumFinEquiv
    (fun k => (B₁Mat * mProjKSNOp f v_x * WθMatᵀ).fromCols
        (B₁Mat * Matrix.diagonal v_x * VSMatᵀ) r k * x (finSumFinEquiv k))
    (fun i => (B₁Mat * mProjKSNOp f v_x * WθMatᵀ).fromCols
        (B₁Mat * Matrix.diagonal v_x * VSMatᵀ) r (finSumFinEquiv.symm i) * x i)
    (fun k => by simp), Fintype.sum_sum_type]
  simp_rw [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.mul_apply,
    Matrix.transpose_apply, Pi.add_apply]
  conv_rhs => simp only [mul_add]
  conv_rhs => rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp_rw [Finset.sum_mul]
    conv_rhs =>
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a₁ _ => by ring
  · simp only [Finset.sum_mul, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hL : ∀ a₂, (∑ j₁, if j₁ = s then B₁Mat r j₁ * v_x j₁ * VSMat a₂ s * x (finSumFinEquiv (.inr a₂)) else 0) =
        B₁Mat r s * v_x s * VSMat a₂ s * x (finSumFinEquiv (.inr a₂)) := fun a₂ => by
      rw [Finset.sum_eq_single s (fun j _ hj => if_neg hj) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    simp_rw [hL]
    have hR : (diagonal v_x *ᵥ VSMatᵀ *ᵥ fun j => x (finSumFinEquiv (.inr j))) s =
        ∑ a₂, v_x s * (VSMat a₂ s * x (finSumFinEquiv (.inr a₂))) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul]
      rw [Finset.sum_eq_single s (fun t _ ht => by simp [ht.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [Finset.mul_sum]
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => by ring

private lemma o4p_mProjKSNOp_add_smul {S N₁ : ℕ} (f : Fin N₁ → Fin S → Fin S)
    (c : ℂ) (v₀ v₁ : Fin S → ℂ) :
    mProjKSNOp f (fun s => c * v₀ s + v₁ s) = c • mProjKSNOp f v₀ + mProjKSNOp f v₁ := by
  ext s w
  simp only [mProjKSNOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma o4p_M_add_smul {d₀ dS S N₁ : ℕ} (f : Fin N₁ → Fin S → Fin S)
    (B₁Mat : Matrix (Fin (d₀ + dS)) (Fin S) ℂ) (WθMat : Matrix (Fin d₀) (Fin N₁) ℂ)
    (VSMat : Matrix (Fin dS) (Fin S) ℂ) (c : ℂ) (v₀ v₁ : Fin S → ℂ) :
    mProjKSNMatrix f B₁Mat WθMat VSMat (fun s => c * v₀ s + v₁ s) =
      c • mProjKSNMatrix f B₁Mat WθMat VSMat v₀ + mProjKSNMatrix f B₁Mat WθMat VSMat v₁ := by
  have hdiag : Matrix.diagonal (fun s => c * v₀ s + v₁ s) =
      c • Matrix.diagonal v₀ + Matrix.diagonal v₁ := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    split_ifs <;> ring
  simp only [mProjKSNMatrix, o4p_mProjKSNOp_add_smul, hdiag, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  ext r k
  obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
  rcases k' with i | j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr]

private lemma o4p_adj_cone {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) (i₀ : Fin 2) (c₀ a b : F2qCarrier inp.ops) :
    adjSMat inp (cd.conePt c₀ i₀) (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
      if (i₀ = 0 ∧ b = c₀) ∨ (i₀ = 1 ∧ a = c₀) then 1 else 0 := by
  rw [o4p_adj_iff hv hF d]
  rcases cd.hconePt_prop c₀ i₀ with ⟨lam, hlam, hvc⟩
  rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hvo⟩
  have hne : cd.conePt c₀ i₀ ≠ d.sOutPoint (a • cd.e₂ + b • cd.f₂) := fun h =>
    cd.hconePt_not_out c₀ i₀ (h ▸ d.sOutPoint_sOutPred _)
  have hB : d.qs.B (sVecAt inp (cd.conePt c₀ i₀))
      (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) = 0 ↔
      (i₀ = 0 ∧ b = c₀) ∨ (i₀ = 1 ∧ a = c₀) := by
    rw [d.qs.B_symm, hvo, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B,
      mul_eq_zero, mul_eq_zero]
    simp only [hμ, hlam, false_or]
    have h1 : d.qs'.Q (a • cd.e₂ + b • cd.f₂) * 0 + c₀ * 1 +
        d.qs'.B (a • cd.e₂ + b • cd.f₂) (if i₀ = 0 then cd.e₂ else cd.f₂) = c₀ + (if i₀ = 0 then b else a) := by
      fin_cases i₀
      · dsimp only; rw [if_pos (by decide), if_pos (by decide)]
        have hB := cd.heV2_B a b 1 0; simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one] at hB
        rw [hB, mul_zero, zero_add, mul_one, zero_add]
      · dsimp only; rw [if_neg (by decide), if_neg (by decide)]
        have hB := cd.heV2_B a b 0 1; simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, add_zero] at hB
        rw [hB, mul_zero, mul_one, zero_add]
    rw [h1]; fin_cases i₀ <;> simp [o4p_add_eq_zero_iff, eq_comm]
  split_ifs with h1 h2 h2 <;> [rfl; exact absurd (hB.1 h1.2) h2; exact absurd ⟨hne, hB.2 h2⟩ h1; rfl]

private lemma o4p_adj_out {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) (a₀ b₀ a b : F2qCarrier inp.ops) :
    adjSMat inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)) (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
      if (a ≠ a₀ ∧ b = b₀) ∨ (b ≠ b₀ ∧ a = a₀) then 1 else 0 := by
  rw [o4p_adj_iff hv hF d]
  rcases d.sOutPoint_prop (a₀ • cd.e₂ + b₀ • cd.f₂) with ⟨μ₀, hμ₀, hv₀⟩
  rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hv₁⟩
  have hne_iff : d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂) ≠ d.sOutPoint (a • cd.e₂ + b • cd.f₂) ↔
      a ≠ a₀ ∨ b ≠ b₀ := by
    rw [← cd.hsEquiv4_out a₀ b₀, ← cd.hsEquiv4_out a b, ne_eq,
      cd.sEquiv4.symm.injective.eq_iff, Sum.inr.injEq, Sum.inr.injEq, Prod.mk.injEq, not_and_or]
    exact or_congr ne_comm ne_comm
  have hB_iff : d.qs.B (sVecAt inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)))
      (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) = 0 ↔ a = a₀ ∨ b = b₀ := by
    rw [hv₀, hv₁, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero, mul_eq_zero]
    simp only [hμ₀, hμ, false_or]
    rw [cd.heV2_Q, cd.heV2_Q, cd.heV2_B]
    have heq : a₀ * b₀ * 1 + a * b * 1 + (a₀ * b + b₀ * a) = (a + a₀) * (b + b₀) := by ring
    rw [heq, mul_eq_zero, o4p_add_eq_zero_iff, o4p_add_eq_zero_iff]
  split_ifs with h1 h2 h2
  · rfl
  · rcases (hne_iff.1 h1.1) with ha | hb
    · rcases hB_iff.1 h1.2 with rfl | rfl
      · exact absurd rfl ha
      · exact absurd (Or.inl ⟨ha, rfl⟩) h2
    · rcases hB_iff.1 h1.2 with rfl | rfl
      · exact absurd (Or.inr ⟨hb, rfl⟩) h2
      · exact absurd rfl hb
  · rcases h2 with ⟨ha', rfl⟩ | ⟨hb', rfl⟩
    · exact absurd ⟨hne_iff.2 (Or.inl ha'), hB_iff.2 (Or.inr rfl)⟩ h1
    · exact absurd ⟨hne_iff.2 (Or.inr hb'), hB_iff.2 (Or.inl rfl)⟩ h1
  · rfl

private lemma o4p_adj_out_cone {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) (a b c : F2qCarrier inp.ops) (i : Fin 2) :
    adjSMat inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) (cd.conePt c i) =
      if (i = 0 ∧ c = b) ∨ (i = 1 ∧ c = a) then 1 else 0 := by
  rw [o4p_adj_iff hv hF d]
  rcases cd.hconePt_prop c i with ⟨lam, hlam, hvc⟩
  rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hvo⟩
  have hne : d.sOutPoint (a • cd.e₂ + b • cd.f₂) ≠ cd.conePt c i := fun h =>
    cd.hconePt_not_out c i (h ▸ d.sOutPoint_sOutPred _)
  have hB : d.qs.B (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂)))
      (sVecAt inp (cd.conePt c i)) = 0 ↔ (i = 0 ∧ c = b) ∨ (i = 1 ∧ c = a) := by
    rw [hvo, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero, mul_eq_zero]
    simp only [hμ, hlam, false_or]
    have h1 : d.qs'.Q (a • cd.e₂ + b • cd.f₂) * 0 + c * 1 +
        d.qs'.B (a • cd.e₂ + b • cd.f₂) (if i = 0 then cd.e₂ else cd.f₂) = c + (if i = 0 then b else a) := by
      fin_cases i
      · dsimp only; rw [if_pos (by decide), if_pos (by decide)]
        have hB := cd.heV2_B a b 1 0; simp only [one_smul, zero_smul, add_zero, zero_add, mul_zero, mul_one] at hB
        rw [hB, mul_zero, zero_add, mul_one]
      · dsimp only; rw [if_neg (by decide), if_neg (by decide)]
        have hB := cd.heV2_B a b 0 1; simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, add_zero] at hB
        rw [hB, mul_zero, zero_add, mul_one]
    rw [h1]; fin_cases i <;> simp [o4p_add_eq_zero_iff]
  split_ifs with h1 h2 h2 <;> [rfl; exact absurd (hB.1 h1.2) h2; exact absurd ⟨hne, hB.2 h2⟩ h1; rfl]

private lemma o4p_ker_Mproj_1SOut {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let B1 := buildB1Block inp
    let VS := buildVSBlock inp
    let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
    let B₁Mat := mProjB1Mat (K := ℂ) (d₀ + dS) inp.sReps.length B1
    let WθMat := mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
      d₀ (enumN1Vecs inp.ops inp.qMat).length Wθ α
    let VSMat := mProjVSMat (K := ℂ) dS inp.sReps.length VS
    let M₀ := mProjKSNMatrix (HypSplitData.ksnTransvAct inp) B₁Mat WθMat VSMat (o4pIndOut hv hF d)
    (∀ x : Fin (d₀ + dS) → ℂ, M₀ *ᵥ x = 0 →
      (∀ i, x (finSumFinEquiv (.inl i)) = 0) ∧
      ∃ c : ℂ, VSMatᵀ *ᵥ (fun j => x (finSumFinEquiv (.inr j))) = c • o4pG0 hv hF cd) ∧
    (∃ g₀ : Fin dS → ℂ, g₀ ≠ 0 ∧ VSMatᵀ *ᵥ g₀ = o4pG0 hv hF cd ∧
      M₀ *ᵥ (fun k => (finSumFinEquiv.symm k).elim (fun _ => 0) g₀) = 0) := by
  intro d₀ dS B1 VS Wθ B₁Mat WθMat VSMat M₀
  obtain ⟨hB1_len, hVS_len, _, _, hVS_lin, hVS_span⟩ := hv.b1_vs_srg_spec
  obtain ⟨hW_len, _, hW_lin, hW_span⟩ := buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα
  have hW_row_eq : ∀ i : Fin d₀, WθMat i = fun u =>
      polyEvalC ((Wθ[i.1]'(hW_len.symm ▸ i.2) |>.getD u.1 []).map fun z : ℤ => (z : ℚ)) α := fun i =>
    funext fun u => o4p_wTheta_mat_eq hv α i u (hW_len.symm ▸ i.2)
  have hW_row_mem : ∀ i : Fin d₀, WθMat i ∈ LinearMap.range (eThetaCMat inp α).toLin' := fun i => by
    rw [hW_row_eq i, ← hW_span]
    exact Submodule.subset_span ⟨⟨i.1, hW_len.symm ▸ i.2⟩, rfl⟩
  have hW_row_lin : LinearIndependent ℂ (fun i : Fin d₀ => WθMat i) := by
    have hcomp : (fun i : Fin d₀ => WθMat i) = (fun i : Fin Wθ.length => fun u =>
        polyEvalC ((Wθ[i].getD u.1 []).map fun z : ℤ => (z : ℚ)) α) ∘ (Fin.cast hW_len.symm) := by
      ext i u; rw [hW_row_eq i]; rfl
    rw [hcomp]; exact hW_lin.comp _ (Fin.cast_injective _)
  have hVS_row_eq : ∀ j : Fin dS, VSMat j = fun s =>
      ((VS[j.1]'(by rw [hVS_len]; exact j.2) |>.getD s.1 0 : ℤ) : ℂ) := fun j => by
    ext s
    have hj : j.1 < VS.length := by rw [hVS_len]; exact j.2
    simp [VSMat, mProjVSMat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hVS_row_mem : ∀ j : Fin dS, VSMat j ∈ LinearMap.range (o4pPSMat inp).toLin' := fun j => by
    have hj : j.1 < VS.length := by rw [hVS_len]; exact j.2
    rw [hVS_row_eq j]; dsimp only [o4pPSMat]; rw [← hVS_span]
    exact Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩
  have hM_mulVec : ∀ (x : Fin (d₀ + dS) → ℂ) (v_x : Fin inp.sReps.length → ℂ),
      (∀ s, v_x s = if d.sOutPred s then 1 else 0) →
      mProjKSNMatrix (HypSplitData.ksnTransvAct inp) B₁Mat WθMat VSMat v_x *ᵥ x =
        B₁Mat *ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) v_x *ᵥ (WθMatᵀ *ᵥ fun i => x (finSumFinEquiv (.inl i))) +
          Matrix.diagonal v_x *ᵥ (VSMatᵀ *ᵥ fun j => x (finSumFinEquiv (.inr j)))) :=
    fun x v_x _ => o4p_M_mulVec (HypSplitData.ksnTransvAct inp) B₁Mat WθMat VSMat v_x x
  constructor
  · intro x hx
    let xL : Fin d₀ → ℂ := fun i => x (finSumFinEquiv (.inl i))
    let xR : Fin dS → ℂ := fun j => x (finSumFinEquiv (.inr j))
    let y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ := WθMatᵀ *ᵥ xL
    let z : Fin inp.sReps.length → ℂ := VSMatᵀ *ᵥ xR
    have hy_mem : y ∈ LinearMap.range (eThetaCMat inp α).toLin' := by
      have hy_eq : y = ∑ i : Fin d₀, xL i • WθMat i := by
        ext w; simp [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      rw [hy_eq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hW_row_mem i)
    have hz_mem : z ∈ LinearMap.range (o4pPSMat inp).toLin' := by
      have hz_eq : z = ∑ j : Fin dS, xR j • VSMat j := by
        ext s; simp [z, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      rw [hz_eq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hVS_row_mem j)
    let v : Fin inp.sReps.length → ℂ :=
      mProjKSNOp (HypSplitData.ksnTransvAct inp) (o4pIndOut hv hF d) *ᵥ y + Matrix.diagonal (o4pIndOut hv hF d) *ᵥ z
    have hv_b1 : B₁Mat *ᵥ v = 0 := by
      have hm := hM_mulVec x (o4pIndOut hv hF d) (fun _ => rfl)
      change M₀ *ᵥ x = B₁Mat *ᵥ v at hm
      rw [← hm, hx]
    have hv_mem : v ∈ LinearMap.range (o4pPSMat inp).toLin' :=
      (o4p_b1_mulVec_eq_zero_iff hv hm2 hε v).1 hv_b1
    have hsq_surj : Function.Surjective (fun r : F2qCarrier inp.ops => r * r) := by
      have hinj : Function.Injective (fun r : F2qCarrier inp.ops => r * r) := fun r₁ r₂ h => by
        dsimp only at h
        have h0 : (r₁ + r₂) * (r₁ + r₂) = 0 := by
          calc (r₁ + r₂) * (r₁ + r₂) = r₁ * r₁ + r₂ * r₂ + (r₁ * r₂ + r₁ * r₂) := by ring
            _ = r₁ * r₁ + r₂ * r₂ := by rw [CharTwo.add_self_eq_zero, add_zero]
            _ = 0 := by rw [h, CharTwo.add_self_eq_zero]
        rcases mul_eq_zero.1 h0 with h1 | h1 <;> exact o4p_add_eq_zero_iff.1 h1
      exact Finite.injective_iff_bijective.1 hinj |>.2
    have hfour : ∀ u₀ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        chiV' d u₀ ⬝ᵥ (phi0Mat d *ᵥ y) = 0 := fun u₀ => by
      by_cases hQ0 : u₀ = 0 ∨ d.qs'.Q u₀ = 0
      · exact o4p_phi0_eTheta_range_fourier_vanish hv hF cd hp₀ hα hy_mem hQ0
      · push Not at hQ0
        obtain ⟨r, hr_sq⟩ := hsq_surj (d.qs'.Q u₀)
        dsimp only at hr_sq
        have hr_ne : r ≠ 0 := fun hr0 => hQ0.2 (by rw [← hr_sq, hr0, zero_mul])
        let w' : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops := r⁻¹ • u₀
        have hw'_Q : d.qs'.Q w' = 1 := by
          rw [d.qs'.Q_smul, inv_pow, sq, ← hr_sq]
          field_simp [hr_ne]
        let f : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ :=
          fun zz => (mProjKSNOp (HypSplitData.ksnTransvAct inp) (o4pIndOut hv hF d) *ᵥ y) (d.sOutPoint zz)
        have hslice : ∀ a : F2qCarrier inp.ops,
            (v ⟨d.ie, d.hie⟩ - z ⟨d.ie, d.hie⟩) +
              ∑ zz with d.qs'.B zz w' = a, f zz = 0 := fun a => by
          have hw_Q1 : d.qs.Q (d.hypUnsplit (a, 0, w')) = 1 := by
            rw [d.hypUnsplit_Q, mul_zero, zero_add]; exact hw'_Q
          let wIdx := (n1Equiv hv.toValidOrth2fQuad hF).symm ⟨d.hypUnsplit (a, 0, w'), hw_Q1⟩
          have hw_vec : n1VecAt inp wIdx = d.hypUnsplit (a, 0, w') :=
            congrArg Subtype.val ((n1Equiv hv.toValidOrth2fQuad hF).apply_symm_apply _)
          let col : Fin inp.sReps.length → ℂ :=
            fun s => if d.qs.B (sVecAt inp s) (n1VecAt inp wIdx) = 0 then 1 else 0
          have hcol_ker : col ∈ LinearMap.ker (o4pPSMat inp).toLin' :=
            o4p_M0_col_mem_ker_PS hv hF cd wIdx
          have hcol_dot : ∀ u ∈ LinearMap.range (o4pPSMat inp).toLin', col ⬝ᵥ u = 0 := by
            rintro _ ⟨q₀, rfl⟩
            change col ⬝ᵥ (o4pPSMat inp *ᵥ q₀) = 0
            have hker : o4pPSMat inp *ᵥ col = 0 := LinearMap.mem_ker.1 hcol_ker
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, o4p_PSMat_symm hv hm2 hε,
              hker, zero_dotProduct]
          have hcv := hcol_dot v hv_mem
          have hcz := hcol_dot z hz_mem
          have hcol_e1 : col ⟨d.ie, d.hie⟩ = 1 := by
            simp [col, hw_vec, d.hypUnsplit_B_e₁]
          have hcol_cone : ∀ c i, col (cd.conePt c i) = 0 := fun c i => by
            rcases cd.hconePt_prop c i with ⟨lam, hlam, hvc⟩
            have hB : d.qs.B (sVecAt inp (cd.conePt c i)) (n1VecAt inp wIdx) =
                lam * d.qs'.B (if i = 0 then cd.e₂ else cd.f₂) w' := by
              rw [hvc, hw_vec, d.qs.B_smul_left, d.hypUnsplit_B]; ring
            have hB_nz : d.qs'.B (if i = 0 then cd.e₂ else cd.f₂) w' ≠ 0 := fun hB0 => by
              obtain ⟨⟨wa, wb⟩, hwa⟩ := cd.eV2.symm.surjective w'
              have hw'_eq : w' = wa • cd.e₂ + wb • cd.f₂ := by rw [← hwa, cd.heV2_symm]
              have hmul : wa * wb = 1 := by rw [hw'_eq, cd.heV2_Q] at hw'_Q; exact hw'_Q
              rw [hw'_eq] at hB0
              fin_cases i
              · dsimp only at hB0
                have h1 := cd.heV2_B 1 0 wa wb
                simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul] at h1
                rw [if_pos (by decide)] at hB0
                rw [h1] at hB0; rw [hB0, mul_zero] at hmul; exact one_ne_zero hmul.symm
              · dsimp only at hB0
                have h1 := cd.heV2_B 0 1 wa wb
                simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul] at h1
                rw [if_neg (by decide)] at hB0
                rw [h1] at hB0; rw [hB0, zero_mul] at hmul; exact one_ne_zero hmul.symm
            simp [col, hB, mul_eq_zero, hlam, hB_nz]
          have hcol_out : ∀ a' b' : F2qCarrier inp.ops,
              col (d.sOutPoint (a' • cd.e₂ + b' • cd.f₂)) =
              if d.qs'.B (a' • cd.e₂ + b' • cd.f₂) w' = a then 1 else 0 := fun a' b' => by
            rcases d.sOutPoint_prop (a' • cd.e₂ + b' • cd.f₂) with ⟨μ, hμ, hvo⟩
            have hB : d.qs.B (sVecAt inp (d.sOutPoint (a' • cd.e₂ + b' • cd.f₂))) (n1VecAt inp wIdx) =
                μ * (a + d.qs'.B (a' • cd.e₂ + b' • cd.f₂) w') := by
              rw [hvo, hw_vec, d.qs.B_smul_left, d.hypUnsplit_B]; ring
            simp only [col, hB, mul_eq_zero, hμ, false_or, add_comm a, o4p_add_eq_zero_iff]
          have hdot_exp : ∀ u : Fin inp.sReps.length → ℂ, col ⬝ᵥ u =
              u ⟨d.ie, d.hie⟩ + ∑ zz, if d.qs'.B zz w' = a then u (d.sOutPoint zz) else 0 := fun u => by
            rw [dotProduct, ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl,
              Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1]
            simp only [cd.hsEquiv4_cone, cd.hsEquiv4_out, hcol_e1, one_mul, hcol_cone, zero_mul,
              Finset.sum_const_zero, zero_add]
            congr 1
            exact Fintype.sum_equiv cd.eV2.symm.toEquiv
              (fun p => col (d.sOutPoint (p.1 • cd.e₂ + p.2 • cd.f₂)) *
                u (d.sOutPoint (p.1 • cd.e₂ + p.2 • cd.f₂)))
              (fun zz => if d.qs'.B zz w' = a then u (d.sOutPoint zz) else 0)
              fun ⟨a', b'⟩ => by
                change col (d.sOutPoint (a' • cd.e₂ + b' • cd.f₂)) *
                    u (d.sOutPoint (a' • cd.e₂ + b' • cd.f₂)) =
                  if d.qs'.B (cd.eV2.symm (a', b')) w' = a then
                    u (d.sOutPoint (cd.eV2.symm (a', b'))) else 0
                rw [cd.heV2_symm, hcol_out]
                by_cases h : d.qs'.B (a' • cd.e₂ + b' • cd.f₂) w' = a <;> simp [h]
          rw [hdot_exp v] at hcv
          rw [hdot_exp z] at hcz
          have hsub := congrArg₂ (· - ·) hcv hcz
          rw [sub_zero] at hsub
          rw [Finset.sum_filter]
          have hv_out : ∀ zz, v (d.sOutPoint zz) - z (d.sOutPoint zz) = f zz := fun zz => by
            dsimp only [v, f]; rw [Pi.add_apply, Matrix.mulVec_diagonal]
            simp [o4pIndOut, d.sOutPoint_sOutPred]
          calc (v ⟨d.ie, d.hie⟩ - z ⟨d.ie, d.hie⟩) + ∑ zz, (if d.qs'.B zz w' = a then f zz else 0)
              = (v ⟨d.ie, d.hie⟩ - z ⟨d.ie, d.hie⟩) +
                  ∑ zz, ((if d.qs'.B zz w' = a then v (d.sOutPoint zz) else 0) -
                    (if d.qs'.B zz w' = a then z (d.sOutPoint zz) else 0)) := by
                  congr 1; refine Finset.sum_congr rfl fun zz _ => ?_
                  by_cases h : d.qs'.B zz w' = a <;> simp [h, hv_out zz]
            _ = _ := by rw [Finset.sum_sub_distrib]; linear_combination hsub
        have hchi_f : chiV' d u₀ ⬝ᵥ f = 0 := by
          have hpart : chiV' d u₀ ⬝ᵥ f = ∑ a : F2qCarrier inp.ops,
              ((charTwoSign (asTrace (F2qCarrier inp.ops)) (r * a) : ℤ) : ℂ) *
                ∑ zz with d.qs'.B zz w' = a, f zz := by
            rw [dotProduct, ← Finset.sum_fiberwise Finset.univ (fun zz => d.qs'.B zz w')]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun zz hzz => ?_
            have ha_eq : d.qs'.B zz w' = a := (Finset.mem_filter.1 hzz).2
            have hu_eq : d.qs'.B u₀ zz = r * a := by
              rw [show u₀ = r • w' from by simp [w', smul_smul, mul_inv_cancel₀ hr_ne],
                d.qs'.B_smul_left, d.qs'.B_symm w' zz, ha_eq]
            simp [chiV', hu_eq]
          rw [hpart]
          have hstep : ∀ a : F2qCarrier inp.ops,
              (∑ zz with d.qs'.B zz w' = a, f zz) = -(v ⟨d.ie, d.hie⟩ - z ⟨d.ie, d.hie⟩) := fun a =>
            eq_neg_of_add_eq_zero_right (hslice a)
          simp_rw [hstep, ← Finset.sum_mul]
          have hsum_char : (∑ a : F2qCarrier inp.ops,
              ((charTwoSign (asTrace (F2qCarrier inp.ops)) (r * a) : ℤ) : ℂ)) = 0 := by
            let fBij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
              { toFun := fun a => r * a, invFun := fun b => r⁻¹ * b
                left_inv := fun a => by simp [← mul_assoc, inv_mul_cancel₀ hr_ne]
                right_inv := fun b => by simp [← mul_assoc, mul_inv_cancel₀ hr_ne] }
            rw [Fintype.sum_equiv fBij (fun a => ((charTwoSign (asTrace (F2qCarrier inp.ops)) (r * a) : ℤ) : ℂ))
              (fun b => ((charTwoSign (asTrace (F2qCarrier inp.ops)) b : ℤ) : ℂ))
              fun _ => rfl]
            exact_mod_cast sum_charTwoSign_eq_zero (asTrace (F2qCarrier inp.ops))
              (asTrace_surjective (F := F2qCarrier inp.ops))
          rw [hsum_char, zero_mul]
        have hf_eq : ∀ zz, f zz =
            (∑ w : {w // (d.hypSplit (n1VecAt inp w)).2.1 = 0}, y w.1) +
            (∑ u, (phi0Mat d *ᵥ y) u) - ∑ u, if d.qs'.Q (u + zz) = 0 then (phi0Mat d *ᵥ y) u else 0 :=
          fun zz => by
            dsimp only [f]; rw [o4p_mProjKSNOp_sOut_apply hv hF d y zz]
            have hsp : (∑ u, if d.qs'.Q (u + zz) ≠ 0 then (phi0Mat d *ᵥ y) u else 0) +
                (∑ u, if d.qs'.Q (u + zz) = 0 then (phi0Mat d *ᵥ y) u else 0) =
                ∑ u, (phi0Mat d *ᵥ y) u := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => by by_cases h : d.qs'.Q (u + zz) = 0 <;> simp [h]
            linear_combination hsp
        have hdot_eq : chiV' d u₀ ⬝ᵥ f =
            -(cQ0Eig d u₀ * (chiV' d u₀ ⬝ᵥ (phi0Mat d *ᵥ y))) := by
          have hconst : chiV' d u₀ ⬝ᵥ (fun _ =>
              (∑ w : {w // (d.hypSplit (n1VecAt inp w)).2.1 = 0}, y w.1) +
              ∑ u, (phi0Mat d *ᵥ y) u) = 0 := by
            rw [dotProduct, ← Finset.sum_mul, o4p_chiV'_sum_eq_zero hv hF d hQ0.1, zero_mul]
          have hsub : (∑ zz, chiV' d u₀ zz * f zz) =
              - ∑ zz, chiV' d u₀ zz * ∑ u, if d.qs'.Q (u + zz) = 0 then (phi0Mat d *ᵥ y) u else 0 := by
            simp_rw [hf_eq, mul_sub, Finset.sum_sub_distrib]
            change chiV' d u₀ ⬝ᵥ _ - _ = _
            rw [hconst, zero_sub]
          have hcomm : (∑ zz, chiV' d u₀ zz *
              ∑ u, if d.qs'.Q (u + zz) = 0 then (phi0Mat d *ᵥ y) u else 0) =
              cQ0Eig d u₀ * (chiV' d u₀ ⬝ᵥ (phi0Mat d *ᵥ y)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            have heig : ∀ u, (cQ0Mat d *ᵥ chiV' d u₀) u = cQ0Eig d u₀ * chiV' d u₀ u := fun u => by
              rw [o4p_cQ0Mat_mulVec_chiV' hv hF cd u₀, Pi.smul_apply, smul_eq_mul]
            calc (∑ u, ∑ zz, chiV' d u₀ zz * if d.qs'.Q (u + zz) = 0 then (phi0Mat d *ᵥ y) u else 0)
                = ∑ u, (phi0Mat d *ᵥ y) u * (cQ0Mat d *ᵥ chiV' d u₀) u := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    conv_rhs => rhs; rw [Matrix.mulVec, dotProduct]
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun zz _ => ?_
                    by_cases hq : d.qs'.Q (u + zz) = 0 <;> simp [cQ0Mat, hq, mul_comm, mul_left_comm]
              _ = cQ0Eig d u₀ * (chiV' d u₀ ⬝ᵥ (phi0Mat d *ᵥ y)) := by
                    rw [dotProduct, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun u _ => ?_
                    rw [heig u]; ring
          change (∑ zz, chiV' d u₀ zz * f zz) = _ at hsub
          exact hsub.trans (congrArg Neg.neg hcomm)
        have hcQ_eq : cQ0Eig d u₀ = -1 := by
          have h0 := o4p_cQ0Mat_mulVec_chiV' hv hF cd u₀
          have hev := congrFun h0 0
          have hB0 : d.qs'.B u₀ 0 = 0 := by
            rw [show (0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) = (0 : F2qCarrier inp.ops) • 0 from
              (zero_smul _ _).symm, d.qs'.B_smul_right, zero_mul]
          rw [Pi.smul_apply, smul_eq_mul, show chiV' d u₀ 0 = 1 by
            simp [chiV', hB0, charTwoSign_zero], mul_one] at hev
          have h1 : (cQ0Mat d *ᵥ chiV' d u₀) 0 = cQ0Eig d u₀ := hev
          obtain ⟨⟨ua, ub⟩, hua⟩ := cd.eV2.symm.surjective u₀
          have hua_eq : u₀ = ua • cd.e₂ + ub • cd.f₂ := by rw [← hua, cd.heV2_symm]
          have hmul : ua * ub ≠ 0 := by rw [← cd.heV2_Q, ← hua_eq]; exact hQ0.2
          have hua_ne : ua ≠ 0 := left_ne_zero_of_mul hmul
          have hub_ne : ub ≠ 0 := right_ne_zero_of_mul hmul
          rw [Matrix.mulVec, dotProduct] at h1
          have hq0_set : ∀ z, cQ0Mat d 0 z = if d.qs'.Q z = 0 then 1 else 0 := fun z => by
            simp [cQ0Mat]
          -- Directly use the sum in o4p_cQ0Mat_mulVec_chiV': cQ0Mat * chiV' evaluated at 0 is
          -- ∑_{Q(z)=0} chiV' d u₀ z = (if ua=0 then q else 0) + (if ub=0 then q-1 else -1) = -1!
          have hsum_q0 : ∑ z, (if d.qs'.Q z = 0 then (1 : ℂ) else 0) * chiV' d u₀ z = -1 := by
            rw [← Fintype.sum_equiv cd.eV2.symm.toEquiv
              (fun p => (if d.qs'.Q (cd.eV2.symm p) = 0 then (1 : ℂ) else 0) * chiV' d u₀ (cd.eV2.symm p))
              (fun z => (if d.qs'.Q z = 0 then (1 : ℂ) else 0) * chiV' d u₀ z)
              fun _ => rfl, Fintype.sum_prod_type]
            have hQ_ab : ∀ a b, d.qs'.Q (cd.eV2.symm (a, b)) = a * b := fun a b => by
              rw [cd.heV2_symm, cd.heV2_Q]
            have hchi_ab : ∀ a b, chiV' d u₀ (cd.eV2.symm (a, b)) =
                ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ua * b + ub * a) : ℤ) : ℂ) :=
              fun a b => by rw [cd.heV2_symm, hua_eq, chiV', cd.heV2_B]
            simp_rw [hQ_ab, hchi_ab]
            have hsplit : (∑ a : F2qCarrier inp.ops, ∑ b : F2qCarrier inp.ops,
                (if a * b = 0 then (1 : ℂ) else 0) *
                  ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ua * b + ub * a) : ℤ) : ℂ)) =
                (∑ b : F2qCarrier inp.ops,
                  ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ua * b) : ℤ) : ℂ)) +
                ∑ a ∈ Finset.univ.erase (0 : F2qCarrier inp.ops),
                  ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ub * a) : ℤ) : ℂ) := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
              congr 1
              · refine Finset.sum_congr rfl fun b _ => by simp
              · refine Finset.sum_congr rfl fun a ha => ?_
                have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
                rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [mul_eq_zero, ha0, hb])
                  (fun h => absurd (Finset.mem_univ 0) h)]
                simp [mul_zero]
            have h1st : (∑ b : F2qCarrier inp.ops,
                ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ua * b) : ℤ) : ℂ)) = 0 := by
              let fBij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
                { toFun := fun b => ua * b, invFun := fun y => ua⁻¹ * y
                  left_inv := fun b => by simp [← mul_assoc, inv_mul_cancel₀ hua_ne]
                  right_inv := fun y => by simp [← mul_assoc, mul_inv_cancel₀ hua_ne] }
              rw [Fintype.sum_equiv fBij
                (fun b => ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ua * b) : ℤ) : ℂ))
                (fun y => ((charTwoSign (asTrace (F2qCarrier inp.ops)) y : ℤ) : ℂ))
                fun _ => rfl]
              exact_mod_cast sum_charTwoSign_eq_zero (asTrace (F2qCarrier inp.ops))
                (asTrace_surjective (F := F2qCarrier inp.ops))
            have h2nd : (∑ a ∈ Finset.univ.erase (0 : F2qCarrier inp.ops),
                ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ub * a) : ℤ) : ℂ)) = -1 := by
              have hfull : (∑ a : F2qCarrier inp.ops,
                  ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ub * a) : ℤ) : ℂ)) = 0 := by
                let fBij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
                  { toFun := fun a => ub * a, invFun := fun y => ub⁻¹ * y
                    left_inv := fun a => by simp [← mul_assoc, inv_mul_cancel₀ hub_ne]
                    right_inv := fun y => by simp [← mul_assoc, mul_inv_cancel₀ hub_ne] }
                rw [Fintype.sum_equiv fBij
                  (fun a => ((charTwoSign (asTrace (F2qCarrier inp.ops)) (ub * a) : ℤ) : ℂ))
                  (fun y => ((charTwoSign (asTrace (F2qCarrier inp.ops)) y : ℤ) : ℂ))
                  fun _ => rfl]
                exact_mod_cast sum_charTwoSign_eq_zero (asTrace (F2qCarrier inp.ops))
                  (asTrace_surjective (F := F2qCarrier inp.ops))
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)] at hfull
              simp only [mul_zero, map_zero, charTwoSign_zero, Int.cast_one] at hfull
              linear_combination hfull
            rw [hsplit, h1st, h2nd, zero_add]
          rw [← h1]
          calc ∑ x, cQ0Mat d 0 x * chiV' d u₀ x
              = ∑ x, (if d.qs'.Q x = 0 then (1 : ℂ) else 0) * chiV' d u₀ x := by
                  refine Finset.sum_congr rfl fun x _ => by simp [cQ0Mat]
            _ = -1 := hsum_q0
        rw [hchi_f, hcQ_eq] at hdot_eq
        linear_combination -hdot_eq
    have hphi0_y : phi0Mat d *ᵥ y = 0 := o4p_fourier_eq_zero_of_all hv hF d (phi0Mat d *ᵥ y) hfour
    have hy0 : y = 0 := o4p_phi0_eTheta_inj hv hF cd hp₀ hα hy_mem hphi0_y
    have hxL0 : ∀ i, xL i = 0 := by
      have hy_sum : ∑ i : Fin d₀, xL i • WθMat i = 0 := by
        rw [← hy0]; ext w; simp [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      exact Fintype.linearIndependent_iff.1 hW_row_lin xL hy_sum
    refine ⟨hxL0, ?_⟩
    have hv_z : v = Matrix.diagonal (o4pIndOut hv hF d) *ᵥ z := by
      simp [v, hy0]
    have hv_spec := o4p_PSMat_range_spec hv hm2 hε hv_mem
    have hz_spec := o4p_PSMat_range_spec hv hm2 hε hz_mem
    have hv_e1 : v ⟨d.ie, d.hie⟩ = 0 := by
      rw [hv_z, Matrix.mulVec_diagonal]; simp [o4pIndOut, d.e1_not_sOutPred]
    have hv_cone : ∀ c i, v (cd.conePt c i) = 0 := fun c i => by
      rw [hv_z, Matrix.mulVec_diagonal]; simp [o4pIndOut, cd.hconePt_not_out c i]
    have hv_out_zero : ∀ a₀ b₀ : F2qCarrier inp.ops, v (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)) = 0 := fun a₀ b₀ => by
      have h_cone_sum : ∀ (i₀ : Fin 2) c₀,
          ∑ a : F2qCarrier inp.ops, v (d.sOutPoint (if i₀ = 0 then a • cd.e₂ + c₀ • cd.f₂
            else c₀ • cd.e₂ + a • cd.f₂)) = 0 := fun i₀ c₀ => by
        have hadj := congrFun hv_spec.1 (cd.conePt c₀ i₀)
        rw [Pi.smul_apply, smul_eq_mul, hv_cone c₀ i₀, mul_zero] at hadj
        rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl,
          Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1] at hadj
        simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, hv_e1, hv_cone, mul_zero,
          Finset.sum_const_zero, zero_add] at hadj
        rw [Fintype.sum_prod_type] at hadj
        simp_rw [o4p_adj_cone hv hF cd] at hadj
        fin_cases i₀
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, true_and, Fin.reduceEq, false_and,
            or_false] at hadj ⊢
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte] at hadj
          exact hadj
        · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and, true_and,
            false_or] at hadj ⊢
          rw [Finset.sum_comm] at hadj
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte] at hadj
          exact hadj
      have h_sOut_eq := congrFun hv_spec.1 (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂))
      rw [Pi.smul_apply, smul_eq_mul] at h_sOut_eq
      rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1] at h_sOut_eq
      simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, hv_e1, hv_cone, mul_zero,
        Finset.sum_const_zero, zero_add] at h_sOut_eq
      rw [Fintype.sum_prod_type] at h_sOut_eq
      simp_rw [o4p_adj_out hv hF cd] at h_sOut_eq
      have hsplit_o : (∑ a : F2qCarrier inp.ops, ∑ b : F2qCarrier inp.ops,
          (if (a ≠ a₀ ∧ b = b₀) ∨ (b ≠ b₀ ∧ a = a₀) then (1 : ℂ) else 0) *
            v (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) =
          (∑ a ∈ Finset.univ.erase a₀, v (d.sOutPoint (a • cd.e₂ + b₀ • cd.f₂))) +
          (∑ b ∈ Finset.univ.erase b₀, v (d.sOutPoint (a₀ • cd.e₂ + b • cd.f₂))) := by
        have hr : (∑ a ∈ Finset.univ.erase a₀, v (d.sOutPoint (a • cd.e₂ + b₀ • cd.f₂))) =
            ∑ a : F2qCarrier inp.ops, ∑ b : F2qCarrier inp.ops,
              (if a ≠ a₀ ∧ b = b₀ then (1 : ℂ) else 0) * v (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) := by
          have herase : Finset.univ.erase a₀ = Finset.univ.filter (fun a => a ≠ a₀) := by ext a; simp
          rw [herase, Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ b₀) h)]
          by_cases ha : a = a₀ <;> simp [ha]
        have hc : (∑ b ∈ Finset.univ.erase b₀, v (d.sOutPoint (a₀ • cd.e₂ + b • cd.f₂))) =
            ∑ a : F2qCarrier inp.ops, ∑ b : F2qCarrier inp.ops,
              (if b ≠ b₀ ∧ a = a₀ then (1 : ℂ) else 0) * v (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) := by
          have herase : Finset.univ.erase b₀ = Finset.univ.filter (fun b => b ≠ b₀) := by ext b; simp
          rw [Finset.sum_comm, herase, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ a₀) h)]
          by_cases hb : b = b₀ <;> simp [hb]
        rw [hr, hc, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : a = a₀ <;> by_cases hb : b = b₀ <;> simp [ha, hb]
      rw [hsplit_o] at h_sOut_eq
      have h_row := h_cone_sum 0 b₀; simp only [↓reduceIte] at h_row
      have h_col := h_cone_sum 1 a₀; simp only [Fin.reduceEq, ↓reduceIte] at h_col
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)] at h_row
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)] at h_col
      have hmul : ((inp.q : ℂ) + 1) * v (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)) = 0 := by
        linear_combination -h_sOut_eq + h_row + h_col
      have hq1_ne : (inp.q : ℂ) + 1 ≠ 0 := by positivity
      exact (mul_eq_zero.1 hmul).resolve_left hq1_ne
    have hz_out : ∀ a b, z (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = 0 := fun a b => by
      have h1 := hv_out_zero a b
      rw [hv_z, Matrix.mulVec_diagonal] at h1
      simpa [o4pIndOut, d.sOutPoint_sOutPred] using h1
    have hz_sum_cone : ∑ c : F2qCarrier inp.ops, ∑ i : Fin 2, z (cd.conePt c i) =
        ((inp.q : ℂ) - 1) * z ⟨d.ie, d.hie⟩ := by
      have he := congrFun hz_spec.1 ⟨d.ie, d.hie⟩
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1] at he
      simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, hz_out, mul_zero, Finset.sum_const_zero, add_zero] at he
      have h1_c : ∀ c i, adjSMat inp ⟨d.ie, d.hie⟩ (cd.conePt c i) = 1 := fun c i => by
        rw [o4p_adj_iff hv hF d]
        rcases cd.hconePt_prop c i with ⟨lam, _, hvc⟩
        have hB : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp (cd.conePt c i)) = 0 := by
          rw [hvc, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
        have hne : (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ cd.conePt c i := fun h => by
          rw [← cd.hsEquiv4_e1, ← cd.hsEquiv4_cone c i] at h
          have := cd.sEquiv4.symm.injective h; simp at this
        exact if_pos ⟨hne, hB⟩
      have he1_self : adjSMat inp ⟨d.ie, d.hie⟩ ⟨d.ie, d.hie⟩ = 0 := by
        rw [o4p_adj_iff hv hF d, if_neg (fun h => h.1 rfl)]
      rw [he1_self, zero_mul, zero_add] at he
      simp_rw [h1_c, one_mul, Fintype.sum_prod_type] at he
      exact he
    have hz_e1 : z ⟨d.ie, d.hie⟩ = 0 := by
      have htot := hz_spec.2
      rw [← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1] at htot
      simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, hz_out, Finset.sum_const_zero, add_zero,
        Fintype.sum_prod_type] at htot
      rw [hz_sum_cone] at htot
      have hq_ne : (inp.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega)
      have hmul : (inp.q : ℂ) * z ⟨d.ie, d.hie⟩ = 0 := by linear_combination htot
      exact (mul_eq_zero.1 hmul).resolve_left hq_ne
    have hz_cone_rel : ∀ a b, z (cd.conePt b 0) + z (cd.conePt a 1) = 0 := fun a b => by
      have he := congrFun hz_spec.1 (d.sOutPoint (a • cd.e₂ + b • cd.f₂))
      rw [Pi.smul_apply, smul_eq_mul, hz_out, mul_zero, Matrix.mulVec, dotProduct,
        ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1] at he
      simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, hz_e1, hz_out, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, Fintype.sum_prod_type] at he
      simp only [o4p_adj_out_cone hv hF cd, Fin.sum_univ_two, Fin.isValue, true_and,
        Fin.reduceEq, false_and, or_false, false_or, ite_mul, one_mul, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he
      exact he
    refine ⟨z (cd.conePt 0 0), ?_⟩
    ext s
    obtain ⟨p, hp⟩ := cd.sEquiv4.symm.surjective s
    rw [← hp]
    rcases p with ⟨⟩ | ⟨⟨c, i⟩ | ⟨a, b⟩⟩
    · rw [cd.hsEquiv4_e1, Pi.smul_apply, smul_eq_mul]
      change z ⟨d.ie, d.hie⟩ = z (cd.conePt 0 0) * o4pG0 hv hF cd ⟨d.ie, d.hie⟩
      rw [hz_e1, o4pG0_apply_e1, mul_zero]
    · rw [cd.hsEquiv4_cone, Pi.smul_apply, smul_eq_mul, o4pG0_apply_cone]
      fin_cases i
      · rw [if_pos (by decide), mul_one]
        change z (cd.conePt c 0) = z (cd.conePt 0 0)
        have h1 := hz_cone_rel 0 c
        have h2 := hz_cone_rel 0 0
        linear_combination h1 - h2
      · rw [if_neg (by decide), mul_neg, mul_one]
        change z (cd.conePt c 1) = -z (cd.conePt 0 0)
        have h2 := hz_cone_rel c 0
        exact eq_neg_of_add_eq_zero_right h2
    · rw [cd.hsEquiv4_out, Pi.smul_apply, smul_eq_mul]
      change z (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
        z (cd.conePt 0 0) * o4pG0 hv hF cd (d.sOutPoint (a • cd.e₂ + b • cd.f₂))
      rw [hz_out, o4pG0_apply_out, mul_zero]
  · have hg_mem : o4pG0 hv hF cd ∈ Submodule.span ℂ (Set.range fun j : Fin dS => VSMat j) := by
      have hsp : Submodule.span ℂ (Set.range fun j : Fin dS => VSMat j) =
          LinearMap.range (o4pPSMat inp).toLin' := by
        have hVS_sp : LinearMap.range (o4pPSMat inp).toLin' =
            Submodule.span ℂ (Set.range fun (i : Fin VS.length) (j : Fin inp.sReps.length) =>
              ((VS[i].getD j.1 0 : ℤ) : ℂ)) := by
          dsimp only [o4pPSMat]; exact hVS_span.symm
        rw [hVS_sp]
        congr 1; ext v; simp only [Set.mem_range, Fin.exists_iff]
        constructor <;> rintro ⟨j, hj, rfl⟩
        · exact ⟨j, by rw [hVS_len]; exact hj, (hVS_row_eq ⟨j, hj⟩).symm⟩
        · have hj' : j < dS := by dsimp only [dS]; rw [← hVS_len]; exact hj
          exact ⟨j, hj', hVS_row_eq ⟨j, hj'⟩⟩
      rw [hsp]; exact o4pG0_mem_range_PS hv hF cd
    obtain ⟨g₀, hg₀_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hg_mem
    have hg₀_mul : VSMatᵀ *ᵥ g₀ = o4pG0 hv hF cd := by
      ext s; rw [← hg₀_eq]; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    have hg₀_ne : g₀ ≠ 0 := fun h0 => by
      have h1 : o4pG0 hv hF cd (cd.conePt 0 0) = 0 := by
        rw [← hg₀_mul, h0, Matrix.mulVec_zero, Pi.zero_apply]
      rw [o4pG0_apply_cone] at h1; norm_num at h1
    refine ⟨g₀, hg₀_ne, hg₀_mul, ?_⟩
    let x₀ : Fin (d₀ + dS) → ℂ := fun k => (finSumFinEquiv.symm k).elim (fun _ => 0) g₀
    rw [hM_mulVec x₀ (o4pIndOut hv hF d) (fun _ => rfl)]
    have hL0 : WθMatᵀ *ᵥ (fun i => x₀ (finSumFinEquiv (.inl i))) = 0 := by
      ext w; simp [x₀, Matrix.mulVec, dotProduct]
    have hR0 : VSMatᵀ *ᵥ (fun j => x₀ (finSumFinEquiv (.inr j))) = o4pG0 hv hF cd := by
      convert hg₀_mul using 2; ext j; simp [x₀]
    have hdiag0 : Matrix.diagonal (o4pIndOut hv hF d) *ᵥ o4pG0 hv hF cd = 0 := by
      ext s
      rw [Matrix.mulVec_diagonal]
      obtain ⟨p, hp⟩ := cd.sEquiv4.symm.surjective s
      rw [← hp]
      rcases p with ⟨⟩ | ⟨⟨c, i⟩ | ⟨a, b⟩⟩
      · simp [o4pIndOut, cd.hsEquiv4_e1, d.e1_not_sOutPred]
      · simp [o4pIndOut, cd.hsEquiv4_cone, cd.hconePt_not_out]
      · simp [cd.hsEquiv4_out, o4pG0_apply_out]
    rw [hL0, Matrix.mulVec_zero, zero_add, hR0, hdiag0, Matrix.mulVec_zero]

private lemma o4p_block_zero_lemma {n D : ℕ}
    (L : Matrix (Fin n ⊕ Fin 1) (Fin D) ℂ) (M : Matrix (Fin D) (Fin D) ℂ)
    (R : Matrix (Fin D) (Fin n ⊕ Fin 1) ℂ) (x₀ φ₀ : Fin D → ℂ)
    (hR : ∀ r, R r (.inr 0) = x₀ r) (hL : ∀ c, L (.inr 0) c = φ₀ c)
    (hMx : M *ᵥ x₀ = 0) (hMphi : Mᵀ *ᵥ φ₀ = 0) :
    L * M * R = Matrix.fromBlocks (fun i j => (L * M * R) (.inl i) (.inl j)) 0 0 0 := by
  have hcol : ∀ j : Fin 1, ∀ r : Fin D, (M * R) r (.inr j) = 0 := fun j r => by
    fin_cases j
    change (∑ x, M r x * R x (.inr 0)) = 0
    simp_rw [hR]
    exact congrFun hMx r
  have hrow : ∀ i : Fin 1, ∀ x : Fin D, (L * M) (.inr i) x = 0 := fun i x => by
    fin_cases i
    change (∑ r, L (.inr 0) r * M r x) = 0
    simp_rw [hL]
    have h0 := congrFun hMphi x
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using h0
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rw [Matrix.mul_assoc]
    change (L * (M * R)) (.inl i) (.inr j) = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ => by rw [hcol j r, mul_zero]
  · change (L * M * R) (.inr i) (.inl j) = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun x _ => by rw [hrow i x, zero_mul]
  · rw [Matrix.mul_assoc]
    change (L * (M * R)) (.inr i) (.inr j) = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun r _ => by rw [hcol j r, mul_zero]

private lemma o4p_submatrix_mul₃ {α β : Type*} [Fintype α] [Fintype β]
    (L : Matrix β α ℂ) (M : Matrix α α ℂ) (R : Matrix α β ℂ) (e : α ≃ β) :
    (L * M * R).submatrix e e = L.submatrix e id * M * R.submatrix id e := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]

theorem o4p_mProjKSNMatrix_nonvanishing_of (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (hm2 : inp.m₀ = 2) (hε : inp.ε = 1) (α : ℂ)
    (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    ∃ t ∈ Finset.Icc (1 : ℕ) (inp.q ^ 2 + 1),
      let z : Fin inp.sReps.length → ℂ := fun s =>
        (t : ℂ) * (if d.sOutPred s then 1 else 0) +
        (if s.1 = (sPrimeIndices inp d.ie d.jf).getD 0 0 then 1 else 0)
      let B1 := buildB1Block inp
      let VS := buildVSBlock inp
      let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
      (mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
        (mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
          inp.sReps.length B1)
        (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
          (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length Wθ α)
        (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length VS) z).det ≠ 0 := by
  let cd := buildO4pCoordData inp hv hF hm2 hε d
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let D := d₀ + dS
  have hD_eq : D = inp.q ^ 2 + 1 := by
    have hd0 : d₀ = (inp.q - 1) ^ 2 := by
      dsimp only [d₀]; rw [hm2, hε, o4p_orthD0 inp.q (by have := hv.hq_ge2; omega)]
    have hdS : dS = 2 * inp.q := by
      dsimp only [dS]; rw [hm2, hε, o4p_orthDS inp.q hv.hq_ge2]
    have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
    dsimp only [D]; rw [hd0, hdS]; zify [hq1]; ring
  let n := D - 1
  have hn1 : n + 1 = D := by rw [hD_eq]; omega
  let eLR : Fin D ≃ Fin n ⊕ Fin 1 :=
    (Fin.castOrderIso hn1.symm).toEquiv.trans finSumFinEquiv.symm
  let B1 := buildB1Block inp
  let VS := buildVSBlock inp
  let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
  let B₁Mat := mProjB1Mat (K := ℂ) D inp.sReps.length B1
  let WθMat := mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
    d₀ (enumN1Vecs inp.ops inp.qMat).length Wθ α
  let VSMat := mProjVSMat (K := ℂ) dS inp.sReps.length VS
  let M₀ := mProjKSNMatrix (HypSplitData.ksnTransvAct inp) B₁Mat WθMat VSMat (o4pIndOut hv hF d)
  let e_p0 : Fin inp.sReps.length → ℂ := fun s => if s = cd.p₀Idx then 1 else 0
  let M₁ := mProjKSNMatrix (HypSplitData.ksnTransvAct inp) B₁Mat WθMat VSMat e_p0
  obtain ⟨hker_M0, ⟨g₀, hg₀_ne, hg₀_mul, hM0_x0⟩⟩ := o4p_ker_Mproj_1SOut hv hF cd hp₀ hα
  let x₀ : Fin D → ℂ := fun k => (finSumFinEquiv.symm k).elim (fun _ => 0) g₀
  have hx₀_ne : x₀ ≠ 0 := fun h0 => hg₀_ne (funext fun j => by
    have := congrFun h0 (finSumFinEquiv (.inr j))
    simpa [x₀] using this)
  obtain ⟨hB1_len, hVS_len, hB1_lin, hB1_span, hVS_lin, hVS_span⟩ := hv.b1_vs_srg_spec
  obtain ⟨hW_len, _, hW_lin, hW_span⟩ := buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα
  have hB1_row_eq : ∀ i : Fin D, B₁Mat i = fun s =>
      ((B1[i.1]'(by rw [hB1_len]; exact i.2) |>.getD s.1 0 : ℤ) : ℂ) := fun i => by
    have hi : i.1 < B1.length := by rw [hB1_len]; exact i.2
    ext s; simp [B₁Mat, mProjB1Mat, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
  have hphi_mem : o4pPhi0 hv hF cd ∈ Submodule.span ℂ (Set.range fun i : Fin D => B₁Mat i) := by
    have hsp : Submodule.span ℂ (Set.range fun i : Fin D => B₁Mat i) =
        LinearMap.ker (o4pPSMat inp).toLin' := by
      have hB1_sp : (toLin' (o4pPSMat inp)).ker =
          Submodule.span ℂ (Set.range fun (i : Fin B1.length) (s : Fin inp.sReps.length) =>
            ((B1[i].getD s.1 0 : ℤ) : ℂ)) := hB1_span.symm
      rw [hB1_sp]
      congr 1; ext v; simp only [Set.mem_range, Fin.exists_iff]
      constructor <;> rintro ⟨i, hi, rfl⟩
      · dsimp only [D] at hi; exact ⟨i, by rw [hB1_len]; exact hi, (hB1_row_eq ⟨i, hi⟩).symm⟩
      · have hi' : i < D := by dsimp only [D]; rw [← hB1_len]; exact hi
        exact ⟨i, hi', hB1_row_eq ⟨i, hi'⟩⟩
    rw [hsp]; exact o4pPhi0_mem_ker_PS hv hF cd
  obtain ⟨φ₀, hφ₀_eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hphi_mem
  have hφ₀_mul : B₁Matᵀ *ᵥ φ₀ = o4pPhi0 hv hF cd := by
    ext s; rw [← hφ₀_eq]; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 => by
    have h1 : o4pPhi0 hv hF cd ⟨d.ie, d.hie⟩ = 0 := by
      rw [← hφ₀_mul, h0, Matrix.mulVec_zero, Pi.zero_apply]
    have heq : cd.sEquiv4 ⟨d.ie, d.hie⟩ = .inl () := by rw [← cd.hsEquiv4_e1, cd.sEquiv4.apply_symm_apply]
    simp only [o4pPhi0, heq] at h1
    have hq2 : (2 : ℂ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
    have hq1_ne : (inp.q : ℂ) - 1 ≠ 0 := fun h => by linarith
    exact hq1_ne (sq_eq_zero_iff.1 h1)
  have hφ₀_ker_M0 : ∀ k : Fin D, (M₀ᵀ *ᵥ φ₀) k = 0 := fun k => by
    rw [Matrix.mulVec, dotProduct]
    have h1 : (∑ i : Fin D, M₀ᵀ k i * φ₀ i) = φ₀ ⬝ᵥ (M₀ *ᵥ Pi.single k 1) := by
      simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply, mul_comm]
    rw [h1]
    rcases hk_eq : finSumFinEquiv.symm k with i₀ | j₀
    · have hk : k = finSumFinEquiv (.inl i₀) := by rw [← hk_eq, finSumFinEquiv.apply_symm_apply]
      rw [hk]
      have hcol : M₀ *ᵥ Pi.single (finSumFinEquiv (.inl i₀)) 1 =
          B₁Mat *ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) (o4pIndOut hv hF d) *ᵥ WθMat i₀) := by
        ext r
        simp only [M₀, mProjKSNMatrix, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Pi.single_apply]
        rw [Finset.sum_eq_single (finSumFinEquiv (.inl i₀))
          (fun m _ hm => by rw [if_neg hm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, Equiv.symm_apply_apply, Matrix.fromCols_apply_inl, mul_one,
          Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hcol, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hφ₀_mul]
      have hrow : WθMat i₀ ∈ LinearMap.range (eThetaCMat inp α).toLin' := by
        have hi₀ : i₀.1 < Wθ.length := by rw [hW_len]; exact i₀.2
        have hr : WθMat i₀ = fun u =>
            polyEvalC ((Wθ[i₀.1]'hi₀ |>.getD u.1 []).map fun z : ℤ => (z : ℚ)) α :=
          funext fun u => o4p_wTheta_mat_eq hv α i₀ u hi₀
        rw [hr, ← hW_span]; exact Submodule.subset_span ⟨⟨i₀.1, hi₀⟩, rfl⟩
      exact o4p_phi0_dot_M_sOut_eq_zero hv hF cd hp₀ hα hrow
    · have hk : k = finSumFinEquiv (.inr j₀) := by rw [← hk_eq, finSumFinEquiv.apply_symm_apply]
      rw [hk]
      have hcol : M₀ *ᵥ Pi.single (finSumFinEquiv (.inr j₀)) 1 =
          B₁Mat *ᵥ (Matrix.diagonal (o4pIndOut hv hF d) *ᵥ VSMat j₀) := by
        ext r
        simp only [M₀, mProjKSNMatrix, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Pi.single_apply]
        rw [Finset.sum_eq_single (finSumFinEquiv (.inr j₀))
          (fun m _ hm => by rw [if_neg hm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [ite_true, Equiv.symm_apply_apply, Matrix.fromCols_apply_inr, mul_one,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hcol, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hφ₀_mul,
        dotProduct]
      simp_rw [Matrix.mulVec_diagonal]
      refine Finset.sum_eq_zero fun s _ => ?_
      obtain ⟨p, hp⟩ := cd.sEquiv4.symm.surjective s
      rw [← hp]
      rcases p with ⟨⟩ | ⟨⟨c, i⟩ | ⟨a, b⟩⟩
      · simp [o4pIndOut, cd.hsEquiv4_e1, d.e1_not_sOutPred]
      · simp [o4pIndOut, cd.hsEquiv4_cone, cd.hconePt_not_out]
      · have hout : o4pPhi0 hv hF cd (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = 0 := by
          have heq : cd.sEquiv4 (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = .inr (.inr (a, b)) := by
            rw [← cd.hsEquiv4_out a b, cd.sEquiv4.apply_symm_apply]
          simp [o4pPhi0, heq]
        simp [cd.hsEquiv4_out, hout]
  have hx₀_ind : LinearIndependent ℂ (fun _ : Fin 1 => x₀) :=
    Fintype.linearIndependent_iff.2 fun f hf i => by
      fin_cases i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hf
      exact (smul_eq_zero.1 hf).resolve_right hx₀_ne
  have hφ₀_ind : LinearIndependent ℂ (fun _ : Fin 1 => φ₀) :=
    Fintype.linearIndependent_iff.2 fun f hf i => by
      fin_cases i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hf
      exact (smul_eq_zero.1 hf).resolve_right hφ₀_ne
  have hdim_top : Module.finrank ℂ (⊤ : Submodule ℂ (Fin D → ℂ)) = n + 1 := by
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin, hn1]
  obtain ⟨b_top, _, hb_ind⟩ := extend_indep_to_basis (n := n) (m := 1) hdim_top
    (fun _ => Submodule.mem_top) hx₀_ind
  obtain ⟨l_top, _, hl_ind⟩ := extend_indep_to_basis (n := n) (m := 1) hdim_top
    (fun _ => Submodule.mem_top) hφ₀_ind
  let L_sum : Matrix (Fin n ⊕ Fin 1) (Fin D) ℂ := Matrix.of (Sum.elim l_top (fun _ => φ₀))
  let R_sum : Matrix (Fin D) (Fin n ⊕ Fin 1) ℂ := (Matrix.of (Sum.elim b_top (fun _ => x₀)))ᵀ
  let L_sq : Matrix (Fin D) (Fin D) ℂ := L_sum.submatrix eLR id
  let R_sq : Matrix (Fin D) (Fin D) ℂ := R_sum.submatrix id eLR
  have hL_det : L_sq.det ≠ 0 := by
    intro hdet
    have hdetT : L_sqᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
    apply hv_ne
    ext k
    have hlin : ∑ r : Fin D, v r • Sum.elim l_top (fun _ => φ₀) (eLR r) = 0 := by
      ext c
      have := congrFun hv0 c
      simpa [L_sq, L_sum, Matrix.mulVec, dotProduct, mul_comm] using this
    rw [Fintype.sum_equiv eLR
      (fun r => v r • Sum.elim l_top (fun _ => φ₀) (eLR r))
      (fun x => v (eLR.symm x) • Sum.elim l_top (fun _ => φ₀) x)
      fun x => by simp] at hlin
    have := Fintype.linearIndependent_iff.1 hl_ind _ hlin (eLR k)
    simpa using this
  have hR_det : R_sq.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    apply hv_ne
    ext k
    have hlin : ∑ r : Fin D, v r • Sum.elim b_top (fun _ => x₀) (eLR r) = 0 := by
      ext c
      have := congrFun hv0 c
      simpa [R_sq, R_sum, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
    rw [Fintype.sum_equiv eLR
      (fun r => v r • Sum.elim b_top (fun _ => x₀) (eLR r))
      (fun x => v (eLR.symm x) • Sum.elim b_top (fun _ => x₀) x)
      fun x => by simp] at hlin
    have := Fintype.linearIndependent_iff.1 hb_ind _ hlin (eLR k)
    simpa using this
  let P₀ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ := L_sum * M₀ * R_sum
  let A₀ : Matrix (Fin n) (Fin n) ℂ := fun i j => P₀ (.inl i) (.inl j)
  have hP₀_blocks : P₀ = Matrix.fromBlocks A₀ 0 0 0 :=
    o4p_block_zero_lemma L_sum M₀ R_sum x₀ φ₀
      (fun _ => rfl) (fun _ => rfl) hM0_x0 (funext hφ₀_ker_M0)
  have hA₀ : A₀.det ≠ 0 := by
    intro hdet
    obtain ⟨u, hu_ne, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    let v : Fin n ⊕ Fin 1 → ℂ := Sum.elim u 0
    have hPv : P₀ *ᵥ v = 0 := by
      rw [hP₀_blocks]
      ext k
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rcases k with i | j
      · simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, v,
          Sum.elim_inl, Sum.elim_inr]
        simpa [Matrix.mulVec, dotProduct] using congrFun hu0 i
      · simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, v]
    let y₀ : Fin D → ℂ := R_sum *ᵥ v
    have hMy : M₀ *ᵥ y₀ = 0 := by
      have hLy : L_sum *ᵥ (M₀ *ᵥ y₀) = 0 := by
        simpa [P₀, y₀, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hPv
      have hsq : L_sq *ᵥ (M₀ *ᵥ y₀) = 0 := by
        ext r
        change ∑ c, L_sum (eLR r) c * (M₀ *ᵥ y₀) c = 0
        exact congrFun hLy (eLR r)
      by_contra hnz
      exact hL_det (Matrix.exists_mulVec_eq_zero_iff.1 ⟨M₀ *ᵥ y₀, hnz, hsq⟩)
    obtain ⟨c, hc⟩ := (hker_M0 y₀ hMy).2
    have hL_y0 : ∀ i, y₀ (finSumFinEquiv (.inl i)) = 0 := (hker_M0 y₀ hMy).1
    have hy0_eq : y₀ = c • x₀ := by
      ext k
      rcases hk_eq : finSumFinEquiv.symm k with i | j
      · have hk : k = finSumFinEquiv (.inl i) := by rw [← hk_eq, finSumFinEquiv.apply_symm_apply]
        rw [hk, hL_y0 i]; simp [x₀]
      · have hk : k = finSumFinEquiv (.inr j) := by rw [← hk_eq, finSumFinEquiv.apply_symm_apply]
        have hR : VSMatᵀ *ᵥ (fun j' => y₀ (finSumFinEquiv (.inr j'))) = VSMatᵀ *ᵥ (c • g₀) := by
          rw [hc, ← hg₀_mul, Matrix.mulVec_smul]
        have hlin : ∑ j' : Fin dS, ((fun j'' => y₀ (finSumFinEquiv (.inr j''))) j' - (c • g₀) j') • VSMat j' = 0 := by
          ext s
          have h0 := congrFun hR s
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at h0
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
            Finset.sum_sub_distrib]
          simp_rw [mul_comm _ (VSMat _ s)]
          exact sub_eq_zero.2 h0
        have hVS_row_lin : LinearIndependent ℂ (fun j' : Fin dS => VSMat j') := by
          have hcomp : (fun j' : Fin dS => VSMat j') = (fun j' : Fin VS.length => fun s =>
              ((VS[j'].getD s.1 0 : ℤ) : ℂ)) ∘ (Fin.cast hVS_len.symm) := by
            ext j' s
            have hj' : j'.1 < VS.length := by rw [hVS_len]; exact j'.2
            simp [VSMat, mProjVSMat, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hj']
          rw [hcomp]; exact hVS_lin.comp _ (Fin.cast_injective _)
        have hj_eq := sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hVS_row_lin _ hlin j)
        dsimp only at hj_eq
        rw [hk, hj_eq]; simp [x₀]
    have hsum_0 : ∑ k : Fin n ⊕ Fin 1, (Sum.elim u (fun _ => -c) k) • Sum.elim b_top (fun _ => x₀) k = 0 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_one]
      have hy_lin : (∑ i : Fin n, u i • b_top i) = y₀ := by
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [y₀]
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one]
        simp only [R_sum, Matrix.transpose_apply, Matrix.of_apply, v, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, mul_zero, add_zero]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp only [Sum.elim_inl, Sum.elim_inr, neg_smul]
      rw [hy_lin, hy0_eq, add_neg_cancel]
    have hu_zero := Fintype.linearIndependent_iff.1 hb_ind _ hsum_0
    exact hu_ne (funext fun i => hu_zero (.inl i))
  let P₁ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ := L_sum * M₁ * R_sum
  let A₁ : Matrix (Fin n) (Fin n) ℂ := fun i j => P₁ (.inl i) (.inl j)
  let B₁_blk : Matrix (Fin n) (Fin 1) ℂ := fun i j => P₁ (.inl i) (.inr j)
  let C₁_blk : Matrix (Fin 1) (Fin n) ℂ := fun i j => P₁ (.inr i) (.inl j)
  have hP₁_br : P₁ (.inr 0) (.inr 0) = -((inp.q : ℂ) - 1) := by
    rw [show P₁ (.inr 0) (.inr 0) = (L_sum * (M₁ * R_sum)) (.inr 0) (.inr 0) from by
      dsimp only [P₁]; rw [Matrix.mul_assoc]]
    change ∑ r : Fin D, L_sum (.inr 0) r * (M₁ * R_sum) r (.inr 0) = _
    have hR0 : ∀ r, (M₁ * R_sum) r (.inr 0) = (M₁ *ᵥ x₀) r := fun r => by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      change M₁ r c * x₀ c = M₁ r c * x₀ c
      rfl
    simp_rw [hR0, L_sum, Matrix.of_apply, Sum.elim_inr]
    change φ₀ ⬝ᵥ (M₁ *ᵥ x₀) = _
    have hM1_x0 : M₁ *ᵥ x₀ = B₁Mat *ᵥ (Matrix.diagonal e_p0 *ᵥ o4pG0 hv hF cd) := by
      rw [o4p_M_mulVec]
      have hxL : (fun i : Fin d₀ => x₀ (finSumFinEquiv (.inl i))) = 0 := by
        ext i; simp [x₀]
      have hxR : (fun j : Fin dS => x₀ (finSumFinEquiv (.inr j))) = g₀ := by
        ext j; simp [x₀]
      rw [hxL, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, hxR, hg₀_mul]
    rw [hM1_x0, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hφ₀_mul]
    calc o4pPhi0 hv hF cd ⬝ᵥ (Matrix.diagonal e_p0 *ᵥ o4pG0 hv hF cd)
        = ∑ s : Fin inp.sReps.length, o4pPhi0 hv hF cd s * (if s = cd.p₀Idx then o4pG0 hv hF cd s else 0) := by
          simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, e_p0]
      _ = o4pPhi0 hv hF cd cd.p₀Idx * o4pG0 hv hF cd cd.p₀Idx := by
          simp [Finset.sum_ite_eq']
      _ = -((inp.q : ℂ) - 1) := by
          have hp0_c : cd.p₀Idx = cd.conePt 0 0 := cd.hconePt_00.symm
          have hphi_p0 : o4pPhi0 hv hF cd (cd.conePt 0 0) = -((inp.q : ℂ) - 1) := by
            have heq : cd.sEquiv4 (cd.conePt 0 0) = .inr (.inl (0, 0)) := by
              rw [← cd.hsEquiv4_cone 0 0, cd.sEquiv4.apply_symm_apply]
            simp [o4pPhi0, heq]
          have hg_p0 : o4pG0 hv hF cd (cd.conePt 0 0) = 1 := by
            have heq : cd.sEquiv4 (cd.conePt 0 0) = .inr (.inl (0, 0)) := by
              rw [← cd.hsEquiv4_cone 0 0, cd.sEquiv4.apply_symm_apply]
            simp [o4pG0, heq]
          rw [hp0_c, hphi_p0, hg_p0, mul_one]
  have hq2 : (2 : ℂ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
  have hbr_ne : -((inp.q : ℂ) - 1) ≠ 0 := fun h => by linarith
  obtain ⟨t, ht_icc, hdet_blk⟩ := thm32_pullback_det_step A₀ A₁ B₁_blk C₁_blk
    (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => -((inp.q : ℂ) - 1)) (fun _ => 1)
    hA₀ (by rw [Matrix.det_one]; exact one_ne_zero) (fun _ => hbr_ne) (fun _ => one_ne_zero)
  refine ⟨t, by simpa [hn1, hD_eq] using ht_icc, ?_⟩
  have hvec : (fun s : Fin inp.sReps.length => (t : ℂ) * (if d.sOutPred s then 1 else 0) +
      (if s.1 = (sPrimeIndices inp d.ie d.jf).getD 0 0 then 1 else 0)) =
      fun s => (t : ℂ) * (if d.sOutPred s then 1 else 0) + e_p0 s := by
    ext s; simp only [e_p0, cd.hp₀_eq, Fin.ext_iff]
  have hPt_eq : L_sum * mProjKSNMatrix (HypSplitData.ksnTransvAct inp) B₁Mat WθMat VSMat
      (fun s => (t : ℂ) * (if d.sOutPred s then 1 else 0) +
        (if s.1 = (sPrimeIndices inp d.ie d.jf).getD 0 0 then 1 else 0)) * R_sum =
      Matrix.fromBlocks ((t : ℂ) • A₀ + A₁) B₁_blk C₁_blk
        (Matrix.diagonal (fun _ : Fin 1 => -((inp.q : ℂ) - 1)) * 1 *
          Matrix.diagonal (fun _ : Fin 1 => (1 : ℂ))) := by
    rw [hvec, o4p_M_add_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    change (t : ℂ) • P₀ + P₁ = _
    rw [hP₀_blocks]
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change (t : ℂ) * A₀ i j + A₁ i j = (t : ℂ) * A₀ i j + A₁ i j; rfl
    · change (t : ℂ) * 0 + B₁_blk i j = B₁_blk i j; rw [mul_zero, zero_add]
    · change (t : ℂ) * 0 + C₁_blk i j = C₁_blk i j; rw [mul_zero, zero_add]
    · fin_cases i; fin_cases j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_add]
      change P₁ (.inr 0) (.inr 0) = _
      simp [Matrix.mul_apply, hP₁_br]
  dsimp only; intro hdet0
  have hsq_eq : (L_sum * mProjKSNMatrix (HypSplitData.ksnTransvAct inp) B₁Mat WθMat VSMat
      (fun s => (t : ℂ) * (if d.sOutPred s then 1 else 0) + (if s.1 = (sPrimeIndices inp d.ie d.jf).getD 0 0 then 1 else 0)) * R_sum).submatrix
      eLR eLR = L_sq * mProjKSNMatrix (HypSplitData.ksnTransvAct inp) B₁Mat WθMat VSMat
        (fun s => (t : ℂ) * (if d.sOutPred s then 1 else 0) + (if s.1 = (sPrimeIndices inp d.ie d.jf).getD 0 0 then 1 else 0)) * R_sq :=
    o4p_submatrix_mul₃ L_sum _ R_sum eLR
  have hblk0 : (Matrix.fromBlocks ((t : ℂ) • A₀ + A₁) B₁_blk C₁_blk (Matrix.diagonal (fun _ : Fin 1 => -((inp.q : ℂ) - 1)) * 1 * Matrix.diagonal (fun _ : Fin 1 => (1 : ℂ)))).det = 0 := by
    rw [← hPt_eq, ← Matrix.det_submatrix_equiv_self eLR, hsq_eq, Matrix.det_mul, Matrix.det_mul, hdet0, mul_zero, zero_mul]
  exact hdet_blk hblk0

end O4pKernelAndDet

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
