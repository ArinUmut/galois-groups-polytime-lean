/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomThm32Cone

/-!
# General Theorem 3.2(1)–(3) Inductive Non-Vanishing Step (`OuterShared.Orth2fKSN.GeomThm32Step`)

Constructs the `W_θ` and `V_S` subspace extensions (`Thm32WExt`, `Thm32VExt`), proves the
Schur block factorization `thm32_hdecomp`, `A₀.det ≠ 0` (`thm32_hA0_det_nonzero`), and the
general inductive step `thm32_mProjKSNMatrix_inductive_step` for `mProjKSNMatrix`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups GaloisGroups.E2E.Primitive.OuterShared

section InductiveBlock

private structure Thm32WExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hv' : ValidOrth2fGeomInput d.inp') where
  hd₀'_le : (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat ≤ (orthD0 inp.m₀ inp.q inp.ε).toNat
  w'_row : Fin (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat →
    (Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
  hw'_eq : ∀ j u', w'_row j u' =
    mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
      (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
      (enumN1Vecs inp.ops d.inp'.qMat).length
      ((buildWThetaBlock d.inp').get (buildWThetaBlock_isSome hv'.toValidOrth2fQuad)) α j u'
  hw'_ind : LinearIndependent ℂ w'_row
  hw'_span : Submodule.span ℂ (Set.range w'_row) = LinearMap.range (eThetaCMat d.inp' α).toLin'
  wIn : Fin (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat →
    (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
  hwIn_def : ∀ j, wIn j = d.liftWTheta hm3 (w'_row j)
  wLeft : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat -
      (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) →
    (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
  hwLeft_mem : ∀ a, wLeft a ∈ LinearMap.range (eThetaCMat inp α).toLin'
  hwAll_ind : LinearIndependent ℂ (Sum.elim wLeft wIn)
  eWθ : (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat -
      (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ≃
    Fin (orthD0 inp.m₀ inp.q inp.ε).toNat
  Wθ_mat : Matrix (Fin (orthD0 inp.m₀ inp.q inp.ε).toNat)
    (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ
  hWθ_mat_def : Wθ_mat = mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
    (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length
    ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)) α
  L_W : Matrix (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat -
      (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat)
    (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat -
      (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ℂ
  hL_W_det : L_W.det ≠ 0
  hL_W_eq : Matrix.of (Sum.elim wLeft wIn) = L_W * Matrix.of (fun x u => Wθ_mat (eWθ x) u)

private noncomputable def buildThm32WExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hv' : ValidOrth2fGeomInput d.inp') :
    Thm32WExt inp hv hF hm3 hp₀ hα d hv' := by
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  have hW'_spec := buildWThetaBlock_spec hv'.toValidOrth2fQuad hp₀ hα
  dsimp only at hW'_spec
  obtain ⟨hW'_len, _, hW'_ind, hW'_span⟩ := hW'_spec
  let Wθ' := (buildWThetaBlock d.inp').get (buildWThetaBlock_isSome hv'.toValidOrth2fQuad)
  let d₀' := (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  let p₀q := smallestOddPrimeDiv (inp.q + 1)
  let Wθ'_mat := mProjKSNWθMat (cycPsi p₀q).length d₀'
    (enumN1Vecs inp.ops d.inp'.qMat).length Wθ' α
  let w'_row : Fin d₀' → (Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ) :=
    fun j u' => Wθ'_mat j u'
  have hW'_mat_eq : ∀ (j : Fin d₀') (u' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length),
      w'_row j u' = polyEvalC ((Wθ'[j.cast hW'_len.symm].getD u'.1 []).map fun z : ℤ => (z : ℚ)) α := by
    intro j u'
    have h1 := polyEvalC_wTheta_eq d.inp' hv'.toValidOrth2fQuad α (j.cast hW'_len.symm) u'
    change mProjKSNWθMat (cycPsi p₀q).length Wθ'.length _ Wθ' α (j.cast hW'_len.symm) u' = _ at h1
    rw [← h1]
    simp only [w'_row, Wθ'_mat, mProjKSNWθMat]; rfl
  have hw'_ind : LinearIndependent ℂ w'_row := by
    have heq : w'_row = (fun a : Fin Wθ'.length => fun u' =>
        polyEvalC ((Wθ'[a].getD u'.1 []).map fun z : ℤ => (z : ℚ)) α) ∘ Fin.cast hW'_len.symm := by
      ext j u'; exact hW'_mat_eq j u'
    rw [heq]
    exact hW'_ind.comp _ (Fin.cast_injective hW'_len.symm)
  have hw'_span : Submodule.span ℂ (Set.range w'_row) = LinearMap.range (eThetaCMat d.inp' α).toLin' := by
    have hr : Set.range (fun j => (w'_row j : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length → ℂ)) =
        Set.range (fun a : Fin Wθ'.length => fun u' =>
          polyEvalC ((Wθ'[a].getD u'.1 []).map fun z : ℤ => (z : ℚ)) α) := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨j, rfl⟩; refine ⟨j.cast hW'_len.symm, ?_⟩; ext u'; exact (hW'_mat_eq j u').symm
      · rintro ⟨a, rfl⟩; refine ⟨a.cast hW'_len, ?_⟩
        ext u'; exact hW'_mat_eq (a.cast hW'_len) u'
    change Submodule.span ℂ (Set.range fun j =>
      (w'_row j : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length → ℂ)) = _
    rw [hr]
    exact hW'_span
  let wIn : Fin d₀' → (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ) :=
    fun j => d.liftWTheta hm3 (w'_row j)
  have hwIn_mem : ∀ j, wIn j ∈ LinearMap.range (eThetaCMat inp α).toLin' := fun j => by
    have hsp : w'_row j ∈ Submodule.span ℂ (Set.range w'_row) := Submodule.subset_span ⟨j, rfl⟩
    rw [hw'_span] at hsp
    exact d.liftWTheta_mem_range_eTheta hm3 hp₀ hα hsp
  have hwIn_ind : LinearIndependent ℂ wIn := by
    have hcomp : wIn = d.liftWTheta_linear hm3 ∘ w'_row := rfl
    rw [hcomp]
    exact hw'_ind.map' (d.liftWTheta_linear hm3)
      (LinearMap.ker_eq_bot.2 (d.liftWTheta_injective hm3))
  have hW_spec := buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα
  dsimp only at hW_spec
  obtain ⟨hW_len, _, hW_ind, hW_span⟩ := hW_spec
  let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  have hfinW_eq : Module.finrank ℂ (LinearMap.range (eThetaCMat inp α).toLin') = d₀ := by
    rw [← hW_span, finrank_span_eq_card hW_ind, Fintype.card_fin, hW_len]
  have hd0_le : d₀' ≤ d₀ := by
    have hsub : LinearIndependent ℂ
        (fun j : Fin d₀' => (⟨wIn j, hwIn_mem j⟩ : LinearMap.range (eThetaCMat inp α).toLin')) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      refine Fintype.linearIndependent_iff.1 hwIn_ind c ?_
      ext u
      have hu := congrArg (fun x : LinearMap.range (eThetaCMat inp α).toLin' => x.1 u) hc
      simpa using hu
    simpa [Fintype.card_fin, hfinW_eq] using hsub.fintype_card_le_finrank
  have hfinW : Module.finrank ℂ (LinearMap.range (eThetaCMat inp α).toLin') =
      (d₀ - d₀') + d₀' := by rw [hfinW_eq]; omega
  have hExtW := Classical.choose_spec
    (extend_indep_to_basis (U := LinearMap.range (eThetaCMat inp α).toLin') hfinW hwIn_mem hwIn_ind)
  let wLeft : Fin (d₀ - d₀') → (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ) :=
    Classical.choose (extend_indep_to_basis (U := LinearMap.range (eThetaCMat inp α).toLin') hfinW hwIn_mem hwIn_ind)
  have hwLeft_mem : ∀ a, wLeft a ∈ LinearMap.range (eThetaCMat inp α).toLin' := hExtW.1
  have hwAll_ind : LinearIndependent ℂ (Sum.elim wLeft wIn) := hExtW.2
  let eWθ : (Fin (d₀ - d₀') ⊕ Fin d₀') ≃ Fin d₀ :=
    finSumFinEquiv.trans (finCongr (by omega : (d₀ - d₀') + d₀' = d₀))
  let Wθ_mat : Matrix (Fin d₀) (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ :=
    mProjKSNWθMat (cycPsi p₀q).length d₀ (enumN1Vecs inp.ops inp.qMat).length Wθ α
  let Wθ_reidx : Matrix (Fin (d₀ - d₀') ⊕ Fin d₀')
      (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ :=
    fun x u => Wθ_mat (eWθ x) u
  have hW_mat_eq : ∀ (a : Fin d₀) (u : Fin (enumN1Vecs inp.ops inp.qMat).length),
      Wθ_mat a u = polyEvalC ((Wθ[a.cast hW_len.symm].getD u.1 []).map fun z : ℤ => (z : ℚ)) α := by
    intro a u
    have h1 := polyEvalC_wTheta_eq inp hv.toValidOrth2fQuad α (a.cast hW_len.symm) u
    change mProjKSNWθMat (cycPsi p₀q).length Wθ.length _ Wθ α (a.cast hW_len.symm) u = _ at h1
    rw [← h1]
    simp only [Wθ_mat, mProjKSNWθMat]; rfl
  have hW_reidx_ind : LinearIndependent ℂ (fun x => Wθ_reidx x) := by
    have heq : (fun x => Wθ_reidx x) = (fun a : Fin Wθ.length => fun u =>
        polyEvalC ((Wθ[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α) ∘ (eWθ.trans (finCongr hW_len.symm)) := by
      ext x u; exact hW_mat_eq (eWθ x) u
    rw [heq]
    exact hW_ind.comp _ (eWθ.trans (finCongr hW_len.symm)).injective
  have hW_reidx_span : Submodule.span ℂ (Set.range (fun x => Wθ_reidx x)) =
      LinearMap.range (eThetaCMat inp α).toLin' := by
    have hr : Set.range (fun x => Wθ_reidx x) = Set.range (fun a : Fin Wθ.length => fun u =>
        polyEvalC ((Wθ[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α) := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨x, rfl⟩; refine ⟨(eWθ x).cast hW_len.symm, ?_⟩; ext u; exact (hW_mat_eq (eWθ x) u).symm
      · rintro ⟨a, rfl⟩; refine ⟨eWθ.symm (a.cast hW_len), ?_⟩
        ext u; rw [show Wθ_reidx (eWθ.symm (a.cast hW_len)) u = Wθ_mat (a.cast hW_len) u by
          simp [Wθ_reidx], hW_mat_eq]; rfl
    rw [hr]
    exact hW_span
  have hL_W_ex := thm32_basis_change_sum hW_reidx_ind hW_reidx_span hwAll_ind
    (Sum.rec hwLeft_mem hwIn_mem)
  exact
    { hd₀'_le := hd0_le
      w'_row := w'_row
      hw'_eq := fun _ _ => rfl
      hw'_ind := hw'_ind
      hw'_span := hw'_span
      wIn := wIn
      hwIn_def := fun _ => rfl
      wLeft := wLeft
      hwLeft_mem := hwLeft_mem
      hwAll_ind := hwAll_ind
      eWθ := eWθ
      Wθ_mat := Wθ_mat
      hWθ_mat_def := rfl
      L_W := Classical.choose hL_W_ex
      hL_W_det := (Classical.choose_spec hL_W_ex).1
      hL_W_eq := (Classical.choose_spec hL_W_ex).2 }

private structure Thm32VExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : 3 ≤ inp.m₀)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hv' : ValidOrth2fGeomInput d.inp') where
  hdS'_le : (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat ≤ (orthDS inp.m₀ inp.q inp.ε).toNat
  v'_row : Fin (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat → (Fin d.inp'.sReps.length → ℂ)
  hv'_eq : ∀ b s', v'_row b s' =
    mProjVSMat (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat d.inp'.sReps.length (buildVSBlock d.inp') b s'
  hv'_ind : LinearIndependent ℂ v'_row
  hv'_span : Submodule.span ℂ (Set.range v'_row) = LinearMap.range (thm32PSMat d.inp').toLin'
  vIn : Fin (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat → (Fin inp.sReps.length → ℂ)
  hvIn_def : ∀ b, vIn b = d.liftVS hm3 (v'_row b)
  vLeft : Fin ((orthDS inp.m₀ inp.q inp.ε).toNat -
      (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) → (Fin inp.sReps.length → ℂ)
  hvLeft_mem : ∀ b, vLeft b ∈ LinearMap.range (thm32PSMat inp).toLin'
  hvAll_ind : LinearIndependent ℂ (Sum.elim vLeft vIn)
  eVS : (Fin ((orthDS inp.m₀ inp.q inp.ε).toNat -
      (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ≃
    Fin (orthDS inp.m₀ inp.q inp.ε).toNat
  VS_mat : Matrix (Fin (orthDS inp.m₀ inp.q inp.ε).toNat) (Fin inp.sReps.length) ℂ
  hVS_mat_def : VS_mat = mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length (buildVSBlock inp)
  L_V : Matrix (Fin ((orthDS inp.m₀ inp.q inp.ε).toNat -
      (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat)
    (Fin ((orthDS inp.m₀ inp.q inp.ε).toNat -
      (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ℂ
  hL_V_det : L_V.det ≠ 0
  hL_V_eq : Matrix.of (Sum.elim vLeft vIn) = L_V * Matrix.of (fun x s => VS_mat (eVS x) s)

private noncomputable def buildThm32VExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : 3 ≤ inp.m₀)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hv' : ValidOrth2fGeomInput d.inp') :
    Thm32VExt inp hv hF hm3 d hv' := by
  obtain ⟨_, hVS'_len, _, _, hVS'_ind, hVS'_span⟩ := hv'.b1_vs_srg_spec
  let VS' := buildVSBlock d.inp'
  let dS' := (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  let VS'_mat : Matrix (Fin dS') (Fin d.inp'.sReps.length) ℂ :=
    mProjVSMat dS' d.inp'.sReps.length VS'
  let v'_row : Fin dS' → (Fin d.inp'.sReps.length → ℂ) := fun b s' => VS'_mat b s'
  have hV'_mat_eq : ∀ (b : Fin dS') (s' : Fin d.inp'.sReps.length),
      v'_row b s' = ((VS'[b.cast hVS'_len.symm].getD s'.1 0 : ℤ) : ℂ) := fun b s' => by
    dsimp only [v'_row, VS'_mat, mProjVSMat]
    rw [List.getD_eq_getElem?_getD (l := VS'),
      List.getElem?_eq_getElem (show b.1 < VS'.length from by rw [hVS'_len]; exact b.2),
      Option.getD_some]; rfl
  have hv'_ind : LinearIndependent ℂ v'_row := by
    have heq : v'_row = (fun a : Fin VS'.length => fun s' =>
        ((VS'[a].getD s'.1 0 : ℤ) : ℂ)) ∘ Fin.cast hVS'_len.symm := by
      ext b s'; exact hV'_mat_eq b s'
    rw [heq]
    exact hVS'_ind.comp _ (Fin.cast_injective hVS'_len.symm)
  have hv'_span : Submodule.span ℂ (Set.range v'_row) = LinearMap.range (thm32PSMat d.inp').toLin' := by
    have hr : Set.range v'_row = Set.range (fun a : Fin VS'.length => fun s' =>
        ((VS'[a].getD s'.1 0 : ℤ) : ℂ)) := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨b, rfl⟩; refine ⟨b.cast hVS'_len.symm, ?_⟩; ext s'; exact (hV'_mat_eq b s').symm
      · rintro ⟨a, rfl⟩; refine ⟨a.cast hVS'_len, ?_⟩; ext s'; exact hV'_mat_eq (a.cast hVS'_len) s'
    rw [hr]
    exact hVS'_span
  let vIn : Fin dS' → (Fin inp.sReps.length → ℂ) := fun b => d.liftVS hm3 (v'_row b)
  have hvIn_mem : ∀ b, vIn b ∈ LinearMap.range (thm32PSMat inp).toLin' := fun b => by
    have hmem : v'_row b ∈ LinearMap.range (thm32PSMat d.inp').toLin' :=
      hv'_span ▸ Submodule.subset_span ⟨b, rfl⟩
    exact liftVS_range_PS_mem_range_PS hv hF d hm3 hv' hmem
  have hvIn_ind : LinearIndependent ℂ vIn := by
    have hcomp : vIn = d.liftVS_linear hm3 ∘ v'_row := rfl
    rw [hcomp]
    exact hv'_ind.map' (d.liftVS_linear hm3) (LinearMap.ker_eq_bot.2 (d.liftVS_injective hm3))
  obtain ⟨_, hVS_len, _, _, hVS_ind, hVS_span⟩ := hv.b1_vs_srg_spec
  let VS := buildVSBlock inp
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  have hfinV_eq : Module.finrank ℂ (LinearMap.range (thm32PSMat inp).toLin') = dS := by
    rw [thm32PSMat_def inp, ← hVS_span, finrank_span_eq_card hVS_ind, Fintype.card_fin, hVS_len]
  have hdS_le : dS' ≤ dS := by
    have hsub : LinearIndependent ℂ
        (fun b : Fin dS' => (⟨vIn b, hvIn_mem b⟩ : LinearMap.range (thm32PSMat inp).toLin')) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      refine Fintype.linearIndependent_iff.1 hvIn_ind c ?_
      ext s
      have hs := congrArg (fun x : LinearMap.range (thm32PSMat inp).toLin' => x.1 s) hc
      simpa using hs
    simpa [Fintype.card_fin, hfinV_eq] using hsub.fintype_card_le_finrank
  have hfinV : Module.finrank ℂ (LinearMap.range (thm32PSMat inp).toLin') = (dS - dS') + dS' := by
    rw [hfinV_eq]; omega
  have hExtV := Classical.choose_spec
    (extend_indep_to_basis (U := LinearMap.range (thm32PSMat inp).toLin') hfinV hvIn_mem hvIn_ind)
  let vLeft : Fin (dS - dS') → (Fin inp.sReps.length → ℂ) :=
    Classical.choose (extend_indep_to_basis (U := LinearMap.range (thm32PSMat inp).toLin') hfinV hvIn_mem hvIn_ind)
  have hvLeft_mem : ∀ b, vLeft b ∈ LinearMap.range (thm32PSMat inp).toLin' := hExtV.1
  have hvAll_ind : LinearIndependent ℂ (Sum.elim vLeft vIn) := hExtV.2
  let eVS : (Fin (dS - dS') ⊕ Fin dS') ≃ Fin dS :=
    finSumFinEquiv.trans (finCongr (by omega : (dS - dS') + dS' = dS))
  let VS_mat : Matrix (Fin dS) (Fin inp.sReps.length) ℂ :=
    mProjVSMat dS inp.sReps.length VS
  let VS_reidx : Matrix (Fin (dS - dS') ⊕ Fin dS') (Fin inp.sReps.length) ℂ :=
    fun x s => VS_mat (eVS x) s
  have hV_mat_eq : ∀ (a : Fin dS) (s : Fin inp.sReps.length),
      VS_mat a s = ((VS[a.cast hVS_len.symm].getD s.1 0 : ℤ) : ℂ) := fun a s => by
    dsimp only [VS_mat, mProjVSMat]
    rw [List.getD_eq_getElem?_getD (l := VS),
      List.getElem?_eq_getElem (show a.1 < VS.length from by rw [hVS_len]; exact a.2),
      Option.getD_some]; rfl
  have hV_reidx_ind : LinearIndependent ℂ (fun x => VS_reidx x) := by
    have heq : (fun x => VS_reidx x) = (fun a : Fin VS.length => fun s =>
        ((VS[a].getD s.1 0 : ℤ) : ℂ)) ∘ (eVS.trans (finCongr hVS_len.symm)) := by
      ext x s; exact hV_mat_eq (eVS x) s
    rw [heq]
    exact hVS_ind.comp _ (eVS.trans (finCongr hVS_len.symm)).injective
  have hV_reidx_span : Submodule.span ℂ (Set.range (fun x => VS_reidx x)) =
      LinearMap.range (thm32PSMat inp).toLin' := by
    have hr : Set.range (fun x => VS_reidx x) = Set.range (fun a : Fin VS.length => fun s =>
        ((VS[a].getD s.1 0 : ℤ) : ℂ)) := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨x, rfl⟩; refine ⟨(eVS x).cast hVS_len.symm, ?_⟩; ext s; exact (hV_mat_eq (eVS x) s).symm
      · rintro ⟨a, rfl⟩; refine ⟨eVS.symm (a.cast hVS_len), ?_⟩
        ext s
        change VS_mat (eVS (eVS.symm (a.cast hVS_len))) s = _
        rw [eVS.apply_symm_apply]
        exact hV_mat_eq (a.cast hVS_len) s
    rw [hr]
    exact hVS_span
  have hL_V_ex := thm32_basis_change_sum hV_reidx_ind hV_reidx_span hvAll_ind
    (Sum.rec hvLeft_mem hvIn_mem)
  exact
    { hdS'_le := hdS_le
      v'_row := v'_row
      hv'_eq := fun _ _ => rfl
      hv'_ind := hv'_ind
      hv'_span := hv'_span
      vIn := vIn
      hvIn_def := fun _ => rfl
      vLeft := vLeft
      hvLeft_mem := hvLeft_mem
      hvAll_ind := hvAll_ind
      eVS := eVS
      VS_mat := VS_mat
      hVS_mat_def := rfl
      L_V := Classical.choose hL_V_ex
      hL_V_det := (Classical.choose_spec hL_V_ex).1
      hL_V_eq := (Classical.choose_spec hL_V_ex).2 }

private lemma thm32_hcol_Wθ {inp : Orth2fGeomInput} {hv : ValidOrth2fGeomInput inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] {hm3 : 3 ≤ inp.m₀}
    {α : ℂ} {hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime}
    {hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF} {hv' : ValidOrth2fGeomInput d.inp'}
    (W : Thm32WExt inp hv hF hm3 hp₀ hα d hv')
    (x : Fin inp.sReps.length → ℂ)
    (s : Fin inp.sReps.length)
    (z : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let L_W' : Matrix (Fin d₀) (Fin d₀) ℂ := Matrix.reindex W.eWθ W.eWθ W.L_Wᵀ
    (∑ a : Fin d₀, (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) s a *
        L_W' a (W.eWθ z)) =
      (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ Sum.elim W.wLeft W.wIn z) s := by
  intro d₀ L_W'
  have h1 : ∀ y, L_W' (W.eWθ y) (W.eWθ z) = W.L_W z y := fun y => by
    simp [L_W', Matrix.reindex_apply]
  have hmul_row : ∀ y,
      (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) s (W.eWθ y) =
        ∑ w, mProjKSNOp (HypSplitData.ksnTransvAct inp) x s w * W.Wθ_mat (W.eWθ y) w := fun y => by
    simp [Matrix.mul_apply]
  calc (∑ a : Fin d₀, (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) s a *
        L_W' a (W.eWθ z))
      = ∑ y, (∑ w, mProjKSNOp (HypSplitData.ksnTransvAct inp) x s w * W.Wθ_mat (W.eWθ y) w) *
          W.L_W z y := by
          rw [← Fintype.sum_equiv W.eWθ _ _ (fun _ => rfl)]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hmul_row, h1]
    _ = ∑ w, mProjKSNOp (HypSplitData.ksnTransvAct inp) x s w *
          (∑ y, W.L_W z y * W.Wθ_mat (W.eWθ y) w) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    _ = (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ Sum.elim W.wLeft W.wIn z) s := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hw := congrFun (congrFun W.hL_W_eq z) w
          change Sum.elim W.wLeft W.wIn z w = ∑ y, W.L_W z y * W.Wθ_mat (W.eWθ y) w at hw
          rw [← hw]

private lemma thm32_hcol_VS {inp : Orth2fGeomInput} {hv : ValidOrth2fGeomInput inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] {hm3 : 3 ≤ inp.m₀}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF} {hv' : ValidOrth2fGeomInput d.inp'}
    (V : Thm32VExt inp hv hF hm3 d hv')
    (x : Fin inp.sReps.length → ℂ)
    (s : Fin inp.sReps.length)
    (z : Fin ((orthDS inp.m₀ inp.q inp.ε).toNat - (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) :
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let L_V' : Matrix (Fin dS) (Fin dS) ℂ := Matrix.reindex V.eVS V.eVS V.L_Vᵀ
    (∑ b : Fin dS, (Matrix.diagonal x * V.VS_matᵀ) s b * L_V' b (V.eVS z)) =
      x s * Sum.elim V.vLeft V.vIn z s := by
  intro dS L_V'
  have h1 : ∀ y, L_V' (V.eVS y) (V.eVS z) = V.L_V z y := fun y => by
    simp [L_V', Matrix.reindex_apply]
  have hmul_row : ∀ y, (Matrix.diagonal x * V.VS_matᵀ) s (V.eVS y) = x s * V.VS_mat (V.eVS y) s :=
    fun y => by
      simp [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]
  calc (∑ b : Fin dS, (Matrix.diagonal x * V.VS_matᵀ) s b * L_V' b (V.eVS z))
      = ∑ y, (x s * V.VS_mat (V.eVS y) s) * V.L_V z y := by
          rw [← Fintype.sum_equiv V.eVS _ _ (fun _ => rfl)]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hmul_row, h1]
    _ = x s * (∑ y, V.L_V z y * V.VS_mat (V.eVS y) s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    _ = x s * Sum.elim V.vLeft V.vIn z s := by
          have hv_row := congrFun (congrFun V.hL_V_eq z) s
          change Sum.elim V.vLeft V.vIn z s = ∑ y, V.L_V z y * V.VS_mat (V.eVS y) s at hv_row
          rw [← hv_row]

private lemma thm32_hdecomp {inp : Orth2fGeomInput} {hv : ValidOrth2fGeomInput inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] {hm3 : 3 ≤ inp.m₀}
    {α : ℂ} {hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime}
    {hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF} {hv' : ValidOrth2fGeomInput d.inp'}
    (R : Thm32RowExt inp hv hF hm3 d hv')
    (W : Thm32WExt inp hv hF hm3 hp₀ hα d hv')
    (V : Thm32VExt inp hv hF hm3 d hv')
    (eColLeft : (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
      Fin ((orthDS inp.m₀ inp.q inp.ε).toNat - (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat)) ≃ Fin (R.D - R.D'))
    (eColTarget : (Fin (R.D - R.D') ⊕
      (Fin (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat ⊕ Fin (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat)) ≃
      Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat))
    (heColTarget : ∀ c, eColTarget c =
      (Equiv.sumCongr W.eWθ V.eVS).trans finSumFinEquiv (match c with
        | .inl l => match eColLeft.symm l with
          | .inl a => Sum.inl (Sum.inl a)
          | .inr b => Sum.inr (Sum.inl b)
        | .inr (.inl j) => Sum.inl (Sum.inr j)
        | .inr (.inr b) => Sum.inr (Sum.inr b)))
    (x : Fin inp.sReps.length → ℂ) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let d₀' := (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
    let dS' := (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
    let colLeft : Fin (R.D - R.D') → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ) :=
      fun l x' => match eColLeft.symm l with
        | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp) x' *ᵥ W.wLeft a
        | .inr b => fun s => x' s * V.vLeft b s
    let colBot : (Fin d₀' ⊕ Fin dS') → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ) :=
      fun c x' => match c with
        | .inl j => mProjKSNOp (HypSplitData.ksnTransvAct inp) x' *ᵥ W.wIn j
        | .inr b => fun s => x' s * V.vIn b s
    let M := mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
      (mProjB1Mat (d₀ + dS) inp.sReps.length (buildB1Block inp)) W.Wθ_mat V.VS_mat x
    ∃ P_col : Matrix (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS'))
        (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) ℂ,
      R.P_row * M.submatrix (R.eIdx.trans (finCongr R.hD_eq)) eColTarget * P_col =
        Matrix.fromBlocks
          (fun i l => R.bTop i ⬝ᵥ colLeft l x)
          (fun i c => R.bTop i ⬝ᵥ colBot c x)
          (fun r l => R.bBot r ⬝ᵥ colLeft l x)
          (fun r c => R.bBot r ⬝ᵥ colBot c x) := by
  intro d₀ dS d₀' dS' colLeft colBot M
  let eCol3 : (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) ≃
      ((Fin (d₀ - d₀') ⊕ Fin d₀') ⊕ (Fin (dS - dS') ⊕ Fin dS')) :=
    { toFun := fun c => match c with
        | .inl l => match eColLeft.symm l with
          | .inl a => Sum.inl (Sum.inl a)
          | .inr b => Sum.inr (Sum.inl b)
        | .inr (.inl j) => Sum.inl (Sum.inr j)
        | .inr (.inr b) => Sum.inr (Sum.inr b)
      invFun := fun c => match c with
        | .inl (.inl a) => Sum.inl (eColLeft (Sum.inl a))
        | .inl (.inr j) => Sum.inr (Sum.inl j)
        | .inr (.inl b) => Sum.inl (eColLeft (Sum.inr b))
        | .inr (.inr b) => Sum.inr (Sum.inr b)
      left_inv := fun c => by
        rcases c with l | (j | b)
        · cases h : eColLeft.symm l with
          | inl a => dsimp only; rw [h]; dsimp only; rw [← h, eColLeft.apply_symm_apply]
          | inr b => dsimp only; rw [h]; dsimp only; rw [← h, eColLeft.apply_symm_apply]
        · rfl
        · rfl
      right_inv := fun c => by rcases c with (a | j) | (b | b) <;> simp }
  let L_W' : Matrix (Fin d₀) (Fin d₀) ℂ := Matrix.reindex W.eWθ W.eWθ W.L_Wᵀ
  let L_V' : Matrix (Fin dS) (Fin dS) ℂ := Matrix.reindex V.eVS V.eVS V.L_Vᵀ
  let P_mid : Matrix (Fin d₀ ⊕ Fin dS) (Fin d₀ ⊕ Fin dS) ℂ := Matrix.fromBlocks L_W' 0 0 L_V'
  let τ : (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) ≃ (Fin d₀ ⊕ Fin dS) :=
    eColTarget.trans finSumFinEquiv.symm
  let σ : (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) ≃ (Fin d₀ ⊕ Fin dS) :=
    eCol3.trans (Equiv.sumCongr W.eWθ V.eVS)
  let P_col : Matrix (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS'))
      (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) ℂ := P_mid.submatrix τ σ
  refine ⟨P_col, ?_⟩
  let B₁ := buildB1Block inp
  let B₁_reidx : Matrix (Fin (R.D - R.D') ⊕ Fin ((R.D' - 1) + 1)) (Fin inp.sReps.length) ℂ :=
    fun r s => mProjB1Mat R.D inp.sReps.length B₁ (R.eIdx r) s
  let rightCols : Matrix (Fin inp.sReps.length) (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) ℂ :=
    fun s c => match c with
      | .inl l => colLeft l x s
      | .inr b => colBot b x s
  have hB1_row_cast : ∀ (r : Fin (R.D - R.D') ⊕ Fin ((R.D' - 1) + 1)) (s : Fin inp.sReps.length),
      mProjB1Mat (d₀ + dS) inp.sReps.length B₁ ((R.eIdx.trans (finCongr R.hD_eq)) r) s =
        B₁_reidx r s := fun _ _ => rfl
  have hcol_Wθ_sum : ∀ r z,
      (∑ i : Fin d₀, ((mProjB1Mat (d₀ + dS) inp.sReps.length B₁ *
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) :
            Matrix (Fin (d₀ + dS)) (Fin d₀) ℂ)) ((R.eIdx.trans (finCongr R.hD_eq)) r) i *
          L_W' i (W.eWθ z)) =
        ∑ s : Fin inp.sReps.length, B₁_reidx r s *
          (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ Sum.elim W.wLeft W.wIn z) s := fun r z => by
    calc (∑ i : Fin d₀, ((mProjB1Mat (d₀ + dS) inp.sReps.length B₁ *
          (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) :
            Matrix (Fin (d₀ + dS)) (Fin d₀) ℂ)) ((R.eIdx.trans (finCongr R.hD_eq)) r) i *
          L_W' i (W.eWθ z))
        = ∑ i : Fin d₀, (∑ s : Fin inp.sReps.length, B₁_reidx r s *
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) s i) *
            L_W' i (W.eWθ z) := by
          refine Finset.sum_congr rfl fun i _ => rfl
      _ = ∑ s : Fin inp.sReps.length, B₁_reidx r s *
            ∑ i : Fin d₀, (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) s i *
              L_W' i (W.eWθ z) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ s : Fin inp.sReps.length, B₁_reidx r s *
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ Sum.elim W.wLeft W.wIn z) s :=
            Finset.sum_congr rfl fun s _ => by rw [thm32_hcol_Wθ W x s z]
  have hcol_VS_sum : ∀ r z,
      (∑ i : Fin dS, ((mProjB1Mat (d₀ + dS) inp.sReps.length B₁ *
            (Matrix.diagonal x * V.VS_matᵀ) : Matrix (Fin (d₀ + dS)) (Fin dS) ℂ))
            ((R.eIdx.trans (finCongr R.hD_eq)) r) i * L_V' i (V.eVS z)) =
        ∑ s : Fin inp.sReps.length, B₁_reidx r s * (x s * Sum.elim V.vLeft V.vIn z s) := fun r z => by
    calc (∑ i : Fin dS, ((mProjB1Mat (d₀ + dS) inp.sReps.length B₁ *
          (Matrix.diagonal x * V.VS_matᵀ) : Matrix (Fin (d₀ + dS)) (Fin dS) ℂ))
            ((R.eIdx.trans (finCongr R.hD_eq)) r) i * L_V' i (V.eVS z))
        = ∑ i : Fin dS, (∑ s : Fin inp.sReps.length, B₁_reidx r s *
            (Matrix.diagonal x * V.VS_matᵀ) s i) * L_V' i (V.eVS z) := by
          refine Finset.sum_congr rfl fun i _ => rfl
      _ = ∑ s : Fin inp.sReps.length, B₁_reidx r s *
            ∑ i : Fin dS, (Matrix.diagonal x * V.VS_matᵀ) s i * L_V' i (V.eVS z) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ s : Fin inp.sReps.length, B₁_reidx r s * (x s * Sum.elim V.vLeft V.vIn z s) :=
            Finset.sum_congr rfl fun s _ => by rw [thm32_hcol_VS V x s z]
  have hM_col : M.submatrix (R.eIdx.trans (finCongr R.hD_eq)) eColTarget * P_col =
      B₁_reidx * rightCols := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv τ (fun k => M ((R.eIdx.trans (finCongr R.hD_eq)) r) (eColTarget k) * P_col k c)
      (fun p => M ((R.eIdx.trans (finCongr R.hD_eq)) r) (finSumFinEquiv p) * P_mid p (σ c))
      (fun k => by simp [τ, P_col])]
    have hM_entry : ∀ p : Fin d₀ ⊕ Fin dS,
        M ((R.eIdx.trans (finCongr R.hD_eq)) r) (finSumFinEquiv p) = match p with
          | .inl a => ((mProjB1Mat (d₀ + dS) inp.sReps.length B₁ *
              (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) :
                Matrix (Fin (d₀ + dS)) (Fin d₀) ℂ)) ((R.eIdx.trans (finCongr R.hD_eq)) r) a
          | .inr b => ((mProjB1Mat (d₀ + dS) inp.sReps.length B₁ *
              (Matrix.diagonal x * V.VS_matᵀ) :
                Matrix (Fin (d₀ + dS)) (Fin dS) ℂ)) ((R.eIdx.trans (finCongr R.hD_eq)) r) b := fun p => by
      dsimp only [M, mProjKSNMatrix]
      rw [Matrix.submatrix_apply, id_eq, finSumFinEquiv.symm_apply_apply]
      rcases p with a | b
      · rw [Matrix.fromCols_apply_inl, Matrix.mul_assoc]; simp only [Matrix.mul_apply]; rfl
      · rw [Matrix.fromCols_apply_inr, Matrix.mul_assoc]; simp only [Matrix.mul_apply]; rfl
    simp_rw [hM_entry, Fintype.sum_sum_type]
    rcases hc : c with l | (j | b)
    · rcases hl : eColLeft.symm l with a | b
      · have hσ : σ (Sum.inl l) = Sum.inl (W.eWθ (Sum.inl a)) := by
          simp [σ, eCol3, hl]
        simp only [hσ, P_mid, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        rw [hcol_Wθ_sum r (Sum.inl a)]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [rightCols, colLeft, hl]
      · have hσ : σ (Sum.inl l) = Sum.inr (V.eVS (Sum.inl b)) := by
          simp [σ, eCol3, hl]
        simp only [hσ, P_mid, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        rw [hcol_VS_sum r (Sum.inl b)]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [rightCols, colLeft, hl]
    · have hσ : σ (Sum.inr (Sum.inl j)) = Sum.inl (W.eWθ (Sum.inr j)) := by
        simp [σ, eCol3]
      simp only [hσ, P_mid, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hcol_Wθ_sum r (Sum.inr j)]
      simp only [rightCols, colBot, Sum.elim_inr]
    · have hσ : σ (Sum.inr (Sum.inr b)) = Sum.inr (V.eVS (Sum.inr b)) := by
        simp [σ, eCol3]
      simp only [hσ, P_mid, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      rw [hcol_VS_sum r (Sum.inr b)]
      simp only [rightCols, colBot, Sum.elim_inr]
  rw [Matrix.mul_assoc, hM_col, ← Matrix.mul_assoc]
  rw [show R.P_row * B₁_reidx = Matrix.of (Sum.elim R.bTop R.bBot) from R.hP_row_eq.symm]
  ext r c
  rcases r with i | r' <;> rcases c with l | c' <;>
    simp only [Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, rightCols, dotProduct] <;> rfl

private lemma thm32_hA0_det_nonzero {inp : Orth2fGeomInput} {hv : ValidOrth2fGeomInput inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] {hm3 : 3 ≤ inp.m₀}
    {α : ℂ} {hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime}
    {hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF} {hv' : ValidOrth2fGeomInput d.inp'}
    (R : Thm32RowExt inp hv hF hm3 d hv')
    (W : Thm32WExt inp hv hF hm3 hp₀ hα d hv')
    (V : Thm32VExt inp hv hF hm3 d hv')
    (eColLeft : (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat -
          (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) ⊕
        Fin ((orthDS inp.m₀ inp.q inp.ε).toNat -
          (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat)) ≃ Fin (R.D - R.D'))
    (hcolLeft_sOut_bot : ∀ (r : Fin ((R.D' - 1) + 1)) (l : Fin (R.D - R.D')),
      R.bBot r ⬝ᵥ (match eColLeft.symm l with
      | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp)
          (fun s => if d.sOutPred s then (1 : ℂ) else 0) *ᵥ W.wLeft a
      | .inr b => fun s => (if d.sOutPred s then (1 : ℂ) else 0) * V.vLeft b s) = 0) :
    (Matrix.of fun i l => R.bTop i ⬝ᵥ (match eColLeft.symm l with
      | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp)
          (fun s => if d.sOutPred s then (1 : ℂ) else 0) *ᵥ W.wLeft a
      | .inr b => fun s => (if d.sOutPred s then (1 : ℂ) else 0) * V.vLeft b s)).det ≠ 0 := by
  let colLeft : Fin (R.D - R.D') → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ) :=
    fun l x' => match eColLeft.symm l with
      | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp) x' *ᵥ W.wLeft a
      | .inr b => fun s => x' s * V.vLeft b s
  change (Matrix.of fun i l => R.bTop i ⬝ᵥ colLeft l (fun s => if d.sOutPred s then (1 : ℂ) else 0)).det ≠ 0
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let d₀' := (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  let dS' := (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  let B₁ := buildB1Block inp
  let sOutInd : Fin inp.sReps.length → ℂ := fun s => if d.sOutPred s then 1 else 0
  let A₀ : Matrix (Fin (R.D - R.D')) (Fin (R.D - R.D')) ℂ :=
    fun i l => R.bTop i ⬝ᵥ colLeft l sOutInd
  obtain ⟨hB1_len, _, hB1_ind, hB1_span, _, _⟩ := hv.b1_vs_srg_spec
  have hfinKer : Module.finrank ℂ (LinearMap.ker (thm32PSMat inp).toLin') =
      (R.D - R.D') + ((R.D' - 1) + 1) := by
    have hfin : Module.finrank ℂ (LinearMap.ker (thm32PSMat inp).toLin') = B₁.length := by
      rw [thm32PSMat_def inp, ← hB1_span, finrank_span_eq_card hB1_ind, Fintype.card_fin]
    rw [hfin, hB1_len, ← R.hD_eq]
    have h1 := R.hD'_pos; have h2 := R.hD'_le
    omega
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  rcases hdet with ⟨c, hc_nz, hc0⟩
  apply hc_nz
  let y_part : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ :=
    ∑ l : Fin (R.D - R.D'), match eColLeft.symm l with
      | .inl a => c l • W.wLeft a
      | .inr _ => 0
  let z_part : Fin inp.sReps.length → ℂ :=
    ∑ l : Fin (R.D - R.D'), match eColLeft.symm l with
      | .inl _ => 0
      | .inr b => c l • V.vLeft b
  have hy_mem : y_part ∈ LinearMap.range (eThetaCMat inp α).toLin' :=
    Submodule.sum_mem _ fun l _ => by
      rcases eColLeft.symm l with a | b
      · exact Submodule.smul_mem _ _ (W.hwLeft_mem a)
      · exact Submodule.zero_mem _
  have hz_mem : z_part ∈ vSubspace inp := by
    rw [← mem_range_PS_iff_mem_vSubspace hv]
    refine Submodule.sum_mem _ fun l _ => ?_
    rcases eColLeft.symm l with a | b
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (V.hvLeft_mem b)
  let u : Fin inp.sReps.length → ℂ :=
    mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ y_part +
      fun s => sOutInd s * z_part s
  have hu_eq : u = ∑ l : Fin (R.D - R.D'), c l • colLeft l sOutInd := by
    ext s
    have hy_s : (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ y_part) s =
        ∑ l : Fin (R.D - R.D'), match eColLeft.symm l with
          | .inl a => c l * (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ W.wLeft a) s
          | .inr _ => 0 := by
      let f : Fin (R.D - R.D') → (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ) :=
        fun l => match eColLeft.symm l with
          | .inl a => c l • W.wLeft a
          | .inr _ => 0
      change (∑ x, mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd s x * (∑ l, f l) x) = _
      simp only [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases hl : eColLeft.symm l with a | b
      · have hfl : f l = c l • W.wLeft a := by simp [f, hl]
        rw [hfl]
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      · have hfl : f l = 0 := by simp [f, hl]
        rw [hfl]; simp
    have hz_s : sOutInd s * z_part s =
        ∑ l : Fin (R.D - R.D'), match eColLeft.symm l with
          | .inl _ => 0
          | .inr b => c l * (sOutInd s * V.vLeft b s) := by
      simp only [z_part, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases hl : eColLeft.symm l with a | b <;> simp [hl, mul_left_comm]
    change (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ y_part) s +
        sOutInd s * z_part s = _
    rw [hy_s, hz_s, ← Finset.sum_add_distrib]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [colLeft]
    rcases hl : eColLeft.symm l with a | b <;> simp
  have hbTop_u : ∀ i : Fin (R.D - R.D'), R.bTop i ⬝ᵥ u = 0 := fun i => by
    have hi := congrFun hc0 i
    simp only [A₀, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [hu_eq]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← hi]
    simp only [Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by
      dsimp only [sOutInd]; ring
  have hbBot_u : ∀ r : Fin ((R.D' - 1) + 1), R.bBot r ⬝ᵥ u = 0 := fun r => by
    rw [hu_eq]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [show (∑ x, R.bBot r x * (c l * colLeft l sOutInd x)) =
        c l * (R.bBot r ⬝ᵥ colLeft l sOutInd) from by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
    rw [hcolLeft_sOut_bot r l, mul_zero]
  have hB1_u : (mProjB1Mat B₁.length inp.sReps.length B₁) *ᵥ u = 0 := by
    ext i
    have hmem : (fun j : Fin inp.sReps.length => ((B₁[i].getD j.1 0 : ℤ) : ℂ)) ∈
        LinearMap.ker (thm32PSMat inp).toLin' := hB1_span ▸ Submodule.subset_span ⟨i, rfl⟩
    have hspan_row : LinearMap.ker (thm32PSMat inp).toLin' =
        Submodule.span ℂ (Set.range (Sum.elim R.bTop R.bBot)) := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact Sum.rec R.hbTop_mem R.hbBot_mem r
      · rw [finrank_span_eq_card R.hRow_ind, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
          hfinKer]
    rw [hspan_row, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨coeff, hcoeff⟩ := hmem
    change ∑ j : Fin inp.sReps.length, ((B₁.getD i.1 []).getD j.1 0 : ℂ) * u j = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
    have hdot : (fun j : Fin inp.sReps.length => ((B₁[i].getD j.1 0 : ℤ) : ℂ)) ⬝ᵥ u = 0 := by
      rw [← hcoeff]
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hdot_r : Sum.elim R.bTop R.bBot r ⬝ᵥ u = 0 := Sum.rec hbTop_u hbBot_u r
      calc (∑ x, (coeff r * Sum.elim R.bTop R.bBot r x) * u x)
          = coeff r * (Sum.elim R.bTop R.bBot r ⬝ᵥ u) := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [hdot_r, mul_zero]
    exact hdot
  have hu_vSub : u ∈ vSubspace inp := by
    rw [← ker_buildB1Mat_eq_vSubspace hv, LinearMap.mem_ker, Matrix.toLin'_apply]
    exact hB1_u
  obtain ⟨⟨y', hy', hy'_eq⟩, ⟨z', hz', hz'_eq⟩⟩ :=
    thm32_ker_Mproj_1SOut d hm3 hp₀ hα hy_mem hz_mem hu_vSub
  have hz'_in : z' ∈ Submodule.span ℂ (Set.range V.v'_row) := by
    have hv'_rng := V.hv'_span
    rw [thm32PSMat_def d.inp'] at hv'_rng
    rw [hv'_rng]
    have hmem := mem_range_PS_iff_mem_vSubspace hv'
    dsimp only [rSC, s2C] at hmem
    rw [hmem]
    exact hz'
  rw [Submodule.mem_span_range_iff_exists_fun] at hz'_in
  obtain ⟨e_coeff, he_coeff⟩ := hz'_in
  have hz_diff : (∑ b : Fin (dS - dS'), c (eColLeft (Sum.inr b)) • V.vLeft b) -
      ∑ k : Fin dS', e_coeff k • V.vIn k = 0 := by
    have hz1 : z_part = ∑ b, c (eColLeft (Sum.inr b)) • V.vLeft b := by
      ext s
      simp only [z_part, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_equiv eColLeft.symm _
        (fun x => match x with | .inl _ => (0 : ℂ) | .inr b' => c (eColLeft (.inr b')) * V.vLeft b' s)
        (fun l => by
          rcases h : eColLeft.symm l with a | b'
          · simp [h]
          · have hl : eColLeft (Sum.inr b') = l := by rw [← h, eColLeft.apply_symm_apply]
            simp [h, hl])]
      rw [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add]
    have hz2 : d.liftVS hm3 z' = ∑ k, e_coeff k • V.vIn k := by
      rw [← he_coeff]
      change d.liftVS_linear hm3 (∑ k, e_coeff k • V.v'_row k) = _
      simp only [map_sum, map_smul]
      simp_rw [V.hvIn_def]
      rfl
    rw [← hz1, ← hz'_eq, hz2, sub_self]
  have hc_inr := Fintype.linearIndependent_iff.1 V.hvAll_ind
    (Sum.elim (fun b => c (eColLeft (Sum.inr b))) (fun k => -e_coeff k)) (by
      rw [Fintype.sum_sum_type]
      simpa [sub_eq_add_neg, neg_smul, Finset.sum_neg_distrib] using hz_diff)
  let w'd : Fin d₀' → (Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length → ℂ) := fun j => W.w'_row j
  have hy'_in : y' ∈ Submodule.span ℂ (Set.range w'd) := by
    have hsp : Submodule.span ℂ (Set.range w'd) = LinearMap.range (eThetaCMat d.inp' α).toLin' :=
      W.hw'_span
    rw [hsp]; exact hy'
  rw [Submodule.mem_span_range_iff_exists_fun] at hy'_in
  obtain ⟨d_coeff, hd_coeff⟩ := hy'_in
  have hy_diff : (∑ a : Fin (d₀ - d₀'), c (eColLeft (Sum.inl a)) • W.wLeft a) -
      ∑ j : Fin d₀', d_coeff j • W.wIn j = 0 := by
    have hy1 : y_part = ∑ a, c (eColLeft (Sum.inl a)) • W.wLeft a := by
      ext u
      simp only [y_part, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_equiv eColLeft.symm _
        (fun x => match x with | .inl a => c (eColLeft (.inl a)) * W.wLeft a u | .inr _ => (0 : ℂ))
        (fun l => by
          rcases h : eColLeft.symm l with a | b'
          · have hl : eColLeft (Sum.inl a) = l := by rw [← h, eColLeft.apply_symm_apply]
            simp [h, hl]
          · simp [h])]
      rw [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
    have hy2 : d.liftWTheta hm3 y' = ∑ j, d_coeff j • W.wIn j := by
      rw [← hd_coeff]
      change d.liftWTheta_linear hm3 (∑ j, d_coeff j • W.w'_row j) = _
      simp only [map_sum, map_smul]
      simp_rw [W.hwIn_def]
      rfl
    rw [← hy1, ← hy'_eq, hy2, sub_self]
  have hc_all := Fintype.linearIndependent_iff.1 W.hwAll_ind
    (Sum.elim (fun a => c (eColLeft (Sum.inl a))) (fun j => -d_coeff j)) (by
      rw [Fintype.sum_sum_type]
      simpa [sub_eq_add_neg, neg_smul, Finset.sum_neg_distrib] using hy_diff)
  ext l
  rcases hl : eColLeft.symm l with a | b
  · have hl' : l = eColLeft (Sum.inl a) := eColLeft.symm.injective (by simp [hl])
    rw [hl']; exact hc_all (Sum.inl a)
  · have hl' : l = eColLeft (Sum.inr b) := eColLeft.symm.injective (by simp [hl])
    rw [hl']; exact hc_inr (Sum.inl b)

/-- **General Theorem 3.2(1)–(3) Inductive Non-Vanishing Step for `mProjKSNMatrix`**:
for any `ValidOrth2fGeomInput inp` with `3 ≤ inp.m₀` whose induced sub-input `d.inp'` also
satisfies `ValidOrth2fGeomInput`, if `z' : Fin d.inp'.sReps.length → ℂ` satisfies
`det M_{m₀-1}(z') ≠ 0`, then there exists `t ∈ [1, (D - D') + 1]` such that
`det M_{m₀}(t • 1_{S_out} + embedZeroCone d hm3 z') ≠ 0`. -/
private lemma thm32_det_submatrix_ne_zero {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (e₁ e₂ : α ≃ γ) (X : Matrix γ γ ℂ) (hX : X.det ≠ 0) :
    (X.submatrix e₁ e₂).det ≠ 0 := by
  intro hX0
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hX0
  rcases hX0 with ⟨v, hv_nz, hv0⟩
  apply hv_nz
  have hmul0 : X *ᵥ (v ∘ e₂.symm) = 0 := by
    ext i
    have hi := congrFun hv0 (e₁.symm i)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Pi.zero_apply] at hi ⊢
    rw [← Fintype.sum_equiv e₂ (fun j => X i (e₂ j) * v j)
      (fun j => X i j * (v ∘ e₂.symm) j) (fun j => by simp)]
    exact hi
  have h0' := Matrix.eq_zero_of_mulVec_eq_zero hX hmul0
  ext j; have hj := congrFun h0' (e₂ j); simpa using hj

theorem thm32_mProjKSNMatrix_inductive_step (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (hm3 : 3 ≤ inp.m₀) (α : ℂ)
    (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hv' : ValidOrth2fGeomInput d.inp')
    (z' : Fin d.inp'.sReps.length → ℂ)
    (hM' : (mProjKSNMatrix (HypSplitData.ksnTransvAct d.inp')
      (mProjB1Mat ((orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat +
        (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat) d.inp'.sReps.length (buildB1Block d.inp'))
      (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
        (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat (enumN1Vecs inp.ops d.inp'.qMat).length
        ((buildWThetaBlock d.inp').get (buildWThetaBlock_isSome hv'.toValidOrth2fQuad)) α)
      (mProjVSMat (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat d.inp'.sReps.length
        (buildVSBlock d.inp')) z').det ≠ 0) :
    let D := (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat
    let D' := (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat + (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
    ∃ t ∈ Finset.Icc 1 ((D - D') + 1),
      let z : Fin inp.sReps.length → ℂ := fun s =>
        (t : ℂ) * (if d.sOutPred s then 1 else 0) + embedZeroCone d hm3 z' s
      (mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
        (mProjB1Mat D inp.sReps.length (buildB1Block inp))
        (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
          (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length
          ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)) α)
        (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length (buildVSBlock inp)) z).det ≠ 0 := by
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let W := buildThm32WExt inp hv hF hm3 hp₀ hα d hv'
  let V := buildThm32VExt inp hv hF hm3 d hv'
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let d₀' := (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  let dS' := (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  have hD'_le : d₀' + dS' ≤ d₀ + dS := Nat.add_le_add W.hd₀'_le V.hdS'_le
  let R := buildThm32RowExt inp hv hF hm3 d hv' hD'_le
  have hdiff : (d₀ - d₀') + (dS - dS') = R.D - R.D' := by
    have h1 := R.hD_eq; have h2 := R.hD'_eq; have h3 := R.hd₀'_eq; have h4 := R.hdS'_eq
    have h5 := W.hd₀'_le; have h6 := V.hdS'_le
    dsimp only [d₀, dS, d₀', dS'] at h5 h6 ⊢; omega
  let eColLeft : (Fin (d₀ - d₀') ⊕ Fin (dS - dS')) ≃ Fin (R.D - R.D') :=
    finSumFinEquiv.trans (finCongr hdiff)
  let colLeft : Fin (R.D - R.D') → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ) :=
    fun l x' => match eColLeft.symm l with
      | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp) x' *ᵥ W.wLeft a
      | .inr b => fun s => x' s * V.vLeft b s
  let colBot : (Fin d₀' ⊕ Fin dS') → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ) :=
    fun c x' => match c with
      | .inl j => mProjKSNOp (HypSplitData.ksnTransvAct inp) x' *ᵥ W.wIn j
      | .inr b => fun s => x' s * V.vIn b s
  let sOutInd : Fin inp.sReps.length → ℂ := fun s => if d.sOutPred s then 1 else 0
  let z₀ : Fin inp.sReps.length → ℂ := embedZeroCone d hm3 z'
  have hcolLeft_sOut_bot : ∀ (r : Fin ((R.D' - 1) + 1)) (l : Fin (R.D - R.D')),
      R.bBot r ⬝ᵥ colLeft l sOutInd = 0 := fun r l => by
    dsimp only [colLeft]
    rcases eColLeft.symm l with a | b
    · refine Fin.cases ?_ (fun k => ?_) r
      · rw [R.hbBot_def]; exact phi0VecGen_dot_M_sOut_eq_zero hv hF d hm3 hp₀ hα (W.hwLeft_mem a)
      · rw [R.hbBot_def]; exact liftVS_dot_M_sOut_eq_zero hv hF d hm3 (R.hg₀_sum0 k) (W.wLeft a)
    · refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : d.sOutPred s
      · have hu : d.sOutPoint (d.sOutEquiv ⟨s, hs⟩) = s :=
          congrArg Subtype.val (d.sOutEquiv.symm_apply_apply ⟨s, hs⟩)
        have hbot0 : R.bBot r (d.sOutPoint (d.sOutEquiv ⟨s, hs⟩)) = 0 := by
          rw [R.hbBot_def]
          exact Fin.cases (phi0VecGen_out hv hF d _) (fun k => d.liftVS_out hm3 (R.g₀ k) _) r
        rw [← hu, hbot0, zero_mul]
      · simp only [sOutInd, if_neg hs, zero_mul, mul_zero]
  have hA₀_det : (Matrix.of fun i l => R.bTop i ⬝ᵥ colLeft l sOutInd).det ≠ 0 := by
    have h0 := thm32_hA0_det_nonzero R W V eColLeft
      (fun r l => by
        have hr := hcolLeft_sOut_bot r l
        dsimp only [colLeft, sOutInd, d₀, dS, d₀', dS'] at hr ⊢
        rcases h : eColLeft.symm l with a | b
        · try rw [h] at hr
          try rw [h]
          exact hr
        · try rw [h] at hr
          try rw [h]
          exact hr)
    dsimp only [colLeft, sOutInd, d₀, dS, d₀', dS']
    convert h0 using 1
    congr 1
    ext i l
    simp only [Matrix.of_apply]
    congr 1
    rcases h : eColLeft.symm l with a | b <;> simp only [h] <;> rfl
  have hD'_eq1 : (R.D' - 1) + 1 = d₀' + dS' := by
    have h1 := R.hD'_pos; have h2 := R.hD'_eq; have h3 := R.hd₀'_eq; have h4 := R.hdS'_eq; omega
  let eCol' : Fin ((R.D' - 1) + 1) ≃ (Fin d₀' ⊕ Fin dS') :=
    (finCongr hD'_eq1).trans finSumFinEquiv.symm
  let e1U : Fin ((R.D' - 1) + 1) ≃ (Unit ⊕ Fin (R.D' - 1)) :=
    { toFun := Fin.cases (Sum.inl ()) Sum.inr
      invFun := Sum.elim (fun _ => 0) Fin.succ
      left_inv := fun r => Fin.cases rfl (fun _ => rfl) r
      right_inv := fun x => by rcases x with ⟨⟩ | k <;> rfl }
  let M'raw := mProjKSNMatrix (HypSplitData.ksnTransvAct d.inp')
    (mProjB1Mat (d₀' + dS') d.inp'.sReps.length (buildB1Block d.inp'))
    (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀'
      (enumN1Vecs inp.ops d.inp'.qMat).length
      ((buildWThetaBlock d.inp').get (buildWThetaBlock_isSome hv'.toValidOrth2fQuad)) α)
    (mProjVSMat dS' d.inp'.sReps.length (buildVSBlock d.inp')) z'
  let eR0 : (Unit ⊕ Fin (R.D' - 1)) ≃ Fin (d₀' + dS') :=
    R.e'Idx.trans (finCongr (by rw [R.hD'_eq, R.hd₀'_eq, R.hdS'_eq]))
  let M'blk : Matrix (Fin ((R.D' - 1) + 1)) (Fin ((R.D' - 1) + 1)) ℂ :=
    ((R.P'_row * M'raw.submatrix eR0 finSumFinEquiv).submatrix e1U eCol')
  have hM'blk_det : M'blk.det ≠ 0 := by
    have hM'blk_eq : M'blk = (R.P'_row.submatrix e1U e1U) *
        (M'raw.submatrix (e1U.trans eR0) (eCol'.trans finSumFinEquiv)) := by
      ext r k
      simp only [M'blk, Matrix.submatrix_apply, Matrix.mul_apply, Equiv.trans_apply]
      exact (Fintype.sum_equiv e1U _ _ (fun _ => rfl)).symm
    have hP'_sub_det : (R.P'_row.submatrix e1U e1U).det ≠ 0 :=
      thm32_det_submatrix_ne_zero e1U e1U R.P'_row R.hP'_row_det
    have hM'_sub_det : (M'raw.submatrix (e1U.trans eR0) (eCol'.trans finSumFinEquiv)).det ≠ 0 :=
      thm32_det_submatrix_ne_zero (e1U.trans eR0) (eCol'.trans finSumFinEquiv) M'raw hM'
    rw [hM'blk_eq, Matrix.det_mul]
    exact mul_ne_zero hP'_sub_det hM'_sub_det
  have h1S'_dot_w'_zero : ∀ (j : Fin d₀'),
      (fun _ : Fin d.inp'.sReps.length => (1 : ℂ)) ⬝ᵥ
        (mProjKSNOp (HypSplitData.ksnTransvAct d.inp') z' *ᵥ W.w'_row j) = 0 := fun j => by
    have hsum_w' : ∑ u' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length, W.w'_row j u' = 0 := by
      have hsp : W.w'_row j ∈ Submodule.span ℂ (Set.range W.w'_row) := Submodule.subset_span ⟨j, rfl⟩
      rw [W.hw'_span] at hsp
      exact eTheta_range_sum_zero hv'.toValidOrth2fQuad hF hp₀ hα hsp
    simp only [dotProduct, Matrix.mulVec, mProjKSNOp, one_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        (∑ s' : Fin d.inp'.sReps.length, z' (HypSplitData.ksnTransvAct d.inp' w' s') *
          W.w'_row j w') = (∑ x, z' x) * W.w'_row j w' := fun w' => by
      have hw_inv : ∀ s', HypSplitData.ksnTransvAct d.inp' w' (HypSplitData.ksnTransvAct d.inp' w' s') = s' :=
        fun s' => ksnTransvAct_invol hv' hF w' s'
      let ew : Fin d.inp'.sReps.length ≃ Fin d.inp'.sReps.length :=
        Function.Involutive.toPerm (fun s' => HypSplitData.ksnTransvAct d.inp' w' s') hw_inv
      rw [← Finset.sum_mul]
      congr 1
      exact Fintype.sum_equiv ew _ z' (fun _ => rfl)
    change (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      ∑ s' : Fin d.inp'.sReps.length, z' (HypSplitData.ksnTransvAct d.inp' w' s') * W.w'_row j w') = 0
    simp_rw [hinner, ← Finset.mul_sum, hsum_w', mul_zero]
  let dL : Fin ((R.D' - 1) + 1) → ℂ := fun _ => (inp.q : ℂ)
  let dR : Fin ((R.D' - 1) + 1) → ℂ := fun k => match eCol' k with
    | .inl _ => 1
    | .inr _ => (inp.q : ℂ)⁻¹
  have hq_ne : (inp.q : ℂ) ≠ 0 := by exact_mod_cast (by have := hv.hq_ge2; omega : inp.q ≠ 0)
  have hdL : ∀ i, dL i ≠ 0 := fun _ => hq_ne
  have hdR : ∀ j, dR j ≠ 0 := fun j => by
    dsimp only [dR]; cases eCol' j <;> simp [hq_ne]
  have hz₀_sum : ∀ s : Fin inp.sReps.length,
      z₀ s = ∑ s' : Fin d.inp'.sReps.length,
        z' s' * (if s = d.sConePoint hm3 0 s' then (1 : ℂ) else 0) := fun s => by
    obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
    rcases p with (⟨⟩ | ⟨c, s₀'⟩) | u
    · dsimp only [z₀]; rw [d.sHypEquiv_e1, embedZeroCone_e1]
      symm; refine Finset.sum_eq_zero fun s' _ => ?_
      rw [if_neg (d.sConePoint_ne_e1 hm3 0 s').symm, mul_zero]
    · dsimp only [z₀]; rw [d.sHypEquiv_cone]
      by_cases hc : c = 0
      · subst hc
        rw [embedZeroCone_cone0]
        symm
        rw [Finset.sum_eq_single s₀'
          (fun s' _ hs' => by rw [if_neg (fun h => hs' (d.sConePoint_inj hm3 h).2.symm), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one]
      · rw [embedZeroCone_cone_ne d hm3 z' hc]
        symm; refine Finset.sum_eq_zero fun s' _ => ?_
        rw [if_neg (fun h => hc (d.sConePoint_inj hm3 h).1), mul_zero]
    · dsimp only [z₀]; rw [d.sHypEquiv_out, embedZeroCone_out]
      symm; refine Finset.sum_eq_zero fun s' _ => ?_
      rw [if_neg (fun h => d.sConePoint_not_sOutPred hm3 0 s' (by rw [← h]; exact d.sOutPoint_sOutPred u)), mul_zero]
  have hM'_entry : ∀ (r : Fin ((R.D' - 1) + 1)) (k : Fin ((R.D' - 1) + 1)),
      M'blk r k = match eCol' k with
        | .inl j => (Fin.cases (fun _ : Fin d.inp'.sReps.length => (1 : ℂ)) R.g₀ r) ⬝ᵥ
            (mProjKSNOp (HypSplitData.ksnTransvAct d.inp') z' *ᵥ W.w'_row j)
        | .inr b => (Fin.cases (fun _ : Fin d.inp'.sReps.length => (1 : ℂ)) R.g₀ r) ⬝ᵥ
            (Matrix.diagonal z' *ᵥ V.v'_row b) := fun r k => by
    have hPM : (R.P'_row * M'raw.submatrix eR0 finSumFinEquiv) (e1U r) (eCol' k) =
        ∑ s' : Fin d.inp'.sReps.length,
          Sum.elim (fun _ : Unit => fun _ => (1 : ℂ)) R.g₀ (e1U r) s' *
            (match eCol' k with
            | .inl j => (mProjKSNOp (HypSplitData.ksnTransvAct d.inp') z' *ᵥ W.w'_row j) s'
            | .inr b => (Matrix.diagonal z' *ᵥ V.v'_row b) s') := by
      let B₁'_reidx : Matrix (Unit ⊕ Fin (R.D' - 1)) (Fin d.inp'.sReps.length) ℂ :=
        Matrix.of (fun r' s' => mProjB1Mat R.D' d.inp'.sReps.length (buildB1Block d.inp') (R.e'Idx r') s')
      have hM'c : M'raw.submatrix eR0 finSumFinEquiv =
          B₁'_reidx * Matrix.of (fun s' (c' : Fin d₀' ⊕ Fin dS') => match c' with
            | .inl j => (mProjKSNOp (HypSplitData.ksnTransvAct d.inp') z' *ᵥ W.w'_row j) s'
            | .inr b => (Matrix.diagonal z' *ᵥ V.v'_row b) s') := by
        ext r' c'
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, M'raw, mProjKSNMatrix]
        rw [finSumFinEquiv.symm_apply_apply]
        rcases c' with j | b
        · rw [Matrix.fromCols_apply_inl, Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun s' _ => ?_
          refine congrArg₂ (· * ·) rfl ?_
          simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [W.hw'_eq j w']; rfl
        · rw [Matrix.fromCols_apply_inr, Matrix.mul_assoc, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun s' _ => ?_
          refine congrArg₂ (· * ·) rfl ?_
          simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
          rw [V.hv'_eq b s']
      rw [hM'c, ← Matrix.mul_assoc]
      have hP'eq : R.P'_row * B₁'_reidx =
          Matrix.of (fun r s' => Sum.elim (fun _ => (fun _ => (1 : ℂ))) R.g₀ r s') := R.hP'_row_eq.symm
      rw [hP'eq]
      rfl
    have he1U_eq : ∀ s', Sum.elim (fun _ : Unit => fun _ => (1 : ℂ)) R.g₀ (e1U r) s' =
        Fin.cases (fun _ : Fin d.inp'.sReps.length => (1 : ℂ)) R.g₀ r s' := fun s' => by
      refine Fin.cases ?_ (fun m => ?_) r <;> rfl
    change (R.P'_row * M'raw.submatrix eR0 finSumFinEquiv) (e1U r) (eCol' k) = _
    rw [hPM]
    cases eCol' k with
    | inl j =>
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun s' _ => by rw [he1U_eq s']
    | inr b =>
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun s' _ => by rw [he1U_eq s']
  have hDbot_eq : ∀ (t : ℂ) (r k : Fin ((R.D' - 1) + 1)),
      R.bBot r ⬝ᵥ colBot (eCol' k) (t • sOutInd + z₀) =
        (Matrix.diagonal dL * M'blk * Matrix.diagonal dR) r k := fun t r k => by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hM'_entry r k]
    rcases hk : eCol' k with j | b
    · simp only [colBot, dL, dR, hk, mul_one]
      refine Fin.cases ?_ (fun m => ?_) r
      · rw [Fin.cases_zero, h1S'_dot_w'_zero j, mul_zero, R.hbBot_def, Fin.cases_zero]
        have hwj : W.w'_row j ∈ LinearMap.range (eThetaCMat d.inp' α).toLin' := by
          have hsp : W.w'_row j ∈ Submodule.span ℂ (Set.range W.w'_row) := Submodule.subset_span ⟨j, rfl⟩
          rw [W.hw'_span] at hsp
          exact hsp
        exact phi0VecGen_dot_M_any_liftWTheta_eq_zero hv hF d hm3 hp₀ hα hwj (t • sOutInd + z₀)
      · rw [Fin.cases_succ, R.hbBot_def, Fin.cases_succ, W.hwIn_def]
        have hadd : mProjKSNOp (HypSplitData.ksnTransvAct inp) (t • sOutInd + z₀) =
            t • mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd +
              mProjKSNOp (HypSplitData.ksnTransvAct inp) z₀ := by
          ext s w
          simp [mProjKSNOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add]
        have hsOut0 : d.liftVS hm3 (R.g₀ m) ⬝ᵥ
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ d.liftWTheta hm3 (W.w'_row j)) = 0 :=
          liftVS_dot_M_sOut_eq_zero hv hF d hm3 (R.hg₀_sum0 m) _
        have hz0_eq : d.liftVS hm3 (R.g₀ m) ⬝ᵥ
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) z₀ *ᵥ d.liftWTheta hm3 (W.w'_row j)) =
            (inp.q : ℂ) * (R.g₀ m ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct d.inp') z' *ᵥ W.w'_row j)) := by
          have hlin : (mProjKSNOp (HypSplitData.ksnTransvAct inp) z₀ *ᵥ d.liftWTheta hm3 (W.w'_row j)) =
              ∑ s' : Fin d.inp'.sReps.length, z' s' •
                (mProjKSNOp (HypSplitData.ksnTransvAct inp)
                  (fun s => if s = d.sConePoint hm3 0 s' then (1 : ℂ) else 0) *ᵥ
                  d.liftWTheta hm3 (W.w'_row j)) := by
            ext s
            simp only [Matrix.mulVec, dotProduct, mProjKSNOp, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hz₀_sum (HypSplitData.ksnTransvAct inp w s), Finset.sum_mul]
            refine Finset.sum_congr rfl fun s' _ => by ring
          rw [hlin]
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hterm : ∀ s' : Fin d.inp'.sReps.length,
              (∑ s : Fin inp.sReps.length, d.liftVS hm3 (R.g₀ m) s *
                (z' s' * (mProjKSNOp (HypSplitData.ksnTransvAct inp)
                  (fun x => if x = d.sConePoint hm3 0 s' then (1 : ℂ) else 0) *ᵥ
                  d.liftWTheta hm3 (W.w'_row j)) s)) =
              (inp.q : ℂ) * (z' s' * (R.g₀ m ⬝ᵥ
                (mProjKSNOp (HypSplitData.ksnTransvAct d.inp')
                  (fun y => if y = s' then (1 : ℂ) else 0) *ᵥ W.w'_row j))) := fun s' => by
            have hpull : (∑ s : Fin inp.sReps.length, d.liftVS hm3 (R.g₀ m) s *
                  (z' s' * (mProjKSNOp (HypSplitData.ksnTransvAct inp)
                    (fun x => if x = d.sConePoint hm3 0 s' then (1 : ℂ) else 0) *ᵥ
                    d.liftWTheta hm3 (W.w'_row j)) s)) =
                z' s' * (d.liftVS hm3 (R.g₀ m) ⬝ᵥ
                  (mProjKSNOp (HypSplitData.ksnTransvAct inp)
                    (fun x => if x = d.sConePoint hm3 0 s' then (1 : ℂ) else 0) *ᵥ
                    d.liftWTheta hm3 (W.w'_row j))) := by
              simp only [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
            rw [hpull, liftVS_dot_M_sCone_liftWTheta_eq hv hF d hm3 (R.g₀ m) (W.w'_row j) s']
            ring
          simp_rw [hterm, ← Finset.mul_sum]
          congr 1
          simp only [dotProduct, Matrix.mulVec, mProjKSNOp, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [Finset.sum_eq_single (HypSplitData.ksnTransvAct d.inp' w' t')
            (fun s' _ hs' => by rw [if_neg (Ne.symm hs'), zero_mul, mul_zero, mul_zero])
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, one_mul]
          ring
        rw [hadd, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, hsOut0, mul_zero, zero_add, hz0_eq]
    · simp only [colBot, dL, dR, hk, V.hvIn_def]
      rw [mul_assoc, mul_comm _ (inp.q : ℂ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
      have hterm_s : ∀ s : Fin inp.sReps.length,
          R.bBot r s * ((t • sOutInd + z₀) s * d.liftVS hm3 (V.v'_row b) s) =
            R.bBot r s * (z₀ s * d.liftVS hm3 (V.v'_row b) s) := fun s => by
        by_cases hs : d.sOutPred s
        · have hu : d.sOutPoint (d.sOutEquiv ⟨s, hs⟩) = s :=
            congrArg Subtype.val (d.sOutEquiv.symm_apply_apply ⟨s, hs⟩)
          have hbot0 : R.bBot r (d.sOutPoint (d.sOutEquiv ⟨s, hs⟩)) = 0 := by
            rw [R.hbBot_def]
            exact Fin.cases (phi0VecGen_out hv hF d _) (fun m => d.liftVS_out hm3 (R.g₀ m) _) r
          rw [← hu, hbot0, zero_mul, zero_mul]
        · simp [sOutInd, hs]
      simp only [dotProduct, hterm_s]
      dsimp only [z₀]
      rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1,
        embedZeroCone_e1, zero_mul, mul_zero, zero_add, add_comm _ (∑ u, _),
        Finset.sum_eq_zero fun u _ => by rw [d.sHypEquiv_out, embedZeroCone_out, zero_mul, mul_zero],
        zero_add, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : F2qCarrier inp.ops)
        (fun c _ hc => Finset.sum_eq_zero fun s' _ => by
          rw [d.sHypEquiv_cone, embedZeroCone_cone_ne d hm3 z' hc, zero_mul, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp_rw [d.sHypEquiv_cone, embedZeroCone_cone0, d.liftVS_cone]
      refine Finset.sum_congr rfl fun s' _ => ?_
      refine Fin.cases ?_ (fun m => ?_) r
      · rw [R.hbBot_def, Fin.cases_zero, Fin.cases_zero, phi0VecGen_cone hv hF d hm3, one_mul, one_mul]
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      · rw [R.hbBot_def, Fin.cases_succ, Fin.cases_succ, d.liftVS_cone]
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_assoc]
  let A₀ : Matrix (Fin (R.D - R.D')) (Fin (R.D - R.D')) ℂ := fun i l => R.bTop i ⬝ᵥ colLeft l sOutInd
  let A₁ : Matrix (Fin (R.D - R.D')) (Fin (R.D - R.D')) ℂ := fun i l => R.bTop i ⬝ᵥ colLeft l z₀
  let B₁ : Matrix (Fin (R.D - R.D')) (Fin ((R.D' - 1) + 1)) ℂ :=
    fun i k => R.bTop i ⬝ᵥ colBot (eCol' k) z₀
  let C₁ : Matrix (Fin ((R.D' - 1) + 1)) (Fin (R.D - R.D')) ℂ :=
    fun r l => R.bBot r ⬝ᵥ colLeft l z₀
  have hcolLeft_lin : ∀ l (t : ℂ),
      colLeft l (t • sOutInd + z₀) = t • colLeft l sOutInd + colLeft l z₀ := fun l t => by
    dsimp only [colLeft]
    rcases eColLeft.symm l with a | b
    · ext s
      simp only [Matrix.mulVec, dotProduct, mProjKSNOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    · ext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcolBot_sOut_zero : ∀ k, colBot (eCol' k) sOutInd = 0 := fun k => by
    dsimp only [colBot]
    rcases eCol' k with j | b <;> dsimp only
    · rw [W.hwIn_def]
      have hwj : W.w'_row j ∈ LinearMap.range (eThetaCMat d.inp' α).toLin' := by
        have hsp : W.w'_row j ∈ Submodule.span ℂ (Set.range W.w'_row) := Submodule.subset_span ⟨j, rfl⟩
        rw [W.hw'_span] at hsp
        exact hsp
      exact d.transvOp_sOut_liftWTheta_eq_zero hm3 hp₀ hα hwj
    · ext s
      rw [V.hvIn_def]
      by_cases hs : d.sOutPred s
      · have hu : d.sOutPoint (d.sOutEquiv ⟨s, hs⟩) = s :=
          congrArg Subtype.val (d.sOutEquiv.symm_apply_apply ⟨s, hs⟩)
        rw [← hu, d.liftVS_out, mul_zero, Pi.zero_apply]
      · simp [sOutInd, hs]
  have hcolBot_lin : ∀ k (t : ℂ),
      colBot (eCol' k) (t • sOutInd + z₀) = colBot (eCol' k) z₀ := fun k t => by
    have hsplit : colBot (eCol' k) (t • sOutInd + z₀) =
        t • colBot (eCol' k) sOutInd + colBot (eCol' k) z₀ := by
      dsimp only [colBot]
      rcases eCol' k with j | b
      · ext s
        simp only [Matrix.mulVec, dotProduct, mProjKSNOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [add_mul, mul_assoc]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      · ext s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit, hcolBot_sOut_zero k, smul_zero, zero_add]
  obtain ⟨t, ht, hstep_det⟩ :=
    thm32_pullback_det_step A₀ A₁ B₁ C₁ M'blk dL dR hA₀_det hM'blk_det hdL hdR
  have ht' : t ∈ Finset.Icc 1 (((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat -
      ((orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat + (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat)) + 1) := by
    rw [R.hD_eq, R.hD'_eq, R.hd₀'_eq, R.hdS'_eq] at ht; exact ht
  refine ⟨t, ht', ?_⟩
  intro z
  have hz_eq : z = (t : ℂ) • sOutInd + z₀ := by
    ext s; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sOutInd, z₀]
  rw [hz_eq]
  intro hM_det0
  apply hstep_det
  let eCol3 : (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) ≃
      ((Fin (d₀ - d₀') ⊕ Fin d₀') ⊕ (Fin (dS - dS') ⊕ Fin dS')) :=
    { toFun := fun c => match c with
        | .inl l => match eColLeft.symm l with
          | .inl a => Sum.inl (Sum.inl a)
          | .inr b => Sum.inr (Sum.inl b)
        | .inr (.inl j) => Sum.inl (Sum.inr j)
        | .inr (.inr b) => Sum.inr (Sum.inr b)
      invFun := fun c => match c with
        | .inl (.inl a) => Sum.inl (eColLeft (Sum.inl a))
        | .inl (.inr j) => Sum.inr (Sum.inl j)
        | .inr (.inl b) => Sum.inl (eColLeft (Sum.inr b))
        | .inr (.inr b) => Sum.inr (Sum.inr b)
      left_inv := fun c => by
        rcases c with l | (j | b)
        · cases h : eColLeft.symm l with
          | inl a => dsimp only; rw [h]; dsimp only; rw [← h, eColLeft.apply_symm_apply]
          | inr b => dsimp only; rw [h]; dsimp only; rw [← h, eColLeft.apply_symm_apply]
        · rfl
        · rfl
      right_inv := fun c => by rcases c with (a | j) | (b | b) <;> simp }
  let eColTarget : (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) ≃ Fin (d₀ + dS) :=
    eCol3.trans ((Equiv.sumCongr W.eWθ V.eVS).trans finSumFinEquiv)
  obtain ⟨P_col, hdec⟩ := thm32_hdecomp R W V eColLeft eColTarget
    (fun c => by
      rcases c with l | (j | b)
      · cases h : eColLeft.symm l <;> simp [eColTarget, eCol3, h]
      · rfl
      · rfl) ((t : ℂ) • sOutInd + z₀)
  let eBlockCol : (Fin (R.D - R.D') ⊕ Fin ((R.D' - 1) + 1)) ≃
      (Fin (R.D - R.D') ⊕ (Fin d₀' ⊕ Fin dS')) :=
    Equiv.sumCongr (Equiv.refl _) eCol'
  let M_raw := mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
    (mProjB1Mat (d₀ + dS) inp.sReps.length (buildB1Block inp)) W.Wθ_mat V.VS_mat
    ((t : ℂ) • sOutInd + z₀)
  have hM_raw_det0 : M_raw.det = 0 := by
    change (mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
      (mProjB1Mat (d₀ + dS) inp.sReps.length (buildB1Block inp)) W.Wθ_mat V.VS_mat
      ((t : ℂ) • sOutInd + z₀)).det = 0
    rw [← W.hWθ_mat_def, ← V.hVS_mat_def] at hM_det0
    exact hM_det0
  let eR : (Fin (R.D - R.D') ⊕ Fin ((R.D' - 1) + 1)) ≃ Fin (d₀ + dS) :=
    R.eIdx.trans (finCongr R.hD_eq)
  let eC : (Fin (R.D - R.D') ⊕ Fin ((R.D' - 1) + 1)) ≃ Fin (d₀ + dS) :=
    eBlockCol.trans eColTarget
  have hM_sub_det0 : (M_raw.submatrix eR eC).det = 0 := by
    by_contra hne
    have hM_eq : M_raw = (M_raw.submatrix eR eC).submatrix eR.symm eC.symm := by
      ext i j; simp
    have hnz : M_raw.det ≠ 0 := by
      rw [hM_eq]
      exact thm32_det_submatrix_ne_zero eR.symm eC.symm (M_raw.submatrix eR eC) hne
    exact hnz hM_raw_det0
  have hblock_eq : (Matrix.fromBlocks ((t : ℂ) • A₀ + A₁) B₁ C₁
        (Matrix.diagonal dL * M'blk * Matrix.diagonal dR)) =
      R.P_row * (M_raw.submatrix eR eC * P_col.submatrix eBlockCol eBlockCol) := by
    have hP_big_eq : (R.P_row * M_raw.submatrix eR eColTarget * P_col).submatrix id eBlockCol =
        R.P_row * (M_raw.submatrix eR eC * P_col.submatrix eBlockCol eBlockCol) := by
      ext r k
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_assoc, Matrix.mul_apply, eC,
        Equiv.trans_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact (Fintype.sum_equiv eBlockCol
        (fun m => M_raw (eR i) (eColTarget (eBlockCol m)) * P_col (eBlockCol m) (eBlockCol k))
        (fun x => M_raw (eR i) (eColTarget x) * P_col x (eBlockCol k))
        (fun _ => rfl)).symm
    rw [← hP_big_eq]
    change _ = (R.P_row * M_raw.submatrix (R.eIdx.trans (finCongr R.hD_eq)) eColTarget * P_col).submatrix
      id eBlockCol
    rw [hdec]
    ext (i | r) (l | k)
    · simp only [Matrix.submatrix_apply, id_eq, eBlockCol, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply]
      dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl]
      simp only [Matrix.add_apply, Matrix.smul_apply]
      have h := hcolLeft_lin l (t : ℂ)
      dsimp only [A₀, A₁, colLeft] at h ⊢
      rcases hl : eColLeft.symm l with a | b <;> simp only [hl] at h ⊢ <;>
        rw [h, dotProduct_add, dotProduct_smul]
    · simp only [Matrix.submatrix_apply, id_eq, eBlockCol, Equiv.sumCongr_apply, Sum.map_inr]
      dsimp only [B₁, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      conv_rhs => change R.bTop i ⬝ᵥ colBot (eCol' k) ((t : ℂ) • sOutInd + z₀)
      rw [hcolBot_lin k (t : ℂ)]
    · simp only [Matrix.submatrix_apply, id_eq, eBlockCol, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply]
      have h := hcolLeft_lin l (t : ℂ)
      have hbot := hcolLeft_sOut_bot r l
      dsimp only [C₁, colLeft, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr] at h hbot ⊢
      rcases hl : eColLeft.symm l with a | b <;> simp only [hl] at h hbot ⊢ <;>
        rw [h, dotProduct_add, dotProduct_smul, hbot, smul_zero, zero_add]
    · simp only [Matrix.submatrix_apply, id_eq, eBlockCol, Equiv.sumCongr_apply, Sum.map_inr]
      dsimp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inr]
      exact (hDbot_eq (t : ℂ) r k).symm
  rw [hblock_eq, Matrix.det_mul, Matrix.det_mul, hM_sub_det0, zero_mul, mul_zero]

end InductiveBlock

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
