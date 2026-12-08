/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO6MinusPullback

/-!
# Genuine `O⁻_6(2^f)` `O6mKSNBlock` Builder, `A₀` Invertibility, `E₀ = 0`, and `D'` 3-Point Rank

Constructs `O6mKSNBlock` directly for `mProjKSNMatrix` on any `ValidOrth2fGeomInput` with
`m₀ = 3, ε = -1`, proves `A₀` is invertible (`thm32_ker_Mproj_1SOut`), `E₀(x) = 0`,
`D'(1_{S_out}) = 0`, and `rk D'(y_{S'}) = q²` (`o4m_three_point_rank_q2`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section BlockBuilder

private lemma o4m_d0_eq_blk (q : ℕ) :
    (orthD0 2 q (-1)).toNat = q ^ 2 + 1 := by
  have hnum : ((q : ℤ) ^ 2 - (-1)) * ((q : ℤ) ^ (2 - 1) - (-1)) =
      ((q : ℤ) ^ 2 + 1) * ((q : ℤ) + 1) := by ring
  have hq1 : (q : ℤ) + 1 ≠ 0 := by omega
  have hd : orthD0 2 q (-1) = (q : ℤ) ^ 2 + 1 := by
    rw [orthD0, hnum, Int.mul_ediv_cancel _ hq1]
  rw [hd]
  have hd_pos : 0 ≤ (q : ℤ) ^ 2 + 1 := by positivity
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg hd_pos]
  push_cast
  ring

private lemma v2Basis_sum_zero {n : ℕ} (p₀ : Fin (n + 1))
    (eS' : Fin n ≃ {s' : Fin (n + 1) // s' ≠ p₀}) (k : Fin n) :
    (∑ s' : Fin (n + 1),
      (if s' = (eS' k).1 then (1 : ℂ) else if s' = p₀ then -1 else 0)) = 0 := by
  have hne : (eS' k).1 ≠ p₀ := (eS' k).2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (eS' k).1), if_pos rfl,
    ← Finset.add_sum_erase (Finset.univ.erase (eS' k).1) _
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
    if_neg hne.symm, if_pos rfl]
  have h0 : (∑ x ∈ (Finset.univ.erase (eS' k).1).erase p₀,
      (if x = (eS' k).1 then (1 : ℂ) else if x = p₀ then -1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxp : x ≠ p₀ := (Finset.mem_erase.1 hx).1
    have hxe : x ≠ (eS' k).1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
    rw [if_neg hxe, if_neg hxp]
  rw [h0, add_zero]; ring

private lemma bBot_linearIndependent {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length)
    (eS' : Fin (inp.q ^ 2) ≃ {s' : Fin d.inp'.sReps.length // s' ≠ p₀}) :
    let v2Basis : Fin (inp.q ^ 2) → (Fin d.inp'.sReps.length → ℂ) :=
      fun k s' => if s' = (eS' k).1 then 1 else if s' = p₀ then -1 else 0
    LinearIndependent ℂ (Fin.cases (phi0Vec hv hF d) (fun k => d.liftVS (by omega) (v2Basis k))) := by
  intro v2Basis
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_e1 := congrFun hc ⟨d.ie, d.hie⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_e1
  rw [Fin.sum_univ_succ] at hc_e1
  simp only [Fin.cases_zero, Fin.cases_succ, phi0Vec_e1, d.liftVS_e1, mul_zero,
    Finset.sum_const_zero, add_zero] at hc_e1
  have hq21 : (inp.q : ℂ) ^ 2 + 1 ≠ 0 := by positivity
  have hc0 : c 0 = 0 := (mul_eq_zero.1 hc_e1).resolve_right hq21
  intro r
  refine Fin.cases hc0 (fun k0 => ?_) r
  have hc_k0 := congrFun hc (d.sConePoint (by omega) 0 (eS' k0).1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_k0
  rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at hc_k0
  simp only [Fin.cases_succ, d.liftVS_cone] at hc_k0
  have hterm : ∀ k : Fin (inp.q ^ 2),
      c k.succ * v2Basis k (eS' k0).1 = if k = k0 then c k0.succ else 0 := fun k => by
    dsimp only [v2Basis]
    have hne_p0 : (eS' k0).1 ≠ p₀ := (eS' k0).2
    by_cases hk : k = k0
    · subst hk; rw [if_pos rfl, if_pos rfl, mul_one]
    · have hne_e : (eS' k0).1 ≠ (eS' k).1 := fun h => hk (eS'.injective (Subtype.ext h)).symm
      rw [if_neg hk, if_neg hne_e, if_neg hne_p0, mul_zero]
  simp_rw [hterm] at hc_k0
  simpa [Finset.sum_ite_eq', Finset.mem_univ] using hc_k0

private lemma finset_sum_fin_cast {α M : Type*} [AddCommMonoid M] {n m : ℕ} (h : n = m)
    (f : Fin n → M) : (∑ i : Fin n, f i) = ∑ j : Fin m, f (j.cast h.symm) := by
  subst h; rfl

private lemma mProjKSNOp_dot_add {S N : ℕ} (act : Fin N → Fin S → Fin S)
    (u : Fin S → ℂ) (v : Fin N → ℂ) (x₁ x₂ : Fin S → ℂ) :
    u ⬝ᵥ (mProjKSNOp act (x₁ + x₂) *ᵥ v) =
      u ⬝ᵥ (mProjKSNOp act x₁ *ᵥ v) + u ⬝ᵥ (mProjKSNOp act x₂ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum]

private lemma mProjKSNOp_dot_smul {S N : ℕ} (act : Fin N → Fin S → Fin S)
    (u : Fin S → ℂ) (v : Fin N → ℂ) (c : ℂ) (x : Fin S → ℂ) :
    u ⬝ᵥ (mProjKSNOp act (c • x) *ᵥ v) = c * (u ⬝ᵥ (mProjKSNOp act x *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma o6m_basis_change_sum {n₁ n₂ d : ℕ} {U : Submodule ℂ (Fin d → ℂ)}
    {M₁ : Matrix (Fin n₁ ⊕ Fin n₂) (Fin d) ℂ}
    (hInd₁ : LinearIndependent ℂ (fun x => M₁ x))
    (hSpan₁ : Submodule.span ℂ (Set.range (fun x => M₁ x)) = U)
    {b₁ : Fin n₁ → (Fin d → ℂ)} {b₂ : Fin n₂ → (Fin d → ℂ)}
    (hInd₂ : LinearIndependent ℂ (Sum.elim b₁ b₂))
    (hMem₂ : ∀ x, Sum.elim b₁ b₂ x ∈ U) :
    ∃ P : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ,
      P.det ≠ 0 ∧ Matrix.of (Sum.elim b₁ b₂) = P * M₁ := by
  have hInd₁' : LinearIndependent ℂ (fun r : Fin (n₁ + n₂) => M₁ (finSumFinEquiv.symm r)) :=
    hInd₁.comp _ finSumFinEquiv.symm.injective
  have hSpan₁' : Submodule.span ℂ (Set.range (fun r : Fin (n₁ + n₂) =>
      M₁ (finSumFinEquiv.symm r))) = U := by
    rw [show Set.range (fun r : Fin (n₁ + n₂) => M₁ (finSumFinEquiv.symm r)) =
        Set.range (fun x => M₁ x) from by
      ext v; constructor
      · rintro ⟨r, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨finSumFinEquiv x, by simp⟩]
    exact hSpan₁
  have hInd₂' : LinearIndependent ℂ (fun r : Fin (n₁ + n₂) =>
      Sum.elim b₁ b₂ (finSumFinEquiv.symm r)) :=
    hInd₂.comp _ finSumFinEquiv.symm.injective
  have hMem₂' : ∀ r : Fin (n₁ + n₂), Sum.elim b₁ b₂ (finSumFinEquiv.symm r) ∈ U :=
    fun r => hMem₂ _
  obtain ⟨P_fin, hP_det, hP_eq⟩ :=
    exists_basis_change_of_span_eq hInd₁' hSpan₁' hInd₂' hMem₂'
  refine ⟨Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm P_fin, ?_, ?_⟩
  · rw [Matrix.det_reindex_self]; exact hP_det
  · ext r s
    have h := congrFun (congrFun hP_eq (finSumFinEquiv r)) s
    change Sum.elim b₁ b₂ (finSumFinEquiv.symm (finSumFinEquiv r)) s =
        ∑ j : Fin (n₁ + n₂), P_fin (finSumFinEquiv r) j * M₁ (finSumFinEquiv.symm j) s at h
    rw [finSumFinEquiv.symm_apply_apply] at h
    change Sum.elim b₁ b₂ r s = _
    rw [h]
    change _ = ∑ j : Fin n₁ ⊕ Fin n₂,
      P_fin (finSumFinEquiv r) (finSumFinEquiv j) * M₁ j s
    rw [Fintype.sum_equiv finSumFinEquiv _
      (fun j => P_fin (finSumFinEquiv r) j * M₁ (finSumFinEquiv.symm j) s) (fun j => by simp)]

private lemma o6m_hP_col_det {d₀ dS n₁ n₂ : ℕ}
    (P_mid : Matrix (Fin d₀ ⊕ Fin dS) (Fin d₀ ⊕ Fin dS) ℂ) (hP_mid_det : P_mid.det ≠ 0)
    (τ σ : (Fin n₁ ⊕ Fin n₂) ≃ (Fin d₀ ⊕ Fin dS)) :
    (P_mid.submatrix τ σ).det ≠ 0 := by
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  rcases hdet with ⟨v, hv_nz, hv0⟩
  apply hv_nz
  have hmul0 : P_mid *ᵥ (v ∘ σ.symm) = 0 := by
    ext r
    have hr := congrFun hv0 (τ.symm r)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Pi.zero_apply] at hr ⊢
    rw [← Fintype.sum_equiv σ (fun j => P_mid r (σ j) * v j)
      (fun j => P_mid r j * (v ∘ σ.symm) j) (fun j => by simp)]
    exact hr
  have h0 : v ∘ σ.symm = 0 := Matrix.eq_zero_of_mulVec_eq_zero hP_mid_det hmul0
  ext j; have hj := congrFun h0 (σ j); simpa using hj

private noncomputable def o6mPSMat (inp : Orth2fGeomInput) :
    Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
  let A := adjSMat inp
  let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
  let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
  let J := allOnesMat inp.sReps.length ℂ
  (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))

private structure O6mRowExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length) where
  eS' : Fin (inp.q ^ 2) ≃ {s' : Fin d.inp'.sReps.length // s' ≠ p₀}
  v2Basis : Fin (inp.q ^ 2) → (Fin d.inp'.sReps.length → ℂ)
  hv2_def : ∀ k s', v2Basis k s' = if s' = (eS' k).1 then 1 else if s' = p₀ then -1 else 0
  hv2_sum0 : ∀ k, ∑ s' : Fin d.inp'.sReps.length, v2Basis k s' = 0
  bBot : Fin (inp.q ^ 2 + 1) → (Fin inp.sReps.length → ℂ)
  hbBot_def : bBot = Fin.cases (phi0Vec hv hF d) (fun k => d.liftVS (by omega) (v2Basis k))
  bTop : Fin (inp.q ^ 4) → (Fin inp.sReps.length → ℂ)
  hbTop_mem : ∀ i, bTop i ∈ LinearMap.ker (o6mPSMat inp).toLin'
  hbBot_mem : ∀ r, bBot r ∈ LinearMap.ker (o6mPSMat inp).toLin'
  hRow_ind : LinearIndependent ℂ (Sum.elim bTop bBot)
  eIdx : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃
    Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
  P_row : Matrix (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1))
    (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ℂ
  hP_row_det : P_row.det ≠ 0
  hP_row_eq : Matrix.of (Sum.elim bTop bBot) = P_row *
    Matrix.of (fun r s => mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
      inp.sReps.length (buildB1Block inp) (eIdx r) s)

private noncomputable def buildO6mRowExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length) :
    O6mRowExt inp hv hF hm3 hε d p₀ := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  have hq2 : 2 ≤ inp.q := hv.hq_ge2
  have hs'_len : d.inp'.sReps.length = inp.q ^ 2 + 1 := o6m_sCard' d hm3 hε
  have hcard_compl : Fintype.card {s' : Fin d.inp'.sReps.length // s' ≠ p₀} = inp.q ^ 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, hs'_len]; omega
  let eS' : Fin (inp.q ^ 2) ≃ {s' : Fin d.inp'.sReps.length // s' ≠ p₀} :=
    (Fintype.equivFinOfCardEq hcard_compl).symm
  let v2Basis : Fin (inp.q ^ 2) → (Fin d.inp'.sReps.length → ℂ) :=
    fun k s' => if s' = (eS' k).1 then 1 else if s' = p₀ then -1 else 0
  let bBot : Fin (inp.q ^ 2 + 1) → (Fin inp.sReps.length → ℂ) :=
    Fin.cases (phi0Vec hv hF d) (fun k => d.liftVS hm3_le (v2Basis k))
  have hv2_sum0 : ∀ k, ∑ s' : Fin d.inp'.sReps.length, v2Basis k s' = 0 := fun k => by
    have hne : (eS' k).1 ≠ p₀ := (eS' k).2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (eS' k).1)]
    dsimp only [v2Basis]
    rw [if_pos rfl, ← Finset.add_sum_erase (Finset.univ.erase (eS' k).1) _
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩), if_neg hne.symm, if_pos rfl]
    have h0 : (∑ x ∈ (Finset.univ.erase (eS' k).1).erase p₀,
        (if x = (eS' k).1 then (1 : ℂ) else if x = p₀ then -1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [if_neg (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1,
        if_neg (Finset.mem_erase.1 hx).1]
    rw [h0, add_zero]; ring
  have hbBot_mem : ∀ r : Fin (inp.q ^ 2 + 1), bBot r ∈ LinearMap.ker (o6mPSMat inp).toLin' := fun r =>
    Fin.cases (phi0Vec_mem_ker_PS hv hF d hm3 hε)
      (fun k => liftVS_zeroSum_mem_ker_PS hv hF d hm3 hε (hv2_sum0 k)) r
  have hbBot_ind : LinearIndependent ℂ bBot := bBot_linearIndependent hv hF hm3 d p₀ eS'
  have hsrg := hv.b1_vs_srg_spec
  dsimp only at hsrg
  obtain ⟨hB1_len, _, hB1_ind, hB1_span, _, _⟩ := hsrg
  let D := (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat
  have hD_eq : D = inp.q ^ 4 + (inp.q ^ 2 + 1) := by
    dsimp only [D]; rw [hm3, hε, o6m_dim_sum inp.q hq2]; ring
  have hfinKer : Module.finrank ℂ (LinearMap.ker (o6mPSMat inp).toLin') = inp.q ^ 4 + (inp.q ^ 2 + 1) := by
    have hfin : Module.finrank ℂ (LinearMap.ker
        (((((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) -
            ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)) * (inp.sReps.length : ℂ))⁻¹ •
          ((adjSMat inp - ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) • 1) *
            ((inp.sReps.length : ℂ) • 1 - allOnesMat inp.sReps.length ℂ))).toLin') =
        inp.q ^ 4 + (inp.q ^ 2 + 1) := by
      rw [← hB1_span, finrank_span_eq_card hB1_ind, Fintype.card_fin, hB1_len, hm3, hε,
        o6m_dim_sum inp.q hq2]
      ring
    exact hfin
  have hExtRow := Classical.choose_spec
    (extend_indep_to_basis (U := LinearMap.ker (o6mPSMat inp).toLin') hfinKer hbBot_mem hbBot_ind)
  let bTop : Fin (inp.q ^ 4) → (Fin inp.sReps.length → ℂ) :=
    Classical.choose (extend_indep_to_basis (U := LinearMap.ker (o6mPSMat inp).toLin') hfinKer hbBot_mem hbBot_ind)
  have hbTop_mem : ∀ i, bTop i ∈ LinearMap.ker (o6mPSMat inp).toLin' := hExtRow.1
  have hRow_ind : LinearIndependent ℂ (Sum.elim bTop bBot) := hExtRow.2
  let B₁ := buildB1Block inp
  let eIdx : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃ Fin D :=
    finSumFinEquiv.trans (finCongr hD_eq.symm)
  let B₁_reidx : Matrix (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) (Fin inp.sReps.length) ℂ :=
    fun r s => mProjB1Mat D inp.sReps.length B₁ (eIdx r) s
  have hB1_reidx_ind : LinearIndependent ℂ (fun r => B₁_reidx r) := by
    let eB1 : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃ Fin B₁.length :=
      eIdx.trans (finCongr (by rw [hB1_len]))
    have heq : (fun r => B₁_reidx r) = (fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
        ((B₁[i].getD j.1 0 : ℤ) : ℂ)) ∘ eB1 := by
      ext r s
      change ((B₁.getD (eIdx r).1 []).getD s.1 0 : ℂ) = _
      have hr : (eIdx r).1 < B₁.length := by rw [hB1_len]; exact (eIdx r).2
      rw [List.getD_eq_getElem?_getD (l := B₁), List.getElem?_eq_getElem hr, Option.getD_some]; rfl
    rw [heq]
    exact hB1_ind.comp _ eB1.injective
  have hB1_reidx_span : Submodule.span ℂ (Set.range (fun r => B₁_reidx r)) =
      LinearMap.ker (o6mPSMat inp).toLin' := by
    have hrange : Set.range (fun r => B₁_reidx r) =
        Set.range (fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
          ((B₁[i].getD j.1 0 : ℤ) : ℂ)) := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨r, rfl⟩
        have hr : (eIdx r).1 < B₁.length := by rw [hB1_len]; exact (eIdx r).2
        refine ⟨⟨(eIdx r).1, hr⟩, ?_⟩
        ext s
        dsimp only [B₁_reidx, mProjB1Mat]
        rw [List.getD_eq_getElem?_getD (l := B₁),
          List.getElem?_eq_getElem hr, Option.getD_some]; rfl
      · rintro ⟨i, rfl⟩
        have hiD : i.1 < D := by dsimp only [D]; rw [← hB1_len]; exact i.2
        refine ⟨eIdx.symm ⟨i.1, hiD⟩, ?_⟩
        ext s; change ((B₁.getD (eIdx (eIdx.symm ⟨i.1, hiD⟩)).1 []).getD s.1 0 : ℂ) = _
        rw [eIdx.apply_symm_apply, List.getD_eq_getElem?_getD (l := B₁),
          List.getElem?_eq_getElem i.2, Option.getD_some]; rfl
    rw [hrange]
    exact hB1_span
  have hP_row_ex := o6m_basis_change_sum hB1_reidx_ind hB1_reidx_span hRow_ind
    (Sum.rec hbTop_mem hbBot_mem)
  exact
    { eS' := eS'
      v2Basis := v2Basis
      hv2_def := fun _ _ => rfl
      hv2_sum0 := hv2_sum0
      bBot := bBot
      hbBot_def := rfl
      bTop := bTop
      hbTop_mem := hbTop_mem
      hbBot_mem := hbBot_mem
      hRow_ind := hRow_ind
      eIdx := eIdx
      P_row := Classical.choose hP_row_ex
      hP_row_det := (Classical.choose_spec hP_row_ex).1
      hP_row_eq := (Classical.choose_spec hP_row_ex).2 }

private structure O6mWExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) where
  w'_row : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
  hw'_ind : LinearIndependent ℂ w'_row
  hw'_span : Submodule.span ℂ (Set.range w'_row) = LinearMap.range (eThetaCMat d.inp' α).toLin'
  wIn : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
  hwIn_def : ∀ j, wIn j = d.liftWTheta (by omega) (w'_row j)
  wLeft : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) →
    (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
  hwLeft_mem : ∀ a, wLeft a ∈ LinearMap.range (eThetaCMat inp α).toLin'
  hwAll_ind : LinearIndependent ℂ (Sum.elim wLeft wIn)
  eWθ : (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)) ≃
    Fin (orthD0 inp.m₀ inp.q inp.ε).toNat
  Wθ_mat : Matrix (Fin (orthD0 inp.m₀ inp.q inp.ε).toNat) (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ
  hWθ_mat_def : Wθ_mat = mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
    (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length
    ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)) α
  L_W : Matrix (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1))
    (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)) ℂ
  hL_W_det : L_W.det ≠ 0
  hL_W_eq : Matrix.of (Sum.elim wLeft wIn) = L_W * Matrix.of (fun x u => Wθ_mat (eWθ x) u)

private noncomputable def buildO6mWExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    O6mWExt inp hv hF hm3 hε hp₀ hα d := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  have hq2 : 2 ≤ inp.q := hv.hq_ge2
  let hv' := o6m_hv' d hm3
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  have hW'_spec := buildWThetaBlock_spec hv' hp₀ hα
  dsimp only at hW'_spec
  obtain ⟨hW'_len, _, hW'_ind, hW'_span⟩ := hW'_spec
  let Wθ' := (buildWThetaBlock d.inp').get (buildWThetaBlock_isSome hv')
  have hW'_len_q : Wθ'.length = inp.q ^ 2 + 1 := by
    rw [hW'_len, show d.inp'.m₀ = 2 from by change inp.m₀ - 1 = 2; omega,
      show d.inp'.q = inp.q from rfl, show d.inp'.ε = -1 from hε, o4m_d0_eq_blk]
  let w'_row : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ) :=
    fun j u' => polyEvalC ((Wθ'[j.cast hW'_len_q.symm].getD u'.1 []).map fun z : ℤ => (z : ℚ)) α
  have hw'_ind : LinearIndependent ℂ w'_row := by
    have heq : w'_row = (fun a : Fin Wθ'.length => fun u' =>
        polyEvalC ((Wθ'[a].getD u'.1 []).map fun z : ℤ => (z : ℚ)) α) ∘ Fin.cast hW'_len_q.symm := rfl
    rw [heq]
    exact hW'_ind.comp _ (Fin.cast_injective hW'_len_q.symm)
  have hw'_span : Submodule.span ℂ (Set.range w'_row) = LinearMap.range (eThetaCMat d.inp' α).toLin' := by
    have hr : Set.range (fun j => (w'_row j : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length → ℂ)) =
        Set.range (fun a : Fin Wθ'.length => fun u' =>
          polyEvalC ((Wθ'[a].getD u'.1 []).map fun z : ℤ => (z : ℚ)) α) := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨j, rfl⟩; exact ⟨j.cast hW'_len_q.symm, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨a.cast hW'_len_q, rfl⟩
    change Submodule.span ℂ (Set.range fun j =>
      (w'_row j : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length → ℂ)) = _
    rw [hr]
    exact hW'_span
  let wIn : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ) :=
    fun j => d.liftWTheta hm3_le (w'_row j)
  have hwIn_mem : ∀ j, wIn j ∈ LinearMap.range (eThetaCMat inp α).toLin' := fun j => by
    have hmem : (fun u' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length =>
        polyEvalC ((Wθ'[j.cast hW'_len_q.symm].getD u'.1 []).map fun z : ℤ => (z : ℚ)) α) ∈
        LinearMap.range (eThetaCMat d.inp' α).toLin' := by
      rw [← hW'_span]
      exact Submodule.subset_span ⟨j.cast hW'_len_q.symm, rfl⟩
    exact d.liftWTheta_mem_range_eTheta hm3_le hp₀ hα hmem
  have hwIn_ind : LinearIndependent ℂ wIn := by
    have hcomp : wIn = d.liftWTheta_linear hm3_le ∘ w'_row := rfl
    rw [hcomp]
    exact hw'_ind.map' (d.liftWTheta_linear hm3_le)
      (LinearMap.ker_eq_bot.2 (d.liftWTheta_injective hm3_le))
  have hW_spec := buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα
  dsimp only at hW_spec
  obtain ⟨hW_len, _, hW_ind, hW_span⟩ := hW_spec
  let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  have hd0_ge : inp.q ^ 2 + 1 ≤ d₀ := by dsimp only [d₀]; rw [hm3, hε]; exact o6m_d0_ge inp.q hq2
  have hfinW : Module.finrank ℂ (LinearMap.range (eThetaCMat inp α).toLin') =
      (d₀ - (inp.q ^ 2 + 1)) + (inp.q ^ 2 + 1) := by
    rw [← hW_span, finrank_span_eq_card hW_ind, Fintype.card_fin, hW_len]; omega
  have hExtW := Classical.choose_spec
    (extend_indep_to_basis (U := LinearMap.range (eThetaCMat inp α).toLin') hfinW hwIn_mem hwIn_ind)
  let wLeft : Fin (d₀ - (inp.q ^ 2 + 1)) → (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ) :=
    Classical.choose (extend_indep_to_basis (U := LinearMap.range (eThetaCMat inp α).toLin') hfinW hwIn_mem hwIn_ind)
  have hwLeft_mem : ∀ a, wLeft a ∈ LinearMap.range (eThetaCMat inp α).toLin' := hExtW.1
  have hwAll_ind : LinearIndependent ℂ (Sum.elim wLeft wIn) := hExtW.2
  let p₀q := smallestOddPrimeDiv (inp.q + 1)
  let eWθ : (Fin (d₀ - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)) ≃ Fin d₀ :=
    finSumFinEquiv.trans (finCongr (by omega : (d₀ - (inp.q ^ 2 + 1)) + (inp.q ^ 2 + 1) = d₀))
  let Wθ_mat : Matrix (Fin d₀) (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ :=
    mProjKSNWθMat (cycPsi p₀q).length d₀ (enumN1Vecs inp.ops inp.qMat).length Wθ α
  let Wθ_reidx : Matrix (Fin (d₀ - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1))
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
  have hL_W_ex := o6m_basis_change_sum hW_reidx_ind hW_reidx_span hwAll_ind
    (Sum.rec hwLeft_mem hwIn_mem)
  exact
    { w'_row := w'_row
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

private lemma o6m_hdecomp {inp : Orth2fGeomInput} {hv : ValidOrth2fGeomInput inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] {hm3 : inp.m₀ = 3} {hε : inp.ε = -1}
    {α : ℂ} {hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime}
    {hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF} {p₀ : Fin d.inp'.sReps.length}
    (R : O6mRowExt inp hv hF hm3 hε d p₀)
    (W : O6mWExt inp hv hF hm3 hε hp₀ hα d)
    (eColLeft : (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕
        Fin (orthDS inp.m₀ inp.q inp.ε).toNat) ≃ Fin (inp.q ^ 4))
    (eCol3 : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃
        ((Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)) ⊕
          Fin (orthDS inp.m₀ inp.q inp.ε).toNat))
    (heCol3_inl_inl : ∀ a, eCol3 (Sum.inl (eColLeft (Sum.inl a))) = Sum.inl (Sum.inl a))
    (heCol3_inl_inr : ∀ b, eCol3 (Sum.inl (eColLeft (Sum.inr b))) = Sum.inr b)
    (heCol3_inr : ∀ j, eCol3 (Sum.inr j) = Sum.inl (Sum.inr j))
    (x : Fin inp.sReps.length → ℂ) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let B₁ := buildB1Block inp
    let VS := buildVSBlock inp
    let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
    let VS_mat : Matrix (Fin dS) (Fin inp.sReps.length) ℂ := mProjVSMat dS inp.sReps.length VS
    let colLeft : Fin (inp.q ^ 4) → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ) :=
      fun l x' => match eColLeft.symm l with
        | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp) x' *ᵥ W.wLeft a
        | .inr b => fun s => x' s * VS_mat b s
    let eColMid : ((Fin (d₀ - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)) ⊕ Fin dS) ≃ (Fin d₀ ⊕ Fin dS) :=
      Equiv.sumCongr W.eWθ (Equiv.refl (Fin dS))
    let τ : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃ (Fin d₀ ⊕ Fin dS) := R.eIdx.trans finSumFinEquiv.symm
    let σ : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃ (Fin d₀ ⊕ Fin dS) := eCol3.trans eColMid
    let L_W' : Matrix (Fin d₀) (Fin d₀) ℂ := Matrix.reindex W.eWθ W.eWθ W.L_Wᵀ
    let P_mid : Matrix (Fin d₀ ⊕ Fin dS) (Fin d₀ ⊕ Fin dS) ℂ := Matrix.fromBlocks L_W' 0 0 1
    let P_col := P_mid.submatrix τ σ
    let M := mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
      (mProjB1Mat (d₀ + dS) inp.sReps.length B₁)
      (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀ (enumN1Vecs inp.ops inp.qMat).length Wθ α)
      (mProjVSMat dS inp.sReps.length VS) x
    R.P_row * Matrix.reindex R.eIdx.symm R.eIdx.symm M * P_col =
      Matrix.fromBlocks
        (fun i l => R.bTop i ⬝ᵥ colLeft l x)
        (fun i j => R.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wIn j))
        (fun r l => R.bBot r ⬝ᵥ colLeft l x)
        (fun r j => R.bBot r ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wIn j)) := by
  intro d₀ dS B₁ VS Wθ VS_mat colLeft eColMid τ σ L_W' P_mid P_col M
  let D := d₀ + dS
  let B₁_reidx : Matrix (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) (Fin inp.sReps.length) ℂ :=
    fun r s => mProjB1Mat D inp.sReps.length B₁ (R.eIdx r) s
  let rightCols : Matrix (Fin inp.sReps.length) (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ℂ :=
    fun s c => match c with
      | .inl l => colLeft l x s
      | .inr j => (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wIn j) s
  have hcol_Wθ : ∀ (s : Fin inp.sReps.length) (z : Fin (d₀ - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)),
      (∑ a : Fin d₀, (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) s a *
        L_W' a (W.eWθ z)) =
        (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ Sum.elim W.wLeft W.wIn z) s := by
    intro s z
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
  have hcol_Wθ_sum : ∀ (r : Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1))
      (z : Fin (d₀ - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)),
      (∑ i : Fin d₀, ((mProjB1Mat D inp.sReps.length B₁ *
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) :
            Matrix (Fin D) (Fin d₀) ℂ)) (R.eIdx r) i *
          L_W' i (W.eWθ z)) =
        ∑ s : Fin inp.sReps.length, B₁_reidx r s *
          (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ Sum.elim W.wLeft W.wIn z) s := fun r z => by
    calc (∑ i : Fin d₀, ((mProjB1Mat D inp.sReps.length B₁ *
          (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) :
            Matrix (Fin D) (Fin d₀) ℂ)) (R.eIdx r) i * L_W' i (W.eWθ z))
        = ∑ i : Fin d₀, (∑ s : Fin inp.sReps.length, B₁_reidx r s *
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) s i) * L_W' i (W.eWθ z) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
      _ = ∑ s : Fin inp.sReps.length, B₁_reidx r s *
            ∑ i : Fin d₀, (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) s i *
              L_W' i (W.eWθ z) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ s : Fin inp.sReps.length, B₁_reidx r s *
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ Sum.elim W.wLeft W.wIn z) s :=
            Finset.sum_congr rfl fun s _ => by rw [hcol_Wθ s z]
  have hM_col : Matrix.reindex R.eIdx.symm R.eIdx.symm M * P_col = B₁_reidx * rightCols := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [Fintype.sum_equiv τ (fun k => M (R.eIdx r) (R.eIdx k) * P_col k c)
      (fun p => M (R.eIdx r) (finSumFinEquiv p) * P_mid p (σ c))
      (fun k => by simp [τ, P_col])]
    have hW_eq : mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀
        (enumN1Vecs inp.ops inp.qMat).length Wθ α = W.Wθ_mat := W.hWθ_mat_def.symm
    have hM_entry : ∀ p : Fin d₀ ⊕ Fin dS,
        M (R.eIdx r) (finSumFinEquiv p) = match p with
          | .inl a => ((mProjB1Mat D inp.sReps.length B₁ *
              (mProjKSNOp (HypSplitData.ksnTransvAct inp) x * W.Wθ_matᵀ) :
                Matrix (Fin D) (Fin d₀) ℂ)) (R.eIdx r) a
          | .inr b => ((mProjB1Mat D inp.sReps.length B₁ *
              (Matrix.diagonal x * VS_matᵀ) :
                Matrix (Fin D) (Fin dS) ℂ)) (R.eIdx r) b := fun p => by
      dsimp only [M, mProjKSNMatrix]
      rw [Matrix.submatrix_apply, id_eq, finSumFinEquiv.symm_apply_apply]
      rcases p with a | b
      · rw [Matrix.fromCols_apply_inl, hW_eq, Matrix.mul_assoc]; rfl
      · rw [Matrix.fromCols_apply_inr, Matrix.mul_assoc]; rfl
    simp_rw [hM_entry, Fintype.sum_sum_type]
    rcases hc_split : eCol3 c with (a₀ | j₀) | b₀
    · have hσ : σ c = Sum.inl (W.eWθ (Sum.inl a₀)) := by simp [σ, hc_split, eColMid]
      have hc_eq : c = Sum.inl (eColLeft (Sum.inl a₀)) :=
        eCol3.injective (by rw [hc_split, heCol3_inl_inl])
      simp only [hσ, P_mid, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hcol_Wθ_sum r (Sum.inl a₀)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hc_eq]; simp [rightCols, colLeft, eColLeft.symm_apply_apply]
    · have hσ : σ c = Sum.inl (W.eWθ (Sum.inr j₀)) := by simp [σ, hc_split, eColMid]
      have hc_eq : c = Sum.inr j₀ := eCol3.injective (by rw [hc_split, heCol3_inr])
      simp only [hσ, P_mid, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hcol_Wθ_sum r (Sum.inr j₀)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hc_eq]; rfl
    · have hσ : σ c = Sum.inr b₀ := by simp [σ, hc_split, eColMid]
      have hc_eq : c = Sum.inl (eColLeft (Sum.inr b₀)) :=
        eCol3.injective (by rw [hc_split, heCol3_inl_inr])
      simp only [hσ, P_mid, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      have hcol_val : ∀ s, rightCols s c = x s * VS_mat b₀ s := fun s => by
        rw [hc_eq]; simp [rightCols, colLeft, eColLeft.symm_apply_apply]
      rw [Finset.sum_eq_single b₀
        (fun b _ hb => by simp [Matrix.one_apply, hb])
        (fun h => absurd (Finset.mem_univ b₀) h)]
      simp only [Matrix.one_apply_eq, mul_one]
      change ∑ s : Fin inp.sReps.length, B₁_reidx r s * (Matrix.diagonal x * VS_matᵀ) s b₀ = _
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hcol_val s]; congr 1
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_assoc, hM_col, ← Matrix.mul_assoc]
  rw [show R.P_row * B₁_reidx = Matrix.of (Sum.elim R.bTop R.bBot) from R.hP_row_eq.symm]
  ext r c
  rcases r with i | r' <;> rcases c with l | j
  · change ∑ s, R.bTop i s * colLeft l x s = ∑ s, R.bTop i s * colLeft l x s; rfl
  · change ∑ s, R.bTop i s * (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wIn j) s =
      ∑ s, R.bTop i s * (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wIn j) s; rfl
  · change ∑ s, R.bBot r' s * colLeft l x s = ∑ s, R.bBot r' s * colLeft l x s; rfl
  · change ∑ s, R.bBot r' s * (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wIn j) s =
      ∑ s, R.bBot r' s * (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wIn j) s; rfl

private lemma o6m_hA0_det_nonzero {inp : Orth2fGeomInput} {hv : ValidOrth2fGeomInput inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] {hm3 : inp.m₀ = 3} {hε : inp.ε = -1}
    {α : ℂ} {hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime}
    {hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF} {p₀ : Fin d.inp'.sReps.length}
    (R : O6mRowExt inp hv hF hm3 hε d p₀)
    (W : O6mWExt inp hv hF hm3 hε hp₀ hα d)
    (eColLeft : (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕
        Fin (orthDS inp.m₀ inp.q inp.ε).toNat) ≃ Fin (inp.q ^ 4))
    (colLeft : Fin (inp.q ^ 4) → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ))
    (hcolLeft_def : colLeft = fun l x => match eColLeft.symm l with
      | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wLeft a
      | .inr b => fun s => x s * mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length (buildVSBlock inp) b s)
    (hcolLeft_sOut_bot : ∀ i a, R.bBot i ⬝ᵥ colLeft a (fun s => if d.sOutPred s then (1 : ℂ) else 0) = 0) :
    (Matrix.of fun i l => R.bTop i ⬝ᵥ colLeft l (fun s => if d.sOutPred s then (1 : ℂ) else 0)).det ≠ 0 := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let B₁ := buildB1Block inp
  let VS := buildVSBlock inp
  let VS_mat : Matrix (Fin dS) (Fin inp.sReps.length) ℂ := mProjVSMat dS inp.sReps.length VS
  let sOutInd : Fin inp.sReps.length → ℂ := fun s => if d.sOutPred s then 1 else 0
  let A₀ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ := fun i l => R.bTop i ⬝ᵥ colLeft l sOutInd
  have hsrg := hv.b1_vs_srg_spec
  dsimp only at hsrg
  obtain ⟨hB1_len, hVS_len, _, hB1_span, hVS_ind, hVS_span⟩ := hsrg
  have hfinKer : Module.finrank ℂ (LinearMap.ker (o6mPSMat inp).toLin') = inp.q ^ 4 + (inp.q ^ 2 + 1) := by
    have hB1_ind := hv.b1_vs_srg_spec.2.2.1
    have hfin : Module.finrank ℂ (LinearMap.ker
        (((((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) -
            ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)) * (inp.sReps.length : ℂ))⁻¹ •
          ((adjSMat inp - ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) • 1) *
            ((inp.sReps.length : ℂ) • 1 - allOnesMat inp.sReps.length ℂ))).toLin') =
        inp.q ^ 4 + (inp.q ^ 2 + 1) := by
      rw [← hB1_span, finrank_span_eq_card hB1_ind, Fintype.card_fin, hB1_len, hm3, hε,
        o6m_dim_sum inp.q hv.hq_ge2]
      ring
    exact hfin
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  rcases hdet with ⟨c, hc_nz, hc0⟩
  apply hc_nz
  let y_part : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ :=
    ∑ l : Fin (inp.q ^ 4), match eColLeft.symm l with
      | .inl a => c l • W.wLeft a
      | .inr _ => 0
  let z_part : Fin inp.sReps.length → ℂ :=
    ∑ l : Fin (inp.q ^ 4), match eColLeft.symm l with
      | .inl _ => 0
      | .inr b => c l • fun s => VS_mat b s
  have hy_mem : y_part ∈ LinearMap.range (eThetaCMat inp α).toLin' :=
    Submodule.sum_mem _ fun l _ => by
      rcases eColLeft.symm l with a | b
      · exact Submodule.smul_mem _ _ (W.hwLeft_mem a)
      · exact Submodule.zero_mem _
  have hz_mem : z_part ∈ vSubspace inp := by
    rw [← mem_range_PS_iff_mem_vSubspace hv]
    dsimp only [rSC, s2C]
    rw [← hVS_span]
    refine Submodule.sum_mem _ fun l _ => ?_
    rcases eColLeft.symm l with a | b
    · exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨b.cast hVS_len.symm, ?_⟩
      ext s
      change ((VS[b.cast hVS_len.symm].getD s.1 0 : ℤ) : ℂ) = VS_mat b s
      dsimp only [VS_mat, mProjVSMat]
      rw [List.getD_eq_getElem?_getD (l := VS),
        List.getElem?_eq_getElem (show b.1 < VS.length from by rw [hVS_len]; exact b.2),
        Option.getD_some]; rfl
  let u : Fin inp.sReps.length → ℂ :=
    mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ y_part +
      fun s => sOutInd s * z_part s
  have hu_eq : u = ∑ l : Fin (inp.q ^ 4), c l • colLeft l sOutInd := by
    ext s
    have hy_s : (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ y_part) s =
        ∑ l : Fin (inp.q ^ 4), match eColLeft.symm l with
          | .inl a => c l * (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ W.wLeft a) s
          | .inr _ => 0 := by
      let f : Fin (inp.q ^ 4) → (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ) :=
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
        ∑ l : Fin (inp.q ^ 4), match eColLeft.symm l with
          | .inl _ => 0
          | .inr b => c l * (sOutInd s * VS_mat b s) := by
      simp only [z_part, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases hl : eColLeft.symm l with a | b <;> simp [hl, mul_left_comm]
    change (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ y_part) s +
        sOutInd s * z_part s = _
    rw [hy_s, hz_s, ← Finset.sum_add_distrib]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcolLeft_def]; dsimp only [VS_mat, VS, dS]
    rcases hl : eColLeft.symm l with a | b <;> simp
  have hbTop_u : ∀ i : Fin (inp.q ^ 4), R.bTop i ⬝ᵥ u = 0 := fun i => by
    have hi := congrFun hc0 i
    simp only [A₀, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [hu_eq]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← hi]
    simp only [Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by
      dsimp only [sOutInd]; ring
  have hbBot_u : ∀ r : Fin (inp.q ^ 2 + 1), R.bBot r ⬝ᵥ u = 0 := fun r => by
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
        LinearMap.ker (o6mPSMat inp).toLin' := hB1_span ▸ Submodule.subset_span ⟨i, rfl⟩
    have hspan_row : LinearMap.ker (o6mPSMat inp).toLin' =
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
    thm32_ker_Mproj_1SOut d hm3_le hp₀ hα hy_mem hz_mem hu_vSub
  have hz'_0 : z' = 0 := by
    let hv' := o6m_hv' d hm3
    letI : Field (F2qCarrier d.inp'.ops) := instF
    haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
    have hbot := vSubspace_o4m_eq_bot hv' (by change inp.m₀ - 1 = 2; omega) hε
    rw [hbot, Submodule.mem_bot] at hz'
    exact hz'
  have hz_part0 : z_part = 0 := by rw [← hz'_eq, hz'_0]; exact (d.liftVS_linear hm3_le).map_zero
  have hc_inr : ∀ b : Fin dS, c (eColLeft (Sum.inr b)) = 0 := fun b => by
    have hz_eq : z_part = ∑ i : Fin VS.length,
        c (eColLeft (Sum.inr (i.cast hVS_len))) •
          (fun s : Fin inp.sReps.length => ((VS[i].getD s.1 0 : ℤ) : ℂ)) := by
      dsimp only [z_part]
      trans ∑ x : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕
            Fin (orthDS inp.m₀ inp.q inp.ε).toNat,
          match x with | Sum.inl _ => (0 : Fin inp.sReps.length → ℂ) | Sum.inr b' => c (eColLeft (Sum.inr b')) • fun s => VS_mat b' s
      · exact (Fintype.sum_equiv eColLeft
          (fun x => match x with | Sum.inl _ => 0 | Sum.inr b' => c (eColLeft (Sum.inr b')) • fun s => VS_mat b' s)
          (fun l => match eColLeft.symm l with | Sum.inl _ => 0 | Sum.inr b' => c l • fun s => VS_mat b' s)
          (fun x => by rcases x with a | b <;> simp [eColLeft.symm_apply_apply])).symm
      rw [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add]
      refine Fintype.sum_equiv (finCongr hVS_len.symm) _ _ fun b' => ?_
      dsimp only [finCongr]
      congr 1
      ext s
      dsimp only [VS_mat, mProjVSMat]
      rw [List.getD_eq_getElem?_getD (l := VS),
        List.getElem?_eq_getElem (show b'.1 < VS.length from by rw [hVS_len]; exact b'.2),
        Option.getD_some]; rfl
    have hlin := Fintype.linearIndependent_iff.1 hVS_ind
      (fun i : Fin VS.length => c (eColLeft (Sum.inr (i.cast hVS_len))))
      (hz_eq.symm.trans hz_part0)
    simpa using hlin (b.cast hVS_len.symm)
  let w'd : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length → ℂ) :=
    fun j => W.w'_row j
  have hy'_in : y' ∈ Submodule.span ℂ (Set.range w'd) := by
    have hsp : Submodule.span ℂ (Set.range w'd) = LinearMap.range (eThetaCMat d.inp' α).toLin' :=
      W.hw'_span
    rw [hsp]; exact hy'
  rw [Submodule.mem_span_range_iff_exists_fun] at hy'_in
  obtain ⟨d_coeff, hd_coeff⟩ := hy'_in
  have hy_diff : (∑ a : Fin (d₀ - (inp.q ^ 2 + 1)), c (eColLeft (Sum.inl a)) • W.wLeft a) -
      ∑ j : Fin (inp.q ^ 2 + 1), d_coeff j • W.wIn j = 0 := by
    have hy1 : y_part = ∑ a, c (eColLeft (Sum.inl a)) • W.wLeft a := by
      dsimp only [y_part]
      trans ∑ x : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕
            Fin (orthDS inp.m₀ inp.q inp.ε).toNat,
          match x with
          | Sum.inl a => c (eColLeft (Sum.inl a)) • W.wLeft a
          | Sum.inr _ => (0 : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
      · exact (Fintype.sum_equiv eColLeft
          (fun x => match x with | Sum.inl a => c (eColLeft (Sum.inl a)) • W.wLeft a | Sum.inr _ => 0)
          (fun l => match eColLeft.symm l with | Sum.inl a => c l • W.wLeft a | Sum.inr _ => 0)
          (fun x => by rcases x with a | b <;> simp [eColLeft.symm_apply_apply])).symm
      rw [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
    have hy2 : d.liftWTheta hm3_le y' = ∑ j, d_coeff j • W.wIn j := by
      rw [← hd_coeff]
      change d.liftWTheta_linear hm3_le (∑ j, d_coeff j • W.w'_row j) = _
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
    rw [hl']; exact hc_inr b

private def o6mEColLeft (inp : Orth2fGeomInput) (hq2 : 2 ≤ inp.q) (hm3 : inp.m₀ = 3)
    (hε : inp.ε = -1) :
    (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕
      Fin (orthDS inp.m₀ inp.q inp.ε).toNat) ≃ Fin (inp.q ^ 4) :=
  finSumFinEquiv.trans (finCongr (by rw [hm3, hε]; exact o6m_d0_sub_add_dS inp.q hq2))

private noncomputable def o6mColLeft (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    Fin (inp.q ^ 4) → (Fin inp.sReps.length → ℂ) → (Fin inp.sReps.length → ℂ) :=
  let W := buildO6mWExt inp hv hF hm3 hε hp₀ hα d
  let eColLeft := o6mEColLeft inp hv.hq_ge2 hm3 hε
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let VS_mat : Matrix (Fin dS) (Fin inp.sReps.length) ℂ := mProjVSMat dS inp.sReps.length (buildVSBlock inp)
  fun l x => match eColLeft.symm l with
    | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ W.wLeft a
    | .inr b => fun s => x s * VS_mat b s

noncomputable def buildO6mKSNBlock (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length) :
    O6mKSNBlock inp hv hF hm3 hε hp₀ hα :=
  let hm3_le : 3 ≤ inp.m₀ := by omega
  let hq2 : 2 ≤ inp.q := hv.hq_ge2
  let R := buildO6mRowExt inp hv hF hm3 hε d p₀
  let W := buildO6mWExt inp hv hF hm3 hε hp₀ hα d
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let eColLeft := o6mEColLeft inp hq2 hm3 hε
  let VS := buildVSBlock inp
  let VS_mat : Matrix (Fin dS) (Fin inp.sReps.length) ℂ := mProjVSMat dS inp.sReps.length VS
  let colLeft := o6mColLeft inp hv hF hm3 hε hp₀ hα d
  let hcolLeft_lin : ∀ a (c₁ c₂ : ℂ) (x₁ x₂ : Fin inp.sReps.length → ℂ),
      colLeft a (c₁ • x₁ + c₂ • x₂) = c₁ • colLeft a x₁ + c₂ • colLeft a x₂ := fun a c₁ c₂ x₁ x₂ => by
    dsimp only [colLeft, o6mColLeft]
    rcases eColLeft.symm a with a' | b'
    · ext s
      simp only [Matrix.mulVec, dotProduct, mProjKSNOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [add_mul, mul_assoc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    · ext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  let hcolLeft_sOut_bot : ∀ i a, R.bBot i ⬝ᵥ colLeft a (fun s => if d.sOutPred s then (1 : ℂ) else 0) = 0 := by
    intro i a
    dsimp only [colLeft, o6mColLeft]
    rcases eColLeft.symm a with a' | b'
    · refine Fin.cases ?_ (fun k => ?_) i
      · exact phi0Vec_dot_M_sOut_eq_zero hv hF d hm3 hε hp₀ hα (W.hwLeft_mem a')
      · exact liftVS_dot_M_sOut_eq_zero hv hF d hm3_le (R.hv2_sum0 k) (W.wLeft a')
    · refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hs : d.sOutPred s
      · have hu : d.sOutPoint (d.sOutEquiv ⟨s, hs⟩) = s :=
          congrArg Subtype.val (d.sOutEquiv.symm_apply_apply ⟨s, hs⟩)
        have hbot0 : R.bBot i (d.sOutPoint (d.sOutEquiv ⟨s, hs⟩)) = 0 := by
          rw [R.hbBot_def]
          exact Fin.cases (phi0Vec_out hv hF d _) (fun k => d.liftVS_out hm3_le (R.v2Basis k) _) i
        rw [← hu, hbot0, zero_mul]
      · simp only [if_neg hs, zero_mul, mul_zero]
  let eCol3 : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃
      ((Fin (d₀ - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)) ⊕ Fin dS) :=
    { toFun := fun x => match x with
        | .inl l => match eColLeft.symm l with
          | .inl a => Sum.inl (Sum.inl a)
          | .inr b => Sum.inr b
        | .inr j => Sum.inl (Sum.inr j)
      invFun := fun y => match y with
        | .inl (.inl a) => Sum.inl (eColLeft (Sum.inl a))
        | .inl (.inr j) => Sum.inr j
        | .inr b => Sum.inl (eColLeft (Sum.inr b))
      left_inv := fun x => by rcases x with l | j <;> simp [eColLeft.apply_symm_apply]; cases h : eColLeft.symm l <;> simp [← h]
      right_inv := fun y => by rcases y with (a | j) | b <;> simp }
  let eColMid : ((Fin (d₀ - (inp.q ^ 2 + 1)) ⊕ Fin (inp.q ^ 2 + 1)) ⊕ Fin dS) ≃ (Fin d₀ ⊕ Fin dS) :=
    Equiv.sumCongr W.eWθ (Equiv.refl (Fin dS))
  let τ : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃ (Fin d₀ ⊕ Fin dS) := R.eIdx.trans finSumFinEquiv.symm
  let σ : (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ≃ (Fin d₀ ⊕ Fin dS) := eCol3.trans eColMid
  let L_W' : Matrix (Fin d₀) (Fin d₀) ℂ := Matrix.reindex W.eWθ W.eWθ W.L_Wᵀ
  let P_mid : Matrix (Fin d₀ ⊕ Fin dS) (Fin d₀ ⊕ Fin dS) ℂ := Matrix.fromBlocks L_W' 0 0 1
  let P_col : Matrix (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1))
      (Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1)) ℂ := P_mid.submatrix τ σ
  let hP_mid_det : P_mid.det ≠ 0 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
      Matrix.det_reindex_self W.eWθ W.L_Wᵀ, Matrix.det_transpose]
    exact W.hL_W_det
  let hP_col_det : P_col.det ≠ 0 := o6m_hP_col_det P_mid hP_mid_det τ σ
  let hdecomp := fun x => o6m_hdecomp R W eColLeft eCol3
    (fun a => by simp [eCol3]) (fun b => by simp [eCol3]) (fun j => by simp [eCol3]) x
  let sOutInd : Fin inp.sReps.length → ℂ := fun s => if d.sOutPred s then 1 else 0
  let A₀ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ := fun i l => R.bTop i ⬝ᵥ colLeft l sOutInd
  let hA₀_det : A₀.det ≠ 0 :=
    o6m_hA0_det_nonzero R W eColLeft colLeft (by dsimp only [colLeft, o6mColLeft]) hcolLeft_sOut_bot
  { d := d
    p₀ := p₀
    eS' := R.eS'
    v2Basis := R.v2Basis
    hv2_def := R.hv2_def
    bTop := R.bTop
    bBot := R.bBot
    hbBot_def := R.hbBot_def
    wLeft := W.wLeft
    w'_row := W.w'_row
    hw'_ind := W.hw'_ind
    hw'_span := W.hw'_span
    wIn := W.wIn
    hwIn_def := W.hwIn_def
    colLeft := colLeft
    hcolLeft_lin := hcolLeft_lin
    hcolLeft_sOut_bot := hcolLeft_sOut_bot
    eIdx := R.eIdx
    P_row := R.P_row
    P_col := P_col
    hP_row_det := R.hP_row_det
    hP_col_det := hP_col_det
    A₀ := A₀
    A₀inv := A₀⁻¹
    hA₀l := Matrix.nonsing_inv_mul A₀ (isUnit_iff_ne_zero.2 hA₀_det)
    hA₀r := Matrix.mul_nonsing_inv A₀ (isUnit_iff_ne_zero.2 hA₀_det)
    hA₀_def := fun _ _ => rfl
    hdecomp := hdecomp }

lemma buildO6mKSNBlock_bTop_mem_kerPS (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length)
    (i : Fin (inp.q ^ 4)) :
    let A := adjSMat inp
    let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
    let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
    let J := allOnesMat inp.sReps.length ℂ
    let PS : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
      (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))
    (buildO6mKSNBlock inp hv hF hm3 hε hp₀ hα d p₀).bTop i ∈ LinearMap.ker PS.toLin' :=
  (buildO6mRowExt inp hv hF hm3 hε d p₀).hbTop_mem i

lemma buildO6mKSNBlock_colLeft_repr (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length) :
    let B := buildO6mKSNBlock inp hv hF hm3 hε hp₀ hα d p₀
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    ∃ (eColLeft : (Fin (d₀ - (inp.q ^ 2 + 1)) ⊕ Fin dS) ≃ Fin (inp.q ^ 4))
      (VS_mat : Matrix (Fin dS) (Fin inp.sReps.length) ℂ),
      (∀ a, B.wLeft a ∈ LinearMap.range (eThetaCMat inp α).toLin') ∧
      (∀ b, (fun s => VS_mat b s) ∈ vSubspace inp) ∧
      ∀ l x, B.colLeft l x = match eColLeft.symm l with
        | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ B.wLeft a
        | .inr b => fun s => x s * VS_mat b s := by
  let W := buildO6mWExt inp hv hF hm3 hε hp₀ hα d
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let eColLeft := o6mEColLeft inp hv.hq_ge2 hm3 hε
  let VS := buildVSBlock inp
  let VS_mat : Matrix (Fin dS) (Fin inp.sReps.length) ℂ := mProjVSMat dS inp.sReps.length VS
  have hsrg := hv.b1_vs_srg_spec
  dsimp only at hsrg
  have hVS_len := hsrg.2.1
  have hVS_span := hsrg.2.2.2.2.2
  refine ⟨eColLeft, VS_mat, W.hwLeft_mem, fun b => ?_, fun l x => ?_⟩
  · rw [← mem_range_PS_iff_mem_vSubspace hv]
    dsimp only [rSC, s2C]
    rw [← hVS_span]
    refine Submodule.subset_span ⟨b.cast hVS_len.symm, ?_⟩
    ext s
    change ((VS[b.cast hVS_len.symm].getD s.1 0 : ℤ) : ℂ) = VS_mat b s
    dsimp only [VS_mat, mProjVSMat]
    rw [List.getD_eq_getElem?_getD (l := VS),
      List.getElem?_eq_getElem (show b.1 < VS.length from by rw [hVS_len]; exact b.2),
      Option.getD_some]; rfl
  · dsimp only [buildO6mKSNBlock, o6mColLeft]
    rcases eColLeft.symm l with a | b <;> rfl

end BlockBuilder

section BlockProperties

variable {inp : Orth2fGeomInput} {hv : ValidOrth2fGeomInput inp}
variable [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
variable [CharP (F2qCarrier inp.ops) 2] {hm3 : inp.m₀ = 3} {hε : inp.ε = -1}
variable {α : ℂ} {hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime}
variable {hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0}

lemma o6m_wIn_mem_range (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα) (j : Fin (inp.q ^ 2 + 1)) :
    (B.w'_row j : Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ) ∈
      LinearMap.range (eThetaCMat B.d.inp' α).toLin' := by
  let w : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ) :=
    fun k => B.w'_row k
  have hmem : w j ∈ Submodule.span ℂ (Set.range w) := Submodule.subset_span ⟨j, rfl⟩
  have hsp : Submodule.span ℂ (Set.range w) = LinearMap.range (eThetaCMat B.d.inp' α).toLin' :=
    B.hw'_span
  exact hsp ▸ hmem

lemma o6m_E0_eq_zero (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα)
    (x : Fin inp.sReps.length → ℂ) (j : Fin (inp.q ^ 2 + 1)) :
    B.bBot 0 ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ B.wIn j) = 0 := by
  rw [B.hbBot_def, B.hwIn_def]; dsimp only; rw [Fin.cases_zero]
  exact phi0Vec_dot_M_any_liftWTheta_eq_zero hv hF B.d hm3 hε hp₀ hα
    (o6m_wIn_mem_range B j) x

lemma o6m_Dprime_sOut_eq_zero (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα)
    (u₀ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
    (k : Fin (inp.q ^ 2)) (j : Fin (inp.q ^ 2 + 1)) :
    B.bBot k.succ ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
      (fun s => if s = B.d.sOutPoint u₀ then (1 : ℂ) else 0) *ᵥ B.wIn j) = 0 := by
  rw [B.hbBot_def, B.hwIn_def]; dsimp only; rw [Fin.cases_succ]
  exact liftVS_dot_M_sOut_liftWTheta_eq_zero hv hF B.d (by omega) _ _ u₀

lemma o6m_Dprime_sCone_eq (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα)
    (s₀' : Fin B.d.inp'.sReps.length) (k : Fin (inp.q ^ 2)) (j : Fin (inp.q ^ 2 + 1)) :
    B.bBot k.succ ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
      (fun s => if s = B.d.sConePoint (by omega) 0 s₀' then (1 : ℂ) else 0) *ᵥ B.wIn j) =
      (inp.q + 1 : ℂ)⁻¹ *
        ((uVec' B.d.inp' α s₀' (B.eS' k).1 - uVec' B.d.inp' α s₀' B.p₀) ⬝ᵥ B.w'_row j) := by
  have hm3_le : 3 ≤ inp.m₀ := by omega
  let hv' := o6m_hv' B.d hm3
  letI : Field (F2qCarrier B.d.inp'.ops) := instF
  haveI : CharP (F2qCarrier B.d.inp'.ops) 2 := ‹_›
  rw [B.hbBot_def, B.hwIn_def]; dsimp only; rw [Fin.cases_succ,
    liftVS_dot_M_sCone_liftWTheta_eq hv hF B.d hm3_le (B.v2Basis k) (B.w'_row j) s₀']
  let wj : Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ := B.w'_row j
  change _ = (inp.q + 1 : ℂ)⁻¹ *
      ((uVec' B.d.inp' α s₀' (B.eS' k).1 - uVec' B.d.inp' α s₀' B.p₀) ⬝ᵥ wj)
  have h1 : B.v2Basis k ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct B.d.inp')
      (fun s' => if s' = s₀' then (1 : ℂ) else 0) *ᵥ wj) =
      (vFiber' B.d.inp' s₀' (B.eS' k).1 - vFiber' B.d.inp' s₀' B.p₀) ⬝ᵥ wj := by
    simp only [dotProduct, Matrix.mulVec, mProjKSNOp, vFiber', Pi.sub_apply]
    have hv2 : ∀ s', B.v2Basis k s' = if s' = (B.eS' k).1 then (1 : ℂ) else if s' = B.p₀ then -1 else 0 :=
      B.hv2_def k
    simp_rw [hv2]
    have hne : (B.eS' k).1 ≠ B.p₀ := (B.eS' k).2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (B.eS' k).1), if_pos rfl, one_mul,
      ← Finset.add_sum_erase (Finset.univ.erase (B.eS' k).1) _
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      if_neg hne.symm, if_pos rfl, neg_one_mul]
    have h0 : (∑ x ∈ (Finset.univ.erase (B.eS' k).1).erase B.p₀,
        (if x = (B.eS' k).1 then (1 : ℂ) else if x = B.p₀ then -1 else 0) *
          ∑ w', (if HypSplitData.ksnTransvAct B.d.inp' w' x = s₀' then (1 : ℂ) else 0) * wj w') = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [if_neg (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1,
          if_neg (Finset.mem_erase.1 hx).1, zero_mul]
    rw [h0, add_zero, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w' _ => by ring
  rw [h1]
  have heig : eThetaCMat B.d.inp' α *ᵥ wj =
      ((inp.q : ℂ) * ((inp.q : ℂ) + 1)) • wj := by
    obtain ⟨u', hu'⟩ := o6m_wIn_mem_range B j
    have hu'' : eThetaCMat B.d.inp' α *ᵥ u' = wj := hu'
    have hsq := eThetaCMat_sq_eq hv' hp₀ hα
    have hm2 : B.d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
    have hpow : (B.d.inp'.q : ℂ) ^ (B.d.inp'.m₀ - 1) = (inp.q : ℂ) := by
      rw [hm2, pow_one]; rfl
    rw [hpow] at hsq
    calc eThetaCMat B.d.inp' α *ᵥ wj
        = (eThetaCMat B.d.inp' α * eThetaCMat B.d.inp' α) *ᵥ u' := by
            rw [← hu'', Matrix.mulVec_mulVec]
      _ = (((inp.q : ℂ) * ((B.d.inp'.q : ℂ) + 1)) • eThetaCMat B.d.inp' α) *ᵥ u' := by
            rw [hsq]
      _ = ((inp.q : ℂ) * ((inp.q : ℂ) + 1)) • wj := by
            rw [Matrix.smul_mulVec, hu'']; rfl
  have hswap : ∀ p s',
      (uVec' B.d.inp' α p s') ⬝ᵥ wj =
        ((inp.q : ℂ) * ((inp.q : ℂ) + 1)) * (vFiber' B.d.inp' p s' ⬝ᵥ wj) := fun p s' => by
    calc uVec' B.d.inp' α p s' ⬝ᵥ wj
        = (eThetaCMat B.d.inp' α *ᵥ vFiber' B.d.inp' p s') ⬝ᵥ wj := rfl
      _ = vFiber' B.d.inp' p s' ⬝ᵥ ((eThetaCMat B.d.inp' α)ᵀ *ᵥ wj) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = vFiber' B.d.inp' p s' ⬝ᵥ (eThetaCMat B.d.inp' α *ᵥ wj) := by
            rw [eThetaCMat_symm hv' hp₀ hα]
      _ = vFiber' B.d.inp' p s' ⬝ᵥ (((inp.q : ℂ) * ((inp.q : ℂ) + 1)) • wj) := by
            rw [heig]
      _ = ((inp.q : ℂ) * ((inp.q : ℂ) + 1)) * (vFiber' B.d.inp' p s' ⬝ᵥ wj) := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w' _ => by ring
  have hsub_dot : (uVec' B.d.inp' α s₀' (B.eS' k).1 - uVec' B.d.inp' α s₀' B.p₀) ⬝ᵥ wj =
      ((inp.q : ℂ) * ((inp.q : ℂ) + 1)) *
        ((vFiber' B.d.inp' s₀' (B.eS' k).1 - vFiber' B.d.inp' s₀' B.p₀) ⬝ᵥ wj) := by
    rw [sub_dotProduct, sub_dotProduct, hswap, hswap, mul_sub]
  rw [hsub_dot]
  have hq0 : (inp.q : ℂ) ≠ 0 := by exact_mod_cast (by have := hv.hq_ge2; omega : inp.q ≠ 0)
  have hq1 : (inp.q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by have := hv.hq_ge2; omega : inp.q + 1 ≠ 0)
  field_simp [hq0, hq1]

/-- For any `p₀`, `o4m_three_point_rank_q2` yields `(p₁, p₂, t₂)` and nonzero `c_star`
spanning `ker D'(y_{S'})` where `y_{S'} = e_{cone(0, p₀)} + t₂ e_{cone(0, p₁)} + t₂² e_{cone(0, p₂)}`. -/
theorem o6m_Dprime_three_pt_ker (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα) :
    let hm3_le : 3 ≤ inp.m₀ := by omega
    ∃ p₁ p₂ : Fin B.d.inp'.sReps.length, B.p₀ ≠ p₁ ∧ B.p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      ∃ t₂ ∈ Finset.Icc (1 : ℕ) (2 * inp.q ^ 2 + 1),
      ∃ (y_star : Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ)
        (c_star : Fin (inp.q ^ 2 + 1) → ℂ),
        y_star ∈ LinearMap.range (eThetaCMat B.d.inp' α).toLin' ∧
        y_star ≠ 0 ∧ c_star ≠ 0 ∧
        (∑ j : Fin (inp.q ^ 2 + 1),
          c_star j • (B.w'_row j : Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ) = y_star) ∧
        let yS' : Fin inp.sReps.length → ℂ := fun s =>
          (if s = B.d.sConePoint hm3_le 0 B.p₀ then (1 : ℂ) else 0) +
          (t₂ : ℂ) * (if s = B.d.sConePoint hm3_le 0 p₁ then 1 else 0) +
          ((t₂ : ℂ) ^ 2) * (if s = B.d.sConePoint hm3_le 0 p₂ then 1 else 0)
        let D' : Matrix (Fin (inp.q ^ 2)) (Fin (inp.q ^ 2 + 1)) ℂ := fun k j =>
          B.bBot k.succ ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) yS' *ᵥ B.wIn j)
        D' *ᵥ c_star = 0 ∧
        ∀ u : Fin (inp.q ^ 2 + 1) → ℂ, D' *ᵥ u = 0 → ∃ c : ℂ, u = c • c_star := by
  intro hm3_le
  let hv' := o6m_hv' B.d hm3
  letI : Field (F2qCarrier B.d.inp'.ops) := instF
  haveI : CharP (F2qCarrier B.d.inp'.ops) 2 := ‹_›
  have hm2 : B.d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  have hε' : B.d.inp'.ε = -1 := hε
  obtain ⟨p₁, p₂, hp01, hp02, hp12, t₂, ht₂, y_star, hy_star_mem, hy_star_ne, hy_orth, hy_uniq⟩ :=
    o4m_three_point_rank_q2 hv' hF hm2 hε' hp₀ hα B.p₀
  let w'd : Fin (inp.q ^ 2 + 1) → (Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ) :=
    fun j => B.w'_row j
  have hy_in_span : y_star ∈ Submodule.span ℂ (Set.range w'd) := by
    have hsp : Submodule.span ℂ (Set.range w'd) = LinearMap.range (eThetaCMat B.d.inp' α).toLin' :=
      B.hw'_span
    rw [hsp]; exact hy_star_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hy_in_span
  obtain ⟨c_star, hc_star⟩ := hy_in_span
  have hc_star_ne : c_star ≠ 0 := fun h0 => hy_star_ne (by rw [← hc_star, h0]; simp)
  refine ⟨p₁, p₂, hp01, hp02, hp12, t₂, ht₂, y_star, c_star, hy_star_mem, hy_star_ne, hc_star_ne,
    hc_star, ?_⟩
  intro yS' D'
  have hD'_dot : ∀ (u : Fin (inp.q ^ 2 + 1) → ℂ) (k : Fin (inp.q ^ 2)),
      (D' *ᵥ u) k = (inp.q + 1 : ℂ)⁻¹ *
        (( (uVec' B.d.inp' α B.p₀ (B.eS' k).1 + (t₂ : ℂ) • uVec' B.d.inp' α p₁ (B.eS' k).1 +
             ((t₂ : ℂ) ^ 2) • uVec' B.d.inp' α p₂ (B.eS' k).1) -
           (uVec' B.d.inp' α B.p₀ B.p₀ + (t₂ : ℂ) • uVec' B.d.inp' α p₁ B.p₀ +
             ((t₂ : ℂ) ^ 2) • uVec' B.d.inp' α p₂ B.p₀) ) ⬝ᵥ
         ∑ j : Fin (inp.q ^ 2 + 1), u j • w'd j) := fun u k => by
    have hyS'_eq : yS' = (fun s => if s = B.d.sConePoint hm3_le 0 B.p₀ then (1 : ℂ) else 0) +
        (t₂ : ℂ) • (fun s => if s = B.d.sConePoint hm3_le 0 p₁ then (1 : ℂ) else 0) +
        ((t₂ : ℂ) ^ 2) • (fun s => if s = B.d.sConePoint hm3_le 0 p₂ then (1 : ℂ) else 0) := by
      ext s; simp [yS']
    have hyS'_lin : ∀ j, B.bBot k.succ ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) yS' *ᵥ B.wIn j) =
        (B.bBot k.succ ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
          (fun s => if s = B.d.sConePoint hm3_le 0 B.p₀ then 1 else 0) *ᵥ B.wIn j)) +
        (t₂ : ℂ) * (B.bBot k.succ ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
          (fun s => if s = B.d.sConePoint hm3_le 0 p₁ then 1 else 0) *ᵥ B.wIn j)) +
        ((t₂ : ℂ) ^ 2) * (B.bBot k.succ ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
          (fun s => if s = B.d.sConePoint hm3_le 0 p₂ then 1 else 0) *ᵥ B.wIn j)) := fun j => by
      rw [hyS'_eq, mProjKSNOp_dot_add, mProjKSNOp_dot_add, mProjKSNOp_dot_smul, mProjKSNOp_dot_smul]
    trans ∑ j : Fin (inp.q ^ 2 + 1), D' k j * u j
    · rfl
    dsimp only [D']
    simp_rw [hyS'_lin, o6m_Dprime_sCone_eq B]
    have hw_sum : ∀ v : Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ,
        (∑ j : Fin (inp.q ^ 2 + 1), (v ⬝ᵥ w'd j) * u j) =
          v ⬝ᵥ ∑ j : Fin (inp.q ^ 2 + 1), u j • w'd j := fun v => by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun j _ => by ring
    have hcomb : ∀ j,
        (uVec' B.d.inp' α B.p₀ (B.eS' k).1 - uVec' B.d.inp' α B.p₀ B.p₀) ⬝ᵥ w'd j +
        (t₂ : ℂ) * ((uVec' B.d.inp' α p₁ (B.eS' k).1 - uVec' B.d.inp' α p₁ B.p₀) ⬝ᵥ w'd j) +
        (t₂ : ℂ) ^ 2 * ((uVec' B.d.inp' α p₂ (B.eS' k).1 - uVec' B.d.inp' α p₂ B.p₀) ⬝ᵥ w'd j) =
        ((uVec' B.d.inp' α B.p₀ (B.eS' k).1 + (t₂ : ℂ) • uVec' B.d.inp' α p₁ (B.eS' k).1 +
            ((t₂ : ℂ) ^ 2) • uVec' B.d.inp' α p₂ (B.eS' k).1) -
          (uVec' B.d.inp' α B.p₀ B.p₀ + (t₂ : ℂ) • uVec' B.d.inp' α p₁ B.p₀ +
            ((t₂ : ℂ) ^ 2) • uVec' B.d.inp' α p₂ B.p₀)) ⬝ᵥ w'd j := fun j => by
      simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    trans (inp.q + 1 : ℂ)⁻¹ * ∑ j : Fin (inp.q ^ 2 + 1),
        (((uVec' B.d.inp' α B.p₀ (B.eS' k).1 - uVec' B.d.inp' α B.p₀ B.p₀) ⬝ᵥ w'd j +
          (t₂ : ℂ) * ((uVec' B.d.inp' α p₁ (B.eS' k).1 - uVec' B.d.inp' α p₁ B.p₀) ⬝ᵥ w'd j) +
          (t₂ : ℂ) ^ 2 * ((uVec' B.d.inp' α p₂ (B.eS' k).1 - uVec' B.d.inp' α p₂ B.p₀) ⬝ᵥ w'd j)) *
         u j)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by change _ = _; ring
    · congr 1; simp_rw [hcomb]; exact hw_sum _
  refine ⟨?_, ?_⟩
  · ext k
    rw [hD'_dot c_star k, hc_star, Pi.zero_apply, sub_dotProduct, hy_orth (B.eS' k).1, hy_orth B.p₀,
      sub_self, mul_zero]
  · intro u hu
    let y' : Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ :=
      ∑ j : Fin (inp.q ^ 2 + 1), u j • w'd j
    have hy'_mem : y' ∈ LinearMap.range (eThetaCMat B.d.inp' α).toLin' := by
      have hsp : Submodule.span ℂ (Set.range w'd) = LinearMap.range (eThetaCMat B.d.inp' α).toLin' :=
        B.hw'_span
      rw [← hsp]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    let rowPt : Fin B.d.inp'.sReps.length → (Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ) :=
      fun s' => uVec' B.d.inp' α B.p₀ s' + (t₂ : ℂ) • uVec' B.d.inp' α p₁ s' +
        ((t₂ : ℂ) ^ 2) • uVec' B.d.inp' α p₂ s'
    have hq1 : (inp.q + 1 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by have := hv.hq_ge2; omega : inp.q + 1 ≠ 0))
    have hdiff0 : ∀ k : Fin (inp.q ^ 2), rowPt (B.eS' k).1 ⬝ᵥ y' = rowPt B.p₀ ⬝ᵥ y' := fun k => by
      have hk := congrFun hu k
      rw [hD'_dot u k, Pi.zero_apply] at hk
      have hd0 := (mul_eq_zero.1 hk).resolve_left hq1
      rw [sub_dotProduct] at hd0
      exact sub_eq_zero.1 hd0
    have hall_eq : ∀ s' : Fin B.d.inp'.sReps.length, rowPt s' ⬝ᵥ y' = rowPt B.p₀ ⬝ᵥ y' := fun s' => by
      by_cases hs' : s' = B.p₀
      · rw [hs']
      · have hk := hdiff0 (B.eS'.symm ⟨s', hs'⟩)
        rwa [show (B.eS' (B.eS'.symm ⟨s', hs'⟩)).1 = s' from
          congrArg Subtype.val (B.eS'.apply_symm_apply ⟨s', hs'⟩)] at hk
    have hsum_rowPt : (∑ s' : Fin B.d.inp'.sReps.length, rowPt s' ⬝ᵥ y') = 0 := by
      have hs0 : ∀ p, ∑ s' : Fin B.d.inp'.sReps.length, uVec' B.d.inp' α p s' = 0 := fun p =>
        uVec'_sum_eq_zero hv' hF hp₀ hα p
      have htot0 : ∑ s' : Fin B.d.inp'.sReps.length, rowPt s' = 0 := by
        ext w'
        simp only [Finset.sum_apply, rowPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 := congrFun (hs0 B.p₀) w'
        have h2 := congrFun (hs0 p₁) w'
        have h3 := congrFun (hs0 p₂) w'
        simp only [Finset.sum_apply, Pi.zero_apply] at h1 h2 h3
        rw [h1, h2, h3]; ring
      calc (∑ s', rowPt s' ⬝ᵥ y') = (∑ s', rowPt s') ⬝ᵥ y' := by
            simp only [dotProduct, Finset.sum_apply]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ => (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [htot0, zero_dotProduct]
    have hp0_zero : rowPt B.p₀ ⬝ᵥ y' = 0 := by
      have hs_eq : (∑ s' : Fin B.d.inp'.sReps.length, rowPt s' ⬝ᵥ y') =
          (B.d.inp'.sReps.length : ℂ) * (rowPt B.p₀ ⬝ᵥ y') := by
        rw [Finset.sum_congr rfl fun s' _ => hall_eq s', Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_rowPt] at hs_eq
      have hS_ne : (B.d.inp'.sReps.length : ℂ) ≠ 0 := by
        rw [o6m_sCard' B.d hm3 hε]; positivity
      exact (mul_eq_zero.1 hs_eq.symm).resolve_left hS_ne
    have hall0 : ∀ s' : Fin B.d.inp'.sReps.length, rowPt s' ⬝ᵥ y' = 0 := fun s' => by
      rw [hall_eq s', hp0_zero]
    obtain ⟨c, hc⟩ := hy_uniq y' hy'_mem hall0
    refine ⟨c, ?_⟩
    have hdiff : ∑ j : Fin (inp.q ^ 2 + 1), (u j - c * c_star j) • w'd j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← smul_smul, ← Finset.smul_sum]
      change y' - c • ∑ j, c_star j • w'd j = 0
      rw [hc_star, hc, sub_self]
    have hlin := Fintype.linearIndependent_iff.1 (B.hw'_ind : LinearIndependent ℂ w'd) _ hdiff
    ext j; exact sub_eq_zero.1 (hlin j)

end BlockProperties

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

