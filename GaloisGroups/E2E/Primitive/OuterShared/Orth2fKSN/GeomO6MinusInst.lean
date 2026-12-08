/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO6MinusPullbackInst

/-!
# Genuine `O⁻_6(2^f)` `O6mKSNBundle` and Bounded Witness Non-Vanishing (`mProjKSNMatrix`)

Combines `o6m_g0_r12_eq_r21` (`GeomO6MinusG0`), `o6m_r21_exact` (`GeomO6MinusPullbackInst`),
and `o6m_Dprime_three_pt_ker` (`GeomO6MinusBlock`) via `{0, 1}²` finite differences to construct
`O6mKSNBundle` and prove `o6m_mProjKSNMatrix_nonvanishing` for every `ValidOrth2fGeomInput` with
`m₀ = 3` and `ε = -1`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups GaloisGroups.E2E.Primitive.OuterShared

section O6mNonvanishing

private lemma det_finCases_rowDiff_ne_zero {m : ℕ}
    (D' : Matrix (Fin m) (Fin (m + 1)) ℂ) (c_star : Fin (m + 1) → ℂ)
    (_hc_ne : c_star ≠ 0) (hker_c : D' *ᵥ c_star = 0)
    (hker_span : ∀ u : Fin (m + 1) → ℂ, D' *ᵥ u = 0 → ∃ c : ℂ, u = c • c_star)
    (rDiff : Fin (m + 1) → ℂ) (hr_ne : rDiff ⬝ᵥ c_star ≠ 0) :
    (Matrix.of (fun r j => Fin.cases (rDiff j) (fun k => D' k j) r) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det ≠ 0 := by
  have _ := hker_c
  intro hdet
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet
  rcases hdet with ⟨u, hu_ne, hu0⟩
  have hD'u : D' *ᵥ u = 0 := by
    ext k; have hk := congrFun hu0 k.succ; simpa [Matrix.mulVec, dotProduct] using hk
  obtain ⟨c, rfl⟩ := hker_span u hD'u
  have hc0 : c ≠ 0 := fun h => hu_ne (by rw [h, zero_smul])
  have hr0 : rDiff ⬝ᵥ (c • c_star) = 0 := by
    have h0 := congrFun hu0 0
    simpa [Matrix.mulVec, dotProduct] using h0
  rw [dotProduct_smul, smul_eq_mul] at hr0
  exact hr_ne ((mul_eq_zero.1 hr0).resolve_left hc0)

private lemma det_finCases_add_row0 {m : ℕ}
    (r₁ r₂ : Fin (m + 1) → ℂ) (D' : Matrix (Fin m) (Fin (m + 1)) ℂ) :
    (Matrix.of (fun r j => Fin.cases (r₁ j + r₂ j) (fun k => D' k j) r) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (Matrix.of (fun r j => Fin.cases (r₁ j) (fun k => D' k j) r) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det +
      (Matrix.of (fun r j => Fin.cases (r₂ j) (fun k => D' k j) r) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det := by
  let M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun r j => Fin.cases (0 : ℂ) (fun k => D' k j) r
  have hupd : ∀ r0 : Fin (m + 1) → ℂ,
      M0.updateRow 0 r0 = Matrix.of (fun r j => Fin.cases (r0 j) (fun k => D' k j) r) := fun r0 => by
    ext r j; refine Fin.cases ?_ (fun k => ?_) r <;> simp [M0, Matrix.updateRow_apply]
  have hadd : (Matrix.of (fun r j => Fin.cases (r₁ j + r₂ j) (fun k => D' k j) r) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = M0.updateRow 0 (r₁ + r₂) := (hupd (r₁ + r₂)).symm
  rw [hadd, ← hupd r₁, ← hupd r₂]
  exact Matrix.det_updateRow_add M0 0 r₁ r₂

private lemma det_finCases_sub_row0 {m : ℕ}
    (r₁ r₂ : Fin (m + 1) → ℂ) (D' : Matrix (Fin m) (Fin (m + 1)) ℂ) :
    (Matrix.of (fun r j => Fin.cases (r₁ j - r₂ j) (fun k => D' k j) r) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (Matrix.of (fun r j => Fin.cases (r₁ j) (fun k => D' k j) r) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det -
      (Matrix.of (fun r j => Fin.cases (r₂ j) (fun k => D' k j) r) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det := by
  let M0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun r j => Fin.cases (0 : ℂ) (fun k => D' k j) r
  have hupd : ∀ r0 : Fin (m + 1) → ℂ,
      M0.updateRow 0 r0 = Matrix.of (fun r j => Fin.cases (r0 j) (fun k => D' k j) r) := fun r0 => by
    ext r j; refine Fin.cases ?_ (fun k => ?_) r <;> simp [M0, Matrix.updateRow_apply]
  have hneg : (Matrix.of (fun r j => Fin.cases (-r₂ j) (fun k => D' k j) r) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      -(Matrix.of (fun r j => Fin.cases (r₂ j) (fun k => D' k j) r) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det := by
    have hneg_eq : (Matrix.of (fun r j => Fin.cases (-r₂ j) (fun k => D' k j) r) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = M0.updateRow 0 (-r₂) := (hupd (-r₂)).symm
    rw [hneg_eq, ← hupd r₂, show -r₂ = (-1 : ℂ) • r₂ by ext j; simp]
    rw [Matrix.det_updateRow_smul]; ring
  have hadd := det_finCases_add_row0 r₁ (-r₂) D'
  simpa [sub_eq_add_neg, hneg] using hadd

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

/-- Complete genuine `O⁻_6(2^f)` instantiation package linking `mProjKSNMatrix` on
`ValidOrth2fGeomInput` (`m₀ = 3, ε = -1`) to `Omega2fSLP.o6m_nonvanishing_bounded_t`. -/
structure O6mKSNBundle (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) (α : ℂ)
    (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) where
  q : ℕ
  hq : 2 ≤ q
  hq_eq : q = inp.q
  A₀ : Matrix (Fin (q ^ 4)) (Fin (q ^ 4)) ℂ
  A₀inv : Matrix (Fin (q ^ 4)) (Fin (q ^ 4)) ℂ
  A₁ : Matrix (Fin (q ^ 4)) (Fin (q ^ 4)) ℂ
  hA₀l : A₀inv * A₀ = 1
  hA₀r : A₀ * A₀inv = 1
  B₁ : Matrix (Fin (q ^ 4)) (Fin (q ^ 2 + 1)) ℂ
  c₀ : Fin (q ^ 4) → ℂ
  C' : Matrix (Fin (q ^ 2)) (Fin (q ^ 4)) ℂ
  D' : Matrix (Fin (q ^ 2)) (Fin (q ^ 2 + 1)) ℂ
  hS_det : (Matrix.of (fun r j => Fin.cases
    (∑ i : Fin (q ^ 4), c₀ i * (A₀inv * B₁) i j) (fun k => D' k j) r) :
      Matrix (Fin (q ^ 2 + 1)) (Fin (q ^ 2 + 1)) ℂ).det ≠ 0
  sOutVec : Fin inp.sReps.length → ℂ
  zVec : Fin inp.sReps.length → ℂ
  eIdx : (Fin (q ^ 4) ⊕ Fin (q ^ 2 + 1)) ≃
    Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
  P_row : Matrix (Fin (q ^ 4) ⊕ Fin (q ^ 2 + 1)) (Fin (q ^ 4) ⊕ Fin (q ^ 2 + 1)) ℂ
  P_col : Matrix (Fin (q ^ 4) ⊕ Fin (q ^ 2 + 1)) (Fin (q ^ 4) ⊕ Fin (q ^ 2 + 1)) ℂ
  hP_row_det : P_row.det ≠ 0
  hP_col_det : P_col.det ≠ 0
  hM_eq : ∀ t : ℂ,
    let B1 := buildB1Block inp
    let VS := buildVSBlock inp
    let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
    let M := mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
      (mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
        inp.sReps.length B1)
      (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
        (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length Wθ α)
      (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length VS) (t • sOutVec + zVec)
    let botLeft : Matrix (Fin (q ^ 2 + 1)) (Fin (q ^ 4)) ℂ := fun r j => Fin.cases (c₀ j) (fun i => C' i j) r
    let botRight : Matrix (Fin (q ^ 2 + 1)) (Fin (q ^ 2 + 1)) ℂ := fun r j => Fin.cases 0 (fun i => D' i j) r
    P_row * Matrix.reindex eIdx.symm eIdx.symm M * P_col =
      Matrix.fromBlocks (t • A₀ + A₁) B₁ botLeft botRight

/-- Existence of a genuine `O6mKSNBundle` and bounded witness `(s₁, s₂, p₀, p₁, p₂, t₂, v₁, v₂)`
for `mProjKSNMatrix` on any `ValidOrth2fGeomInput` with `m₀ = 3, ε = -1` and any hyperbolic split `d`. -/
theorem o6m_mProjKSNMatrix_bundle_exists_of (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) (α : ℂ)
    (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    ∃ (p₀ p₁ p₂ : Fin d.inp'.sReps.length) (t₂ : ℕ)
      (s₁ s₂ : Fin 2)
      (v₁ v₂ : Fin inp.sReps.length)
      (bnd : O6mKSNBundle inp hv hm3 hε α hp₀ hα),
      d.sOutPred v₁ ∧ d.sOutPred v₂ ∧
      t₂ ∈ Finset.Icc 1 (2 * inp.q ^ 2 + 1) ∧
      bnd.sOutVec = (fun s => if d.sOutPred s then (1 : ℂ) else 0) ∧
      bnd.zVec = (fun s =>
        ((s₁.1 : ℕ) : ℂ) * (if s = v₁ then 1 else 0) +
        ((s₂.1 : ℕ) : ℂ) * (if s = v₂ then 1 else 0) +
        (if s = d.sConePoint (by omega) 0 p₀ then (1 : ℂ) else 0) +
        (t₂ : ℂ) * (if s = d.sConePoint (by omega) 0 p₁ then 1 else 0) +
        ((t₂ : ℂ) ^ 2) * (if s = d.sConePoint (by omega) 0 p₂ then 1 else 0)) := by
  subst hF
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have hm3_le : 3 ≤ inp.m₀ := by omega
  have hs' := o6m_sCard' d hm3 hε
  have hs'_pos : 0 < d.inp'.sReps.length := by rw [hs']; positivity
  let p₀ : Fin d.inp'.sReps.length := ⟨0, hs'_pos⟩
  let B := buildO6mKSNBlock inp hv rfl hm3 hε hp₀ hα d p₀
  have hB_d : B.d = d := rfl
  obtain ⟨p₁, p₂, _, _, _, t₂, ht₂, y_star, c_star, hy_star_mem, hy_star_ne, hc_star_ne,
      hc_star, hD'_ker, hD'_span⟩ := o6m_Dprime_three_pt_ker B
  have hw0_ex : ∃ w₀' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length, y_star w₀' ≠ 0 := by
    by_contra h0; push Not at h0; exact hy_star_ne (funext h0)
  obtain ⟨w₀', hw₀'⟩ := hw0_ex
  let wStar := d.n1VecAt' w₀'
  have hwQ : d.qs'.Q wStar = 1 := (d.n1Equiv' hm3_le w₀').2
  let v₁ := d.sOutPoint 0
  let v₂ := d.sOutPoint wStar
  let sOutVec : Fin inp.sReps.length → ℂ := fun s => if d.sOutPred s then 1 else 0
  let ev₁ : Fin inp.sReps.length → ℂ := fun s => if s = v₁ then 1 else 0
  let ev₂ : Fin inp.sReps.length → ℂ := fun s => if s = v₂ then 1 else 0
  let yS' : Fin inp.sReps.length → ℂ := fun s =>
    (if s = d.sConePoint hm3_le 0 p₀ then (1 : ℂ) else 0) +
    (t₂ : ℂ) * (if s = d.sConePoint hm3_le 0 p₁ then 1 else 0) +
    ((t₂ : ℂ) ^ 2) * (if s = d.sConePoint hm3_le 0 p₂ then 1 else 0)
  let D' : Matrix (Fin (inp.q ^ 2)) (Fin (inp.q ^ 2 + 1)) ℂ := fun k j =>
    B.bBot k.succ ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) yS' *ᵥ B.wIn j)
  let zFun : ℂ → ℂ → (Fin inp.sReps.length → ℂ) := fun s₁ s₂ =>
    s₁ • ev₁ + s₂ • ev₂ + yS'
  let B1Fun : ℂ → ℂ → Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 2 + 1)) ℂ := fun s₁ s₂ i j =>
    B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) (zFun s₁ s₂) *ᵥ B.wIn j)
  let c0Fun : ℂ → ℂ → (Fin (inp.q ^ 4) → ℂ) := fun s₁ s₂ l =>
    B.bBot 0 ⬝ᵥ B.colLeft l (zFun s₁ s₂)
  let rowFun : ℂ → ℂ → (Fin (inp.q ^ 2 + 1) → ℂ) := fun s₁ s₂ j =>
    ∑ i : Fin (inp.q ^ 4), c0Fun s₁ s₂ i * (B.A₀inv * B1Fun s₁ s₂) i j
  let c₁ : Fin (inp.q ^ 4) → ℂ := fun l => B.bBot 0 ⬝ᵥ B.colLeft l ev₁
  let c₂ : Fin (inp.q ^ 4) → ℂ := fun l => B.bBot 0 ⬝ᵥ B.colLeft l ev₂
  let cY : Fin (inp.q ^ 4) → ℂ := fun l => B.bBot 0 ⬝ᵥ B.colLeft l yS'
  let b1_1 : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 2 + 1)) ℂ := fun i j =>
    B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ B.wIn j)
  let b1_2 : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 2 + 1)) ℂ := fun i j =>
    B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ B.wIn j)
  let b1_Y : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 2 + 1)) ℂ := fun i j =>
    B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) yS' *ᵥ B.wIn j)
  have hc0_exp : ∀ s₁ s₂, c0Fun s₁ s₂ = fun l => s₁ * c₁ l + s₂ * c₂ l + cY l := fun s₁ s₂ => by
    ext l
    dsimp only [c0Fun, zFun]
    have hlin1 := B.hcolLeft_lin l 1 1 (s₁ • ev₁ + s₂ • ev₂) yS'
    rw [one_smul, one_smul] at hlin1
    rw [hlin1, B.hcolLeft_lin l s₁ s₂ ev₁ ev₂]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hB1_exp : ∀ s₁ s₂ i j, B1Fun s₁ s₂ i j = s₁ * b1_1 i j + s₂ * b1_2 i j + b1_Y i j :=
    fun s₁ s₂ i j => by
      dsimp only [B1Fun, zFun]
      rw [mProjKSNOp_dot_add, mProjKSNOp_dot_add, mProjKSNOp_dot_smul, mProjKSNOp_dot_smul]
  let rDiff : Fin (inp.q ^ 2 + 1) → ℂ := fun j =>
    rowFun 1 1 j - rowFun 1 0 j - rowFun 0 1 j + rowFun 0 0 j
  have hrDiff_dot : rDiff ⬝ᵥ c_star ≠ 0 := by
    have hr_lin : ∀ a b : ℂ, rowFun a b ⬝ᵥ c_star =
        (a ^ 2 * (c₁ ⬝ᵥ (B.A₀inv *ᵥ (b1_1 *ᵥ c_star))) +
         a * (c₁ ⬝ᵥ (B.A₀inv *ᵥ (b1_Y *ᵥ c_star))) +
         b ^ 2 * (c₂ ⬝ᵥ (B.A₀inv *ᵥ (b1_2 *ᵥ c_star))) +
         b * (c₂ ⬝ᵥ (B.A₀inv *ᵥ (b1_Y *ᵥ c_star))) +
         (cY ⬝ᵥ (B.A₀inv *ᵥ (b1_1 *ᵥ c_star))) * a +
         (cY ⬝ᵥ (B.A₀inv *ᵥ (b1_2 *ᵥ c_star))) * b +
         (cY ⬝ᵥ (B.A₀inv *ᵥ (b1_Y *ᵥ c_star)))) +
        (a * b) * ((c₁ ⬝ᵥ (B.A₀inv *ᵥ (b1_2 *ᵥ c_star))) +
          (c₂ ⬝ᵥ (B.A₀inv *ᵥ (b1_1 *ᵥ c_star)))) := fun a b => by
      have hsub : ∀ (c : Fin (inp.q ^ 4) → ℂ) (M : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 2 + 1)) ℂ),
          (∑ j, (∑ i, c i * (B.A₀inv * M) i j) * c_star j) = c ⬝ᵥ (B.A₀inv *ᵥ (M *ᵥ c_star)) := by
        intro c M
        simpa [dotProduct, Matrix.vecMul, Matrix.mulVec_mulVec] using
          (Matrix.dotProduct_mulVec c (B.A₀inv * M) c_star).symm
      have hB_eq : B1Fun a b = a • b1_1 + b • b1_2 + b1_Y := by
        ext i j; simp [hB1_exp a b i j]
      dsimp only [rowFun]
      change (∑ j, (∑ i, c0Fun a b i * (B.A₀inv * B1Fun a b) i j) * c_star j) = _
      have hsplit : (∑ j, (∑ i, c0Fun a b i * (B.A₀inv * B1Fun a b) i j) * c_star j) =
          c0Fun a b ⬝ᵥ (B.A₀inv *ᵥ (B1Fun a b *ᵥ c_star)) := hsub _ _
      rw [hsplit, hc0_exp a b, hB_eq, Matrix.add_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hc0_split : (fun l => a * c₁ l + b * c₂ l + cY l) = a • c₁ + b • c₂ + cY := rfl
      rw [hc0_split]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hdiff_val : rDiff ⬝ᵥ c_star =
        c₁ ⬝ᵥ (B.A₀inv *ᵥ (b1_2 *ᵥ c_star)) + c₂ ⬝ᵥ (B.A₀inv *ᵥ (b1_1 *ᵥ c_star)) := by
      change (rowFun 1 1 - rowFun 1 0 - rowFun 0 1 + rowFun 0 0) ⬝ᵥ c_star = _
      rw [add_dotProduct, sub_dotProduct, sub_dotProduct, hr_lin 1 1, hr_lin 1 0, hr_lin 0 1,
        hr_lin 0 0]
      ring
    let y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ := B.d.liftWTheta hm3_le y_star
    have hy_sum : ∀ (x : Fin inp.sReps.length → ℂ) (i : Fin (inp.q ^ 4)),
        ((fun i j => B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ B.wIn j)) *ᵥ c_star) i =
        B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ y) := fun x i => by
      have hy_lin : ∑ j : Fin (inp.q ^ 2 + 1), c_star j • B.wIn j = y := by
        have hsum : ∑ j, c_star j • B.w'_row j = y_star := hc_star
        have hlin : ∑ j, (B.d.liftWTheta_linear hm3_le) (c_star j • B.w'_row j) =
            (B.d.liftWTheta_linear hm3_le) y_star := by
          rw [← map_sum, hsum]
        simp only [LinearMap.map_smul] at hlin
        change ∑ j, c_star j • B.d.liftWTheta hm3_le (B.w'_row j) = y at hlin
        simpa only [B.hwIn_def] using hlin
      change (∑ j, (B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ B.wIn j)) * c_star j) = _
      rw [← hy_lin, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    have hb1_eq : b1_1 *ᵥ c_star =
        (fun i => B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y)) :=
      funext (hy_sum ev₁)
    have hb2_eq : b1_2 *ᵥ c_star =
        (fun i => B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ y)) :=
      funext (hy_sum ev₂)
    have h12_eq : c₁ ⬝ᵥ (B.A₀inv *ᵥ (fun i => B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ y))) =
        c₂ ⬝ᵥ (B.A₀inv *ᵥ (fun i => B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y))) :=
      o6m_g0_r12_eq_r21 hv rfl hm3 hε hp₀ hα B rfl hwQ y_star hy_star_mem
    have h21_eq : c₂ ⬝ᵥ (B.A₀inv *ᵥ (fun i => B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y))) =
        -((inp.q : ℂ) + 1) * y_star w₀' :=
      o6m_r21_exact hv rfl hm3 hε hp₀ hα d p₀ B rfl hB_d y_star hy_star_mem w₀'
    rw [hdiff_val, hb1_eq, hb2_eq, h12_eq, h21_eq]
    have hq2 : (2 : ℂ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
    have hq1_ne : -((inp.q : ℂ) + 1) * y_star w₀' ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 (by positivity)) hw₀'
    intro h0
    exact hq1_ne (by linear_combination h0 / 2)
  have hS_diff_det : (Matrix.of (fun r j => Fin.cases (rDiff j) (fun k => D' k j) r) :
      Matrix (Fin (inp.q ^ 2 + 1)) (Fin (inp.q ^ 2 + 1)) ℂ).det ≠ 0 :=
    det_finCases_rowDiff_ne_zero D' c_star hc_star_ne hD'_ker hD'_span rDiff hrDiff_dot
  have hdet_ex : ∃ (s₁ s₂ : Fin 2),
      (Matrix.of (fun r j => Fin.cases (rowFun (s₁.1 : ℂ) (s₂.1 : ℂ) j) (fun k => D' k j) r) :
        Matrix (Fin (inp.q ^ 2 + 1)) (Fin (inp.q ^ 2 + 1)) ℂ).det ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have h11 := hnone 1 1
    have h10 := hnone 1 0
    have h01 := hnone 0 1
    have h00 := hnone 0 0
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero] at h11 h10 h01 h00
    have h0 : (Matrix.of (fun r j => Fin.cases (rDiff j) (fun k => D' k j) r) :
        Matrix (Fin (inp.q ^ 2 + 1)) (Fin (inp.q ^ 2 + 1)) ℂ).det = 0 := by
      dsimp only [rDiff]
      rw [det_finCases_add_row0, det_finCases_sub_row0, det_finCases_sub_row0, h11, h10, h01, h00]
      norm_num
    exact hS_diff_det h0
  obtain ⟨s₁, s₂, hS_det⟩ := hdet_ex
  let s₁C : ℂ := ((s₁.1 : ℕ) : ℂ)
  let s₂C : ℂ := ((s₂.1 : ℕ) : ℂ)
  let z := zFun s₁C s₂C
  let A₁ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ := fun i l => B.bTop i ⬝ᵥ B.colLeft l z
  let C' : Matrix (Fin (inp.q ^ 2)) (Fin (inp.q ^ 4)) ℂ := fun k l => B.bBot k.succ ⬝ᵥ B.colLeft l z
  have hM_eq : ∀ t : ℂ,
      let B1 := buildB1Block inp
      let VS := buildVSBlock inp
      let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
      let M := mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
        (mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
          inp.sReps.length B1)
        (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
          (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length Wθ α)
        (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length VS) (t • sOutVec + z)
      let botLeft : Matrix (Fin (inp.q ^ 2 + 1)) (Fin (inp.q ^ 4)) ℂ :=
        fun r j => Fin.cases (c0Fun s₁C s₂C j) (fun i => C' i j) r
      let botRight : Matrix (Fin (inp.q ^ 2 + 1)) (Fin (inp.q ^ 2 + 1)) ℂ :=
        fun r j => Fin.cases 0 (fun i => D' i j) r
      B.P_row * Matrix.reindex B.eIdx.symm B.eIdx.symm M * B.P_col =
        Matrix.fromBlocks (t • B.A₀ + A₁) (B1Fun s₁C s₂C) botLeft botRight := fun t => by
    dsimp only
    rw [B.hdecomp (t • sOutVec + z)]
    ext (i | r) (l | j)
    · change B.bTop i ⬝ᵥ B.colLeft l (t • sOutVec + z) = t * B.A₀ i l + A₁ i l
      have hlin := B.hcolLeft_lin l t 1 sOutVec z
      rw [one_smul, one_smul] at hlin
      rw [hlin, dotProduct_add, dotProduct_smul, smul_eq_mul, B.hA₀_def i l]
      rfl
    · change B.bTop i ⬝ᵥ
          (mProjKSNOp (HypSplitData.ksnTransvAct inp) (t • sOutVec + z) *ᵥ B.wIn j) =
        B1Fun s₁C s₂C i j
      rw [mProjKSNOp_dot_add, mProjKSNOp_dot_smul]
      have hwIn0 : mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutVec *ᵥ B.wIn j = 0 := by
        rw [B.hwIn_def j]
        exact d.transvOp_sOut_liftWTheta_eq_zero hm3_le hp₀ hα (o6m_wIn_mem_range B j)
      rw [hwIn0, dotProduct_zero, mul_zero, zero_add]
    · change B.bBot r ⬝ᵥ B.colLeft l (t • sOutVec + z) =
        Fin.cases (c0Fun s₁C s₂C l) (fun i => C' i l) r
      have hlin := B.hcolLeft_lin l t 1 sOutVec z
      rw [one_smul, one_smul] at hlin
      have hsOut0 : B.bBot r ⬝ᵥ B.colLeft l sOutVec = 0 := B.hcolLeft_sOut_bot r l
      rw [hlin, dotProduct_add, dotProduct_smul, smul_eq_mul, hsOut0, mul_zero, zero_add]
      refine Fin.cases rfl (fun k => rfl) r
    · change B.bBot r ⬝ᵥ
          (mProjKSNOp (HypSplitData.ksnTransvAct inp) (t • sOutVec + z) *ᵥ B.wIn j) =
        Fin.cases 0 (fun i => D' i j) r
      rw [mProjKSNOp_dot_add, mProjKSNOp_dot_smul]
      have hwIn0 : mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutVec *ᵥ B.wIn j = 0 := by
        rw [B.hwIn_def j]
        exact d.transvOp_sOut_liftWTheta_eq_zero hm3_le hp₀ hα (o6m_wIn_mem_range B j)
      rw [hwIn0, dotProduct_zero, mul_zero, zero_add]
      refine Fin.cases ?_ (fun k => ?_) r
      · exact o6m_E0_eq_zero B z j
      · dsimp only [D', z, zFun]
        have h0 : B.bBot k.succ ⬝ᵥ
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ B.wIn j) = 0 :=
          o6m_Dprime_sOut_eq_zero B 0 k j
        have hw : B.bBot k.succ ⬝ᵥ
            (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ B.wIn j) = 0 :=
          o6m_Dprime_sOut_eq_zero B wStar k j
        rw [mProjKSNOp_dot_add, mProjKSNOp_dot_add, mProjKSNOp_dot_smul, mProjKSNOp_dot_smul,
          h0, hw, mul_zero, mul_zero, zero_add, zero_add, Fin.cases_succ]
  let bnd : O6mKSNBundle inp hv hm3 hε α hp₀ hα :=
    { q := inp.q
      hq := hv.hq_ge2
      hq_eq := rfl
      A₀ := B.A₀
      A₀inv := B.A₀inv
      A₁ := A₁
      hA₀l := B.hA₀l
      hA₀r := B.hA₀r
      B₁ := B1Fun s₁C s₂C
      c₀ := c0Fun s₁C s₂C
      C' := C'
      D' := D'
      hS_det := hS_det
      sOutVec := sOutVec
      zVec := z
      eIdx := B.eIdx
      P_row := B.P_row
      P_col := B.P_col
      hP_row_det := B.hP_row_det
      hP_col_det := B.hP_col_det
      hM_eq := hM_eq }
  refine ⟨p₀, p₁, p₂, t₂, s₁, s₂, v₁, v₂, bnd,
    d.sOutPoint_sOutPred 0, d.sOutPoint_sOutPred wStar, ht₂, rfl, ?_⟩
  ext s
  dsimp only [bnd, z, zFun, ev₁, ev₂, yS', s₁C, s₂C]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem o6m_mProjKSNMatrix_bundle_exists (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) (α : ℂ)
    (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
    haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
    ∃ (d : HypSplitData inp hv.toValidOrth2fQuad rfl)
      (p₀ p₁ p₂ : Fin d.inp'.sReps.length) (t₂ : ℕ)
      (s₁ s₂ : Fin 2)
      (v₁ v₂ : Fin inp.sReps.length)
      (bnd : O6mKSNBundle inp hv hm3 hε α hp₀ hα),
      d.sOutPred v₁ ∧ d.sOutPred v₂ ∧
      t₂ ∈ Finset.Icc 1 (2 * inp.q ^ 2 + 1) ∧
      bnd.sOutVec = (fun s => if d.sOutPred s then (1 : ℂ) else 0) ∧
      bnd.zVec = (fun s =>
        ((s₁.1 : ℕ) : ℂ) * (if s = v₁ then 1 else 0) +
        ((s₂.1 : ℕ) : ℂ) * (if s = v₂ then 1 else 0) +
        (if s = d.sConePoint (by omega) 0 p₀ then (1 : ℂ) else 0) +
        (t₂ : ℂ) * (if s = d.sConePoint (by omega) 0 p₁ then 1 else 0) +
        ((t₂ : ℂ) ^ 2) * (if s = d.sConePoint (by omega) 0 p₂ then 1 else 0)) := by
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let d : HypSplitData inp hv.toValidOrth2fQuad rfl := mkHypSplitData hv.toValidOrth2fQuad rfl
  obtain ⟨p₀, p₁, p₂, t₂, s₁, s₂, v₁, v₂, bnd, h⟩ :=
    o6m_mProjKSNMatrix_bundle_exists_of inp hv hm3 hε α hp₀ hα rfl d
  exact ⟨d, p₀, p₁, p₂, t₂, s₁, s₂, v₁, v₂, bnd, h⟩

theorem o6m_mProjKSNMatrix_nonvanishing_of (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) (α : ℂ)
    (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    ∃ (p₀ p₁ p₂ : Fin d.inp'.sReps.length) (t₂ : ℕ)
      (s₁ s₂ : Fin 2)
      (v₁ v₂ : Fin inp.sReps.length)
      (t : ℕ),
      t ∈ Finset.Icc 1 (inp.q ^ 4) ∧
      d.sOutPred v₁ ∧ d.sOutPred v₂ ∧
      t₂ ∈ Finset.Icc 1 (2 * inp.q ^ 2 + 1) ∧
      let z : Fin inp.sReps.length → ℂ := fun s =>
        (t : ℂ) * (if d.sOutPred s then 1 else 0) +
        ((s₁.1 : ℕ) : ℂ) * (if s = v₁ then 1 else 0) +
        ((s₂.1 : ℕ) : ℂ) * (if s = v₂ then 1 else 0) +
        (if s = d.sConePoint (by omega) 0 p₀ then 1 else 0) +
        (t₂ : ℂ) * (if s = d.sConePoint (by omega) 0 p₁ then 1 else 0) +
        ((t₂ : ℂ) ^ 2) * (if s = d.sConePoint (by omega) 0 p₂ then 1 else 0)
      let B1 := buildB1Block inp
      let VS := buildVSBlock inp
      let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
      (mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
        (mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
          inp.sReps.length B1)
        (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
          (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length Wθ α)
        (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length VS) z).det ≠ 0 := by
  subst hF
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  obtain ⟨p₀, p₁, p₂, t₂, s₁, s₂, v₁, v₂, bnd, hv1, hv2, ht₂, hsOut, hzVec⟩ :=
    o6m_mProjKSNMatrix_bundle_exists_of inp hv hm3 hε α hp₀ hα rfl d
  have ht_ex := o6m_nonvanishing_bounded_t bnd.q bnd.hq (bnd.q ^ 4) (bnd.q ^ 2) rfl rfl
    bnd.A₀ bnd.A₀inv bnd.A₁ bnd.hA₀l bnd.hA₀r bnd.B₁ bnd.c₀ bnd.C' bnd.D' bnd.hS_det
  rcases ht_ex with ⟨t, ht, hdet_poly⟩
  rw [bnd.hq_eq] at ht
  refine ⟨p₀, p₁, p₂, t₂, s₁, s₂, v₁, v₂, t, ht, hv1, hv2, ht₂, ?_⟩
  intro z B1 VS Wθ
  have hz_eq : z = (t : ℂ) • bnd.sOutVec + bnd.zVec := by
    ext s
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsOut, hzVec]
    dsimp only [z]
    ring
  intro hdetM0
  apply hdet_poly
  let botLeft : Matrix (Fin (bnd.q ^ 2 + 1)) (Fin (bnd.q ^ 4)) ℂ :=
    fun r j => Fin.cases (bnd.c₀ j) (fun i => bnd.C' i j) r
  let botRight : Matrix (Fin (bnd.q ^ 2 + 1)) (Fin (bnd.q ^ 2 + 1)) ℂ :=
    fun r j => Fin.cases 0 (fun i => bnd.D' i j) r
  let Mpoly : Matrix (Fin (bnd.q ^ 4) ⊕ Fin (bnd.q ^ 2 + 1))
      (Fin (bnd.q ^ 4) ⊕ Fin (bnd.q ^ 2 + 1)) ℂ[X] :=
    Matrix.fromBlocks
      ((Polynomial.X : ℂ[X]) • (bnd.A₀.map Polynomial.C) + bnd.A₁.map Polynomial.C)
      (bnd.B₁.map Polynomial.C)
      (botLeft.map Polynomial.C)
      (botRight.map Polynomial.C)
  have heval_mat : Mpoly.map (Polynomial.evalRingHom (t : ℂ)) =
      Matrix.fromBlocks ((t : ℂ) • bnd.A₀ + bnd.A₁) bnd.B₁ botLeft botRight := by
    ext (i | r) (l | j) <;> simp [Mpoly, Polynomial.coe_evalRingHom] <;> ring
  have heval_det : Mpoly.det.eval (t : ℂ) =
      (Matrix.fromBlocks ((t : ℂ) • bnd.A₀ + bnd.A₁) bnd.B₁ botLeft botRight).det := by
    change Polynomial.evalRingHom (t : ℂ) Mpoly.det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det heval_mat
  let M := mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
    (mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
      inp.sReps.length B1)
    (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
      (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length Wθ α)
    (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length VS) ((t : ℂ) • bnd.sOutVec + bnd.zVec)
  have hM_reidx_det : (Matrix.reindex bnd.eIdx.symm bnd.eIdx.symm M).det = 0 := by
    rw [Matrix.det_reindex_self]
    have hMeq_z : M = mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
        (mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
          inp.sReps.length B1)
        (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
          (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length Wθ α)
        (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length VS) z :=
      congrArg (mProjKSNMatrix _ _ _ _) hz_eq.symm
    rw [hMeq_z]
    exact hdetM0
  have hMeq := bnd.hM_eq (t : ℂ)
  change bnd.P_row * Matrix.reindex bnd.eIdx.symm bnd.eIdx.symm M * bnd.P_col =
    Matrix.fromBlocks ((t : ℂ) • bnd.A₀ + bnd.A₁) bnd.B₁ botLeft botRight at hMeq
  rw [heval_det, ← hMeq, Matrix.det_mul, Matrix.det_mul, hM_reidx_det, mul_zero, zero_mul]

theorem o6m_mProjKSNMatrix_nonvanishing (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) (α : ℂ)
    (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
    haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
    ∃ (d : HypSplitData inp hv.toValidOrth2fQuad rfl)
      (p₀ p₁ p₂ : Fin d.inp'.sReps.length) (t₂ : ℕ)
      (s₁ s₂ : Fin 2)
      (v₁ v₂ : Fin inp.sReps.length)
      (t : ℕ),
      t ∈ Finset.Icc 1 (inp.q ^ 4) ∧
      d.sOutPred v₁ ∧ d.sOutPred v₂ ∧
      t₂ ∈ Finset.Icc 1 (2 * inp.q ^ 2 + 1) ∧
      let z : Fin inp.sReps.length → ℂ := fun s =>
        (t : ℂ) * (if d.sOutPred s then 1 else 0) +
        ((s₁.1 : ℕ) : ℂ) * (if s = v₁ then 1 else 0) +
        ((s₂.1 : ℕ) : ℂ) * (if s = v₂ then 1 else 0) +
        (if s = d.sConePoint (by omega) 0 p₀ then 1 else 0) +
        (t₂ : ℂ) * (if s = d.sConePoint (by omega) 0 p₁ then 1 else 0) +
        ((t₂ : ℂ) ^ 2) * (if s = d.sConePoint (by omega) 0 p₂ then 1 else 0)
      let B1 := buildB1Block inp
      let VS := buildVSBlock inp
      let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
      (mProjKSNMatrix (HypSplitData.ksnTransvAct inp)
        (mProjB1Mat ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
          inp.sReps.length B1)
        (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
          (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length Wθ α)
        (mProjVSMat (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length VS) z).det ≠ 0 := by
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let d : HypSplitData inp hv.toValidOrth2fQuad rfl := mkHypSplitData hv.toValidOrth2fQuad rfl
  obtain ⟨p₀, p₁, p₂, t₂, s₁, s₂, v₁, v₂, t, h⟩ :=
    o6m_mProjKSNMatrix_nonvanishing_of inp hv hm3 hε α hp₀ hα rfl d
  exact ⟨d, p₀, p₁, p₂, t₂, s₁, s₂, v₁, v₂, t, h⟩

end O6mNonvanishing

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
