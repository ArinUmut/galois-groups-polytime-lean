/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO6MinusInst

/-!
# General Theorem 3.2(1)–(3) Cone Action, `φ₀`, and Row Extension (`OuterShared.Orth2fKSN.GeomThm32Cone`)

Establishes the general `3 ≤ m₀` cone adjacency formula (`adjSMat_mulVec_of_sOut_zero_gen`),
the universal kernel vector `phi0VecGen` (`e₁ ↦ 1 - ε q^{m₀-1}`, cone `↦ 1`, `S_out ↦ 0`),
lifted `ker(P_{S'}) ∩ ker(sum)` / `range(P_{S'})` membership in `ker(P_S)` / `range(P_S)`,
and the row extension `Thm32RowExt` for `mProjKSNMatrix`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups GaloisGroups.E2E.Primitive.OuterShared

section Helpers

lemma eTheta_range_sum_zero {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat inp' α).toLin') :
    ∑ w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length, y' w' = 0 := by
  obtain ⟨u', rfl⟩ := hy'
  change ∑ w', (eThetaCMat inp' α *ᵥ u') w' = 0
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w₀' _ => ?_
  rw [← Finset.sum_mul]
  have hsymm : ∀ w', eThetaCMat inp' α w' w₀' = eThetaCMat inp' α w₀' w' := fun w' => by
    have hs := congrFun (congrFun (eThetaCMat_symm hv' hp₀ hα) w₀') w'
    simpa [Matrix.transpose_apply] using hs
  simp_rw [hsymm, eThetaCMat_row_sum hv' hF' hp₀ hα w₀', zero_mul]

noncomputable def thm32PSMat (inp : Orth2fGeomInput) :
    Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
  let A := adjSMat inp
  let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
  let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
  let J := allOnesMat inp.sReps.length ℂ
  (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))

lemma thm32PSMat_def (inp : Orth2fGeomInput) :
    thm32PSMat inp =
      ((((((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) -
            ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)) *
          (inp.sReps.length : ℂ))⁻¹) •
        ((adjSMat inp - ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) • 1) *
          ((inp.sReps.length : ℂ) • 1 - allOnesMat inp.sReps.length ℂ))) := rfl

lemma thm32_basis_change_sum {n₁ n₂ M : ℕ} {U : Submodule ℂ (Fin M → ℂ)}
    {A : Matrix (Fin n₁ ⊕ Fin n₂) (Fin M) ℂ}
    (hA_ind : LinearIndependent ℂ (fun i => A i))
    (hA_span : Submodule.span ℂ (Set.range (fun i => A i)) = U)
    {b₁ : Fin n₁ → (Fin M → ℂ)} {b₂ : Fin n₂ → (Fin M → ℂ)}
    (hb_ind : LinearIndependent ℂ (Sum.elim b₁ b₂))
    (hb_mem : ∀ r, Sum.elim b₁ b₂ r ∈ U) :
    ∃ P : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℂ,
      P.det ≠ 0 ∧ Matrix.of (Sum.elim b₁ b₂) = P * A :=
  exists_basis_change_of_span_eq (A := Matrix.of fun i : Fin (n₁ + n₂) => A (finSumFinEquiv.symm i))
    (A' := Matrix.of fun i : Fin (n₁ + n₂) => Sum.elim b₁ b₂ (finSumFinEquiv.symm i))
    (hA_ind.comp _ finSumFinEquiv.symm.injective)
    (by
      rw [← hA_span]
      congr 1
      ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨finSumFinEquiv.symm i, hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨finSumFinEquiv i, ?_⟩
        change A (finSumFinEquiv.symm (finSumFinEquiv i)) = v
        rw [Equiv.symm_apply_apply]
        exact hi)
    (hb_ind.comp _ finSumFinEquiv.symm.injective)
    (fun i => hb_mem (finSumFinEquiv.symm i)) |>.elim fun P ⟨hPdet, hPeq⟩ =>
    ⟨P.submatrix finSumFinEquiv finSumFinEquiv,
      by
        intro h0
        rw [← Matrix.exists_mulVec_eq_zero_iff] at h0
        rcases h0 with ⟨v, hv_nz, hv0⟩
        apply hv_nz
        have hmul0 : P *ᵥ (v ∘ finSumFinEquiv.symm) = 0 := by
          ext i
          have hi := congrFun hv0 (finSumFinEquiv.symm i)
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
            Pi.zero_apply] at hi ⊢
          rw [← Fintype.sum_equiv finSumFinEquiv (fun j => P i (finSumFinEquiv j) * v j)
            (fun j => P i j * (v ∘ finSumFinEquiv.symm) j) (fun j => by simp)]
          exact hi
        have hv0' := Matrix.eq_zero_of_mulVec_eq_zero hPdet hmul0
        ext j; have hj := congrFun hv0' (finSumFinEquiv j); simpa using hj,
      by
        ext i j
        have h1 := congrFun (congrFun hPeq (finSumFinEquiv i)) j
        simp only [Matrix.of_apply, Equiv.symm_apply_apply, Matrix.mul_apply] at h1 ⊢
        rw [h1]
        exact (Fintype.sum_equiv finSumFinEquiv
          (fun k => P.submatrix finSumFinEquiv finSumFinEquiv i k * A k j)
          (fun k => P (finSumFinEquiv i) k * A (finSumFinEquiv.symm k) j)
          (fun k => by
            dsimp only [Matrix.submatrix_apply]
            rw [Equiv.symm_apply_apply])).symm⟩

lemma thm32_basis_change_unit {n₂ M : ℕ} {U : Submodule ℂ (Fin M → ℂ)}
    {A : Matrix (Unit ⊕ Fin n₂) (Fin M) ℂ}
    (hA_ind : LinearIndependent ℂ (fun i => A i))
    (hA_span : Submodule.span ℂ (Set.range (fun i => A i)) = U)
    {b₁ : Unit → (Fin M → ℂ)} {b₂ : Fin n₂ → (Fin M → ℂ)}
    (hb_ind : LinearIndependent ℂ (Sum.elim b₁ b₂))
    (hb_mem : ∀ r, Sum.elim b₁ b₂ r ∈ U) :
    ∃ P : Matrix (Unit ⊕ Fin n₂) (Unit ⊕ Fin n₂) ℂ,
      P.det ≠ 0 ∧ Matrix.of (Sum.elim b₁ b₂) = P * A := by
  let eU1 : Unit ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun i => Subsingleton.elim _ i }
  let e : (Fin 1 ⊕ Fin n₂) ≃ (Unit ⊕ Fin n₂) := Equiv.sumCongr eU1.symm (Equiv.refl (Fin n₂))
  have hA' : LinearIndependent ℂ (fun i => A (e i)) := hA_ind.comp _ e.injective
  have hspan' : Submodule.span ℂ (Set.range (fun i => A (e i))) = U := by
    rw [← hA_span]; congr 1
    ext v; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simp [hi]⟩⟩
  have hb_ind' : LinearIndependent ℂ (Sum.elim (b₁ ∘ eU1.symm) b₂) := by
    have heq : Sum.elim (b₁ ∘ eU1.symm) b₂ = Sum.elim b₁ b₂ ∘ e := by
      ext r j; rcases r with i | k <;> rfl
    rw [heq]; exact hb_ind.comp _ e.injective
  have hb_mem' : ∀ r, Sum.elim (b₁ ∘ eU1.symm) b₂ r ∈ U := fun r => by
    rcases r with i | k
    · exact hb_mem (Sum.inl (eU1.symm i))
    · exact hb_mem (Sum.inr k)
  obtain ⟨P, hPdet, hPeq⟩ := thm32_basis_change_sum hA' hspan' hb_ind' hb_mem'
  refine ⟨P.submatrix e.symm e.symm, ?_, ?_⟩
  · intro h0
    rw [← Matrix.exists_mulVec_eq_zero_iff] at h0
    rcases h0 with ⟨v, hv_nz, hv0⟩
    apply hv_nz
    have hmul0 : P *ᵥ (v ∘ e) = 0 := by
      ext i
      have hi := congrFun hv0 (e i)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Pi.zero_apply] at hi ⊢
      rw [← Fintype.sum_equiv e.symm (fun j => P i (e.symm j) * v j)
        (fun j => P i j * (v ∘ e) j) (fun j => by simp)]
      exact hi
    have h0' := Matrix.eq_zero_of_mulVec_eq_zero hPdet hmul0
    ext j; have hj := congrFun h0' (e.symm j); simpa using hj
  · ext r j
    have hrj := congrFun (congrFun hPeq (e.symm r)) j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply] at hrj ⊢
    have hL : Sum.elim b₁ b₂ r j = Sum.elim (b₁ ∘ eU1.symm) b₂ (e.symm r) j := by
      rcases r with ⟨⟩ | k <;> rfl
    rw [hL, hrj]
    exact (Fintype.sum_equiv e.symm
      (fun k => P (e.symm r) (e.symm k) * A k j)
      (fun k => P (e.symm r) k * A (e k) j)
      (fun k => by simp)).symm

lemma thm32_hP_col_det {d₀ dS n₁ n₂ : ℕ}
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

lemma thm32_srg_ker_PS_of_A_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    {b : Fin inp.sReps.length → ℂ} {κ : ℂ}
    (hbA : adjSMat inp *ᵥ b = s2C inp • b + κ • fun _ => 1) :
    thm32PSMat inp *ᵥ b = 0 := by
  let A := adjSMat inp
  let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
  let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
  let J := allOnesMat inp.sReps.length ℂ
  have hs2_eq : s2 = s2C inp := rfl
  obtain ⟨hSymm, _, hreg, _⟩ := hv.adjS_srg
  have hPS_comm : (A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J) =
      ((inp.sReps.length : ℂ) • 1 - J) * (A - s2 • 1) := by
    have hJsymm : Jᵀ = J := by ext i j; simp [J, allOnesMat]
    have hJA : J * A = A * J := by
      calc J * A = Jᵀ * Aᵀ := by rw [hJsymm, hSymm]
        _ = (A * J)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J)ᵀ := by rw [hreg]
        _ = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J := by
            rw [Matrix.transpose_smul, hJsymm]
        _ = A * J := hreg.symm
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJA, smul_sub, smul_smul]
    rw [mul_comm (inp.sReps.length : ℂ) s2]
    abel
  have hJ_ones : J *ᵥ (fun _ : Fin inp.sReps.length => (1 : ℂ)) =
      (inp.sReps.length : ℂ) • (fun _ : Fin inp.sReps.length => (1 : ℂ)) := by
    ext i
    simp [J, allOnesMat, Matrix.mulVec, dotProduct]
  change (((rS - s2) * (inp.sReps.length : ℂ))⁻¹ •
      ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))) *ᵥ b = 0
  have hAb : (A - s2 • 1) *ᵥ b = κ • fun _ => 1 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hbA, hs2_eq, add_sub_cancel_left]
  rw [hPS_comm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, hAb, Matrix.mulVec_smul, hJ_ones, smul_smul, smul_smul,
    mul_comm κ _, sub_self, smul_zero]

lemma ones_mem_ker_PS (inp : Orth2fGeomInput) :
    (fun _ : Fin inp.sReps.length => (1 : ℂ)) ∈ LinearMap.ker (thm32PSMat inp).toLin' := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  let A := adjSMat inp
  let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
  let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
  let J := allOnesMat inp.sReps.length ℂ
  have h1 : ((inp.sReps.length : ℂ) • (1 : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ) - J) *ᵥ
      (fun _ => (1 : ℂ)) = 0 := by
    ext i
    simp only [J, allOnesMat, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_ite, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self, Pi.zero_apply]
  change (((rS - s2) * (inp.sReps.length : ℂ))⁻¹ • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))) *ᵥ
    (fun _ => (1 : ℂ)) = 0
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, smul_zero]

lemma thm32_sReps_length_pos {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp) :
    0 < inp.sReps.length := by
  obtain ⟨ie, _, _, hie, _⟩ := findHyperbolicPairs_head_spec hv.toValidOrth2fQuad
  omega

lemma thm32_rSC_sub_s2C_ne_zero {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp) :
    ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) -
      ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) ≠ 0 := by
  have hm2 : 2 ≤ inp.m₀ := hv.hm_ge2
  have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
  have hpow : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 2) := pow_pos (by omega) _
  have hne : (inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1) -
      (-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1) ≠ 0 := by
    rw [hpow]
    rcases hv.hε with h | h <;> rw [h] <;> nlinarith
  exact_mod_cast hne

end Helpers

section ConeActionAndPhi0

variable {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
  [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
  [CharP (F2qCarrier inp.ops) 2]
include hv hF

lemma adjSMat_mulVec_of_sOut_zero_gen (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀)
    {b : Fin inp.sReps.length → ℂ} (hb_out : ∀ x, b (d.sOutPoint x) = 0) :
    ((adjSMat inp *ᵥ b) ⟨d.ie, d.hie⟩ =
        ∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length, b (d.sConePoint hm3 p.1 p.2)) ∧
    (∀ c₀ s₀', (adjSMat inp *ᵥ b) (d.sConePoint hm3 c₀ s₀') =
        b ⟨d.ie, d.hie⟩ + (∑ c ∈ Finset.univ.erase c₀, b (d.sConePoint hm3 c s₀')) +
          ∑ s' : Fin d.inp'.sReps.length, adjSMat d.inp' s₀' s' *
            ∑ c : F2qCarrier inp.ops, b (d.sConePoint hm3 c s')) ∧
    (∀ u, (adjSMat inp *ᵥ b) (d.sOutPoint u) =
        ∑ s' : Fin d.inp'.sReps.length, b (d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s')) := by
  let hv' := inducedHyperbolicSubInput_valid hv.toValidOrth2fQuad hm3 d.hie d.hjf d.hBef_fin
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  have hadj_iff : ∀ s t : Fin inp.sReps.length,
      adjSMat inp s t = if s ≠ t ∧ d.qs.B (sVecAt inp s) (sVecAt inp t) = 0 then 1 else 0 :=
    fun s t => by
      rw [adjSMat, Matrix.of_apply, buildAdjSInt_entry]
      have hBiff : evalPolarF2q inp.ops inp.qMat inp.sReps[s] inp.sReps[t] = inp.ops.zero ↔
          d.qs.B (sVecAt inp s) (sVecAt inp t) = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).symm
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (⟨h1.1, hBiff.1 h1.2⟩) h2
      · exact absurd (⟨h2.1, hBiff.2 h2.2⟩) h1
      · rfl
  have hadj'_iff : ∀ s' t' : Fin d.inp'.sReps.length,
      adjSMat d.inp' s' t' =
        if s' ≠ t' ∧ d.qs'.B (d.sVecAt' s') (d.sVecAt' t') = 0 then 1 else 0 :=
    fun s' t' => by
      rw [adjSMat, Matrix.of_apply, buildAdjSInt_entry]
      have hBiff : evalPolarF2q inp.ops d.inp'.qMat d.inp'.sReps[s'] d.inp'.sReps[t'] =
          inp.ops.zero ↔ d.qs'.B (d.sVecAt' s') (d.sVecAt' t') = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv'.hops hF _ _).symm
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (⟨h1.1, hBiff.1 h1.2⟩) h2
      · exact absurd (⟨h2.1, hBiff.2 h2.2⟩) h1
      · rfl
  have hsum_split : ∀ s : Fin inp.sReps.length, (adjSMat inp *ᵥ b) s =
      adjSMat inp s ⟨d.ie, d.hie⟩ * b ⟨d.ie, d.hie⟩ +
        ∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
          adjSMat inp s (d.sConePoint hm3 p.1 p.2) * b (d.sConePoint hm3 p.1 p.2) := fun s => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1]
    simp_rw [d.sHypEquiv_cone, d.sHypEquiv_out, hb_out, mul_zero, Finset.sum_const_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum_split ⟨d.ie, d.hie⟩, hadj_iff, if_neg (fun h => h.1 rfl), zero_mul, zero_add]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hadj_iff]
    obtain ⟨lam, _, hvec⟩ := d.sConePoint_prop hm3 p.1 p.2
    have hB0 : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp (d.sConePoint hm3 p.1 p.2)) = 0 := by
      rw [hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
    rw [if_pos ⟨(d.sConePoint_ne_e1 hm3 p.1 p.2).symm, hB0⟩, one_mul]
  · intro c₀ s₀'
    rw [hsum_split (d.sConePoint hm3 c₀ s₀')]
    obtain ⟨lam0, hlam0, hvec0⟩ := d.sConePoint_prop hm3 c₀ s₀'
    have he1 : adjSMat inp (d.sConePoint hm3 c₀ s₀') ⟨d.ie, d.hie⟩ = 1 := by
      rw [hadj_iff]
      have hB0 : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp ⟨d.ie, d.hie⟩) = 0 := by
        rw [d.qs.B_symm, hvec0, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
      exact if_pos ⟨d.sConePoint_ne_e1 hm3 c₀ s₀', hB0⟩
    rw [he1, one_mul, Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀')]
    have hs0_term : (∑ c : F2qCarrier inp.ops, adjSMat inp (d.sConePoint hm3 c₀ s₀')
          (d.sConePoint hm3 c s₀') * b (d.sConePoint hm3 c s₀')) =
        ∑ c ∈ Finset.univ.erase c₀, b (d.sConePoint hm3 c s₀') := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), hadj_iff,
        if_neg (fun h => h.1 rfl), zero_mul, zero_add]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hadj_iff]
      obtain ⟨lam, _, hvec⟩ := d.sConePoint_prop hm3 c s₀'
      have hne : d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s₀' := fun h =>
        (Finset.ne_of_mem_erase hc) (d.sConePoint_inj hm3 h).1.symm
      have hB0 : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀'))
          (sVecAt inp (d.sConePoint hm3 c s₀')) = 0 := by
        rw [hvec0, hvec, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, d.qs'.B_self]
        simp
      rw [if_pos ⟨hne, hB0⟩, one_mul]
    have hrest_term : (∑ s' ∈ Finset.univ.erase s₀', ∑ c : F2qCarrier inp.ops,
          adjSMat inp (d.sConePoint hm3 c₀ s₀') (d.sConePoint hm3 c s') *
            b (d.sConePoint hm3 c s')) =
        ∑ s' : Fin d.inp'.sReps.length, adjSMat d.inp' s₀' s' *
          ∑ c : F2qCarrier inp.ops, b (d.sConePoint hm3 c s') := by
      symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀'), hadj'_iff,
        if_neg (fun h => h.1 rfl), zero_mul, zero_add]
      refine Finset.sum_congr rfl fun s' hs' => ?_
      have hs'_ne : s₀' ≠ s' := (Finset.ne_of_mem_erase hs').symm
      rw [hadj'_iff]
      by_cases hB' : d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0
      · rw [if_pos ⟨hs'_ne, hB'⟩, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hadj_iff]
        obtain ⟨lam, _, hvec⟩ := d.sConePoint_prop hm3 c s'
        have hne : d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s' := fun h =>
          hs'_ne (d.sConePoint_inj hm3 h).2
        have hB0 : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀'))
            (sVecAt inp (d.sConePoint hm3 c s')) = 0 := by
          rw [hvec0, hvec, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B]
          simp [hB']
        rw [if_pos ⟨hne, hB0⟩]
      · rw [if_neg (fun h => hB' h.2), zero_mul]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hadj_iff]
        obtain ⟨lam, hlam, hvec⟩ := d.sConePoint_prop hm3 c s'
        have hBne : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀'))
            (sVecAt inp (d.sConePoint hm3 c s')) ≠ 0 := by
          rw [hvec0, hvec, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B]
          simpa using mul_ne_zero hlam0 (mul_ne_zero hlam hB')
        rw [if_neg (fun h => hBne h.2), zero_mul]
    rw [hs0_term, hrest_term, add_assoc]
  · intro u
    rw [hsum_split (d.sOutPoint u)]
    have he1 : adjSMat inp (d.sOutPoint u) ⟨d.ie, d.hie⟩ = 0 := by
      rw [hadj_iff]
      have hBne : d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp ⟨d.ie, d.hie⟩) ≠ 0 := by
        rw [d.qs.B_symm]; exact d.sOutPoint_sOutPred u
      rw [if_neg (fun h => hBne h.2)]
    rw [he1, zero_mul, zero_add, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_eq_single (d.qs'.B u (d.sVecAt' s'))]
    · rw [hadj_iff]
      obtain ⟨lam_u, hlu, hvu⟩ := d.sOutPoint_prop u
      obtain ⟨lam_c, hlc, hvc⟩ := d.sConePoint_prop hm3 (d.qs'.B u (d.sVecAt' s')) s'
      have hne : d.sOutPoint u ≠ d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s' := fun h =>
        d.sConePoint_not_sOutPred hm3 _ _ (h ▸ d.sOutPoint_sOutPred u)
      have hB0 : d.qs.B (sVecAt inp (d.sOutPoint u))
          (sVecAt inp (d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s')) = 0 := by
        rw [hvu, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B]
        simp only [mul_zero, zero_add, mul_one, CharTwo.add_self_eq_zero]
      rw [if_pos ⟨hne, hB0⟩, one_mul]
    · intro c _ hc
      rw [hadj_iff]
      obtain ⟨lam_u, hlu, hvu⟩ := d.sOutPoint_prop u
      obtain ⟨lam_c, hlc, hvc⟩ := d.sConePoint_prop hm3 c s'
      have hBne : d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp (d.sConePoint hm3 c s')) ≠ 0 := by
        rw [hvu, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B]
        have hsum_ne : (1 : F2qCarrier inp.ops) * c + d.qs'.B u (d.sVecAt' s') ≠ 0 := fun h0 => by
          rw [one_mul] at h0
          apply hc
          calc c = (c + d.qs'.B u (d.sVecAt' s')) + d.qs'.B u (d.sVecAt' s') := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = d.qs'.B u (d.sVecAt' s') := by rw [h0, zero_add]
        simpa using mul_ne_zero hlu (mul_ne_zero hlc hsum_ne)
      rw [if_neg (fun h => hBne h.2), zero_mul]
    · intro hc; exact absurd (Finset.mem_univ _) hc

noncomputable def phi0VecGen (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    Fin inp.sReps.length → ℂ :=
  fun s => if s = ⟨d.ie, d.hie⟩ then (1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1))
    else if d.sOutPred s then 0 else 1

lemma phi0VecGen_e1 (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    phi0VecGen hv hF d ⟨d.ie, d.hie⟩ = 1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) := by
  simp [phi0VecGen]

lemma phi0VecGen_e1_ne_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hm3 : 3 ≤ inp.m₀) :
    phi0VecGen hv hF d ⟨d.ie, d.hie⟩ ≠ 0 := by
  rw [phi0VecGen_e1]
  have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
  have hpow4 : (4 : ℤ) ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := by
    calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      _ ≤ (inp.q : ℤ) ^ 2 := pow_le_pow_left₀ (by omega) hq2 2
      _ ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hne : (1 - inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1)) ≠ 0 := by
    rcases hv.hε with h | h <;> rw [h] <;> omega
  exact_mod_cast hne

lemma phi0VecGen_cone (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hm3 : 3 ≤ inp.m₀)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    phi0VecGen hv hF d (d.sConePoint hm3 c s') = 1 := by
  simp [phi0VecGen, d.sConePoint_ne_e1 hm3 c s', d.sConePoint_not_sOutPred hm3 c s']

lemma phi0VecGen_out (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    phi0VecGen hv hF d (d.sOutPoint u) = 0 := by
  have hne : d.sOutPoint u ≠ ⟨d.ie, d.hie⟩ := fun h => by
    have hp := d.sOutPoint_sOutPred u
    rw [h] at hp
    exact hp (by change d.qs.B d.e₁ d.e₁ = 0; exact d.qs.B_self _)
  simp [phi0VecGen, hne, d.sOutPoint_sOutPred u]

lemma adjSMat_mulVec_phi0VecGen (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀) (hv' : ValidOrth2fGeomInput d.inp') :
    adjSMat inp *ᵥ phi0VecGen hv hF d =
      s2C inp • phi0VecGen hv hF d +
        (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) • (fun _ : Fin inp.sReps.length => (1 : ℂ)) := by
  have hs' : d.inp'.sReps.length = orthSCard (inp.m₀ - 1) inp.q inp.ε := by
    have hZ := hv'.toValidOrth2fQuad.sReps_length_eq
    change (d.inp'.sReps.length : ℤ) = orthSCard (inp.m₀ - 1) inp.q inp.ε at hZ
    omega
  have hdeg' : ∀ s₀' : Fin d.inp'.sReps.length,
      (∑ s' : Fin d.inp'.sReps.length, adjSMat d.inp' s₀' s') =
        (inp.q : ℂ) * (orthSCard (inp.m₀ - 2) inp.q inp.ε : ℂ) := fun s₀' => by
    have hreg := congrFun (congrFun hv'.adjS_srg.2.2.1 s₀') s₀'
    simp only [Matrix.mul_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul,
      mul_one] at hreg
    rw [hreg, show d.inp'.m₀ - 1 = inp.m₀ - 2 from by change inp.m₀ - 1 - 1 = inp.m₀ - 2; omega]
    rfl
  obtain ⟨he1, hcone, hout⟩ :=
    adjSMat_mulVec_of_sOut_zero_gen hv hF d hm3 (phi0VecGen_out hv hF d)
  have hq2 : 2 ≤ inp.q := hv.hq_ge2
  have hq1_ne : (inp.q : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (by omega : (inp.q : ℤ) - 1 ≠ 0)
  have hS1 := congrArg (Int.cast (R := ℂ))
    (orthSCard_mul_sub_one (inp.m₀ - 1) inp.q inp.ε hv.hε (by omega) hq2)
  have hS2 := congrArg (Int.cast (R := ℂ))
    (orthSCard_mul_sub_one (inp.m₀ - 2) inp.q inp.ε hv.hε (by omega) hq2)
  rw [show inp.m₀ - 1 - 1 = inp.m₀ - 2 by omega] at hS1
  rw [show inp.m₀ - 2 - 1 = inp.m₀ - 3 by omega] at hS2
  push_cast at hS1 hS2
  have hqm1 : (inp.q : ℂ) ^ (inp.m₀ - 1) = (inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hqm2 : (inp.q : ℂ) ^ (inp.m₀ - 2) = (inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 3) := by
    rw [← pow_succ']; congr 1; omega
  have hs'_C : (d.inp'.sReps.length : ℂ) = (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) := by
    exact_mod_cast hs'
  have heps2 : (inp.ε : ℂ) ^ 2 = 1 := by rcases hv.hε with h | h <;> rw [h] <;> norm_num
  ext s
  obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
  rcases p with (⟨⟩ | ⟨c₀, s₀'⟩) | u
  · rw [d.sHypEquiv_e1, he1]
    simp_rw [phi0VecGen_cone hv hF d hm3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, f2qCarrier_card, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_mul, hs'_C]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, phi0VecGen_e1]
    apply mul_right_cancel₀ hq1_ne
    dsimp only [s2C]
    push_cast
    calc ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) * ((inp.q : ℂ) - 1)
        = (inp.q : ℂ) * ((orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) * ((inp.q : ℂ) - 1)) := by ring
      _ = (inp.q : ℂ) * (((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) *
            ((inp.q : ℂ) ^ (inp.m₀ - 2) + (inp.ε : ℂ))) := by rw [hS1]
      _ = (-(inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) - 1) *
              (1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) * ((inp.q : ℂ) - 1) +
            ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) *
              ((inp.q : ℂ) ^ (inp.m₀ - 2) + (inp.ε : ℂ)) := by
            rw [hqm1]; rcases hv.hε with h | h <;> rw [h] <;> norm_num <;> ring
      _ = (((-(inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) - 1) *
              (1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) +
            (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) * 1)) * ((inp.q : ℂ) - 1) := by
            rw [← hS1]; ring
  · rw [d.sHypEquiv_cone, hcone]
    have hcard_er : (Finset.univ.erase c₀ : Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, f2qCarrier_card]
    simp_rw [phi0VecGen_e1, phi0VecGen_cone hv hF d hm3, Finset.sum_const, hcard_er,
      Finset.card_univ, f2qCarrier_card, nsmul_eq_mul, mul_one, ← Finset.sum_mul, hdeg' s₀']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, phi0VecGen_cone hv hF d hm3]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    apply mul_right_cancel₀ hq1_ne
    dsimp only [s2C]
    push_cast
    calc ((1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) + ((inp.q : ℂ) - 1) +
            (inp.q : ℂ) * (orthSCard (inp.m₀ - 2) inp.q inp.ε : ℂ) * (inp.q : ℂ))) * ((inp.q : ℂ) - 1)
        = (1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) + ((inp.q : ℂ) - 1)) * ((inp.q : ℂ) - 1) +
            (inp.q : ℂ) ^ 2 * ((orthSCard (inp.m₀ - 2) inp.q inp.ε : ℂ) * ((inp.q : ℂ) - 1)) := by ring
      _ = (1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) + ((inp.q : ℂ) - 1)) * ((inp.q : ℂ) - 1) +
            (inp.q : ℂ) ^ 2 * (((inp.q : ℂ) ^ (inp.m₀ - 2) - (inp.ε : ℂ)) *
              ((inp.q : ℂ) ^ (inp.m₀ - 3) + (inp.ε : ℂ))) := by rw [hS2]
      _ = (-(inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) - 1) * ((inp.q : ℂ) - 1) +
            ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) *
              ((inp.q : ℂ) ^ (inp.m₀ - 2) + (inp.ε : ℂ)) := by
            rw [hqm1, hqm2]; rcases hv.hε with h | h <;> rw [h] <;> norm_num <;> ring
      _ = (((-(inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) - 1) * 1 +
            (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) * 1)) * ((inp.q : ℂ) - 1) := by
            rw [← hS1]; ring
  · rw [d.sHypEquiv_out, hout]
    simp_rw [phi0VecGen_cone hv hF d hm3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hs'_C]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, phi0VecGen_out hv hF d]
    ring

lemma phi0VecGen_mem_ker_PS (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀) (hv' : ValidOrth2fGeomInput d.inp') :
    phi0VecGen hv hF d ∈ LinearMap.ker (thm32PSMat inp).toLin' := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  exact thm32_srg_ker_PS_of_A_eq hv (adjSMat_mulVec_phi0VecGen hv hF d hm3 hv')

lemma adjSMat_mulVec_liftVS_eigen (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀)
    {z' : Fin d.inp'.sReps.length → ℂ} (hz' : ∑ s' : Fin d.inp'.sReps.length, z' s' = 0)
    {lam' : ℂ} (hAz' : adjSMat d.inp' *ᵥ z' = lam' • z') :
    adjSMat inp *ᵥ d.liftVS hm3 z' =
      ((inp.q : ℂ) - 1 + (inp.q : ℂ) * lam') • d.liftVS hm3 z' := by
  obtain ⟨he1, hcone, hout⟩ :=
    adjSMat_mulVec_of_sOut_zero_gen hv hF d hm3 (d.liftVS_out hm3 z')
  ext s
  obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
  rcases p with (⟨⟩ | ⟨c₀, s₀'⟩) | u
  · rw [d.sHypEquiv_e1, he1, Fintype.sum_prod_type]
    simp_rw [d.liftVS_cone, hz', Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul,
      d.liftVS_e1, mul_zero]
  · rw [d.sHypEquiv_cone, hcone, d.liftVS_e1, zero_add]
    have hcard_er : (Finset.univ.erase c₀ : Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, f2qCarrier_card]
    simp_rw [d.liftVS_cone, Finset.sum_const, hcard_er, Finset.card_univ, f2qCarrier_card,
      nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, d.liftVS_cone]
    have hs0' := congrFun hAz' s₀'
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hs0'
    simp_rw [← mul_left_comm (inp.q : ℂ)]
    rw [← Finset.mul_sum, hs0', Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
    ring
  · rw [d.sHypEquiv_out, hout]
    simp_rw [d.liftVS_cone, hz', Pi.smul_apply, smul_eq_mul, d.liftVS_out, mul_zero]

lemma liftVS_ker_PS_mem_ker_PS (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀) (hv' : ValidOrth2fGeomInput d.inp')
    {z' : Fin d.inp'.sReps.length → ℂ}
    (hker : z' ∈ LinearMap.ker (thm32PSMat d.inp').toLin')
    (hz' : ∑ s' : Fin d.inp'.sReps.length, z' s' = 0) :
    d.liftVS hm3 z' ∈ LinearMap.ker (thm32PSMat inp).toLin' := by
  have hS'_pos : (d.inp'.sReps.length : ℂ) ≠ 0 := by
    exact_mod_cast (thm32_sReps_length_pos hv').ne'
  have hrs_ne : ((d.inp'.ε * (d.inp'.q : ℤ) ^ (d.inp'.m₀ - 1) - 1 : ℤ) : ℂ) -
      ((-d.inp'.ε * (d.inp'.q : ℤ) ^ (d.inp'.m₀ - 2) - 1 : ℤ) : ℂ) ≠ 0 :=
    thm32_rSC_sub_s2C_ne_zero hv'
  have hJ'z : (allOnesMat d.inp'.sReps.length ℂ) *ᵥ z' = 0 := by
    ext i; simp [allOnesMat, Matrix.mulVec, dotProduct, hz']
  have hSz : (((d.inp'.sReps.length : ℂ) • 1 - allOnesMat d.inp'.sReps.length ℂ) *ᵥ z') =
      (d.inp'.sReps.length : ℂ) • z' := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ'z, sub_zero]
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hker
  dsimp only [thm32PSMat] at hker
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hSz, Matrix.mulVec_smul, smul_smul] at hker
  have hsc : (((((d.inp'.ε * (d.inp'.q : ℤ) ^ (d.inp'.m₀ - 1) - 1 : ℤ) : ℂ) -
        ((-d.inp'.ε * (d.inp'.q : ℤ) ^ (d.inp'.m₀ - 2) - 1 : ℤ) : ℂ)) *
        (d.inp'.sReps.length : ℂ))⁻¹ * (d.inp'.sReps.length : ℂ)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero hrs_ne hS'_pos)) hS'_pos
  have hAz_sub : (adjSMat d.inp' - s2C d.inp' • 1) *ᵥ z' = 0 :=
    (smul_eq_zero.1 hker).resolve_left hsc
  have hAz : adjSMat d.inp' *ᵥ z' = s2C d.inp' • z' := by
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAz_sub
  have hmul := adjSMat_mulVec_liftVS_eigen hv hF d hm3 hz' hAz
  have hlam : (inp.q : ℂ) - 1 + (inp.q : ℂ) * s2C d.inp' = s2C inp := by
    dsimp only [s2C]
    have hm1 : d.inp'.m₀ - 2 = inp.m₀ - 3 := by change (inp.m₀ - 1) - 2 = inp.m₀ - 3; omega
    have hpow : (inp.q : ℤ) ^ (inp.m₀ - 2) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 3) := by
      rw [← pow_succ']; congr 1; omega
    have hq' : d.inp'.q = inp.q := rfl
    have he' : d.inp'.ε = inp.ε := rfl
    rw [hq', he', hm1, hpow]
    push_cast
    ring
  rw [hlam] at hmul
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  refine thm32_srg_ker_PS_of_A_eq hv (κ := 0) ?_
  rw [hmul, zero_smul, add_zero]

lemma liftVS_range_PS_mem_range_PS (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀) (hv' : ValidOrth2fGeomInput d.inp')
    {v' : Fin d.inp'.sReps.length → ℂ}
    (hv'_mem : v' ∈ LinearMap.range (thm32PSMat d.inp').toLin') :
    d.liftVS hm3 v' ∈ LinearMap.range (thm32PSMat inp).toLin' := by
  obtain ⟨u', rfl⟩ := hv'_mem
  let A' := adjSMat d.inp'
  let rS' : ℂ := ((d.inp'.ε * (d.inp'.q : ℤ) ^ (d.inp'.m₀ - 1) - 1 : ℤ) : ℂ)
  let s2' : ℂ := ((-d.inp'.ε * (d.inp'.q : ℤ) ^ (d.inp'.m₀ - 2) - 1 : ℤ) : ℂ)
  let J' := allOnesMat d.inp'.sReps.length ℂ
  let c' : ℂ := (((rS' - s2') * (d.inp'.sReps.length : ℂ))⁻¹)
  obtain ⟨hSymm', _, hreg', hsrg'⟩ := hv'.adjS_srg
  have hJ'S' : J' * ((d.inp'.sReps.length : ℂ) • 1 - J') = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      J', allOnesMat, smul_eq_mul, Matrix.zero_apply, Matrix.of_apply, one_mul,
      mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]
  have hS'comm : (A' - s2' • 1) * ((d.inp'.sReps.length : ℂ) • 1 - J') =
      ((d.inp'.sReps.length : ℂ) • 1 - J') * (A' - s2' • 1) := by
    have hJsymm : J'ᵀ = J' := by ext i j; simp [J', allOnesMat]
    have hJA : J' * A' = A' * J' := by
      calc J' * A' = J'ᵀ * A'ᵀ := by rw [hJsymm, hSymm']
        _ = (A' * J')ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (((d.inp'.q : ℂ) * (orthSCard (d.inp'.m₀ - 1) d.inp'.q d.inp'.ε : ℂ)) • J')ᵀ := by
            rw [hreg']
        _ = ((d.inp'.q : ℂ) * (orthSCard (d.inp'.m₀ - 1) d.inp'.q d.inp'.ε : ℂ)) • J' := by
            rw [Matrix.transpose_smul, hJsymm]
        _ = A' * J' := hreg'.symm
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJA, smul_sub, smul_smul]
    rw [mul_comm (d.inp'.sReps.length : ℂ) s2']
    abel
  have hsum_v' : (∑ s' : Fin d.inp'.sReps.length, ((thm32PSMat d.inp').toLin' u') s') = 0 := by
    change ∑ s', (thm32PSMat d.inp' *ᵥ u') s' = 0
    have hJ'v : J' *ᵥ (thm32PSMat d.inp' *ᵥ u') = 0 := by
      rw [Matrix.mulVec_mulVec]
      dsimp only [thm32PSMat]
      change (J' * (c' • ((A' - s2' • 1) * ((d.inp'.sReps.length : ℂ) • 1 - J')))) *ᵥ u' = 0
      rw [hS'comm, Matrix.mul_smul, ← Matrix.mul_assoc, hJ'S', Matrix.zero_mul, smul_zero,
        Matrix.zero_mulVec]
    have h0 := congrFun hJ'v ⟨0, thm32_sReps_length_pos hv'⟩
    simpa [J', allOnesMat, Matrix.mulVec, dotProduct] using h0
  have hAv' : A' *ᵥ ((thm32PSMat d.inp').toLin' u') = rS' • ((thm32PSMat d.inp').toLin' u') := by
    have hsub : (A' - rS' • 1) *ᵥ ((thm32PSMat d.inp').toLin' u') = 0 := by
      change (A' - rS' • 1) *ᵥ (thm32PSMat d.inp' *ᵥ u') = 0
      rw [Matrix.mulVec_mulVec]
      dsimp only [thm32PSMat]
      change ((A' - rS' • 1) * (c' • ((A' - s2' • 1) * ((d.inp'.sReps.length : ℂ) • 1 - J')))) *ᵥ u' = 0
      rw [Matrix.mul_smul, ← Matrix.mul_assoc ((A' - rS' • 1)), hsrg', Matrix.smul_mul, hJ'S',
        smul_zero, smul_zero, Matrix.zero_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
    exact hsub
  have hmul := adjSMat_mulVec_liftVS_eigen hv hF d hm3 hsum_v' hAv'
  have hlam : (inp.q : ℂ) - 1 + (inp.q : ℂ) * rS' = ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) := by
    dsimp only [rS']
    have hm1 : d.inp'.m₀ - 1 = inp.m₀ - 2 := by change (inp.m₀ - 1) - 1 = inp.m₀ - 2; omega
    have hpow : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
      rw [← pow_succ']; congr 1; omega
    have hq' : d.inp'.q = inp.q := rfl
    have he' : d.inp'.ε = inp.ε := rfl
    rw [hq', he', hm1, hpow]
    push_cast
    ring
  rw [hlam] at hmul
  have hsum_lift : (∑ s : Fin inp.sReps.length, d.liftVS hm3 ((thm32PSMat d.inp').toLin' u') s) = 0 := by
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1,
      d.liftVS_e1, zero_add]
    simp_rw [d.sHypEquiv_cone, d.sHypEquiv_out, d.liftVS_cone, d.liftVS_out, Finset.sum_const_zero,
      add_zero, Fintype.sum_prod_type_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hsum_v', mul_zero]
  have hJ_lift : (allOnesMat inp.sReps.length ℂ) *ᵥ d.liftVS hm3 ((thm32PSMat d.inp').toLin' u') = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, allOnesMat, Matrix.of_apply, one_mul, Pi.zero_apply]
    exact hsum_lift
  have hSJ_lift : ((inp.sReps.length : ℂ) • 1 - allOnesMat inp.sReps.length ℂ) *ᵥ
      d.liftVS hm3 ((thm32PSMat d.inp').toLin' u') =
      (inp.sReps.length : ℂ) • d.liftVS hm3 ((thm32PSMat d.inp').toLin' u') := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJ_lift, sub_zero]
  refine ⟨d.liftVS hm3 ((thm32PSMat d.inp').toLin' u'), ?_⟩
  change thm32PSMat inp *ᵥ d.liftVS hm3 ((thm32PSMat d.inp').toLin' u') = _
  rw [thm32PSMat_def inp, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hSJ_lift, Matrix.mulVec_smul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, ← sub_smul, smul_smul, smul_smul]
  have hrs_ne := thm32_rSC_sub_s2C_ne_zero hv
  have hS_pos : (inp.sReps.length : ℂ) ≠ 0 := by exact_mod_cast (thm32_sReps_length_pos hv).ne'
  rw [mul_assoc, mul_comm (inp.sReps.length : ℂ),
    inv_mul_cancel₀ (mul_ne_zero hrs_ne hS_pos), one_smul]

lemma eTheta_range_sum_n1PerpVec_eq_zero_gen (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin') :
    ∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      y (d.n1PerpVec hm3 p.1 p.2) = 0 := by
  let hv' : ValidOrth2fQuad d.inp' :=
    inducedHyperbolicSubInput_valid hv.toValidOrth2fQuad hm3 d.hie d.hjf d.hBef_fin
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  obtain ⟨u, rfl⟩ := hy
  change ∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
    (eThetaCMat inp α *ᵥ u) (d.n1PerpVec hm3 p.1 p.2) = 0
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w₀ _ => ?_
  rw [← Finset.sum_mul]
  have hcol : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      eThetaCMat inp α (d.n1PerpVec hm3 p.1 p.2) w₀) = 0 := by
    have hsymm : ∀ w₁ w₂, eThetaCMat inp α w₁ w₂ = eThetaCMat inp α w₂ w₁ := fun w₁ w₂ => by
      have hs := congrFun (congrFun (eThetaCMat_symm hv.toValidOrth2fQuad hp₀ hα) w₂) w₁
      simpa [Matrix.transpose_apply] using hs
    simp_rw [hsymm _ w₀]
    obtain ⟨q₀, rfl⟩ := (d.n1HypEquiv hm3).surjective w₀
    rcases q₀ with ⟨b₀, u₀⟩ | ⟨a₀, w₀'⟩
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      refine Finset.sum_eq_zero fun w' _ => ?_
      let hbij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
        { toFun := fun a => b₀.1 * (a + d.qs'.B u₀ (d.n1VecAt' w'))
          invFun := fun k => k * b₀.1⁻¹ + d.qs'.B u₀ (d.n1VecAt' w')
          left_inv := fun a => by
            dsimp only
            rw [mul_comm b₀.1, mul_assoc, mul_inv_cancel₀ b₀.2, mul_one,
              add_assoc, CharTwo.add_self_eq_zero, add_zero]
          right_inv := fun k => by
            dsimp only
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc,
              mul_comm b₀.1 k, mul_assoc, mul_inv_cancel₀ b₀.2, mul_one] }
      have hterm : ∀ a : F2qCarrier inp.ops,
          eThetaCMat inp α (d.n1OutVec b₀ u₀) (d.n1PerpVec hm3 a w') =
            eThetaVal inp hv.toValidOrth2fQuad α hF (b₀.1 * (a + d.qs'.B u₀ (d.n1VecAt' w'))) :=
        fun a => by
          have hne : d.n1OutVec b₀ u₀ ≠ d.n1PerpVec hm3 a w' := fun h => by
            have hv_eq := congrArg (n1VecAt inp) h
            rw [d.n1OutVec_vec, d.n1PerpVec_vec] at hv_eq
            exact absurd (d.hypUnsplit_inj hv_eq).2.1 b₀.2
          rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg hne]
          change eThetaVal inp hv.toValidOrth2fQuad α hF
            (d.qs.B (n1VecAt inp (d.n1OutVec b₀ u₀)) (n1VecAt inp (d.n1PerpVec hm3 a w'))) = _
          rw [d.n1OutVec_vec, d.n1PerpVec_vec, d.hypUnsplit_B, d.qs'.B_smul_left]
          refine congrArg (eThetaVal inp hv.toValidOrth2fQuad α hF) ?_
          simp only [mul_zero, zero_add]
          ring
      rw [Finset.sum_congr rfl fun a _ => hterm a]
      change (∑ a : F2qCarrier inp.ops, eThetaVal inp hv.toValidOrth2fQuad α hF (hbij a)) = 0
      rw [Fintype.sum_equiv hbij _ (eThetaVal inp hv.toValidOrth2fQuad α hF) fun _ => rfl]
      exact eVal_sum_eq_zero hv.toValidOrth2fQuad hF hp₀ hα
    · rw [Fintype.sum_prod_type]
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      let w₀'' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length := w₀'
      have hdiag : (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          ∑ a : F2qCarrier inp.ops, eThetaCMat inp α (d.n1PerpVec hm3 a₀ w₀')
            (d.n1PerpVec hm3 a w')) =
          (inp.q : ℂ) * ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
            eThetaCMat d.inp' α w₀'' w' := by
        have hinner : ∀ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
            (∑ a : F2qCarrier inp.ops, eThetaCMat inp α (d.n1PerpVec hm3 a₀ w₀')
              (d.n1PerpVec hm3 a w')) = (inp.q : ℂ) * eThetaCMat d.inp' α w₀'' w' := fun w' => by
          let w'' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length := w'
          change (∑ a : F2qCarrier inp.ops, eThetaCMat inp α (d.n1PerpVec hm3 a₀ w₀')
            (d.n1PerpVec hm3 a w')) = (inp.q : ℂ) * eThetaCMat d.inp' α w₀'' w''
          by_cases hw' : w₀' = w'
          · subst hw'
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
              buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_pos rfl,
              show eThetaCMat d.inp' α w₀'' w'' =
                  (d.inp'.q : ℂ) ^ (d.inp'.m₀ - 1) - (d.inp'.ε : ℂ) from by
                change eThetaCMat d.inp' α w₀'' w₀'' = _
                rw [buildEThetaInt_entry_eq hv' hF' hp₀ hα, if_pos rfl]]
            have hrest : (∑ a ∈ Finset.univ.erase a₀,
                eThetaCMat inp α (d.n1PerpVec hm3 a₀ w₀') (d.n1PerpVec hm3 a w₀')) =
                ((inp.q : ℂ) - 1) * (-(inp.ε : ℂ)) := by
              have hcard_er : (Finset.univ.erase a₀ : Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, f2qCarrier_card]
              have hterm : ∀ a ∈ Finset.univ.erase a₀,
                  eThetaCMat inp α (d.n1PerpVec hm3 a₀ w₀') (d.n1PerpVec hm3 a w₀') =
                    -(inp.ε : ℂ) := fun a ha => by
                have hne : d.n1PerpVec hm3 a₀ w₀' ≠ d.n1PerpVec hm3 a w₀' := fun h => by
                  have hv_eq := congrArg (n1VecAt inp) h
                  rw [d.n1PerpVec_vec, d.n1PerpVec_vec] at hv_eq
                  exact (Finset.ne_of_mem_erase ha).symm (d.hypUnsplit_inj hv_eq).1
                rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg hne]
                change eThetaVal inp hv.toValidOrth2fQuad α hF
                  (d.qs.B (n1VecAt inp (d.n1PerpVec hm3 a₀ w₀'))
                    (n1VecAt inp (d.n1PerpVec hm3 a w₀'))) = -(inp.ε : ℂ)
                rw [d.n1PerpVec_vec, d.n1PerpVec_vec, d.hypUnsplit_B, d.qs'.B_self]
                simp [eThetaVal_zero_eq]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_er, nsmul_eq_mul,
                Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
            have hm1 : d.inp'.m₀ - 1 = inp.m₀ - 2 := by change (inp.m₀ - 1) - 1 = inp.m₀ - 2; omega
            have hpow : (inp.q : ℂ) ^ (inp.m₀ - 1) = (inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) := by
              rw [← pow_succ']; congr 1; omega
            have hq' : (d.inp'.q : ℂ) = (inp.q : ℂ) := rfl
            have he' : (d.inp'.ε : ℂ) = (inp.ε : ℂ) := rfl
            rw [hrest, hq', he', hm1, hpow]
            ring
          · have hconst : ∀ a : F2qCarrier inp.ops,
                eThetaCMat inp α (d.n1PerpVec hm3 a₀ w₀') (d.n1PerpVec hm3 a w') =
                  eThetaCMat d.inp' α w₀'' w'' := fun a => by
              have hne1 : d.n1PerpVec hm3 a₀ w₀' ≠ d.n1PerpVec hm3 a w' := fun h => by
                have hv_eq := congrArg (n1VecAt inp) h
                rw [d.n1PerpVec_vec hm3 a₀ w₀', d.n1PerpVec_vec hm3 a w'] at hv_eq
                exact hw' ((d.n1Equiv' hm3).injective (Subtype.ext (d.hypUnsplit_inj hv_eq).2.2))
              have hw'' : w₀'' ≠ w'' := fun h => hw' (Fin.ext (congrArg Fin.val h))
              rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg hne1,
                buildEThetaInt_entry_eq hv' hF' hp₀ hα, if_neg hw'']
              change eThetaVal inp hv.toValidOrth2fQuad α hF
                (d.qs.B (n1VecAt inp (d.n1PerpVec hm3 a₀ w₀'))
                  (n1VecAt inp (d.n1PerpVec hm3 a w'))) =
                eThetaVal d.inp' hv' α hF' (d.qs'.B (d.n1VecAt' w₀') (d.n1VecAt' w'))
              rw [d.n1PerpVec_vec hm3 a₀ w₀', d.n1PerpVec_vec hm3 a w',
                d.hypUnsplit_B]
              simp only [mul_zero, zero_add, add_zero]
              exact eThetaVal_induced_eq hv.toValidOrth2fQuad hF hm3 d.hie d.hjf d.hBef_fin _ _
            rw [Finset.sum_congr rfl fun a _ => hconst a, Finset.sum_const, Finset.card_univ,
              f2qCarrier_card, nsmul_eq_mul]
        exact (Finset.sum_congr rfl fun w' _ => hinner w').trans
          (Finset.mul_sum (Finset.univ : Finset (Fin (enumN1Vecs inp.ops d.inp'.qMat).length))
            (fun w' => eThetaCMat d.inp' α w₀'' w') (inp.q : ℂ)).symm
      rw [Finset.sum_comm, hdiag]
      change (inp.q : ℂ) * ∑ w' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length,
        eThetaCMat d.inp' α w₀'' w' = 0
      rw [eThetaCMat_row_sum hv' hF' hp₀ hα w₀'', mul_zero]
  rw [hcol, zero_mul]

lemma phi0VecGen_dot_M_sOut_eq_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin') :
    phi0VecGen hv hF d ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp)
      (fun s : Fin inp.sReps.length => if d.sOutPred s then (1 : ℂ) else 0) *ᵥ y) = 0 := by
  have hsum_y : ∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length, y w = 0 :=
    eTheta_range_sum_zero hv.toValidOrth2fQuad hF hp₀ hα hy
  have hsum_out : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      y (d.n1OutVec p.1 p.2)) = 0 := by
    have hsplit : (∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length, y w) =
        (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
          y (d.n1OutVec p.1 p.2)) +
        ∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
          y (d.n1PerpVec hm3 p.1 p.2) := by
      rw [← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl, Fintype.sum_sum_type]
      rfl
    rw [hsplit, eTheta_range_sum_n1PerpVec_eq_zero_gen hv hF d hm3 hp₀ hα hy, add_zero] at hsum_y
    exact hsum_y
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl, Fintype.sum_sum_type]
  have hite0 : ∀ (P : Prop) [Decidable P] (x : ℂ), ¬ P →
      (if P then (1 : ℂ) else 0) * x = 0 := fun _ _ _ h => by rw [if_neg h, zero_mul]
  have hperp : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      ∑ s : Fin inp.sReps.length, phi0VecGen hv hF d s *
        ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 p.1 p.2) s)
          then (1 : ℂ) else 0) * y (d.n1PerpVec hm3 p.1 p.2))) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1]
    rw [hite0 _ _ ((d.transvAct_sOut_e1 hm3).2 p.1 p.2), mul_zero,
      Finset.sum_eq_zero fun c _ => by
        rw [hite0 _ _ (by rw [d.sHypEquiv_cone]; exact (d.transvAct_sOut_cone hm3 c.1 c.2).2 p.1 p.2),
          mul_zero],
      Finset.sum_eq_zero fun u _ =>
        mul_eq_zero_of_left (by rw [d.sHypEquiv_out, phi0VecGen_out hv hF d u]) _,
      zero_add, add_zero]
  have hout : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      ∑ s : Fin inp.sReps.length, phi0VecGen hv hF d s *
        ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2) s)
          then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) = 0 := by
    let C₀ : ℂ := (1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) +
      ((inp.q : ℂ) - 1) * (d.inp'.sReps.length : ℂ)
    have hcoeff : ∀ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
          (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
        (∑ s : Fin inp.sReps.length, phi0VecGen hv hF d s *
          ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2) s)
            then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) =
          C₀ * y (d.n1OutVec p.1 p.2) := fun p => by
      rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1]
      rw [if_pos ((d.transvAct_sOut_e1 hm3).1 p.1 p.2), one_mul, phi0VecGen_e1]
      have hout_sum : (∑ u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
          phi0VecGen hv hF d ((d.sHypEquiv hm3).symm (Sum.inr u)) *
            ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
              ((d.sHypEquiv hm3).symm (Sum.inr u)))
              then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) = 0 :=
        Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (by rw [d.sHypEquiv_out, phi0VecGen_out hv hF d u]) _
      have hcone_sum : (∑ cs : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
          phi0VecGen hv hF d ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr cs))) *
            ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
              ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr cs))))
              then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) =
          (((inp.q : ℂ) - 1) * (d.inp'.sReps.length : ℂ)) * y (d.n1OutVec p.1 p.2) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ s' : Fin d.inp'.sReps.length,
            (∑ c : F2qCarrier inp.ops,
              phi0VecGen hv hF d ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) *
                ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
                  ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))))
                  then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2))) =
              ((inp.q : ℂ) - 1) * y (d.n1OutVec p.1 p.2) := fun s' => by
          have hite1 : ∀ (P : Prop) [Decidable P] (x : ℂ), P →
              (if P then (1 : ℂ) else 0) * x = x := fun _ _ _ h => by rw [if_pos h, one_mul]
          have hterm : ∀ c : F2qCarrier inp.ops,
              phi0VecGen hv hF d ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) *
                ((if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2)
                  ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))))
                  then (1 : ℂ) else 0) * y (d.n1OutVec p.1 p.2)) =
                (if c = d.qs'.B p.2 (d.sVecAt' s') then 0 else y (d.n1OutVec p.1 p.2)) := fun c => by
            rw [show phi0VecGen hv hF d ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr (c, s')))) = 1 from
              by rw [d.sHypEquiv_cone, phi0VecGen_cone hv hF d hm3], one_mul]
            by_cases hc : c = d.qs'.B p.2 (d.sVecAt' s')
            · rw [if_pos hc]
              exact hite0 _ _ (by rw [d.sHypEquiv_cone]; exact mt ((d.transvAct_sOut_cone hm3 c s').1 p.1 p.2).1 (not_not.2 hc.symm))
            · rw [if_neg hc]
              exact hite1 _ _ (by rw [d.sHypEquiv_cone]; exact ((d.transvAct_sOut_cone hm3 c s').1 p.1 p.2).2 (Ne.symm hc))
          rw [Finset.sum_congr rfl fun c _ => hterm c,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (d.qs'.B p.2 (d.sVecAt' s'))),
            if_pos rfl, zero_add]
          have hcard_er : (Finset.univ.erase (d.qs'.B p.2 (d.sVecAt' s')) :
              Finset (F2qCarrier inp.ops)).card = inp.q - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, f2qCarrier_card]
          rw [Finset.sum_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc),
            Finset.sum_const, hcard_er, nsmul_eq_mul,
            Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hout_sum, add_zero, hcone_sum]
      dsimp only [C₀]; ring
    simp_rw [hcoeff, ← Finset.mul_sum, hsum_out, mul_zero]
  exact (congrArg₂ (· + ·) hout hperp).trans (add_zero 0)

lemma phi0VecGen_dot_M_any_liftWTheta_eq_zero (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat d.inp' α).toLin')
    (x : Fin inp.sReps.length → ℂ) :
    phi0VecGen hv hF d ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ d.liftWTheta hm3 y') = 0 := by
  let hv' : ValidOrth2fQuad d.inp' :=
    inducedHyperbolicSubInput_valid hv.toValidOrth2fQuad hm3 d.hie d.hjf d.hBef_fin
  letI : Field (F2qCarrier d.inp'.ops) := instF
  haveI : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hF' : (instF : Field (F2qCarrier d.inp'.ops)) = F2qOps.toField d.inp'.ops hv'.hops := hF
  have hsum_y' : ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length, y' w' = 0 := by
    change ∑ w' : Fin (enumN1Vecs d.inp'.ops d.inp'.qMat).length, y' w' = 0
    exact eTheta_range_sum_zero hv' hF' hp₀ hα hy'
  let C_x : ℂ := (1 - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) * x ⟨d.ie, d.hie⟩ +
    ∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length, x (d.sConePoint hm3 p.1 p.2)
  have hinner_const : ∀ (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length),
      (∑ s : Fin inp.sReps.length,
        phi0VecGen hv hF d s * x (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 a w') s)) = C_x := by
    intro a w'
    let w := d.n1PerpVec hm3 a w'
    have hperm_map : ∀ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
        ∃ q : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
          HypSplitData.ksnTransvAct inp w (d.sConePoint hm3 p.1 p.2) =
            d.sConePoint hm3 q.1 q.2 := fun p => by
      obtain ⟨c2, _, htw⟩ := ksnTransvAct_n1PerpVec_cone hv hF d hm3 a w' p.1 p.2
      exact ⟨(c2 * (p.1 + a * d.qs'.B (d.sVecAt' p.2) (d.n1VecAt' w')),
        HypSplitData.ksnTransvAct d.inp' w' p.2), htw⟩
    let f : F2qCarrier inp.ops × Fin d.inp'.sReps.length →
        F2qCarrier inp.ops × Fin d.inp'.sReps.length := fun p => (hperm_map p).choose
    have hf_spec : ∀ p, d.sConePoint hm3 (f p).1 (f p).2 =
        HypSplitData.ksnTransvAct inp w (d.sConePoint hm3 p.1 p.2) :=
      fun p => (hperm_map p).choose_spec.symm
    have hf_invol : Function.Involutive f := fun p => by
      have h1 : d.sConePoint hm3 (f (f p)).1 (f (f p)).2 = d.sConePoint hm3 p.1 p.2 := by
        rw [hf_spec (f p), hf_spec p, ksnTransvAct_invol hv hF]
      obtain ⟨h1', h2'⟩ := d.sConePoint_inj hm3 h1
      exact Prod.ext h1' h2'
    let e_f : (F2qCarrier inp.ops × Fin d.inp'.sReps.length) ≃
        (F2qCarrier inp.ops × Fin d.inp'.sReps.length) := hf_invol.toPerm
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, d.sHypEquiv_e1,
      phi0VecGen_e1, ksnTransvAct_n1PerpVec_e1 hv hF d hm3 a w']
    have hout0 : (∑ u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        phi0VecGen hv hF d ((d.sHypEquiv hm3).symm (Sum.inr u)) *
          x (HypSplitData.ksnTransvAct inp w ((d.sHypEquiv hm3).symm (Sum.inr u)))) = 0 :=
      Finset.sum_eq_zero fun u _ =>
        mul_eq_zero_of_left (by rw [d.sHypEquiv_out, phi0VecGen_out hv hF d u]) _
    rw [hout0, add_zero]
    congr 1
    have hcone : (∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length,
        phi0VecGen hv hF d ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr p))) *
          x (HypSplitData.ksnTransvAct inp w
            ((d.sHypEquiv hm3).symm (Sum.inl (Sum.inr p))))) =
        ∑ p : F2qCarrier inp.ops × Fin d.inp'.sReps.length, x (d.sConePoint hm3 (e_f p).1 (e_f p).2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [d.sHypEquiv_cone, phi0VecGen_cone hv hF d hm3, one_mul, ← hf_spec p]
      rfl
    rw [hcone]
    exact Fintype.sum_equiv e_f _ (fun q => x (d.sConePoint hm3 q.1 q.2)) fun _ => rfl
  simp only [dotProduct, Matrix.mulVec, mProjKSNOp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl, Fintype.sum_sum_type]
  have hout_w : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} ×
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      ∑ s : Fin inp.sReps.length, phi0VecGen hv hF d s *
        (x (HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3) (Sum.inl p)) s) *
          d.liftWTheta hm3 y' ((d.n1HypEquiv hm3) (Sum.inl p)))) = 0 :=
    Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ => by
      dsimp only [HypSplitData.n1HypEquiv, Equiv.ofBijective, Equiv.coe_fn_mk]
      rw [d.liftWTheta_out, mul_zero, mul_zero]
  have hperp_w : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      ∑ s : Fin inp.sReps.length, phi0VecGen hv hF d s *
        (x (HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3) (Sum.inr p)) s) *
          d.liftWTheta hm3 y' ((d.n1HypEquiv hm3) (Sum.inr p)))) = 0 := by
    have hterm : ∀ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        (∑ s : Fin inp.sReps.length, phi0VecGen hv hF d s *
          (x (HypSplitData.ksnTransvAct inp ((d.n1HypEquiv hm3) (Sum.inr p)) s) *
            d.liftWTheta hm3 y' ((d.n1HypEquiv hm3) (Sum.inr p)))) = C_x * y' p.2 := fun p => by
      change (∑ s : Fin inp.sReps.length, phi0VecGen hv hF d s *
        (x (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 p.1 p.2) s) *
          d.liftWTheta hm3 y' (d.n1PerpVec hm3 p.1 p.2))) = C_x * y' p.2
      simp_rw [d.liftWTheta_perp, ← mul_assoc, ← Finset.sum_mul, hinner_const p.1 p.2]
    trans ∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length, C_x * y' p.2
    · exact Finset.sum_congr rfl fun p _ => hterm p
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, hsum_y', mul_zero, smul_zero]
  rw [hout_w, hperp_w, zero_add]

end ConeActionAndPhi0

section EmbedAndRowExt

noncomputable def embedZeroCone {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (hm3 : 3 ≤ inp.m₀) (z' : Fin d.inp'.sReps.length → ℂ) : Fin inp.sReps.length → ℂ :=
  fun s =>
    match (d.sHypEquiv hm3) s with
    | .inl (.inr (c, s')) => if c = 0 then z' s' else 0
    | _ => 0

lemma embedZeroCone_cone0 {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (hm3 : 3 ≤ inp.m₀) (z' : Fin d.inp'.sReps.length → ℂ) (s' : Fin d.inp'.sReps.length) :
    embedZeroCone d hm3 z' (d.sConePoint hm3 0 s') = z' s' := by
  simp only [embedZeroCone]
  have h1 : d.sHypEquiv hm3 (d.sConePoint hm3 0 s') = Sum.inl (Sum.inr (0, s')) :=
    (Equiv.apply_eq_iff_eq_symm_apply _).2 (d.sHypEquiv_cone hm3 0 s').symm
  rw [h1]
  simp only [ite_true]

lemma embedZeroCone_cone_ne {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (hm3 : 3 ≤ inp.m₀) (z' : Fin d.inp'.sReps.length → ℂ) {c : F2qCarrier inp.ops} (hc : c ≠ 0)
    (s' : Fin d.inp'.sReps.length) :
    embedZeroCone d hm3 z' (d.sConePoint hm3 c s') = 0 := by
  simp only [embedZeroCone]
  have h1 : d.sHypEquiv hm3 (d.sConePoint hm3 c s') = Sum.inl (Sum.inr (c, s')) :=
    (Equiv.apply_eq_iff_eq_symm_apply _).2 (d.sHypEquiv_cone hm3 c s').symm
  rw [h1]
  simp only [hc, ite_false]

lemma embedZeroCone_e1 {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (hm3 : 3 ≤ inp.m₀) (z' : Fin d.inp'.sReps.length → ℂ) :
    embedZeroCone d hm3 z' ⟨d.ie, d.hie⟩ = 0 := by
  simp only [embedZeroCone]
  have h1 : d.sHypEquiv hm3 ⟨d.ie, d.hie⟩ = Sum.inl (Sum.inl ()) :=
    (Equiv.apply_eq_iff_eq_symm_apply _).2 (d.sHypEquiv_e1 hm3).symm
  rw [h1]

lemma embedZeroCone_out {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (hm3 : 3 ≤ inp.m₀) (z' : Fin d.inp'.sReps.length → ℂ)
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    embedZeroCone d hm3 z' (d.sOutPoint u) = 0 := by
  simp only [embedZeroCone]
  have h1 : d.sHypEquiv hm3 (d.sOutPoint u) = Sum.inr u :=
    (Equiv.apply_eq_iff_eq_symm_apply _).2 (d.sHypEquiv_out hm3 u).symm
  rw [h1]

structure Thm32RowExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : 3 ≤ inp.m₀)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hv' : ValidOrth2fGeomInput d.inp') where
  d₀' : ℕ
  dS' : ℕ
  D' : ℕ
  D : ℕ
  hd₀'_eq : d₀' = (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  hdS'_eq : dS' = (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  hD'_eq : D' = d₀' + dS'
  hD'_pos : 1 ≤ D'
  hD_eq : D = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat
  hD'_le : D' ≤ D
  g₀ : Fin (D' - 1) → (Fin d.inp'.sReps.length → ℂ)
  hg₀_ker : ∀ k, g₀ k ∈ LinearMap.ker (thm32PSMat d.inp').toLin'
  hg₀_sum0 : ∀ k, ∑ s' : Fin d.inp'.sReps.length, g₀ k s' = 0
  hb'_ind : LinearIndependent ℂ (Fin.cases (fun _ : Fin d.inp'.sReps.length => (1 : ℂ)) g₀)
  hb'_mem : ∀ r, Fin.cases (fun _ : Fin d.inp'.sReps.length => (1 : ℂ)) g₀ r ∈
    LinearMap.ker (thm32PSMat d.inp').toLin'
  e'Idx : (Unit ⊕ Fin (D' - 1)) ≃ Fin D'
  P'_row : Matrix (Unit ⊕ Fin (D' - 1)) (Unit ⊕ Fin (D' - 1)) ℂ
  hP'_row_det : P'_row.det ≠ 0
  hP'_row_eq : Matrix.of (fun r s' =>
      Sum.elim (fun _ => (fun _ => (1 : ℂ))) g₀ r s') =
    P'_row * Matrix.of (fun r s' =>
      mProjB1Mat D' d.inp'.sReps.length (buildB1Block d.inp') (e'Idx r) s')
  bBot : Fin ((D' - 1) + 1) → (Fin inp.sReps.length → ℂ)
  hbBot_def : bBot = Fin.cases (motive := fun _ => Fin inp.sReps.length → ℂ)
    (phi0VecGen hv hF d) (fun k => d.liftVS hm3 (g₀ k))
  bTop : Fin (D - D') → (Fin inp.sReps.length → ℂ)
  hbTop_mem : ∀ i, bTop i ∈ LinearMap.ker (thm32PSMat inp).toLin'
  hbBot_mem : ∀ r, bBot r ∈ LinearMap.ker (thm32PSMat inp).toLin'
  hRow_ind : LinearIndependent ℂ (Sum.elim bTop bBot)
  eIdx : (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) ≃ Fin D
  P_row : Matrix (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) ℂ
  hP_row_det : P_row.det ≠ 0
  hP_row_eq : Matrix.of (Sum.elim bTop bBot) = P_row *
    Matrix.of (fun r s => mProjB1Mat D inp.sReps.length (buildB1Block inp) (eIdx r) s)

private lemma buildThm32RowExt_D'_pos {inp' : Orth2fGeomInput} (hv' : ValidOrth2fGeomInput inp') :
    1 ≤ (orthD0 inp'.m₀ inp'.q inp'.ε).toNat + (orthDS inp'.m₀ inp'.q inp'.ε).toNat := by
  let D' := (orthD0 inp'.m₀ inp'.q inp'.ε).toNat + (orthDS inp'.m₀ inp'.q inp'.ε).toNat
  obtain ⟨hB1'_len, _, hB1'_ind, hB1'_span, _, _⟩ := hv'.b1_vs_srg_spec
  have hker_eq' : LinearMap.ker (thm32PSMat inp').toLin' =
      Submodule.span ℂ (Set.range fun i : Fin (buildB1Block inp').length =>
        fun j : Fin inp'.sReps.length => (((buildB1Block inp')[i].getD j.1 0 : ℤ) : ℂ)) :=
    hB1'_span.symm
  have hfinKer' : Module.finrank ℂ (LinearMap.ker (thm32PSMat inp').toLin') = D' := by
    rw [hker_eq', finrank_span_eq_card hB1'_ind, Fintype.card_fin, hB1'_len]
  have h1_mem' : (fun _ : Fin inp'.sReps.length => (1 : ℂ)) ∈
      LinearMap.ker (thm32PSMat inp').toLin' := ones_mem_ker_PS inp'
  have h1_ne' : (fun _ : Fin inp'.sReps.length => (1 : ℂ)) ≠ 0 := fun h =>
    one_ne_zero (congrFun h ⟨0, thm32_sReps_length_pos hv'⟩)
  have hle := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).2 h1_mem')
  rw [finrank_span_singleton h1_ne', hfinKer'] at hle
  exact hle

private lemma buildThm32RowExt_g0 {inp' : Orth2fGeomInput} (hv' : ValidOrth2fGeomInput inp') :
    let D' := (orthD0 inp'.m₀ inp'.q inp'.ε).toNat + (orthDS inp'.m₀ inp'.q inp'.ε).toNat
    ∃ g₀ : Fin (D' - 1) → (Fin inp'.sReps.length → ℂ),
      (∀ k, g₀ k ∈ LinearMap.ker (thm32PSMat inp').toLin') ∧
      (∀ k, ∑ s' : Fin inp'.sReps.length, g₀ k s' = 0) ∧
      LinearIndependent ℂ g₀ ∧
      LinearIndependent ℂ (Fin.cases (fun _ : Fin inp'.sReps.length => (1 : ℂ)) g₀) ∧
      (∀ r, Fin.cases (fun _ : Fin inp'.sReps.length => (1 : ℂ)) g₀ r ∈
        LinearMap.ker (thm32PSMat inp').toLin') := by
  intro D'
  obtain ⟨hB1'_len, _, hB1'_ind, hB1'_span, _, _⟩ := hv'.b1_vs_srg_spec
  have hker_eq' : LinearMap.ker (thm32PSMat inp').toLin' =
      Submodule.span ℂ (Set.range fun i : Fin (buildB1Block inp').length =>
        fun j : Fin inp'.sReps.length => (((buildB1Block inp')[i].getD j.1 0 : ℤ) : ℂ)) :=
    hB1'_span.symm
  have hfinKer' : Module.finrank ℂ (LinearMap.ker (thm32PSMat inp').toLin') = D' := by
    rw [hker_eq', finrank_span_eq_card hB1'_ind, Fintype.card_fin, hB1'_len]
  have h1_mem' : (fun _ : Fin inp'.sReps.length => (1 : ℂ)) ∈
      LinearMap.ker (thm32PSMat inp').toLin' := ones_mem_ker_PS inp'
  have hD'_pos : 1 ≤ D' := buildThm32RowExt_D'_pos hv'
  let sumLin' : LinearMap.ker (thm32PSMat inp').toLin' →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ s' : Fin inp'.sReps.length, v.1 s'
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum] }
  let U₀' : Submodule ℂ (LinearMap.ker (thm32PSMat inp').toLin') := LinearMap.ker sumLin'
  have hS'_ne : (inp'.sReps.length : ℂ) ≠ 0 := by exact_mod_cast (thm32_sReps_length_pos hv').ne'
  have hsurj : Function.Surjective sumLin' := fun c => by
    refine ⟨((c * (inp'.sReps.length : ℂ)⁻¹) •
      ⟨fun _ => 1, h1_mem'⟩ : LinearMap.ker (thm32PSMat inp').toLin'), ?_⟩
    change ∑ s' : Fin inp'.sReps.length, (c * (inp'.sReps.length : ℂ)⁻¹) * 1 = c
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm (inp'.sReps.length : ℂ) c, mul_assoc, mul_inv_cancel₀ hS'_ne, mul_one]
  have hfinU₀' : Module.finrank ℂ U₀' = D' - 1 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker sumLin'
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hfinKer'] at hrank
    change 1 + Module.finrank ℂ U₀' = D' at hrank
    exact Nat.eq_sub_of_add_eq' hrank
  let U₀'_amb : Submodule ℂ (Fin inp'.sReps.length → ℂ) :=
    U₀'.map (LinearMap.ker (thm32PSMat inp').toLin').subtype
  have hfinU₀'_amb : Module.finrank ℂ U₀'_amb = (D' - 1) + 0 := by
    rw [Submodule.finrank_map_subtype_eq, hfinU₀', add_zero]
  have hU₀'_ext := Classical.choose_spec
    (extend_indep_to_basis (U := U₀'_amb)
      (b_bot := (Fin.elim0 : Fin 0 → (Fin inp'.sReps.length → ℂ)))
      hfinU₀'_amb (fun i => i.elim0) linearIndependent_empty_type)
  let g₀ : Fin (D' - 1) → (Fin inp'.sReps.length → ℂ) :=
    Classical.choose (extend_indep_to_basis (U := U₀'_amb)
      (b_bot := (Fin.elim0 : Fin 0 → (Fin inp'.sReps.length → ℂ)))
      hfinU₀'_amb (fun i => i.elim0) linearIndependent_empty_type)
  have hg₀_mem : ∀ k, g₀ k ∈ U₀'_amb := hU₀'_ext.1
  have hg₀_ker : ∀ k, g₀ k ∈ LinearMap.ker (thm32PSMat inp').toLin' := fun k => by
    obtain ⟨w, _, hw⟩ := hg₀_mem k; rw [← hw]; exact w.2
  have hg₀_sum0 : ∀ k, ∑ s' : Fin inp'.sReps.length, g₀ k s' = 0 := fun k => by
    obtain ⟨w, hw, hwv⟩ := hg₀_mem k; rw [← hwv]; exact hw
  have hg₀_ind : LinearIndependent ℂ g₀ := hU₀'_ext.2.comp Sum.inl Sum.inl_injective
  have hb'_ind : LinearIndependent ℂ (Fin.cases (fun _ : Fin inp'.sReps.length => (1 : ℂ)) g₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum := congrArg (fun f : Fin inp'.sReps.length → ℂ => ∑ s', f s') hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Finset.sum_const_zero] at hsum
    rw [Finset.sum_comm] at hsum
    have hterm : ∀ r : Fin ((D' - 1) + 1), (∑ s', c r * Fin.cases (fun _ => (1 : ℂ)) g₀ r s') =
        if r = 0 then c 0 * (inp'.sReps.length : ℂ) else 0 := fun r => by
      rw [← Finset.mul_sum]
      refine Fin.cases ?_ (fun k => ?_) r
      · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      · simp [hg₀_sum0 k]
    simp_rw [hterm] at hsum
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    have hc0 : c 0 = 0 := (mul_eq_zero.1 hsum).resolve_right hS'_ne
    have htail : ∑ k : Fin (D' - 1), c k.succ • g₀ k = 0 := by
      rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
      exact hc
    exact Fin.cases hc0 (Fintype.linearIndependent_iff.1 hg₀_ind (fun k => c k.succ) htail)
  exact ⟨g₀, hg₀_ker, hg₀_sum0, hg₀_ind, hb'_ind, Fin.cases h1_mem' hg₀_ker⟩

private lemma buildThm32RowExt_P' {inp' : Orth2fGeomInput} (hv' : ValidOrth2fGeomInput inp')
    {D' : ℕ} (hD'_eq : D' = (orthD0 inp'.m₀ inp'.q inp'.ε).toNat + (orthDS inp'.m₀ inp'.q inp'.ε).toNat)
    (hD'_pos : 1 ≤ D') (g₀ : Fin (D' - 1) → (Fin inp'.sReps.length → ℂ))
    (hg₀_ker : ∀ k, g₀ k ∈ LinearMap.ker (thm32PSMat inp').toLin')
    (hb'_ind : LinearIndependent ℂ (Fin.cases (fun _ : Fin inp'.sReps.length => (1 : ℂ)) g₀)) :
    ∃ (e'Idx : (Unit ⊕ Fin (D' - 1)) ≃ Fin D')
      (P'_row : Matrix (Unit ⊕ Fin (D' - 1)) (Unit ⊕ Fin (D' - 1)) ℂ),
      P'_row.det ≠ 0 ∧
      Matrix.of (fun r s' => Sum.elim (fun _ => (fun _ => (1 : ℂ))) g₀ r s') =
        P'_row * Matrix.of (fun r s' => mProjB1Mat D' inp'.sReps.length (buildB1Block inp') (e'Idx r) s') := by
  obtain ⟨hB1'_len, _, hB1'_ind, hB1'_span, _, _⟩ := hv'.b1_vs_srg_spec
  have h1_mem' : (fun _ : Fin inp'.sReps.length => (1 : ℂ)) ∈
      LinearMap.ker (thm32PSMat inp').toLin' := ones_mem_ker_PS inp'
  let eU1 : Unit ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => (),
      left_inv := fun _ => rfl, right_inv := fun i => Subsingleton.elim _ i }
  let e'Idx : (Unit ⊕ Fin (D' - 1)) ≃ Fin D' :=
    (Equiv.sumCongr eU1 (Equiv.refl (Fin (D' - 1)))).trans
      (finSumFinEquiv.trans (finCongr (by omega : 1 + (D' - 1) = D')))
  let B₁' := buildB1Block inp'
  let B₁'_reidx : Matrix (Unit ⊕ Fin (D' - 1)) (Fin inp'.sReps.length) ℂ :=
    fun r s' => mProjB1Mat D' inp'.sReps.length B₁' (e'Idx r) s'
  have hB1'_reidx_ind : LinearIndependent ℂ (fun r => B₁'_reidx r) := by
    let eB1' : (Unit ⊕ Fin (D' - 1)) ≃ Fin B₁'.length :=
      e'Idx.trans (finCongr (by rw [hB1'_len, hD'_eq]))
    have heq : (fun r => B₁'_reidx r) = (fun i : Fin B₁'.length => fun j : Fin inp'.sReps.length =>
        ((B₁'[i].getD j.1 0 : ℤ) : ℂ)) ∘ eB1' := by
      ext r s'
      change ((B₁'.getD (e'Idx r).1 []).getD s'.1 0 : ℂ) = _
      have hr : (e'Idx r).1 < B₁'.length := by rw [hB1'_len, ← hD'_eq]; exact (e'Idx r).2
      rw [List.getD_eq_getElem?_getD (l := B₁'), List.getElem?_eq_getElem hr, Option.getD_some]; rfl
    rw [heq]; exact hB1'_ind.comp _ eB1'.injective
  have hB1'_reidx_span : Submodule.span ℂ (Set.range (fun r => B₁'_reidx r)) =
      LinearMap.ker (thm32PSMat inp').toLin' := by
    have hrange : Set.range (fun r => B₁'_reidx r) =
        Set.range (fun i : Fin B₁'.length => fun j : Fin inp'.sReps.length =>
          ((B₁'[i].getD j.1 0 : ℤ) : ℂ)) := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨r, rfl⟩
        have hr : (e'Idx r).1 < B₁'.length := by rw [hB1'_len, ← hD'_eq]; exact (e'Idx r).2
        refine ⟨⟨(e'Idx r).1, hr⟩, ?_⟩
        ext s'; dsimp only [B₁'_reidx, mProjB1Mat]
        rw [List.getD_eq_getElem?_getD (l := B₁'), List.getElem?_eq_getElem hr, Option.getD_some]; rfl
      · rintro ⟨i, rfl⟩
        have hiD : i.1 < D' := by rw [hD'_eq, ← hB1'_len]; exact i.2
        refine ⟨e'Idx.symm ⟨i.1, hiD⟩, ?_⟩
        ext s'; change ((B₁'.getD (e'Idx (e'Idx.symm ⟨i.1, hiD⟩)).1 []).getD s'.1 0 : ℂ) = _
        rw [e'Idx.apply_symm_apply, List.getD_eq_getElem?_getD (l := B₁'),
          List.getElem?_eq_getElem i.2, Option.getD_some]; rfl
    rw [hrange]; exact hB1'_span
  let e1U : Fin ((D' - 1) + 1) ≃ Unit ⊕ Fin (D' - 1) :=
    { toFun := Fin.cases (Sum.inl ()) Sum.inr, invFun := Sum.elim (fun _ => 0) Fin.succ,
      left_inv := fun r => Fin.cases rfl (fun _ => rfl) r,
      right_inv := fun x => by rcases x with ⟨⟩ | k <;> rfl }
  have hSum_b'_ind : LinearIndependent ℂ (Sum.elim (fun _ : Unit => fun _ => (1 : ℂ)) g₀) := by
    have heq : Sum.elim (fun _ : Unit => fun _ => (1 : ℂ)) g₀ =
        Fin.cases (fun _ : Fin inp'.sReps.length => (1 : ℂ)) g₀ ∘ e1U.symm := by
      ext r s'; rcases r with ⟨⟩ | k <;> rfl
    rw [heq]; exact hb'_ind.comp _ e1U.symm.injective
  have hSum_b'_mem : ∀ r, Sum.elim (fun _ : Unit => fun _ => (1 : ℂ)) g₀ r ∈
      LinearMap.ker (thm32PSMat inp').toLin' := fun r => Sum.rec (fun _ => h1_mem') hg₀_ker r
  obtain ⟨P', hP'det, hP'eq⟩ := thm32_basis_change_unit hB1'_reidx_ind hB1'_reidx_span hSum_b'_ind hSum_b'_mem
  exact ⟨e'Idx, P', hP'det, hP'eq⟩

private lemma buildThm32RowExt_P {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    {D' D : ℕ} (hD_eq : D = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
    (hD'_pos : 1 ≤ D') (hD'_le : D' ≤ D)
    (bBot : Fin ((D' - 1) + 1) → (Fin inp.sReps.length → ℂ))
    (hbBot_mem : ∀ r, bBot r ∈ LinearMap.ker (thm32PSMat inp).toLin')
    (hbBot_ind : LinearIndependent ℂ bBot) :
    ∃ (bTop : Fin (D - D') → (Fin inp.sReps.length → ℂ))
      (eIdx : (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) ≃ Fin D)
      (P_row : Matrix (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) ℂ),
      (∀ i, bTop i ∈ LinearMap.ker (thm32PSMat inp).toLin') ∧
      LinearIndependent ℂ (Sum.elim bTop bBot) ∧
      P_row.det ≠ 0 ∧
      Matrix.of (Sum.elim bTop bBot) = P_row *
        Matrix.of (fun r s => mProjB1Mat D inp.sReps.length (buildB1Block inp) (eIdx r) s) := by
  obtain ⟨hB1_len, _, hB1_ind, hB1_span, _, _⟩ := hv.b1_vs_srg_spec
  have hker_eq : LinearMap.ker (thm32PSMat inp).toLin' =
      Submodule.span ℂ (Set.range fun i : Fin (buildB1Block inp).length =>
        fun j : Fin inp.sReps.length => (((buildB1Block inp)[i].getD j.1 0 : ℤ) : ℂ)) :=
    hB1_span.symm
  have hfinKer : Module.finrank ℂ (LinearMap.ker (thm32PSMat inp).toLin') =
      (D - D') + ((D' - 1) + 1) := by
    rw [hker_eq, finrank_span_eq_card hB1_ind, Fintype.card_fin, hB1_len, ← hD_eq]; omega
  have hExtRow := Classical.choose_spec
    (extend_indep_to_basis (U := LinearMap.ker (thm32PSMat inp).toLin') hfinKer hbBot_mem hbBot_ind)
  let bTop : Fin (D - D') → (Fin inp.sReps.length → ℂ) :=
    Classical.choose (extend_indep_to_basis (U := LinearMap.ker (thm32PSMat inp).toLin') hfinKer hbBot_mem hbBot_ind)
  let B₁ := buildB1Block inp
  let eIdx : (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) ≃ Fin D :=
    finSumFinEquiv.trans (finCongr (by omega : (D - D') + ((D' - 1) + 1) = D))
  let B₁_reidx : Matrix (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) (Fin inp.sReps.length) ℂ :=
    fun r s => mProjB1Mat D inp.sReps.length B₁ (eIdx r) s
  have hB1_reidx_ind : LinearIndependent ℂ (fun r => B₁_reidx r) := by
    let eB1 : (Fin (D - D') ⊕ Fin ((D' - 1) + 1)) ≃ Fin B₁.length :=
      eIdx.trans (finCongr (by rw [hB1_len, hD_eq]))
    have heq : (fun r => B₁_reidx r) = (fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
        ((B₁[i].getD j.1 0 : ℤ) : ℂ)) ∘ eB1 := by
      ext r s
      change ((B₁.getD (eIdx r).1 []).getD s.1 0 : ℂ) = _
      have hr : (eIdx r).1 < B₁.length := by rw [hB1_len, ← hD_eq]; exact (eIdx r).2
      rw [List.getD_eq_getElem?_getD (l := B₁), List.getElem?_eq_getElem hr, Option.getD_some]; rfl
    rw [heq]; exact hB1_ind.comp _ eB1.injective
  have hB1_reidx_span : Submodule.span ℂ (Set.range (fun r => B₁_reidx r)) =
      LinearMap.ker (thm32PSMat inp).toLin' := by
    have hrange : Set.range (fun r => B₁_reidx r) =
        Set.range (fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
          ((B₁[i].getD j.1 0 : ℤ) : ℂ)) := by
      ext v; simp only [Set.mem_range]; constructor
      · rintro ⟨r, rfl⟩
        have hr : (eIdx r).1 < B₁.length := by rw [hB1_len, ← hD_eq]; exact (eIdx r).2
        refine ⟨⟨(eIdx r).1, hr⟩, ?_⟩
        ext s; dsimp only [B₁_reidx, mProjB1Mat]
        rw [List.getD_eq_getElem?_getD (l := B₁), List.getElem?_eq_getElem hr, Option.getD_some]; rfl
      · rintro ⟨i, rfl⟩
        have hiD : i.1 < D := by rw [hD_eq, ← hB1_len]; exact i.2
        refine ⟨eIdx.symm ⟨i.1, hiD⟩, ?_⟩
        ext s; change ((B₁.getD (eIdx (eIdx.symm ⟨i.1, hiD⟩)).1 []).getD s.1 0 : ℂ) = _
        rw [eIdx.apply_symm_apply, List.getD_eq_getElem?_getD (l := B₁),
          List.getElem?_eq_getElem i.2, Option.getD_some]; rfl
    rw [hrange]; exact hB1_span
  obtain ⟨P_row, hPdet, hPeq⟩ := thm32_basis_change_sum hB1_reidx_ind hB1_reidx_span hExtRow.2
    (Sum.rec hExtRow.1 hbBot_mem)
  exact ⟨bTop, eIdx, P_row, hExtRow.1, hExtRow.2, hPdet, hPeq⟩

private lemma buildThm32RowExt_exists (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : 3 ≤ inp.m₀)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hv' : ValidOrth2fGeomInput d.inp')
    (hD'_le : (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat +
        (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat ≤
      (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) :
    Nonempty (Thm32RowExt inp hv hF hm3 d hv') := by
  let d₀' := (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  let dS' := (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat
  let D' := d₀' + dS'
  let D := (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat
  have hD'_pos : 1 ≤ D' := buildThm32RowExt_D'_pos hv'
  obtain ⟨g₀, hg₀_ker, hg₀_sum0, hg₀_ind, hb'_ind, hb'_mem⟩ := buildThm32RowExt_g0 hv'
  obtain ⟨e'Idx, P'_row, hP'_det, hP'_eq⟩ := buildThm32RowExt_P' hv' rfl hD'_pos g₀ hg₀_ker hb'_ind
  let bBot : Fin ((D' - 1) + 1) → (Fin inp.sReps.length → ℂ) :=
    Fin.cases (motive := fun _ => Fin inp.sReps.length → ℂ)
      (phi0VecGen hv hF d) (fun k => d.liftVS hm3 (g₀ k))
  have hbBot_mem : ∀ r, bBot r ∈ LinearMap.ker (thm32PSMat inp).toLin' :=
    Fin.cases (phi0VecGen_mem_ker_PS hv hF d hm3 hv')
      (fun k => liftVS_ker_PS_mem_ker_PS hv hF d hm3 hv' (hg₀_ker k) (hg₀_sum0 k))
  have hbBot_ind : LinearIndependent ℂ bBot := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_e1 := congrFun hc ⟨d.ie, d.hie⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_e1
    rw [Fin.sum_univ_succ] at hc_e1
    simp only [bBot, Fin.cases_zero, Fin.cases_succ, d.liftVS_e1, mul_zero,
      Finset.sum_const_zero, add_zero] at hc_e1
    have hc0 : c 0 = 0 := (mul_eq_zero.1 hc_e1).resolve_right (phi0VecGen_e1_ne_zero hv hF d hm3)
    have htail : ∑ k : Fin (D' - 1), c k.succ • d.liftVS hm3 (g₀ k) = 0 := by
      rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
      exact hc
    have hcomp_ind : LinearIndependent ℂ (fun k => d.liftVS hm3 (g₀ k)) := by
      have hcomp : (fun k => d.liftVS hm3 (g₀ k)) = d.liftVS_linear hm3 ∘ g₀ := rfl
      rw [hcomp]
      exact hg₀_ind.map' (d.liftVS_linear hm3) (LinearMap.ker_eq_bot.2 (d.liftVS_injective hm3))
    exact Fin.cases hc0 (Fintype.linearIndependent_iff.1 hcomp_ind (fun k => c k.succ) htail)
  obtain ⟨bTop, eIdx, P_row, hbTop_mem, hRow_ind, hP_det, hP_eq⟩ :=
    buildThm32RowExt_P hv rfl hD'_pos hD'_le bBot hbBot_mem hbBot_ind
  exact ⟨{
    d₀' := d₀'
    dS' := dS'
    D' := D'
    D := D
    hd₀'_eq := rfl
    hdS'_eq := rfl
    hD'_eq := rfl
    hD'_pos := hD'_pos
    hD_eq := rfl
    hD'_le := hD'_le
    g₀ := g₀
    hg₀_ker := hg₀_ker
    hg₀_sum0 := hg₀_sum0
    hb'_ind := hb'_ind
    hb'_mem := hb'_mem
    e'Idx := e'Idx
    P'_row := P'_row
    hP'_row_det := hP'_det
    hP'_row_eq := hP'_eq
    bBot := bBot
    hbBot_def := rfl
    bTop := bTop
    hbTop_mem := hbTop_mem
    hbBot_mem := hbBot_mem
    hRow_ind := hRow_ind
    eIdx := eIdx
    P_row := P_row
    hP_row_det := hP_det
    hP_row_eq := hP_eq }⟩

noncomputable def buildThm32RowExt (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : 3 ≤ inp.m₀)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (hv' : ValidOrth2fGeomInput d.inp')
    (hD'_le : (orthD0 d.inp'.m₀ d.inp'.q d.inp'.ε).toNat +
        (orthDS d.inp'.m₀ d.inp'.q d.inp'.ε).toNat ≤
      (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) :
    Thm32RowExt inp hv hF hm3 d hv' :=
  Classical.choice (buildThm32RowExt_exists inp hv hF hm3 d hv' hD'_le)

end EmbedAndRowExt

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
