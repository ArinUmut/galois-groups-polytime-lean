import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomHyp

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: `V_S` & `W_θ` Subspace Lifts
(`OuterShared.Orth2fKSN.GeomHypLift`)

Establishes the subspace characterization `vSubspace` of `V_S = range PS = ker B₁` and the
injective embeddings `liftVS : vSubspace inp' →ₗ vSubspace inp` and
`liftWTheta : range E_θ' →ₗ range E_θ` whose images lie in `ker M_proj(1_{S_out})`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section VSAndLifts

private theorem orthSCard_pos' {m₀ q : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hm : 2 ≤ m₀) (hq : 2 ≤ q) : 0 < orthSCard m₀ q ε := by
  have hmul := orthSCard_mul_sub_one m₀ q ε hε (by omega) hq
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hp1 : (0 : ℤ) < (q : ℤ) ^ m₀ - ε := by
    have : (4 : ℤ) ≤ (q : ℤ) ^ m₀ := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
        _ ≤ (q : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq2 2
        _ ≤ (q : ℤ) ^ m₀ := pow_le_pow_right₀ (by omega) hm
    rcases hε with rfl | rfl <;> omega
  have hp2 : (0 : ℤ) < (q : ℤ) ^ (m₀ - 1) + ε := by
    have : (2 : ℤ) ≤ (q : ℤ) ^ (m₀ - 1) := by
      calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
        _ ≤ (q : ℤ) ^ 1 := pow_le_pow_left₀ (by norm_num) hq2 1
        _ ≤ (q : ℤ) ^ (m₀ - 1) := pow_le_pow_right₀ (by omega) (by omega)
    rcases hε with rfl | rfl <;> omega
  have hprod : 0 < (q : ℤ) * orthSCard m₀ q ε - orthSCard m₀ q ε := by
    have h1 := mul_pos hp1 hp2
    rw [← hmul] at h1
    linarith
  nlinarith

def rSC (inp : Orth2fGeomInput) : ℂ :=
  ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)

def s2C (inp : Orth2fGeomInput) : ℂ :=
  ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)

def vSubspace (inp : Orth2fGeomInput) : Submodule ℂ (Fin inp.sReps.length → ℂ) where
  carrier := {z | allOnesMat inp.sReps.length ℂ *ᵥ z = 0 ∧ adjSMat inp *ᵥ z = rSC inp • z}
  add_mem' := fun hx hy =>
    ⟨by rw [Matrix.mulVec_add, hx.1, hy.1, add_zero],
     by rw [Matrix.mulVec_add, hx.2, hy.2, smul_add]⟩
  zero_mem' := ⟨Matrix.mulVec_zero _, by rw [Matrix.mulVec_zero, smul_zero]⟩
  smul_mem' := fun c _ hx =>
    ⟨by rw [Matrix.mulVec_smul, hx.1, smul_zero],
     by rw [Matrix.mulVec_smul, hx.2, smul_comm]⟩

theorem mem_vSubspace_iff (inp : Orth2fGeomInput) (z : Fin inp.sReps.length → ℂ) :
    z ∈ vSubspace inp ↔ allOnesMat inp.sReps.length ℂ *ᵥ z = 0 ∧ adjSMat inp *ᵥ z = rSC inp • z :=
  Iff.rfl

theorem vSubspace_sum_eq_zero {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    {z : Fin inp.sReps.length → ℂ} (hz : z ∈ vSubspace inp) :
    ∑ s : Fin inp.sReps.length, z s = 0 := by
  have hS_pos : 0 < inp.sReps.length := by
    have hS := hv.sReps_length_eq
    have hpos := orthSCard_pos' hv.hε hv.hm_ge2 hv.hq_ge2
    omega
  have h0 := congrFun hz.1 ⟨0, hS_pos⟩
  simpa [allOnesMat, Matrix.mulVec, dotProduct] using h0

theorem mem_range_PS_iff_mem_vSubspace {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp) :
    let A := adjSMat inp
    let J := allOnesMat inp.sReps.length ℂ
    let PS : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
      (((rSC inp - s2C inp) * (inp.sReps.length : ℂ))⁻¹) •
        ((A - s2C inp • 1) * ((inp.sReps.length : ℂ) • 1 - J))
    LinearMap.range PS.toLin' = vSubspace inp := by
  intro A J PS
  obtain ⟨_, _, hreg, hsrg⟩ := hv.adjS_srg
  have hS_pos : 0 < inp.sReps.length := by
    have hS := hv.toValidOrth2fQuad.sReps_length_eq
    have hpos := orthSCard_pos' hv.hε hv.hm_ge2 hv.hq_ge2
    omega
  have hS_ne : (inp.sReps.length : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS_pos.ne'
  have hrs_ne : rSC inp - s2C inp ≠ 0 := by
    dsimp only [rSC, s2C]
    have hrsZ : (inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1) -
        (-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1) ≠ 0 := by
      have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
      have hpow_pos : (0 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 2) := pow_pos (by omega) _
      have hpow_eq : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
        rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
      rw [hpow_eq]
      rcases hv.hε with h | h <;> rw [h] <;> nlinarith
    exact_mod_cast hrsZ
  have hJJ : J * J = (inp.sReps.length : ℂ) • J := by
    ext i j; simp [J, allOnesMat, Matrix.mul_apply]
  have hJ_sub : J * ((inp.sReps.length : ℂ) • 1 - J) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hJJ, sub_self]
  have hJA : J * A = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J := by
    have hsymm : Aᵀ = A := hv.adjS_srg.1
    have hJsymm : Jᵀ = J := by ext i j; simp [J, allOnesMat]
    calc J * A = Jᵀ * Aᵀ := by rw [hsymm, hJsymm]
      _ = (A * J)ᵀ := (Matrix.transpose_mul A J).symm
      _ = (((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J)ᵀ := by rw [hreg]
      _ = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J := by
          rw [Matrix.transpose_smul, hJsymm]
  have hJ_PS : J * PS = 0 := by
    dsimp only [PS]
    have hJ_mul_As : J * (A - s2C inp • 1) =
        (((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) - s2C inp) • J := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hJA, sub_smul]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hJ_mul_As, Matrix.smul_mul, hJ_sub, smul_zero, smul_zero]
  have hAr_PS : (A - rSC inp • 1) * PS = 0 := by
    dsimp only [PS]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc]
    have hsrg' : (A - rSC inp • 1) * (A - s2C inp • 1) =
        (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) • J := hsrg
    rw [hsrg', Matrix.smul_mul, hJ_sub, smul_zero, smul_zero]
  ext z
  simp only [LinearMap.mem_range, Matrix.toLin'_apply, mem_vSubspace_iff]
  have hsmul_mulVec : ∀ {c : ℂ} {M : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ}
      {v : Fin inp.sReps.length → ℂ}, (c • M) *ᵥ v = c • (M *ᵥ v) := fun {c M v} => by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_mulVec, hJ_PS, Matrix.zero_mulVec]
    · have h0 : (A - rSC inp • 1) *ᵥ (PS *ᵥ w) = 0 := by
        rw [Matrix.mulVec_mulVec, hAr_PS, Matrix.zero_mulVec]
      have h1smul : (rSC inp • (1 : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ)) *ᵥ
          (PS *ᵥ w) = rSC inp • (PS *ᵥ w) := by
        ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      rw [Matrix.sub_mulVec, h1smul, sub_eq_zero] at h0
      exact h0
  · rintro ⟨hJz, hAz⟩
    refine ⟨z, ?_⟩
    dsimp only [PS]
    have hNJ : ((inp.sReps.length : ℂ) • 1 - J) *ᵥ z = (inp.sReps.length : ℂ) • z := by
      rw [Matrix.sub_mulVec, hsmul_mulVec, Matrix.one_mulVec, hJz, sub_zero]
    have hAS : (A - s2C inp • 1) *ᵥ ((inp.sReps.length : ℂ) • z) =
        ((inp.sReps.length : ℂ) * (rSC inp - s2C inp)) • z := by
      rw [Matrix.mulVec_smul, Matrix.sub_mulVec, hsmul_mulVec, Matrix.one_mulVec, hAz, ← sub_smul,
        smul_smul]
    rw [hsmul_mulVec, ← Matrix.mulVec_mulVec, hNJ, hAS, smul_smul,
      show (((rSC inp - s2C inp) * (inp.sReps.length : ℂ))⁻¹ *
        ((inp.sReps.length : ℂ) * (rSC inp - s2C inp))) = 1 by
      field_simp [hS_ne, hrs_ne], one_smul]

theorem ker_buildB1Mat_eq_vSubspace {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp) :
    let B₁ := buildB1Block inp
    LinearMap.ker (mProjB1Mat B₁.length inp.sReps.length B₁).toLin' = vSubspace inp := by
  intro B₁
  have hspec := hv.b1_vs_srg_spec
  set PS : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
    (((rSC inp - s2C inp) * (inp.sReps.length : ℂ))⁻¹) •
      ((adjSMat inp - s2C inp • 1) * ((inp.sReps.length : ℂ) • 1 - allOnesMat inp.sReps.length ℂ))
  have hPS_symm : PSᵀ = PS := by
    obtain ⟨hSymm, _, hreg, _⟩ := hv.adjS_srg
    have hJsymm : (allOnesMat inp.sReps.length ℂ)ᵀ = allOnesMat inp.sReps.length ℂ := by
      ext i j; simp [allOnesMat]
    have hJA : allOnesMat inp.sReps.length ℂ * adjSMat inp = adjSMat inp * allOnesMat inp.sReps.length ℂ := by
      calc allOnesMat inp.sReps.length ℂ * adjSMat inp
          = (allOnesMat inp.sReps.length ℂ)ᵀ * (adjSMat inp)ᵀ := by rw [hJsymm, hSymm]
        _ = (adjSMat inp * allOnesMat inp.sReps.length ℂ)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) •
              allOnesMat inp.sReps.length ℂ)ᵀ := by rw [hreg]
        _ = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) •
              allOnesMat inp.sReps.length ℂ := by rw [Matrix.transpose_smul, hJsymm]
        _ = adjSMat inp * allOnesMat inp.sReps.length ℂ := hreg.symm
    dsimp only [PS]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, hSymm, hJsymm]
    congr 1
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hJA, smul_sub, smul_smul, mul_comm (s2C inp) (inp.sReps.length : ℂ)]
    abel
  have hPS_range : LinearMap.range PS.toLin' = vSubspace inp := mem_range_PS_iff_mem_vSubspace hv
  have hB1_span : Submodule.span ℂ (Set.range fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
      ((B₁[i].getD j.1 0 : ℤ) : ℂ)) = LinearMap.ker PS.toLin' := hspec.2.2.2.1
  have hB1_indep : LinearIndependent ℂ (fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
      ((B₁[i].getD j.1 0 : ℤ) : ℂ)) := hspec.2.2.1
  have hrange_sub_ker : vSubspace inp ≤ LinearMap.ker (mProjB1Mat B₁.length inp.sReps.length B₁).toLin' := by
    rw [← hPS_range]
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    ext i
    simp only [Matrix.mulVec, dotProduct, mProjB1Mat, Pi.zero_apply]
    have hrow : (fun j : Fin inp.sReps.length => ((B₁.getD i.1 []).getD j.1 0 : ℂ)) ∈
        LinearMap.ker PS.toLin' := by
      rw [← hB1_span]
      refine Submodule.subset_span ⟨i, funext fun j => ?_⟩
      simp
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hrow
    have hdot : (∑ j : Fin inp.sReps.length, ((B₁.getD i.1 []).getD j.1 0 : ℂ) * (PS *ᵥ w) j) =
        ∑ k : Fin inp.sReps.length, (PSᵀ *ᵥ (fun j => ((B₁.getD i.1 []).getD j.1 0 : ℂ))) k * w k := by
      simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    change ∑ j : Fin inp.sReps.length, ((B₁.getD i.1 []).getD j.1 0 : ℂ) * (PS *ᵥ w) j = 0
    rw [hdot, hPS_symm, hrow]
    simp
  have hdim_kerB1 : Module.finrank ℂ
      (LinearMap.ker (mProjB1Mat B₁.length inp.sReps.length B₁ :
        Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ).toLin') =
      inp.sReps.length - B₁.length := by
    have hrank_null := LinearMap.finrank_range_add_finrank_ker
      (mProjB1Mat B₁.length inp.sReps.length B₁ :
        Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ).toLin'
    have hfin : Module.finrank ℂ (Fin inp.sReps.length → ℂ) = inp.sReps.length := by simp
    have hrange_dim : Module.finrank ℂ (LinearMap.range (mProjB1Mat B₁.length inp.sReps.length B₁ :
        Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ).toLin') =
        B₁.length := by
      have hlin_rows : LinearIndependent ℂ (fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
          (mProjB1Mat B₁.length inp.sReps.length B₁ :
            Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ) i j) := by
        convert hB1_indep using 2 with i j
        simp [mProjB1Mat, List.getD_eq_getElem _ _ i.2]
      have hM_inj : Function.Injective (mProjB1Mat B₁.length inp.sReps.length B₁ :
          Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ)ᵀ.toLin' := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv_ker
        rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv_ker
        have hsum0 : ∑ i : Fin B₁.length, v i • (fun j : Fin inp.sReps.length =>
            (mProjB1Mat B₁.length inp.sReps.length B₁ :
              Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ) i j) = 0 := by
          ext j
          have hj := congrFun hv_ker j
          simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
        have hv0 := Fintype.linearIndependent_iff.1 hlin_rows v hsum0
        ext i; exact hv0 i
      have hdim_tr : Module.finrank ℂ (LinearMap.range (mProjB1Mat B₁.length inp.sReps.length B₁ :
          Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ)ᵀ.toLin') =
          B₁.length := by
        rw [LinearMap.finrank_range_of_inj hM_inj, Module.finrank_fin_fun]
      have hrank_toLin' : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ),
          M.rank = Module.finrank ℂ (LinearMap.range M.toLin') := fun {m n} M => by
        rw [Matrix.rank_eq_finrank_range_toLin M (Pi.basisFun ℂ (Fin m)) (Pi.basisFun ℂ (Fin n)),
          Matrix.toLin_eq_toLin']
      have hrank_eq : (mProjB1Mat B₁.length inp.sReps.length B₁ :
          Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ).rank =
          (mProjB1Mat B₁.length inp.sReps.length B₁ :
            Matrix (Fin B₁.length) (Fin inp.sReps.length) ℂ)ᵀ.rank := (Matrix.rank_transpose _).symm
      rw [hrank_toLin', hrank_toLin'] at hrank_eq
      rw [hrank_eq, hdim_tr]
    omega
  have hdim_vSub : Module.finrank ℂ (vSubspace inp) = inp.sReps.length - B₁.length := by
    rw [← hPS_range]
    have hPS_rn := LinearMap.finrank_range_add_finrank_ker PS.toLin'
    have hfin : Module.finrank ℂ (Fin inp.sReps.length → ℂ) = inp.sReps.length := by simp
    have hker_dim : Module.finrank ℂ (LinearMap.ker PS.toLin') = B₁.length := by
      rw [← hB1_span, finrank_span_eq_card hB1_indep, Fintype.card_fin]
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hrange_sub_ker (by rw [hdim_vSub, hdim_kerB1])).symm

theorem vSubspace_o4m_eq_bot {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (hm2 : inp.m₀ = 2) (hε : inp.ε = -1) :
    vSubspace inp = ⊥ := by
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  have hQ0_V := valid_Q0_card hv rfl
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  have hadj0 : adjSMat inp = 0 := by
    ext s t
    rw [adjSMat, Matrix.of_apply, buildAdjSInt_entry, Matrix.zero_apply]
    by_cases hst : s ≠ t ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[s] inp.sReps[t] = inp.ops.zero
    · exfalso
      have hBst : qs.B (sVecAt inp s) (sVecAt inp t) = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv.hops rfl _ _).2 hst.2
      have hs_nz := sVecAt_ne_zero hv rfl s
      have hnot0 : ¬ ∀ v, qs.B (sVecAt inp s) v = 0 := fun h => hs_nz (by
        have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops rfl
        have h0 := hv.hB_nondeg (sVecAt inp s) fun v => congrArg F2qCarrier.val ((h v).trans hz)
        funext k; rw [congrFun h0 k, ← hz]; rfl)
      push Not at hnot0
      obtain ⟨u, huB⟩ := hnot0
      let f0 := (qs.B (sVecAt inp s) u)⁻¹ • u
      have hBf0 : qs.B (sVecAt inp s) f0 = 1 := by
        rw [qs.B_smul_right, inv_mul_cancel₀ huB]
      let f1 := f0 + qs.Q f0 • sVecAt inp s
      have hsQ : qs.Q (sVecAt inp s) = 0 := sVecAt_Q hv rfl s
      have hf1Q : qs.Q f1 = 0 := by
        have hQsmul : qs.Q (qs.Q f0 • sVecAt inp s) = 0 := by rw [qs.Q_smul, hsQ, mul_zero]
        have hBsmul : qs.B f0 (qs.Q f0 • sVecAt inp s) = qs.Q f0 := by
          rw [qs.B_smul_right, qs.B_symm f0, hBf0, mul_one]
        dsimp only [f1]
        rw [qs.polar, hQsmul, add_zero, hBsmul, CharTwo.add_self_eq_zero]
      have hf1B : qs.B (sVecAt inp s) f1 = 1 := by
        dsimp only [f1]
        calc qs.B (sVecAt inp s) (f0 + qs.Q f0 • sVecAt inp s)
            = qs.B (sVecAt inp s) f0 + qs.B (sVecAt inp s) (qs.Q f0 • sVecAt inp s) := qs.B_add_right _ _ _
          _ = 1 + qs.Q f0 * qs.B (sVecAt inp s) (sVecAt inp s) := by rw [hBf0, qs.B_smul_right]
          _ = 1 := by rw [qs.B_self, mul_zero, add_zero]
      let V' := perpSubmodule qs (sVecAt inp s) f1
      let t' := sVecAt inp t + qs.B (sVecAt inp t) f1 • sVecAt inp s
      have ht'_mem : t' ∈ V' := by
        refine ⟨?_, ?_⟩
        · dsimp only [t']
          calc qs.B (sVecAt inp s) (sVecAt inp t + qs.B (sVecAt inp t) f1 • sVecAt inp s)
              = qs.B (sVecAt inp s) (sVecAt inp t) +
                  qs.B (sVecAt inp t) f1 * qs.B (sVecAt inp s) (sVecAt inp s) := by
                rw [qs.B_add_right, qs.B_smul_right]
            _ = 0 := by rw [hBst, qs.B_self, mul_zero, add_zero]
        · dsimp only [t']
          rw [qs.B_symm f1]
          calc qs.B (sVecAt inp t + qs.B (sVecAt inp t) f1 • sVecAt inp s) f1
              = qs.B (sVecAt inp t) f1 + qs.B (sVecAt inp t) f1 * qs.B (sVecAt inp s) f1 := by
                rw [qs.B_add_left, qs.B_smul_left]
            _ = qs.B (sVecAt inp t) f1 + qs.B (sVecAt inp t) f1 := by rw [hf1B, mul_one]
            _ = 0 := CharTwo.add_self_eq_zero _
      have ht'_Q : qs.Q t' = 0 := by
        dsimp only [t']
        calc qs.Q (sVecAt inp t + qs.B (sVecAt inp t) f1 • sVecAt inp s)
            = qs.Q (sVecAt inp t) + qs.Q (qs.B (sVecAt inp t) f1 • sVecAt inp s) +
                qs.B (sVecAt inp t) (qs.B (sVecAt inp t) f1 • sVecAt inp s) := qs.polar _ _
          _ = 0 := by
              rw [sVecAt_Q hv rfl t, qs.Q_smul, hsQ, mul_zero, zero_add, zero_add,
                qs.B_smul_right, qs.B_symm (sVecAt inp t) (sVecAt inp s), hBst, mul_zero]
      have ht'_nz : t' ≠ 0 := fun h0 => hst.1 (by
        have hsum : sVecAt inp t = qs.B (sVecAt inp t) f1 • sVecAt inp s := by
          calc sVecAt inp t = t' + qs.B (sVecAt inp t) f1 • sVecAt inp s := by
                ext k
                dsimp only [t', Pi.add_apply]
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = 0 + qs.B (sVecAt inp t) f1 • sVecAt inp s := by rw [h0]
            _ = _ := zero_add _
        have hc0 : qs.B (sVecAt inp t) f1 ≠ 0 := fun hc => sVecAt_ne_zero hv rfl t (by
          rw [hsum, hc, zero_smul])
        exact (sVecAt_prop_inj hv rfl hc0 hsum).symm)
      have hcard := hyperbolicPerp_Q0_card_exact qs (by omega) hdimV hv.hε hQ0_V
        (sVecAt inp s) f1 hsQ hf1Q hf1B
      have h0_card : Nat.card {v' : V' // v' ≠ 0 ∧ qs.Q v'.1 = 0} = 0 := by
        have h2 := hcard.2.2
        have hm2_sub : inp.m₀ - 1 = 1 := by omega
        have h_orth1 : orthSCard 1 inp.q (-1) = 0 := by
          have hmul := orthSCard_mul_sub_one 1 inp.q (-1) (Or.inr rfl) (by omega) hv.hq_ge2
          have hq_sub_ne : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
          have h0 : orthSCard 1 inp.q (-1) * ((inp.q : ℤ) - 1) = 0 := by
            rw [hmul]; simp
          exact (mul_eq_zero.1 h0).resolve_right hq_sub_ne
        have h2_int : (Nat.card {v' : V' // v' ≠ 0 ∧ qs.Q v'.1 = 0} : ℤ) = 0 := by
          change (Nat.card {v' : V' // v' ≠ 0 ∧ qs.Q v'.1 = 0} : ℤ) =
            ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) * orthSCard (inp.m₀ - 1) (Fintype.card (F2qCarrier inp.ops)) inp.ε at h2
          rw [f2qCarrier_card, hm2_sub, hε, h_orth1, mul_zero] at h2
          exact h2
        exact Nat.cast_injective (R := ℤ) h2_int
      let _instFV' : Fintype V' := Fintype.ofFinite V'
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff] at h0_card
      exact h0_card.false ⟨⟨t', ht'_mem⟩, fun h => ht'_nz (congrArg Subtype.val h), ht'_Q⟩
    · rw [if_neg hst, Int.cast_zero]
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hr_ne : rSC inp ≠ 0 := by
    dsimp only [rSC]
    rw [hm2, hε]
    have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
    have hne : (-1 : ℤ) * (inp.q : ℤ) ^ (2 - 1) - 1 ≠ 0 := by
      simp only [Nat.reduceSub, pow_one]; omega
    exact_mod_cast hne
  have hmul := hz.2
  rw [hadj0, Matrix.zero_mulVec] at hmul
  exact (smul_eq_zero.1 hmul.symm).resolve_left hr_ne

namespace HypSplitData

variable {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
variable [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
variable [CharP (F2qCarrier inp.ops) 2]

/-- Lift `z' : Fin S' → ℂ` to `Fin S → ℂ` (constant `z' s'` on each cone ray `c • e₁ + s'`,
`0` on `e₁` and `S_out`). -/
noncomputable def liftVS (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (z' : Fin d.inp'.sReps.length → ℂ) : Fin inp.sReps.length → ℂ :=
  fun s => match d.sHypEquiv hm3 s with
    | .inl (.inl ()) => 0
    | .inl (.inr (_, s')) => z' s'
    | .inr _ => 0

theorem liftVS_e1 (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (z' : Fin d.inp'.sReps.length → ℂ) :
    d.liftVS hm3 z' ⟨d.ie, d.hie⟩ = 0 := by
  dsimp only [liftVS]; rw [← d.sHypEquiv_e1 hm3, Equiv.apply_symm_apply]

theorem liftVS_cone (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (z' : Fin d.inp'.sReps.length → ℂ) (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    d.liftVS hm3 z' (d.sConePoint hm3 c s') = z' s' := by
  dsimp only [liftVS]; rw [← d.sHypEquiv_cone hm3 c s', Equiv.apply_symm_apply]

theorem liftVS_out (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (z' : Fin d.inp'.sReps.length → ℂ) (x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.liftVS hm3 z' (d.sOutPoint x) = 0 := by
  dsimp only [liftVS]; rw [← d.sHypEquiv_out hm3 x, Equiv.apply_symm_apply]

theorem liftVS_injective (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    Function.Injective (d.liftVS hm3) := by
  intro z₁ z₂ h
  ext s'
  have hc := congrFun h (d.sConePoint hm3 0 s')
  rwa [d.liftVS_cone, d.liftVS_cone] at hc

noncomputable def liftVS_linear (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    (Fin d.inp'.sReps.length → ℂ) →ₗ[ℂ] (Fin inp.sReps.length → ℂ) where
  toFun := d.liftVS hm3
  map_add' z₁ z₂ := by
    ext s
    obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
    rcases p with (⟨⟩ | ⟨c, s'⟩) | x
    · simp [d.sHypEquiv_e1, d.liftVS_e1]
    · simp [d.sHypEquiv_cone, d.liftVS_cone]
    · simp [d.sHypEquiv_out, d.liftVS_out]
  map_smul' r z := by
    ext s
    obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
    rcases p with (⟨⟩ | ⟨c, s'⟩) | x
    · simp [d.sHypEquiv_e1, d.liftVS_e1]
    · simp [d.sHypEquiv_cone, d.liftVS_cone]
    · simp [d.sHypEquiv_out, d.liftVS_out]

theorem liftVS_mem_vSubspace (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {z' : Fin d.inp'.sReps.length → ℂ}
    (hz' : z' ∈ vSubspace d.inp') :
    d.liftVS hm3 z' ∈ vSubspace inp := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  have hsum_z' : ∑ s' : Fin d.inp'.sReps.length, z' s' = 0 := vSubspace_sum_eq_zero hv' hz'
  have hJ : allOnesMat inp.sReps.length ℂ *ᵥ d.liftVS hm3 z' = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, allOnesMat, Matrix.of_apply, one_mul, Pi.zero_apply]
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl]
    simp only [Fintype.sum_sum_type, d.sHypEquiv_e1, d.sHypEquiv_cone, d.sHypEquiv_out,
      d.liftVS_e1, d.liftVS_cone, d.liftVS_out, Finset.sum_const_zero, zero_add, add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ => hsum_z', Finset.sum_const_zero]
  refine ⟨hJ, ?_⟩
  ext s
  have hAs_split : ∀ s₀ : Fin inp.sReps.length,
      (adjSMat inp *ᵥ d.liftVS hm3 z') s₀ =
        ∑ c : F2qCarrier inp.ops, ∑ s' : Fin d.inp'.sReps.length,
          (if s₀ ≠ d.sConePoint hm3 c s' ∧
              d.qs.B (sVecAt inp s₀) (sVecAt inp (d.sConePoint hm3 c s')) = 0
            then (1 : ℂ) else 0) * z' s' := fun s₀ => by
    have hAs0 : (adjSMat inp *ᵥ d.liftVS hm3 z') s₀ =
        ∑ t : Fin inp.sReps.length,
          (if s₀ ≠ t ∧ d.qs.B (sVecAt inp s₀) (sVecAt inp t) = 0 then (1 : ℂ) else 0) *
            d.liftVS hm3 z' t := by
      simp only [Matrix.mulVec, dotProduct, adjSMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [buildAdjSInt_entry]
      have hiff : evalPolarF2q inp.ops inp.qMat inp.sReps[s₀] inp.sReps[t] = inp.ops.zero ↔
          d.qs.B (sVecAt inp s₀) (sVecAt inp t) = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv.hops hF inp.sReps[s₀] inp.sReps[t]).symm
      split_ifs with h1 h2 h2
      · exact rfl
      · exact absurd (hiff.1 h1.2) (fun hb => h2 ⟨h1.1, hb⟩)
      · exact absurd (hiff.2 h2.2) (fun hb => h1 ⟨h2.1, hb⟩)
      · rfl
    rw [hAs0, ← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h0_e1 : (∑ u : Unit,
        (if s₀ ≠ (d.sHypEquiv hm3).symm (.inl (.inl u)) ∧
            d.qs.B (sVecAt inp s₀) (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inl u)))) = 0
          then (1 : ℂ) else 0) *
          d.liftVS hm3 z' ((d.sHypEquiv hm3).symm (.inl (.inl u)))) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      cases u
      rw [d.sHypEquiv_e1, d.liftVS_e1, mul_zero]
    have h0_out : (∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        (if s₀ ≠ (d.sHypEquiv hm3).symm (.inr x) ∧
            d.qs.B (sVecAt inp s₀) (sVecAt inp ((d.sHypEquiv hm3).symm (.inr x))) = 0
          then (1 : ℂ) else 0) *
          d.liftVS hm3 z' ((d.sHypEquiv hm3).symm (.inr x))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [d.sHypEquiv_out, d.liftVS_out, mul_zero]
    rw [h0_e1, h0_out, zero_add, add_zero]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s' _ => ?_
    have hsc := d.sHypEquiv_cone hm3 c s'
    exact congrArg₂ (· * ·) (if_congr (by rw [hsc]) rfl rfl) (by rw [hsc, d.liftVS_cone])
  obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
  rcases p with (u | ⟨c₀, s₀'⟩) | x
  · cases u
    rw [d.sHypEquiv_e1, hAs_split, Pi.smul_apply, d.liftVS_e1, smul_zero]
    have hterm : ∀ c s',
        (if (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ d.sConePoint hm3 c s' ∧
            d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp (d.sConePoint hm3 c s')) = 0
          then (1 : ℂ) else 0) * z' s' = z' s' := fun c s' => by
      have hne : (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ d.sConePoint hm3 c s' :=
        Ne.symm (d.sConePoint_ne_e1 hm3 c s')
      have hB0 : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp (d.sConePoint hm3 c s')) = 0 :=
        not_not.1 (d.sConePoint_not_sOutPred hm3 c s')
      rw [if_pos ⟨hne, hB0⟩, one_mul]
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s' _ => hterm c s']
    simp_rw [hsum_z', Finset.sum_const_zero]
  · rw [d.sHypEquiv_cone, hAs_split, Pi.smul_apply, d.liftVS_cone, smul_eq_mul]
    rcases d.sConePoint_prop hm3 c₀ s₀' with ⟨lam₀, hlam₀, hsc₀⟩
    have hcone_B : ∀ c s',
        d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp (d.sConePoint hm3 c s')) = 0 ↔
          d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 := fun c s' => by
      rcases d.sConePoint_prop hm3 c s' with ⟨lam, hlam, hsc⟩
      rw [hsc₀, hsc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_zero, mul_zero,
        add_zero, zero_add]
      constructor
      · intro h; exact ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hlam₀)).resolve_left hlam)
      · intro h; rw [h, mul_zero, mul_zero]
    have hsplit_c : ∀ s', (∑ c : F2qCarrier inp.ops,
        (if d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s' ∧
            d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp (d.sConePoint hm3 c s')) = 0
          then (1 : ℂ) else 0) * z' s') =
        if s' = s₀' then ((inp.q : ℂ) - 1) * z' s₀'
        else (inp.q : ℂ) *
          (if s₀' ≠ s' ∧ d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) *
            z' s' := fun s' => by
      by_cases hs' : s' = s₀'
      · subst hs'
        have hBself : d.qs'.B (d.sVecAt' s') (d.sVecAt' s') = 0 := d.qs'.B_self _
        have hterm : ∀ c : F2qCarrier inp.ops,
            (if d.sConePoint hm3 c₀ s' ≠ d.sConePoint hm3 c s' ∧
                d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s')) (sVecAt inp (d.sConePoint hm3 c s')) = 0
              then (1 : ℂ) else 0) * z' s' =
              if c = c₀ then 0 else z' s' := fun c => by
          by_cases hc : c = c₀
          · subst hc
            rw [if_neg (fun h => h.1 rfl), zero_mul, if_pos rfl]
          · have hne : d.sConePoint hm3 c₀ s' ≠ d.sConePoint hm3 c s' := fun h =>
              hc (d.sConePoint_inj hm3 h).1.symm
            rw [if_pos (⟨hne, (hcone_B c s').2 hBself⟩ :
                d.sConePoint hm3 c₀ s' ≠ d.sConePoint hm3 c s' ∧
                  d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s')) (sVecAt inp (d.sConePoint hm3 c s')) = 0),
              one_mul, if_neg hc]
        simp_rw [hterm]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), if_pos rfl, zero_add]
        have herase_c : (∑ c ∈ Finset.univ.erase c₀, if c = c₀ then (0 : ℂ) else z' s') =
            ∑ c ∈ Finset.univ.erase c₀, z' s' :=
          Finset.sum_congr rfl fun c hc => if_neg (Finset.ne_of_mem_erase hc)
        rw [herase_c, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀),
          Finset.card_univ, f2qCarrier_card, nsmul_eq_mul,
          Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
        simp
      · have hne : ∀ c : F2qCarrier inp.ops, d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s' :=
          fun c h => hs' (d.sConePoint_inj hm3 h).2.symm
        by_cases hB : d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0
        · have hterm : ∀ c : F2qCarrier inp.ops,
              (if d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s' ∧
                  d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp (d.sConePoint hm3 c s')) = 0
                then (1 : ℂ) else 0) * z' s' = z' s' := fun c => by
            rw [if_pos (⟨hne c, (hcone_B c s').2 hB⟩ :
                d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s' ∧
                  d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp (d.sConePoint hm3 c s')) = 0),
              one_mul]
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, f2qCarrier_card, nsmul_eq_mul,
            if_neg hs', if_pos (⟨Ne.symm hs', hB⟩ : s₀' ≠ s' ∧ d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0)]
          ring
        · have hterm : ∀ c : F2qCarrier inp.ops,
              (if d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s' ∧
                  d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp (d.sConePoint hm3 c s')) = 0
                then (1 : ℂ) else 0) * z' s' = 0 := fun c => by
            rw [if_neg (fun h => hB ((hcone_B c s').1 h.2)), zero_mul]
          simp_rw [hterm, Finset.sum_const_zero, if_neg hs',
            if_neg (fun h : s₀' ≠ s' ∧ d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 => hB h.2)]
          ring
    rw [Finset.sum_comm]
    simp_rw [hsplit_c]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀'), if_pos rfl]
    have herase : (∑ s' ∈ Finset.univ.erase s₀',
        if s' = s₀' then ((inp.q : ℂ) - 1) * z' s₀'
        else (inp.q : ℂ) *
          (if s₀' ≠ s' ∧ d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) *
            z' s') =
        (inp.q : ℂ) * ∑ s' ∈ Finset.univ.erase s₀',
          (if s₀' ≠ s' ∧ d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) *
            z' s' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' hs' => ?_
      rw [if_neg (Finset.ne_of_mem_erase hs'), mul_assoc]
    rw [herase]
    have hAs' := congrFun hz'.2 s₀'
    have hAs'_sum : (adjSMat d.inp' *ᵥ z') s₀' =
        ∑ s' ∈ Finset.univ.erase s₀',
          (if s₀' ≠ s' ∧ d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) *
            z' s' := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀')]
      simp only [adjSMat, Matrix.of_apply, buildAdjSInt_entry,
        ne_eq, not_true_eq_false, false_and, ite_false, Int.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun s' _ => ?_
      have hiff : evalPolarF2q d.inp'.ops d.inp'.qMat d.inp'.sReps[s₀'] d.inp'.sReps[s'] = d.inp'.ops.zero ↔
          d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv'.hops hF _ _).symm
      split_ifs with h1 h2 h2
      · exact rfl
      · exact absurd (hiff.1 h1.2) (fun hb => h2 ⟨h1.1, hb⟩)
      · exact absurd (hiff.2 h2.2) (fun hb => h1 ⟨h2.1, hb⟩)
      · rfl
    rw [← hAs'_sum, hAs']
    simp only [Pi.smul_apply, smul_eq_mul, rSC]
    have hpow : (inp.q : ℂ) ^ (inp.m₀ - 1) = (inp.q : ℂ) * (inp.q : ℂ) ^ (d.inp'.m₀ - 1) := by
      change _ = (inp.q : ℂ) * (inp.q : ℂ) ^ ((inp.m₀ - 1) - 1)
      rw [← pow_succ']; congr 1; omega
    push_cast
    change ((inp.q : ℂ) - 1) * z' s₀' +
        (inp.q : ℂ) * (((inp.ε : ℂ) * (inp.q : ℂ) ^ (d.inp'.m₀ - 1) - 1) * z' s₀') =
      ((inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) - 1) * z' s₀'
    rw [hpow]; ring
  · rw [d.sHypEquiv_out, hAs_split, Pi.smul_apply, d.liftVS_out, smul_zero]
    rcases d.sOutPoint_prop x with ⟨lam, hlam, hsx⟩
    rw [Finset.sum_comm]
    have huniq_c : ∀ s' : Fin d.inp'.sReps.length,
        (∑ c : F2qCarrier inp.ops,
          (if d.sOutPoint x ≠ d.sConePoint hm3 c s' ∧
              d.qs.B (sVecAt inp (d.sOutPoint x)) (sVecAt inp (d.sConePoint hm3 c s')) = 0
            then (1 : ℂ) else 0) * z' s') = z' s' := fun s' => by
      let c_hit := d.qs'.B x (d.sVecAt' s')
      have hterm : ∀ c : F2qCarrier inp.ops,
          (if d.sOutPoint x ≠ d.sConePoint hm3 c s' ∧
              d.qs.B (sVecAt inp (d.sOutPoint x)) (sVecAt inp (d.sConePoint hm3 c s')) = 0
            then (1 : ℂ) else 0) * z' s' =
            if c = c_hit then z' s' else 0 := fun c => by
        have hne : d.sOutPoint x ≠ d.sConePoint hm3 c s' := fun h =>
          d.sConePoint_not_sOutPred hm3 c s' (h ▸ d.sOutPoint_sOutPred x)
        rcases d.sConePoint_prop hm3 c s' with ⟨lam_c, hlam_c, hsc⟩
        have hB_iff : d.qs.B (sVecAt inp (d.sOutPoint x)) (sVecAt inp (d.sConePoint hm3 c s')) = 0 ↔
            c = c_hit := by
          rw [hsx, hsc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_zero, mul_one,
            zero_add]
          constructor
          · intro h
            have h0 := (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hlam)).resolve_left hlam_c
            calc c = (c + c_hit) + c_hit := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = 0 + c_hit := by rw [h0]
              _ = c_hit := zero_add _
          · intro hc; subst hc; rw [CharTwo.add_self_eq_zero, mul_zero, mul_zero]
        by_cases hc : c = c_hit
        · rw [if_pos ⟨hne, hB_iff.2 hc⟩, one_mul, if_pos hc]
        · have hBne : ¬ d.qs.B (sVecAt inp (d.sOutPoint x)) (sVecAt inp (d.sConePoint hm3 c s')) = 0 :=
            mt hB_iff.1 hc
          rw [if_neg (fun h => hBne h.2), zero_mul, if_neg hc]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [huniq_c, hsum_z']

/-- Lift `y' : Fin N₁' → ℂ` to `Fin N₁ → ℂ` (constant `y' w'` on `e₁^⊥`, `0` off `e₁^⊥`). -/
noncomputable def liftWTheta (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ) :
    Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ :=
  fun w => match (d.n1HypEquiv hm3).symm w with
    | .inl _ => 0
    | .inr (_, w') => y' w'

theorem liftWTheta_out (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (b : {b : F2qCarrier inp.ops // b ≠ 0}) (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.liftWTheta hm3 y' (d.n1OutVec b u) = 0 := by
  dsimp only [liftWTheta]
  have h1 : (d.n1HypEquiv hm3).symm (d.n1OutVec b u) = .inl (b, u) :=
    (d.n1HypEquiv hm3).symm_apply_apply (.inl (b, u))
  rw [h1]

theorem liftWTheta_perp (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    d.liftWTheta hm3 y' (d.n1PerpVec hm3 a w') = y' w' := by
  dsimp only [liftWTheta]
  have h1 : (d.n1HypEquiv hm3).symm (d.n1PerpVec hm3 a w') = .inr (a, w') :=
    (d.n1HypEquiv hm3).symm_apply_apply (.inr (a, w'))
  rw [h1]

theorem liftWTheta_injective (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    Function.Injective (d.liftWTheta hm3) := by
  intro y₁ y₂ h
  ext w'
  have hc := congrFun h (d.n1PerpVec hm3 0 w')
  rwa [d.liftWTheta_perp, d.liftWTheta_perp] at hc

noncomputable def liftWTheta_linear (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    (Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ) →ₗ[ℂ]
      (Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ) where
  toFun := d.liftWTheta hm3
  map_add' y₁ y₂ := by
    ext w
    obtain ⟨p, rfl⟩ := (d.n1HypEquiv hm3).surjective w
    rcases p with ⟨b, u⟩ | ⟨a, w'⟩
    · change d.liftWTheta hm3 (y₁ + y₂) (d.n1OutVec b u) =
        d.liftWTheta hm3 y₁ (d.n1OutVec b u) + d.liftWTheta hm3 y₂ (d.n1OutVec b u)
      simp [d.liftWTheta_out]
    · change d.liftWTheta hm3 (y₁ + y₂) (d.n1PerpVec hm3 a w') =
        d.liftWTheta hm3 y₁ (d.n1PerpVec hm3 a w') + d.liftWTheta hm3 y₂ (d.n1PerpVec hm3 a w')
      simp [d.liftWTheta_perp]
  map_smul' c y := by
    ext w
    obtain ⟨p, rfl⟩ := (d.n1HypEquiv hm3).surjective w
    rcases p with ⟨b, u⟩ | ⟨a, w'⟩
    · change d.liftWTheta hm3 (c • y) (d.n1OutVec b u) =
        c • d.liftWTheta hm3 y (d.n1OutVec b u)
      simp [d.liftWTheta_out]
    · change d.liftWTheta hm3 (c • y) (d.n1PerpVec hm3 a w') =
        c • d.liftWTheta hm3 y (d.n1PerpVec hm3 a w')
      simp [d.liftWTheta_perp]

private noncomputable def eThetaCMat' (d : HypSplitData inp hv hF) (α : ℂ) :
    Matrix (Fin (enumN1Vecs inp.ops d.inp'.qMat).length)
      (Fin (enumN1Vecs inp.ops d.inp'.qMat).length) ℂ :=
  eThetaCMat d.inp' α

private theorem eThetaCMat'_entry_diag (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    d.eThetaCMat' α w' w' = (inp.q : ℂ) ^ ((inp.m₀ - 1) - 1) - (inp.ε : ℂ) := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  have h := buildEThetaInt_entry_eq hv' hF hp₀ hα w' w'
  split_ifs at h with heq
  · exact h
  · exact absurd rfl heq

private theorem eThetaCMat'_entry_ne (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {w₁' w₂' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length} (hne : w₁' ≠ w₂') :
    d.eThetaCMat' α w₁' w₂' = eThetaVal inp hv α hF
      (d.qs'.B (d.n1VecAt' w₁') (d.n1VecAt' w₂')) := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  have h := buildEThetaInt_entry_eq hv' hF hp₀ hα w₁' w₂'
  split_ifs at h with heq
  · exact absurd heq hne
  · exact h.trans (eThetaVal_induced_eq hv hF hm3 d.hie d.hjf d.hBef_fin α
      (d.qs'.B (d.n1VecAt' w₁') (d.n1VecAt' w₂'))).symm

private theorem eThetaCMat'_symm (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (w₁' w₂' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    d.eThetaCMat' α w₁' w₂' = d.eThetaCMat' α w₂' w₁' := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  have hs := congrFun (congrFun (eThetaCMat_symm hv' hp₀ hα) w₂') w₁'
  exact hs

private theorem eThetaCMat'_row_sum (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (v' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length, d.eThetaCMat' α v' w' = 0 := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  exact eThetaCMat_row_sum hv' hF hp₀ hα v'

private theorem eThetaCMat'_sq (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    d.eThetaCMat' α * d.eThetaCMat' α =
      ((inp.q : ℂ) ^ (d.inp'.m₀ - 1) * ((inp.q : ℂ) + 1)) • d.eThetaCMat' α := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  exact eThetaCMat_sq_eq hv' hp₀ hα

theorem eThetaCMat_mulVec_liftWTheta (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ) :
    eThetaCMat inp α *ᵥ d.liftWTheta hm3 y' =
      (inp.q : ℂ) • d.liftWTheta hm3 (eThetaCMat d.inp' α *ᵥ y') := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  ext w
  simp only [Matrix.mulVec, dotProduct]
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl]
  simp only [Fintype.sum_sum_type]
  change (∑ x : {b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      eThetaCMat inp α w (d.n1OutVec x.1 x.2) * d.liftWTheta hm3 y' (d.n1OutVec x.1 x.2)) +
    (∑ x : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      eThetaCMat inp α w (d.n1PerpVec hm3 x.1 x.2) * d.liftWTheta hm3 y' (d.n1PerpVec hm3 x.1 x.2)) = _
  simp_rw [d.liftWTheta_out, mul_zero, Finset.sum_const_zero, zero_add, d.liftWTheta_perp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  obtain ⟨p, rfl⟩ := (d.n1HypEquiv hm3).surjective w
  rcases p with ⟨⟨b, hb⟩, u⟩ | ⟨a₀, w₀'⟩
  · change (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        ∑ a : F2qCarrier inp.ops, eThetaCMat inp α (d.n1OutVec ⟨b, hb⟩ u) (d.n1PerpVec hm3 a w') * y' w') =
      (inp.q : ℂ) * d.liftWTheta hm3 (d.eThetaCMat' α *ᵥ y') (d.n1OutVec ⟨b, hb⟩ u)
    rw [d.liftWTheta_out, mul_zero]
    refine Finset.sum_eq_zero fun w' _ => ?_
    rw [← Finset.sum_mul]
    have hsum0 : (∑ a : F2qCarrier inp.ops,
        eThetaCMat inp α (d.n1OutVec ⟨b, hb⟩ u) (d.n1PerpVec hm3 a w')) = 0 := by
      have hne : ∀ a : F2qCarrier inp.ops, d.n1OutVec ⟨b, hb⟩ u ≠ d.n1PerpVec hm3 a w' := fun a h => by
        have hv_eq := congrArg (n1VecAt inp) h
        rw [d.n1OutVec_vec, d.n1PerpVec_vec] at hv_eq
        exact hb (d.hypUnsplit_inj hv_eq).2.1
      have hB : ∀ a : F2qCarrier inp.ops,
          eThetaCMat inp α (d.n1OutVec ⟨b, hb⟩ u) (d.n1PerpVec hm3 a w') =
            eThetaVal inp hv α hF (a * b + d.qs'.B (b • u) (d.n1VecAt' w')) := fun a => by
        rw [buildEThetaInt_entry_eq hv hF hp₀ hα, if_neg (hne a)]
        change eThetaVal inp hv α hF (d.qs.B (n1VecAt inp (d.n1OutVec ⟨b, hb⟩ u))
          (n1VecAt inp (d.n1PerpVec hm3 a w'))) = _
        rw [d.n1OutVec_vec, d.n1PerpVec_vec, d.hypUnsplit_B, mul_zero, zero_add, mul_comm a b]
      simp_rw [hB]
      let c := d.qs'.B (b • u) (d.n1VecAt' w')
      have heq := Fintype.sum_equiv
        { toFun := fun a : F2qCarrier inp.ops => a * b + c
          invFun := fun k : F2qCarrier inp.ops => (k - c) * b⁻¹
          left_inv := fun a => by dsimp only; rw [add_sub_cancel_right, mul_assoc, mul_inv_cancel₀ hb, mul_one]
          right_inv := fun k => by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hb, mul_one, sub_add_cancel] }
        (fun a => eThetaVal inp hv α hF (a * b + c)) (eThetaVal inp hv α hF) fun _ => rfl
      rw [heq]
      exact eVal_sum_eq_zero hv hF hp₀ hα
    rw [hsum0, zero_mul]
  · change (∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        ∑ a : F2qCarrier inp.ops, eThetaCMat inp α (d.n1PerpVec hm3 a₀ w₀') (d.n1PerpVec hm3 a w') * y' w') =
      (inp.q : ℂ) * d.liftWTheta hm3 (d.eThetaCMat' α *ᵥ y') (d.n1PerpVec hm3 a₀ w₀')
    rw [d.liftWTheta_perp, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    by_cases hw' : w' = w₀'
    · subst hw'
      have hentry : ∀ a : F2qCarrier inp.ops,
          eThetaCMat inp α (d.n1PerpVec hm3 a₀ w') (d.n1PerpVec hm3 a w') =
            if a = a₀ then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) else -(inp.ε : ℂ) := fun a => by
        rw [buildEThetaInt_entry_eq hv hF hp₀ hα]
        by_cases ha : a = a₀
        · subst ha; rw [if_pos rfl, if_pos rfl]
        · have hne : d.n1PerpVec hm3 a₀ w' ≠ d.n1PerpVec hm3 a w' := fun h => by
            have hv_eq := congrArg (n1VecAt inp) h
            rw [d.n1PerpVec_vec, d.n1PerpVec_vec] at hv_eq
            exact ha (d.hypUnsplit_inj hv_eq).1.symm
          rw [if_neg hne, if_neg ha]
          change eThetaVal inp hv α hF (d.qs.B (n1VecAt inp (d.n1PerpVec hm3 a₀ w'))
            (n1VecAt inp (d.n1PerpVec hm3 a w'))) = _
          rw [d.n1PerpVec_vec, d.n1PerpVec_vec, d.hypUnsplit_B, mul_zero, mul_zero, add_zero,
            zero_add, d.qs'.B_self, eThetaVal_zero_eq]
      simp_rw [hentry]
      have hsum_split : (∑ a : F2qCarrier inp.ops,
          if a = a₀ then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) else -(inp.ε : ℂ)) =
          ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) +
            ∑ a ∈ Finset.univ.erase a₀, (-(inp.ε : ℂ)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), if_pos rfl]
        congr 1
        refine Finset.sum_congr rfl fun a ha => if_neg (Finset.ne_of_mem_erase ha)
      rw [hsum_split, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
        Finset.card_univ, f2qCarrier_card, nsmul_eq_mul, Nat.cast_sub (by have := hv.hq_ge2; omega),
        Nat.cast_one, d.eThetaCMat'_entry_diag hm3 hp₀ hα w']
      have hpow : (inp.q : ℂ) ^ (inp.m₀ - 1) = (inp.q : ℂ) * (inp.q : ℂ) ^ ((inp.m₀ - 1) - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]; ring
    · have hne : ∀ a : F2qCarrier inp.ops, d.n1PerpVec hm3 a₀ w₀' ≠ d.n1PerpVec hm3 a w' := fun a h => by
        have hv_eq := congrArg (n1VecAt inp) h
        rw [d.n1PerpVec_vec, d.n1PerpVec_vec] at hv_eq
        exact hw' ((n1Equiv hv' hF).injective (Subtype.ext (d.hypUnsplit_inj hv_eq).2.2)).symm
      have hentry : ∀ a : F2qCarrier inp.ops,
          eThetaCMat inp α (d.n1PerpVec hm3 a₀ w₀') (d.n1PerpVec hm3 a w') =
            eThetaVal inp hv α hF (d.qs'.B (d.n1VecAt' w₀') (d.n1VecAt' w')) := fun a => by
        rw [buildEThetaInt_entry_eq hv hF hp₀ hα, if_neg (hne a)]
        change eThetaVal inp hv α hF (d.qs.B (n1VecAt inp (d.n1PerpVec hm3 a₀ w₀'))
          (n1VecAt inp (d.n1PerpVec hm3 a w'))) = _
        rw [d.n1PerpVec_vec, d.n1PerpVec_vec, d.hypUnsplit_B, mul_zero, mul_zero, add_zero,
          zero_add]
      simp_rw [hentry, Finset.sum_const, Finset.card_univ, f2qCarrier_card, nsmul_eq_mul,
        d.eThetaCMat'_entry_ne hm3 hp₀ hα (Ne.symm hw')]

theorem liftWTheta_mem_range_eTheta (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat d.inp' α).toLin') :
    d.liftWTheta hm3 y' ∈ LinearMap.range (eThetaCMat inp α).toLin' := by
  change ∃ u' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ, d.eThetaCMat' α *ᵥ u' = y' at hy'
  obtain ⟨u', rfl⟩ := hy'
  have hsq' := d.eThetaCMat'_sq hm3 hp₀ hα
  have hq1_ne : (inp.q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : inp.q + 1 ≠ 0)
  have hC' : (inp.q : ℂ) ^ (d.inp'.m₀ - 1) * ((inp.q : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega))) hq1_ne
  have heig : d.eThetaCMat' α *ᵥ (d.eThetaCMat' α *ᵥ u') =
      ((inp.q : ℂ) ^ (d.inp'.m₀ - 1) * ((inp.q : ℂ) + 1)) • (d.eThetaCMat' α *ᵥ u') := by
    rw [Matrix.mulVec_mulVec, hsq', Matrix.smul_mulVec]
  have hqC : (inp.q : ℂ) * ((inp.q : ℂ) ^ (d.inp'.m₀ - 1) * ((inp.q : ℂ) + 1)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega)) hC'
  have hsmul : ∀ (c : ℂ) (v : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ),
      d.liftWTheta hm3 (c • v) = c • d.liftWTheta hm3 v :=
    fun c v => (d.liftWTheta_linear hm3).map_smul c v
  refine ⟨((inp.q : ℂ) * ((inp.q : ℂ) ^ (d.inp'.m₀ - 1) * ((inp.q : ℂ) + 1)))⁻¹ •
      d.liftWTheta hm3 (d.eThetaCMat' α *ᵥ u'), ?_⟩
  change eThetaCMat inp α *ᵥ _ = _
  rw [Matrix.mulVec_smul, d.eThetaCMat_mulVec_liftWTheta hm3 hp₀ hα]
  change ((inp.q : ℂ) * ((inp.q : ℂ) ^ (d.inp'.m₀ - 1) * ((inp.q : ℂ) + 1)))⁻¹ •
      ((inp.q : ℂ) • d.liftWTheta hm3 (d.eThetaCMat' α *ᵥ (d.eThetaCMat' α *ᵥ u'))) =
    d.liftWTheta hm3 (d.eThetaCMat' α *ᵥ u')
  rw [heig, hsmul, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hqC, one_smul]

theorem transvOp_sOut_liftWTheta_eq_zero (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat d.inp' α).toLin') :
    mProjKSNOp (ksnTransvAct inp) (fun s : Fin inp.sReps.length =>
      if d.sOutPred s then (1 : ℂ) else 0) *ᵥ d.liftWTheta hm3 y' = 0 := by
  change ∃ u' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ, d.eThetaCMat' α *ᵥ u' = y' at hy'
  obtain ⟨u', rfl⟩ := hy'
  have hsum_y' : ∑ w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      (d.eThetaCMat' α *ᵥ u') w' = 0 := by
    simp_rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v' _ => ?_
    rw [← Finset.sum_mul]
    simp_rw [d.eThetaCMat'_symm hm3 hp₀ hα _ v']
    rw [d.eThetaCMat'_row_sum hm3 hp₀ hα v', zero_mul]
  ext s
  simp only [Matrix.mulVec, dotProduct, mProjKSNOp, Pi.zero_apply]
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl]
  simp only [Fintype.sum_sum_type]
  change (∑ x : {b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      (if d.sOutPred (ksnTransvAct inp (d.n1OutVec x.1 x.2) s) then (1 : ℂ) else 0) *
        d.liftWTheta hm3 (d.eThetaCMat' α *ᵥ u') (d.n1OutVec x.1 x.2)) +
    (∑ x : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      (if d.sOutPred (ksnTransvAct inp (d.n1PerpVec hm3 x.1 x.2) s) then (1 : ℂ) else 0) *
        d.liftWTheta hm3 (d.eThetaCMat' α *ᵥ u') (d.n1PerpVec hm3 x.1 x.2)) = 0
  simp_rw [d.liftWTheta_out, mul_zero, Finset.sum_const_zero, zero_add, d.liftWTheta_perp]
  obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
  rcases p with (⟨⟩ | ⟨c, s'⟩) | z
  · simp_rw [d.sHypEquiv_e1]
    refine Finset.sum_eq_zero fun x _ => ?_
    exact mul_eq_zero_of_left (if_neg ((d.transvAct_sOut_e1 hm3).2 x.1 x.2)) _
  · simp_rw [d.sHypEquiv_cone]
    refine Finset.sum_eq_zero fun x _ => ?_
    exact mul_eq_zero_of_left (if_neg ((d.transvAct_sOut_cone hm3 c s').2 x.1 x.2)) _
  · simp_rw [d.sHypEquiv_out]
    have h1 : ∀ x : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        (if d.sOutPred (ksnTransvAct inp (d.n1PerpVec hm3 x.1 x.2) (d.sOutPoint z))
          then (1 : ℂ) else 0) * (d.eThetaCMat' α *ᵥ u') x.2 =
          (d.eThetaCMat' α *ᵥ u') x.2 := fun x =>
      (congrArg (· * (d.eThetaCMat' α *ᵥ u') x.2)
        (if_pos ((d.transvAct_sOut_out hm3 z).2 x.1 x.2))).trans (one_mul _)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x _ => ?_
    calc (∑ y : Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
            (if d.sOutPred (ksnTransvAct inp (d.n1PerpVec hm3 (x, y).1 (x, y).2) (d.sOutPoint z))
              then (1 : ℂ) else 0) * (d.eThetaCMat' α *ᵥ u') (x, y).2)
        = ∑ y : Fin (enumN1Vecs inp.ops d.inp'.qMat).length, (d.eThetaCMat' α *ᵥ u') y :=
          Finset.sum_congr rfl fun y _ => h1 (x, y)
      _ = 0 := hsum_y'

end HypSplitData

end VSAndLifts

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
