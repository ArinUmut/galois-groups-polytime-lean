/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Induction
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO6Minus

/-!
# Concrete `O⁺_4(2^f)` Base Non-Vanishing (`m₀ = 2, ε = 1`) for `mProjKSNMatrix`

Proves `o4p_mProjKSNMatrix_nonvanishing_of`: for every `ValidOrth2fGeomInput` with
`m₀ = 2` and `ε = 1` and any hyperbolic split `d`, there exists `t ∈ {1, ..., q² + 1}`
such that `det M_proj(t • 1_{S_out} + e_{p₀}) ≠ 0`, matching `buildZ0WitnessRec`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section O4pHelpers

lemma o4p_orthSCard (q : ℕ) (hq : 2 ≤ q) : orthSCard 2 q 1 = ((q : ℤ) + 1) ^ 2 := by
  have hmul := orthSCard_mul_sub_one 2 q 1 (Or.inl rfl) (by omega) hq
  have hsub : ((q : ℤ) - 1) ≠ 0 := by omega
  apply mul_right_cancel₀ hsub
  calc orthSCard 2 q 1 * ((q : ℤ) - 1)
      = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ (2 - 1) + 1) := hmul
    _ = ((q : ℤ) + 1) ^ 2 * ((q : ℤ) - 1) := by ring

lemma o4p_orthD0 (q : ℕ) (hq : 1 ≤ q) : (orthD0 2 q 1).toNat = (q - 1) ^ 2 := by
  have hnum : ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ (2 - 1) - 1) =
      ((q : ℤ) - 1) ^ 2 * ((q : ℤ) + 1) := by ring
  have hq1 : (q : ℤ) + 1 ≠ 0 := by omega
  have hd : orthD0 2 q 1 = ((q : ℤ) - 1) ^ 2 := by
    rw [orthD0, hnum, Int.mul_ediv_cancel _ hq1]
  rw [hd]
  have h0 : (0 : ℤ) ≤ ((q : ℤ) - 1) ^ 2 := sq_nonneg _
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg h0]
  zify [hq]

lemma o4p_orthDS (q : ℕ) (hq : 2 ≤ q) : (orthDS 2 q 1).toNat = 2 * q := by
  have hnum : (q : ℤ) * ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ (2 - 2) + 1) =
      (2 * (q : ℤ)) * ((q : ℤ) ^ 2 - 1) := by ring
  have hq2 : (q : ℤ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hd : orthDS 2 q 1 = 2 * (q : ℤ) := by
    rw [orthDS, hnum, Int.mul_ediv_cancel _ hq2]
  rw [hd]
  have h0 : (0 : ℤ) ≤ 2 * (q : ℤ) := by omega
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg h0]
  push_cast; ring

lemma o4p_sCard_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    (hm2 : inp.m₀ = 2) (hε : inp.ε = 1) : inp.sReps.length = (inp.q + 1) ^ 2 := by
  have h1 : (inp.sReps.length : ℤ) = orthSCard inp.m₀ inp.q inp.ε := hv.toValidOrth2fQuad.sReps_length_eq
  have h2 : orthSCard inp.m₀ inp.q inp.ε = ((inp.q : ℤ) + 1) ^ 2 := by
    rw [hm2, hε, o4p_orthSCard inp.q hv.hq_ge2]
  rw [h2] at h1
  exact_mod_cast h1

noncomputable def o4pPSMat (inp : Orth2fGeomInput) :
    Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
  let A := adjSMat inp
  let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
  let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
  let J := allOnesMat inp.sReps.length ℂ
  (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))

lemma o4p_rS_eq {inp : Orth2fGeomInput} (hm2 : inp.m₀ = 2) (hε : inp.ε = 1) :
    ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) = (inp.q : ℂ) - 1 := by
  rw [hm2, hε]; push_cast; ring

lemma o4p_s2_eq {inp : Orth2fGeomInput} (hm2 : inp.m₀ = 2) (hε : inp.ε = 1) :
    ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) = -2 := by
  rw [hm2, hε]; push_cast; ring

lemma o4p_mem_ker_PS_of_adj {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    (hm2 : inp.m₀ = 2) (hε : inp.ε = 1)
    {u : Fin inp.sReps.length → ℂ} {κ : ℂ}
    (hu : adjSMat inp *ᵥ u = (-2 : ℂ) • u + κ • (fun _ => 1)) :
    u ∈ LinearMap.ker (o4pPSMat inp).toLin' := by
  rw [LinearMap.mem_ker]
  change o4pPSMat inp *ᵥ u = 0
  let A := adjSMat inp
  let J := allOnesMat inp.sReps.length ℂ
  have hs2 : ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) = -2 := o4p_s2_eq hm2 hε
  obtain ⟨hSymm, _, hreg, _⟩ := hv.adjS_srg
  have hJA : J * A = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J := by
    have ht := congrArg Matrix.transpose hreg
    have hJsymm : Jᵀ = J := by ext i j; simp [J, allOnesMat]
    rw [Matrix.transpose_mul, Matrix.transpose_smul, hJsymm, hSymm] at ht
    exact ht
  have hcomm : (A - (-2 : ℂ) • 1) * ((inp.sReps.length : ℂ) • 1 - J) =
      ((inp.sReps.length : ℂ) • 1 - J) * (A - (-2 : ℂ) • 1) := by
    have hA_comm : J * A = A * J := hJA.trans hreg.symm
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hA_comm, smul_sub, smul_smul]
    rw [mul_comm (inp.sReps.length : ℂ) (-2 : ℂ)]
    abel
  have hJ1 : J *ᵥ (fun _ : Fin inp.sReps.length => (1 : ℂ)) =
      (inp.sReps.length : ℂ) • (fun _ : Fin inp.sReps.length => (1 : ℂ)) := by
    ext i; simp [J, allOnesMat, Matrix.mulVec, dotProduct]
  have hAu : (A - (-2 : ℂ) • 1) *ᵥ u = κ • (fun _ => 1) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    change adjSMat inp *ᵥ u - (-2 : ℂ) • u = _
    rw [hu, add_sub_cancel_left]
  dsimp only [o4pPSMat]
  rw [hs2, hcomm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hAu, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hJ1, smul_smul, smul_smul,
    mul_comm κ _, sub_self, smul_zero]

lemma o4p_mem_range_PS_of_adj {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    (hm2 : inp.m₀ = 2) (hε : inp.ε = 1)
    {u : Fin inp.sReps.length → ℂ}
    (hu : adjSMat inp *ᵥ u = ((inp.q : ℂ) - 1) • u) (hsum : ∑ s, u s = 0) :
    u ∈ LinearMap.range (o4pPSMat inp).toLin' := by
  refine ⟨u, ?_⟩
  change o4pPSMat inp *ᵥ u = u
  have hrS : ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) = (inp.q : ℂ) - 1 := o4p_rS_eq hm2 hε
  have hs2 : ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) = -2 := o4p_s2_eq hm2 hε
  have hJu : allOnesMat inp.sReps.length ℂ *ᵥ u = 0 := by
    ext i; simp [allOnesMat, Matrix.mulVec, dotProduct, hsum]
  have hS_ne : (inp.sReps.length : ℂ) ≠ 0 := by
    rw [o4p_sCard_eq hv hm2 hε]; positivity
  have hq1_ne : ((inp.q : ℂ) - 1) - (-2 : ℂ) ≠ 0 := by
    have hq2 : (2 : ℂ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
    intro h0; linarith
  have hSJ : ((inp.sReps.length : ℂ) • (1 : Matrix _ _ ℂ) - allOnesMat inp.sReps.length ℂ) *ᵥ u =
      (inp.sReps.length : ℂ) • u := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJu, sub_zero]
  dsimp only [o4pPSMat]
  rw [hrS, hs2, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hSJ, Matrix.mulVec_smul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu]
  ext s
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have heq : ((inp.q : ℂ) - 1) * u s - (-2 : ℂ) * u s = (((inp.q : ℂ) - 1) - (-2 : ℂ)) * u s := by ring
  rw [heq]
  field_simp [hq1_ne, hS_ne]

end O4pHelpers

section O4pCoords

/-- Explicit coordinate model of `O⁺_4(2^f)` induced by a hyperbolic split `d` and the first
point `p₀ = sPrimeIndices[0]` in `V'`. -/
structure O4pCoordData (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm2 : inp.m₀ = 2) (hε : inp.ε = 1)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) where
  p₀Idx : Fin inp.sReps.length
  p₁Idx : Fin inp.sReps.length
  hp₀_eq : p₀Idx.1 = (sPrimeIndices inp d.ie d.jf).getD 0 0
  hp₀_sPrime : p₀Idx.1 ∈ sPrimeIndices inp d.ie d.jf
  hp₁_sPrime : p₁Idx.1 ∈ sPrimeIndices inp d.ie d.jf
  hne : p₀Idx ≠ p₁Idx
  e₂ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops
  f₂ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops
  he₂_def : ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ sVecAt inp p₀Idx = c • d.hypUnsplit (0, 0, e₂)
  hf₂_def : ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ sVecAt inp p₁Idx = c • d.hypUnsplit (0, 0, f₂)
  he₂_Q : d.qs'.Q e₂ = 0
  hf₂_Q : d.qs'.Q f₂ = 0
  he₂f₂_B : d.qs'.B e₂ f₂ = 1
  eV2 : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) ≃ₗ[F2qCarrier inp.ops]
    F2qCarrier inp.ops × F2qCarrier inp.ops
  heV2_symm : ∀ a b, eV2.symm (a, b) = a • e₂ + b • f₂
  heV2_Q : ∀ a b, d.qs'.Q (a • e₂ + b • f₂) = a * b
  heV2_B : ∀ a₁ b₁ a₂ b₂, d.qs'.B (a₁ • e₂ + b₁ • f₂) (a₂ • e₂ + b₂ • f₂) = a₁ * b₂ + b₁ * a₂
  conePt : F2qCarrier inp.ops → Fin 2 → Fin inp.sReps.length
  hconePt_00 : conePt 0 0 = p₀Idx
  hconePt_01 : conePt 0 1 = p₁Idx
  hconePt_prop : ∀ c i, ∃ lam : F2qCarrier inp.ops, lam ≠ 0 ∧
    sVecAt inp (conePt c i) = lam • d.hypUnsplit (c, 0, if i = 0 then e₂ else f₂)
  hconePt_not_out : ∀ c i, ¬ d.sOutPred (conePt c i)
  sEquiv4 : Fin inp.sReps.length ≃ Unit ⊕ (F2qCarrier inp.ops × Fin 2) ⊕
    (F2qCarrier inp.ops × F2qCarrier inp.ops)
  hsEquiv4_e1 : sEquiv4.symm (.inl ()) = ⟨d.ie, d.hie⟩
  hsEquiv4_cone : ∀ c i, sEquiv4.symm (.inr (.inl (c, i))) = conePt c i
  hsEquiv4_out : ∀ a b, sEquiv4.symm (.inr (.inr (a, b))) = d.sOutPoint (a • e₂ + b • f₂)

lemma o4p_qs'_B_nondeg {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    ∀ u, (∀ v, d.qs'.B u v = 0) → u = 0 := by
  intro u hu
  have hB0 : ∀ x : Fin (2 * inp.m₀) → F2qCarrier inp.ops,
      d.qs.B (d.hypUnsplit (0, 0, u)) x = 0 := fun x => by
    obtain ⟨p, rfl⟩ := d.hypSplit.symm.surjective x
    change d.qs.B (d.hypUnsplit (0, 0, u)) (d.hypUnsplit (p.1, p.2.1, p.2.2)) = 0
    rw [d.hypUnsplit_B, hu p.2.2]
    simp
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := by subst hF; rfl
  have hvec : d.hypUnsplit (0, 0, u) = 0 := by
    have h0 := hv.hB_nondeg (d.hypUnsplit (0, 0, u)) fun y =>
      congrArg F2qCarrier.val ((hB0 y).trans hz)
    exact funext fun j => (congrFun h0 j).trans hz.symm
  have hzero : d.hypUnsplit (0, 0, 0) = (0 : Fin (2 * inp.m₀) → F2qCarrier inp.ops) :=
    d.hypSplit.symm.map_zero
  exact (d.hypUnsplit_inj (hvec.trans hzero.symm)).2.2

noncomputable def buildO4pCoordData (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm2 : inp.m₀ = 2) (hε : inp.ε = 1)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    O4pCoordData inp hv hF hm2 hε d := by
  have he1_eq_u : d.e₁ = d.hypUnsplit (1, 0, 0) := by
    simp [HypSplitData.hypUnsplit]
  have hf1_eq_u : d.f₁ = d.hypUnsplit (0, 1, 0) := by
    simp [HypSplitData.hypUnsplit]
  let sPrime := sPrimeIndices inp d.ie d.jf
  have hsPrime_nodup : sPrime.Nodup := List.Nodup.filter _ List.nodup_range
  have hsPrime_spec : ∀ i ∈ sPrime, i < inp.sReps.length ∧
      evalPolarF2q inp.ops inp.qMat (inp.sReps.getD d.ie (fun _ => inp.ops.zero))
        (inp.sReps.getD i (fun _ => inp.ops.zero)) = inp.ops.zero ∧
      evalPolarF2q inp.ops inp.qMat (inp.sReps.getD d.jf (fun _ => inp.ops.zero))
        (inp.sReps.getD i (fun _ => inp.ops.zero)) = inp.ops.zero := fun i hi => by
    simp only [sPrime, sPrimeIndices, List.mem_filter, List.mem_range, Bool.and_eq_true,
      beq_iff_eq] at hi
    exact ⟨hi.1, hi.2.1, hi.2.2⟩
  have hsPrime_split : ∀ (i : Fin inp.sReps.length), i.1 ∈ sPrime →
      (d.hypSplit (sVecAt inp i)).1 = 0 ∧ (d.hypSplit (sVecAt inp i)).2.1 = 0 ∧
      (d.hypSplit (sVecAt inp i)).2.2 ≠ 0 ∧ d.qs'.Q (d.hypSplit (sVecAt inp i)).2.2 = 0 := by
    intro i hi
    obtain ⟨_, hBe, hBf⟩ := hsPrime_spec i.1 hi
    have hBe' : d.qs.B d.e₁ (sVecAt inp i) = 0 := by
      have he : inp.sReps.getD d.ie (fun _ => inp.ops.zero) = inp.sReps[d.ie]'d.hie := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem d.hie, Option.getD_some]
      have hi' : inp.sReps.getD i.1 (fun _ => inp.ops.zero) = inp.sReps[i.1]'i.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
      rw [he, hi'] at hBe
      exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hBe
    have hBf' : d.qs.B d.f₁ (sVecAt inp i) = 0 := by
      have hf : inp.sReps.getD d.jf (fun _ => inp.ops.zero) = inp.sReps[d.jf]'d.hjf := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem d.hjf, Option.getD_some]
      have hi' : inp.sReps.getD i.1 (fun _ => inp.ops.zero) = inp.sReps[i.1]'i.2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
      rw [hf, hi'] at hBf
      have hBf0 : d.qs.B d.f₀ (sVecAt inp i) = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hBf
      change d.qs.B (d.β⁻¹ • d.f₀) (sVecAt inp i) = 0
      rw [d.qs.B_smul_left, hBf0, mul_zero]
    let p := d.hypSplit (sVecAt inp i)
    have hvec : sVecAt inp i = d.hypUnsplit (p.1, p.2.1, p.2.2) := (d.hypSplit.symm_apply_apply _).symm
    have hp2 : p.2.1 = 0 := by
      have h1 := d.hypUnsplit_B_e₁ p.1 p.2.1 p.2.2
      rw [← hvec] at h1; rw [hBe'] at h1; exact h1.symm
    have hp1 : p.1 = 0 := by
      have h1 : d.qs.B d.f₁ (d.hypUnsplit (p.1, p.2.1, p.2.2)) = p.1 := by
        have hBf_self : d.qs.B d.f₁ d.f₁ = 0 := d.qs.B_self _
        have hBf_e : d.qs.B d.f₁ d.e₁ = 1 := by rw [d.qs.B_symm, d.e₁_f₁_B]
        have hBf_v : d.qs.B d.f₁ (d.eV'.symm p.2.2) = 0 := by
          have hv_eq : (d.eV'.symm p.2.2 : Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
              d.hypUnsplit (0, 0, p.2.2) := by
            simp [HypSplitData.hypUnsplit]
          have hB0p : d.qs'.B 0 p.2.2 = 0 := by simpa using d.qs'.B_smul_left 0 p.2.2 p.2.2
          rw [hf1_eq_u, hv_eq, d.hypUnsplit_B, hB0p]; ring
        change d.qs.B d.f₁ (p.1 • d.e₁ + p.2.1 • d.f₁ + d.eV'.symm p.2.2) = p.1
        rw [d.qs.B_add_right, d.qs.B_add_right, d.qs.B_smul_right, d.qs.B_smul_right,
          hBf_e, hBf_self, hBf_v, mul_one, mul_zero, add_zero, add_zero]
      rw [← hvec] at h1; rw [hBf'] at h1; exact h1.symm
    have hQ : d.qs'.Q p.2.2 = 0 := by
      have hQs := d.hypUnsplit_Q p.1 p.2.1 p.2.2
      rw [← hvec, sVecAt_Q hv.toValidOrth2fQuad hF i, hp2, mul_zero, zero_add] at hQs
      exact hQs.symm
    have hnz : p.2.2 ≠ 0 := fun h0 => by
      have hvec0 : sVecAt inp i = 0 := by
        rw [hvec, hp1, hp2, h0]; exact d.hypSplit.symm.map_zero
      exact sVecAt_ne_zero hv.toValidOrth2fQuad hF i hvec0
    exact ⟨hp1, hp2, hnz, hQ⟩
  have he1_perp_card : Fintype.card {s : Fin inp.sReps.length // ¬ d.sOutPred s ∧ s ≠ ⟨d.ie, d.hie⟩} =
      2 * inp.q := by
    have hS : inp.sReps.length = (inp.q + 1) ^ 2 := o4p_sCard_eq hv hm2 hε
    have hOut : Fintype.card {s : Fin inp.sReps.length // d.sOutPred s} = inp.q ^ 2 := by
      rw [Fintype.card_congr d.sOutEquiv, Fintype.card_fun, f2qCarrier_card, Fintype.card_fin, hm2]
    have hnotOut : Fintype.card {s : Fin inp.sReps.length // ¬ d.sOutPred s} = 2 * inp.q + 1 := by
      calc Fintype.card {s : Fin inp.sReps.length // ¬ d.sOutPred s}
          = Fintype.card (Fin inp.sReps.length) -
              Fintype.card {s : Fin inp.sReps.length // d.sOutPred s} :=
            Fintype.card_subtype_compl (fun s : Fin inp.sReps.length => d.sOutPred s)
        _ = inp.sReps.length - inp.q ^ 2 := by rw [Fintype.card_fin, hOut]
        _ = (inp.q + 1) ^ 2 - inp.q ^ 2 := by rw [hS]
        _ = 2 * inp.q + 1 := by rw [add_sq, one_pow, mul_one]; omega
    have heqv_e1 : {s : Fin inp.sReps.length // ¬ d.sOutPred s} ≃
        Unit ⊕ {s : Fin inp.sReps.length // ¬ d.sOutPred s ∧ s ≠ ⟨d.ie, d.hie⟩} :=
      { toFun := fun ⟨s, hs⟩ =>
          if h : s = ⟨d.ie, d.hie⟩ then .inl () else .inr ⟨s, hs, h⟩
        invFun := fun x => match x with
          | .inl () => ⟨⟨d.ie, d.hie⟩, d.e1_not_sOutPred⟩
          | .inr ⟨s, hs, _⟩ => ⟨s, hs⟩
        left_inv := fun ⟨s, hs⟩ => by
          dsimp only
          split_ifs with h
          · exact Subtype.ext h.symm
          · rfl
        right_inv := fun x => match x with
          | .inl () => by simp
          | .inr ⟨s, hs, hne⟩ => by simp [hne] }
    have hcard := Fintype.card_congr heqv_e1
    rw [hnotOut, Fintype.card_sum, Fintype.card_unit] at hcard
    omega
  let SPrimeSubtype := {i : Fin inp.sReps.length // i.1 ∈ sPrime}
  have hsPrime_card_sub : Fintype.card SPrimeSubtype = sPrime.length := by
    have heqv : SPrimeSubtype ≃ sPrime.toFinset :=
      { toFun := fun ⟨i, hi⟩ => ⟨i.1, List.mem_toFinset.2 hi⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, (hsPrime_spec x (List.mem_toFinset.1 hx)).1⟩,
          List.mem_toFinset.1 hx⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe, List.toFinset_card_of_nodup hsPrime_nodup]
  let coneFn : F2qCarrier inp.ops × SPrimeSubtype →
      {s : Fin inp.sReps.length // ¬ d.sOutPred s ∧ s ≠ ⟨d.ie, d.hie⟩} := fun ⟨c, j⟩ =>
    let v' := (d.hypSplit (sVecAt inp j.1)).2.2
    have hj_sp := hsPrime_split j.1 j.2
    have hvnz : d.hypUnsplit (c, 0, v') ≠ 0 := fun h0 =>
      hj_sp.2.2.1 (d.hypUnsplit_inj (h0.trans d.hypSplit.symm.map_zero.symm)).2.2
    have hvQ : d.qs.Q (d.hypUnsplit (c, 0, v')) = 0 := by
      rw [d.hypUnsplit_Q, mul_zero, zero_add]; exact hj_sp.2.2.2
    let pt := (sRepOfVec hv.toValidOrth2fQuad hF _ hvnz hvQ).1
    have hpt_vec := (sRepOfVec hv.toValidOrth2fQuad hF _ hvnz hvQ).2
    have hnot_out : ¬ d.sOutPred pt := by
      rcases hpt_vec with ⟨lam, _, hvec⟩
      rw [HypSplitData.sOutPred, hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
      exact not_not.2 rfl
    have hne_e1 : pt ≠ ⟨d.ie, d.hie⟩ := fun h => by
      rcases hpt_vec with ⟨lam, hlam, hvec⟩
      dsimp only [pt] at h
      rw [h] at hvec
      change d.e₁ = lam • d.hypUnsplit (c, 0, v') at hvec
      rw [he1_eq_u, d.hypUnsplit_smul] at hvec
      have hinv := (d.hypUnsplit_inj hvec).2.2
      exact hj_sp.2.2.1 (by
        have h0 := hinv.symm
        rw [smul_eq_zero] at h0
        exact h0.resolve_left hlam)
    ⟨pt, hnot_out, hne_e1⟩
  have hconeFn_bij : Function.Bijective coneFn := by
    constructor
    · intro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ heq
      have hpt : (coneFn (c₁, j₁)).1 = (coneFn (c₂, j₂)).1 := congrArg Subtype.val heq
      have hj₁_sp := hsPrime_split j₁.1 j₁.2
      have hvnz₁ : d.hypUnsplit (c₁, 0, (d.hypSplit (sVecAt inp j₁.1)).2.2) ≠ 0 := fun h0 =>
        hj₁_sp.2.2.1 (d.hypUnsplit_inj (h0.trans d.hypSplit.symm.map_zero.symm)).2.2
      have hvQ₁ : d.qs.Q (d.hypUnsplit (c₁, 0, (d.hypSplit (sVecAt inp j₁.1)).2.2)) = 0 := by
        rw [d.hypUnsplit_Q, mul_zero, zero_add]; exact hj₁_sp.2.2.2
      have hj₂_sp := hsPrime_split j₂.1 j₂.2
      have hvnz₂ : d.hypUnsplit (c₂, 0, (d.hypSplit (sVecAt inp j₂.1)).2.2) ≠ 0 := fun h0 =>
        hj₂_sp.2.2.1 (d.hypUnsplit_inj (h0.trans d.hypSplit.symm.map_zero.symm)).2.2
      have hvQ₂ : d.qs.Q (d.hypUnsplit (c₂, 0, (d.hypSplit (sVecAt inp j₂.1)).2.2)) = 0 := by
        rw [d.hypUnsplit_Q, mul_zero, zero_add]; exact hj₂_sp.2.2.2
      rcases (sRepOfVec hv.toValidOrth2fQuad hF _ hvnz₁ hvQ₁).2 with ⟨lam₁, hlam₁, hv₁⟩
      rcases (sRepOfVec hv.toValidOrth2fQuad hF _ hvnz₂ hvQ₂).2 with ⟨lam₂, hlam₂, hv₂⟩
      change sVecAt inp (coneFn (c₁, j₁)).1 = _ at hv₁
      change sVecAt inp (coneFn (c₂, j₂)).1 = _ at hv₂
      rw [hpt, hv₂, d.hypUnsplit_smul, d.hypUnsplit_smul] at hv₁
      obtain ⟨hc_eq, _, hv'_eq⟩ := d.hypUnsplit_inj hv₁
      have hj_eq : j₁ = j₂ := by
        apply Subtype.ext
        have hj₁ := hsPrime_split j₁.1 j₁.2
        have hj₂ := hsPrime_split j₂.1 j₂.2
        have hs1 : sVecAt inp j₁.1 = d.hypUnsplit (0, 0, (d.hypSplit (sVecAt inp j₁.1)).2.2) := by
          have h := (d.hypSplit.symm_apply_apply (sVecAt inp j₁.1)).symm
          change sVecAt inp j₁.1 = d.hypUnsplit ((d.hypSplit (sVecAt inp j₁.1)).1,
            (d.hypSplit (sVecAt inp j₁.1)).2.1, (d.hypSplit (sVecAt inp j₁.1)).2.2) at h
          rwa [hj₁.1, hj₁.2.1] at h
        have hs2 : sVecAt inp j₂.1 = d.hypUnsplit (0, 0, (d.hypSplit (sVecAt inp j₂.1)).2.2) := by
          have h := (d.hypSplit.symm_apply_apply (sVecAt inp j₂.1)).symm
          change sVecAt inp j₂.1 = d.hypUnsplit ((d.hypSplit (sVecAt inp j₂.1)).1,
            (d.hypSplit (sVecAt inp j₂.1)).2.1, (d.hypSplit (sVecAt inp j₂.1)).2.2) at h
          rwa [hj₂.1, hj₂.2.1] at h
        have hprop : sVecAt inp j₁.1 = (lam₁⁻¹ * lam₂) • sVecAt inp j₂.1 := by
          rw [hs1, hs2, d.hypUnsplit_smul, mul_zero]
          congr 1; exact Prod.ext rfl (Prod.ext rfl (by
            calc (d.hypSplit (sVecAt inp j₁.1)).2.2
                = lam₁⁻¹ • (lam₁ • (d.hypSplit (sVecAt inp j₁.1)).2.2) := by
                    rw [smul_smul, inv_mul_cancel₀ hlam₁, one_smul]
              _ = lam₁⁻¹ • (lam₂ • (d.hypSplit (sVecAt inp j₂.1)).2.2) := by rw [← hv'_eq]
              _ = (lam₁⁻¹ * lam₂) • (d.hypSplit (sVecAt inp j₂.1)).2.2 := by rw [smul_smul]))
        exact sVecAt_prop_inj hv.toValidOrth2fQuad hF
          (mul_ne_zero (inv_ne_zero hlam₁) hlam₂) hprop
      subst hj_eq
      have hlam_eq : lam₁ = lam₂ := by
        have hv12 : lam₂ • (d.hypSplit (sVecAt inp j₁.1)).2.2 = lam₁ • (d.hypSplit (sVecAt inp j₁.1)).2.2 :=
          hv'_eq
        have hnz := (hsPrime_split j₁.1 j₁.2).2.2.1
        have hsub0 : (lam₂ - lam₁) • (d.hypSplit (sVecAt inp j₁.1)).2.2 = 0 := by
          rw [sub_smul, hv12, sub_self]
        rcases smul_eq_zero.1 hsub0 with hl | hz
        · exact (sub_eq_zero.1 hl).symm
        · exact absurd hz hnz
      subst hlam_eq
      have hc12 : c₁ = c₂ := by
        have h1 : lam₁ * c₂ = lam₁ * c₁ := hc_eq
        exact (mul_left_cancel₀ hlam₁ h1).symm
      rw [hc12]
    · intro ⟨s, hs_out, hs_ne⟩
      let p := d.hypSplit (sVecAt inp s)
      have hs_vec : sVecAt inp s = d.hypUnsplit (p.1, p.2.1, p.2.2) :=
        (d.hypSplit.symm_apply_apply _).symm
      have hp2 : p.2.1 = 0 := by
        have h1 := d.hypUnsplit_B_e₁ p.1 p.2.1 p.2.2
        rw [← hs_vec] at h1
        have hB : d.qs.B d.e₁ (sVecAt inp s) = 0 := not_not.1 hs_out
        rw [hB] at h1; exact h1.symm
      have hpv_nz : p.2.2 ≠ 0 := fun h0 => by
        apply hs_ne
        have heq : sVecAt inp s = p.1 • d.e₁ := by
          rw [hs_vec, hp2, h0, he1_eq_u, d.hypUnsplit_smul]; simp
        have hp1_nz : p.1 ≠ 0 := fun hp1 => sVecAt_ne_zero hv.toValidOrth2fQuad hF s (by
          rw [heq, hp1, zero_smul])
        exact sVecAt_prop_inj hv.toValidOrth2fQuad hF hp1_nz heq
      have hpv_Q : d.qs'.Q p.2.2 = 0 := by
        have hQ := d.hypUnsplit_Q p.1 p.2.1 p.2.2
        rw [← hs_vec, sVecAt_Q hv.toValidOrth2fQuad hF s, hp2, mul_zero, zero_add] at hQ
        exact hQ.symm
      have h00_nz : d.hypUnsplit (0, 0, p.2.2) ≠ 0 := fun h0 =>
        hpv_nz (d.hypUnsplit_inj (h0.trans d.hypSplit.symm.map_zero.symm)).2.2
      have h00_Q : d.qs.Q (d.hypUnsplit (0, 0, p.2.2)) = 0 := by
        rw [d.hypUnsplit_Q, zero_mul, zero_add]; exact hpv_Q
      obtain ⟨j, ⟨μ, hμ, hj_vec⟩⟩ := sRepOfVec hv.toValidOrth2fQuad hF _ h00_nz h00_Q
      have hj_sp : j.1 ∈ sPrime := by
        simp only [sPrime, sPrimeIndices, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq]
        refine ⟨j.2, ?_, ?_⟩
        · have hB : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp j) = 0 := by
            change d.qs.B d.e₁ (sVecAt inp j) = 0
            rw [hj_vec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
          have he : inp.sReps.getD d.ie (fun _ => inp.ops.zero) = inp.sReps[d.ie]'d.hie := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem d.hie, Option.getD_some]
          have hj' : inp.sReps.getD j.1 (fun _ => inp.ops.zero) = inp.sReps[j.1]'j.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2, Option.getD_some]
          rw [he, hj']
          exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).1 hB
        · have hBf1 : d.qs.B d.f₁ (sVecAt inp j) = 0 := by
            rw [hj_vec, d.qs.B_smul_right]
            have hB : d.qs.B d.f₁ (d.hypUnsplit (0, 0, p.2.2)) = 0 := by
              have hB0p : d.qs'.B 0 p.2.2 = 0 := by simpa using d.qs'.B_smul_left 0 p.2.2 p.2.2
              rw [hf1_eq_u, d.hypUnsplit_B, hB0p]; ring
            rw [hB, mul_zero]
          have hBf0 : d.qs.B (sVecAt inp ⟨d.jf, d.hjf⟩) (sVecAt inp j) = 0 := by
            change d.qs.B d.f₀ (sVecAt inp j) = 0
            change d.qs.B (d.β⁻¹ • d.f₀) (sVecAt inp j) = 0 at hBf1
            rw [d.qs.B_smul_left] at hBf1
            exact (mul_eq_zero.1 hBf1).resolve_left (inv_ne_zero d.β_ne_zero)
          have hf : inp.sReps.getD d.jf (fun _ => inp.ops.zero) = inp.sReps[d.jf]'d.hjf := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem d.hjf, Option.getD_some]
          have hj' : inp.sReps.getD j.1 (fun _ => inp.ops.zero) = inp.sReps[j.1]'j.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2, Option.getD_some]
          rw [hf, hj']
          exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).1 hBf0
      let j' : SPrimeSubtype := ⟨j, hj_sp⟩
      have hvj' : (d.hypSplit (sVecAt inp j)).2.2 = μ • p.2.2 := by
        have h1 : sVecAt inp j = d.hypUnsplit (0, 0, μ • p.2.2) := by
          rw [hj_vec, d.hypUnsplit_smul, mul_zero]
        have := congrArg (fun v => (d.hypSplit v).2.2) h1
        change (d.hypSplit (sVecAt inp j)).2.2 = (d.hypSplit (d.hypSplit.symm (0, 0, μ • p.2.2))).2.2 at this
        rwa [d.hypSplit.apply_symm_apply] at this
      refine ⟨(μ * p.1, j'), Subtype.ext ?_⟩
      have hj_sp' := hsPrime_split j'.1 j'.2
      have hvnz' : d.hypUnsplit (μ * p.1, 0, (d.hypSplit (sVecAt inp j'.1)).2.2) ≠ 0 := fun h0 =>
        hj_sp'.2.2.1 (d.hypUnsplit_inj (h0.trans d.hypSplit.symm.map_zero.symm)).2.2
      have hvQ' : d.qs.Q (d.hypUnsplit (μ * p.1, 0, (d.hypSplit (sVecAt inp j'.1)).2.2)) = 0 := by
        rw [d.hypUnsplit_Q, mul_zero, zero_add]; exact hj_sp'.2.2.2
      rcases (sRepOfVec hv.toValidOrth2fQuad hF _ hvnz' hvQ').2 with ⟨lam, hlam, hvec⟩
      have hprop : sVecAt inp (coneFn (μ * p.1, j')).1 = (lam * μ) • sVecAt inp s := by
        change sVecAt inp (coneFn (μ * p.1, j')).1 = lam • d.hypUnsplit (μ * p.1, 0, (d.hypSplit (sVecAt inp j')).2.2) at hvec
        rw [hvec, show (j' : Fin inp.sReps.length) = j from rfl, hvj', hs_vec, hp2,
          d.hypUnsplit_smul, d.hypUnsplit_smul, smul_smul]
        congr 1; exact Prod.ext (by ring) (Prod.ext (by simp) rfl)
      exact sVecAt_prop_inj hv.toValidOrth2fQuad hF (mul_ne_zero hlam hμ) hprop
  have hsPrime_len2 : sPrime.length = 2 := by
    have hcard := Fintype.card_congr (Equiv.ofBijective coneFn hconeFn_bij)
    rw [Fintype.card_prod, f2qCarrier_card, hsPrime_card_sub, he1_perp_card] at hcard
    have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
    exact mul_left_cancel₀ hq_pos.ne' (hcard.trans (mul_comm 2 inp.q))
  have hp0_lt : 0 < sPrime.length := by rw [hsPrime_len2]; omega
  have hp1_lt : 1 < sPrime.length := by rw [hsPrime_len2]; omega
  let p0N := sPrime[0]'hp0_lt
  let p1N := sPrime[1]'hp1_lt
  have hp0_mem : p0N ∈ sPrime := List.getElem_mem hp0_lt
  have hp1_mem : p1N ∈ sPrime := List.getElem_mem hp1_lt
  let p₀Idx : Fin inp.sReps.length := ⟨p0N, (hsPrime_spec p0N hp0_mem).1⟩
  let p₁Idx : Fin inp.sReps.length := ⟨p1N, (hsPrime_spec p1N hp1_mem).1⟩
  have hne : p₀Idx ≠ p₁Idx := fun h => by
    have hval : sPrime[0]'hp0_lt = sPrime[1]'hp1_lt := congrArg Fin.val h
    have h01 : (⟨0, hp0_lt⟩ : Fin sPrime.length) ≠ ⟨1, hp1_lt⟩ := fun h' => by
      have hv0 := congrArg Fin.val h'; norm_num at hv0
    exact h01 ((List.nodup_iff_injective_getElem.1 hsPrime_nodup) hval)
  have hp₀_eq : p₀Idx.1 = sPrime.getD 0 0 := by
    change p0N = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp0_lt, Option.getD_some]
  let e₂ := (d.hypSplit (sVecAt inp p₀Idx)).2.2
  let f₂₀ := (d.hypSplit (sVecAt inp p₁Idx)).2.2
  have hsp0 := hsPrime_split p₀Idx hp0_mem
  have hsp1 := hsPrime_split p₁Idx hp1_mem
  have he2_vec : sVecAt inp p₀Idx = d.hypUnsplit (0, 0, e₂) := by
    have := (d.hypSplit.symm_apply_apply (sVecAt inp p₀Idx)).symm
    change sVecAt inp p₀Idx = d.hypUnsplit ((d.hypSplit (sVecAt inp p₀Idx)).1,
      (d.hypSplit (sVecAt inp p₀Idx)).2.1, e₂) at this
    rwa [hsp0.1, hsp0.2.1] at this
  have hf20_vec : sVecAt inp p₁Idx = d.hypUnsplit (0, 0, f₂₀) := by
    have := (d.hypSplit.symm_apply_apply (sVecAt inp p₁Idx)).symm
    change sVecAt inp p₁Idx = d.hypUnsplit ((d.hypSplit (sVecAt inp p₁Idx)).1,
      (d.hypSplit (sVecAt inp p₁Idx)).2.1, f₂₀) at this
    rwa [hsp1.1, hsp1.2.1] at this
  have hB2_ne : d.qs'.B e₂ f₂₀ ≠ 0 := by
    intro hB0
    have he2f2_nz : e₂ + f₂₀ ≠ 0 := fun hadd => by
      have hf_eq : f₂₀ = e₂ := by
        have h := congrArg (· + f₂₀) hadd
        have hself : f₂₀ + f₂₀ = 0 := funext fun k => CharTwo.add_self_eq_zero (f₂₀ k)
        rw [add_assoc, hself, add_zero, zero_add] at h
        exact h.symm
      apply hne
      apply sVecAt_prop_inj hv.toValidOrth2fQuad hF one_ne_zero
      rw [he2_vec, hf20_vec, hf_eq, one_smul]
    have hQadd : d.qs'.Q (e₂ + f₂₀) = 0 := by
      rw [d.qs'.polar, hsp0.2.2.2, hsp1.2.2.2, hB0, add_zero, add_zero]
    have h00_nz : d.hypUnsplit (0, 0, e₂ + f₂₀) ≠ 0 := fun h0 =>
      he2f2_nz (d.hypUnsplit_inj (h0.trans d.hypSplit.symm.map_zero.symm)).2.2
    have h00_Q : d.qs.Q (d.hypUnsplit (0, 0, e₂ + f₂₀)) = 0 := by
      rw [d.hypUnsplit_Q, zero_mul, zero_add]; exact hQadd
    obtain ⟨j, ⟨μ, hμ, hj_vec⟩⟩ := sRepOfVec hv.toValidOrth2fQuad hF _ h00_nz h00_Q
    have hj_sp : j.1 ∈ sPrime := by
      simp only [sPrime, sPrimeIndices, List.mem_filter, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      refine ⟨j.2, ?_, ?_⟩
      · have hB : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp j) = 0 := by
          change d.qs.B d.e₁ (sVecAt inp j) = 0
          rw [hj_vec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
        have he : inp.sReps.getD d.ie (fun _ => inp.ops.zero) = inp.sReps[d.ie]'d.hie := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem d.hie, Option.getD_some]
        have hj' : inp.sReps.getD j.1 (fun _ => inp.ops.zero) = inp.sReps[j.1]'j.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2, Option.getD_some]
        rw [he, hj']
        exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).1 hB
      · have hBf1 : d.qs.B d.f₁ (sVecAt inp j) = 0 := by
          rw [hj_vec, d.qs.B_smul_right]
          have hB : d.qs.B d.f₁ (d.hypUnsplit (0, 0, e₂ + f₂₀)) = 0 := by
            have hB0e : d.qs'.B 0 (e₂ + f₂₀) = 0 := by
              simpa using d.qs'.B_smul_left 0 (e₂ + f₂₀) (e₂ + f₂₀)
            rw [hf1_eq_u, d.hypUnsplit_B, hB0e]; ring
          rw [hB, mul_zero]
        have hBf0 : d.qs.B (sVecAt inp ⟨d.jf, d.hjf⟩) (sVecAt inp j) = 0 := by
          change d.qs.B d.f₀ (sVecAt inp j) = 0
          change d.qs.B (d.β⁻¹ • d.f₀) (sVecAt inp j) = 0 at hBf1
          rw [d.qs.B_smul_left] at hBf1
          exact (mul_eq_zero.1 hBf1).resolve_left (inv_ne_zero d.β_ne_zero)
        have hf : inp.sReps.getD d.jf (fun _ => inp.ops.zero) = inp.sReps[d.jf]'d.hjf := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem d.hjf, Option.getD_some]
        have hj' : inp.sReps.getD j.1 (fun _ => inp.ops.zero) = inp.sReps[j.1]'j.2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2, Option.getD_some]
        rw [hf, hj']
        exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).1 hBf0
    have hmem2 : j.1 = p0N ∨ j.1 = p1N := by
      have hj_list : j.1 ∈ [p0N, p1N] := by
        have hs_eq : sPrime = [p0N, p1N] :=
          List.ext_getElem (by rw [hsPrime_len2]; rfl) fun k hk1 hk2 => by
            rcases k with _ | _ | k
            · rfl
            · rfl
            · omega
        rwa [hs_eq] at hj_sp
      simpa using hj_list
    rcases hmem2 with h0 | h1
    · have hj_eq : j = p₀Idx := Fin.ext h0
      rw [hj_eq, he2_vec, d.hypUnsplit_smul, mul_zero] at hj_vec
      have hinv := (d.hypUnsplit_inj hj_vec).2.2
      have hrel : (1 + μ) • e₂ = μ • f₂₀ := by
        have hsub0 := congrArg (· + μ • e₂) hinv
        have hself : μ • e₂ + μ • e₂ = 0 := funext fun k => CharTwo.add_self_eq_zero ((μ • e₂) k)
        rw [smul_add, add_comm (μ • e₂) (μ • f₂₀), add_assoc, hself, add_zero] at hsub0
        rw [add_smul, one_smul, hsub0]
      by_cases h1μ : 1 + μ = 0
      · rw [h1μ, zero_smul] at hrel
        exact hsp1.2.2.1 ((smul_eq_zero.1 hrel.symm).resolve_left hμ)
      · have hscale : f₂₀ = (μ⁻¹ * (1 + μ)) • e₂ := by
          have := congrArg (μ⁻¹ • ·) hrel
          rw [smul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul] at this
          exact this.symm
        have hprop : sVecAt inp p₁Idx = (μ⁻¹ * (1 + μ)) • sVecAt inp p₀Idx := by
          rw [hf20_vec, he2_vec, d.hypUnsplit_smul, mul_zero, hscale]
        exact hne.symm (sVecAt_prop_inj hv.toValidOrth2fQuad hF (mul_ne_zero (inv_ne_zero hμ) h1μ) hprop)
    · have hj_eq : j = p₁Idx := Fin.ext h1
      rw [hj_eq, hf20_vec, d.hypUnsplit_smul, mul_zero] at hj_vec
      have hinv := (d.hypUnsplit_inj hj_vec).2.2
      have hrel : (1 + μ) • f₂₀ = μ • e₂ := by
        have hsub0 := congrArg (· + μ • f₂₀) hinv
        have hself : μ • f₂₀ + μ • f₂₀ = 0 := funext fun k => CharTwo.add_self_eq_zero ((μ • f₂₀) k)
        rw [smul_add, add_assoc, hself, add_zero] at hsub0
        rw [add_smul, one_smul, hsub0]
      by_cases h1μ : 1 + μ = 0
      · rw [h1μ, zero_smul] at hrel
        exact hsp0.2.2.1 ((smul_eq_zero.1 hrel.symm).resolve_left hμ)
      · have hscale : e₂ = (μ⁻¹ * (1 + μ)) • f₂₀ := by
          have := congrArg (μ⁻¹ • ·) hrel
          rw [smul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul] at this
          exact this.symm
        have hprop : sVecAt inp p₀Idx = (μ⁻¹ * (1 + μ)) • sVecAt inp p₁Idx := by
          rw [he2_vec, hf20_vec, d.hypUnsplit_smul, mul_zero, hscale]
        exact hne (sVecAt_prop_inj hv.toValidOrth2fQuad hF (mul_ne_zero (inv_ne_zero hμ) h1μ) hprop)
  let f₂ := (d.qs'.B e₂ f₂₀)⁻¹ • f₂₀
  have he2f2_B : d.qs'.B e₂ f₂ = 1 := by
    rw [d.qs'.B_smul_right, inv_mul_cancel₀ hB2_ne]
  have hf2_Q : d.qs'.Q f₂ = 0 := by
    rw [d.qs'.Q_smul, hsp1.2.2.2, mul_zero]
  have hf2_def : ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ sVecAt inp p₁Idx = c • d.hypUnsplit (0, 0, f₂) := by
    refine ⟨d.qs'.B e₂ f₂₀, hB2_ne, ?_⟩
    rw [hf20_vec, d.hypUnsplit_smul, mul_zero]
    congr 1; simp [f₂, smul_smul, mul_inv_cancel₀ hB2_ne]
  let φV2 : F2qCarrier inp.ops × F2qCarrier inp.ops →ₗ[F2qCarrier inp.ops]
      (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :=
    { toFun := fun p => p.1 • e₂ + p.2 • f₂
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul,
          RingHom.id_apply] }
  have hφ_inj : Function.Injective φV2 := fun p₁ p₂ h => by
    have heq : (p₁.1 - p₂.1) • e₂ + (p₁.2 - p₂.2) • f₂ = 0 := by
      dsimp only [φV2, LinearMap.coe_mk, AddHom.coe_mk] at h
      have h1 := congrArg (· - (p₂.1 • e₂ + p₂.2 • f₂)) h
      rw [sub_self] at h1
      rw [← h1]
      ext k; dsimp; ring
    have ha : p₁.1 - p₂.1 = 0 := by
      have hB := congrArg (fun v => d.qs'.B v f₂) heq
      have hz : d.qs'.B 0 f₂ = 0 := by simpa using d.qs'.B_smul_left 0 e₂ f₂
      rw [d.qs'.B_add_left, d.qs'.B_smul_left, d.qs'.B_smul_left, he2f2_B, d.qs'.B_self,
        mul_one, mul_zero, add_zero, hz] at hB
      exact hB
    have hb : p₁.2 - p₂.2 = 0 := by
      have hB := congrArg (fun v => d.qs'.B e₂ v) heq
      have hz : d.qs'.B e₂ 0 = 0 := by simpa using d.qs'.B_smul_right 0 e₂ f₂
      rw [d.qs'.B_add_right, d.qs'.B_smul_right, d.qs'.B_smul_right, d.qs'.B_self,
        he2f2_B, mul_zero, mul_one, zero_add, hz] at hB
      exact hB
    exact Prod.ext (sub_eq_zero.1 ha) (sub_eq_zero.1 hb)
  have hφ_bij : Function.Bijective φV2 :=
    (Fintype.bijective_iff_injective_and_card φV2).2
      ⟨hφ_inj, by simp [Fintype.card_prod, Fintype.card_fun, hm2]; ring⟩
  let eV2 := (LinearEquiv.ofBijective φV2 hφ_bij).symm
  have heV2_symm : ∀ a b, eV2.symm (a, b) = a • e₂ + b • f₂ := fun a b => rfl
  have heV2_Q : ∀ a b, d.qs'.Q (a • e₂ + b • f₂) = a * b := fun a b => by
    rw [d.qs'.polar, d.qs'.Q_smul, d.qs'.Q_smul, hsp0.2.2.2, hf2_Q, mul_zero, mul_zero,
      zero_add, zero_add, d.qs'.B_smul_left, d.qs'.B_smul_right, he2f2_B, mul_one]
  have heV2_B : ∀ a₁ b₁ a₂ b₂,
      d.qs'.B (a₁ • e₂ + b₁ • f₂) (a₂ • e₂ + b₂ • f₂) = a₁ * b₂ + b₁ * a₂ := fun a₁ b₁ a₂ b₂ => by
    simp only [d.qs'.B_add_left, d.qs'.B_add_right, d.qs'.B_smul_left, d.qs'.B_smul_right,
      d.qs'.B_self, he2f2_B, d.qs'.B_symm f₂ e₂]
    ring
  let mkCone : ∀ (c : F2qCarrier inp.ops) (i : Fin 2),
      {s : Fin inp.sReps.length // ∃ lam : F2qCarrier inp.ops, lam ≠ 0 ∧
        sVecAt inp s = lam • d.hypUnsplit (c, 0, if i = 0 then e₂ else f₂)} := fun c i =>
    if hc : c = 0 then
      if hi : i = 0 then ⟨p₀Idx, 1, one_ne_zero, by rw [hc, hi, if_pos rfl, one_smul]; exact he2_vec⟩
      else ⟨p₁Idx, d.qs'.B e₂ f₂₀, hB2_ne, by
        rw [hc, if_neg hi, hf20_vec, d.hypUnsplit_smul, mul_zero]
        congr 1; simp [f₂, smul_smul, mul_inv_cancel₀ hB2_ne]⟩
    else by
      have hv_nz : d.hypUnsplit (c, 0, if i = 0 then e₂ else f₂) ≠ 0 := fun h0 => by
        have h := (d.hypUnsplit_inj (h0.trans d.hypSplit.symm.map_zero.symm)).1
        exact hc h
      have hv_Q : d.qs.Q (d.hypUnsplit (c, 0, if i = 0 then e₂ else f₂)) = 0 := by
        rw [d.hypUnsplit_Q, mul_zero, zero_add]
        split_ifs
        · exact hsp0.2.2.2
        · exact hf2_Q
      exact ⟨(sRepOfVec hv.toValidOrth2fQuad hF _ hv_nz hv_Q).1,
        (sRepOfVec hv.toValidOrth2fQuad hF _ hv_nz hv_Q).2⟩
  have hcone_00 : (mkCone 0 0).1 = p₀Idx := by simp [mkCone]
  have hcone_01 : (mkCone 0 1).1 = p₁Idx := by simp [mkCone]
  have hcone_not_out : ∀ c i, ¬ d.sOutPred (mkCone c i).1 := fun c i => by
    rcases (mkCone c i).2 with ⟨lam, _, hvec⟩
    rw [HypSplitData.sOutPred, hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
    exact not_not.2 rfl
  let fwd : Unit ⊕ (F2qCarrier inp.ops × Fin 2) ⊕ (F2qCarrier inp.ops × F2qCarrier inp.ops) →
      Fin inp.sReps.length
    | .inl () => ⟨d.ie, d.hie⟩
    | .inr (.inl (c, i)) => (mkCone c i).1
    | .inr (.inr (a, b)) => d.sOutPoint (a • e₂ + b • f₂)
  have hfwd_inj : Function.Injective fwd := by
    intro x y hxy
    rcases x with ⟨⟩ | ⟨⟨c₁, i₁⟩ | ⟨a₁, b₁⟩⟩ <;> rcases y with ⟨⟩ | ⟨⟨c₂, i₂⟩ | ⟨a₂, b₂⟩⟩
    · rfl
    · exfalso
      rcases (mkCone c₂ i₂).2 with ⟨lam, hlam, hv⟩
      change (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) = (mkCone c₂ i₂).1 at hxy
      rw [← hxy] at hv
      change d.e₁ = _ at hv
      rw [he1_eq_u, d.hypUnsplit_smul] at hv
      have h0 := (d.hypUnsplit_inj hv).2.2.symm
      rw [smul_eq_zero] at h0
      have hv_nz : (if i₂ = 0 then e₂ else f₂) ≠ 0 := by
        split_ifs
        · exact hsp0.2.2.1
        · exact smul_ne_zero (inv_ne_zero hB2_ne) hsp1.2.2.1
      exact hv_nz (h0.resolve_left hlam)
    · exfalso; have h1 : d.sOutPred ⟨d.ie, d.hie⟩ := by
        change d.sOutPred (fwd (.inl ())); rw [hxy]; exact d.sOutPoint_sOutPred _
      exact d.e1_not_sOutPred h1
    · exfalso
      rcases (mkCone c₁ i₁).2 with ⟨lam, hlam, hv⟩
      change (mkCone c₁ i₁).1 = ⟨d.ie, d.hie⟩ at hxy
      rw [hxy] at hv
      change d.e₁ = _ at hv
      rw [he1_eq_u, d.hypUnsplit_smul] at hv
      have h0 := (d.hypUnsplit_inj hv).2.2.symm
      rw [smul_eq_zero] at h0
      have hv_nz : (if i₁ = 0 then e₂ else f₂) ≠ 0 := by
        split_ifs
        · exact hsp0.2.2.1
        · exact smul_ne_zero (inv_ne_zero hB2_ne) hsp1.2.2.1
      exact hv_nz (h0.resolve_left hlam)
    · rcases (mkCone c₁ i₁).2 with ⟨lam₁, hlam₁, hv₁⟩
      rcases (mkCone c₂ i₂).2 with ⟨lam₂, hlam₂, hv₂⟩
      change (mkCone c₁ i₁).1 = (mkCone c₂ i₂).1 at hxy
      rw [hxy, hv₂, d.hypUnsplit_smul, d.hypUnsplit_smul] at hv₁
      obtain ⟨hc_eq, _, hv_eq⟩ := d.hypUnsplit_inj hv₁
      have hi_eq : i₁ = i₂ := by
        by_contra hne_i
        have hB : d.qs'.B (lam₁ • (if i₁ = 0 then e₂ else f₂))
            (if i₂ = 0 then e₂ else f₂) = 0 := by
          rw [← hv_eq, d.qs'.B_smul_left, d.qs'.B_self, mul_zero]
        rw [d.qs'.B_smul_left] at hB
        rcases mul_eq_zero.1 hB with h0 | h0
        · exact hlam₁ h0
        · fin_cases i₁ <;> fin_cases i₂
          · exact absurd rfl hne_i
          · change d.qs'.B e₂ f₂ = 0 at h0; rw [he2f2_B] at h0; exact one_ne_zero h0
          · change d.qs'.B f₂ e₂ = 0 at h0; rw [d.qs'.B_symm, he2f2_B] at h0
            exact one_ne_zero h0
          · exact absurd rfl hne_i
      subst hi_eq
      have hlam_eq : lam₁ = lam₂ := by
        have hv_nz : (if i₁ = 0 then e₂ else f₂) ≠ 0 := by
          split_ifs
          · exact hsp0.2.2.1
          · exact smul_ne_zero (inv_ne_zero hB2_ne) hsp1.2.2.1
        have hsub0 : (lam₂ - lam₁) • (if i₁ = 0 then e₂ else f₂) = 0 := by
          rw [sub_smul, hv_eq, sub_self]
        exact (sub_eq_zero.1 ((smul_eq_zero.1 hsub0).resolve_right hv_nz)).symm
      subst hlam_eq
      have hc_eq' : c₁ = c₂ := (mul_left_cancel₀ hlam₁ hc_eq).symm
      rw [hc_eq']
    · exfalso; exact hcone_not_out c₁ i₁ (by
        change (mkCone c₁ i₁).1 = d.sOutPoint _ at hxy; rw [hxy]; exact d.sOutPoint_sOutPred _)
    · exfalso; exact d.e1_not_sOutPred (by
        change d.sOutPoint _ = ⟨d.ie, d.hie⟩ at hxy; rw [← hxy]; exact d.sOutPoint_sOutPred _)
    · exfalso; exact hcone_not_out c₂ i₂ (by
        change d.sOutPoint _ = (mkCone c₂ i₂).1 at hxy; rw [← hxy]; exact d.sOutPoint_sOutPred _)
    · have hvec_eq := d.sOutEquiv.symm.injective (Subtype.ext (by
        change d.sOutPoint (a₁ • e₂ + b₁ • f₂) = d.sOutPoint (a₂ • e₂ + b₂ • f₂) at hxy
        exact hxy))
      have hvec_eq' : φV2 (a₁, b₁) = φV2 (a₂, b₂) := hvec_eq
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 (hφ_inj hvec_eq')
      dsimp only at ha hb
      rw [ha, hb]
  have hfwd_bij : Function.Bijective fwd :=
    (Fintype.bijective_iff_injective_and_card fwd).2 ⟨hfwd_inj, by
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
        f2qCarrier_card, o4p_sCard_eq hv hm2 hε]
      ring⟩
  let sEquiv4 := (Equiv.ofBijective fwd hfwd_bij).symm
  have hs4_e1 : sEquiv4.symm (.inl ()) = ⟨d.ie, d.hie⟩ := rfl
  have hs4_cone : ∀ c i, sEquiv4.symm (.inr (.inl (c, i))) = (mkCone c i).1 := fun _ _ => rfl
  have hs4_out : ∀ a b, sEquiv4.symm (.inr (.inr (a, b))) = d.sOutPoint (a • e₂ + b • f₂) :=
    fun _ _ => rfl
  refine
    { p₀Idx := p₀Idx
      p₁Idx := p₁Idx
      hp₀_eq := hp₀_eq
      hp₀_sPrime := hp0_mem
      hp₁_sPrime := hp1_mem
      hne := hne
      e₂ := e₂
      f₂ := f₂
      he₂_def := ⟨1, one_ne_zero, by rw [one_smul]; exact he2_vec⟩
      hf₂_def := hf2_def
      he₂_Q := hsp0.2.2.2
      hf₂_Q := hf2_Q
      he₂f₂_B := he2f2_B
      eV2 := eV2
      heV2_symm := heV2_symm
      heV2_Q := heV2_Q
      heV2_B := heV2_B
      conePt := fun c i => (mkCone c i).1
      hconePt_00 := hcone_00
      hconePt_01 := hcone_01
      hconePt_prop := fun c i => (mkCone c i).2
      hconePt_not_out := hcone_not_out
      sEquiv4 := sEquiv4
      hsEquiv4_e1 := hs4_e1
      hsEquiv4_cone := hs4_cone
      hsEquiv4_out := hs4_out }

end O4pCoords

section O4pEigenAndKer

lemma o4p_adj_iff {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (s t : Fin inp.sReps.length) :
    adjSMat inp s t = if s ≠ t ∧ d.qs.B (sVecAt inp s) (sVecAt inp t) = 0 then 1 else 0 := by
  rw [adjSMat, Matrix.of_apply, buildAdjSInt_entry]
  have hBiff : evalPolarF2q inp.ops inp.qMat inp.sReps[s] inp.sReps[t] = inp.ops.zero ↔
      d.qs.B (sVecAt inp s) (sVecAt inp t) = 0 :=
    (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).symm
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.1, hBiff.1 h1.2⟩ h2
  · exact absurd ⟨h2.1, hBiff.2 h2.2⟩ h1
  · rfl

noncomputable def o4pG0 {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) : Fin inp.sReps.length → ℂ :=
  fun s => match cd.sEquiv4 s with
    | .inl () => 0
    | .inr (.inl (_, i)) => if i = 0 then 1 else -1
    | .inr (.inr _) => 0

lemma o4pG0_apply_cone {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) (c : F2qCarrier inp.ops) (i : Fin 2) :
    o4pG0 hv hF cd (cd.conePt c i) = if i = 0 then 1 else -1 := by
  have heq : cd.sEquiv4 (cd.conePt c i) = .inr (.inl (c, i)) := by
    rw [← cd.hsEquiv4_cone c i, cd.sEquiv4.apply_symm_apply]
  simp [o4pG0, heq]

lemma o4pG0_apply_e1 {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) :
    o4pG0 hv hF cd ⟨d.ie, d.hie⟩ = 0 := by
  have heq : cd.sEquiv4 ⟨d.ie, d.hie⟩ = .inl () := by
    rw [← cd.hsEquiv4_e1, cd.sEquiv4.apply_symm_apply]
  simp [o4pG0, heq]

lemma o4pG0_apply_out {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) (a b : F2qCarrier inp.ops) :
    o4pG0 hv hF cd (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = 0 := by
  have heq : cd.sEquiv4 (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = .inr (.inr (a, b)) := by
    rw [← cd.hsEquiv4_out a b, cd.sEquiv4.apply_symm_apply]
  simp [o4pG0, heq]

lemma o4pG0_mem_range_PS {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) :
    o4pG0 hv hF cd ∈ LinearMap.range (o4pPSMat inp).toLin' := by
  apply o4p_mem_range_PS_of_adj hv hm2 hε
  · ext s
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1]
    simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, o4pG0_apply_e1, o4pG0_apply_out, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, o4pG0_apply_cone]
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    obtain ⟨p, hp⟩ := cd.sEquiv4.symm.surjective s
    rw [← hp]
    rcases p with ⟨⟩ | ⟨⟨c₀, i₀⟩ | ⟨a₀, b₀⟩⟩
    · rw [cd.hsEquiv4_e1, Pi.smul_apply, smul_eq_mul, o4pG0_apply_e1, mul_zero]
      have h0 : ∀ i c, adjSMat inp ⟨d.ie, d.hie⟩ (cd.conePt c i) = 1 := fun i c => by
        rw [o4p_adj_iff hv hF d]
        rcases cd.hconePt_prop c i with ⟨lam, _, hvec⟩
        have hB : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp (cd.conePt c i)) = 0 := by
          rw [hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
        have hne : (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ cd.conePt c i := fun h => by
          rw [← cd.hsEquiv4_e1, ← cd.hsEquiv4_cone c i] at h
          have := cd.sEquiv4.symm.injective h; simp at this
        exact if_pos ⟨hne, hB⟩
      simp [h0]
    · rw [cd.hsEquiv4_cone, Pi.smul_apply, smul_eq_mul, o4pG0_apply_cone]
      have hB_cone : ∀ c i, adjSMat inp (cd.conePt c₀ i₀) (cd.conePt c i) =
          if c ≠ c₀ ∧ i = i₀ then 1 else 0 := fun c i => by
        rw [o4p_adj_iff hv hF d]
        rcases cd.hconePt_prop c₀ i₀ with ⟨lam₀, hlam₀, hv₀⟩
        rcases cd.hconePt_prop c i with ⟨lam, hlam, hv₁⟩
        have hne_iff : cd.conePt c₀ i₀ ≠ cd.conePt c i ↔ c ≠ c₀ ∨ i ≠ i₀ := by
          rw [← cd.hsEquiv4_cone c₀ i₀, ← cd.hsEquiv4_cone c i, ne_eq,
            cd.sEquiv4.symm.injective.eq_iff]
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, not_and_or, ne_eq, eq_comm]
        have hB_iff : d.qs.B (sVecAt inp (cd.conePt c₀ i₀)) (sVecAt inp (cd.conePt c i)) = 0 ↔
            i = i₀ := by
          rw [hv₀, hv₁, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero,
            mul_eq_zero]
          simp only [hlam₀, hlam, false_or]
          fin_cases i₀ <;> fin_cases i <;>
            simp [d.qs'.B_self, cd.he₂f₂_B, d.qs'.B_symm cd.f₂ cd.e₂]
        have hcond : cd.conePt c₀ i₀ ≠ cd.conePt c i ∧
            d.qs.B (sVecAt inp (cd.conePt c₀ i₀)) (sVecAt inp (cd.conePt c i)) = 0 ↔
            c ≠ c₀ ∧ i = i₀ := by
          rw [hne_iff, hB_iff]; tauto
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hcond.1 h1) h2
        · exact absurd (hcond.2 h2) h1
        · rfl
      simp_rw [hB_cone]
      have hcard_er : (Finset.univ.filter fun c : F2qCarrier inp.ops => c ≠ c₀).card = inp.q - 1 := by
        rw [show (Finset.univ.filter fun c : F2qCarrier inp.ops => c ≠ c₀) = Finset.univ.erase c₀ from by
          ext c; simp [ne_comm]]
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, f2qCarrier_card]
      have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
      fin_cases i₀ <;>
        simp [Finset.sum_ite, Finset.filter_ne', f2qCarrier_card, Nat.cast_sub hq1]
    · rw [cd.hsEquiv4_out, Pi.smul_apply, smul_eq_mul, o4pG0_apply_out, mul_zero]
      have hB_out : ∀ c i, adjSMat inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)) (cd.conePt c i) =
          if (i = 0 ∧ c = b₀) ∨ (i = 1 ∧ c = a₀) then 1 else 0 := fun c i => by
        rw [o4p_adj_iff hv hF d]
        rcases cd.hconePt_prop c i with ⟨lam, hlam, hvc⟩
        rcases d.sOutPoint_prop (a₀ • cd.e₂ + b₀ • cd.f₂) with ⟨μ, hμ, hvo⟩
        have hne : d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂) ≠ cd.conePt c i := fun h =>
          cd.hconePt_not_out c i (h ▸ d.sOutPoint_sOutPred _)
        have hB : d.qs.B (sVecAt inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)))
            (sVecAt inp (cd.conePt c i)) = 0 ↔ (i = 0 ∧ c = b₀) ∨ (i = 1 ∧ c = a₀) := by
          rw [hvo, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero,
            mul_eq_zero]
          simp only [hμ, hlam, false_or]
          have hce : ∀ x y : F2qCarrier inp.ops, x + y = 0 ↔ x = y := fun x y => by
            rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
          fin_cases i
          · simp only [Fin.zero_eta, ↓reduceIte, Fin.reduceEq, true_and, false_and, or_false]
            have hBe := cd.heV2_B a₀ b₀ 1 0
            simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one, zero_add] at hBe
            rw [mul_zero, mul_one, zero_add, hBe]; exact hce c b₀
          · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, true_and, false_and, false_or]
            have hBf := cd.heV2_B a₀ b₀ 0 1
            simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, add_zero] at hBf
            rw [mul_zero, mul_one, zero_add, hBf]; exact hce c a₀
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hB.1 h1.2) h2
        · exact absurd ⟨hne, hB.2 h2⟩ h1
        · rfl
      simp_rw [hB_out]
      rw [Finset.sum_add_distrib]
      simp only [Fin.reduceEq, true_and, false_and, or_false, false_or,
        ↓reduceIte, ite_mul, one_mul, mul_one, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      ring
  · rw [← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1]
    simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, o4pG0_apply_e1, o4pG0_apply_out, o4pG0_apply_cone]
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    simp

noncomputable def o4pPhi0 {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) : Fin inp.sReps.length → ℂ :=
  fun s => match cd.sEquiv4 s with
    | .inl () => ((inp.q : ℂ) - 1) ^ 2
    | .inr (.inl _) => -((inp.q : ℂ) - 1)
    | .inr (.inr _) => 0

lemma o4pPhi0_mem_ker_PS {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d) :
    o4pPhi0 hv hF cd ∈ LinearMap.ker (o4pPSMat inp).toLin' := by
  refine o4p_mem_ker_PS_of_adj hv hm2 hε (κ := -2 * ((inp.q : ℂ) - 1)) ?_
  ext s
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
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1]
  simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out, he1, hcone, hout, mul_zero, Finset.sum_const_zero,
    add_zero]
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_two]
  obtain ⟨p, hp⟩ := cd.sEquiv4.symm.surjective s
  rw [← hp]
  rcases p with ⟨⟩ | ⟨⟨c₀, i₀⟩ | ⟨a₀, b₀⟩⟩
  · rw [cd.hsEquiv4_e1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      he1, o4p_adj_iff hv hF d, if_neg (fun h => h.1 rfl), zero_mul, zero_add]
    have h1 : ∀ i c, adjSMat inp ⟨d.ie, d.hie⟩ (cd.conePt c i) = 1 := fun i c => by
      rw [o4p_adj_iff hv hF d]
      rcases cd.hconePt_prop c i with ⟨lam, _, hvec⟩
      have hB : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp (cd.conePt c i)) = 0 := by
        rw [hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
      have hne : (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ cd.conePt c i := fun h => by
        rw [← cd.hsEquiv4_e1, ← cd.hsEquiv4_cone c i] at h
        have := cd.sEquiv4.symm.injective h; simp at this
      exact if_pos ⟨hne, hB⟩
    simp only [h1, one_mul, Finset.sum_const, Finset.card_univ, f2qCarrier_card, nsmul_eq_mul]
    ring
  · rw [cd.hsEquiv4_cone, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hcone]
    have he1_c : adjSMat inp (cd.conePt c₀ i₀) ⟨d.ie, d.hie⟩ = 1 := by
      rw [o4p_adj_iff hv hF d]
      rcases cd.hconePt_prop c₀ i₀ with ⟨lam, _, hvec⟩
      have hB : d.qs.B (sVecAt inp (cd.conePt c₀ i₀)) (sVecAt inp ⟨d.ie, d.hie⟩) = 0 := by
        rw [d.qs.B_symm, hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
      have hne : cd.conePt c₀ i₀ ≠ ⟨d.ie, d.hie⟩ := fun h => by
        rw [← cd.hsEquiv4_cone c₀ i₀, ← cd.hsEquiv4_e1] at h
        have := cd.sEquiv4.symm.injective h; simp at this
      exact if_pos ⟨hne, hB⟩
    have hB_cone : ∀ c i, adjSMat inp (cd.conePt c₀ i₀) (cd.conePt c i) =
        if c ≠ c₀ ∧ i = i₀ then 1 else 0 := fun c i => by
      rw [o4p_adj_iff hv hF d]
      rcases cd.hconePt_prop c₀ i₀ with ⟨lam₀, hlam₀, hv₀⟩
      rcases cd.hconePt_prop c i with ⟨lam, hlam, hv₁⟩
      have hne_iff : cd.conePt c₀ i₀ ≠ cd.conePt c i ↔ c ≠ c₀ ∨ i ≠ i₀ := by
        rw [← cd.hsEquiv4_cone c₀ i₀, ← cd.hsEquiv4_cone c i, ne_eq,
          cd.sEquiv4.symm.injective.eq_iff]
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, not_and_or, ne_eq, eq_comm]
      have hB_iff : d.qs.B (sVecAt inp (cd.conePt c₀ i₀)) (sVecAt inp (cd.conePt c i)) = 0 ↔
          i = i₀ := by
        rw [hv₀, hv₁, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero,
          mul_eq_zero]
        simp only [hlam₀, hlam, false_or]
        fin_cases i₀ <;> fin_cases i <;>
          simp [d.qs'.B_self, cd.he₂f₂_B, d.qs'.B_symm cd.f₂ cd.e₂]
      have hcond : cd.conePt c₀ i₀ ≠ cd.conePt c i ∧
          d.qs.B (sVecAt inp (cd.conePt c₀ i₀)) (sVecAt inp (cd.conePt c i)) = 0 ↔
          c ≠ c₀ ∧ i = i₀ := by
        rw [hne_iff, hB_iff]; tauto
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hcond.1 h1) h2
      · exact absurd (hcond.2 h2) h1
      · rfl
    rw [he1_c, one_mul]
    simp_rw [hB_cone]
    have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
    fin_cases i₀
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.reduceEq, and_false, mul_neg,
        zero_mul, Finset.sum_const_zero, add_zero]
      simp [Finset.sum_ite, Finset.filter_ne', f2qCarrier_card, Nat.cast_sub hq1]
      ring
    · simp only [Fin.mk_one, Fin.reduceEq, and_false, ↓reduceIte, zero_mul,
        zero_add]
      simp [Finset.sum_ite, Finset.filter_ne', f2qCarrier_card, Nat.cast_sub hq1]
      ring
  · rw [cd.hsEquiv4_out, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hout]
    have he1_o : adjSMat inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)) ⟨d.ie, d.hie⟩ = 0 := by
      rw [o4p_adj_iff hv hF d]
      rcases d.sOutPoint_prop (a₀ • cd.e₂ + b₀ • cd.f₂) with ⟨μ, hμ, hvo⟩
      have hB : d.qs.B (sVecAt inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)))
          (sVecAt inp ⟨d.ie, d.hie⟩) ≠ 0 := by
        rw [d.qs.B_symm, hvo, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one]; exact hμ
      exact if_neg fun h => hB h.2
    have hB_out : ∀ c i, adjSMat inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)) (cd.conePt c i) =
        if (i = 0 ∧ c = b₀) ∨ (i = 1 ∧ c = a₀) then 1 else 0 := fun c i => by
      rw [o4p_adj_iff hv hF d]
      rcases cd.hconePt_prop c i with ⟨lam, hlam, hvc⟩
      rcases d.sOutPoint_prop (a₀ • cd.e₂ + b₀ • cd.f₂) with ⟨μ, hμ, hvo⟩
      have hne : d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂) ≠ cd.conePt c i := fun h =>
        cd.hconePt_not_out c i (h ▸ d.sOutPoint_sOutPred _)
      have hB : d.qs.B (sVecAt inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)))
          (sVecAt inp (cd.conePt c i)) = 0 ↔ (i = 0 ∧ c = b₀) ∨ (i = 1 ∧ c = a₀) := by
        rw [hvo, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero, mul_eq_zero]
        simp only [hμ, hlam, false_or]
        have hce : ∀ x y : F2qCarrier inp.ops, x + y = 0 ↔ x = y := fun x y => by
          rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
        fin_cases i
        · simp only [Fin.zero_eta, ↓reduceIte, Fin.reduceEq, true_and, false_and, or_false]
          have hBe := cd.heV2_B a₀ b₀ 1 0
          simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one, zero_add] at hBe
          rw [mul_zero, mul_one, zero_add, hBe]; exact hce c b₀
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, true_and, false_and, false_or]
          have hBf := cd.heV2_B a₀ b₀ 0 1
          simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, add_zero] at hBf
          rw [mul_zero, mul_one, zero_add, hBf]; exact hce c a₀
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hB.1 h1.2) h2
      · exact absurd ⟨hne, hB.2 h2⟩ h1
      · rfl
    rw [he1_o, zero_mul, zero_add]
    simp_rw [hB_out]
    rw [Finset.sum_add_distrib]
    simp only [Fin.reduceEq, ↓reduceIte, true_and, false_and, or_false, false_or,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    ring

end O4pEigenAndKer

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
