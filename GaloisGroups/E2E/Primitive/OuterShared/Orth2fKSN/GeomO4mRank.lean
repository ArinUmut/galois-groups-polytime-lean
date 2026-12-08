/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomKer

/-!
# `O⁻_4(q)` Inner Geometry, `F_k` Kernel Identity, and Three-Point Rank Bump

Supports the `O⁻_6(q)` (`m₀ = 3, ε = -1`) base-case closure in `GeomO6Minus`:
1. Exact cardinalities and dimensions for `m₀ = 3, ε = -1` and induced `d.inp'` (`m₀ = 2, ε = -1`).
2. Transvection fiber indicators `vFiber' p s'` and their `E_{θ'}`-projections `uVec' p s'`:
   `uVec' p p = 0` and the `(q² - 1) × (q² - 1)` Gram determinant `(q² - 1) I - (J - I) ≠ 0`.
3. `E_{θ'}(1_{F_k}) = 0` (`B'(w_*, w') = k`, `Tr(k⁻¹) = 0`) and `E_{θ'}(1_{B'=0, ≠ w_*}) = (q - 1) E_{θ'}(1_{w_*})`.
4. `Span{uVec' p s'} = R'` and the 3-point rank bump to `q²` (`o4m_three_point_rank_q2`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section O6mDimensions

variable {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
  {instF : Field (F2qCarrier inp.ops)} {hF : instF = F2qOps.toField inp.ops hv.hops}
  [CharP (F2qCarrier inp.ops) 2]

/-- Induced `m₀ = 2, ε = -1` input validity when `inp.m₀ = 3, inp.ε = -1`. -/
lemma o6m_hv' (d : HypSplitData inp hv hF) (hm3 : inp.m₀ = 3) :
    ValidOrth2fQuad d.inp' :=
  inducedHyperbolicSubInput_valid hv (by omega) d.hie d.hjf d.hBef_fin

lemma o6m_sCard' (d : HypSplitData inp hv hF) (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) :
    d.inp'.sReps.length = inp.q ^ 2 + 1 := by
  let hv' := o6m_hv' d hm3
  have hs := hv'.sReps_length_eq
  have hm' : d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  have he' : d.inp'.ε = -1 := by change inp.ε = -1; exact hε
  have hq' : d.inp'.q = inp.q := rfl
  have hcard_eq : orthSCard d.inp'.m₀ d.inp'.q d.inp'.ε = orthSCard 2 inp.q (-1) := by
    rw [hm', he', hq']
  rw [hcard_eq] at hs
  have hcard : orthSCard 2 inp.q (-1) = (inp.q : ℤ) ^ 2 + 1 := by
    have hmul := orthSCard_mul_sub_one 2 inp.q (-1) (Or.inr rfl) (by omega) hv.hq_ge2
    have hq1 : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
    apply mul_right_cancel₀ hq1
    calc orthSCard 2 inp.q (-1) * ((inp.q : ℤ) - 1)
        = ((inp.q : ℤ) ^ 2 - (-1 : ℤ)) * ((inp.q : ℤ) ^ (2 - 1) + (-1 : ℤ)) := hmul
      _ = ((inp.q : ℤ) ^ 2 + 1) * ((inp.q : ℤ) - 1) := by ring
  rw [hcard] at hs
  exact_mod_cast hs

lemma o6m_d0' (d : HypSplitData inp hv hF) (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) :
    (orthD0 d.inp'.m₀ inp.q inp.ε).toNat = inp.q ^ 2 + 1 := by
  have hm' : d.inp'.m₀ = 2 := by change inp.m₀ - 1 = 2; omega
  rw [hm', hε]
  have hmul := orthD0_mul_add_one 2 inp.q (-1) (Or.inr rfl) (by omega)
  have hq1 : (inp.q : ℤ) + 1 ≠ 0 := by have := hv.hq_ge2; omega
  have hZ : orthD0 2 inp.q (-1) = (inp.q : ℤ) ^ 2 + 1 := by
    apply mul_right_cancel₀ hq1
    rw [hmul]; ring
  rw [hZ]
  zify; rw [Int.toNat_of_nonneg (by positivity)]

lemma o6m_d0_add_dS (hv : ValidOrth2fQuad inp) (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) :
    (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat =
      inp.q ^ 4 + (inp.q ^ 2 + 1) := by
  rw [hm3, hε]
  have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
  have h1 := orthD0_mul_add_one 3 inp.q (-1) (Or.inr rfl) (by omega)
  have h2 := orthDS_mul_sq_sub_one 3 inp.q (-1) (Or.inr rfl) (by omega)
  have hq1 : (inp.q : ℤ) + 1 ≠ 0 := by omega
  have hqsq1 : (inp.q : ℤ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hd0 : orthD0 3 inp.q (-1) = ((inp.q : ℤ) ^ 2 + 1) * ((inp.q : ℤ) ^ 2 - inp.q + 1) := by
    apply mul_right_cancel₀ hq1
    rw [h1]; ring
  have hdS : orthDS 3 inp.q (-1) = (inp.q : ℤ) * ((inp.q : ℤ) ^ 2 - inp.q + 1) := by
    apply mul_right_cancel₀ hqsq1
    rw [h2]; ring
  have hsum : orthD0 3 inp.q (-1) + orthDS 3 inp.q (-1) = (inp.q : ℤ) ^ 4 + (inp.q : ℤ) ^ 2 + 1 := by
    rw [hd0, hdS]; ring
  have hquad : (0 : ℤ) ≤ (inp.q : ℤ) ^ 2 - inp.q + 1 := by nlinarith
  have hd0_nn : 0 ≤ orthD0 3 inp.q (-1) := by rw [hd0]; exact mul_nonneg (by positivity) hquad
  have hdS_nn : 0 ≤ orthDS 3 inp.q (-1) := by rw [hdS]; exact mul_nonneg (by omega) hquad
  have hto1 : ((orthD0 3 inp.q (-1)).toNat : ℤ) = orthD0 3 inp.q (-1) := Int.toNat_of_nonneg hd0_nn
  have hto2 : ((orthDS 3 inp.q (-1)).toNat : ℤ) = orthDS 3 inp.q (-1) := Int.toNat_of_nonneg hdS_nn
  zify; rw [hto1, hto2, hsum]; ring

lemma o6m_d0_sub_d0'_add_dS (d : HypSplitData inp hv hF) (hm3 : inp.m₀ = 3) (hε : inp.ε = -1) :
    (orthD0 inp.m₀ inp.q inp.ε).toNat - (orthD0 d.inp'.m₀ inp.q inp.ε).toNat +
      (orthDS inp.m₀ inp.q inp.ε).toNat = inp.q ^ 4 := by
  have hsum := o6m_d0_add_dS hv hm3 hε
  have hd0' := o6m_d0' d hm3 hε
  have hq2 : 2 ≤ inp.q := hv.hq_ge2
  have hle : (orthD0 d.inp'.m₀ inp.q inp.ε).toNat ≤ (orthD0 inp.m₀ inp.q inp.ε).toNat := by
    have hmul := orthD0_mul_add_one 3 inp.q (-1) (Or.inr rfl) (by omega)
    have hq1 : (inp.q : ℤ) + 1 ≠ 0 := by omega
    have hd0 : orthD0 3 inp.q (-1) = ((inp.q : ℤ) ^ 2 + 1) * ((inp.q : ℤ) ^ 2 - inp.q + 1) := by
      apply mul_right_cancel₀ hq1; rw [hmul]; ring
    have hd0_val : (orthD0 inp.m₀ inp.q inp.ε).toNat =
        (inp.q ^ 2 + 1) * (inp.q ^ 2 - inp.q + 1) := by
      have hquad : (0 : ℤ) ≤ (inp.q : ℤ) ^ 2 - inp.q + 1 := by nlinarith
      have hd0_nn : 0 ≤ orthD0 3 inp.q (-1) := by rw [hd0]; exact mul_nonneg (by positivity) hquad
      have hto := Int.toNat_of_nonneg hd0_nn
      have hqq : inp.q ≤ inp.q ^ 2 := by nlinarith
      rw [hm3, hε]; zify [hqq]; rw [hto, hd0]
    rw [hd0', hd0_val]
    nlinarith
  omega

end O6mDimensions

section O4mGeneral

variable {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
  [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
  [CharP (F2qCarrier inp'.ops) 2]
include hv' hF'

private lemma o4m_B_nondeg (a : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops)
    (h : ∀ v, (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B a v = 0) : a = 0 := by
  have hz : (0 : F2qCarrier inp'.ops) = ⟨inp'.ops.zero⟩ := f2q_zero_def' hv'.hops hF'
  have h0 := hv'.hB_nondeg a fun v => congrArg F2qCarrier.val ((h v).trans hz)
  funext k; exact (congrFun h0 k).trans hz.symm

omit instF' hF' [CharP (F2qCarrier inp'.ops) 2] in
lemma o4m_sCard_eq (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1) :
    inp'.sReps.length = inp'.q ^ 2 + 1 := by
  have hs := hv'.sReps_length_eq
  have hcard_eq : orthSCard inp'.m₀ inp'.q inp'.ε = orthSCard 2 inp'.q (-1) := by
    rw [hm2, hε]
  rw [hcard_eq] at hs
  have hcard : orthSCard 2 inp'.q (-1) = (inp'.q : ℤ) ^ 2 + 1 := by
    have hmul := orthSCard_mul_sub_one 2 inp'.q (-1) (Or.inr rfl) (by omega) hv'.hq_ge2
    have hq1 : (inp'.q : ℤ) - 1 ≠ 0 := by have := hv'.hq_ge2; omega
    apply mul_right_cancel₀ hq1
    calc orthSCard 2 inp'.q (-1) * ((inp'.q : ℤ) - 1)
        = ((inp'.q : ℤ) ^ 2 - (-1 : ℤ)) * ((inp'.q : ℤ) ^ (2 - 1) + (-1 : ℤ)) := hmul
      _ = ((inp'.q : ℤ) ^ 2 + 1) * ((inp'.q : ℤ) - 1) := by ring
  rw [hcard] at hs
  exact_mod_cast hs

/-- For `O⁻_4(q)`, any two distinct points of `S'` are non-orthogonal (`B'(p, s') ≠ 0`). -/
theorem o4m_B_ne_zero (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {p s' : Fin inp'.sReps.length} (hne : p ≠ s') :
    (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (sVecAt inp' p) (sVecAt inp' s') ≠ 0 := by
  intro hB0
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let up := sVecAt inp' p
  let us := sVecAt inp' s'
  have hup_Q : qs'.Q up = 0 := sVecAt_Q hv' hF' p
  have hus_Q : qs'.Q us = 0 := sVecAt_Q hv' hF' s'
  have hup_nz : up ≠ 0 := sVecAt_ne_zero hv' hF' p
  have hus_nz : us ≠ 0 := sVecAt_ne_zero hv' hF' s'
  have hnot_col : ¬ ∃ c : F2qCarrier inp'.ops, us = c • up := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 => hus_nz (by rw [hc, h0, zero_smul])
    exact hne (sVecAt_prop_inj hv' hF' hc0 hc).symm
  have hnot0 : ¬ (∀ v, qs'.B up v = 0) := fun h => hup_nz (o4m_B_nondeg hv' hF' up h)
  push Not at hnot0
  obtain ⟨f₀, hf₀⟩ := hnot0
  let f₀' := (qs'.B up f₀)⁻¹ • f₀
  have hf₀'_B : qs'.B up f₀' = 1 := by
    change qs'.B up ((qs'.B up f₀)⁻¹ • f₀) = 1
    rw [qs'.B_smul_right, inv_mul_cancel₀ hf₀]
  let f₁ := f₀' + qs'.Q f₀' • up
  have hf₁_B : qs'.B up f₁ = 1 := by
    rw [qs'.B_add_right, hf₀'_B, qs'.B_smul_right, qs'.B_self, mul_zero, add_zero]
  have hf₁_Q : qs'.Q f₁ = 0 := by
    rw [qs'.polar, qs'.Q_smul, qs'.Q_smul, hup_Q, mul_zero, add_zero, qs'.B_smul_right,
      qs'.B_symm f₀' up, hf₀'_B, mul_one, CharTwo.add_self_eq_zero]
  have hQ0' := valid_Q0_card hv' hF'
  have hdim' : Module.finrank (F2qCarrier inp'.ops)
      (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) = 2 * inp'.m₀ := by simp
  obtain ⟨_, hQ0'', _⟩ :=
    hyperbolicPerp_Q0_card_exact qs' (by omega) hdim' hv'.hε hQ0' up f₁ hup_Q hf₁_Q hf₁_B
  have hQ0''_1 : (Nat.card {v'' : perpSubmodule qs' up f₁ // qs'.Q v''.1 = 0} : ℤ) = 1 := by
    rw [hQ0'', f2qCarrier_card, hm2, hε]
    norm_num
  let _instFSub : Fintype {v'' : perpSubmodule qs' up f₁ // qs'.Q v''.1 = 0} := Fintype.ofFinite _
  have hfc : Fintype.card {v'' : perpSubmodule qs' up f₁ // qs'.Q v''.1 = 0} = 1 := by
    have hz := hQ0''_1; rw [Nat.card_eq_fintype_card] at hz; omega
  have hsub : Subsingleton {v'' : perpSubmodule qs' up f₁ // qs'.Q v''.1 = 0} :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  let sp := hyperbolicSplitEquiv qs' up f₁ hup_Q hf₁_Q hf₁_B
  have hus_decomp : us = (sp us).1.1 • up + (sp us).1.2 • f₁ + (sp us).2.1 :=
    (sp.left_inv us).symm
  have hb0 : (sp us).1.2 = 0 := by
    have hB := congrArg (qs'.B up) hus_decomp
    rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
      qs'.B_self, hf₁_B, (sp us).2.2.1, mul_zero, mul_one, zero_add, add_zero] at hB
    rw [hB0] at hB
    exact hB.symm
  have hv''_Q : qs'.Q (sp us).2.1 = 0 := by
    have hQ := hyperbolicSplitEquiv_Q qs' up f₁ hup_Q hf₁_Q hf₁_B
      (sp us).1.1 (sp us).1.2 (sp us).2
    have hsp_eq : sp.symm (sp us) = us := sp.left_inv us
    change qs'.Q (sp.symm (sp us)) = _ at hQ
    rw [hsp_eq, hus_Q, hb0, mul_zero, zero_add] at hQ
    exact hQ.symm
  have hv''_0 : (sp us).2.1 = 0 := by
    have hsub_eq : (⟨(sp us).2, hv''_Q⟩ :
        {v'' : perpSubmodule qs' up f₁ // qs'.Q v''.1 = 0}) =
        ⟨0, by simpa using qs'.Q_smul 0 0⟩ := Subsingleton.elim _ _
    exact congrArg (fun x => x.1.1) hsub_eq
  apply hnot_col
  refine ⟨(sp us).1.1, ?_⟩
  have hcoe : ((sp us).2 : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) = 0 := hv''_0
  calc us = (sp us).1.1 • up + (sp us).1.2 • f₁ + ((sp us).2 : _) := hus_decomp
    _ = (sp us).1.1 • up := by rw [hb0, hcoe, zero_smul, add_zero, add_zero]

theorem o4mTransvAct'_prop (w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length)
    (s' : Fin inp'.sReps.length) :
    ∃ c : F2qCarrier inp'.ops, c ≠ 0 ∧
      sVecAt inp' (HypSplitData.ksnTransvAct inp' w' s') =
        c • (sVecAt inp' s' +
          (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
            (sVecAt inp' s') (n1VecAt inp' w') • n1VecAt inp' w') := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  have hproj := hv'.transvAct_proj w' s'
  obtain ⟨c, hc, hvec⟩ := (projEqB_iff hv'.hops hF' _ _).1 hproj
  have hq_pos : 0 < inp'.q := by have := hv'.hq_ge2; omega
  have hwQ1 : evalQuadF2q inp'.ops inp'.qMat (enumN1Vecs inp'.ops inp'.qMat)[w'] = inp'.ops.one :=
    (mem_enumN1Vecs_iff inp'.ops hq_pos).1 (List.getElem_mem w'.2)
  have htw := transvF2q_eq hv'.hops hF' (enumN1Vecs inp'.ops inp'.qMat)[w'] inp'.sReps[s'] hwQ1
  have hwQ : qs'.Q (n1VecAt inp' w') = 1 := (n1Equiv hv' hF' w').2
  have htw_apply := qs'.transv_apply (n1VecAt inp' w') hwQ (sVecAt inp' s')
  refine ⟨c, hc, ?_⟩
  rw [← htw_apply]
  change (fun i => (⟨inp'.sReps[HypSplitData.ksnTransvAct inp' w' s'] i⟩ : F2qCarrier inp'.ops)) = _
  change (fun i => (⟨transvF2q inp'.ops inp'.qMat
      (enumN1Vecs inp'.ops inp'.qMat)[w'] inp'.sReps[s'] i⟩ : F2qCarrier inp'.ops)) = _ at htw
  rw [htw] at hvec
  exact hvec

theorem o4mTransvAct'_invol (w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length)
    (s' : Fin inp'.sReps.length) :
    HypSplitData.ksnTransvAct inp' w' (HypSplitData.ksnTransvAct inp' w' s') = s' := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  rcases o4mTransvAct'_prop hv' hF' w' s' with ⟨c₁, hc₁, h1⟩
  rcases o4mTransvAct'_prop hv' hF' w' (HypSplitData.ksnTransvAct inp' w' s') with ⟨c₂, hc₂, h2⟩
  have hvec : sVecAt inp' (HypSplitData.ksnTransvAct inp' w'
      (HypSplitData.ksnTransvAct inp' w' s')) = (c₂ * c₁) • sVecAt inp' s' := by
    rw [h2, h1, qs'.B_smul_left, qs'.B_add_left, qs'.B_smul_left, qs'.B_self, mul_zero, add_zero]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hz := CharTwo.add_self_eq_zero
      ((c₂ * c₁) * qs'.B (sVecAt inp' s') (n1VecAt inp' w') * n1VecAt inp' w' k)
    rw [← add_zero ((c₂ * c₁) * sVecAt inp' s' k), ← hz]
    ring
  exact sVecAt_prop_inj hv' hF' (mul_ne_zero hc₂ hc₁) hvec

theorem o4mTransvAct'_self_iff (w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length)
    (p : Fin inp'.sReps.length) :
    HypSplitData.ksnTransvAct inp' w' p = p ↔
      (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (sVecAt inp' p) (n1VecAt inp' w') = 0 := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  rcases o4mTransvAct'_prop hv' hF' w' p with ⟨c, hc, hvec⟩
  constructor
  · intro h
    rw [h] at hvec
    by_contra hB
    have hw_in : n1VecAt inp' w' =
        (c * qs'.B (sVecAt inp' p) (n1VecAt inp' w'))⁻¹ • ((1 + c) • sVecAt inp' p) := by
      have h0 : (c * qs'.B (sVecAt inp' p) (n1VecAt inp' w')) • n1VecAt inp' w' =
          (1 + c) • sVecAt inp' p := by
        funext k
        have hveck := congrFun hvec k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hveck ⊢
        have hadd := CharTwo.add_self_eq_zero (c * sVecAt inp' p k)
        rw [← add_zero (c * qs'.B (sVecAt inp' p) (n1VecAt inp' w') * n1VecAt inp' w' k), ← hadd]
        calc c * qs'.B (sVecAt inp' p) (n1VecAt inp' w') * n1VecAt inp' w' k +
              (c * sVecAt inp' p k + c * sVecAt inp' p k)
            = c * (sVecAt inp' p k + qs'.B (sVecAt inp' p) (n1VecAt inp' w') * n1VecAt inp' w' k) +
                c * sVecAt inp' p k := by ring
          _ = sVecAt inp' p k + c * sVecAt inp' p k := by rw [← hveck]
          _ = (1 + c) * sVecAt inp' p k := by ring
      rw [← h0, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hB), one_smul]
    have hwQ : qs'.Q (n1VecAt inp' w') = 1 := (n1Equiv hv' hF' w').2
    rw [hw_in, qs'.Q_smul, qs'.Q_smul, sVecAt_Q hv' hF' p, mul_zero, mul_zero] at hwQ
    exact one_ne_zero hwQ.symm
  · intro hB
    rw [hB, zero_smul, add_zero] at hvec
    exact sVecAt_prop_inj hv' hF' hc hvec

/-- Indicator vector on `N₁'` of `{w' | t'_{w'}(s') = p}`. -/
noncomputable def vFiber' (inp' : Orth2fGeomInput) (p s' : Fin inp'.sReps.length) :
    Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ :=
  fun w' => if HypSplitData.ksnTransvAct inp' w' s' = p then 1 else 0

/-- `E_{θ'}`-projection `u(p, s') = E_{θ'} *ᵥ vFiber' p s'`. -/
noncomputable def uVec' (inp' : Orth2fGeomInput) (α : ℂ) (p s' : Fin inp'.sReps.length) :
    Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ :=
  eThetaCMat inp' α *ᵥ vFiber' inp' p s'

omit hv' instF' hF' [CharP (F2qCarrier inp'.ops) 2] in
lemma uVec'_mem_range (α : ℂ) (p s' : Fin inp'.sReps.length) :
    uVec' inp' α p s' ∈ LinearMap.range (eThetaCMat inp' α).toLin' :=
  ⟨vFiber' inp' p s', rfl⟩

lemma vFiber'_symm (p s' : Fin inp'.sReps.length) :
    vFiber' inp' p s' = vFiber' inp' s' p := by
  ext w'
  simp only [vFiber']
  have hiff : HypSplitData.ksnTransvAct inp' w' s' = p ↔
      HypSplitData.ksnTransvAct inp' w' p = s' :=
    ⟨fun h => by rw [← h, o4mTransvAct'_invol hv' hF'],
     fun h => by rw [← h, o4mTransvAct'_invol hv' hF']⟩
  simp only [hiff]

lemma uVec'_symm (α : ℂ) (p s' : Fin inp'.sReps.length) :
    uVec' inp' α p s' = uVec' inp' α s' p := by
  rw [uVec', vFiber'_symm hv' hF', ← uVec']

lemma vFiber'_sum_eq_one (p : Fin inp'.sReps.length) :
    (∑ s' : Fin inp'.sReps.length, vFiber' inp' p s') = fun _ => 1 := by
  ext w'
  simp only [Finset.sum_apply]
  have hsum : (∑ s' : Fin inp'.sReps.length, vFiber' inp' p s' w') =
      ∑ s' : Fin inp'.sReps.length, if s' = HypSplitData.ksnTransvAct inp' w' p then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [vFiber'_symm hv' hF' p s', vFiber']
    simp only [eq_comm]
  rw [hsum, Finset.sum_ite_eq']
  simp

lemma uVec'_sum_eq_zero {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (p : Fin inp'.sReps.length) :
    ∑ s' : Fin inp'.sReps.length, uVec' inp' α p s' = 0 := by
  have h1 : (∑ s' : Fin inp'.sReps.length, uVec' inp' α p s') =
      eThetaCMat inp' α *ᵥ (∑ s' : Fin inp'.sReps.length, vFiber' inp' p s') := by
    ext w'
    simp only [Finset.sum_apply, uVec', Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1, vFiber'_sum_eq_one hv' hF' p]
  ext w'
  simpa [Matrix.mulVec, dotProduct, mul_one] using eThetaCMat_row_sum hv' hF' hp₀ hα w'

theorem eThetaVal_sum_eq_zero' (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0) :
    ∑ k : F2qCarrier inp'.ops, eThetaVal inp' hv' α hF' k = 0 := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  have hN1_ne : 0 < (enumN1Vecs inp'.ops inp'.qMat).length := by
    by_contra h0
    have hl : (enumN1Vecs inp'.ops inp'.qMat).length = 0 := by omega
    have hs := o4m_sCard_eq hv' hm2 hε
    have hq2 : 2 ≤ inp'.q := hv'.hq_ge2
    have hsp0 : 0 < inp'.sReps.length := by rw [hs]; positivity
    have hs1 : 1 < inp'.sReps.length := by rw [hs]; nlinarith
    let p₀ : Fin inp'.sReps.length := ⟨0, hsp0⟩
    let p₁ : Fin inp'.sReps.length := ⟨1, hs1⟩
    have hne : p₀ ≠ p₁ := by intro h; have := congrArg Fin.val h; norm_num [p₀, p₁] at this
    have hB := o4m_B_ne_zero hv' hF' hm2 hε hne
    let wv : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops :=
      sVecAt inp' p₀ + (qs'.B (sVecAt inp' p₀) (sVecAt inp' p₁))⁻¹ • sVecAt inp' p₁
    have hQ : qs'.Q wv = 1 := by
      rw [qs'.polar, sVecAt_Q hv' hF', qs'.Q_smul, sVecAt_Q hv' hF',
        mul_zero, zero_add, zero_add, qs'.B_smul_right, inv_mul_cancel₀ hB]
    let w_idx := (n1Equiv hv' hF').symm ⟨wv, hQ⟩
    let k_idx : ℕ := w_idx.1
    have hk_lt : k_idx < (enumN1Vecs inp'.ops inp'.qMat).length := w_idx.isLt
    rw [hl] at hk_lt
    omega
  let w₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length := ⟨0, hN1_ne⟩
  have hrow := eThetaCMat_row_sum hv' hF' hp₀ hα w₀
  have hentry : ∀ w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
      eThetaCMat inp' α w₀ w' =
        if w₀ = w' then ((inp'.q : ℂ) + 1)
        else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w')) := fun w' => by
    have he := buildEThetaInt_entry_eq hv' hF' hp₀ hα w₀ w'
    have hpow : (inp'.q : ℂ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
    rw [hpow, hε] at he
    simpa [sub_neg_eq_add] using he
  simp_rw [hentry] at hrow
  have hsplit : (∑ w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
      if w₀ = w' then ((inp'.q : ℂ) + 1)
      else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w'))) =
      ((inp'.q : ℂ) + 1) - eThetaVal inp' hv' α hF' 0 +
      ∑ w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
        eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w')) := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun w' => if w₀ = w' then ((inp'.q : ℂ) + 1)
          else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w')))
        (Finset.mem_univ w₀),
      ← Finset.add_sum_erase Finset.univ
        (fun w' => eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w')))
        (Finset.mem_univ w₀)]
    simp only [↓reduceIte, qs'.B_self]
    have her : (∑ w' ∈ Finset.univ.erase w₀,
        if w₀ = w' then ((inp'.q : ℂ) + 1)
        else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w'))) =
        ∑ w' ∈ Finset.univ.erase w₀,
          eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w')) :=
      Finset.sum_congr rfl fun w' hw' => by
        simp only [(Finset.ne_of_mem_erase hw').symm, ↓reduceIte]
    rw [her]; ring
  rw [hsplit] at hrow
  have hfib : (∑ w', eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w'))) =
      ∑ k : F2qCarrier inp'.ops,
        ((Nat.card {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops //
          qs'.Q v = 1 ∧ qs'.B (n1VecAt inp' w₀) v = k} : ℤ) : ℂ) *
          eThetaVal inp' hv' α hF' k := by
    have h1 := Finset.sum_fiberwise Finset.univ
      (fun w' => qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w'))
      (fun w' => eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w')))
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun w' hw' => by rw [(Finset.mem_filter.1 hw').2],
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    have heqv : {w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length //
        qs'.B (n1VecAt inp' w₀) (n1VecAt inp' w') = k} ≃
        {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops //
          qs'.Q v = 1 ∧ qs'.B (n1VecAt inp' w₀) v = k} :=
      { toFun := fun ⟨w', hw'⟩ => ⟨n1VecAt inp' w', (n1Equiv hv' hF' w').2, hw'⟩
        invFun := fun ⟨v, hvQ, hvB⟩ =>
          ⟨(n1Equiv hv' hF').symm ⟨v, hvQ⟩, by
            have h := congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply ⟨v, hvQ⟩)
            change n1VecAt inp' _ = v at h
            rw [h]; exact hvB⟩
        left_inv := fun ⟨w', _⟩ => Subtype.ext ((n1Equiv hv' hF').symm_apply_apply w')
        right_inv := fun ⟨v, hvQ, _⟩ => Subtype.ext
          (congrArg (Subtype.val :
              {u : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs'.Q u = 1} → _)
            ((n1Equiv hv' hF').apply_symm_apply ⟨v, hvQ⟩)) }
    have hc := Fintype.card_congr heqv
    rw [Fintype.card_subtype] at hc
    rw [Nat.card_eq_fintype_card, ← hc]
    norm_cast
  rw [hfib] at hrow
  have hQ0' := valid_Q0_card hv' hF'
  have hdim' : Module.finrank (F2qCarrier inp'.ops)
      (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) = 2 * inp'.m₀ := by simp
  have hB' := fun u hu => o4m_B_nondeg hv' hF' u hu
  have hw₀Q : qs'.Q (n1VecAt inp' w₀) = 1 := (n1Equiv hv' hF' w₀).2
  have hQ0_V' : (Nat.card {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs'.Q v = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp'.ops) : ℤ) ^ (2 * inp'.m₀ - 1) +
        inp'.ε * ((Fintype.card (F2qCarrier inp'.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp'.ops) : ℤ) ^ (inp'.m₀ - 1) := by
    simpa [f2qCarrier_card] using hQ0'
  have hterm : ∀ k : F2qCarrier inp'.ops,
      ((Nat.card {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops //
        qs'.Q v = 1 ∧ qs'.B (n1VecAt inp' w₀) v = k} : ℤ) : ℂ) *
        eThetaVal inp' hv' α hF' k =
      if k = 0 then (inp'.q : ℂ) ^ 2 * eThetaVal inp' hv' α hF' 0
      else ((inp'.q : ℂ) ^ 2 + (inp'.q : ℂ)) * eThetaVal inp' hv' α hF' k := fun k => by
    have hN1 := card_N1_B_fiber qs' hB' (by omega) hdim' hQ0_V' hw₀Q k
    have hpow1 : (inp'.q : ℤ) ^ (2 * inp'.m₀ - 2) = (inp'.q : ℤ) ^ 2 := by rw [hm2]
    have hpow2 : (inp'.q : ℤ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
    rw [f2qCarrier_card, hpow1, hpow2, hε] at hN1
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte] at hN1 ⊢; rw [hN1]; push_cast; rfl
    · simp only [hk0, ↓reduceIte]
      by_cases hz : eThetaVal inp' hv' α hF' k = 0
      · simp [hz]
      · have htr := eVal_ne_zero_imp_tr hv' hF' α hk0 hz
        rw [hN1, htr]
        simp only [hk0, ↓reduceIte]
        push_cast; ring
  simp_rw [hterm] at hrow
  have h0val : eThetaVal inp' hv' α hF' 0 = 1 := by
    unfold eThetaVal; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd rfl h]
    simp [hε]
  have hsum_k : ((inp'.q : ℂ) + 1) - eThetaVal inp' hv' α hF' 0 +
      (∑ k : F2qCarrier inp'.ops,
        if k = 0 then (inp'.q : ℂ) ^ 2 * eThetaVal inp' hv' α hF' 0
        else ((inp'.q : ℂ) ^ 2 + (inp'.q : ℂ)) * eThetaVal inp' hv' α hF' k) =
      ((inp'.q : ℂ) ^ 2 + (inp'.q : ℂ)) * ∑ k : F2qCarrier inp'.ops, eThetaVal inp' hv' α hF' k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp'.ops)),
      ← Finset.add_sum_erase Finset.univ (fun k => eThetaVal inp' hv' α hF' k) (Finset.mem_univ 0)]
    simp only [↓reduceIte, h0val, mul_one]
    have her : (∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops),
        if k = 0 then (inp'.q : ℂ) ^ 2
        else ((inp'.q : ℂ) ^ 2 + (inp'.q : ℂ)) * eThetaVal inp' hv' α hF' k) =
        ((inp'.q : ℂ) ^ 2 + (inp'.q : ℂ)) *
          ∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops), eThetaVal inp' hv' α hF' k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by
        simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]
    rw [her]; ring
  rw [hsum_k] at hrow
  have hne0 : ((inp'.q : ℂ) ^ 2 + (inp'.q : ℂ)) ≠ 0 := by
    have hq2 : (2 : ℂ) ≤ inp'.q := by exact_mod_cast hv'.hq_ge2
    positivity
  exact (mul_eq_zero.1 hrow).resolve_left hne0

omit [CharP (F2qCarrier inp'.ops) 2] in
private noncomputable def o4mN1PerpSplitBij
    (up f₁ : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops)
    (hup_Q : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q up = 0)
    (hf₁_Q : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q f₁ = 0)
    (hf₁_B : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B up f₁ = 1) :
    {w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length //
      (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B up (n1VecAt inp' w') = 0} ≃
      F2qCarrier inp'.ops ×
        {z : perpSubmodule (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF') up f₁ //
          (restrictQuadSpace (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF')
            (perpSubmodule (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF') up f₁)).Q z = 1} :=
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let sp := hyperbolicSplitEquiv qs' up f₁ hup_Q hf₁_Q hf₁_B
  { toFun := fun ⟨w', hw'⟩ =>
      let p_sp := sp (n1VecAt inp' w')
      have hw_dec : n1VecAt inp' w' = p_sp.1.1 • up + p_sp.1.2 • f₁ + p_sp.2.1 :=
        (sp.left_inv _).symm
      have hb0 : p_sp.1.2 = 0 := by
        have hB := congrArg (qs'.B up) hw_dec
        rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
          qs'.B_self, hf₁_B, p_sp.2.2.1, mul_zero, mul_one, zero_add, add_zero, hw'] at hB
        exact hB.symm
      ⟨p_sp.1.1, ⟨p_sp.2, by
        have hQ := hyperbolicSplitEquiv_Q qs' up f₁ hup_Q hf₁_Q hf₁_B p_sp.1.1 p_sp.1.2 p_sp.2
        have hsp_eq : sp.symm p_sp = n1VecAt inp' w' := sp.left_inv _
        have hwQ : qs'.Q (n1VecAt inp' w') = 1 := (n1Equiv hv' hF' w').2
        change qs'.Q (sp.symm p_sp) = _ at hQ
        rw [hsp_eq, hwQ, hb0, mul_zero, zero_add] at hQ
        exact hQ.symm⟩⟩
    invFun := fun ⟨a, z⟩ =>
      have hQ : qs'.Q (a • up + z.1.1) = 1 := by
        have h := hyperbolicSplitEquiv_Q qs' up f₁ hup_Q hf₁_Q hf₁_B a 0 z.1
        change qs'.Q (a • up + (0 : F2qCarrier inp'.ops) • f₁ + z.1.1) = _ at h
        rw [zero_smul, add_zero, mul_zero, zero_add] at h
        rw [h]; exact z.2
      ⟨(n1Equiv hv' hF').symm ⟨a • up + z.1.1, hQ⟩, by
        have hn := congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply ⟨a • up + z.1.1, hQ⟩)
        change n1VecAt inp' _ = a • up + z.1.1 at hn
        rw [hn, qs'.B_add_right, qs'.B_smul_right, qs'.B_self, mul_zero, zero_add, z.1.2.1]⟩
    left_inv := fun ⟨w', hw'⟩ => Subtype.ext (by
      let p_sp := sp (n1VecAt inp' w')
      have hw_dec : n1VecAt inp' w' = p_sp.1.1 • up + p_sp.1.2 • f₁ + p_sp.2.1 :=
        (sp.left_inv _).symm
      have hb0 : p_sp.1.2 = 0 := by
        have hB := congrArg (qs'.B up) hw_dec
        rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
          qs'.B_self, hf₁_B, p_sp.2.2.1, mul_zero, mul_one, zero_add, add_zero, hw'] at hB
        exact hB.symm
      have hvec_eq : p_sp.1.1 • up + p_sp.2.1 = n1VecAt inp' w' := by
        rw [hw_dec, hb0, zero_smul, add_zero]
      apply (n1Equiv hv' hF').injective
      have hQ_vec : qs'.Q (p_sp.1.1 • up + p_sp.2.1) = 1 := by
        rw [hvec_eq]; exact (n1Equiv hv' hF' w').2
      exact Subtype.ext (by
        have hn := congrArg Subtype.val
          ((n1Equiv hv' hF').apply_symm_apply ⟨p_sp.1.1 • up + p_sp.2.1, hQ_vec⟩)
        change n1VecAt inp' _ = p_sp.1.1 • up + p_sp.2.1 at hn
        exact hn.trans hvec_eq))
    right_inv := fun ⟨a, z⟩ => by
      dsimp only
      have hn : ∀ hq : qs'.Q (a • up + z.1.1) = 1,
          n1VecAt inp' ((n1Equiv hv' hF').symm ⟨a • up + z.1.1, hq⟩) = a • up + z.1.1 :=
        fun hq => congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply ⟨a • up + z.1.1, hq⟩)
      have hsp : sp (a • up + z.1.1) = ((a, 0), z.1) := by
        have h0 : a • up + z.1.1 = a • up + (0 : F2qCarrier inp'.ops) • f₁ + z.1.1 := by
          rw [zero_smul, add_zero]
        change sp (a • up + z.1.1) = ((a, 0), z.1)
        rw [h0]; exact sp.right_inv ((a, 0), z.1)
      refine Prod.ext ?_ (Subtype.ext (Subtype.ext ?_))
      · dsimp only; rw [hn _, hsp]
      · dsimp only; rw [hn _, hsp] }

private lemma o4mN1PerpSplitBij_symm_vec
    (up f₁ : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops)
    (hup_Q : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q up = 0)
    (hf₁_Q : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q f₁ = 0)
    (hf₁_B : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B up f₁ = 1)
    (p : F2qCarrier inp'.ops ×
      {z : perpSubmodule (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF') up f₁ //
        (restrictQuadSpace (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF')
          (perpSubmodule (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF') up f₁)).Q z = 1}) :
    n1VecAt inp' ((o4mN1PerpSplitBij hv' hF' up f₁ hup_Q hf₁_Q hf₁_B).symm p).1 =
      p.1 • up + p.2.1.1 := by
  rcases p with ⟨a, z⟩
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  have hQ : qs'.Q (a • up + z.1.1) = 1 := by
    have h := hyperbolicSplitEquiv_Q qs' up f₁ hup_Q hf₁_Q hf₁_B a 0 z.1
    change qs'.Q (a • up + (0 : F2qCarrier inp'.ops) • f₁ + z.1.1) = _ at h
    rw [zero_smul, add_zero, mul_zero, zero_add] at h
    rw [h]; exact z.2
  exact congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply ⟨a • up + z.1.1, hQ⟩)

theorem uVec'_self_eq_zero (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (p : Fin inp'.sReps.length) :
    uVec' inp' α p p = 0 := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  have h0val : eThetaVal inp' hv' α hF' 0 = 1 := by
    unfold eThetaVal; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd rfl h]
    simp [hε]
  have hsum_all := eThetaVal_sum_eq_zero' hv' hF' hm2 hε hp₀ hα
  have hsum_nz : ∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops), eThetaVal inp' hv' α hF' k = -1 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun k => eThetaVal inp' hv' α hF' k) (Finset.mem_univ 0)
    rw [hsum_all, h0val] at h1
    linear_combination h1
  ext w₀
  rw [Pi.zero_apply]
  change (eThetaCMat inp' α *ᵥ vFiber' inp' p p) w₀ = 0
  simp only [Matrix.mulVec, dotProduct, vFiber', mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hf_eq : (Finset.univ.filter fun w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length =>
      HypSplitData.ksnTransvAct inp' w' p = p) =
      Finset.univ.filter fun w' => qs'.B (sVecAt inp' p) (n1VecAt inp' w') = 0 := by
    ext w'
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      o4mTransvAct'_self_iff hv' hF' w' p
  rw [hf_eq]
  let up := sVecAt inp' p
  have hup_Q : qs'.Q up = 0 := sVecAt_Q hv' hF' p
  have hup_nz : up ≠ 0 := sVecAt_ne_zero hv' hF' p
  have hnot0 : ¬ (∀ v, qs'.B up v = 0) := fun h => hup_nz (o4m_B_nondeg hv' hF' up h)
  push Not at hnot0
  obtain ⟨f₀, hf₀⟩ := hnot0
  let f₀' := (qs'.B up f₀)⁻¹ • f₀
  have hf₀'_B : qs'.B up f₀' = 1 := by
    change qs'.B up ((qs'.B up f₀)⁻¹ • f₀) = 1
    rw [qs'.B_smul_right, inv_mul_cancel₀ hf₀]
  let f₁ := f₀' + qs'.Q f₀' • up
  have hf₁_B : qs'.B up f₁ = 1 := by
    rw [qs'.B_add_right, hf₀'_B, qs'.B_smul_right, qs'.B_self, mul_zero, add_zero]
  have hf₁_Q : qs'.Q f₁ = 0 := by
    rw [qs'.polar, qs'.Q_smul, qs'.Q_smul, hup_Q, mul_zero, add_zero, qs'.B_smul_right,
      qs'.B_symm f₀' up, hf₀'_B, mul_one, CharTwo.add_self_eq_zero]
  let sp := hyperbolicSplitEquiv qs' up f₁ hup_Q hf₁_Q hf₁_B
  let V'' := perpSubmodule qs' up f₁
  let qs'' := restrictQuadSpace qs' V''
  have hB' := fun u hu => o4m_B_nondeg hv' hF' u hu
  have hB'' := perpSubmodule_nondeg qs' hB' up f₁ hup_Q hf₁_Q hf₁_B
  have hQ0' := valid_Q0_card hv' hF'
  have hdim' : Module.finrank (F2qCarrier inp'.ops)
      (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) = 2 * inp'.m₀ := by simp
  obtain ⟨hdim'', hQ0'', _⟩ :=
    hyperbolicPerp_Q0_card_exact qs' (by omega) hdim' hv'.hε hQ0' up f₁ hup_Q hf₁_Q hf₁_B
  have hQ0''_1 : (Nat.card {v'' : V'' // qs'.Q v''.1 = 0} : ℤ) = 1 := by
    rw [hQ0'', f2qCarrier_card, hm2, hε]; norm_num
  let _instFSub : Fintype {v'' : V'' // qs'.Q v''.1 = 0} := Fintype.ofFinite _
  have hfc : Fintype.card {v'' : V'' // qs'.Q v''.1 = 0} = 1 := by
    have hz := hQ0''_1; rw [Nat.card_eq_fintype_card] at hz; omega
  have hsub : Subsingleton {v'' : V'' // qs'.Q v''.1 = 0} :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hV''_aniso : ∀ z : V'', qs''.Q z = 0 → z = 0 := fun z hz => by
    have heq : (⟨z, hz⟩ : {v'' : V'' // qs'.Q v''.1 = 0}) =
        ⟨0, by simpa using qs'.Q_smul 0 0⟩ := Subsingleton.elim _ _
    exact congrArg Subtype.val heq
  obtain ⟨hsplit_bij, hsymm_vec⟩ :
      ∃ bij : {w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length //
        qs'.B up (n1VecAt inp' w') = 0} ≃
        F2qCarrier inp'.ops × {z : V'' // qs''.Q z = 1},
        ∀ p : F2qCarrier inp'.ops × {z : V'' // qs''.Q z = 1},
          n1VecAt inp' (bij.symm p).1 = p.1 • up + p.2.1.1 :=
    ⟨o4mN1PerpSplitBij hv' hF' up f₁ hup_Q hf₁_Q hf₁_B,
     o4mN1PerpSplitBij_symm_vec hv' hF' up f₁ hup_Q hf₁_Q hf₁_B⟩
  let eFilt : ↥(Finset.univ.filter fun w' => qs'.B up (n1VecAt inp' w') = 0) ≃
      F2qCarrier inp'.ops × {z : V'' // qs''.Q z = 1} :=
    (Equiv.subtypeEquivRight fun _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]).trans hsplit_bij
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun w' => qs'.B up (n1VecAt inp' w') = 0)]
  have hsum_eq := Fintype.sum_equiv eFilt
    (fun w' => eThetaCMat inp' α w₀ w'.1)
    (fun p => if n1VecAt inp' (hsplit_bij.symm p).1 = n1VecAt inp' w₀ then ((inp'.q : ℂ) + 1)
      else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (p.1 • up + p.2.1.1)))
    (fun ⟨w', hw'⟩ => by
      have hw'' : qs'.B up (n1VecAt inp' w') = 0 := (Finset.mem_filter.1 hw').2
      have he := buildEThetaInt_entry_eq hv' hF' hp₀ hα w₀ w'
      have hpow : (inp'.q : ℂ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
      rw [hpow, hε] at he
      rw [he]
      have hsymm : hsplit_bij.symm (eFilt ⟨w', hw'⟩) = ⟨w', hw''⟩ := by
        dsimp [eFilt]; exact hsplit_bij.left_inv ⟨w', hw''⟩
      have hw0_eq : (w₀ = w') ↔ (n1VecAt inp' (hsplit_bij.symm (eFilt ⟨w', hw'⟩)).1 = n1VecAt inp' w₀) := by
        rw [hsymm]; dsimp only
        exact ⟨fun h => by rw [h], fun h => ((n1Equiv hv' hF').injective (Subtype.ext h)).symm⟩
      have hvec_sp : (eFilt ⟨w', hw'⟩).1 • up + (eFilt ⟨w', hw'⟩).2.1.1 = n1VecAt inp' w' := by
        have hv1 := hsymm_vec (eFilt ⟨w', hw'⟩)
        rw [hsymm] at hv1; exact hv1.symm
      rw [hvec_sp]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hw0_eq.1 h1) h2
      · exact absurd (hw0_eq.2 h2) h1
      · rfl)
  rw [hsum_eq, Fintype.sum_prod_type]
  by_cases hB₀ : qs'.B up (n1VecAt inp' w₀) = 0
  · obtain ⟨p₀, hp₀_eq⟩ : ∃ p₀, hsplit_bij ⟨w₀, hB₀⟩ = p₀ := ⟨_, rfl⟩
    have hw0_sp : n1VecAt inp' w₀ = p₀.1 • up + p₀.2.1.1 := by
      have h := hsymm_vec p₀
      have hl : hsplit_bij.symm p₀ = ⟨w₀, hB₀⟩ := by
        rw [← hp₀_eq]; exact hsplit_bij.left_inv _
      rw [hl] at h; exact h
    have hsplit_cond : ∀ (a : F2qCarrier inp'.ops) (z : {z : V'' // qs''.Q z = 1}),
        (n1VecAt inp' (hsplit_bij.symm (a, z)).1 = n1VecAt inp' w₀) ↔ (a = p₀.1 ∧ z = p₀.2) := by
      intro a z
      rw [hsymm_vec (a, z), hw0_sp]
      constructor
      · intro h
        have hsp1 := congrArg sp h
        have hs1 : sp (a • up + z.1.1) = ((a, 0), z.1) := by
          have h0 : a • up + z.1.1 = a • up + (0 : F2qCarrier inp'.ops) • f₁ + z.1.1 := by
            rw [zero_smul, add_zero]
          rw [h0]; exact sp.right_inv ((a, 0), z.1)
        have hs2 : sp (p₀.1 • up + p₀.2.1.1) = ((p₀.1, 0), p₀.2.1) := by
          have h0 : p₀.1 • up + p₀.2.1.1 = p₀.1 • up + (0 : F2qCarrier inp'.ops) • f₁ + p₀.2.1.1 := by
            rw [zero_smul, add_zero]
          rw [h0]; exact sp.right_inv ((p₀.1, 0), p₀.2.1)
        rw [hs1, hs2] at hsp1
        exact ⟨congrArg (fun x => x.1.1) hsp1, Subtype.ext (congrArg (fun x => x.2) hsp1)⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hB_sp : ∀ (a : F2qCarrier inp'.ops) (z : {z : V'' // qs''.Q z = 1}),
        qs'.B (n1VecAt inp' w₀) (a • up + z.1.1) = qs''.B p₀.2.1 z.1 := fun a z => by
      rw [hw0_sp, qs'.B_add_left, qs'.B_add_right, qs'.B_add_right]
      simp only [qs'.B_smul_left, qs'.B_smul_right, qs'.B_self,
        p₀.2.1.2.1, z.1.2.1, qs'.B_symm p₀.2.1.1 up, mul_zero, add_zero, zero_add]
      rfl
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀.2)]
    have hz0_sum : (∑ a : F2qCarrier inp'.ops,
        if n1VecAt inp' (hsplit_bij.symm (a, p₀.2)).1 = n1VecAt inp' w₀ then ((inp'.q : ℂ) + 1)
        else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (a • up + p₀.2.1.1))) =
        2 * (inp'.q : ℂ) := by
      have hterm_a : ∀ a : F2qCarrier inp'.ops,
          (if n1VecAt inp' (hsplit_bij.symm (a, p₀.2)).1 = n1VecAt inp' w₀ then ((inp'.q : ℂ) + 1)
           else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (a • up + p₀.2.1.1))) =
          if a = p₀.1 then ((inp'.q : ℂ) + 1) else 1 := fun a => by
        simp only [hsplit_cond a p₀.2, and_true, hB_sp a p₀.2, qs''.B_self, h0val]
      simp_rw [hterm_a]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀.1)]
      simp only [↓reduceIte]
      have her : (∑ a ∈ Finset.univ.erase p₀.1, if a = p₀.1 then ((inp'.q : ℂ) + 1) else (1 : ℂ)) =
          ∑ _a ∈ Finset.univ.erase p₀.1, (1 : ℂ) :=
        Finset.sum_congr rfl fun a ha => by simp only [Finset.ne_of_mem_erase ha, ↓reduceIte]
      rw [her, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        f2qCarrier_card, nsmul_eq_mul, mul_one, Nat.cast_sub (by have := hv'.hq_ge2; omega), Nat.cast_one]
      ring
    have hz_ne_sum : (∑ z ∈ Finset.univ.erase p₀.2, ∑ a : F2qCarrier inp'.ops,
        if n1VecAt inp' (hsplit_bij.symm (a, z)).1 = n1VecAt inp' w₀ then ((inp'.q : ℂ) + 1)
        else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (a • up + z.1.1))) =
        (inp'.q : ℂ) * ∑ z ∈ Finset.univ.erase p₀.2, eThetaVal inp' hv' α hF' (qs''.B p₀.2.1 z.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzne : z ≠ p₀.2 := Finset.ne_of_mem_erase hz
      have hterm_a : ∀ a : F2qCarrier inp'.ops,
          (if n1VecAt inp' (hsplit_bij.symm (a, z)).1 = n1VecAt inp' w₀ then ((inp'.q : ℂ) + 1)
           else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (a • up + z.1.1))) =
          eThetaVal inp' hv' α hF' (qs''.B p₀.2.1 z.1) := fun a => by
        simp only [hsplit_cond a z, hzne, and_false, ↓reduceIte, hB_sp a z]
      simp_rw [hterm_a, Finset.sum_const, Finset.card_univ, f2qCarrier_card, nsmul_eq_mul]
    rw [hz0_sum, hz_ne_sum]
    -- Compute `∑ z ≠ p₀.2, eThetaVal (qs''.B p₀.2.1 z.1) = -2`
    let z₀ : V'' := p₀.2.1
    have hz₀_Q : qs''.Q z₀ = 1 := p₀.2.2
    have hz₀_nz : z₀ ≠ 0 := fun h0 => by
      have hq0 : qs''.Q z₀ = 0 := by rw [h0]; simpa using qs''.Q_smul 0 0
      rw [hz₀_Q] at hq0; exact one_ne_zero hq0
    have hnot_z0 : ¬ (∀ z, qs''.B z₀ z = 0) := fun h => hz₀_nz (hB'' z₀ h)
    push Not at hnot_z0
    obtain ⟨w_z, hw_z⟩ := hnot_z0
    let z₁ : V'' := (qs''.B z₀ w_z)⁻¹ • w_z
    have hz₀₁_B : qs''.B z₀ z₁ = 1 := by
      change qs''.B z₀ ((qs''.B z₀ w_z)⁻¹ • w_z) = 1
      rw [qs''.B_smul_right, inv_mul_cancel₀ hw_z]
    have hlin : LinearIndependent (F2qCarrier inp'.ops) ![z₀, z₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hc' : c 0 • z₀ + c 1 • z₁ = 0 := by
        simpa [Fin.sum_univ_two] using hc
      have hB0 := congrArg (qs''.B z₀) hc'
      rw [qs''.B_add_right, qs''.B_smul_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B,
        mul_zero, zero_add, mul_one, show qs''.B z₀ 0 = 0 from by
          simpa using qs''.B_smul_right 0 z₀ 0] at hB0
      have hB1 := congrArg (fun v => qs''.B v z₁) hc'
      rw [qs''.B_add_left, qs''.B_smul_left, qs''.B_smul_left, hz₀₁_B, qs''.B_self,
        mul_one, mul_zero, add_zero, show qs''.B 0 z₁ = 0 from by
          simpa using qs''.B_smul_left 0 z₁ z₁] at hB1
      fin_cases i
      · exact hB1
      · exact hB0
    have hdimV'' : Module.finrank (F2qCarrier inp'.ops) V'' = 2 := by
      have h2m : 2 * (inp'.m₀ - 1) = 2 := by omega
      rwa [h2m] at hdim''
    have hbasis_eq : Submodule.span (F2qCarrier inp'.ops) (Set.range ![z₀, z₁]) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hlin, Fintype.card_fin, hdimV'']
    let coord : (F2qCarrier inp'.ops × F2qCarrier inp'.ops) ≃ V'' :=
      { toFun := fun xy => xy.1 • z₀ + xy.2 • z₁
        invFun := fun z => (qs''.B z z₁, qs''.B z₀ z)
        left_inv := fun ⟨x, y⟩ => by
          ext
          · dsimp only
            rw [qs''.B_add_left, qs''.B_smul_left, qs''.B_smul_left, hz₀₁_B, qs''.B_self,
              mul_one, mul_zero, add_zero]
          · dsimp only
            rw [qs''.B_add_right, qs''.B_smul_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B,
              mul_zero, zero_add, mul_one]
        right_inv := fun z => by
          have hz_mem : z ∈ Submodule.span (F2qCarrier inp'.ops) (Set.range ![z₀, z₁]) := by
            rw [hbasis_eq]; trivial
          rw [Submodule.mem_span_range_iff_exists_fun] at hz_mem
          obtain ⟨c, rfl⟩ := hz_mem
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [qs''.B_add_left, qs''.B_smul_left, qs''.B_smul_left, hz₀₁_B, qs''.B_self,
            mul_one, mul_zero, add_zero,
            qs''.B_add_right, qs''.B_smul_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B,
            mul_zero, zero_add, mul_one] }
    have hQ_coord : ∀ x y : F2qCarrier inp'.ops,
        qs''.Q (x • z₀ + y • z₁) = x ^ 2 + x * y + y ^ 2 * qs''.Q z₁ := fun x y => by
      rw [qs''.polar, qs''.Q_smul, qs''.Q_smul, hz₀_Q, mul_one, qs''.B_smul_left,
        qs''.B_smul_right, hz₀₁_B, mul_one]
      ring
    have hz1_tr : asTrace (F2qCarrier inp'.ops) (qs''.Q z₁) ≠ 0 := fun htr0 => by
      obtain ⟨t, ht⟩ := (asTrace_eq_zero_iff (qs''.Q z₁)).1 htr0
      have hQ0 : qs''.Q (t • z₀ + z₁) = 0 := by
        have h := hQ_coord t 1
        rw [one_smul, one_pow, mul_one, one_mul] at h
        rw [h, ← ht, CharTwo.add_self_eq_zero]
      have hz_eq0 := hV''_aniso _ hQ0
      have hc0 := congrArg (qs''.B z₀) hz_eq0
      rw [qs''.B_add_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B, mul_zero, zero_add,
        show qs''.B z₀ 0 = 0 from by simpa using qs''.B_smul_right 0 z₀ 0] at hc0
      exact one_ne_zero hc0
    have hsum_z_ne : (∑ z ∈ Finset.univ.erase p₀.2,
        eThetaVal inp' hv' α hF' (qs''.B p₀.2.1 z.1)) = -2 := by
      have himg : (Finset.univ.erase p₀.2 : Finset {z : V'' // qs''.Q z = 1}) =
          (Finset.univ.filter fun z : {z : V'' // qs''.Q z = 1} => qs''.B z₀ z.1 ≠ 0) := by
        ext ⟨z, hzQ⟩
        simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_filter,
          true_and]
        rw [not_congr Subtype.ext_iff]
        change z ≠ z₀ ↔ qs''.B z₀ z ≠ 0
        have hdec : z = (qs''.B z z₁) • z₀ + (qs''.B z₀ z) • z₁ := (coord.right_inv z).symm
        constructor
        · intro hne hB0
          have hQ1 := hzQ
          rw [hdec, hB0, zero_smul, add_zero, qs''.Q_smul, hz₀_Q, mul_one] at hQ1
          have hx1 : qs''.B z z₁ = 1 := by
            have hsq : (qs''.B z z₁ - 1) ^ 2 = 0 := by
              have h2 : (2 : F2qCarrier inp'.ops) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
              calc (qs''.B z z₁ - 1) ^ 2 = (qs''.B z z₁) ^ 2 - (2 : F2qCarrier inp'.ops) * qs''.B z z₁ + 1 := by ring
                _ = (qs''.B z z₁) ^ 2 - 0 * qs''.B z z₁ + 1 := by rw [h2]
                _ = 1 + 1 := by rw [hQ1]; ring
                _ = 0 := CharTwo.add_self_eq_zero 1
            exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
          apply hne
          rw [hdec, hB0, hx1, one_smul, zero_smul, add_zero]
        · intro hBne heq; apply hBne; rw [heq]; exact qs''.B_self z₀
      rw [himg, ← Finset.sum_coe_sort]
      let eFiltZ :
          {z : {z : V'' // qs''.Q z = 1} // z ∈ Finset.univ.filter (fun z => qs''.B z₀ z.1 ≠ 0)} ≃
            {z : {z : V'' // qs''.Q z = 1} // qs''.B z₀ z.1 ≠ 0} :=
        Equiv.subtypeEquivRight (by simp)
      let eqvXY : {z : {z : V'' // qs''.Q z = 1} // qs''.B z₀ z.1 ≠ 0} ≃
          Σ y : {y : F2qCarrier inp'.ops // y ≠ 0},
            {x : F2qCarrier inp'.ops // x ^ 2 + x * y.1 + y.1 ^ 2 * qs''.Q z₁ = 1} :=
        { toFun := fun ⟨⟨z, hzQ⟩, hBne⟩ =>
            ⟨⟨qs''.B z₀ z, hBne⟩, ⟨qs''.B z z₁, by
              have h := hQ_coord (qs''.B z z₁) (qs''.B z₀ z)
              have hrz : qs''.B z z₁ • z₀ + qs''.B z₀ z • z₁ = z := coord.right_inv z
              rw [hrz] at h
              exact h.symm.trans hzQ⟩⟩
          invFun := fun ⟨⟨y, hy⟩, ⟨x, hxQ⟩⟩ =>
            ⟨⟨x • z₀ + y • z₁, by rw [hQ_coord]; exact hxQ⟩, by
              change qs''.B z₀ (x • z₀ + y • z₁) ≠ 0
              rw [qs''.B_add_right, qs''.B_smul_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B,
                mul_zero, zero_add, mul_one]
              exact hy⟩
          left_inv := fun ⟨⟨z, _⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext
            exact coord.right_inv z
          right_inv := fun ⟨⟨y, hy⟩, ⟨x, _⟩⟩ => by
            dsimp only
            have hBx : qs''.B (x • z₀ + y • z₁) z₁ = x := by
              rw [qs''.B_add_left, qs''.B_smul_left, qs''.B_smul_left, hz₀₁_B, qs''.B_self,
                mul_one, mul_zero, add_zero]
            have hBy : qs''.B z₀ (x • z₀ + y • z₁) = y := by
              rw [qs''.B_add_right, qs''.B_smul_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B,
                mul_zero, zero_add, mul_one]
            have hp : (⟨qs''.B z₀ (x • z₀ + y • z₁), by
                change qs''.B z₀ (x • z₀ + y • z₁) ≠ 0
                rw [hBy]; exact hy⟩ : {y' : F2qCarrier inp'.ops // y' ≠ 0}) = ⟨y, hy⟩ :=
              Subtype.ext hBy
            refine Sigma.ext hp ?_
            have hfun : ∀ {y₁ y₂ : {y' : F2qCarrier inp'.ops // y' ≠ 0}}
                (hy12 : y₁ = y₂)
                {x₁ : {x' : F2qCarrier inp'.ops // x' ^ 2 + x' * y₁.1 + y₁.1 ^ 2 * qs''.Q z₁ = 1}}
                {x₂ : {x' : F2qCarrier inp'.ops // x' ^ 2 + x' * y₂.1 + y₂.1 ^ 2 * qs''.Q z₁ = 1}},
                x₁.1 = x₂.1 → x₁ ≍ x₂ := by
              rintro ⟨y₁, hy1⟩ ⟨y₂, hy2⟩ hEq ⟨x₁, hx1⟩ ⟨x₂, hx2⟩ hxEq
              cases hEq; cases hxEq; exact HEq.rfl
            exact hfun hp hBx }
      have hsum_xy := Fintype.sum_equiv (eFiltZ.trans eqvXY)
        (fun z => eThetaVal inp' hv' α hF' (qs''.B z₀ z.1.1))
        (fun p => eThetaVal inp' hv' α hF' p.1.1)
        (fun ⟨⟨z, _⟩, _⟩ => rfl)
      rw [hsum_xy, Fintype.sum_sigma]
      have hfib_y : ∀ y : {y : F2qCarrier inp'.ops // y ≠ 0},
          (∑ _x : {x : F2qCarrier inp'.ops // x ^ 2 + x * y.1 + y.1 ^ 2 * qs''.Q z₁ = 1},
            eThetaVal inp' hv' α hF' y.1) = 2 * eThetaVal inp' hv' α hF' y.1 := fun y => by
        by_cases hze : eThetaVal inp' hv' α hF' y.1 = 0
        · simp [hze]
        · have htr_y := eVal_ne_zero_imp_tr hv' hF' α y.2 hze
          have htr_sum : asTrace (F2qCarrier inp'.ops) (qs''.Q z₁ + y.1⁻¹ ^ 2) = 0 := by
            rw [map_add, asTrace_sq]
            have htr_y_ne : asTrace (F2qCarrier inp'.ops) y.1⁻¹ ≠ 0 := fun h0 => by
              simp [charTwoSign, h0] at htr_y
            have hZ2 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
            exact hZ2 _ _ hz1_tr htr_y_ne
          obtain ⟨t₀, ht₀⟩ := (asTrace_eq_zero_iff _).1 htr_sum
          have heqv2 : {x : F2qCarrier inp'.ops // x ^ 2 + x * y.1 + y.1 ^ 2 * qs''.Q z₁ = 1} ≃
              Bool :=
            { toFun := fun ⟨x, _⟩ => decide (x = t₀ * y.1)
              invFun := fun b => if b then ⟨t₀ * y.1, by
                calc (t₀ * y.1) ^ 2 + (t₀ * y.1) * y.1 + y.1 ^ 2 * qs''.Q z₁
                    = y.1 ^ 2 * (t₀ ^ 2 + t₀ + qs''.Q z₁) := by ring
                  _ = y.1 ^ 2 * ((qs''.Q z₁ + y.1⁻¹ ^ 2) + qs''.Q z₁) := by rw [ht₀]
                  _ = y.1 ^ 2 * (y.1⁻¹ ^ 2 + (qs''.Q z₁ + qs''.Q z₁)) := by ring
                  _ = (y.1 * y.1⁻¹) ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]; ring
                  _ = 1 := by rw [mul_inv_cancel₀ y.2, one_pow]⟩
                else ⟨(t₀ + 1) * y.1, by
                have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
                  rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
                calc ((t₀ + 1) * y.1) ^ 2 + ((t₀ + 1) * y.1) * y.1 + y.1 ^ 2 * qs''.Q z₁
                    = y.1 ^ 2 * (t₀ ^ 2 + t₀ + (2 : F2qCarrier inp'.ops) * (t₀ + 1) + qs''.Q z₁) := by ring
                  _ = y.1 ^ 2 * (t₀ ^ 2 + t₀ + 0 * (t₀ + 1) + qs''.Q z₁) := by rw [h2]
                  _ = y.1 ^ 2 * (t₀ ^ 2 + t₀ + qs''.Q z₁) := by ring
                  _ = y.1 ^ 2 * ((qs''.Q z₁ + y.1⁻¹ ^ 2) + qs''.Q z₁) := by rw [ht₀]
                  _ = y.1 ^ 2 * (y.1⁻¹ ^ 2 + (qs''.Q z₁ + qs''.Q z₁)) := by ring
                  _ = (y.1 * y.1⁻¹) ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]; ring
                  _ = 1 := by rw [mul_inv_cancel₀ y.2, one_pow]⟩
              left_inv := fun ⟨x, hx⟩ => by
                have hfac : (x * y.1⁻¹ - t₀) * (x * y.1⁻¹ - (t₀ + 1)) = 0 := by
                  have hmul : y.1 ^ 2 * ((x * y.1⁻¹) ^ 2 + x * y.1⁻¹ + qs''.Q z₁) =
                      x ^ 2 + x * y.1 + y.1 ^ 2 * qs''.Q z₁ := by field_simp [y.2]
                  have hdiv : (x * y.1⁻¹) ^ 2 + x * y.1⁻¹ + qs''.Q z₁ = y.1⁻¹ ^ 2 := by
                    have h1 := congrArg (y.1⁻¹ ^ 2 * ·) hmul
                    rw [hx] at h1
                    have hl : y.1⁻¹ ^ 2 * (y.1 ^ 2 * ((x * y.1⁻¹) ^ 2 + x * y.1⁻¹ + qs''.Q z₁)) =
                        (x * y.1⁻¹) ^ 2 + x * y.1⁻¹ + qs''.Q z₁ := by
                      calc _ = (y.1⁻¹ * y.1) ^ 2 * ((x * y.1⁻¹) ^ 2 + x * y.1⁻¹ + qs''.Q z₁) := by ring
                        _ = _ := by rw [inv_mul_cancel₀ y.2, one_pow, one_mul]
                    rw [hl, mul_one] at h1; exact h1
                  have hsub : (x * y.1⁻¹) ^ 2 + x * y.1⁻¹ - (t₀ ^ 2 + t₀) = 0 := by
                    calc (x * y.1⁻¹) ^ 2 + x * y.1⁻¹ - (t₀ ^ 2 + t₀)
                        = ((x * y.1⁻¹) ^ 2 + x * y.1⁻¹ + qs''.Q z₁) - (t₀ ^ 2 + t₀ + qs''.Q z₁) := by ring
                      _ = y.1⁻¹ ^ 2 - (qs''.Q z₁ + y.1⁻¹ ^ 2 + qs''.Q z₁) := by rw [hdiv, ht₀]
                      _ = 0 := by
                        rw [sub_eq_add_neg, CharTwo.neg_eq]
                        calc y.1⁻¹ ^ 2 + (qs''.Q z₁ + y.1⁻¹ ^ 2 + qs''.Q z₁)
                            = (y.1⁻¹ ^ 2 + y.1⁻¹ ^ 2) + (qs''.Q z₁ + qs''.Q z₁) := by ring
                          _ = 0 + 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
                          _ = 0 := add_zero 0
                  have hsub_add : (x * y.1⁻¹) ^ 2 + x * y.1⁻¹ + (t₀ ^ 2 + t₀) = 0 := by
                    rwa [sub_eq_add_neg, CharTwo.neg_eq] at hsub
                  have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
                    rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
                  calc (x * y.1⁻¹ - t₀) * (x * y.1⁻¹ - (t₀ + 1))
                      = (x * y.1⁻¹ + t₀) * (x * y.1⁻¹ + (t₀ + 1)) := by
                          rw [sub_eq_add_neg, CharTwo.neg_eq, sub_eq_add_neg, CharTwo.neg_eq]
                    _ = ((x * y.1⁻¹) ^ 2 + x * y.1⁻¹ + (t₀ ^ 2 + t₀)) +
                          (2 : F2qCarrier inp'.ops) * (t₀ * (x * y.1⁻¹)) := by ring
                    _ = 0 + 0 * (t₀ * (x * y.1⁻¹)) := by rw [hsub_add, h2]
                    _ = 0 := by ring
                rcases mul_eq_zero.1 hfac with hA | hB
                · have hx1 : x = t₀ * y.1 := by
                    have h := congrArg (· * y.1) (sub_eq_zero.1 hA)
                    rwa [mul_assoc, inv_mul_cancel₀ y.2, mul_one] at h
                  simp [hx1]
                · have hx2 : x = (t₀ + 1) * y.1 := by
                    have h := congrArg (· * y.1) (sub_eq_zero.1 hB)
                    rwa [mul_assoc, inv_mul_cancel₀ y.2, mul_one] at h
                  have hne : x ≠ t₀ * y.1 := fun h => by
                    rw [hx2] at h
                    have hcancel := mul_right_cancel₀ y.2 h
                    have h10 : (1 : F2qCarrier inp'.ops) = 0 := by
                      calc (1 : F2qCarrier inp'.ops) = (t₀ + 1) + t₀ := by
                            rw [add_comm t₀ 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
                        _ = t₀ + t₀ := by rw [hcancel]
                        _ = 0 := CharTwo.add_self_eq_zero t₀
                    exact one_ne_zero h10
                  simp [hx2]
              right_inv := fun b => by
                cases b
                · dsimp only
                  have hb_ne : ((t₀ + 1) * y.1) ≠ t₀ * y.1 := fun h => by
                    have hc := mul_right_cancel₀ y.2 h
                    have h10 : (1 : F2qCarrier inp'.ops) = 0 := by
                      calc (1 : F2qCarrier inp'.ops) = (t₀ + 1) + t₀ := by
                            rw [add_comm t₀ 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
                        _ = t₀ + t₀ := by rw [hc]
                        _ = 0 := CharTwo.add_self_eq_zero t₀
                    exact one_ne_zero h10
                  simp [hb_ne]
                · simp }
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr heqv2, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_two]
      simp_rw [hfib_y, ← Finset.mul_sum]
      have hsub_y : (∑ y : {y : F2qCarrier inp'.ops // y ≠ 0}, eThetaVal inp' hv' α hF' y.1) = -1 := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F2qCarrier inp'.ops))] at hsum_nz
        refine (Fintype.sum_equiv
          { toFun := fun y : {y : F2qCarrier inp'.ops // y ≠ 0} =>
              ⟨y.1, Finset.mem_erase.2 ⟨y.2, Finset.mem_univ y.1⟩⟩
            invFun := fun y => ⟨y.1, Finset.ne_of_mem_erase y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun _ => rfl).trans hsum_nz
      rw [hsub_y]; ring
    rw [hsum_z_ne]; ring
  · have hsum_a : ∀ z : {z : V'' // qs''.Q z = 1},
        (∑ a : F2qCarrier inp'.ops,
          if n1VecAt inp' (hsplit_bij.symm (a, z)).1 = n1VecAt inp' w₀ then ((inp'.q : ℂ) + 1)
          else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (a • up + z.1.1))) = 0 := fun z => by
      have hterm_a : ∀ a : F2qCarrier inp'.ops,
          (if n1VecAt inp' (hsplit_bij.symm (a, z)).1 = n1VecAt inp' w₀ then ((inp'.q : ℂ) + 1)
           else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₀) (a • up + z.1.1))) =
          eThetaVal inp' hv' α hF' (a * qs'.B up (n1VecAt inp' w₀) + qs'.B (n1VecAt inp' w₀) z.1.1) := fun a => by
        have hne : n1VecAt inp' (hsplit_bij.symm (a, z)).1 ≠ n1VecAt inp' w₀ := fun h => by
          apply hB₀
          rw [← h, hsymm_vec (a, z), qs'.B_add_right, qs'.B_smul_right, qs'.B_self, mul_zero,
            zero_add, z.1.2.1]
        simp only [hne, ↓reduceIte]
        rw [qs'.B_add_right, qs'.B_smul_right, qs'.B_symm (n1VecAt inp' w₀) up]
      simp_rw [hterm_a]
      let eqvK : F2qCarrier inp'.ops ≃ F2qCarrier inp'.ops :=
        (Equiv.mulRight₀ (qs'.B up (n1VecAt inp' w₀)) hB₀).trans
          (Equiv.addRight (qs'.B (n1VecAt inp' w₀) z.1.1))
      exact (Fintype.sum_equiv eqvK _ _ fun _ => rfl).trans hsum_all
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun z _ => hsum_a z

end O4mGeneral

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
