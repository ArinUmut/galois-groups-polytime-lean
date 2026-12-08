/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO4mRank

/-!
# `O⁻_4(q)` Transvection Fiber Gram Matrix and `(q² - 1) × (q² - 1)` Minor Invertibility

Provides the inner-geometry Gram matrix computation for `O⁻_4(q)` (`m₀ = 2, ε = -1`):
1. `o4m_W_pair_bij`: explicit parameterization `W(p₁, p₂) ≃ F^×` of norm-one vectors
   mapping `p₁ ↦ p₂`.
2. `vFiber'_dot_uVec'_self`, `vFiber'_dot_uVec'_ne`, and `uVec'_dot_uVec'`: exact inner
   products `uVec' p₀ s₁ ⬝ᵥ uVec' p₀ s₂ = q(q + 1) * ((q² - 1) δ_{s₁,s₂} - (1 - δ_{s₁,s₂}))`.
3. `uVec'_minor_det_ne_zero`: non-vanishing of the `(q² - 1) × (q² - 1)` principal minor
   indexed by `S' \ {p₀, p₁}`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section O4mGram

variable {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
  [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
  [CharP (F2qCarrier inp'.ops) 2]
include hv' hF'

private noncomputable def o4m_W_pair_bij (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {p₁ p₂ : Fin inp'.sReps.length} (hne : p₁ ≠ p₂) :
    {w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length //
      HypSplitData.ksnTransvAct inp' w' p₁ = p₂} ≃
      {d : F2qCarrier inp'.ops // d ≠ 0} :=
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u₁ := sVecAt inp' p₁
  let u₂ := sVecAt inp' p₂
  let β := qs'.B u₁ u₂
  have hβ : β ≠ 0 := o4m_B_ne_zero hv' hF' hm2 hε hne
  { toFun := fun ⟨w', hw'⟩ =>
      ⟨(qs'.B u₁ (n1VecAt inp' w'))⁻¹, by
        intro hinv
        have hB0 : qs'.B u₁ (n1VecAt inp' w') = 0 := inv_eq_zero.1 hinv
        have hfix := (o4mTransvAct'_self_iff hv' hF' w' p₁).2 hB0
        rw [hw'] at hfix
        exact hne hfix.symm⟩
    invFun := fun ⟨d, hd⟩ =>
      let v := d • u₁ + (d⁻¹ * β⁻¹) • u₂
      have hvQ : qs'.Q v = 1 := by
        change qs'.Q (d • u₁ + (d⁻¹ * β⁻¹) • u₂) = 1
        rw [qs'.polar, qs'.Q_smul, qs'.Q_smul, sVecAt_Q hv' hF' p₁, sVecAt_Q hv' hF' p₂]
        simp only [qs'.B_smul_left, qs'.B_smul_right, mul_zero, add_zero, zero_add]
        change d * ((d⁻¹ * β⁻¹) * β) = 1
        rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one, mul_inv_cancel₀ hd]
      ⟨(n1Equiv hv' hF').symm ⟨v, hvQ⟩, by
        have hn : n1VecAt inp' ((n1Equiv hv' hF').symm ⟨v, hvQ⟩) = v :=
          congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply ⟨v, hvQ⟩)
        rcases o4mTransvAct'_prop hv' hF' ((n1Equiv hv' hF').symm ⟨v, hvQ⟩) p₁ with
          ⟨c, hc, hvec⟩
        have hBv : qs'.B u₁ v = d⁻¹ := by
          change qs'.B u₁ (d • u₁ + (d⁻¹ * β⁻¹) • u₂) = d⁻¹
          rw [qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right, qs'.B_self,
            mul_zero, zero_add]
          change (d⁻¹ * β⁻¹) * β = d⁻¹
          rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one]
        have h2 : (1 + 1 : F2qCarrier inp'.ops) = 0 := CharTwo.add_self_eq_zero 1
        have hstep : u₁ + qs'.B u₁ v • v = (d⁻¹ ^ 2 * β⁻¹) • u₂ := by
          funext k
          simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hBv]
          calc u₁ k + d⁻¹ * (d * u₁ k + d⁻¹ * β⁻¹ * u₂ k)
              = (1 + d⁻¹ * d) * u₁ k + (d⁻¹ ^ 2 * β⁻¹) * u₂ k := by ring
            _ = (1 + 1) * u₁ k + (d⁻¹ ^ 2 * β⁻¹) * u₂ k := by rw [inv_mul_cancel₀ hd]
            _ = 0 * u₁ k + (d⁻¹ ^ 2 * β⁻¹) * u₂ k := by rw [h2]
            _ = (d⁻¹ ^ 2 * β⁻¹) * u₂ k := by ring
        have hvec' : sVecAt inp' (HypSplitData.ksnTransvAct inp'
            ((n1Equiv hv' hF').symm ⟨v, hvQ⟩) p₁) = (c * (d⁻¹ ^ 2 * β⁻¹)) • u₂ := by
          change _ = c • (u₁ + qs'.B u₁ (n1VecAt inp' _) • n1VecAt inp' _) at hvec
          rw [hn, hstep, smul_smul] at hvec
          exact hvec
        exact sVecAt_prop_inj hv' hF'
          (mul_ne_zero hc (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hd)) (inv_ne_zero hβ))) hvec'⟩
    left_inv := fun ⟨w', hw'⟩ => Subtype.ext (by
      rcases o4mTransvAct'_prop hv' hF' w' p₁ with ⟨c, hc, hvec⟩
      rw [hw'] at hvec
      change u₂ = c • (u₁ + qs'.B u₁ (n1VecAt inp' w') • n1VecAt inp' w') at hvec
      set γ := qs'.B u₁ (n1VecAt inp' w')
      have hγ : γ ≠ 0 := fun h0 => by
        have hfix := (o4mTransvAct'_self_iff hv' hF' w' p₁).2 h0
        rw [hw'] at hfix; exact hne hfix.symm
      have hB_eq : β = c * γ ^ 2 := by
        have hB := congrArg (qs'.B u₁) hvec
        rw [qs'.B_smul_right, qs'.B_add_right, qs'.B_self, qs'.B_smul_right, zero_add] at hB
        change β = c * (γ * γ) at hB
        rw [hB]; ring
      have hc_eq : c⁻¹ = γ ^ 2 * β⁻¹ := by
        rw [hB_eq]; field_simp [hc, hγ]
      have hw_eq : γ⁻¹ • u₁ + (γ * β⁻¹) • u₂ = n1VecAt inp' w' := by
        funext k
        have hvk := congrFun hvec k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hvk ⊢
        have h1 : c⁻¹ * u₂ k = u₁ k + γ * n1VecAt inp' w' k := by
          rw [hvk, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        have h2 : γ * β⁻¹ * u₂ k = γ⁻¹ * u₁ k + n1VecAt inp' w' k := by
          have := congrArg (γ⁻¹ * ·) h1
          rw [← mul_assoc, hc_eq] at this
          calc γ * β⁻¹ * u₂ k = γ⁻¹ * (γ ^ 2 * β⁻¹) * u₂ k := by
                have : γ⁻¹ * γ ^ 2 = γ := by field_simp [hγ]
                rw [← mul_assoc, this]
            _ = γ⁻¹ * (u₁ k + γ * n1VecAt inp' w' k) := this
            _ = γ⁻¹ * u₁ k + (γ⁻¹ * γ) * n1VecAt inp' w' k := by ring
            _ = γ⁻¹ * u₁ k + n1VecAt inp' w' k := by rw [inv_mul_cancel₀ hγ, one_mul]
        have h20 : γ⁻¹ * u₁ k + γ⁻¹ * u₁ k = 0 := CharTwo.add_self_eq_zero _
        calc γ⁻¹ * u₁ k + γ * β⁻¹ * u₂ k
            = γ⁻¹ * u₁ k + (γ⁻¹ * u₁ k + n1VecAt inp' w' k) := by rw [h2]
          _ = (γ⁻¹ * u₁ k + γ⁻¹ * u₁ k) + n1VecAt inp' w' k := by ring
          _ = n1VecAt inp' w' k := by rw [h20, zero_add]
      apply (n1Equiv hv' hF').injective
      apply Subtype.ext
      dsimp only
      have hinv_inv : (γ⁻¹)⁻¹ * β⁻¹ = γ * β⁻¹ := by rw [inv_inv]
      have hQ_rhs : qs'.Q (γ⁻¹ • u₁ + ((γ⁻¹)⁻¹ * β⁻¹) • u₂) = 1 := by
        rw [hinv_inv, hw_eq]; exact (n1Equiv hv' hF' w').2
      have hn := congrArg Subtype.val
        ((n1Equiv hv' hF').apply_symm_apply ⟨γ⁻¹ • u₁ + ((γ⁻¹)⁻¹ * β⁻¹) • u₂, hQ_rhs⟩)
      change n1VecAt inp' _ = γ⁻¹ • u₁ + ((γ⁻¹)⁻¹ * β⁻¹) • u₂ at hn
      change n1VecAt inp' ((n1Equiv hv' hF').symm ⟨γ⁻¹ • u₁ + ((γ⁻¹)⁻¹ * β⁻¹) • u₂, _⟩) =
        n1VecAt inp' w'
      rw [hn, hinv_inv, hw_eq])
    right_inv := fun ⟨d, hd⟩ => Subtype.ext (by
      dsimp only
      have hQ_rhs : qs'.Q (d • u₁ + (d⁻¹ * β⁻¹) • u₂) = 1 := by
        rw [qs'.polar, qs'.Q_smul, qs'.Q_smul, sVecAt_Q hv' hF' p₁, sVecAt_Q hv' hF' p₂]
        simp only [qs'.B_smul_left, qs'.B_smul_right, mul_zero, add_zero, zero_add]
        change d * ((d⁻¹ * β⁻¹) * β) = 1
        rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one, mul_inv_cancel₀ hd]
      have hn := congrArg Subtype.val
        ((n1Equiv hv' hF').apply_symm_apply ⟨d • u₁ + (d⁻¹ * β⁻¹) • u₂, hQ_rhs⟩)
      change n1VecAt inp' _ = d • u₁ + (d⁻¹ * β⁻¹) • u₂ at hn
      rw [hn, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right, qs'.B_self,
        mul_zero, zero_add]
      change ((d⁻¹ * β⁻¹) * β)⁻¹ = d
      rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one, inv_inv]) }

private lemma o4m_W_pair_bij_symm_vec (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {p₁ p₂ : Fin inp'.sReps.length} (hne : p₁ ≠ p₂) (d : {d : F2qCarrier inp'.ops // d ≠ 0}) :
    n1VecAt inp' ((o4m_W_pair_bij hv' hF' hm2 hε hne).symm d).1 =
      d.1 • sVecAt inp' p₁ +
        (d.1⁻¹ * ((toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
          (sVecAt inp' p₁) (sVecAt inp' p₂))⁻¹) • sVecAt inp' p₂ := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u₁ := sVecAt inp' p₁
  let u₂ := sVecAt inp' p₂
  let β := qs'.B u₁ u₂
  have hβ : β ≠ 0 := o4m_B_ne_zero hv' hF' hm2 hε hne
  have hQ : qs'.Q (d.1 • u₁ + (d.1⁻¹ * β⁻¹) • u₂) = 1 := by
    rw [qs'.polar, qs'.Q_smul, qs'.Q_smul, sVecAt_Q hv' hF' p₁, sVecAt_Q hv' hF' p₂]
    simp only [qs'.B_smul_left, qs'.B_smul_right, mul_zero, add_zero, zero_add]
    change d.1 * ((d.1⁻¹ * β⁻¹) * β) = 1
    rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one, mul_inv_cancel₀ d.2]
  exact congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply ⟨d.1 • u₁ + (d.1⁻¹ * β⁻¹) • u₂, hQ⟩)

omit hv' hF' in
private noncomputable def o4m_div_mul_equiv :
    ({d : F2qCarrier inp'.ops // d ≠ 0} × {d : F2qCarrier inp'.ops // d ≠ 0}) ≃
      ({r : F2qCarrier inp'.ops // r ≠ 0} × {t : F2qCarrier inp'.ops // t ≠ 0}) :=
  let phi : {d : F2qCarrier inp'.ops // d ≠ 0} × {d : F2qCarrier inp'.ops // d ≠ 0} →
      {r : F2qCarrier inp'.ops // r ≠ 0} × {t : F2qCarrier inp'.ops // t ≠ 0} :=
    fun ⟨d₁, d₂⟩ => ⟨⟨d₁.1 / d₂.1, div_ne_zero d₁.2 d₂.2⟩, ⟨d₁.1 * d₂.1, mul_ne_zero d₁.2 d₂.2⟩⟩
  have hinj : Function.Injective phi := by
    rintro ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ ⟨⟨d₁', hd₁'⟩, ⟨d₂', hd₂'⟩⟩ h
    have hdiv : d₁ / d₂ = d₁' / d₂' := congrArg (fun p => p.1.1) h
    have hmul : d₁ * d₂ = d₁' * d₂' := congrArg (fun p => p.2.1) h
    have hsq : (d₁ - d₁') ^ 2 = 0 := by
      have hd : d₁ ^ 2 = d₁' ^ 2 := by
        calc d₁ ^ 2 = (d₁ / d₂) * (d₁ * d₂) := by field_simp [hd₂]
          _ = (d₁' / d₂') * (d₁' * d₂') := by rw [hdiv, hmul]
          _ = d₁' ^ 2 := by field_simp [hd₂']
      have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
        rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
      calc (d₁ - d₁') ^ 2 = d₁ ^ 2 - (2 : F2qCarrier inp'.ops) * d₁ * d₁' + d₁' ^ 2 := by ring
        _ = d₁ ^ 2 - 0 * d₁ * d₁' + d₁' ^ 2 := by rw [h2]
        _ = d₁' ^ 2 + d₁' ^ 2 := by rw [hd]; ring
        _ = 0 := CharTwo.add_self_eq_zero _
    have hd1_eq : d₁ = d₁' := sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    have hd2_eq : d₂ = d₂' := mul_left_cancel₀ hd₁ (by rw [← hd1_eq] at hmul; exact hmul)
    exact Prod.ext (Subtype.ext hd1_eq) (Subtype.ext hd2_eq)
  Equiv.ofBijective phi (Finite.injective_iff_bijective.1 hinj)

omit hv' hF' in
private lemma o4m_add_inv_ne_zero {r : F2qCarrier inp'.ops} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    r + r⁻¹ ≠ 0 := by
  intro h
  have hsq : r ^ 2 = 1 := by
    have h2 : r * (r + r⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_inv_cancel₀ hr0] at h2
    have h11 : r ^ 2 + 1 = 0 := by
      calc r ^ 2 + 1 = r * r + 1 := by ring
        _ = 0 := h2
    have hadd := congrArg (· + 1) h11
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd
    exact hadd
  have h0 : (r - 1) ^ 2 = 0 := by
    have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
      rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    calc (r - 1) ^ 2 = r ^ 2 - (2 : F2qCarrier inp'.ops) * r + 1 := by ring
      _ = 1 - 0 * r + 1 := by rw [hsq, h2]
      _ = 1 + 1 := by ring
      _ = 0 := CharTwo.add_self_eq_zero 1
  exact hr1 (sub_eq_zero.1 (sq_eq_zero_iff.1 h0))

omit hv' hF' in
private lemma o4m_tr_inv_add_inv_eq_zero {r : F2qCarrier inp'.ops} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    asTrace (F2qCarrier inp'.ops) (r + r⁻¹)⁻¹ = 0 := by
  rw [asTrace_eq_zero_iff]
  have hr1' : r + 1 ≠ 0 := fun h => hr1 (by
    have := congrArg (· + 1) h
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this)
  refine ⟨(r + 1)⁻¹, ?_⟩
  have hrr : r + r⁻¹ ≠ 0 := o4m_add_inv_ne_zero hr0 hr1
  apply mul_left_cancel₀ hrr
  rw [mul_inv_cancel₀ hrr]
  have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
    rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  have hr2 : r ^ 2 + 1 = (r + 1) ^ 2 := by
    calc r ^ 2 + 1 = r ^ 2 + (2 : F2qCarrier inp'.ops) * r + 1 := by rw [h2, zero_mul, add_zero]
      _ = (r + 1) ^ 2 := by ring
  have hsum : (r + 1)⁻¹ ^ 2 + (r + 1)⁻¹ = r / (r + 1) ^ 2 := by
    calc (r + 1)⁻¹ ^ 2 + (r + 1)⁻¹
        = (1 + (r + 1)) / (r + 1) ^ 2 := by field_simp [hr1']
      _ = (r + (1 + 1)) / (r + 1) ^ 2 := by ring
      _ = r / (r + 1) ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]
  rw [hsum]
  calc (r + r⁻¹) * (r / (r + 1) ^ 2)
      = ((r ^ 2 + 1) / r) * (r / (r + 1) ^ 2) := by field_simp [hr0, hr1']
    _ = ((r + 1) ^ 2 / r) * (r / (r + 1) ^ 2) := by rw [hr2]
    _ = 1 := by field_simp [hr0, hr1']

lemma o4m_eThetaVal_eq_zero_of_asTrace_inv_zero {α : ℂ}
    {k : F2qCarrier inp'.ops} (hk0 : k ≠ 0) (htr : asTrace (F2qCarrier inp'.ops) k⁻¹ = 0) :
    eThetaVal inp' hv' α hF' k = 0 := by
  by_contra hne
  have hs := eVal_ne_zero_imp_tr hv' hF' α hk0 hne
  simp [charTwoSign, htr] at hs

theorem vFiber'_dot_uVec'_self (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {p₀ s₁ : Fin inp'.sReps.length} (hne : p₀ ≠ s₁) :
    vFiber' inp' p₀ s₁ ⬝ᵥ uVec' inp' α p₀ s₁ = (inp'.q : ℂ) ^ 2 - 1 := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u₀ := sVecAt inp' p₀
  let u₁ := sVecAt inp' s₁
  let β := qs'.B u₀ u₁
  have hβ : β ≠ 0 := o4m_B_ne_zero hv' hF' hm2 hε hne
  have hentry : ∀ w₁ w₂ : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
      eThetaCMat inp' α w₁ w₂ = if w₁ = w₂ then ((inp'.q : ℂ) + 1)
        else eThetaVal inp' hv' α hF' (qs'.B (n1VecAt inp' w₁) (n1VecAt inp' w₂)) := fun w₁ w₂ => by
    have he := buildEThetaInt_entry_eq hv' hF' hp₀ hα w₁ w₂
    have hpow : (inp'.q : ℂ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
    rw [hpow, hε] at he; exact he
  simp only [uVec', dotProduct, Matrix.mulVec]
  rw [vFiber'_symm hv' hF' p₀ s₁]
  simp only [vFiber', ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp_rw [← Finset.sum_filter]
  obtain ⟨wBij, hwBij_vec⟩ :
      ∃ f : {w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length //
        HypSplitData.ksnTransvAct inp' w' p₀ = s₁} ≃ {d : F2qCarrier inp'.ops // d ≠ 0},
        ∀ d : {d : F2qCarrier inp'.ops // d ≠ 0},
          n1VecAt inp' (f.symm d).1 = d.1 • u₀ + (d.1⁻¹ * β⁻¹) • u₁ :=
    ⟨o4m_W_pair_bij hv' hF' hm2 hε hne, o4m_W_pair_bij_symm_vec hv' hF' hm2 hε hne⟩
  let eFilt : ↥(Finset.univ.filter fun w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length =>
      HypSplitData.ksnTransvAct inp' w' p₀ = s₁) ≃ {d : F2qCarrier inp'.ops // d ≠ 0} :=
    (Equiv.subtypeEquivRight (by simp)).trans wBij
  have hrewrite : (∑ w₁ ∈ Finset.univ.filter (fun w' => HypSplitData.ksnTransvAct inp' w' p₀ = s₁),
      ∑ w₂ ∈ Finset.univ.filter (fun w' => HypSplitData.ksnTransvAct inp' w' p₀ = s₁),
        eThetaCMat inp' α w₁ w₂) =
      ∑ d₁ : {d : F2qCarrier inp'.ops // d ≠ 0},
        ∑ d₂ : {d : F2qCarrier inp'.ops // d ≠ 0},
          if d₁ = d₂ then ((inp'.q : ℂ) + 1) else 0 := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter _)]
    refine Fintype.sum_equiv eFilt _ _ fun ⟨w₁, hw₁⟩ => ?_
    rw [← Finset.sum_coe_sort (Finset.univ.filter _)]
    refine Fintype.sum_equiv eFilt _ _ fun ⟨w₂, hw₂⟩ => ?_
    rw [hentry w₁ w₂]
    by_cases hw12 : w₁ = w₂
    · subst hw12; simp only [↓reduceIte]
    · have hd12 : eFilt ⟨w₁, hw₁⟩ ≠ eFilt ⟨w₂, hw₂⟩ := fun h =>
        hw12 (Subtype.ext_iff.1 (eFilt.injective h))
      simp only [hw12, hd12, ↓reduceIte]
      have hw₁_eq : wBij.symm (eFilt ⟨w₁, hw₁⟩) = ⟨w₁, (Finset.mem_filter.1 hw₁).2⟩ := by
        dsimp [eFilt]; exact wBij.left_inv _
      have hw₂_eq : wBij.symm (eFilt ⟨w₂, hw₂⟩) = ⟨w₂, (Finset.mem_filter.1 hw₂).2⟩ := by
        dsimp [eFilt]; exact wBij.left_inv _
      have hv1 := hwBij_vec (eFilt ⟨w₁, hw₁⟩)
      have hv2 := hwBij_vec (eFilt ⟨w₂, hw₂⟩)
      rw [hw₁_eq] at hv1; rw [hw₂_eq] at hv2
      set d₁ := (eFilt ⟨w₁, hw₁⟩).1
      set d₂ := (eFilt ⟨w₂, hw₂⟩).1
      have hd1_ne : d₁ ≠ 0 := (eFilt ⟨w₁, hw₁⟩).2
      have hd2_ne : d₂ ≠ 0 := (eFilt ⟨w₂, hw₂⟩).2
      have hB12 : qs'.B (n1VecAt inp' w₁) (n1VecAt inp' w₂) = d₁ / d₂ + d₂ / d₁ := by
        rw [hv1, hv2, qs'.B_add_left, qs'.B_add_right, qs'.B_add_right]
        simp only [qs'.B_smul_left, qs'.B_smul_right, qs'.B_self,
          qs'.B_symm u₁ u₀, mul_zero, add_zero, zero_add]
        have hB_eq : qs'.B u₀ u₁ = β := rfl
        rw [hB_eq]
        field_simp [hd1_ne, hd2_ne, hβ]
      rw [hB12]
      have hr0 : d₁ / d₂ ≠ 0 := div_ne_zero hd1_ne hd2_ne
      have hr1 : d₁ / d₂ ≠ 1 := fun h1 => hd12 (Subtype.ext ((div_eq_one_iff_eq hd2_ne).1 h1))
      have hrr : d₁ / d₂ + (d₁ / d₂)⁻¹ = d₁ / d₂ + d₂ / d₁ := by rw [inv_div]
      rw [← hrr]
      exact o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF'
        (o4m_add_inv_ne_zero hr0 hr1) (o4m_tr_inv_add_inv_eq_zero hr0 hr1)
  rw [hrewrite]
  have hinner : ∀ d₁ : {d : F2qCarrier inp'.ops // d ≠ 0},
      (∑ d₂ : {d : F2qCarrier inp'.ops // d ≠ 0},
        if d₁ = d₂ then ((inp'.q : ℂ) + 1) else 0) = ((inp'.q : ℂ) + 1) := fun d₁ => by
    simp [Finset.sum_ite_eq]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card {d : F2qCarrier inp'.ops // d ≠ 0} = inp'.q - 1 := by
    have heqv : {d : F2qCarrier inp'.ops // d ≠ 0} ≃
        ↥(Finset.univ.erase (0 : F2qCarrier inp'.ops)) :=
      { toFun := fun d => ⟨d.1, Finset.mem_erase.2 ⟨d.2, Finset.mem_univ _⟩⟩
        invFun := fun d => ⟨d.1, Finset.ne_of_mem_erase d.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, f2qCarrier_card]
  rw [hcard, Nat.cast_sub (by have := hv'.hq_ge2; omega), Nat.cast_one]
  ring

theorem vFiber'_dot_uVec'_ne (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {p₀ s₁ s₂ : Fin inp'.sReps.length} (hne1 : p₀ ≠ s₁) (hne2 : p₀ ≠ s₂) (h12 : s₁ ≠ s₂) :
    vFiber' inp' p₀ s₁ ⬝ᵥ uVec' inp' α p₀ s₂ = -1 := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u₀ := sVecAt inp' p₀
  let u₁ := sVecAt inp' s₁
  let u₂ := sVecAt inp' s₂
  let β₁ := qs'.B u₀ u₁
  let β₂ := qs'.B u₀ u₂
  let γ := qs'.B u₁ u₂
  have hβ₁ : β₁ ≠ 0 := o4m_B_ne_zero hv' hF' hm2 hε hne1
  have hβ₂ : β₂ ≠ 0 := o4m_B_ne_zero hv' hF' hm2 hε hne2
  have hγ : γ ≠ 0 := o4m_B_ne_zero hv' hF' hm2 hε h12
  let c : F2qCarrier inp'.ops := γ / (β₁ * β₂)
  have hc : c ≠ 0 := div_ne_zero hγ (mul_ne_zero hβ₁ hβ₂)
  have hsum_all := eThetaVal_sum_eq_zero' hv' hF' hm2 hε hp₀ hα
  have h0val : eThetaVal inp' hv' α hF' 0 = 1 := by
    unfold eThetaVal; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd rfl h]; simp [hε]
  simp only [uVec', dotProduct, Matrix.mulVec]
  rw [vFiber'_symm hv' hF' p₀ s₁, vFiber'_symm hv' hF' p₀ s₂]
  simp only [vFiber', ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  simp_rw [← Finset.sum_filter]
  obtain ⟨wBij1, hwBij1_vec⟩ :
      ∃ f : {w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length //
        HypSplitData.ksnTransvAct inp' w' p₀ = s₁} ≃ {d : F2qCarrier inp'.ops // d ≠ 0},
        ∀ d : {d : F2qCarrier inp'.ops // d ≠ 0},
          n1VecAt inp' (f.symm d).1 = d.1 • u₀ + (d.1⁻¹ * β₁⁻¹) • u₁ :=
    ⟨o4m_W_pair_bij hv' hF' hm2 hε hne1, o4m_W_pair_bij_symm_vec hv' hF' hm2 hε hne1⟩
  obtain ⟨wBij2, hwBij2_vec⟩ :
      ∃ f : {w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length //
        HypSplitData.ksnTransvAct inp' w' p₀ = s₂} ≃ {d : F2qCarrier inp'.ops // d ≠ 0},
        ∀ d : {d : F2qCarrier inp'.ops // d ≠ 0},
          n1VecAt inp' (f.symm d).1 = d.1 • u₀ + (d.1⁻¹ * β₂⁻¹) • u₂ :=
    ⟨o4m_W_pair_bij hv' hF' hm2 hε hne2, o4m_W_pair_bij_symm_vec hv' hF' hm2 hε hne2⟩
  let eFilt1 : ↥(Finset.univ.filter fun w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length =>
      HypSplitData.ksnTransvAct inp' w' p₀ = s₁) ≃ {d : F2qCarrier inp'.ops // d ≠ 0} :=
    (Equiv.subtypeEquivRight (by simp)).trans wBij1
  let eFilt2 : ↥(Finset.univ.filter fun w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length =>
      HypSplitData.ksnTransvAct inp' w' p₀ = s₂) ≃ {d : F2qCarrier inp'.ops // d ≠ 0} :=
    (Equiv.subtypeEquivRight (by simp)).trans wBij2
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun w' => HypSplitData.ksnTransvAct inp' w' p₀ = s₁)]
  have hterm : (∑ w₁ : ↥(Finset.univ.filter fun w' => HypSplitData.ksnTransvAct inp' w' p₀ = s₁),
      ∑ w₂ ∈ Finset.univ.filter (fun w' => HypSplitData.ksnTransvAct inp' w' p₀ = s₂),
        eThetaCMat inp' α w₁.1 w₂) =
      ∑ p : {r : F2qCarrier inp'.ops // r ≠ 0} × {t : F2qCarrier inp'.ops // t ≠ 0},
        eThetaVal inp' hv' α hF' ((p.1.1 + p.1.1⁻¹) + c * p.2.1⁻¹) := by
    have hbij1 : (∑ w₁ : ↥(Finset.univ.filter fun w' => HypSplitData.ksnTransvAct inp' w' p₀ = s₁),
        ∑ w₂ ∈ Finset.univ.filter (fun w' => HypSplitData.ksnTransvAct inp' w' p₀ = s₂),
          eThetaCMat inp' α w₁.1 w₂) =
        ∑ d : {d : F2qCarrier inp'.ops // d ≠ 0} × {d : F2qCarrier inp'.ops // d ≠ 0},
          eThetaVal inp' hv' α hF' ((d.1.1 / d.2.1 + d.2.1 / d.1.1) + c * (d.1.1 * d.2.1)⁻¹) := by
      rw [Fintype.sum_prod_type]
      refine Fintype.sum_equiv eFilt1 _ _ fun ⟨w₁, hw₁⟩ => ?_
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun w' => HypSplitData.ksnTransvAct inp' w' p₀ = s₂)]
      refine Fintype.sum_equiv eFilt2 _ _ fun ⟨w₂, hw₂⟩ => ?_
      have hw12 : w₁ ≠ w₂ := fun h => h12 (by
        have h1' := (Finset.mem_filter.1 hw₁).2
        have h2' := (Finset.mem_filter.1 hw₂).2
        rw [← h1', ← h2', h])
      have he := buildEThetaInt_entry_eq hv' hF' hp₀ hα w₁ w₂
      simp only [hw12, ↓reduceIte] at he
      rw [he]
      have hw₁_eq : wBij1.symm (eFilt1 ⟨w₁, hw₁⟩) = ⟨w₁, (Finset.mem_filter.1 hw₁).2⟩ := by
        dsimp [eFilt1]; exact wBij1.left_inv _
      have hw₂_eq : wBij2.symm (eFilt2 ⟨w₂, hw₂⟩) = ⟨w₂, (Finset.mem_filter.1 hw₂).2⟩ := by
        dsimp [eFilt2]; exact wBij2.left_inv _
      have hv1 := hwBij1_vec (eFilt1 ⟨w₁, hw₁⟩)
      have hv2 := hwBij2_vec (eFilt2 ⟨w₂, hw₂⟩)
      rw [hw₁_eq] at hv1; rw [hw₂_eq] at hv2
      set d₁ := (eFilt1 ⟨w₁, hw₁⟩).1
      set d₂ := (eFilt2 ⟨w₂, hw₂⟩).1
      have hd1_ne : d₁ ≠ 0 := (eFilt1 ⟨w₁, hw₁⟩).2
      have hd2_ne : d₂ ≠ 0 := (eFilt2 ⟨w₂, hw₂⟩).2
      congr 1
      rw [hv1, hv2, qs'.B_add_left, qs'.B_add_right, qs'.B_add_right]
      simp only [qs'.B_smul_left, qs'.B_smul_right, qs'.B_self,
        qs'.B_symm u₁ u₀, mul_zero, zero_add]
      have hB1_eq : qs'.B u₀ u₁ = β₁ := rfl
      have hB2_eq : qs'.B u₀ u₂ = β₂ := rfl
      have hG_eq : qs'.B u₁ u₂ = γ := rfl
      rw [hB1_eq, hB2_eq, hG_eq]
      dsimp only [c]
      field_simp [hd1_ne, hd2_ne, hβ₁, hβ₂]; ring
    rw [hbij1]
    exact Fintype.sum_equiv (o4m_div_mul_equiv (inp' := inp')) _ _ fun ⟨d₁, d₂⟩ => by
      dsimp [o4m_div_mul_equiv]
      rw [inv_div]
  rw [hterm, Fintype.sum_prod_type]
  have hinner : ∀ r : {r : F2qCarrier inp'.ops // r ≠ 0},
      (∑ t : {t : F2qCarrier inp'.ops // t ≠ 0},
        eThetaVal inp' hv' α hF' ((r.1 + r.1⁻¹) + c * t.1⁻¹)) =
      - eThetaVal inp' hv' α hF' (r.1 + r.1⁻¹) := fun r => by
    let s₀ := r.1 + r.1⁻¹
    let eK : {t : F2qCarrier inp'.ops // t ≠ 0} ≃ {k : F2qCarrier inp'.ops // k ≠ s₀} :=
      { toFun := fun t => ⟨s₀ + c * t.1⁻¹, fun h => by
          have hc0 : c * t.1⁻¹ = 0 := by
            have := congrArg (s₀ + ·) h
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at this
            exact this
          exact (mul_ne_zero hc (inv_ne_zero t.2)) hc0⟩
        invFun := fun k => ⟨c * (k.1 + s₀)⁻¹, by
          refine mul_ne_zero hc (inv_ne_zero fun h => k.2 ?_)
          have := congrArg (· + s₀) h
          rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this⟩
        left_inv := fun t => Subtype.ext (by
          dsimp only
          have hsum : s₀ + c * t.1⁻¹ + s₀ = c * t.1⁻¹ := by
            rw [add_comm s₀ (c * t.1⁻¹), add_assoc, CharTwo.add_self_eq_zero, add_zero]
          rw [hsum]; field_simp [hc, t.2])
        right_inv := fun k => Subtype.ext (by
          dsimp only
          have hk0 : k.1 + s₀ ≠ 0 := fun h => k.2 (by
            have := congrArg (· + s₀) h
            rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this)
          calc s₀ + c * (c * (k.1 + s₀)⁻¹)⁻¹
              = s₀ + (c * c⁻¹) * (k.1 + s₀) := by rw [mul_inv, inv_inv]; ring
            _ = s₀ + (k.1 + s₀) := by rw [mul_inv_cancel₀ hc, one_mul]
            _ = k.1 := by rw [add_comm k.1 s₀, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]) }
    rw [Fintype.sum_equiv eK (fun t => eThetaVal inp' hv' α hF' ((r.1 + r.1⁻¹) + c * t.1⁻¹))
      (fun k => eThetaVal inp' hv' α hF' k.1) fun _ => rfl]
    have hsum_er : (∑ k : {k : F2qCarrier inp'.ops // k ≠ s₀}, eThetaVal inp' hv' α hF' k.1) =
        ∑ k ∈ Finset.univ.erase s₀, eThetaVal inp' hv' α hF' k := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase s₀)]
      exact Fintype.sum_equiv
        { toFun := fun k => ⟨k.1, Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩⟩
          invFun := fun k => ⟨k.1, Finset.ne_of_mem_erase k.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun _ => rfl
    rw [hsum_er]
    have h1 := Finset.add_sum_erase Finset.univ (fun k => eThetaVal inp' hv' α hF' k) (Finset.mem_univ s₀)
    rw [hsum_all] at h1
    linear_combination h1
  simp_rw [hinner]
  let r₁ : {r : F2qCarrier inp'.ops // r ≠ 0} := ⟨1, one_ne_zero⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)]
  have hr1_val : -eThetaVal inp' hv' α hF' (r₁.1 + r₁.1⁻¹) = -1 := by
    simp only [r₁, inv_one, CharTwo.add_self_eq_zero, h0val]
  have hr_ne_zero : ∑ r ∈ Finset.univ.erase r₁, -eThetaVal inp' hv' α hF' (r.1 + r.1⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : r.1 ≠ 1 := fun h => (Finset.ne_of_mem_erase hr) (Subtype.ext h)
    rw [o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF'
      (o4m_add_inv_ne_zero r.2 hr1) (o4m_tr_inv_add_inv_eq_zero r.2 hr1), neg_zero]
  rw [hr1_val, hr_ne_zero, add_zero]

theorem uVec'_dot_uVec' (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {p₀ s₁ s₂ : Fin inp'.sReps.length} (hne1 : p₀ ≠ s₁) (hne2 : p₀ ≠ s₂) :
    uVec' inp' α p₀ s₁ ⬝ᵥ uVec' inp' α p₀ s₂ =
      ((inp'.q : ℂ) * ((inp'.q : ℂ) + 1)) *
        (if s₁ = s₂ then (inp'.q : ℂ) ^ 2 - 1 else -1) := by
  have hsymm : ∀ i j, eThetaCMat inp' α i j = eThetaCMat inp' α j i := fun i j => by
    have hs := congrFun (congrFun (eThetaCMat_symm hv' hp₀ hα) j) i
    simpa [Matrix.transpose_apply] using hs
  have hsq : eThetaCMat inp' α * eThetaCMat inp' α =
      ((inp'.q : ℂ) * ((inp'.q : ℂ) + 1)) • eThetaCMat inp' α := by
    have h := eThetaCMat_sq_eq hv' hp₀ hα
    have hpow : (inp'.q : ℂ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
    rwa [hpow] at h
  have hdot : uVec' inp' α p₀ s₁ ⬝ᵥ uVec' inp' α p₀ s₂ =
      ((inp'.q : ℂ) * ((inp'.q : ℂ) + 1)) * (vFiber' inp' p₀ s₁ ⬝ᵥ uVec' inp' α p₀ s₂) := by
    change (eThetaCMat inp' α *ᵥ vFiber' inp' p₀ s₁) ⬝ᵥ
        (eThetaCMat inp' α *ᵥ vFiber' inp' p₀ s₂) = _
    calc (eThetaCMat inp' α *ᵥ vFiber' inp' p₀ s₁) ⬝ᵥ
          (eThetaCMat inp' α *ᵥ vFiber' inp' p₀ s₂)
        = ∑ w, (∑ j, eThetaCMat inp' α w j * vFiber' inp' p₀ s₁ j) *
            (eThetaCMat inp' α *ᵥ vFiber' inp' p₀ s₂) w := rfl
      _ = ∑ j, vFiber' inp' p₀ s₁ j *
            (∑ w, eThetaCMat inp' α j w * (eThetaCMat inp' α *ᵥ vFiber' inp' p₀ s₂) w) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => ?_
          rw [hsymm w j]; ring
      _ = ∑ j, ∑ w, ∑ k,
            vFiber' inp' p₀ s₁ j * eThetaCMat inp' α j w * eThetaCMat inp' α w k *
              vFiber' inp' p₀ s₂ k := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun w _ =>
            Finset.sum_congr rfl fun k _ => by ring
      _ = vFiber' inp' p₀ s₁ ⬝ᵥ ((eThetaCMat inp' α * eThetaCMat inp' α) *ᵥ vFiber' inp' p₀ s₂) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by ring
      _ = ((inp'.q : ℂ) * ((inp'.q : ℂ) + 1)) * (vFiber' inp' p₀ s₁ ⬝ᵥ uVec' inp' α p₀ s₂) := by
          rw [hsq]
          simp only [uVec', dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hdot]
  congr 1
  split_ifs with h12
  · subst h12; exact vFiber'_dot_uVec'_self hv' hF' hm2 hε hp₀ hα hne1
  · exact vFiber'_dot_uVec'_ne hv' hF' hm2 hε hp₀ hα hne1 hne2 h12

/-- For `O⁻_4(q)` and any distinct `p₀ ≠ p₁`, the `(q² - 1) × (q² - 1)` Gram matrix of
`{uVec' p₀ s' | s' ≠ p₀, p₁}` is invertible (`det ≠ 0`). -/
theorem uVec'_minor_det_ne_zero (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {p₀ p₁ : Fin inp'.sReps.length} (hp01 : p₀ ≠ p₁) :
    (Matrix.of fun i j : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁} =>
      uVec' inp' α p₀ i.1 ⬝ᵥ uVec' inp' α p₀ j.1).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let s : ℂ := ∑ j : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁}, v j
  have hq2 : (2 : ℂ) ≤ inp'.q := by exact_mod_cast hv'.hq_ge2
  have hC_ne : (inp'.q : ℂ) * ((inp'.q : ℂ) + 1) ≠ 0 := by positivity
  have hqsq_ne : (inp'.q : ℂ) ^ 2 ≠ 0 := by positivity
  have hrow : ∀ i : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁},
      (inp'.q : ℂ) ^ 2 * v i = s := fun i => by
    have hi := congrFun hv0 i
    simp only [Matrix.mulVec, Matrix.of_apply, Pi.zero_apply] at hi
    have hent : ∀ j : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁},
        uVec' inp' α p₀ i.1 ⬝ᵥ uVec' inp' α p₀ j.1 =
          ((inp'.q : ℂ) * ((inp'.q : ℂ) + 1)) *
            (if i = j then (inp'.q : ℂ) ^ 2 - 1 else -1) := fun j => by
      rw [uVec'_dot_uVec' hv' hF' hm2 hε hp₀ hα i.2.1.symm j.2.1.symm]
      congr 1
      by_cases hij : i = j
      · simp [hij]
      · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [hij, hij']
    change (∑ j : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁},
        (uVec' inp' α p₀ i.1 ⬝ᵥ uVec' inp' α p₀ j.1) * v j) = 0 at hi
    have hmul : ∀ j : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁},
        (((inp'.q : ℂ) * ((inp'.q : ℂ) + 1)) *
          (if i = j then (inp'.q : ℂ) ^ 2 - 1 else -1)) * v j =
        ((inp'.q : ℂ) * ((inp'.q : ℂ) + 1)) *
          ((if i = j then (inp'.q : ℂ) ^ 2 - 1 else -1) * v j) := fun j => mul_assoc _ _ _
    simp_rw [hent, hmul] at hi
    rw [← Finset.mul_sum] at hi
    have h0 := (mul_eq_zero.1 hi).resolve_left hC_ne
    have hsplit : (∑ j : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁},
        (if i = j then (inp'.q : ℂ) ^ 2 - 1 else -1) * v j) =
        (inp'.q : ℂ) ^ 2 * v i - s := by
      have hterm : ∀ j : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁},
          (if i = j then (inp'.q : ℂ) ^ 2 - 1 else -1) * v j =
            (if i = j then (inp'.q : ℂ) ^ 2 * v j else 0) - v j := fun j => by
        by_cases hij : i = j
        · simp [hij]; ring
        · simp [hij]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp [s]
    rw [hsplit] at h0
    exact sub_eq_zero.1 h0
  have hsum_rows : (inp'.q : ℂ) ^ 2 * s =
      ((Fintype.card {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁} : ℕ) : ℂ) * s := by
    calc (inp'.q : ℂ) ^ 2 * s = ∑ i, (inp'.q : ℂ) ^ 2 * v i := by simp [s, Finset.mul_sum]
      _ = ∑ _i : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁}, s :=
          Finset.sum_congr rfl fun i _ => hrow i
      _ = _ := by simp [nsmul_eq_mul]
  have hcard : Fintype.card {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁} = inp'.q ^ 2 - 1 := by
    have hs := o4m_sCard_eq hv' hm2 hε
    have heqv : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁} ≃
        {s' ∈ (Finset.univ.erase p₀).erase p₁ | True} :=
      { toFun := fun s' => ⟨s'.1, Finset.mem_filter.2
          ⟨Finset.mem_erase.2 ⟨s'.2.2, Finset.mem_erase.2 ⟨s'.2.1, Finset.mem_univ _⟩⟩, trivial⟩⟩
        invFun := fun s' => ⟨s'.1,
          Finset.ne_of_mem_erase (Finset.mem_erase.1 (Finset.mem_filter.1 s'.2).1).2,
          Finset.ne_of_mem_erase (Finset.mem_filter.1 s'.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe]
    simp only [Finset.filter_true]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hp01.symm, Finset.mem_univ p₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin, hs]
    omega
  rw [hcard, Nat.cast_sub (by have := hv'.hq_ge2; nlinarith), Nat.cast_pow, Nat.cast_one] at hsum_rows
  have hs0 : s = 0 := by linear_combination hsum_rows
  apply hv_ne
  funext i
  have hqi := hrow i
  rw [hs0] at hqi
  exact (mul_eq_zero.1 hqi).resolve_left hqsq_ne

end O4mGram

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
