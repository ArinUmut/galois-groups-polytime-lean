/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO6Minus

/-!
# Genuine `O⁻_6(2^f)` Block Construction, `A₀` Invertibility, `E₀ = 0`, `D'` Rank, and `O⁻_4` Adjacency

Builds the concrete `O6mKSNBlock` decomposition of `mProjKSNMatrix` for any `ValidOrth2fGeomInput`
with `m₀ = 3, ε = -1`, proves `A₀` invertibility (`thm32_ker_Mproj_1SOut`), `E₀ = 0`, `D'(S_out) = 0`,
`rk D'(y_{S'}) = q²` (`o4m_three_point_rank_q2`), and the `O⁻_4(q)` adjacency identities
`A'₀ E_{θ'} = (q - 1) E_{θ'}` and `A'_k E_{θ'} = 0` (`Tr(k⁻¹) = 0`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section O4mAdjacencyIdentities

private lemma o4m_d0_eq (q : ℕ) :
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

private lemma o4m_wTheta_row_length (inp' : Orth2fGeomInput) (hv' : ValidOrth2fQuad inp') :
    let Wθ' := (buildWThetaBlock inp').get (buildWThetaBlock_isSome hv')
    let p₀ := smallestOddPrimeDiv (inp'.q + 1)
    ∀ a ∈ Wθ', ∀ p ∈ a, p.length ≤ (cycPsi p₀).length := by
  intro Wθ' p₀
  have hp3 : 3 ≤ p₀ := three_le_smallestOddPrimeDiv_add_one hv'.hq_ge2 hv'.hq_even
  let E_rows := (buildEThetaInt inp').get (buildEThetaInt_isSome hv')
  have hE_eq : buildEThetaInt inp' = some E_rows :=
    (Option.some_get (buildEThetaInt_isSome hv')).symm
  have hW_eq : Wθ' = (selectIndepRowDataCyc (cycPsi p₀ ++ [1]) E_rows.length E_rows).map
      (List.map (padPoly (p₀ - 1))) := by
    have h1 : buildWThetaBlock inp' = some ((selectIndepRowDataCyc (cycPsi p₀ ++ [1]) E_rows.length E_rows).map
        (List.map (padPoly (p₀ - 1)))) := by
      unfold buildWThetaBlock
      rw [hE_eq]
    exact Option.some.inj ((Option.some_get (buildWThetaBlock_isSome hv')).trans h1)
  rw [hW_eq]
  intro a ha p hp
  rw [List.mem_map] at ha
  obtain ⟨r, _, rfl⟩ := ha
  rw [List.mem_map] at hp
  obtain ⟨q, _, rfl⟩ := hp
  rw [padPoly_length, cycPsi_length]

lemma polyEvalC_wTheta_eq (inp' : Orth2fGeomInput) (hv' : ValidOrth2fQuad inp')
    (α : ℂ) (a : Fin ((buildWThetaBlock inp').get (buildWThetaBlock_isSome hv')).length)
    (u : Fin (enumN1Vecs inp'.ops inp'.qMat).length) :
    let Wθ' := (buildWThetaBlock inp').get (buildWThetaBlock_isSome hv')
    let p₀ := smallestOddPrimeDiv (inp'.q + 1)
    mProjKSNWθMat (cycPsi p₀).length Wθ'.length (enumN1Vecs inp'.ops inp'.qMat).length Wθ' α a u =
      polyEvalC ((Wθ'[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α := by
  intro Wθ' p₀
  have hlen : (Wθ'[a].getD u.1 []).length ≤ (cycPsi p₀).length := by
    by_cases hu : u.1 < Wθ'[a].length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
      exact o4m_wTheta_row_length inp' hv' _ (List.getElem_mem a.2) _ (List.getElem_mem hu)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        List.length_nil]
      exact Nat.zero_le _
  have h1 := polyEvalC_eq_sum_fin (Wθ'[a].getD u.1 []) (cycPsi p₀).length hlen α
  rw [← h1]
  dsimp only [mProjKSNWθMat, Wθ']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a.2, Option.getD_some]
  rfl

lemma o4m_find_nonorth_sRep {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2] (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    (u : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops)
    (huQ : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q u = 1) :
    ∃ s₀ : Fin inp'.sReps.length,
      (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (sVecAt inp' s₀) u ≠ 0 := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  have hS_eq := o4m_sCard_eq hv' hm2 hε
  have hS_pos : 0 < inp'.sReps.length := by rw [hS_eq]; positivity
  let s1 : Fin inp'.sReps.length := ⟨0, hS_pos⟩
  by_cases hB1 : qs'.B (sVecAt inp' s1) u ≠ 0
  · exact ⟨s1, hB1⟩
  · push Not at hB1
    have hq2 : 2 ≤ inp'.q := hv'.hq_ge2
    have hgt : 2 < inp'.sReps.length := by rw [hS_eq]; nlinarith
    let s2 : Fin inp'.sReps.length := ⟨1, by omega⟩
    have hs2 : s2 ≠ s1 := fun h => by simp [s1, s2] at h
    let β := qs'.B (sVecAt inp' s1) (sVecAt inp' s2)
    have hβ : β ≠ 0 := o4m_B_ne_zero hv' hF' hm2 hε hs2.symm
    by_cases hB2 : qs'.B (sVecAt inp' s2) u ≠ 0
    · exact ⟨s2, hB2⟩
    · push Not at hB2
      let f₁ := β⁻¹ • sVecAt inp' s2
      have hef : qs'.B (sVecAt inp' s1) f₁ = 1 := by
        change qs'.B (sVecAt inp' s1) (β⁻¹ • sVecAt inp' s2) = 1
        rw [qs'.B_smul_right]; exact inv_mul_cancel₀ hβ
      have hBf1 : qs'.B f₁ u = 0 := by
        change qs'.B (β⁻¹ • sVecAt inp' s2) u = 0
        rw [qs'.B_smul_left, hB2, mul_zero]
      have hu_ne0 : u ≠ 0 := fun h0 => by
        have : qs'.Q 0 = 0 := by simpa using qs'.Q_smul 0 0
        rw [← h0, huQ] at this; exact one_ne_zero this
      have hnot0 : ¬ ∀ v, qs'.B u v = 0 := fun h => hu_ne0 (by
        have hz : (0 : F2qCarrier inp'.ops) = ⟨inp'.ops.zero⟩ := f2q_zero_def' hv'.hops hF'
        have h0 := hv'.hB_nondeg u fun v => congrArg F2qCarrier.val ((h v).trans hz)
        funext k; rw [congrFun h0 k, ← hz]; rfl)
      push Not at hnot0
      obtain ⟨x₀, hx₀⟩ := hnot0
      let x := x₀ + qs'.B f₁ x₀ • sVecAt inp' s1 + qs'.B (sVecAt inp' s1) x₀ • f₁
      have hx_s1 : qs'.B (sVecAt inp' s1) x = 0 := by
        rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
          qs'.B_self, hef, mul_zero, mul_one, add_zero, CharTwo.add_self_eq_zero]
      have hx_f1 : qs'.B f₁ x = 0 := by
        have hf1e : qs'.B f₁ (sVecAt inp' s1) = 1 := by rw [qs'.B_symm, hef]
        rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
          hf1e, qs'.B_self, mul_one, mul_zero, add_zero, CharTwo.add_self_eq_zero]
      have hxu : qs'.B x u ≠ 0 := by
        simp only [x, qs'.B_add_left, qs'.B_smul_left, hB1, hBf1, mul_zero, add_zero, zero_add]
        exact fun h => hx₀ (by rwa [qs'.B_symm])
      let v := qs'.Q x • sVecAt inp' s1 + f₁ + x
      have hv_ne0 : v ≠ 0 := fun h0 => hxu (by
        have hB0 : qs'.B v u = 0 := by rw [h0]; simpa using qs'.B_smul_left 0 0 u
        rw [qs'.B_add_left, qs'.B_add_left, qs'.B_smul_left, hB1, hBf1, mul_zero, zero_add, zero_add] at hB0
        exact hB0)
      have hvQ : qs'.Q v = 0 := by
        have hs1Q : qs'.Q (sVecAt inp' s1) = 0 := sVecAt_Q hv' hF' s1
        have hQf1 : qs'.Q f₁ = 0 := by rw [qs'.Q_smul, sVecAt_Q hv' hF' s2, mul_zero]
        have h1 : qs'.B (sVecAt inp' s1) f₁ = 1 := hef
        simp only [v, qs'.polar, qs'.Q_smul, hs1Q, mul_zero, add_zero, qs'.B_smul_left,
          qs'.B_add_left, hx_s1, hx_f1, hQf1, h1, mul_one, zero_add]
        exact CharTwo.add_self_eq_zero _
      obtain ⟨s₀, lam, hlam, hs0⟩ := sRepOfVec hv' hF' v hv_ne0 hvQ
      refine ⟨s₀, fun h0 => hxu ?_⟩
      have hBv : qs'.B v u = 0 := by
        have := congrArg (lam⁻¹ * ·) h0
        rw [mul_zero, hs0, qs'.B_smul_left, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul] at this
        exact this
      rwa [qs'.B_add_left, qs'.B_add_left, qs'.B_smul_left, hB1, hBf1, mul_zero, zero_add, zero_add] at hBv

private lemma o4m_add_eq_zero_iff {F : Type*} [Field F] [CharP F 2] (a b : F) :
    a + b = 0 ↔ a = b :=
  ⟨fun h => by
    calc a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b) + b := (add_assoc _ _ _).symm
      _ = b := by rw [h, zero_add],
   fun h => by rw [h, CharTwo.add_self_eq_zero]⟩

private lemma o4m_quad_eq_roots {F : Type*} [Field F] [CharP F 2] [Fintype F]
    {k₁ c : F} (hc : c ≠ 0) (hk1 : k₁ ≠ 0) (htr1 : asTrace F k₁⁻¹ = 0)
    (htrc : asTrace F c⁻¹ = 0) :
    ∃ (r₁ r₂ : F), r₁ ^ 2 + k₁ * r₁ + 1 = 0 ∧ r₂ ^ 2 + k₁ * r₂ + 1 = 0 ∧
      r₁ * r₂ = 1 ∧ r₁ + r₂ = k₁ ∧
    ∃ (s₁ s₂ : F), s₁ ^ 2 + c * s₁ + 1 = 0 ∧ s₂ ^ 2 + c * s₂ + 1 = 0 ∧
      s₁ * s₂ = 1 ∧ s₁ + s₂ = c := by
  have hfrom : ∀ (k : F) (hk : k ≠ 0), asTrace F k⁻¹ = 0 →
      ∃ r₁ r₂ : F, r₁ ^ 2 + k * r₁ + 1 = 0 ∧ r₂ ^ 2 + k * r₂ + 1 = 0 ∧
        r₁ * r₂ = 1 ∧ r₁ + r₂ = k := fun k hk htr => by
    have htr2 : asTrace F (k⁻¹ ^ 2) = 0 := by rw [asTrace_sq]; exact htr
    obtain ⟨t, ht⟩ := (asTrace_eq_zero_iff (x := k⁻¹ ^ 2)).1 htr2
    have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    refine ⟨k * t, k * (t + 1), ?_, ?_, ?_, ?_⟩
    · calc (k * t) ^ 2 + k * (k * t) + 1
          = k ^ 2 * (t ^ 2 + t) + 1 := by ring
        _ = (k * k⁻¹) ^ 2 + 1 := by rw [ht]; ring
        _ = 1 + 1 := by rw [mul_inv_cancel₀ hk, one_pow]
        _ = 0 := CharTwo.add_self_eq_zero 1
    · calc (k * (t + 1)) ^ 2 + k * (k * (t + 1)) + 1
          = k ^ 2 * (t ^ 2 + t) + (2 : F) * (k ^ 2 * t + k ^ 2) + 1 := by ring
        _ = k ^ 2 * (k⁻¹ ^ 2) + 0 * (k ^ 2 * t + k ^ 2) + 1 := by rw [ht, h2]
        _ = (k * k⁻¹) ^ 2 + 1 := by ring
        _ = 1 + 1 := by rw [mul_inv_cancel₀ hk, one_pow]
        _ = 0 := CharTwo.add_self_eq_zero 1
    · calc (k * t) * (k * (t + 1)) = k ^ 2 * (t ^ 2 + t) := by ring
        _ = k ^ 2 * (k⁻¹ ^ 2) := by rw [ht]
        _ = (k * k⁻¹) ^ 2 := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hk, one_pow]
    · calc k * t + k * (t + 1) = k * ((2 : F) * t + 1) := by ring
        _ = k := by rw [h2, zero_mul, zero_add, mul_one]
  obtain ⟨r₁, r₂, hr⟩ := hfrom k₁ hk1 htr1
  obtain ⟨s₁, s₂, hs⟩ := hfrom c hc htrc
  exact ⟨r₁, r₂, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, s₁, s₂, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩

private lemma o4m_aniso_Q0_unique {F V' : Type*} [Field F] [CharP F 2]
    [AddCommGroup V'] [Module F V'] [Finite V'] (qs' : Char2QuadSpace F V')
    (hcard1 : (Nat.card {w' : V' // qs'.Q w' = 0} : ℤ) = 1) {w' : V'} (hw' : qs'.Q w' = 0) :
    w' = 0 := by
  by_contra hne
  haveI : Fintype {w' : V' // qs'.Q w' = 0} := Fintype.ofFinite _
  have h0Q : qs'.Q (0 : V') = 0 := by simpa using qs'.Q_smul 0 0
  have hne_sub : (⟨0, h0Q⟩ : {w' : V' // qs'.Q w' = 0}) ≠ ⟨w', hw'⟩ :=
    fun h => hne (congrArg Subtype.val h).symm
  have hc2 : 2 ≤ Nat.card {w' : V' // qs'.Q w' = 0} := by
    rw [Nat.card_eq_fintype_card]
    calc 2 = ({⟨0, h0Q⟩, ⟨w', hw'⟩} : Finset {w' : V' // qs'.Q w' = 0}).card :=
          (Finset.card_pair hne_sub).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
  have h1 : Nat.card {w' : V' // qs'.Q w' = 0} = 1 := by exact_mod_cast hcard1
  omega

private lemma o4m_adj_eTheta_diag {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2] (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (k₁ : F2qCarrier inp'.ops)
    (hk₁ : k₁ = 0 ∨ asTrace (F2qCarrier inp'.ops) k₁⁻¹ = 0)
    (i : Fin (enumN1Vecs inp'.ops inp'.qMat).length) :
    (∑ w : {w : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops //
          (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q w = 1},
        (if w.1 ≠ n1VecAt inp' i ∧
            (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' i) w.1 = k₁
          then (1 : ℂ) else 0) *
          (if w.1 = n1VecAt inp' i then ((inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ))
           else eThetaVal inp' hv' α hF'
            ((toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B w.1 (n1VecAt inp' i)))) =
      if k₁ = 0 then ((inp'.q : ℂ) - 1) * ((inp'.q : ℂ) + 1) else 0 := by
  let qs := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u := n1VecAt inp' i
  have huQ : qs.Q u = 1 := (n1Equiv hv' hF' i).2
  let dθ : ℂ := (inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ)
  have hev0 : eThetaVal inp' hv' α hF' 0 = 1 := by
    unfold eThetaVal; dsimp only; rw [if_pos rfl, hε]; norm_num
  let N1V := {w : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs.Q w = 1}
  have hterm : ∀ w : N1V,
      (if w.1 ≠ u ∧ qs.B u w.1 = k₁ then (1 : ℂ) else 0) *
        (if w.1 = u then dθ else eThetaVal inp' hv' α hF' (qs.B w.1 u)) =
      if w.1 ≠ u ∧ qs.B u w.1 = k₁ then eThetaVal inp' hv' α hF' k₁ else 0 := fun w => by
    by_cases hw : w.1 ≠ u ∧ qs.B u w.1 = k₁
    · rw [if_pos hw, one_mul, if_neg hw.1, if_pos hw, qs.B_symm w.1 u, hw.2]
    · rw [if_neg hw, zero_mul, if_neg hw]
  trans ∑ w : N1V, if w.1 ≠ u ∧ qs.B u w.1 = k₁ then eThetaVal inp' hv' α hF' k₁ else 0
  · exact Finset.sum_congr rfl fun w _ => hterm w
  rcases eq_or_ne k₁ 0 with rfl | hk1_ne
  · simp only [↓reduceIte, hev0]
    obtain ⟨s₀, hs₀⟩ := o4m_find_nonorth_sRep hv' hF' hm2 hε u huQ
    let e : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops := (qs.B (sVecAt inp' s₀) u)⁻¹ • sVecAt inp' s₀
    have heQ : qs.Q e = 0 := by rw [qs.Q_smul, sVecAt_Q hv' hF' s₀, mul_zero]
    have heu : qs.B e u = 1 := by
      change qs.B ((qs.B (sVecAt inp' s₀) u)⁻¹ • sVecAt inp' s₀) u = 1
      rw [qs.B_smul_left, inv_mul_cancel₀ hs₀]
    let f : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops := u + e
    have hfQ : qs.Q f = 0 := by
      rw [qs.polar, huQ, heQ, qs.B_symm, heu, add_zero, CharTwo.add_self_eq_zero]
    have hef : qs.B e f = 1 := by rw [qs.B_add_right, heu, qs.B_self, add_zero]
    let split := hyperbolicSplitEquiv qs e f heQ hfQ hef
    let V' := perpSubmodule qs e f
    haveI : Fintype V' := Fintype.ofFinite V'
    let qs' := restrictQuadSpace qs V'
    have hdimV : Module.finrank (F2qCarrier inp'.ops) (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) =
        2 * inp'.m₀ := by simp
    have hQ0_V := valid_Q0_card hv' hF'
    dsimp only at hQ0_V
    rw [f2qCarrier_card] at hQ0_V
    obtain ⟨hdimV', hV'_Q0, _⟩ := hyperbolicPerp_Q0_card_exact qs (by omega : 2 ≤ inp'.m₀) hdimV
      (Or.inr hε) (by simpa [f2qCarrier_card] using hQ0_V) e f heQ hfQ hef
    rw [f2qCarrier_card, hε, show inp'.m₀ - 2 = 0 from by rw [hm2],
      show 2 * (inp'.m₀ - 1) - 1 = 1 from by rw [hm2]] at hV'_Q0
    have hV'_Q0' : (Nat.card {w' : V' // qs'.Q w' = 0} : ℤ) = 1 := by
      calc (Nat.card {w' : V' // qs'.Q w' = 0} : ℤ)
          = (inp'.q : ℤ) ^ 1 + (-1) * ((inp'.q : ℤ) - 1) * (inp'.q : ℤ) ^ 0 := hV'_Q0
        _ = 1 := by ring
    have hdimV'' : Module.finrank (F2qCarrier inp'.ops) V' = 2 * 1 := by
      change Module.finrank (F2qCarrier inp'.ops) (perpSubmodule qs e f) = 2 * 1
      rw [hdimV', hm2]
    have hfib1 : ∀ d : F2qCarrier inp'.ops, d ≠ 0 →
        Nat.card {w' : V' // qs'.Q w' = d} = inp'.q + 1 := fun d hd => by
      have hc := card_quad_fiber_of_Q0 qs' (n := 1) (by decide) hdimV'' (ε := -1)
        (by simpa [f2qCarrier_card] using hV'_Q0') hd
      rw [f2qCarrier_card] at hc
      have hc' : (Nat.card {w' : V' // qs'.Q w' = d} : ℤ) = (inp'.q : ℤ) + 1 := by simpa using hc
      exact_mod_cast hc'
    have hee : qs.B e e = 0 := qs.B_self e
    have hfe : qs.B f e = 1 := by rw [qs.B_symm, hef]
    have hu1 : u = e + f := funext fun idx => by
      change u idx = e idx + (u idx + e idx)
      rw [add_comm (u idx) (e idx), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have h1_fe : ∀ a : F2qCarrier inp'.ops, qs.B f (a • e) = a := fun a => by
      have h : qs.B f (a • e) = a * qs.B f e := qs.B_smul_right ..
      rw [h, hfe, mul_one]
    have h1_ff : ∀ a : F2qCarrier inp'.ops, qs.B f (a • f) = 0 := fun a => by
      have h : qs.B f (a • f) = a * qs.B f f := qs.B_smul_right ..
      rw [h, qs.B_self, mul_zero]
    have h1_ee : ∀ a : F2qCarrier inp'.ops, qs.B e (a • e) = 0 := fun a => by
      have h : qs.B e (a • e) = a * qs.B e e := qs.B_smul_right ..
      rw [h, hee, mul_zero]
    have h1_ef : ∀ a : F2qCarrier inp'.ops, qs.B e (a • f) = a := fun a => by
      have h : qs.B e (a • f) = a * qs.B e f := qs.B_smul_right ..
      rw [h, hef, mul_one]
    have hu_eq : u = (1 : F2qCarrier inp'.ops) • e + (1 : F2qCarrier inp'.ops) • f + (0 : V').1 := by
      simp only [one_smul, ZeroMemClass.coe_zero, add_zero]
      exact hu1
    let hbij : {w : N1V // w.1 ≠ u ∧ qs.B u w.1 = 0} ≃
        (Σ a : {a : F2qCarrier inp'.ops // a ≠ 1}, {w' : V' // qs'.Q w' = 1 + a.1 ^ 2}) :=
      { toFun := fun ⟨⟨w, hwQ⟩, hwu, hBuw⟩ =>
          let p := split w
          have hw_eq : w = p.1.1 • e + p.1.2 • f + p.2.1 := (split.left_inv w).symm
          have hBu : qs.B u w = p.1.1 + p.1.2 := by
            have hf1 : qs.B f w = p.1.1 := by
              rw [hw_eq, qs.B_add_right, qs.B_add_right, h1_fe, h1_ff, add_zero,
                p.2.2.2, add_zero]
            have he1 : qs.B e w = p.1.2 := by
              rw [hw_eq, qs.B_add_right, qs.B_add_right, h1_ee, h1_ef, zero_add, p.2.2.1, add_zero]
            rw [hu1, qs.B_add_left, hf1, he1, add_comm]
          have hab : p.1.1 = p.1.2 := (o4m_add_eq_zero_iff _ _).1 (by rw [← hBu, hBuw])
          have hQ' : qs'.Q p.2 = 1 + p.1.1 ^ 2 := by
            have hQsp := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef p.1.1 p.1.2 p.2
            change qs.Q (p.1.1 • e + p.1.2 • f + p.2.1) = p.1.1 * p.1.2 + qs'.Q p.2 at hQsp
            rw [← hw_eq, hwQ, ← hab, ← sq] at hQsp
            exact (o4m_add_eq_zero_iff _ _).1 (by
              calc qs'.Q p.2 + (1 + p.1.1 ^ 2) = (p.1.1 ^ 2 + qs'.Q p.2) + 1 := by ring
                _ = 1 + 1 := by rw [← hQsp]
                _ = 0 := CharTwo.add_self_eq_zero 1)
          have ha1 : p.1.1 ≠ 1 := fun ha1 => by
            have hQ0 : qs'.Q p.2 = 0 := by rw [hQ', ha1, one_pow, CharTwo.add_self_eq_zero]
            have hp2_0 := o4m_aniso_Q0_unique qs' hV'_Q0' hQ0
            dsimp only at hwu
            apply hwu
            rw [hw_eq, ← hab, ha1, hp2_0, hu_eq]
          ⟨⟨p.1.1, ha1⟩, ⟨p.2, hQ'⟩⟩
        invFun := fun ⟨⟨a, ha1⟩, ⟨w', hw'Q⟩⟩ =>
          let w := a • e + a • f + w'.1
          have hwQ : qs.Q w = 1 := by
            have hQsp := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef a a w'
            change qs.Q w = a * a + qs'.Q w' at hQsp
            rw [hQsp, hw'Q, ← sq]
            calc a ^ 2 + (1 + a ^ 2) = (a ^ 2 + a ^ 2) + 1 := by ring
              _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
          have hsp : split w = ((a, a), w') := split.right_inv ((a, a), w')
          have hwu : w ≠ u := fun h => by
            have hsp_u : split u = ((1, 1), 0) := by conv_lhs => rw [hu_eq]; exact split.right_inv ((1, 1), 0)
            rw [h, hsp_u] at hsp
            exact ha1 (congrArg (fun x => x.1.1) hsp).symm
          have hBuw : qs.B u w = 0 := by
            have hf1 : qs.B f w = a := by
              change qs.B f (a • e + a • f + w'.1) = a
              rw [qs.B_add_right, qs.B_add_right, h1_fe, h1_ff, add_zero,
                w'.2.2, add_zero]
            have he1 : qs.B e w = a := by
              change qs.B e (a • e + a • f + w'.1) = a
              rw [qs.B_add_right, qs.B_add_right, h1_ee, h1_ef, zero_add, w'.2.1, add_zero]
            rw [hu1, qs.B_add_left, he1, hf1, CharTwo.add_self_eq_zero]
          ⟨⟨w, hwQ⟩, hwu, hBuw⟩
        left_inv := fun ⟨⟨w, _⟩, _, _⟩ => Subtype.ext (Subtype.ext (by
          dsimp only
          let p := split w
          have hw_eq : w = p.1.1 • e + p.1.2 • f + p.2.1 := (split.left_inv w).symm
          have hBu : qs.B u w = p.1.1 + p.1.2 := by
            have hf1 : qs.B f w = p.1.1 := by
              rw [hw_eq, qs.B_add_right, qs.B_add_right, h1_fe, h1_ff, add_zero,
                p.2.2.2, add_zero]
            have he1 : qs.B e w = p.1.2 := by
              rw [hw_eq, qs.B_add_right, qs.B_add_right, h1_ee, h1_ef, zero_add, p.2.2.1, add_zero]
            rw [hu1, qs.B_add_left, hf1, he1, add_comm]
          have hab : p.1.1 = p.1.2 := (o4m_add_eq_zero_iff _ _).1 (by rw [← hBu]; assumption)
          calc p.1.1 • e + p.1.1 • f + p.2.1 = p.1.1 • e + p.1.2 • f + p.2.1 := by rw [← hab]
            _ = w := hw_eq.symm))
        right_inv := fun ⟨⟨a, _⟩, ⟨w', hw'Q⟩⟩ => by
          have hsp : split (a • e + a • f + w'.1) = ((a, a), w') := split.right_inv ((a, a), w')
          refine Sigma.ext (Subtype.ext (by dsimp only; rw [hsp])) ?_
          dsimp only
          have h2 : ∀ (x : F2qCarrier inp'.ops) (hx : x = a) (v : V') (hv : v = w')
              (h1 : qs'.Q v = 1 + x ^ 2),
              HEq (⟨v, h1⟩ : {v : V' // qs'.Q v = 1 + x ^ 2})
                  (⟨w', hw'Q⟩ : {v : V' // qs'.Q v = 1 + a ^ 2}) := by
            rintro x rfl v rfl _; rfl
          exact h2 _ (by rw [hsp]) _ (by rw [hsp]) _ }
    have hcnt : Fintype.card {w : N1V // w.1 ≠ u ∧ qs.B u w.1 = 0} = (inp'.q - 1) * (inp'.q + 1) := by
      rw [Fintype.card_congr hbij, Fintype.card_sigma]
      have hfib_a : ∀ a : {a : F2qCarrier inp'.ops // a ≠ 1},
          Fintype.card {w' : V' // qs'.Q w' = 1 + a.1 ^ 2} = inp'.q + 1 := fun a => by
        rw [← Nat.card_eq_fintype_card]
        refine hfib1 _ fun h0 => a.2 ?_
        have h1 : a.1 ^ 2 = 1 := (o4m_add_eq_zero_iff _ _).1 (by rw [add_comm]; exact h0)
        have hsq : (a.1 - 1) ^ 2 = 0 := by
          have h2 : (2 : F2qCarrier inp'.ops) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          calc (a.1 - 1) ^ 2 = a.1 ^ 2 - (2 : F2qCarrier inp'.ops) * a.1 + 1 := by ring
            _ = 1 - 0 * a.1 + 1 := by rw [h1, h2]
            _ = 0 := by rw [zero_mul, sub_zero]; exact CharTwo.add_self_eq_zero 1
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
      simp_rw [hfib_a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_a : Fintype.card {a : F2qCarrier inp'.ops // a ≠ 1} = inp'.q - 1 := by
        rw [Fintype.card_subtype_compl, f2qCarrier_card, Fintype.card_unique]
      rw [hcard_a, Nat.cast_id]
    have hq2 : 1 ≤ inp'.q := by
      rw [← f2qCarrier_card inp'.ops]
      have hlt : 1 < Fintype.card (F2qCarrier inp'.ops) :=
        Fintype.one_lt_card_iff.2 ⟨(0 : F2qCarrier inp'.ops), (1 : F2qCarrier inp'.ops), zero_ne_one⟩
      omega
    have hq_sub : ((inp'.q - 1 : ℕ) : ℂ) = (inp'.q : ℂ) - 1 := by
      rw [Nat.cast_sub hq2, Nat.cast_one]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Finset.univ.filter fun w : N1V => w.1 ≠ u ∧ qs.B u w.1 = 0).card =
        Fintype.card {w : N1V // w.1 ≠ u ∧ qs.B u w.1 = 0} from (Fintype.card_subtype _).symm,
      hcnt, Nat.cast_mul, hq_sub, Nat.cast_add, Nat.cast_one]
  · rw [if_neg hk1_ne]
    have htr0 : asTrace (F2qCarrier inp'.ops) k₁⁻¹ = 0 := hk₁.resolve_left hk1_ne
    rw [o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' hk1_ne htr0]
    simp

private lemma o4m_adj_eTheta_zeroB {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2] (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (k₁ : F2qCarrier inp'.ops)
    (hk₁ : k₁ = 0 ∨ asTrace (F2qCarrier inp'.ops) k₁⁻¹ = 0)
    {i j : Fin (enumN1Vecs inp'.ops inp'.qMat).length} (hij : i ≠ j)
    (hB0 : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' i) (n1VecAt inp' j) = 0) :
    (∑ w : {w : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops //
          (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q w = 1},
        (if w.1 ≠ n1VecAt inp' i ∧
            (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' i) w.1 = k₁
          then (1 : ℂ) else 0) *
          (if w.1 = n1VecAt inp' j then ((inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ))
           else eThetaVal inp' hv' α hF'
            ((toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B w.1 (n1VecAt inp' j)))) =
      if k₁ = 0 then ((inp'.q : ℂ) - 1) * eThetaVal inp' hv' α hF' 0 else 0 := by
  let qs := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u := n1VecAt inp' i
  let v := n1VecAt inp' j
  have huQ : qs.Q u = 1 := (n1Equiv hv' hF' i).2
  have hvQ : qs.Q v = 1 := (n1Equiv hv' hF' j).2
  have huv_ne : u ≠ v := fun h => hij ((n1Equiv hv' hF').injective (Subtype.ext h))
  let dθ : ℂ := (inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ)
  have hdθ_val : dθ = (inp'.q : ℂ) + 1 := by dsimp only [dθ]; rw [hm2, hε]; norm_num
  have hev0 : eThetaVal inp' hv' α hF' 0 = 1 := by
    unfold eThetaVal; dsimp only; rw [if_pos rfl, hε]; norm_num
  have hz : (0 : F2qCarrier inp'.ops) = ⟨inp'.ops.zero⟩ := f2q_zero_def' hv'.hops hF'
  have hB : ∀ x, (∀ y, qs.B x y = 0) → x = 0 := fun x hx => by
    have h0 := hv'.hB_nondeg x fun y => congrArg F2qCarrier.val ((hx y).trans hz)
    funext k; rw [congrFun h0 k, ← hz]; rfl
  let e : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops := u + v
  have he_ne : e ≠ 0 := fun h0 => huv_ne (funext fun k =>
    (o4m_add_eq_zero_iff (u k) (v k)).1 (congrFun h0 k))
  have heQ : qs.Q e = 0 := by rw [qs.polar, huQ, hvQ, hB0, add_zero, CharTwo.add_self_eq_zero]
  obtain ⟨f, hfQ, hef⟩ := complete_hyperbolic_pair qs hB he_ne heQ
  let split := hyperbolicSplitEquiv qs e f heQ hfQ hef
  let V' := perpSubmodule qs e f
  haveI : Fintype V' := Fintype.ofFinite V'
  let qs' := restrictQuadSpace qs V'
  have hdimV : Module.finrank (F2qCarrier inp'.ops) (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) =
      2 * inp'.m₀ := by simp
  have hQ0_V := valid_Q0_card hv' hF'
  dsimp only at hQ0_V
  rw [f2qCarrier_card] at hQ0_V
  obtain ⟨hdimV', hV'_Q0, _⟩ := hyperbolicPerp_Q0_card_exact qs (by omega : 2 ≤ inp'.m₀) hdimV
    (Or.inr hε) (by simpa [f2qCarrier_card] using hQ0_V) e f heQ hfQ hef
  have hdimV'' : Module.finrank (F2qCarrier inp'.ops) V' = 2 := by
    change Module.finrank (F2qCarrier inp'.ops) (perpSubmodule qs e f) = 2
    rw [hdimV', hm2]
  rw [f2qCarrier_card, hε, show inp'.m₀ - 2 = 0 from by rw [hm2],
    show 2 * (inp'.m₀ - 1) - 1 = 1 from by rw [hm2]] at hV'_Q0
  have hV'_Q0' : (Nat.card {w' : V' // qs'.Q w' = 0} : ℤ) = 1 := by
    calc (Nat.card {w' : V' // qs'.Q w' = 0} : ℤ)
        = (inp'.q : ℤ) ^ 1 + (-1) * ((inp'.q : ℤ) - 1) * (inp'.q : ℤ) ^ 0 := hV'_Q0
      _ = 1 := by ring
  have hb0_u : (split u).1.2 = 0 := by
    change qs.B u e = 0
    change qs.B u (u + v) = 0
    rw [qs.B_add_right, qs.B_self, hB0, add_zero]
  let α₀ : F2qCarrier inp'.ops := (split u).1.1
  let u' : V' := (split u).2
  have hu_decomp : u = α₀ • e + u'.1 := by
    have hsp := (split.left_inv u).symm
    change u = (split u).1.1 • e + (split u).1.2 • f + (split u).2.1 at hsp
    rwa [hb0_u, zero_smul, add_zero] at hsp
  have hv_decomp : v = (α₀ + 1) • e + u'.1 := by
    have hve : v = u + e := funext fun k => by
      change v k = u k + (u k + v k)
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hve, hu_decomp, add_smul, one_smul]; module
  have hu'Q : qs'.Q u' = 1 := by
    have hQsp := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef α₀ 0 u'
    change qs.Q (α₀ • e + (0 : F2qCarrier inp'.ops) • f + u'.1) = α₀ * 0 + qs'.Q u' at hQsp
    rw [zero_smul, add_zero, ← hu_decomp, huQ, mul_zero, zero_add] at hQsp
    exact hQsp.symm
  let N1V := {w : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs.Q w = 1}
  let hpart_N1 : N1V ≃
      (F2qCarrier inp'.ops × {w' : V' // qs'.Q w' = 1}) ⊕
        ({δ : F2qCarrier inp'.ops // δ ≠ 0} × V') :=
    { toFun := fun w =>
        let p := split w.1
        if hδ : p.1.2 = 0 then
          Sum.inl (p.1.1, ⟨p.2, by
            have hw_eq : w.1 = p.1.1 • e + p.1.2 • f + p.2.1 := (split.left_inv w.1).symm
            have hQsp := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef p.1.1 p.1.2 p.2
            change qs.Q (p.1.1 • e + p.1.2 • f + p.2.1) = p.1.1 * p.1.2 + qs'.Q p.2 at hQsp
            rw [← hw_eq, w.2, hδ, mul_zero, zero_add] at hQsp
            exact hQsp.symm⟩)
        else
          Sum.inr (⟨p.1.2, hδ⟩, p.2)
      invFun := fun x => match x with
        | .inl (a, ⟨w', hw'Q⟩) =>
            ⟨a • e + (0 : F2qCarrier inp'.ops) • f + w'.1, by
              have hQsp := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef a 0 w'
              rw [hQsp, mul_zero, zero_add]; exact hw'Q⟩
        | .inr (⟨δ, hδ⟩, w') =>
            ⟨(δ⁻¹ * (1 + qs'.Q w')) • e + δ • f + w'.1, by
              have hQsp := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef (δ⁻¹ * (1 + qs'.Q w')) δ w'
              change qs.Q _ = (δ⁻¹ * (1 + qs'.Q w')) * δ + qs'.Q w' at hQsp
              rw [hQsp]
              calc (δ⁻¹ * (1 + qs'.Q w')) * δ + qs'.Q w'
                  = (δ * δ⁻¹) * (1 + qs'.Q w') + qs'.Q w' := by ring
                _ = 1 + (qs'.Q w' + qs'.Q w') := by rw [mul_inv_cancel₀ hδ, one_mul]; ring
                _ = 1 := by rw [CharTwo.add_self_eq_zero, add_zero]⟩
      left_inv := fun ⟨w, hwQ⟩ => by
        let p := split w
        have hw_eq : w = p.1.1 • e + p.1.2 • f + p.2.1 := (split.left_inv w).symm
        by_cases hδ : p.1.2 = 0
        · have hδ' : (split (⟨w, hwQ⟩ : N1V).1).1.2 = 0 := hδ
          apply Subtype.ext
          dsimp only
          rw [dif_pos hδ']
          change p.1.1 • e + (0 : F2qCarrier inp'.ops) • f + p.2.1 = w
          conv_rhs => rw [hw_eq, hδ]
        · have hQsp := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef p.1.1 p.1.2 p.2
          change qs.Q (p.1.1 • e + p.1.2 • f + p.2.1) = p.1.1 * p.1.2 + qs'.Q p.2 at hQsp
          rw [← hw_eq, hwQ] at hQsp
          have ha : p.1.1 = p.1.2⁻¹ * (1 + qs'.Q p.2) := by
            have h1 : p.1.1 * p.1.2 = 1 + qs'.Q p.2 := (o4m_add_eq_zero_iff _ _).1 (by
              calc p.1.1 * p.1.2 + (1 + qs'.Q p.2) = (p.1.1 * p.1.2 + qs'.Q p.2) + 1 := by ring
                _ = 1 + 1 := by rw [← hQsp]
                _ = 0 := CharTwo.add_self_eq_zero 1)
            calc p.1.1 = (p.1.1 * p.1.2) * p.1.2⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hδ, mul_one]
              _ = p.1.2⁻¹ * (1 + qs'.Q p.2) := by rw [h1, mul_comm]
          have hδ' : (split (⟨w, hwQ⟩ : N1V).1).1.2 ≠ 0 := hδ
          apply Subtype.ext
          dsimp only
          rw [dif_neg hδ']
          change (p.1.2⁻¹ * (1 + qs'.Q p.2)) • e + p.1.2 • f + p.2.1 = w
          rw [← ha]
          exact hw_eq.symm
      right_inv := fun x => by
        rcases x with ⟨a, ⟨w', hw'Q⟩⟩ | ⟨⟨δ, hδ⟩, w'⟩
        · have hsp : split (a • e + (0 : F2qCarrier inp'.ops) • f + w'.1) = ((a, 0), w') :=
            split.right_inv ((a, 0), w')
          have hδ0 : (split (a • e + (0 : F2qCarrier inp'.ops) • f + w'.1)).1.2 = 0 := by rw [hsp]
          dsimp only; simp only [hδ0, ↓reduceDIte, hsp]
        · have hsp : split ((δ⁻¹ * (1 + qs'.Q w')) • e + δ • f + w'.1) = ((δ⁻¹ * (1 + qs'.Q w'), δ), w') :=
            split.right_inv ((δ⁻¹ * (1 + qs'.Q w'), δ), w')
          have hδ_eq : (split ((δ⁻¹ * (1 + qs'.Q w')) • e + δ • f + w'.1)).1.2 = δ := by rw [hsp]
          dsimp only; simp only [hδ_eq, dite_eq_right hδ, hsp] }
  rw [← Fintype.sum_equiv hpart_N1.symm _ (fun w : N1V =>
    (if w.1 ≠ u ∧ qs.B u w.1 = k₁ then (1 : ℂ) else 0) *
      (if w.1 = v then dθ else eThetaVal inp' hv' α hF' (qs.B w.1 v))) (fun _ => rfl),
    Fintype.sum_sum_type]
  have hB_expr : ∀ (a δ : F2qCarrier inp'.ops) (w' : V'),
      qs.B u (a • e + δ • f + w'.1) = δ * α₀ + qs'.B u' w' ∧
      qs.B (a • e + δ • f + w'.1) v = δ * α₀ + qs'.B u' w' + δ := fun a δ w' => by
    have hBe : qs.B e (a • e + δ • f + w'.1) = δ := by
      rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
        qs.B_self, hef, w'.2.1]; simp
    have hBu' : qs.B u'.1 (a • e + δ • f + w'.1) = qs'.B u' w' := by
      have h1 : qs.B u'.1 e = 0 := by rw [qs.B_symm]; exact u'.2.1
      have h2 : qs.B u'.1 f = 0 := by rw [qs.B_symm]; exact u'.2.2
      rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
        h1, h2, mul_zero, mul_zero, zero_add, zero_add]; rfl
    have hBe_w : qs.B u (a • e + δ • f + w'.1) = δ * α₀ + qs'.B u' w' := by
      conv_lhs => rw [hu_decomp]
      rw [qs.B_add_left, qs.B_smul_left, hBe, hBu', mul_comm δ α₀]
    have hve : v = u + e := funext fun k => by
      change v k = u k + (u k + v k)
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hBv_w : qs.B (a • e + δ • f + w'.1) v = δ * α₀ + qs'.B u' w' + δ := by
      rw [qs.B_symm, hve, qs.B_add_left, hBe_w, hBe]
    exact ⟨hBe_w, hBv_w⟩
  have hS0_sum :
      (∑ p : F2qCarrier inp'.ops × {w' : V' // qs'.Q w' = 1},
        (if (hpart_N1.symm (Sum.inl p)).1 ≠ u ∧ qs.B u (hpart_N1.symm (Sum.inl p)).1 = k₁
          then (1 : ℂ) else 0) *
          (if (hpart_N1.symm (Sum.inl p)).1 = v then dθ
           else eThetaVal inp' hv' α hF' (qs.B (hpart_N1.symm (Sum.inl p)).1 v))) =
      if k₁ = 0 then 2 * (inp'.q : ℂ) - 1 else 0 := by
    have hterm_0 : ∀ (a : F2qCarrier inp'.ops) (w' : {w' : V' // qs'.Q w' = 1}),
        (hpart_N1.symm (Sum.inl (a, w'))).1 = a • e + w'.1.1 := fun a w' => by
      change a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1 = _; simp [zero_smul]
    rcases eq_or_ne k₁ 0 with rfl | hk1_ne
    · simp only [↓reduceIte]
      have hw'_uniq : ∀ w' : {w' : V' // qs'.Q w' = 1}, qs'.B u' w'.1 = 0 ↔ w'.1 = u' := fun w' =>
        ⟨fun hB => by
          have hQ0 : qs'.Q (w'.1 + u') = 0 := by
            rw [qs'.polar, w'.2, hu'Q, qs'.B_symm, hB, add_zero, CharTwo.add_self_eq_zero]
          have hsum0 : w'.1 + u' = 0 := o4m_aniso_Q0_unique qs' hV'_Q0' hQ0
          exact Subtype.ext (funext fun idx =>
            (o4m_add_eq_zero_iff (w'.1.1 idx) (u'.1 idx)).1 (congrFun (congrArg Subtype.val hsum0) idx)),
         fun h => by rw [h, qs'.B_self]⟩
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hu'_mem : qs'.Q u' = 1 := hu'Q
      have hne_a : α₀ ≠ α₀ + 1 := fun h => by
        have : (0 : F2qCarrier inp'.ops) = 1 := by
          calc (0 : F2qCarrier inp'.ops) = α₀ + α₀ := (CharTwo.add_self_eq_zero _).symm
            _ = α₀ + (α₀ + 1) := by conv_rhs => rw [← h]
            _ = (α₀ + α₀) + 1 := (add_assoc _ _ _).symm
            _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
        exact zero_ne_one this
      rw [Finset.sum_eq_single (⟨u', hu'_mem⟩ : {w' : V' // qs'.Q w' = 1})]
      · have ha_sum : ∀ a : F2qCarrier inp'.ops,
            (if (hpart_N1.symm (Sum.inl (a, ⟨u', hu'_mem⟩))).1 ≠ u ∧
                qs.B u (hpart_N1.symm (Sum.inl (a, ⟨u', hu'_mem⟩))).1 = 0 then (1 : ℂ) else 0) *
              (if (hpart_N1.symm (Sum.inl (a, ⟨u', hu'_mem⟩))).1 = v then dθ
               else eThetaVal inp' hv' α hF' (qs.B (hpart_N1.symm (Sum.inl (a, ⟨u', hu'_mem⟩))).1 v)) =
            if a = α₀ then 0 else if a = α₀ + 1 then dθ else 1 := fun a => by
          have hBv0 : qs.B (a • e + (0 : F2qCarrier inp'.ops) • f + u'.1) v = 0 := by
            rw [(hB_expr a 0 u').2, zero_mul, zero_add, add_zero, qs'.B_self]
          have hBu0 : qs.B u (a • e + (0 : F2qCarrier inp'.ops) • f + u'.1) = 0 := by
            rw [(hB_expr a 0 u').1, zero_mul, zero_add, qs'.B_self]
          have hau : a • e + (0 : F2qCarrier inp'.ops) • f + u'.1 = u ↔ a = α₀ := by
            refine ⟨fun h => ?_, fun h => by rw [h, hu_decomp]; simp [zero_smul]⟩
            have heq : split (a • e + (0 : F2qCarrier inp'.ops) • f + u'.1) = split u := by rw [h]
            have h1 : split (a • e + (0 : F2qCarrier inp'.ops) • f + u'.1) = ((a, 0), u') :=
              split.right_inv ((a, 0), u')
            have h2 : split u = ((α₀, 0), u') := Prod.ext (Prod.ext rfl hb0_u) rfl
            rw [h1, h2] at heq
            exact congrArg (fun x => x.1.1) heq
          have hav : a • e + (0 : F2qCarrier inp'.ops) • f + u'.1 = v ↔ a = α₀ + 1 := by
            refine ⟨fun h => ?_, fun h => by rw [h, hv_decomp]; simp [zero_smul]⟩
            have hsp_v : split v = ((α₀ + 1, 0), u') := by
              conv_lhs => rw [hv_decomp, show (α₀ + 1) • e + u'.1 = (α₀ + 1) • e + (0 : F2qCarrier inp'.ops) • f + u'.1 by simp [zero_smul]]
              exact split.right_inv ((α₀ + 1, 0), u')
            have h1 : split (a • e + (0 : F2qCarrier inp'.ops) • f + u'.1) = ((a, 0), u') :=
              split.right_inv ((a, 0), u')
            rw [h, hsp_v] at h1
            exact (congrArg (fun x => x.1.1) h1).symm
          have hpt : (hpart_N1.symm (Sum.inl (a, ⟨u', hu'_mem⟩))).1 =
              a • e + (0 : F2qCarrier inp'.ops) • f + u'.1 := rfl
          have hau' : a • e + u'.1 = u ↔ a = α₀ := by simpa [zero_smul] using hau
          have hav' : a • e + u'.1 = v ↔ a = α₀ + 1 := by simpa [zero_smul] using hav
          rw [hpt, hBu0, hBv0]
          simp only [zero_smul, add_zero, hau', hav', and_true, hev0]
          by_cases h1 : a = α₀
          · have h2 : a ≠ α₀ + 1 := fun h => hne_a (h1.symm.trans h)
            simp [h1, h2, hu_decomp]
          · by_cases h2 : a = α₀ + 1
            · simp [h1, h2, ← hv_decomp, huv_ne.symm]
            · simp [h1, h2, hau', hav']
        simp_rw [ha_sum]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀), if_pos rfl, zero_add,
          ← Finset.add_sum_erase (Finset.univ.erase α₀) _ (Finset.mem_erase.2 ⟨hne_a.symm, Finset.mem_univ _⟩),
          if_neg hne_a.symm, if_pos rfl]
        have hrest1 : (∑ x ∈ (Finset.univ.erase α₀).erase (α₀ + 1),
            (if x = α₀ then (0 : ℂ) else if x = α₀ + 1 then dθ else 1)) = (inp'.q : ℂ) - 2 := by
          have hcard : ((Finset.univ.erase α₀).erase (α₀ + 1) : Finset (F2qCarrier inp'.ops)).card = inp'.q - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne_a.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, f2qCarrier_card]
            omega
          have hq2 : 2 ≤ inp'.q := by
            rw [← f2qCarrier_card inp'.ops]
            exact Fintype.one_lt_card_iff.2 ⟨(0 : F2qCarrier inp'.ops), (1 : F2qCarrier inp'.ops), zero_ne_one⟩
          rw [Finset.sum_congr rfl fun x hx => by
            have hx1 : x ≠ α₀ + 1 := (Finset.mem_erase.1 hx).1
            have hx0 : x ≠ α₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
            rw [if_neg hx0, if_neg hx1], Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
            Nat.cast_sub hq2, Nat.cast_ofNat]
        rw [hrest1, hdθ_val]; ring
      · intro w' _ hne_u'
        refine Finset.sum_eq_zero fun a _ => ?_
        have hBne : qs.B u (hpart_N1.symm (Sum.inl (a, w'))).1 ≠ 0 := by
          change qs.B u (a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1) ≠ 0
          rw [(hB_expr a 0 w'.1).1, zero_mul, zero_add]
          exact fun h => hne_u' (Subtype.ext ((hw'_uniq w').1 h))
        rw [if_neg (fun h => hBne h.2), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hk1_ne]
      have htr0 : asTrace (F2qCarrier inp'.ops) k₁⁻¹ = 0 := hk₁.resolve_left hk1_ne
      have hevk1 : eThetaVal inp' hv' α hF' k₁ = 0 := o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' hk1_ne htr0
      refine Finset.sum_eq_zero fun ⟨a, w'⟩ _ => ?_
      change (if (a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1) ≠ u ∧
            qs.B u (a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1) = k₁ then (1 : ℂ) else 0) *
          (if a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1 = v then dθ
           else eThetaVal inp' hv' α hF' (qs.B (a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1) v)) = 0
      by_cases hBk : qs.B u (a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1) = k₁
      · have hnv : a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1 ≠ v := fun hv_eq => by
          rw [hv_eq, hB0] at hBk; exact hk1_ne hBk.symm
        have hBv : qs.B (a • e + (0 : F2qCarrier inp'.ops) • f + w'.1.1) v = k₁ := by
          have := (hB_expr a 0 w'.1).2
          rw [zero_mul, zero_add, add_zero] at this
          have h1 := (hB_expr a 0 w'.1).1
          rw [zero_mul, zero_add] at h1
          rwa [this, ← h1]
        rw [if_neg hnv, hBv, hevk1, mul_zero]
      · rw [if_neg (fun h => hBk h.2), zero_mul]
  -- Now the `δ ≠ 0` sum: `V'` splits via `anisoSplitEquiv qs' u' f'`.
  have hB_nondeg' : ∀ x : V', (∀ y : V', qs'.B x y = 0) → x = 0 := fun x hx =>
    Subtype.ext (hB x.1 fun y => by
      let p := split y
      rw [← split.left_inv y]
      change qs.B x.1 (p.1.1 • e + p.1.2 • f + p.2.1) = 0
      rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
        show qs.B x.1 e = 0 from by rw [qs.B_symm]; exact x.2.1,
        show qs.B x.1 f = 0 from by rw [qs.B_symm]; exact x.2.2,
        mul_zero, mul_zero, zero_add, zero_add]
      exact hx p.2)
  have hnot0'' : ¬ ∀ y : V', qs'.B u' y = 0 := fun h => by
    have : qs'.Q u' = 0 := by rw [hB_nondeg' u' h]; simpa using qs'.Q_smul 0 0
    rw [hu'Q] at this; exact one_ne_zero this
  push Not at hnot0''
  obtain ⟨f₀', hf₀'⟩ := hnot0''
  let f' : V' := (qs'.B u' f₀')⁻¹ • f₀'
  have hef' : qs'.B u' f' = 1 := by
    change qs'.B u' ((qs'.B u' f₀')⁻¹ • f₀') = 1
    rw [qs'.B_smul_right, inv_mul_cancel₀ hf₀']
  let split' := anisoSplitEquiv qs' u' f' hef'
  let V'' := perpSubmodule qs' u' f'
  haveI : Fintype V'' := Fintype.ofFinite V''
  have hcardV'' : Fintype.card V'' = 1 := by
    have hcard_spl : Fintype.card V' =
        Fintype.card (F2qCarrier inp'.ops) * Fintype.card (F2qCarrier inp'.ops) * Fintype.card V'' := by
      rw [Fintype.card_congr split'.toEquiv, Fintype.card_prod, Fintype.card_prod]
    have hcardV' : Fintype.card V' = inp'.q ^ 2 := by
      haveI : Module.Free (F2qCarrier inp'.ops) V' := @Module.Free.of_divisionRing (F2qCarrier inp'.ops) V' _ _ _
      rw [Module.card_eq_pow_finrank (K := F2qCarrier inp'.ops) (V := V'), hdimV'', f2qCarrier_card]
    rw [f2qCarrier_card, hcardV'] at hcard_spl
    have hq0 : 0 < inp'.q := by rw [← f2qCarrier_card inp'.ops]; exact Fintype.card_pos
    nlinarith
  have hS1_sum :
      (∑ p : {δ : F2qCarrier inp'.ops // δ ≠ 0} × V',
        (if (hpart_N1.symm (Sum.inr p)).1 ≠ u ∧ qs.B u (hpart_N1.symm (Sum.inr p)).1 = k₁
          then (1 : ℂ) else 0) *
          (if (hpart_N1.symm (Sum.inr p)).1 = v then dθ
           else eThetaVal inp' hv' α hF' (qs.B (hpart_N1.symm (Sum.inr p)).1 v))) =
      -((inp'.q : ℂ) * eThetaVal inp' hv' α hF' k₁) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ δ : {δ : F2qCarrier inp'.ops // δ ≠ 0},
        (∑ w' : V',
          (if (hpart_N1.symm (Sum.inr (δ, w'))).1 ≠ u ∧ qs.B u (hpart_N1.symm (Sum.inr (δ, w'))).1 = k₁
            then (1 : ℂ) else 0) *
            (if (hpart_N1.symm (Sum.inr (δ, w'))).1 = v then dθ
             else eThetaVal inp' hv' α hF' (qs.B (hpart_N1.symm (Sum.inr (δ, w'))).1 v))) =
        (inp'.q : ℂ) * eThetaVal inp' hv' α hF' (k₁ + δ.1) := fun δ => by
      have hterm_w : ∀ w' : V',
          (if (hpart_N1.symm (Sum.inr (δ, w'))).1 ≠ u ∧ qs.B u (hpart_N1.symm (Sum.inr (δ, w'))).1 = k₁
            then (1 : ℂ) else 0) *
            (if (hpart_N1.symm (Sum.inr (δ, w'))).1 = v then dθ
             else eThetaVal inp' hv' α hF' (qs.B (hpart_N1.symm (Sum.inr (δ, w'))).1 v)) =
          if (split' w').1.2 = k₁ + δ.1 * α₀ then eThetaVal inp' hv' α hF' (k₁ + δ.1) else 0 := fun w' => by
        let w := (δ.1⁻¹ * (1 + qs'.Q w')) • e + δ.1 • f + w'.1
        have hsp : split w = ((δ.1⁻¹ * (1 + qs'.Q w'), δ.1), w') :=
          split.right_inv ((δ.1⁻¹ * (1 + qs'.Q w'), δ.1), w')
        have hwu : w ≠ u := fun h => δ.2 (by
          have hsp_u : split u = ((α₀, 0), u') := Prod.ext (Prod.ext rfl hb0_u) rfl
          rw [h, hsp_u] at hsp; exact (congrArg (fun x => x.1.2) hsp).symm)
        have hwv : w ≠ v := fun h => δ.2 (by
          have hsp_v : split v = ((α₀ + 1, 0), u') := by
            conv_lhs => rw [hv_decomp, show (α₀ + 1) • e + u'.1 = (α₀ + 1) • e + (0 : F2qCarrier inp'.ops) • f + u'.1 by simp [zero_smul]]
            exact split.right_inv ((α₀ + 1, 0), u')
          rw [h, hsp_v] at hsp; exact (congrArg (fun x => x.1.2) hsp).symm)
        have hBu_eq : qs.B u w = δ.1 * α₀ + qs'.B u' w' := (hB_expr _ δ.1 w').1
        have hBv_eq : qs.B w v = δ.1 * α₀ + qs'.B u' w' + δ.1 := (hB_expr _ δ.1 w').2
        have hbw' : qs'.B u' w' = (split' w').1.2 := rfl
        have hiff : (δ.1 * α₀ + (split' w').1.2 = k₁) ↔ (split' w').1.2 = k₁ + δ.1 * α₀ :=
          ⟨fun h => by
            calc (split' w').1.2 = δ.1 * α₀ + (δ.1 * α₀ + (split' w').1.2) := by
                  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
              _ = k₁ + δ.1 * α₀ := by rw [h, add_comm],
           fun h => by
            rw [h, ← add_assoc, add_comm (δ.1 * α₀) k₁, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
        change (if w ≠ u ∧ qs.B u w = k₁ then (1 : ℂ) else 0) *
            (if w = v then dθ else eThetaVal inp' hv' α hF' (qs.B w v)) = _
        rw [hBu_eq, hBv_eq, hbw']
        by_cases hmw : (split' w').1.2 = k₁ + δ.1 * α₀
        · have hB1 : qs.B u w = k₁ := by
            rw [hBu_eq, hbw', hmw]
            calc δ.1 * α₀ + (k₁ + δ.1 * α₀) = k₁ + (δ.1 * α₀ + δ.1 * α₀) := by ring
              _ = k₁ := by rw [CharTwo.add_self_eq_zero, add_zero]
          have hBu_rhs : δ.1 * α₀ + (split' w').1.2 = k₁ := by rwa [← hbw', ← hBu_eq]
          rw [if_pos ⟨hwu, hBu_rhs⟩, if_neg hwv, one_mul, if_pos hmw, hmw]
          have hBv_lhs : δ.1 * α₀ + (k₁ + δ.1 * α₀) + δ.1 = k₁ + δ.1 := by
            calc δ.1 * α₀ + (k₁ + δ.1 * α₀) + δ.1 = (k₁ + δ.1) + (δ.1 * α₀ + δ.1 * α₀) := by ring
              _ = k₁ + δ.1 := by rw [CharTwo.add_self_eq_zero, add_zero]
          rw [hBv_lhs]
        · have hne : ¬ (w ≠ u ∧ δ.1 * α₀ + (split' w').1.2 = k₁) := fun h => hmw (hiff.1 h.2)
          rw [if_neg hne, zero_mul, if_neg hmw]
      simp_rw [hterm_w]
      have h_eqv : (∑ w' : V', if (split' w').1.2 = k₁ + δ.1 * α₀ then eThetaVal inp' hv' α hF' (k₁ + δ.1) else 0) =
          ∑ p : (F2qCarrier inp'.ops × F2qCarrier inp'.ops) × V'',
            if p.1.2 = k₁ + δ.1 * α₀ then eThetaVal inp' hv' α hF' (k₁ + δ.1) else 0 := by
        convert Fintype.sum_equiv split'.toEquiv
          (fun w' : V' => if (split' w').1.2 = k₁ + δ.1 * α₀ then eThetaVal inp' hv' α hF' (k₁ + δ.1) else 0)
          (fun p : (F2qCarrier inp'.ops × F2qCarrier inp'.ops) × V'' =>
            if p.1.2 = k₁ + δ.1 * α₀ then eThetaVal inp' hv' α hF' (k₁ + δ.1) else 0)
          (fun _ => rfl)
      rw [h_eqv, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hinner_const : ∀ y : F2qCarrier inp'.ops,
          (∑ _z : V'', if y = k₁ + δ.1 * α₀ then eThetaVal inp' hv' α hF' (k₁ + δ.1) else 0) =
            if y = k₁ + δ.1 * α₀ then eThetaVal inp' hv' α hF' (k₁ + δ.1) else 0 := fun y => by
        rw [Finset.sum_const, Finset.card_univ, hcardV'', one_nsmul]
      simp only [hinner_const, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_const, Finset.card_univ, f2qCarrier_card, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    have hbij_δ : (∑ δ : {δ : F2qCarrier inp'.ops // δ ≠ 0}, eThetaVal inp' hv' α hF' (k₁ + δ.1)) =
        -eThetaVal inp' hv' α hF' k₁ := by
      have htot := eVal_sum_eq_zero hv' hF' hp₀ hα
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)] at htot
      let eEr : {δ : F2qCarrier inp'.ops // δ ≠ 0} ≃ ↥(Finset.univ.erase k₁) :=
        { toFun := fun δ => ⟨k₁ + δ.1, Finset.mem_erase.2 ⟨fun h => δ.2 (by
            calc δ.1 = k₁ + (k₁ + δ.1) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
              _ = k₁ + k₁ := by rw [h]
              _ = 0 := CharTwo.add_self_eq_zero _), Finset.mem_univ _⟩⟩
          invFun := fun x => ⟨k₁ + x.1, fun h0 => (Finset.mem_erase.1 x.2).1 (by
            calc x.1 = k₁ + (k₁ + x.1) := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
              _ = k₁ + 0 := by rw [h0]
              _ = k₁ := add_zero _)⟩
          left_inv := fun ⟨δ, hδ⟩ => Subtype.ext (by
            dsimp only
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add])
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
            dsimp only
            rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]) }
      have h_er : (∑ x ∈ Finset.univ.erase k₁, eThetaVal inp' hv' α hF' x) =
          ∑ δ : {δ : F2qCarrier inp'.ops // δ ≠ 0}, eThetaVal inp' hv' α hF' (k₁ + δ.1) := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase k₁)]
        exact (Fintype.sum_equiv eEr
          (fun δ => eThetaVal inp' hv' α hF' (k₁ + δ.1))
          (fun x => eThetaVal inp' hv' α hF' x.1)
          (fun _ => rfl)).symm
      rw [← h_er]
      exact eq_neg_of_add_eq_zero_right htot
    rw [hbij_δ]; ring
  rw [hS0_sum, hS1_sum]
  rcases eq_or_ne k₁ 0 with rfl | hk1_ne
  · simp [hev0]; ring
  · have hevk1 : eThetaVal inp' hv' α hF' k₁ = 0 :=
      o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' hk1_ne (hk₁.resolve_left hk1_ne)
    simp [hk1_ne, hevk1]

private lemma o4m_adj_eTheta_nzB {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2] (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (k₁ : F2qCarrier inp'.ops)
    (hk₁ : k₁ = 0 ∨ asTrace (F2qCarrier inp'.ops) k₁⁻¹ = 0)
    {i j : Fin (enumN1Vecs inp'.ops inp'.qMat).length}
    (hBnz : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' i) (n1VecAt inp' j) ≠ 0) :
    (∑ w : {w : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops //
          (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q w = 1},
        (if w.1 ≠ n1VecAt inp' i ∧
            (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' i) w.1 = k₁
          then (1 : ℂ) else 0) *
          (if w.1 = n1VecAt inp' j then ((inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ))
           else eThetaVal inp' hv' α hF'
            ((toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B w.1 (n1VecAt inp' j)))) =
      if k₁ = 0 then ((inp'.q : ℂ) - 1) * eThetaVal inp' hv' α hF'
        ((toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' i) (n1VecAt inp' j))
      else 0 := by
  let qs := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u := n1VecAt inp' i
  let v := n1VecAt inp' j
  let c := qs.B u v
  have hc : c ≠ 0 := hBnz
  have hij : i ≠ j := fun h => hc (by subst h; exact qs.B_self u)
  have huv_ne : u ≠ v := fun h => hij ((n1Equiv hv' hF').injective (Subtype.ext h))
  have huQ : qs.Q u = 1 := (n1Equiv hv' hF' i).2
  have hvQ : qs.Q v = 1 := (n1Equiv hv' hF' j).2
  let dθ : ℂ := (inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ)
  have hdθ_val : dθ = (inp'.q : ℂ) + 1 := by dsimp only [dθ]; rw [hm2, hε]; norm_num
  have hev0 : eThetaVal inp' hv' α hF' 0 = 1 := by
    unfold eThetaVal; dsimp only; rw [if_pos rfl, hε]; norm_num
  let f : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops := c⁻¹ • v
  have hef : qs.B u f = 1 := by
    change qs.B u (c⁻¹ • v) = 1; rw [qs.B_smul_right, inv_mul_cancel₀ hc]
  have hQf : qs.Q f = c⁻¹ ^ 2 := by
    change qs.Q (c⁻¹ • v) = c⁻¹ ^ 2; rw [qs.Q_smul, hvQ, mul_one]
  let split := anisoSplitEquiv qs u f hef
  let V' := perpSubmodule qs u f
  haveI : Fintype V' := Fintype.ofFinite V'
  let qs' := restrictQuadSpace qs V'
  have hdimV : Module.finrank (F2qCarrier inp'.ops) (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) =
      2 * inp'.m₀ := by simp
  have hQ0_V := valid_Q0_card hv' hF'
  dsimp only at hQ0_V
  rw [f2qCarrier_card] at hQ0_V
  obtain ⟨hdimV', hV'_Q0⟩ := aniso_perp_Q0_card qs (by omega : 1 ≤ inp'.m₀) hdimV
    (by simpa [f2qCarrier_card] using hQ0_V) u f huQ hef
  have hm_ne1 : inp'.m₀ ≠ 1 := by omega
  rw [dite_eq_right hm_ne1, f2qCarrier_card, hQf] at hV'_Q0
  let ε' : ℤ := -(charTwoSign (asTrace (F2qCarrier inp'.ops)) c⁻¹)
  have hV'_Q0' : (Nat.card {w' : V' // qs'.Q w' = 0} : ℤ) =
      (inp'.q : ℤ) + ε' * ((inp'.q : ℤ) - 1) := by
    have hsign_f : charTwoSign (asTrace (F2qCarrier inp'.ops)) (c⁻¹ ^ 2) =
        charTwoSign (asTrace (F2qCarrier inp'.ops)) c⁻¹ := by
      simp only [charTwoSign, asTrace_sq]
    rw [hsign_f, hε, show inp'.m₀ - 1 - 1 = 0 from by rw [hm2],
      show 2 * (inp'.m₀ - 1) - 1 = 1 from by rw [hm2], pow_one, pow_zero] at hV'_Q0
    simpa [ε'] using hV'_Q0
  have hcard_fib : ∀ d : F2qCarrier inp'.ops,
      (Fintype.card {w' : V' // qs'.Q w' = d} : ℂ) =
        ((inp'.q : ℂ) - (ε' : ℂ)) + (if d = 0 then (ε' : ℂ) * (inp'.q : ℂ) else 0) := fun d => by
    by_cases hd0 : d = 0
    · subst hd0; rw [if_pos rfl, ← Nat.card_eq_fintype_card]
      have hc0 : (Nat.card {w' : V' // qs'.Q w' = 0} : ℂ) = (inp'.q : ℂ) + (ε' : ℂ) * ((inp'.q : ℂ) - 1) := by
        exact_mod_cast hV'_Q0'
      rw [hc0]; ring
    · rw [if_neg hd0, add_zero, ← Nat.card_eq_fintype_card]
      have hdimV'' : Module.finrank (F2qCarrier inp'.ops) V' = 2 * 1 := by
        change Module.finrank (F2qCarrier inp'.ops) (perpSubmodule qs u f) = 2 * 1
        rw [hdimV', hm2]
      have hc := card_quad_fiber_of_Q0 qs' (n := 1) (by decide) hdimV''
        (ε := ε') (by simpa [f2qCarrier_card] using hV'_Q0') hd0
      rw [f2qCarrier_card] at hc
      have hc' : (Nat.card {w' : V' // qs'.Q w' = d} : ℤ) = (inp'.q : ℤ) - ε' := by
        simpa using hc
      exact_mod_cast hc'
  let N1V := {w : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs.Q w = 1}
  let dFun (k₁' k₂ : F2qCarrier inp'.ops) : F2qCarrier inp'.ops :=
    1 + c⁻¹ ^ 2 * (k₁' ^ 2 + c * k₁' * k₂ + k₂ ^ 2)
  let hbij_N1 : N1V ≃ Σ p : F2qCarrier inp'.ops × F2qCarrier inp'.ops,
      {w' : V' // qs'.Q w' = dFun p.1 p.2} :=
    { toFun := fun ⟨w, hwQ⟩ =>
        let k₁' := qs.B u w
        let k₂ := qs.B w v
        let a := (split w).1.1
        let b := (split w).1.2
        let w' := (split w).2
        have hw_eq : w = a • u + b • f + w'.1 := (split.left_inv w).symm
        have hb_eq : b = k₁' := rfl
        have ha_eq : a = c⁻¹ * k₂ := by
          change qs.B f w = c⁻¹ * qs.B w v
          rw [show f = c⁻¹ • v from rfl, qs.B_smul_left, qs.B_symm v w]
        have hQ := anisoSplitEquiv_Q qs u f huQ hef a b w'
        ⟨(k₁', k₂), ⟨w', by
          rw [← hw_eq, hwQ, hb_eq, ha_eq, hQf] at hQ
          have hQ1 : qs'.Q w' + c⁻¹ ^ 2 * (k₁' ^ 2 + c * k₁' * k₂ + k₂ ^ 2) = 1 := by
            have h2f : (2 : F2qCarrier inp'.ops) = 0 := by
              rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
            have hc2 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
            have hmul_eq : c⁻¹ ^ 2 * (c * k₁' * k₂) = c⁻¹ * k₂ * k₁' := by
              calc c⁻¹ ^ 2 * (c * k₁' * k₂) = c⁻¹ * (c * c⁻¹) * k₂ * k₁' := by ring
                _ = c⁻¹ * k₂ * k₁' := by rw [hc2, mul_one]
            calc qs'.Q w' + c⁻¹ ^ 2 * (k₁' ^ 2 + c * k₁' * k₂ + k₂ ^ 2)
                = (c⁻¹ * k₂) ^ 2 + c⁻¹ ^ 2 * (c * k₁' * k₂) + c⁻¹ ^ 2 * k₁' ^ 2 + qs'.Q w' := by ring
              _ = (c⁻¹ * k₂) ^ 2 + (c⁻¹ * k₂) * k₁' + c⁻¹ ^ 2 * k₁' ^ 2 + qs'.Q w' := by
                    rw [hmul_eq]
              _ = 1 := hQ.symm
          dsimp only [dFun]
          exact (o4m_add_eq_zero_iff _ _).1 (by
            calc qs'.Q w' + (1 + c⁻¹ ^ 2 * (k₁' ^ 2 + c * k₁' * k₂ + k₂ ^ 2))
                = (qs'.Q w' + c⁻¹ ^ 2 * (k₁' ^ 2 + c * k₁' * k₂ + k₂ ^ 2)) + 1 := by ring
              _ = 1 + 1 := by rw [hQ1]
              _ = 0 := CharTwo.add_self_eq_zero 1)⟩⟩
      invFun := fun ⟨⟨k₁', k₂⟩, ⟨w', hw'⟩⟩ =>
        let a := c⁻¹ * k₂
        let b := k₁'
        let w := a • u + b • f + w'.1
        ⟨w, by
          have hQ := anisoSplitEquiv_Q qs u f huQ hef a b w'
          change qs.Q w = a ^ 2 + a * b + qs.Q f * b ^ 2 + qs'.Q w' at hQ
          have h2f : (2 : F2qCarrier inp'.ops) = 0 := by
            rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
          have hmul_eq : c⁻¹ ^ 2 * (c * k₁' * k₂) = c⁻¹ * k₂ * k₁' := by
            calc c⁻¹ ^ 2 * (c * k₁' * k₂) = c⁻¹ * (c⁻¹ * c) * k₂ * k₁' := by ring
              _ = c⁻¹ * k₂ * k₁' := by rw [hcc, mul_one]
          rw [hQ, hQf, hw']
          change (c⁻¹ * k₂) ^ 2 + (c⁻¹ * k₂) * k₁' + c⁻¹ ^ 2 * k₁' ^ 2 +
              (1 + c⁻¹ ^ 2 * (k₁' ^ 2 + c * k₁' * k₂ + k₂ ^ 2)) = 1
          calc (c⁻¹ * k₂) ^ 2 + (c⁻¹ * k₂) * k₁' + c⁻¹ ^ 2 * k₁' ^ 2 +
                (1 + c⁻¹ ^ 2 * (k₁' ^ 2 + c * k₁' * k₂ + k₂ ^ 2))
              = (2 : F2qCarrier inp'.ops) * c⁻¹ ^ 2 * k₂ ^ 2 +
                  (2 : F2qCarrier inp'.ops) * c⁻¹ ^ 2 * k₁' ^ 2 +
                  (2 : F2qCarrier inp'.ops) * (c⁻¹ * k₂ * k₁') + 1 := by
                    rw [mul_add, mul_add, hmul_eq]; ring
            _ = 1 := by rw [h2f]; ring⟩
      left_inv := fun ⟨w, hwQ⟩ => Subtype.ext (by
        let a := (split w).1.1; let b := (split w).1.2; let w' := (split w).2
        have ha_eq : c⁻¹ * qs.B w v = a := by
          change c⁻¹ * qs.B w v = qs.B f w
          rw [show f = c⁻¹ • v from rfl, qs.B_smul_left, qs.B_symm v w]
        show (c⁻¹ * qs.B w v) • u + qs.B u w • f + (split w).2.1 = w
        rw [ha_eq]; exact split.left_inv w)
      right_inv := fun ⟨⟨k₁', k₂⟩, ⟨w', hw'⟩⟩ => by
        let w := (c⁻¹ * k₂) • u + k₁' • f + w'.1
        have hsp : split w = ((c⁻¹ * k₂, k₁'), w') := split.right_inv ((c⁻¹ * k₂, k₁'), w')
        have hBu : qs.B u w = k₁' := by change (split w).1.2 = k₁'; rw [hsp]
        have hBv : qs.B w v = k₂ := by
          have hf1 : qs.B f w = c⁻¹ * k₂ := by change (split w).1.1 = _; rw [hsp]
          rw [show f = c⁻¹ • v from rfl, qs.B_smul_left, qs.B_symm v w] at hf1
          exact mul_left_cancel₀ (inv_ne_zero hc) hf1
        refine Sigma.ext (Prod.ext hBu hBv) ?_
        have hheq : ∀ (p : F2qCarrier inp'.ops × F2qCarrier inp'.ops) (hp : p = (k₁', k₂))
            (v : V') (hv : v = w') (h1 : qs'.Q v = dFun p.1 p.2),
            HEq (⟨v, h1⟩ : {v : V' // qs'.Q v = dFun p.1 p.2})
                (⟨w', hw'⟩ : {v : V' // qs'.Q v = dFun k₁' k₂}) := by
          rintro p rfl v rfl _; rfl
        exact hheq _ (Prod.ext hBu hBv) _ (congrArg Prod.snd hsp) _ }
  -- Separate the `w = u` (`k₁' = 0, k₂ = c`) and `w = v` (`k₁' = c, k₂ = 0`) terms cleanly.
  have hsum_plain :
      (∑ w : N1V, (if qs.B u w.1 = k₁ then eThetaVal inp' hv' α hF' (qs.B w.1 v) else 0)) =
      ((ε' : ℂ) * (inp'.q : ℂ)) * ∑ k₂ : F2qCarrier inp'.ops,
        if dFun k₁ k₂ = 0 then eThetaVal inp' hv' α hF' k₂ else 0 := by
    rw [← Fintype.sum_equiv hbij_N1.symm _ (fun w : N1V =>
      if qs.B u w.1 = k₁ then eThetaVal inp' hv' α hF' (qs.B w.1 v) else 0) (fun _ => rfl),
      Fintype.sum_sigma]
    have hbij_fst : ∀ (p : F2qCarrier inp'.ops × F2qCarrier inp'.ops)
        (w' : {w' : V' // qs'.Q w' = dFun p.1 p.2}),
        qs.B u (hbij_N1.symm ⟨p, w'⟩).1 = p.1 ∧ qs.B (hbij_N1.symm ⟨p, w'⟩).1 v = p.2 := fun ⟨k₁', k₂⟩ w' => by
      let w := (c⁻¹ * k₂) • u + k₁' • f + w'.1.1
      have hsp : split w = ((c⁻¹ * k₂, k₁'), w'.1) := split.right_inv ((c⁻¹ * k₂, k₁'), w'.1)
      have hBu : qs.B u w = k₁' := by change (split w).1.2 = k₁'; rw [hsp]
      have hBv : qs.B w v = k₂ := by
        have hf1 : qs.B f w = c⁻¹ * k₂ := by change (split w).1.1 = _; rw [hsp]
        rw [show f = c⁻¹ • v from rfl, qs.B_smul_left, qs.B_symm v w] at hf1
        exact mul_left_cancel₀ (inv_ne_zero hc) hf1
      exact ⟨hBu, hBv⟩
    have hterm_p : ∀ p : F2qCarrier inp'.ops × F2qCarrier inp'.ops,
        (∑ w' : {w' : V' // qs'.Q w' = dFun p.1 p.2},
          if qs.B u (hbij_N1.symm ⟨p, w'⟩).1 = k₁ then
            eThetaVal inp' hv' α hF' (qs.B (hbij_N1.symm ⟨p, w'⟩).1 v) else 0) =
        if p.1 = k₁ then
          (Fintype.card {w' : V' // qs'.Q w' = dFun p.1 p.2} : ℂ) * eThetaVal inp' hv' α hF' p.2
        else 0 := fun p => by
      have h1 : ∀ w' : {w' : V' // qs'.Q w' = dFun p.1 p.2},
          (if qs.B u (hbij_N1.symm ⟨p, w'⟩).1 = k₁ then
            eThetaVal inp' hv' α hF' (qs.B (hbij_N1.symm ⟨p, w'⟩).1 v) else 0) =
          if p.1 = k₁ then eThetaVal inp' hv' α hF' p.2 else 0 := fun w' => by
        rw [(hbij_fst p w').1, (hbij_fst p w').2]
      trans ∑ w' : {w' : V' // qs'.Q w' = dFun p.1 p.2},
          if p.1 = k₁ then eThetaVal inp' hv' α hF' p.2 else 0
      · exact Finset.sum_congr rfl fun w' _ => h1 w'
      split_ifs with hp
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · simp
    simp_rw [hterm_p, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k₁]
    · simp only [↓reduceIte]
      simp_rw [hcard_fib, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        eVal_sum_eq_zero hv' hF' hp₀ hα, mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      split_ifs <;> ring
    · intro x _ hxk; simp [hxk]
    · intro h; exact absurd (Finset.mem_univ k₁) h
  have hdFun_eq : ∀ k₂ : F2qCarrier inp'.ops,
      dFun k₁ k₂ = 0 ↔ k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2) = 0 := fun k₂ => by
    dsimp only [dFun]
    constructor
    · intro h
      have hm := congrArg (c ^ 2 * ·) h
      rw [mul_zero, mul_add, mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul] at hm
      linear_combination hm
    · intro h
      have h2f : (2 : F2qCarrier inp'.ops) = 0 := by
        rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
      have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
      have hmul_eq : c⁻¹ ^ 2 * (c * k₁ * k₂) = c⁻¹ * k₁ * k₂ := by
        calc c⁻¹ ^ 2 * (c * k₁ * k₂) = c⁻¹ * (c⁻¹ * c) * k₁ * k₂ := by ring
          _ = c⁻¹ * k₁ * k₂ := by rw [hcc, mul_one]
      calc 1 + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2)
          = 1 + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2) +
              (2 : F2qCarrier inp'.ops) * c⁻¹ ^ 2 * c ^ 2 := by rw [h2f, zero_mul, zero_mul, add_zero]
        _ = 1 + c⁻¹ ^ 2 * (k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2)) + c⁻¹ ^ 2 * c ^ 2 := by ring
        _ = 1 + (c⁻¹ * c) ^ 2 := by rw [h, mul_zero, add_zero]; ring
        _ = 1 + 1 := by rw [hcc, one_pow]
        _ = 0 := CharTwo.add_self_eq_zero 1
  -- Compare actual sum against `hsum_plain`: only `w = u` (`k₁ = 0`) and `w = v` (`k₁ = c`) differ!
  let uN1 : N1V := ⟨u, huQ⟩
  let vN1 : N1V := ⟨v, hvQ⟩
  have huvN1 : uN1 ≠ vN1 := fun h => huv_ne (congrArg Subtype.val h)
  have hdiff_sum :
      (∑ w : N1V,
        (if w.1 ≠ u ∧ qs.B u w.1 = k₁ then (1 : ℂ) else 0) *
          (if w.1 = v then dθ else eThetaVal inp' hv' α hF' (qs.B w.1 v))) -
      (∑ w : N1V, if qs.B u w.1 = k₁ then eThetaVal inp' hv' α hF' (qs.B w.1 v) else 0) =
      (if k₁ = 0 then -eThetaVal inp' hv' α hF' c else 0) +
      (if k₁ = c then (inp'.q : ℂ) else 0) := by
    rw [← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uN1),
      ← Finset.add_sum_erase (Finset.univ.erase uN1) _ (Finset.mem_erase.2 ⟨huvN1.symm, Finset.mem_univ _⟩)]
    have hrest0 : (∑ w ∈ (Finset.univ.erase uN1).erase vN1,
        ((if w.1 ≠ u ∧ qs.B u w.1 = k₁ then (1 : ℂ) else 0) *
            (if w.1 = v then dθ else eThetaVal inp' hv' α hF' (qs.B w.1 v)) -
          (if qs.B u w.1 = k₁ then eThetaVal inp' hv' α hF' (qs.B w.1 v) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hwv : w.1 ≠ v := fun h => (Finset.mem_erase.1 hw).1 (Subtype.ext h)
      have hwu : w.1 ≠ u := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1 (Subtype.ext h)
      simp [hwu, hwv]
    have hdu :
        ((if uN1.1 ≠ u ∧ qs.B u uN1.1 = k₁ then (1 : ℂ) else 0) *
            (if uN1.1 = v then dθ else eThetaVal inp' hv' α hF' (qs.B uN1.1 v)) -
          (if qs.B u uN1.1 = k₁ then eThetaVal inp' hv' α hF' (qs.B uN1.1 v) else 0)) =
        if k₁ = 0 then -eThetaVal inp' hv' α hF' c else 0 := by
      have huu : qs.B u uN1.1 = 0 := qs.B_self u
      simp only [uN1, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul, huu,
        eq_comm (a := (0 : F2qCarrier inp'.ops)), zero_sub]
      change (-if k₁ = 0 then eThetaVal inp' hv' α hF' c else 0) = _
      split_ifs <;> ring
    have hdv :
        ((if vN1.1 ≠ u ∧ qs.B u vN1.1 = k₁ then (1 : ℂ) else 0) *
            (if vN1.1 = v then dθ else eThetaVal inp' hv' α hF' (qs.B vN1.1 v)) -
          (if qs.B u vN1.1 = k₁ then eThetaVal inp' hv' α hF' (qs.B vN1.1 v) else 0)) =
        if k₁ = c then (inp'.q : ℂ) else 0 := by
      have hvv : qs.B vN1.1 v = 0 := qs.B_self v
      have huv_c : qs.B u vN1.1 = c := rfl
      simp only [vN1, huv_ne.symm, ne_eq, not_false_eq_true, true_and, huv_c, ↓reduceIte, hvv, hev0,
        hdθ_val]
      by_cases hkc : k₁ = c
      · subst hkc; simp
      · simp [hkc, Ne.symm hkc]
    rw [hrest0, add_zero, hdu, hdv]
  have hmain :
      (∑ w : N1V,
        (if w.1 ≠ u ∧ qs.B u w.1 = k₁ then (1 : ℂ) else 0) *
          (if w.1 = v then dθ else eThetaVal inp' hv' α hF' (qs.B w.1 v))) =
      ((ε' : ℂ) * (inp'.q : ℂ)) * (∑ k₂ : F2qCarrier inp'.ops,
        if k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2) = 0 then eThetaVal inp' hv' α hF' k₂ else 0) +
      (if k₁ = 0 then -eThetaVal inp' hv' α hF' c else 0) +
      (if k₁ = c then (inp'.q : ℂ) else 0) := by
    have h1 := eq_add_of_sub_eq hdiff_sum
    rw [h1, hsum_plain]
    simp_rw [hdFun_eq]; ring
  rw [hmain]
  rcases eq_or_ne k₁ 0 with rfl | hk1_ne
  · simp only [↓reduceIte, ne_eq, hc.symm]
    have hquad0 : ∀ k₂ : F2qCarrier inp'.ops,
        k₂ ^ 2 + c * 0 * k₂ + (0 ^ 2 + c ^ 2) = 0 ↔ k₂ = c := fun k₂ => by
      have h2 : k₂ ^ 2 + c * 0 * k₂ + (0 ^ 2 + c ^ 2) = (k₂ + c) ^ 2 := by
        have h2f : (2 : F2qCarrier inp'.ops) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
        calc k₂ ^ 2 + c * 0 * k₂ + (0 ^ 2 + c ^ 2) = k₂ ^ 2 + (2 : F2qCarrier inp'.ops) * k₂ * c + c ^ 2 := by
              rw [h2f]; ring
          _ = (k₂ + c) ^ 2 := by ring
      rw [h2, sq_eq_zero_iff, o4m_add_eq_zero_iff]
    simp_rw [hquad0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, if_neg hc.symm, add_zero]
    by_cases htr_c : asTrace (F2qCarrier inp'.ops) c⁻¹ = 0
    · rw [o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' hc htr_c]; simp
    · have htr_c1 : asTrace (F2qCarrier inp'.ops) c⁻¹ ≠ 0 := htr_c
      have heps' : (ε' : ℂ) = 1 := by simp [ε', charTwoSign, htr_c1]
      rw [heps']; ring
  · rw [if_neg hk1_ne, if_neg hk1_ne, add_zero]
    have htr1 : asTrace (F2qCarrier inp'.ops) k₁⁻¹ = 0 := hk₁.resolve_left hk1_ne
    by_cases htr_c : asTrace (F2qCarrier inp'.ops) c⁻¹ = 0
    · obtain ⟨r₁, r₂, hr1_sq, hr2_sq, hr_mul, hr_sum, s₁, s₂, hs1_sq, hs2_sq, hs_mul, hs_sum⟩ :=
        o4m_quad_eq_roots hc hk1_ne htr1 htr_c
      let x₁ := r₁ * s₁ + r₂ * s₂
      let x₂ := r₁ * s₂ + r₂ * s₁
      have h2f : (2 : F2qCarrier inp'.ops) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
      have hquad_fac : ∀ k₂ : F2qCarrier inp'.ops,
          k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2) = (k₂ + x₁) * (k₂ + x₂) := fun k₂ => by
        have hsum_x : x₁ + x₂ = c * k₁ := by
          calc x₁ + x₂ = (r₁ + r₂) * (s₁ + s₂) := by ring
            _ = k₁ * c := by rw [hr_sum, hs_sum]
            _ = c * k₁ := mul_comm _ _
        have hmul_x : x₁ * x₂ = k₁ ^ 2 + c ^ 2 := by
          have hsq_add : ∀ a b : F2qCarrier inp'.ops, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
            calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + (2 : F2qCarrier inp'.ops) * a * b := by ring
              _ = a ^ 2 + b ^ 2 := by rw [h2f]; ring
          have hr_sq : r₁ ^ 2 + r₂ ^ 2 = k₁ ^ 2 := by rw [← hsq_add, hr_sum]
          have hs_sq : s₁ ^ 2 + s₂ ^ 2 = c ^ 2 := by rw [← hsq_add, hs_sum]
          calc x₁ * x₂ = r₁ * r₂ * (s₁ ^ 2 + s₂ ^ 2) + s₁ * s₂ * (r₁ ^ 2 + r₂ ^ 2) := by ring
            _ = 1 * c ^ 2 + 1 * k₁ ^ 2 := by rw [hr_mul, hs_mul, hr_sq, hs_sq]
            _ = k₁ ^ 2 + c ^ 2 := by ring
        calc k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2)
            = k₂ ^ 2 + (x₁ + x₂) * k₂ + x₁ * x₂ := by rw [hsum_x, hmul_x]
          _ = (k₂ + x₁) * (k₂ + x₂) := by ring
      have hx_ne : x₁ ≠ x₂ := fun h => mul_ne_zero hc hk1_ne (by
        have h0 : x₁ + x₂ = 0 := (o4m_add_eq_zero_iff x₁ x₂).2 h
        have hsum_x : x₁ + x₂ = c * k₁ := by
          calc x₁ + x₂ = (r₁ + r₂) * (s₁ + s₂) := by ring
            _ = k₁ * c := by rw [hr_sum, hs_sum]
            _ = c * k₁ := mul_comm _ _
        rw [← hsum_x]; exact h0)
      have hquad_iff : ∀ k₂ : F2qCarrier inp'.ops,
          k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2) = 0 ↔ (k₂ = x₁ ∨ k₂ = x₂) := fun k₂ => by
        rw [hquad_fac, mul_eq_zero, o4m_add_eq_zero_iff, o4m_add_eq_zero_iff]
      have hpair_sum : (∑ k₂ : F2qCarrier inp'.ops,
          if k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2) = 0 then eThetaVal inp' hv' α hF' k₂ else 0) =
          eThetaVal inp' hv' α hF' x₁ + eThetaVal inp' hv' α hF' x₂ := by
        have hsplit : ∀ k₂ : F2qCarrier inp'.ops,
            (if k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2) = 0 then eThetaVal inp' hv' α hF' k₂ else 0) =
            (if k₂ = x₁ then eThetaVal inp' hv' α hF' k₂ else 0) +
            (if k₂ = x₂ then eThetaVal inp' hv' α hF' k₂ else 0) := fun k₂ => by
          by_cases h1 : k₂ = x₁
          · rw [if_pos ((hquad_iff k₂).2 (Or.inl h1)), h1, if_pos rfl, if_neg hx_ne, add_zero]
          · by_cases h2 : k₂ = x₂
            · rw [if_pos ((hquad_iff k₂).2 (Or.inr h2)), h2, if_neg (Ne.symm hx_ne), if_pos rfl, zero_add]
            · rw [if_neg (mt (hquad_iff k₂).1 (not_or.2 ⟨h1, h2⟩)), if_neg h1, if_neg h2, add_zero]
        simp_rw [hsplit]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hpair_sum]
      have htr_x : ∀ (a b : F2qCarrier inp'.ops), a * b = 1 →
          ∀ (x : F2qCarrier inp'.ops), x = a + b →
          (x = 0 ∨ asTrace (F2qCarrier inp'.ops) x⁻¹ = 0) := fun a b hab x hx => by
        rcases eq_or_ne a 0 with rfl | ha0
        · simp at hab
        have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
        subst hb
        rcases eq_or_ne a 1 with rfl | ha1
        · left; rw [hx, inv_one, CharTwo.add_self_eq_zero]
        · right
          have ha1' : a + 1 ≠ 0 := fun h => ha1 ((o4m_add_eq_zero_iff a 1).1 h)
          have h2f' : (2 : F2qCarrier inp'.ops) = 0 := by
            rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          have haa : a + a⁻¹ ≠ 0 := fun h => ha1' (by
            have h1 := congrArg (a * ·) h
            rw [mul_zero, mul_add, mul_inv_cancel₀ ha0, ← sq] at h1
            have hsq : (a + 1) ^ 2 = 0 := by
              calc (a + 1) ^ 2 = a ^ 2 + (2 : F2qCarrier inp'.ops) * a + 1 := by ring
                _ = a ^ 2 + 1 := by rw [h2f', zero_mul, add_zero]
                _ = 0 := h1
            exact sq_eq_zero_iff.1 hsq)
          rw [hx, asTrace_eq_zero_iff]
          refine ⟨a / (a + 1), ?_⟩
          calc (a / (a + 1)) ^ 2 + a / (a + 1)
              = (a ^ 2 + a * (a + 1)) / (a + 1) ^ 2 := by field_simp [ha1']
            _ = ((2 : F2qCarrier inp'.ops) * a ^ 2 + a) /
                  (a ^ 2 + (2 : F2qCarrier inp'.ops) * a + 1) := by ring
            _ = a / (a ^ 2 + 1) := by rw [h2f']; simp only [zero_mul, zero_add, add_zero]
            _ = (a + a⁻¹)⁻¹ := by field_simp [ha0, haa]
      by_cases hkc : k₁ = c
      · have heps' : (ε' : ℂ) = -1 := by simp [ε', charTwoSign, htr_c]
        rw [if_pos hkc, heps']
        have hx0_or : x₁ = 0 ∨ x₂ = 0 := by
          have hm : x₁ * x₂ = 0 := by
            have h0 := hquad_fac 0
            rw [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add, hkc,
              CharTwo.add_self_eq_zero, zero_add, zero_add] at h0
            exact h0.symm
          exact mul_eq_zero.1 hm
        have hzero_other : ∀ u v : F2qCarrier inp'.ops, u = 0 →
            (u + v = k₁ * k₁) → v = k₁ ^ 2 := fun u v hu huv => by
          rw [hu, zero_add] at huv; rw [huv, sq]
        have htr_sq : asTrace (F2qCarrier inp'.ops) (k₁ ^ 2)⁻¹ = 0 := by
          rw [show (k₁ ^ 2)⁻¹ = k₁⁻¹ ^ 2 by ring, asTrace_sq]; exact htr1
        have hev_sq : eThetaVal inp' hv' α hF' (k₁ ^ 2) = 0 :=
          o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' (pow_ne_zero 2 hk1_ne) htr_sq
        have hsum_x : x₁ + x₂ = k₁ * k₁ := by
          calc x₁ + x₂ = (r₁ + r₂) * (s₁ + s₂) := by ring
            _ = k₁ * c := by rw [hr_sum, hs_sum]
            _ = k₁ * k₁ := by rw [hkc]
        rcases hx0_or with hx1_0 | hx2_0
        · have hx2_eq := hzero_other x₁ x₂ hx1_0 hsum_x
          rw [hx1_0, hx2_eq, hev0, hev_sq]; ring
        · have hx1_eq := hzero_other x₂ x₁ hx2_0 (by rw [add_comm, hsum_x])
          rw [hx2_0, hx1_eq, hev0, hev_sq]; ring
      · rw [if_neg hkc, add_zero]
        have hx1_ne0 : x₁ ≠ 0 := fun h0 => hkc (by
          have hmul0 := hquad_fac 0
          rw [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add, h0, zero_add,
            zero_mul] at hmul0
          have hsq0 : (k₁ + c) ^ 2 = 0 := by
            calc (k₁ + c) ^ 2 = k₁ ^ 2 + (2 : F2qCarrier inp'.ops) * k₁ * c + c ^ 2 := by ring
              _ = k₁ ^ 2 + c ^ 2 := by rw [h2f]; ring
              _ = 0 := hmul0
          exact (o4m_add_eq_zero_iff k₁ c).1 (sq_eq_zero_iff.1 hsq0))
        have hx2_ne0 : x₂ ≠ 0 := fun h0 => hkc (by
          have hmul0 := hquad_fac 0
          rw [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add, h0, add_zero,
            mul_zero] at hmul0
          have hsq0 : (k₁ + c) ^ 2 = 0 := by
            calc (k₁ + c) ^ 2 = k₁ ^ 2 + (2 : F2qCarrier inp'.ops) * k₁ * c + c ^ 2 := by ring
              _ = k₁ ^ 2 + c ^ 2 := by rw [h2f]; ring
              _ = 0 := hmul0
          exact (o4m_add_eq_zero_iff k₁ c).1 (sq_eq_zero_iff.1 hsq0))
        have htr1' := (htr_x (r₁ * s₁) (r₂ * s₂) (by
          calc (r₁ * s₁) * (r₂ * s₂) = (r₁ * r₂) * (s₁ * s₂) := by ring
            _ = 1 := by rw [hr_mul, hs_mul, one_mul]) x₁ rfl).resolve_left hx1_ne0
        have htr2' := (htr_x (r₁ * s₂) (r₂ * s₁) (by
          calc (r₁ * s₂) * (r₂ * s₁) = (r₁ * r₂) * (s₂ * s₁) := by ring
            _ = 1 := by rw [hr_mul, mul_comm s₂ s₁, hs_mul, one_mul]) x₂ rfl).resolve_left hx2_ne0
        rw [o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' hx1_ne0 htr1',
          o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' hx2_ne0 htr2']
        simp
    · have hkc : k₁ ≠ c := fun h => htr_c (h ▸ htr1)
      rw [if_neg hkc, add_zero]
      have hno_root : ∀ k₂ : F2qCarrier inp'.ops, k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2) ≠ 0 := by
        intro k₂ hk₂
        have hck : c * k₁ ≠ 0 := mul_ne_zero hc hk1_ne
        have ht : (k₂ * (c * k₁)⁻¹) ^ 2 + (k₂ * (c * k₁)⁻¹) = c⁻¹ ^ 2 + k₁⁻¹ ^ 2 := by
          have hm := congrArg ((c * k₁)⁻¹ ^ 2 * ·) hk₂
          rw [mul_zero] at hm
          linear_combination hm + (by
            field_simp [hc, hk1_ne]
            have h2f' : (2 : F2qCarrier inp'.ops) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
            ring_nf
            rw [h2f']; ring :
            (k₂ * (c * k₁)⁻¹) ^ 2 + (k₂ * (c * k₁)⁻¹) - (c * k₁)⁻¹ ^ 2 * (k₂ ^ 2 + c * k₁ * k₂ + (k₁ ^ 2 + c ^ 2)) - (c⁻¹ ^ 2 + k₁⁻¹ ^ 2) = 0)
        have htr_sum := (asTrace_eq_zero_iff (c⁻¹ ^ 2 + k₁⁻¹ ^ 2)).2 ⟨_, ht⟩
        rw [map_add, asTrace_sq, asTrace_sq, htr1, add_zero] at htr_sum
        exact htr_c htr_sum
      rw [Finset.sum_eq_zero fun k₂ _ => by rw [if_neg (hno_root k₂)], mul_zero]

theorem o4m_adj_eTheta_aux {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2] (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (k₁ : F2qCarrier inp'.ops)
    (hk₁ : k₁ = 0 ∨ asTrace (F2qCarrier inp'.ops) k₁⁻¹ = 0)
    (i j : Fin (enumN1Vecs inp'.ops inp'.qMat).length) :
    (∑ w : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
      (if w ≠ i ∧ (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' i) (n1VecAt inp' w) = k₁
       then (1 : ℂ) else 0) * eThetaCMat inp' α w j) =
      if k₁ = 0 then ((inp'.q : ℂ) - 1) * eThetaCMat inp' α i j else 0 := by
  let qs := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u := n1VecAt inp' i
  let v := n1VecAt inp' j
  let dθ : ℂ := (inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ)
  let N1V := {w : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs.Q w = 1}
  have hsum_N1V :
      (∑ w : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
        (if w ≠ i ∧ qs.B u (n1VecAt inp' w) = k₁ then (1 : ℂ) else 0) * eThetaCMat inp' α w j) =
      ∑ w : N1V, (if w.1 ≠ u ∧ qs.B u w.1 = k₁ then (1 : ℂ) else 0) *
        (if w.1 = v then dθ else eThetaVal inp' hv' α hF' (qs.B w.1 v)) := by
    rw [Fintype.sum_equiv (n1Equiv hv' hF') _ (fun w : N1V =>
      (if w.1 ≠ u ∧ qs.B u w.1 = k₁ then (1 : ℂ) else 0) *
        (if w.1 = v then dθ else eThetaVal inp' hv' α hF' (qs.B w.1 v)))]
    intro w
    rw [buildEThetaInt_entry_eq hv' hF' hp₀ hα w j]
    have hwi : w ≠ i ↔ (n1Equiv hv' hF' w).1 ≠ u :=
      ⟨fun h1 h2 => h1 ((n1Equiv hv' hF').injective (Subtype.ext h2)), fun h1 h2 => h1 (by rw [h2]; rfl)⟩
    have hwj : w = j ↔ (n1Equiv hv' hF' w).1 = v :=
      ⟨fun h1 => by rw [h1]; rfl, fun h1 => (n1Equiv hv' hF').injective (Subtype.ext h1)⟩
    simp only [hwi, hwj, n1Equiv_apply_val]; rfl
  rw [hsum_N1V]
  by_cases hBuv : qs.B u v = 0
  · by_cases hij : i = j
    · subst hij
      have h1 := o4m_adj_eTheta_diag hv' hF' hm2 hε hp₀ hα k₁ hk₁ i
      rw [buildEThetaInt_entry_eq hv' hF' hp₀ hα i i, if_pos rfl]
      change _ = if k₁ = 0 then ((inp'.q : ℂ) - 1) * ((inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ)) else 0
      rw [show (inp'.q : ℂ) ^ (inp'.m₀ - 1) - (inp'.ε : ℂ) = (inp'.q : ℂ) + 1 from by
        rw [hm2, hε]; norm_num]
      exact h1
    · have h1 := o4m_adj_eTheta_zeroB hv' hF' hm2 hε hp₀ hα k₁ hk₁ hij hBuv
      rw [buildEThetaInt_entry_eq hv' hF' hp₀ hα i j, if_neg hij]
      change _ = if k₁ = 0 then (↑inp'.q - 1) * eThetaVal inp' hv' α hF' (qs.B u v) else 0
      rw [hBuv]
      exact h1
  · have h1 := o4m_adj_eTheta_nzB hv' hF' hm2 hε hp₀ hα k₁ hk₁ hBuv
    have hij : i ≠ j := fun h => hBuv (by subst h; exact qs.B_self u)
    rw [buildEThetaInt_entry_eq hv' hF' hp₀ hα i j, if_neg hij]
    exact h1

theorem o4m_A0_y_eq {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2] (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat inp' α).toLin')
    (wStar : Fin (enumN1Vecs inp'.ops inp'.qMat).length) :
    (∑ u' : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
      if u' ≠ wStar ∧
          (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' wStar) (n1VecAt inp' u') = 0
      then y' u' else 0) = ((inp'.q : ℂ) - 1) * y' wStar := by
  obtain ⟨v, rfl⟩ := hy'
  change (∑ u' : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
    if u' ≠ wStar ∧ (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' wStar) (n1VecAt inp' u') = 0
    then (eThetaCMat inp' α *ᵥ v) u' else 0) = ((inp'.q : ℂ) - 1) * (eThetaCMat inp' α *ᵥ v) wStar
  simp only [Matrix.mulVec, dotProduct]
  have h1 : (∑ u', if u' ≠ wStar ∧ (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
        (n1VecAt inp' wStar) (n1VecAt inp' u') = 0 then ∑ j, eThetaCMat inp' α u' j * v j else 0) =
      ∑ j, (∑ u', (if u' ≠ wStar ∧ (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
        (n1VecAt inp' wStar) (n1VecAt inp' u') = 0 then (1 : ℂ) else 0) * eThetaCMat inp' α u' j) * v j := by
    trans ∑ u', ∑ j, (if u' ≠ wStar ∧ (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
        (n1VecAt inp' wStar) (n1VecAt inp' u') = 0 then (1 : ℂ) else 0) * (eThetaCMat inp' α u' j * v j)
    · refine Finset.sum_congr rfl fun u' _ => by
        split_ifs with h
        · simp [h]
        · simp [h]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u' _ => by ring
  rw [h1]
  trans ∑ j : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
      ((inp'.q : ℂ) - 1) * (eThetaCMat inp' α wStar j * v j)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [o4m_adj_eTheta_aux hv' hF' hm2 hε hp₀ hα 0 (Or.inl rfl) wStar j, if_pos rfl, mul_assoc]
  · rw [← Finset.mul_sum]

theorem o4m_Ak_y_eq_zero {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2] (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat inp' α).toLin')
    (wStar : Fin (enumN1Vecs inp'.ops inp'.qMat).length)
    {k : F2qCarrier inp'.ops} (hk : k ≠ 0) (htr : asTrace (F2qCarrier inp'.ops) k⁻¹ = 0) :
    (∑ u' : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
      if (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' wStar) (n1VecAt inp' u') = k
      then y' u' else 0) = 0 := by
  obtain ⟨v, rfl⟩ := hy'
  change (∑ u' : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
    if (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B (n1VecAt inp' wStar) (n1VecAt inp' u') = k
    then (eThetaCMat inp' α *ᵥ v) u' else 0) = 0
  simp only [Matrix.mulVec, dotProduct]
  have h1 : (∑ u', if (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
        (n1VecAt inp' wStar) (n1VecAt inp' u') = k then ∑ j, eThetaCMat inp' α u' j * v j else 0) =
      ∑ j, (∑ u', (if u' ≠ wStar ∧ (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
        (n1VecAt inp' wStar) (n1VecAt inp' u') = k then (1 : ℂ) else 0) * eThetaCMat inp' α u' j) * v j := by
    trans ∑ u', ∑ j, (if u' ≠ wStar ∧ (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
        (n1VecAt inp' wStar) (n1VecAt inp' u') = k then (1 : ℂ) else 0) * (eThetaCMat inp' α u' j * v j)
    · refine Finset.sum_congr rfl fun u' _ => by
        have hne : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
            (n1VecAt inp' wStar) (n1VecAt inp' u') = k → u' ≠ wStar := fun hB hw => hk (by
          rw [← hB, hw, (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B_self])
        by_cases hB : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
            (n1VecAt inp' wStar) (n1VecAt inp' u') = k
        · rw [if_pos hB, if_pos ⟨hne hB, hB⟩]; simp
        · rw [if_neg hB, if_neg (fun h => hB h.2)]; simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u' _ => by ring
  rw [h1]
  simp_rw [o4m_adj_eTheta_aux hv' hF' hm2 hε hp₀ hα k (Or.inr htr) wStar, if_neg hk, zero_mul,
    Finset.sum_const_zero]

end O4mAdjacencyIdentities

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

