/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO4mGram

/-!
# `O⁻_4(q)` `F_k` Kernel Identity, `uVec'` Span, and Three-Point Rank Bump

Completes the `O⁻_4(q)` (`m₀ = 2, ε = -1`) inner geometry needed by `GeomO6Minus`:
1. `o4m_N1_card`: `|N₁'| = q(q² + 1)` and `o4m_eTheta_range_finrank`: `finrank (range E_{θ'}) = q² + 1`.
2. `eThetaCMat_F_k_eq_zero'`: `E_{θ'}(1_{F_k}) = 0` for `k ≠ 0` with `Tr(k⁻¹) = 0`.
3. `o4m_sum_vFiber_eq` and `uVec'_span_eq_top`: `span{uVec' p s'} = range E_{θ'}`.
4. `o4m_three_point_rank_q2`: existence of `(p₀, p₁, p₂)` and bounded `t ∈ [1, 2 q² + 1]`
   for which `M'_pt(1_{p₀} + t 1_{p₁} + t² 1_{p₂})` attains full rank `q²`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section O4mBump

variable {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
  [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
  [CharP (F2qCarrier inp'.ops) 2]
include hv' hF'

private lemma o4m_B_nondeg' (a : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops)
    (h : ∀ v, (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B a v = 0) : a = 0 := by
  have hz : (0 : F2qCarrier inp'.ops) = ⟨inp'.ops.zero⟩ := f2q_zero_def' hv'.hops hF'
  have h0 := hv'.hB_nondeg a fun v => congrArg F2qCarrier.val ((h v).trans hz)
  funext k; exact (congrFun h0 k).trans hz.symm

private lemma o4m_n1_nonempty (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1) :
    0 < (enumN1Vecs inp'.ops inp'.qMat).length := by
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
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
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

/-- Exact count `|N₁'| = q(q² + 1)` for `O⁻_4(q)`. -/
theorem o4m_N1_card (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1) :
    (enumN1Vecs inp'.ops inp'.qMat).length = inp'.q * (inp'.q ^ 2 + 1) := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  have hN1_pos := o4m_n1_nonempty hv' hF' hm2 hε
  let w₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length := ⟨0, hN1_pos⟩
  have hw₀Q : qs'.Q (n1VecAt inp' w₀) = 1 := (n1Equiv hv' hF' w₀).2
  have hcard_eq : ((enumN1Vecs inp'.ops inp'.qMat).length : ℤ) =
      ∑ k : F2qCarrier inp'.ops,
        (Nat.card {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops //
          qs'.Q v = 1 ∧ qs'.B (n1VecAt inp' w₀) v = k} : ℤ) := by
    rw [← Fintype.card_fin (enumN1Vecs inp'.ops inp'.qMat).length,
      Fintype.card_congr (n1Equiv hv' hF')]
    have hsum1 : (∑ _v : {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs'.Q v = 1}, (1 : ℤ)) =
        ((Fintype.card {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs'.Q v = 1} : ℕ) : ℤ) := by
      simp
    rw [← hsum1]
    have hfib := Finset.sum_fiberwise (Finset.univ :
        Finset {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs'.Q v = 1})
      (fun v => qs'.B (n1VecAt inp' w₀) v.1) (fun _ => (1 : ℤ))
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have heqv : ↥(Finset.univ.filter fun v : {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs'.Q v = 1} =>
        qs'.B (n1VecAt inp' w₀) v.1 = k) ≃
        {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs'.Q v = 1 ∧ qs'.B (n1VecAt inp' w₀) v = k} :=
      { toFun := fun ⟨⟨v, hvQ⟩, hvF⟩ => ⟨v, hvQ, (Finset.mem_filter.1 hvF).2⟩
        invFun := fun ⟨v, hvQ, hvB⟩ => ⟨⟨v, hvQ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvB⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr heqv, Fintype.card_coe]
  have hQ0' := valid_Q0_card hv' hF'
  have hdim' : Module.finrank (F2qCarrier inp'.ops)
      (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) = 2 * inp'.m₀ := by simp
  have hB' := fun u hu => o4m_B_nondeg' hv' hF' u hu
  have hQ0_V' : (Nat.card {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops // qs'.Q v = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp'.ops) : ℤ) ^ (2 * inp'.m₀ - 1) +
        inp'.ε * ((Fintype.card (F2qCarrier inp'.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp'.ops) : ℤ) ^ (inp'.m₀ - 1) := by
    simpa [f2qCarrier_card] using hQ0'
  have hfib_val : ∀ k : F2qCarrier inp'.ops,
      (Nat.card {v : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops //
        qs'.Q v = 1 ∧ qs'.B (n1VecAt inp' w₀) v = k} : ℤ) =
      (inp'.q : ℤ) ^ 2 +
        if k = 0 then 0 else -charTwoSign (asTrace (F2qCarrier inp'.ops)) k⁻¹ * (inp'.q : ℤ) := fun k => by
    have hN1 := card_N1_B_fiber qs' hB' (by omega) hdim' hQ0_V' hw₀Q k
    have hpow1 : (inp'.q : ℤ) ^ (2 * inp'.m₀ - 2) = (inp'.q : ℤ) ^ 2 := by rw [hm2]
    have hpow2 : (inp'.q : ℤ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
    rw [f2qCarrier_card, hpow1, hpow2, hε] at hN1
    rw [hN1]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]; ring
  simp_rw [hfib_val, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    f2qCarrier_card, nsmul_eq_mul] at hcard_eq
  have hsum_sign : (∑ k : F2qCarrier inp'.ops,
      if k = 0 then (0 : ℤ) else -charTwoSign (asTrace (F2qCarrier inp'.ops)) k⁻¹ * (inp'.q : ℤ)) =
      (inp'.q : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp'.ops))]
    simp only [↓reduceIte, zero_add]
    have her : (∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops),
        if k = 0 then (0 : ℤ) else -charTwoSign (asTrace (F2qCarrier inp'.ops)) k⁻¹ * (inp'.q : ℤ)) =
        (-(inp'.q : ℤ)) * ∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops),
          charTwoSign (asTrace (F2qCarrier inp'.ops)) k⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkne : k ≠ 0 := Finset.ne_of_mem_erase hk
      simp only [hkne, ↓reduceIte]; ring
    rw [her]
    have hinv_sum : (∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops),
        charTwoSign (asTrace (F2qCarrier inp'.ops)) k⁻¹) = -1 := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F2qCarrier inp'.ops))]
      let eInv : ↥(Finset.univ.erase (0 : F2qCarrier inp'.ops)) ≃
          ↥(Finset.univ.erase (0 : F2qCarrier inp'.ops)) :=
        { toFun := fun k => ⟨k.1⁻¹, Finset.mem_erase.2
            ⟨inv_ne_zero (Finset.ne_of_mem_erase k.2), Finset.mem_univ _⟩⟩
          invFun := fun k => ⟨k.1⁻¹, Finset.mem_erase.2
            ⟨inv_ne_zero (Finset.ne_of_mem_erase k.2), Finset.mem_univ _⟩⟩
          left_inv := fun k => Subtype.ext (inv_inv k.1)
          right_inv := fun k => Subtype.ext (inv_inv k.1) }
      have heqv := Fintype.sum_equiv eInv
        (fun k => charTwoSign (asTrace (F2qCarrier inp'.ops)) k.1⁻¹)
        (fun k => charTwoSign (asTrace (F2qCarrier inp'.ops)) k.1)
        (fun _ => rfl)
      rw [heqv, Finset.sum_coe_sort (Finset.univ.erase (0 : F2qCarrier inp'.ops))]
      have htot := sum_charTwoSign_eq_zero (asTrace (F2qCarrier inp'.ops)) asTrace_surjective
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp'.ops)),
        charTwoSign_zero] at htot
      omega
    rw [hinv_sum]; ring
  rw [hsum_sign] at hcard_eq
  have hZ : ((enumN1Vecs inp'.ops inp'.qMat).length : ℤ) = (inp'.q : ℤ) * ((inp'.q : ℤ) ^ 2 + 1) := by
    rw [hcard_eq]; ring
  exact_mod_cast hZ

/-- Rank of `E_{θ'}` on `O⁻_4(q)` equals `q² + 1`. -/
theorem o4m_eTheta_range_finrank (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0) :
    Module.finrank ℂ (LinearMap.range (eThetaCMat inp' α).toLin') = inp'.q ^ 2 + 1 := by
  have hq2 : (2 : ℂ) ≤ inp'.q := by exact_mod_cast hv'.hq_ge2
  let C : ℂ := (inp'.q : ℂ) * ((inp'.q : ℂ) + 1)
  have hC : C ≠ 0 := by positivity
  let P : Matrix (Fin (enumN1Vecs inp'.ops inp'.qMat).length)
      (Fin (enumN1Vecs inp'.ops inp'.qMat).length) ℂ := C⁻¹ • eThetaCMat inp' α
  have hPsq : P * P = P := by
    have hsq := eThetaCMat_sq_eq hv' hp₀ hα
    have hpow : (inp'.q : ℂ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
    rw [hpow] at hsq
    calc P * P = (C⁻¹ * C⁻¹) • (eThetaCMat inp' α * eThetaCMat inp' α) := by
          simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (C⁻¹ * C⁻¹) • (C • eThetaCMat inp' α) := by rw [hsq]
      _ = ((C⁻¹ * C⁻¹) * C) • eThetaCMat inp' α := by rw [smul_smul]
      _ = C⁻¹ • eThetaCMat inp' α := by rw [mul_assoc, inv_mul_cancel₀ hC, mul_one]
  have hrange_eq : LinearMap.range P.toLin' = LinearMap.range (eThetaCMat inp' α).toLin' := by
    ext x
    simp only [LinearMap.mem_range, Matrix.toLin'_apply, P, Matrix.smul_mulVec]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨C⁻¹ • v, by simp [Matrix.mulVec_smul]⟩
    · rintro ⟨v, rfl⟩; exact ⟨C • v, by rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hC, one_smul]⟩
  let R := LinearMap.range P.toLin'
  let K := LinearMap.ker P.toLin'
  have hRK_inf : R ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨v, rfl⟩, hxK⟩
    have hxK' : P *ᵥ (P *ᵥ v) = 0 := by simpa [K] using hxK
    simp only [Submodule.mem_bot, Matrix.toLin'_apply]
    rw [show P *ᵥ v = P *ᵥ (P *ᵥ v) from by rw [Matrix.mulVec_mulVec, hPsq], hxK']
  have hRK_sup : R ⊔ K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_split : x = P *ᵥ x + (x - P *ᵥ x) := by abel
    rw [hx_split]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ?_)
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_sub, K]
    rw [Matrix.mulVec_mulVec, hPsq, sub_self]
  let bR := Module.finBasis ℂ R
  let bK := Module.finBasis ℂ K
  let r := Module.finrank ℂ R
  let k := Module.finrank ℂ K
  let v : Fin r ⊕ Fin k → (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) :=
    Sum.elim (fun i => (bR i : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ))
      (fun j => (bK j : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ))
  have hv_indep : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    let sumR : R := ∑ i : Fin r, c (.inl i) • bR i
    let sumK : K := ∑ j : Fin k, c (.inr j) • bK j
    have hsumR_coe : (sumR : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) =
        ∑ i : Fin r, c (.inl i) • (bR i : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) := by
      change R.subtype (∑ i : Fin r, c (.inl i) • bR i) = _
      simp [map_sum, map_smul]
    have hsumK_coe : (sumK : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) =
        ∑ j : Fin k, c (.inr j) • (bK j : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) := by
      change K.subtype (∑ j : Fin k, c (.inr j) • bK j) = _
      simp [map_sum, map_smul]
    have hsum : (sumR : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) +
        (sumK : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) = 0 := by
      rw [hsumR_coe, hsumK_coe]
      simpa [v, Fintype.sum_sum_type] using hc
    have hr_neg : (sumR : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) =
        -(sumK : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) := eq_neg_of_add_eq_zero_left hsum
    have hr_in_K : (sumR : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) ∈ K := by
      rw [hr_neg]; exact K.neg_mem sumK.2
    have hr0_coe : (sumR : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) = 0 := by
      have hm : (sumR : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) ∈ R ⊓ K := ⟨sumR.2, hr_in_K⟩
      rwa [hRK_inf, Submodule.mem_bot] at hm
    have hk0_coe : (sumK : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) = 0 := by
      rw [hr0_coe, zero_add] at hsum; exact hsum
    cases x with
    | inl i =>
      have h0 : sumR = 0 := Subtype.ext hr0_coe
      exact Fintype.linearIndependent_iff.1 bR.linearIndependent _ h0 i
    | inr j =>
      have h0 : sumK = 0 := Subtype.ext hk0_coe
      exact Fintype.linearIndependent_iff.1 bK.linearIndependent _ h0 j
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    have hx : x ∈ R ⊔ K := by rw [hRK_sup]; trivial
    rcases Submodule.mem_sup.1 hx with ⟨rx, hrx, kx, hkx, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · have hrb : (⟨rx, hrx⟩ : R) ∈ Submodule.span ℂ (Set.range bR) := by
        rw [bR.span_eq]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hrb
      rcases hrb with ⟨cr, hcr⟩
      have hcr' : rx = ∑ i, cr i • (bR i : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) := by
        have := congrArg R.subtype hcr.symm
        simpa [map_sum, map_smul] using this
      rw [hcr']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨.inl i, rfl⟩)
    · have hkb : (⟨kx, hkx⟩ : K) ∈ Submodule.span ℂ (Set.range bK) := by
        rw [bK.span_eq]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hkb
      rcases hkb with ⟨ck, hck⟩
      have hck' : kx = ∑ j, ck j • (bK j : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) := by
        have := congrArg K.subtype hck.symm
        simpa [map_sum, map_smul] using this
      rw [hck']
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨.inr j, rfl⟩)
  let b : Module.Basis (Fin r ⊕ Fin k) ℂ (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) :=
    Module.Basis.mk hv_indep hv_span
  have hb_eq : ∀ x, b x = v x := fun x => Module.Basis.mk_apply hv_indep hv_span x
  let Bmat : Matrix (Fin (enumN1Vecs inp'.ops inp'.qMat).length) (Fin r ⊕ Fin k) ℂ :=
    Matrix.of fun w x => b x w
  let Amat : Matrix (Fin r ⊕ Fin k) (Fin (enumN1Vecs inp'.ops inp'.qMat).length) ℂ :=
    Matrix.of fun x w => (b.repr (Pi.single w 1)) x
  have hBA : Bmat * Amat = 1 := by
    ext w₁ w₂
    simp only [Matrix.mul_apply, Bmat, Amat, Matrix.of_apply, Matrix.one_apply]
    have hsum := congrFun (b.sum_repr (Pi.single w₂ (1 : ℂ))) w₁
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
    calc ∑ x, b x w₁ * (b.repr (Pi.single w₂ 1)) x
        = ∑ x, (b.repr (Pi.single w₂ 1)) x * b x w₁ :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = if w₁ = w₂ then 1 else 0 := hsum
  have htr_eq : (Amat * P * Bmat).trace = P.trace := by
    rw [Matrix.trace_mul_comm (Amat * P) Bmat, ← Matrix.mul_assoc Bmat Amat P, hBA, Matrix.one_mul]
  have hPb : ∀ x, P *ᵥ b x = Sum.elim (fun i => b (.inl i)) (fun _ => 0) x := fun x => by
    rw [hb_eq]
    cases x with
    | inl i =>
      rcases (bR i).2 with ⟨z, hz⟩
      change P *ᵥ z = (bR i : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) at hz
      change P *ᵥ (bR i : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) = _
      rw [← hz, Matrix.mulVec_mulVec, hPsq, hz]
      simp [hb_eq, v]
    | inr j =>
      have hk := (bK j).2
      simp only [LinearMap.mem_ker, Matrix.toLin'_apply, K] at hk
      exact hk
  have hdiag : ∀ x, (Amat * P * Bmat) x x = Sum.elim (fun _ => (1 : ℂ)) (fun _ => 0) x := fun x => by
    simp only [Matrix.mul_apply, Amat, Bmat, Matrix.of_apply]
    have hlin : (∑ j, (∑ w, (b.repr (Pi.single w 1)) x * P w j) * b x j) =
        b.repr (P *ᵥ b x) x := by
      have h_single : ∀ u : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ,
          b.repr u x = ∑ w, u w * (b.repr (Pi.single w 1)) x := fun u => by
        have hu : u = ∑ w, u w • Pi.single w (1 : ℂ) := by
          ext w; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hu]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [h_single (P *ᵥ b x)]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hlin, hPb x]
    cases x with
    | inl i => simp [b.repr_self]
    | inr j => simp
  have htr_r : (Amat * P * Bmat).trace = (r : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, hdiag, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hP_trace : P.trace = (inp'.q : ℂ) ^ 2 + 1 := by
    have hEt : (eThetaCMat inp' α).trace =
        ((enumN1Vecs inp'.ops inp'.qMat).length : ℂ) * ((inp'.q : ℂ) + 1) := by
      simp only [Matrix.trace, Matrix.diag]
      have hdiag_e : ∀ w, eThetaCMat inp' α w w = ((inp'.q : ℂ) + 1) := fun w => by
        have he := buildEThetaInt_entry_eq hv' hF' hp₀ hα w w
        have hpow : (inp'.q : ℂ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
        simpa [hpow, hε, sub_neg_eq_add] using he
      simp_rw [hdiag_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc P.trace = C⁻¹ * (eThetaCMat inp' α).trace := by simp [P, Matrix.trace_smul, smul_eq_mul]
      _ = C⁻¹ * (((inp'.q * (inp'.q ^ 2 + 1) : ℕ) : ℂ) * ((inp'.q : ℂ) + 1)) := by
          rw [hEt, o4m_N1_card hv' hF' hm2 hε]
      _ = (inp'.q : ℂ) ^ 2 + 1 := by
          dsimp only [C]; push_cast; field_simp [hC]
  have hr_eq : (r : ℂ) = ((inp'.q ^ 2 + 1 : ℕ) : ℂ) := by
    rw [← htr_r, htr_eq, hP_trace]; push_cast; rfl
  have hr_nat : r = inp'.q ^ 2 + 1 := Nat.cast_injective hr_eq
  rw [← hrange_eq]
  exact hr_nat

private lemma o4m_perp_aniso_Q_card
    (u_hyp f_hyp : Fin (2 * inp'.m₀) → F2qCarrier inp'.ops)
    (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    (huQ : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q u_hyp = 0)
    (hfQ : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q f_hyp = 0)
    (hB : (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B u_hyp f_hyp = 1)
    {r : F2qCarrier inp'.ops} (hr : r ≠ 0) :
    Fintype.card {z : perpSubmodule (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF') u_hyp f_hyp //
      (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').Q z.1 = r} = inp'.q + 1 := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let V'' := perpSubmodule qs' u_hyp f_hyp
  let qs'' := restrictQuadSpace qs' V''
  have hB' := fun u hu => o4m_B_nondeg' hv' hF' u hu
  have hB'' := perpSubmodule_nondeg qs' hB' u_hyp f_hyp huQ hfQ hB
  have hQ0' := valid_Q0_card hv' hF'
  have hdim' : Module.finrank (F2qCarrier inp'.ops)
      (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) = 2 * inp'.m₀ := by simp
  obtain ⟨hdim'', hQ0'', _⟩ :=
    hyperbolicPerp_Q0_card_exact qs' (by omega) hdim' hv'.hε hQ0' u_hyp f_hyp huQ hfQ hB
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
  have hdimV'' : Module.finrank (F2qCarrier inp'.ops) V'' = 2 := by
    have h2m : 2 * (inp'.m₀ - 1) = 2 := by omega
    rwa [h2m] at hdim''
  have hz_exists : ∃ z₀ : V'', z₀ ≠ 0 := by
    by_contra h0; push Not at h0
    have hsubV : Subsingleton V'' := ⟨fun a b => by rw [h0 a, h0 b]⟩
    have : Module.finrank (F2qCarrier inp'.ops) V'' = 0 := Module.finrank_zero_of_subsingleton
    rw [hdimV''] at this; omega
  obtain ⟨z₀, hz₀_nz⟩ := hz_exists
  have ha₀ : qs''.Q z₀ ≠ 0 := fun h0 => hz₀_nz (hV''_aniso z₀ h0)
  have hnot_z0 : ¬ (∀ z, qs''.B z₀ z = 0) := fun h => hz₀_nz (hB'' z₀ h)
  push Not at hnot_z0
  obtain ⟨w_z, hw_z⟩ := hnot_z0
  let z₁ := (qs''.B z₀ w_z)⁻¹ • w_z
  have hz₀₁_B : qs''.B z₀ z₁ = 1 := by
    change qs''.B z₀ ((qs''.B z₀ w_z)⁻¹ • w_z) = 1
    rw [qs''.B_smul_right, inv_mul_cancel₀ hw_z]
  have hlin : LinearIndependent (F2qCarrier inp'.ops) ![z₀, z₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : c 0 • z₀ + c 1 • z₁ = 0 := by simpa [Fin.sum_univ_two] using hc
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
  have hbasis_eq : Submodule.span (F2qCarrier inp'.ops) (Set.range ![z₀, z₁]) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hlin, Fintype.card_fin, hdimV'']
  let a₀ := qs''.Q z₀
  let c₀ := a₀ * qs''.Q z₁
  let coord : (F2qCarrier inp'.ops × F2qCarrier inp'.ops) ≃ V'' :=
    { toFun := fun xy => xy.1 • z₀ + (a₀ * xy.2) • z₁
      invFun := fun z => (qs''.B z z₁, a₀⁻¹ * qs''.B z₀ z)
      left_inv := fun ⟨u, v⟩ => by
        ext
        · dsimp only
          rw [qs''.B_add_left, qs''.B_smul_left, qs''.B_smul_left, hz₀₁_B, qs''.B_self,
            mul_one, mul_zero, add_zero]
        · dsimp only
          rw [qs''.B_add_right, qs''.B_smul_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B,
            mul_zero, zero_add, mul_one, ← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
      right_inv := fun z => by
        have hz_mem : z ∈ Submodule.span (F2qCarrier inp'.ops) (Set.range ![z₀, z₁]) := by
          rw [hbasis_eq]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hz_mem
        obtain ⟨c, rfl⟩ := hz_mem
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [qs''.B_add_left, qs''.B_smul_left, qs''.B_smul_left, hz₀₁_B, qs''.B_self,
          mul_one, mul_zero, add_zero,
          qs''.B_add_right, qs''.B_smul_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B,
          mul_zero, zero_add, mul_one, ← mul_assoc, mul_inv_cancel₀ ha₀, one_mul] }
  have hQ_coord : ∀ u v : F2qCarrier inp'.ops,
      qs''.Q (coord (u, v)) = a₀ * normAS c₀ (u, v) := fun u v => by
    change qs''.Q (u • z₀ + (a₀ * v) • z₁) = a₀ * normAS c₀ (u, v)
    dsimp only [normAS, c₀]
    rw [qs''.polar, qs''.Q_smul, qs''.Q_smul, qs''.B_smul_left, qs''.B_smul_right, hz₀₁_B]
    change u ^ 2 * a₀ + (a₀ * v) ^ 2 * qs''.Q z₁ + u * (a₀ * v * 1) = _
    ring
  have hc₀_aniso : ∀ u : F2qCarrier inp'.ops, u ^ 2 + u + c₀ ≠ 0 := fun u hu => by
    have hQ0 : qs''.Q (coord (u, 1)) = 0 := by
      rw [hQ_coord]; dsimp only [normAS]; rw [mul_one, one_pow, mul_one, hu, mul_zero]
    have hc0 := hV''_aniso _ hQ0
    have hB0 := congrArg (qs''.B z₀) hc0
    change qs''.B z₀ (u • z₀ + (a₀ * 1) • z₁) = qs''.B z₀ 0 at hB0
    rw [qs''.B_add_right, qs''.B_smul_right, qs''.B_smul_right, qs''.B_self, hz₀₁_B,
      mul_zero, zero_add, mul_one, mul_one,
      show qs''.B z₀ 0 = 0 from by simpa using qs''.B_smul_right 0 z₀ 0] at hB0
    exact ha₀ hB0
  have heqv : {z : V'' // qs'.Q z.1 = r} ≃
      ↥(Finset.univ.filter fun p : F2qCarrier inp'.ops × F2qCarrier inp'.ops =>
        normAS c₀ p = r / a₀) :=
    { toFun := fun ⟨z, hz⟩ => ⟨coord.symm z, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have h := hQ_coord (coord.symm z).1 (coord.symm z).2
        rw [coord.apply_symm_apply] at h
        change qs'.Q z.1 = _ at h
        rw [hz] at h
        exact (eq_div_iff ha₀).2 (by rw [mul_comm]; exact h.symm)⟩⟩
      invFun := fun ⟨p, hp⟩ => ⟨coord p, by
        have hp' := (Finset.mem_filter.1 hp).2
        change qs''.Q (coord p) = r
        rw [hQ_coord, hp', mul_div_cancel₀ _ ha₀]⟩
      left_inv := fun ⟨z, _⟩ => Subtype.ext (coord.apply_symm_apply z)
      right_inv := fun ⟨p, _⟩ => Subtype.ext (coord.symm_apply_apply p) }
  rw [Fintype.card_congr heqv, Fintype.card_coe]
  convert card_normAS_fiber hc₀_aniso (div_ne_zero hr ha₀)
  rw [f2qCarrier_card]

omit hv' instF' hF' [CharP (F2qCarrier inp'.ops) 2] in
lemma o4m_eTheta_real_vec_norm_zero
    {v : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ}
    (hv_real : ∀ w, star (v w) = v w) (hnorm : v ⬝ᵥ v = 0) : v = 0 := by
  have hre : ∑ w, Complex.normSq (v w) = 0 := by
    have h0 : (v ⬝ᵥ v).re = 0 := by rw [hnorm, Complex.zero_re]
    have hsum : (v ⬝ᵥ v) = ∑ w, ((Complex.normSq (v w) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Complex.mul_conj, show (starRingEnd ℂ) (v w) = star (v w) from rfl, hv_real w]
    rw [hsum, Complex.re_sum] at h0
    simpa using h0
  ext w
  rw [Pi.zero_apply]
  have hw0 : Complex.normSq (v w) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))).1 hre w (Finset.mem_univ w)
  exact Complex.normSq_eq_zero.1 hw0

/-- On `O⁻_4(q)`, `E_{θ'}(1_{F_k}) = 0` for every `k ≠ 0` with `asTrace k⁻¹ = 0`. -/
theorem eThetaCMat_F_k_eq_zero' (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (w₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length)
    {k : F2qCarrier inp'.ops} (hk0 : k ≠ 0) (htr : asTrace (F2qCarrier inp'.ops) k⁻¹ = 0) :
    eThetaCMat inp' α *ᵥ
      (fun w => if (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
        (n1VecAt inp' w₀) (n1VecAt inp' w) = k then (1 : ℂ) else 0) = 0 := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u₀ := n1VecAt inp' w₀
  have hu₀Q : qs'.Q u₀ = 1 := (n1Equiv hv' hF' w₀).2
  let fkVec : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ :=
    fun w => if qs'.B u₀ (n1VecAt inp' w) = k then 1 else 0
  have hsum_all := eThetaVal_sum_eq_zero' hv' hF' hm2 hε hp₀ hα
  have h0val : eThetaVal inp' hv' α hF' 0 = 1 := by
    unfold eThetaVal; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd rfl h]; simp [hε]
  have htr_sq : asTrace (F2qCarrier inp'.ops) (k⁻¹ ^ 2) = 0 := by
    rw [asTrace_sq]; exact htr
  obtain ⟨t₀, ht₀⟩ := (asTrace_eq_zero_iff (k⁻¹ ^ 2)).1 htr_sq
  have hrow_sum : ∀ w₁ : Fin (enumN1Vecs inp'.ops inp'.qMat).length,
      qs'.B u₀ (n1VecAt inp' w₁) = k →
      (eThetaCMat inp' α *ᵥ fkVec) w₁ = 0 := fun w₁ hw₁ => by
    let v₁ := n1VecAt inp' w₁
    have hv₁Q : qs'.Q v₁ = 1 := (n1Equiv hv' hF' w₁).2
    let u_hyp := (t₀ * k) • u₀ + v₁
    have hu_hypQ : qs'.Q u_hyp = 0 := by
      rw [qs'.polar, qs'.Q_smul, hu₀Q, hv₁Q, mul_one, qs'.B_smul_left, hw₁]
      have hk_sq : (t₀ ^ 2 + t₀) * k ^ 2 = 1 := by rw [ht₀]; field_simp [hk0]
      calc (t₀ * k) ^ 2 + 1 + t₀ * k * k
          = (t₀ ^ 2 + t₀) * k ^ 2 + 1 := by ring
        _ = 1 + 1 := by rw [hk_sq]
        _ = 0 := CharTwo.add_self_eq_zero 1
    let f₀ := k⁻¹ • u₀
    have hf₀B : qs'.B u_hyp f₀ = 1 := by
      change qs'.B u₀ v₁ = k at hw₁
      rw [qs'.B_add_left, qs'.B_smul_left, qs'.B_smul_right, qs'.B_smul_right, qs'.B_self,
        mul_zero, mul_zero, zero_add, qs'.B_symm v₁ u₀, hw₁]
      exact inv_mul_cancel₀ hk0
    let f_hyp := f₀ + qs'.Q f₀ • u_hyp
    have hf_hypB : qs'.B u_hyp f_hyp = 1 := by
      rw [qs'.B_add_right, hf₀B, qs'.B_smul_right, qs'.B_self, mul_zero, add_zero]
    have hf_hypQ : qs'.Q f_hyp = 0 := by
      rw [qs'.polar, qs'.Q_smul, qs'.Q_smul, hu_hypQ, mul_zero, add_zero, qs'.B_smul_right,
        qs'.B_symm f₀ u_hyp, hf₀B, mul_one, CharTwo.add_self_eq_zero]
    let sp := hyperbolicSplitEquiv qs' u_hyp f_hyp hu_hypQ hf_hypQ hf_hypB
    let V'' := perpSubmodule qs' u_hyp f_hyp
    have hB' := fun u hu => o4m_B_nondeg' hv' hF' u hu
    have hQ0' := valid_Q0_card hv' hF'
    have hdim' : Module.finrank (F2qCarrier inp'.ops)
        (Fin (2 * inp'.m₀) → F2qCarrier inp'.ops) = 2 * inp'.m₀ := by simp
    obtain ⟨_, hQ0'', _⟩ :=
      hyperbolicPerp_Q0_card_exact qs' (by omega) hdim' hv'.hε hQ0' u_hyp f_hyp hu_hypQ hf_hypQ hf_hypB
    have hQ0''_1 : (Nat.card {v'' : V'' // qs'.Q v''.1 = 0} : ℤ) = 1 := by
      rw [hQ0'', f2qCarrier_card, hm2, hε]; norm_num
    let _instFSub : Fintype {v'' : V'' // qs'.Q v''.1 = 0} := Fintype.ofFinite _
    have hfc : Fintype.card {v'' : V'' // qs'.Q v''.1 = 0} = 1 := by
      have hz := hQ0''_1; rw [Nat.card_eq_fintype_card] at hz; omega
    have hsub : Subsingleton {v'' : V'' // qs'.Q v''.1 = 0} :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hV''_aniso : ∀ z : V'', qs'.Q z.1 = 0 → z = 0 := fun z hz => by
      have heq : (⟨z, hz⟩ : {v'' : V'' // qs'.Q v''.1 = 0}) =
          ⟨0, by simpa using qs'.Q_smul 0 0⟩ := Subsingleton.elim _ _
      exact congrArg Subtype.val heq
    have hent : ∀ w₂, eThetaCMat inp' α w₁ w₂ =
        if w₁ = w₂ then ((inp'.q : ℂ) + 1)
        else eThetaVal inp' hv' α hF' (qs'.B v₁ (n1VecAt inp' w₂)) := fun w₂ => by
      have he := buildEThetaInt_entry_eq hv' hF' hp₀ hα w₁ w₂
      have hpow : (inp'.q : ℂ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
      rw [hpow, hε] at he; exact he
    simp only [Matrix.mulVec, dotProduct, fkVec, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hfib := Finset.sum_fiberwise (Finset.univ.filter fun w₂ => qs'.B u₀ (n1VecAt inp' w₂) = k)
      (fun w₂ => qs'.B v₁ (n1VecAt inp' w₂)) (fun w₂ => eThetaCMat inp' α w₁ w₂)
    rw [← hfib]
    have h0_sum : (∑ w₂ ∈ (Finset.univ.filter fun w₂ => qs'.B u₀ (n1VecAt inp' w₂) = k).filter
        (fun w₂ => qs'.B v₁ (n1VecAt inp' w₂) = 0), eThetaCMat inp' α w₁ w₂) =
        ((inp'.q : ℂ) + 1) := by
      have hsing : ((Finset.univ.filter fun w₂ => qs'.B u₀ (n1VecAt inp' w₂) = k).filter
          (fun w₂ => qs'.B v₁ (n1VecAt inp' w₂) = 0)) = {w₁} := by
        ext w₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hw₂_u, hw₂_v⟩
          let v₂ := n1VecAt inp' w₂
          have hv₂Q : qs'.Q v₂ = 1 := (n1Equiv hv' hF' w₂).2
          let d := v₁ + v₂
          have hdQ : qs'.Q d = 0 := by
            rw [qs'.polar, hv₁Q, hv₂Q, hw₂_v, add_zero, CharTwo.add_self_eq_zero]
          have hdu : qs'.B u_hyp d = 0 := by
            change qs'.B u₀ v₁ = k at hw₁
            change qs'.B u₀ v₂ = k at hw₂_u
            change qs'.B v₁ v₂ = 0 at hw₂_v
            dsimp only [d, u_hyp]
            rw [qs'.B_add_left, qs'.B_add_right, qs'.B_add_right, qs'.B_smul_left,
              qs'.B_self, hw₁, qs'.B_smul_left, hw₂_u, hw₂_v, CharTwo.add_self_eq_zero,
              add_zero, add_zero]
          have hdf : qs'.B f_hyp d = 0 := by
            have hd_u0 : qs'.B u₀ d = 0 := by
              rw [qs'.B_add_right, hw₁, hw₂_u, CharTwo.add_self_eq_zero]
            dsimp only [f_hyp, f₀]
            rw [qs'.B_add_left, qs'.B_smul_left, qs'.B_smul_left, hd_u0, hdu, mul_zero, mul_zero,
              add_zero]
          have hd_perp : (⟨d, hdu, hdf⟩ : V'') = 0 := hV''_aniso ⟨d, hdu, hdf⟩ hdQ
          have hd0 : v₁ + v₂ = 0 := congrArg Subtype.val hd_perp
          have hv12 : v₁ = v₂ := by
            funext j
            have hj := congrFun hd0 j
            have h2 := congrArg (· + v₂ j) hj
            rwa [Pi.add_apply, Pi.zero_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero,
              zero_add] at h2
          exact ((n1Equiv hv' hF').injective (Subtype.ext hv12)).symm
        · intro hw12; subst hw12; exact ⟨hw₁, qs'.B_self v₁⟩
      rw [hsing, Finset.sum_singleton, hent w₁]
      simp
    have hr_sum : ∀ r : F2qCarrier inp'.ops, r ≠ 0 →
        (∑ w₂ ∈ (Finset.univ.filter fun w₂ => qs'.B u₀ (n1VecAt inp' w₂) = k).filter
          (fun w₂ => qs'.B v₁ (n1VecAt inp' w₂) = r), eThetaCMat inp' α w₁ w₂) =
        if asTrace (F2qCarrier inp'.ops) r⁻¹ = 0 then 0
        else ((inp'.q : ℂ) + 1) * eThetaVal inp' hv' α hF' r := fun r hr0 => by
      by_cases htr_r : asTrace (F2qCarrier inp'.ops) r⁻¹ = 0
      · simp only [htr_r, ↓reduceIte]
        refine Finset.sum_eq_zero fun w₂ hw₂ => ?_
        have hw₂' := (Finset.mem_filter.1 hw₂).2
        have hw12 : w₁ ≠ w₂ := fun h => hr0 (by rw [← hw₂', ← h, qs'.B_self])
        rw [hent w₂, ite_eq_right_iff.2 fun h => absurd h hw12, hw₂']
        exact o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' hr0 htr_r
      · simp only [htr_r, ↓reduceIte]
        have hterm_r : ∀ w₂ ∈ (Finset.univ.filter fun w₂ => qs'.B u₀ (n1VecAt inp' w₂) = k).filter
            (fun w₂ => qs'.B v₁ (n1VecAt inp' w₂) = r),
            eThetaCMat inp' α w₁ w₂ = eThetaVal inp' hv' α hF' r := fun w₂ hw₂ => by
          have hw₂' := (Finset.mem_filter.1 hw₂).2
          have hw12 : w₁ ≠ w₂ := fun h => hr0 (by rw [← hw₂', ← h, qs'.B_self])
          rw [hent w₂, ite_eq_right_iff.2 fun h => absurd h hw12, hw₂']
        rw [Finset.sum_congr rfl hterm_r, Finset.sum_const, nsmul_eq_mul]
        congr 1
        let a := 1 + t₀ + k⁻¹ ^ 2 * r
        let b := t₀ * k ^ 2 + r
        let c_r := r + (r / k) ^ 2
        have hc_r_ne : c_r ≠ 0 := by
          intro h0
          have hsq_rk : r = k ^ 2 := by
            have hmul := congrArg (k ^ 2 * ·) h0
            rw [mul_zero] at hmul
            have : k ^ 2 * (r + (r / k) ^ 2) = r * (k ^ 2 + r) := by
              field_simp [hk0]
            rw [this] at hmul
            rcases mul_eq_zero.1 hmul with h | h
            · exact absurd h hr0
            · have hadd := congrArg (· + r) h
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd
              exact hadd.symm
          apply htr_r
          rw [hsq_rk, ← inv_pow]
          exact htr_sq
        have h_ab : 1 + a * b = c_r := by
          have hkt : (t₀ ^ 2 + t₀) * k ^ 2 = 1 := by rw [ht₀]; field_simp [hk0]
          have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
            rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          apply mul_right_cancel₀ (pow_ne_zero 2 hk0)
          dsimp only [a, b, c_r]
          calc (1 + (1 + t₀ + k⁻¹ ^ 2 * r) * (t₀ * k ^ 2 + r)) * k ^ 2
              = (k ^ 2 + ((t₀ ^ 2 + t₀) * k ^ 2) * k ^ 2) +
                  (2 : F2qCarrier inp'.ops) * (t₀ * r * k ^ 2) + (r * k ^ 2 + r ^ 2) := by
                  field_simp [hk0]; ring
            _ = 0 + 0 + (r * k ^ 2 + r ^ 2) := by
                  rw [hkt, one_mul, CharTwo.add_self_eq_zero, h2, zero_mul]
            _ = (r + (r / k) ^ 2) * k ^ 2 := by
                  rw [zero_add, zero_add]; field_simp [hk0]
        have heqvZ : ↥((Finset.univ.filter fun w₂ => qs'.B u₀ (n1VecAt inp' w₂) = k).filter
            (fun w₂ => qs'.B v₁ (n1VecAt inp' w₂) = r)) ≃ {z : V'' // qs'.Q z.1 = c_r} :=
          { toFun := fun ⟨w₂, hw₂⟩ =>
              let v₂ := n1VecAt inp' w₂
              have hv₂Q : qs'.Q v₂ = 1 := (n1Equiv hv' hF' w₂).2
              have hw₂u : qs'.B u₀ v₂ = k := (Finset.mem_filter.1 (Finset.mem_filter.1 hw₂).1).2
              have hw₂v : qs'.B v₁ v₂ = r := (Finset.mem_filter.1 hw₂).2
              let p_sp := sp v₂
              have hv₂_dec : v₂ = p_sp.1.1 • u_hyp + p_sp.1.2 • f_hyp + p_sp.2.1 :=
                (sp.left_inv v₂).symm
              have hp1 : p_sp.1.2 = b := by
                have hBu := congrArg (qs'.B u_hyp) hv₂_dec
                rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
                  qs'.B_self, hf_hypB, p_sp.2.2.1, mul_zero, mul_one, zero_add, add_zero] at hBu
                have hB_lhs : qs'.B u_hyp v₂ = b := by
                  rw [qs'.B_add_left, qs'.B_smul_left, hw₂u, hw₂v]; dsimp only [b]; ring
                rw [hB_lhs] at hBu; exact hBu.symm
              have hp2 : p_sp.1.1 = a := by
                have hBf := congrArg (qs'.B f_hyp) hv₂_dec
                rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
                  qs'.B_symm f_hyp u_hyp, hf_hypB, qs'.B_self, p_sp.2.2.2,
                  mul_one, mul_zero, add_zero, add_zero] at hBf
                have hBf_lhs : qs'.B f_hyp v₂ = a := by
                  rw [qs'.B_add_left, qs'.B_smul_left, qs'.B_smul_left, hw₂u,
                    qs'.B_add_left, qs'.B_smul_left, hw₂u, hw₂v]
                  dsimp only [a, f₀]; rw [qs'.Q_smul, hu₀Q, mul_one]; field_simp [hk0]; ring
                rw [hBf_lhs] at hBf; exact hBf.symm
              ⟨p_sp.2, by
                have hQ := hyperbolicSplitEquiv_Q qs' u_hyp f_hyp hu_hypQ hf_hypQ hf_hypB
                  p_sp.1.1 p_sp.1.2 p_sp.2
                have hv₂_sp : sp.symm p_sp = v₂ := sp.left_inv v₂
                change qs'.Q (sp.symm p_sp) = _ at hQ
                rw [hv₂_sp, hv₂Q, hp1, hp2] at hQ
                have hadd := congrArg (· + a * b) hQ
                rw [h_ab, add_comm (a * b) _, add_assoc, CharTwo.add_self_eq_zero,
                  add_zero] at hadd
                exact hadd.symm⟩
            invFun := fun ⟨z, hz⟩ =>
              let v₂ := a • u_hyp + b • f_hyp + z.1
              have hv₂Q : qs'.Q v₂ = 1 := by
                have hQ := hyperbolicSplitEquiv_Q qs' u_hyp f_hyp hu_hypQ hf_hypQ hf_hypB a b z
                change qs'.Q v₂ = a * b + qs'.Q z.1 at hQ
                rw [hQ, hz, ← h_ab, add_comm (a * b) _, add_assoc, CharTwo.add_self_eq_zero, add_zero]
              ⟨(n1Equiv hv' hF').symm ⟨v₂, hv₂Q⟩, by
                have hn : n1VecAt inp' ((n1Equiv hv' hF').symm ⟨v₂, hv₂Q⟩) = v₂ :=
                  congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply ⟨v₂, hv₂Q⟩)
                have hBu₀_u : qs'.B u₀ u_hyp = k := by
                  rw [qs'.B_add_right, qs'.B_smul_right, qs'.B_self, mul_zero, zero_add, hw₁]
                have hBu₀_f : qs'.B u₀ f_hyp = k⁻¹ := by
                  rw [qs'.B_add_right, qs'.B_smul_right, qs'.B_self, mul_zero, zero_add,
                    qs'.B_smul_right, hBu₀_u]
                  dsimp only [f₀]
                  rw [qs'.Q_smul, hu₀Q, mul_one]
                  field_simp [hk0]
                have hBv_u : qs'.B v₁ u_hyp = t₀ * k ^ 2 := by
                  rw [qs'.B_add_right, qs'.B_smul_right, qs'.B_self, add_zero, qs'.B_symm v₁ u₀, hw₁]
                  ring
                have hBv_f : qs'.B v₁ f_hyp = 1 + t₀ := by
                  rw [qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right, qs'.B_symm v₁ u₀, hw₁,
                    hBv_u]
                  dsimp only [f₀]
                  rw [qs'.Q_smul, hu₀Q, mul_one]
                  field_simp [hk0]
                have hB_perp_u : qs'.B u₀ z.1 = 0 := by
                  have hz_u : qs'.B u_hyp z.1 = 0 := z.2.1
                  have hz_f : qs'.B f_hyp z.1 = 0 := z.2.2
                  rw [qs'.B_add_left, qs'.B_smul_left, qs'.B_smul_left, hz_u, mul_zero, add_zero] at hz_f
                  exact (mul_eq_zero.1 hz_f).resolve_left (inv_ne_zero hk0)
                have hB_perp_v : qs'.B v₁ z.1 = 0 := by
                  have hz_u : qs'.B u_hyp z.1 = 0 := z.2.1
                  rw [qs'.B_add_left, qs'.B_smul_left, hB_perp_u, mul_zero, zero_add] at hz_u
                  exact hz_u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hn]
                constructor
                · rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
                    hBu₀_u, hBu₀_f, hB_perp_u, add_zero]
                  dsimp only [a, b]
                  calc (1 + t₀ + k⁻¹ ^ 2 * r) * k + (t₀ * k ^ 2 + r) * k⁻¹
                      = k + (t₀ + t₀) * k + k⁻¹ * (r + r) := by field_simp [hk0]; ring
                    _ = k := by
                        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
                          zero_mul, mul_zero, add_zero, add_zero]
                · rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
                    hBv_u, hBv_f, hB_perp_v, add_zero]
                  dsimp only [a, b]
                  calc (1 + t₀ + k⁻¹ ^ 2 * r) * (t₀ * k ^ 2) + (t₀ * k ^ 2 + r) * (1 + t₀)
                      = ((1 + t₀) * (t₀ * k ^ 2) + (1 + t₀) * (t₀ * k ^ 2)) +
                          (t₀ + t₀) * r + r := by field_simp [hk0]; ring
                    _ = r := by
                        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
                          zero_mul, zero_add, zero_add]⟩
            left_inv := fun ⟨w₂, hw₂⟩ => by
              apply Subtype.ext
              dsimp only
              let v₂ := n1VecAt inp' w₂
              have hw₂u : qs'.B u₀ v₂ = k := (Finset.mem_filter.1 (Finset.mem_filter.1 hw₂).1).2
              have hw₂v : qs'.B v₁ v₂ = r := (Finset.mem_filter.1 hw₂).2
              let p_sp := sp v₂
              have hv₂_dec : v₂ = p_sp.1.1 • u_hyp + p_sp.1.2 • f_hyp + p_sp.2.1 :=
                (sp.left_inv v₂).symm
              have hp1 : p_sp.1.2 = b := by
                have hBu := congrArg (qs'.B u_hyp) hv₂_dec
                rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
                  qs'.B_self, hf_hypB, p_sp.2.2.1, mul_zero, mul_one, zero_add, add_zero] at hBu
                have hB_lhs : qs'.B u_hyp v₂ = b := by
                  rw [qs'.B_add_left, qs'.B_smul_left, hw₂u, hw₂v]; dsimp only [b]; ring
                rw [hB_lhs] at hBu; exact hBu.symm
              have hp2 : p_sp.1.1 = a := by
                have hBf := congrArg (qs'.B f_hyp) hv₂_dec
                rw [qs'.B_add_right, qs'.B_add_right, qs'.B_smul_right, qs'.B_smul_right,
                  qs'.B_symm f_hyp u_hyp, hf_hypB, qs'.B_self, p_sp.2.2.2,
                  mul_one, mul_zero, add_zero, add_zero] at hBf
                have hBf_lhs : qs'.B f_hyp v₂ = a := by
                  rw [qs'.B_add_left, qs'.B_smul_left, qs'.B_smul_left, hw₂u,
                    qs'.B_add_left, qs'.B_smul_left, hw₂u, hw₂v]
                  dsimp only [a, f₀]; rw [qs'.Q_smul, hu₀Q, mul_one]; field_simp [hk0]; ring
                rw [hBf_lhs] at hBf; exact hBf.symm
              have hv_eq : a • u_hyp + b • f_hyp + p_sp.2.1 = v₂ := by
                rw [← hp2, ← hp1]; exact hv₂_dec.symm
              refine (n1Equiv hv' hF').injective (Subtype.ext ?_)
              rw [congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply _)]
              exact hv_eq
            right_inv := fun ⟨z, hz⟩ => by
              apply Subtype.ext
              dsimp only
              have hn : n1VecAt inp' ((n1Equiv hv' hF').symm
                  ⟨a • u_hyp + b • f_hyp + z.1, by
                    have hQ := hyperbolicSplitEquiv_Q qs' u_hyp f_hyp hu_hypQ hf_hypQ hf_hypB a b z
                    change qs'.Q (a • u_hyp + b • f_hyp + z.1) = a * b + qs'.Q z.1 at hQ
                    rw [hQ, hz, ← h_ab, add_comm (a * b) _, add_assoc, CharTwo.add_self_eq_zero,
                      add_zero]⟩) =
                  a • u_hyp + b • f_hyp + z.1 :=
                congrArg Subtype.val ((n1Equiv hv' hF').apply_symm_apply _)
              change (sp (n1VecAt inp' _)).2 = z
              rw [hn]
              have hr := sp.right_inv ((a, b), z)
              change sp (a • u_hyp + b • f_hyp + z.1) = ((a, b), z) at hr
              exact congrArg Prod.snd hr }
        rw [← Fintype.card_coe ((Finset.univ.filter fun w₂ => qs'.B u₀ (n1VecAt inp' w₂) = k).filter
            (fun w₂ => qs'.B v₁ (n1VecAt inp' w₂) = r)),
          Fintype.card_congr heqvZ, o4m_perp_aniso_Q_card hv' hF' u_hyp f_hyp hm2 hε
          hu_hypQ hf_hypQ hf_hypB hc_r_ne]
        push_cast; rfl
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp'.ops)),
      h0_sum]
    have her : (∑ r ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops),
        ∑ w₂ ∈ (Finset.univ.filter fun w₂ => qs'.B u₀ (n1VecAt inp' w₂) = k).filter
          (fun w₂ => qs'.B v₁ (n1VecAt inp' w₂) = r), eThetaCMat inp' α w₁ w₂) =
        ((inp'.q : ℂ) + 1) * ∑ r ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops),
          eThetaVal inp' hv' α hF' r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 := Finset.ne_of_mem_erase hr
      rw [hr_sum r hr0]
      split_ifs with htr0
      · rw [o4m_eThetaVal_eq_zero_of_asTrace_inv_zero hv' hF' hr0 htr0, mul_zero]
      · rfl
    rw [her]
    have hsum_er : (∑ r ∈ Finset.univ.erase (0 : F2qCarrier inp'.ops),
        eThetaVal inp' hv' α hF' r) = -1 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun r => eThetaVal inp' hv' α hF' r)
        (Finset.mem_univ (0 : F2qCarrier inp'.ops))
      rw [hsum_all, h0val] at h1
      exact eq_neg_of_add_eq_zero_right h1
    rw [hsum_er]; ring
  have hdot0 : fkVec ⬝ᵥ (eThetaCMat inp' α *ᵥ fkVec) = 0 := by
    simp only [dotProduct, fkVec, ite_mul, one_mul, zero_mul]
    exact Finset.sum_eq_zero fun w₁ _ => by
      split_ifs with h1
      · exact hrow_sum w₁ h1
      · rfl
  let C : ℂ := (inp'.q : ℂ) * ((inp'.q : ℂ) + 1)
  have hq2 : (2 : ℂ) ≤ inp'.q := by exact_mod_cast hv'.hq_ge2
  have hC : C ≠ 0 := by positivity
  let v := eThetaCMat inp' α *ᵥ fkVec
  have hsymm : ∀ i j, eThetaCMat inp' α i j = eThetaCMat inp' α j i := fun i j => by
    have hs := congrFun (congrFun (eThetaCMat_symm hv' hp₀ hα) j) i
    simpa [Matrix.transpose_apply] using hs
  have hsq : eThetaCMat inp' α * eThetaCMat inp' α = C • eThetaCMat inp' α := by
    have h := eThetaCMat_sq_eq hv' hp₀ hα
    have hpow : (inp'.q : ℂ) ^ (inp'.m₀ - 1) = inp'.q := by rw [hm2, pow_one]
    rwa [hpow] at h
  have hv_norm : v ⬝ᵥ v = 0 := by
    calc v ⬝ᵥ v = fkVec ⬝ᵥ ((eThetaCMat inp' α * eThetaCMat inp' α) *ᵥ fkVec) := by
          simp only [v, dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w _ => ?_
          rw [hsymm w j]; ring
      _ = C * (fkVec ⬝ᵥ (eThetaCMat inp' α *ᵥ fkVec)) := by
          rw [hsq]
          simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
      _ = 0 := by rw [hdot0, mul_zero]
  have hv_real : ∀ w, star (v w) = v w := fun w => by
    change (starRingEnd ℂ) (v w) = v w
    simp only [v, Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    have hE : (starRingEnd ℂ) (eThetaCMat inp' α w w₂) = eThetaCMat inp' α w w₂ := by
      rw [buildEThetaInt_entry_eq hv' hF' hp₀ hα]
      split_ifs
      · simp
      · exact eThetaVal_real hv' hF' hp₀ hα _
    have hfk : (starRingEnd ℂ) (fkVec w₂) = fkVec w₂ := by
      dsimp only [fkVec]; split_ifs <;> simp
    rw [hE, hfk]
  exact o4m_eTheta_real_vec_norm_zero hv_real hv_norm

lemma o4m_uVec_real
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (p s' : Fin inp'.sReps.length) (w : Fin (enumN1Vecs inp'.ops inp'.qMat).length) :
    star (uVec' inp' α p s' w) = uVec' inp' α p s' w := by
  change (starRingEnd ℂ) (uVec' inp' α p s' w) = uVec' inp' α p s' w
  simp only [uVec', Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  have hE : (starRingEnd ℂ) (eThetaCMat inp' α w w₂) = eThetaCMat inp' α w w₂ := by
    rw [buildEThetaInt_entry_eq hv' hF' hp₀ hα]
    split_ifs
    · simp
    · exact eThetaVal_real hv' hF' hp₀ hα _
  have hvf : (starRingEnd ℂ) (vFiber' inp' p s' w₂) = vFiber' inp' p s' w₂ := by
    dsimp only [vFiber']; split_ifs <;> simp
  rw [hE, hvf]

private lemma o4m_S_act_nonempty (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    (w₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length) :
    (Finset.univ.filter fun p : Fin inp'.sReps.length =>
      (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
        (n1VecAt inp' w₀) (sVecAt inp' p) ≠ 0).Nonempty := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u₀ := n1VecAt inp' w₀
  have hu₀Q : qs'.Q u₀ = 1 := (n1Equiv hv' hF' w₀).2
  have hs := o4m_sCard_eq hv' hm2 hε
  have hq2 : 2 ≤ inp'.q := hv'.hq_ge2
  have hs0 : 0 < inp'.sReps.length := by rw [hs]; positivity
  have hs1 : 1 < inp'.sReps.length := by rw [hs]; nlinarith
  let p₁ : Fin inp'.sReps.length := ⟨0, hs0⟩
  let p₂ : Fin inp'.sReps.length := ⟨1, hs1⟩
  by_cases h1 : qs'.B u₀ (sVecAt inp' p₁) ≠ 0
  · exact ⟨p₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
  by_cases h2 : qs'.B u₀ (sVecAt inp' p₂) ≠ 0
  · exact ⟨p₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
  push Not at h1 h2
  have hne12 : p₁ ≠ p₂ := by intro h; have := congrArg Fin.val h; norm_num [p₁, p₂] at this
  have hβ : qs'.B (sVecAt inp' p₁) (sVecAt inp' p₂) ≠ 0 := o4m_B_ne_zero hv' hF' hm2 hε hne12
  let u₁ := sVecAt inp' p₁
  let f₁ := (qs'.B (sVecAt inp' p₁) (sVecAt inp' p₂))⁻¹ • sVecAt inp' p₂
  have hu₁Q : qs'.Q u₁ = 0 := sVecAt_Q hv' hF' p₁
  have hf₁Q : qs'.Q f₁ = 0 := by
    rw [qs'.Q_smul, sVecAt_Q hv' hF' p₂, mul_zero]
  have hf₁B : qs'.B u₁ f₁ = 1 := by
    change qs'.B u₁ ((qs'.B u₁ (sVecAt inp' p₂))⁻¹ • sVecAt inp' p₂) = 1
    rw [qs'.B_smul_right, inv_mul_cancel₀ hβ]
  have hB' := fun u hu => o4m_B_nondeg' hv' hF' u hu
  have hB'' := perpSubmodule_nondeg qs' hB' u₁ f₁ hu₁Q hf₁Q hf₁B
  let u₀_sub : perpSubmodule qs' u₁ f₁ :=
    ⟨u₀, by rw [qs'.B_symm]; exact h1,
      by change qs'.B ((qs'.B u₁ (sVecAt inp' p₂))⁻¹ • sVecAt inp' p₂) u₀ = 0
         rw [qs'.B_smul_left, qs'.B_symm (sVecAt inp' p₂) u₀, h2, mul_zero]⟩
  have hu₀_nz : u₀_sub ≠ 0 := fun h0 => by
    have h0' : u₀ = 0 := congrArg Subtype.val h0
    have hQ0 : qs'.Q u₀ = 0 := by rw [h0']; simpa using qs'.Q_smul 0 0
    rw [hu₀Q] at hQ0; exact one_ne_zero hQ0
  have hnot0 : ¬ (∀ z, (restrictQuadSpace qs' (perpSubmodule qs' u₁ f₁)).B u₀_sub z = 0) :=
    fun h => hu₀_nz (hB'' u₀_sub h)
  push Not at hnot0
  obtain ⟨z, hz⟩ := hnot0
  let v := u₁ + qs'.Q z.1 • f₁ + z.1
  have hvQ : qs'.Q v = 0 := by
    have hQ := hyperbolicSplitEquiv_Q qs' u₁ f₁ hu₁Q hf₁Q hf₁B 1 (qs'.Q z.1) z
    change qs'.Q (1 • u₁ + qs'.Q z.1 • f₁ + z.1) = 1 * qs'.Q z.1 + qs'.Q z.1 at hQ
    rw [one_smul, one_mul, CharTwo.add_self_eq_zero] at hQ
    exact hQ
  have hv_nz : v ≠ 0 := fun h0 => by
    have hBf : qs'.B f₁ v = 0 := by rw [h0]; simpa using qs'.B_smul_right 0 f₁ 0
    rw [qs'.B_add_right, qs'.B_add_right, qs'.B_symm f₁ u₁, hf₁B, qs'.B_smul_right,
      qs'.B_self, mul_zero, z.2.2, add_zero, add_zero] at hBf
    exact one_ne_zero hBf
  let p := (sRepOfVec hv' hF' v hv_nz hvQ).1
  obtain ⟨c, hc, hpc⟩ := (sRepOfVec hv' hF' v hv_nz hvQ).2
  refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  rw [hpc, qs'.B_smul_right, qs'.B_add_right, qs'.B_add_right, h1,
    qs'.B_smul_right, qs'.B_symm u₀ f₁,
    show qs'.B f₁ u₀ = 0 from u₀_sub.2.2, mul_zero, add_zero, zero_add]
  exact mul_ne_zero hc hz

/-- Identity on `O⁻_4(q)`: summing `vFiber' p (t'_{w₀} p)` over active points `B(u₀, p) ≠ 0`
yields `c₀ • 1_{w₀} + 2 • ∑_{Tr(k⁻¹)=0, k≠0} 1_{F_k}` with `0 < c₀`. -/
theorem o4m_sum_vFiber_eq (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    (w₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length) :
    let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
    let u₀ := n1VecAt inp' w₀
    let S_act := Finset.univ.filter fun p : Fin inp'.sReps.length =>
      qs'.B u₀ (sVecAt inp' p) ≠ 0
    0 < S_act.card ∧
      (∑ p ∈ S_act, vFiber' inp' p (HypSplitData.ksnTransvAct inp' w₀ p)) =
        (S_act.card : ℂ) • Pi.single w₀ 1 +
          (2 : ℂ) • ∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp'.ops =>
              k ≠ 0 ∧ asTrace (F2qCarrier inp'.ops) k⁻¹ = 0),
            (fun w => if qs'.B u₀ (n1VecAt inp' w) = k then (1 : ℂ) else 0) := by
  let qs' := toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF'
  let u₀ := n1VecAt inp' w₀
  have hu₀Q : qs'.Q u₀ = 1 := (n1Equiv hv' hF' w₀).2
  let S_act := Finset.univ.filter fun p : Fin inp'.sReps.length => qs'.B u₀ (sVecAt inp' p) ≠ 0
  have hS_pos : 0 < S_act.card := (o4m_S_act_nonempty hv' hF' hm2 hε w₀).card_pos
  refine ⟨hS_pos, ?_⟩
  ext w
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have hterm_eq : ∀ p ∈ S_act,
      vFiber' inp' p (HypSplitData.ksnTransvAct inp' w₀ p) w =
        if HypSplitData.ksnTransvAct inp' w p = HypSplitData.ksnTransvAct inp' w₀ p
        then (1 : ℂ) else 0 := fun p _ => by
    rw [vFiber'_symm hv' hF', vFiber']
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hw0 : w = w₀
  · subst hw0
    have hfilt : S_act.filter
        (fun p => HypSplitData.ksnTransvAct inp' w p = HypSplitData.ksnTransvAct inp' w p) =
        S_act := by
      ext p; simp
    rw [hfilt]
    have hzero : (∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp'.ops =>
          k ≠ 0 ∧ asTrace (F2qCarrier inp'.ops) k⁻¹ = 0),
        if qs'.B u₀ (n1VecAt inp' w) = k then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k ≠ 0 := (Finset.mem_filter.1 hk).2.1
      change (if qs'.B u₀ u₀ = k then (1 : ℂ) else 0) = 0
      rw [qs'.B_self, ite_eq_right_iff]
      intro h; exact absurd h.symm hk0
    rw [ite_eq_left_iff.2 fun h => absurd rfl h, mul_one, hzero, mul_zero, add_zero]
  · have hsingle : (if w = w₀ then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.2 fun h => absurd h hw0
    rw [hsingle, mul_zero, zero_add]
    let v := n1VecAt inp' w
    have hvQ : qs'.Q v = 1 := (n1Equiv hv' hF' w).2
    have hvu0 : v ≠ u₀ := fun h => hw0 ((n1Equiv hv' hF').injective (Subtype.ext h))
    let r := qs'.B u₀ v
    let P_hit := S_act.filter fun p =>
      HypSplitData.ksnTransvAct inp' w p = HypSplitData.ksnTransvAct inp' w₀ p
    change (P_hit.card : ℂ) = _
    have hP_sub : ∀ p ∈ P_hit, ∃ t : F2qCarrier inp'.ops,
        t ^ 2 + r * t + 1 = 0 ∧
        ∃ c : F2qCarrier inp'.ops, c ≠ 0 ∧ sVecAt inp' p = c • (v + t • u₀) := fun p hp => by
      have hp_act : qs'.B u₀ (sVecAt inp' p) ≠ 0 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      have hp_eq : HypSplitData.ksnTransvAct inp' w p = HypSplitData.ksnTransvAct inp' w₀ p :=
        (Finset.mem_filter.1 hp).2
      let u_p := sVecAt inp' p
      have hu_pQ : qs'.Q u_p = 0 := sVecAt_Q hv' hF' p
      let a := qs'.B u_p u₀
      let b := qs'.B u_p v
      have ha0 : a ≠ 0 := by dsimp only [a]; rw [qs'.B_symm]; exact hp_act
      have hb0 : b ≠ 0 := by
        intro h0
        have hfix : HypSplitData.ksnTransvAct inp' w p = p :=
          (o4mTransvAct'_self_iff hv' hF' w p).2 h0
        rw [hfix] at hp_eq
        exact hp_act (by rw [qs'.B_symm]; exact (o4mTransvAct'_self_iff hv' hF' w₀ p).1 hp_eq.symm)
      rcases o4mTransvAct'_prop hv' hF' w p with ⟨c₁, hc₁, hc₁_eq⟩
      rcases o4mTransvAct'_prop hv' hF' w₀ p with ⟨c₀, hc₀, hc₀_eq⟩
      rw [hp_eq, hc₀_eq] at hc₁_eq
      let lam := c₁⁻¹ * c₀
      have hlam0 : lam ≠ 0 := mul_ne_zero (inv_ne_zero hc₁) hc₀
      have hlin : u_p + b • v = lam • (u_p + a • u₀) := by
        dsimp only [u_p, a, b, v, u₀, lam]
        have h := congrArg (c₁⁻¹ • ·) hc₁_eq.symm
        rwa [smul_smul, inv_mul_cancel₀ hc₁, one_smul, smul_smul] at h
      have hlam_sq : b ^ 2 = lam * a ^ 2 := by
        have hBu := congrArg (fun x => qs'.B x u_p) hlin
        rw [qs'.B_add_left, qs'.B_self, zero_add, qs'.B_smul_left,
          qs'.B_smul_left, qs'.B_add_left, qs'.B_self, zero_add, qs'.B_smul_left,
          qs'.B_symm v u_p, qs'.B_symm u₀ u_p] at hBu
        change b * b = lam * (a * a) at hBu
        simpa [sq] using hBu
      have hlam_ne1 : lam ≠ 1 := by
        intro h1
        rw [h1, one_mul] at hlam_sq
        have hba : b = a := by
          have h0 : (b + a) ^ 2 = 0 := by
            have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
              rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
            calc (b + a) ^ 2 = b ^ 2 + a ^ 2 + (2 : F2qCarrier inp'.ops) * (b * a) := by ring
              _ = (a ^ 2 + a ^ 2) + 0 := by rw [hlam_sq, h2, zero_mul]
              _ = 0 := by rw [add_zero, CharTwo.add_self_eq_zero]
          have hadd0 := sq_eq_zero_iff.1 h0
          have hadd := congrArg (· + a) hadd0
          rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd
        rw [h1, one_smul] at hlin
        have hbv : b • v = a • u₀ := by
          funext k
          have hk := congrFun hlin k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          have hadd := congrArg (u_p k + ·) hk
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add,
            ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at hadd
          exact hadd
        rw [hba] at hbv
        exact hvu0 (funext fun k => mul_left_cancel₀ ha0 (congrFun hbv k))
      let t := b / a
      have ht_sq : t ^ 2 = lam := by
        dsimp only [t]; rw [div_pow, hlam_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 ha0)]
      have ht_ne1 : t ≠ 1 := fun h1 => hlam_ne1 (by rw [← ht_sq, h1, one_pow])
      have h1t_ne : 1 + t ≠ 0 := fun h0 => ht_ne1 (by
        have h1' := congrArg (1 + ·) h0
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at h1'
        exact h1')
      have h1lam : (1 + lam) • u_p = (t * a) • (v + t • u₀) := by
        have h1lam' : (1 + lam) • u_p = b • v + (lam * a) • u₀ := by
          funext k
          have hk := congrFun hlin k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          have hadd := congrArg (· + lam * u_p k + b * v k) hk
          have hlhs : u_p k + b * v k + lam * u_p k + b * v k = (1 + lam) * u_p k := by
            calc u_p k + b * v k + lam * u_p k + b * v k
                = (u_p k + lam * u_p k) + (b * v k + b * v k) := by ring
              _ = (1 + lam) * u_p k := by
                  rw [CharTwo.add_self_eq_zero, add_zero]; ring
          have hrhs : lam * (u_p k + a * u₀ k) + lam * u_p k + b * v k =
              b * v k + lam * a * u₀ k := by
            calc lam * (u_p k + a * u₀ k) + lam * u_p k + b * v k
                = (lam * u_p k + lam * u_p k) + (b * v k + lam * a * u₀ k) := by ring
              _ = b * v k + lam * a * u₀ k := by rw [CharTwo.add_self_eq_zero, zero_add]
          rw [hlhs, hrhs] at hadd
          exact hadd
        rw [h1lam']
        have hba : b = t * a := (div_mul_cancel₀ b ha0).symm
        rw [hba, ← ht_sq, smul_add, smul_smul, show t ^ 2 * a = (t * a) * t by ring]
      have h1lam_ne : 1 + lam ≠ 0 := by
        rw [← ht_sq]
        have hsq1t : (1 + t) ^ 2 = 1 + t ^ 2 := by
          have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
            rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          calc (1 + t) ^ 2 = 1 + t ^ 2 + (2 : F2qCarrier inp'.ops) * t := by ring
            _ = 1 + t ^ 2 := by rw [h2, zero_mul, add_zero]
        rw [← hsq1t]
        exact pow_ne_zero 2 h1t_ne
      have hup_eq : u_p = ((1 + lam)⁻¹ * (t * a)) • (v + t • u₀) := by
        have := congrArg ((1 + lam)⁻¹ • ·) h1lam
        rwa [smul_smul, inv_mul_cancel₀ h1lam_ne, one_smul, smul_smul] at this
      have hQt : t ^ 2 + r * t + 1 = 0 := by
        have hQ := congrArg qs'.Q hup_eq
        rw [hu_pQ, qs'.Q_smul, qs'.polar, hvQ, qs'.Q_smul, hu₀Q, mul_one, qs'.B_smul_right,
          qs'.B_symm v u₀] at hQ
        change 0 = ((1 + lam)⁻¹ * (t * a)) ^ 2 * (1 + t ^ 2 + t * r) at hQ
        have ht0 : t ≠ 0 := div_ne_zero hb0 ha0
        have hsc0 : ((1 + lam)⁻¹ * (t * a)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (mul_ne_zero (inv_ne_zero h1lam_ne) (mul_ne_zero ht0 ha0))
        have h0 := (mul_eq_zero.1 hQ.symm).resolve_left hsc0
        linear_combination h0
      refine ⟨t, hQt, (1 + lam)⁻¹ * (t * a),
        mul_ne_zero (inv_ne_zero h1lam_ne) (mul_ne_zero (div_ne_zero hb0 ha0) ha0), hup_eq⟩
    by_cases hr0 : r = 0
    · have hP0 : P_hit = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro p hp
        obtain ⟨t, ht, _⟩ := hP_sub p hp
        rw [hr0, zero_mul, add_zero] at ht
        have ht1 : (t + 1) ^ 2 = 0 := by
          have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
            rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          calc (t + 1) ^ 2 = t ^ 2 + 1 + (2 : F2qCarrier inp'.ops) * t := by ring
            _ = 0 := by rw [ht, h2, zero_mul, add_zero]
        have ht_eq1 : t = 1 := by
          have h0 := sq_eq_zero_iff.1 ht1
          have := congrArg (· + 1) h0
          rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
        obtain ⟨t', ht', _, _, hup⟩ := hP_sub p hp
        rw [hr0, zero_mul, add_zero] at ht'
        have ht1' : (t' + 1) ^ 2 = 0 := by
          have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
            rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          calc (t' + 1) ^ 2 = t' ^ 2 + 1 + (2 : F2qCarrier inp'.ops) * t' := by ring
            _ = 0 := by rw [ht', h2, zero_mul, add_zero]
        have ht_eq1' : t' = 1 := by
          have h0 := sq_eq_zero_iff.1 ht1'
          have := congrArg (· + 1) h0
          rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
        rw [ht_eq1', one_smul] at hup
        have hBu := congrArg (qs'.B u₀) hup
        rw [qs'.B_smul_right, qs'.B_add_right, qs'.B_self, add_zero] at hBu
        change qs'.B u₀ (sVecAt inp' p) = _ * r at hBu
        rw [hr0, mul_zero] at hBu
        exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2 hBu
      rw [hP0, Finset.card_empty, Nat.cast_zero]
      have hzero : (∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp'.ops =>
            k ≠ 0 ∧ asTrace (F2qCarrier inp'.ops) k⁻¹ = 0),
          if qs'.B u₀ (n1VecAt inp' w) = k then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk0 : k ≠ 0 := (Finset.mem_filter.1 hk).2.1
        change (if r = k then (1 : ℂ) else 0) = 0
        rw [hr0, ite_eq_right_iff]
        intro h; exact absurd h.symm hk0
      rw [hzero, mul_zero]
    · by_cases htr : asTrace (F2qCarrier inp'.ops) r⁻¹ = 0
      · have htr_sq : asTrace (F2qCarrier inp'.ops) (r⁻¹ ^ 2) = 0 := by
          rw [asTrace_sq]; exact htr
        obtain ⟨s₀, hs₀⟩ := (asTrace_eq_zero_iff (r⁻¹ ^ 2)).1 htr_sq
        let t₁ := r * s₀
        let t₂ := r * (s₀ + 1)
        have ht12 : t₁ ≠ t₂ := fun h => hr0 (by
          have hdiff : t₂ + t₁ = 0 := by rw [h, CharTwo.add_self_eq_zero]
          have hcalc : t₂ + t₁ = r := by
            dsimp only [t₁, t₂]
            calc r * (s₀ + 1) + r * s₀ = (r * s₀ + r * s₀) + r := by ring
              _ = r := by rw [CharTwo.add_self_eq_zero, zero_add]
          rwa [hcalc] at hdiff)
        have hquad_mk : ∀ t : F2qCarrier inp'.ops, t ^ 2 + r * t + 1 = 0 →
            ∃ p ∈ P_hit, ∃ c : F2qCarrier inp'.ops, c ≠ 0 ∧ sVecAt inp' p = c • (v + t • u₀) :=
          fun t ht => by
          let vec := v + t • u₀
          have hB_u0 : qs'.B u₀ vec = r := by
            rw [qs'.B_add_right, qs'.B_smul_right, qs'.B_self, mul_zero, add_zero]
          have hB_v : qs'.B v vec = t * r := by
            rw [qs'.B_add_right, qs'.B_self, zero_add, qs'.B_smul_right, qs'.B_symm v u₀]
          have hvec_nz : vec ≠ 0 := fun h0 => hr0 (by
            rw [← hB_u0, h0]; simpa using qs'.B_smul_right 0 u₀ 0)
          have hvecQ : qs'.Q vec = 0 := by
            rw [qs'.polar, hvQ, qs'.Q_smul, hu₀Q, mul_one, qs'.B_smul_right, qs'.B_symm v u₀]
            change 1 + t ^ 2 + t * r = 0
            linear_combination ht
          let p := (sRepOfVec hv' hF' vec hvec_nz hvecQ).1
          obtain ⟨c, hc, hpc⟩ := (sRepOfVec hv' hF' vec hvec_nz hvecQ).2
          have hp_act : qs'.B u₀ (sVecAt inp' p) ≠ 0 := by
            rw [hpc, qs'.B_smul_right, hB_u0]; exact mul_ne_zero hc hr0
          have ht0 : t ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero, mul_zero, zero_add, zero_add] at ht; exact one_ne_zero ht
          have h_mid : t * (t + r) = 1 := by
            have : t * (t + r) + 1 = t ^ 2 + r * t + 1 := by ring
            rw [ht] at this
            have h1 := congrArg (· + 1) this
            rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h1
          have hp_eq : HypSplitData.ksnTransvAct inp' w p = HypSplitData.ksnTransvAct inp' w₀ p := by
            rcases o4mTransvAct'_prop hv' hF' w p with ⟨c₁, hc₁, h1⟩
            rcases o4mTransvAct'_prop hv' hF' w₀ p with ⟨c₀, hc₀, h0⟩
            have h1' : sVecAt inp' (HypSplitData.ksnTransvAct inp' w p) =
                (c₁ * c * t) • (t • v + u₀) := by
              change qs'.B v vec = t * r at hB_v
              rw [h1, hpc, qs'.B_smul_left, qs'.B_symm vec (n1VecAt inp' w),
                show n1VecAt inp' w = v from rfl, hB_v]
              funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have htr1 : 1 + t * r = t ^ 2 := by
                calc 1 + t * r = (1 + t * r) + (t ^ 2 + t ^ 2) := by
                      rw [CharTwo.add_self_eq_zero, add_zero]
                  _ = (t ^ 2 + r * t + 1) + t ^ 2 := by ring
                  _ = 0 + t ^ 2 := by rw [ht]
                  _ = t ^ 2 := zero_add _
              calc c₁ * (c * (v k + t * u₀ k) + c * (t * r) * v k)
                  = (c₁ * c) * ((1 + t * r) * v k + t * u₀ k) := by ring
                _ = (c₁ * c) * (t ^ 2 * v k + t * u₀ k) := by rw [htr1]
                _ = (c₁ * c * t) * (t * v k + u₀ k) := by ring
            have h0' : sVecAt inp' (HypSplitData.ksnTransvAct inp' w₀ p) =
                (c₀ * c * t⁻¹) • (t • v + u₀) := by
              rw [h0, hpc, qs'.B_smul_left, qs'.B_symm vec (n1VecAt inp' w₀),
                show n1VecAt inp' w₀ = u₀ from rfl, hB_u0]
              funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              calc c₀ * (c * (v k + t * u₀ k) + c * r * u₀ k)
                  = (c₀ * c * (v k + (t + r) * u₀ k)) * 1 := by ring
                _ = (c₀ * c * (v k + (t + r) * u₀ k)) * (t⁻¹ * t) := by
                    rw [inv_mul_cancel₀ ht0]
                _ = (c₀ * c * t⁻¹) * (t * v k + (t * (t + r)) * u₀ k) := by ring
                _ = (c₀ * c * t⁻¹) * (t * v k + u₀ k) := by rw [h_mid, one_mul]
            have hsc_ne : c₀ * c * t⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hc₀ hc) (inv_ne_zero ht0)
            have heq_sc : c₁ * c * t = ((c₁ * c * t) * (c₀ * c * t⁻¹)⁻¹) * (c₀ * c * t⁻¹) := by
              field_simp [hsc_ne]
            have hratio : sVecAt inp' (HypSplitData.ksnTransvAct inp' w p) =
                ((c₁ * c * t) * (c₀ * c * t⁻¹)⁻¹) •
                  sVecAt inp' (HypSplitData.ksnTransvAct inp' w₀ p) := by
              rw [h1', h0', smul_smul, ← heq_sc]
            exact sVecAt_prop_inj hv' hF'
              (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁ hc) ht0) (inv_ne_zero hsc_ne)) hratio
          exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp_act⟩, hp_eq⟩,
            c, hc, hpc⟩
        have ht1_eq : t₁ ^ 2 + r * t₁ + 1 = 0 := by
          dsimp only [t₁]
          calc (r * s₀) ^ 2 + r * (r * s₀) + 1 = r ^ 2 * (s₀ ^ 2 + s₀) + 1 := by ring
            _ = r ^ 2 * r⁻¹ ^ 2 + 1 := by rw [hs₀]
            _ = 1 + 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow]
            _ = 0 := CharTwo.add_self_eq_zero 1
        have ht2_eq : t₂ ^ 2 + r * t₂ + 1 = 0 := by
          have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
            rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
          dsimp only [t₂]
          calc (r * (s₀ + 1)) ^ 2 + r * (r * (s₀ + 1)) + 1
              = r ^ 2 * (s₀ ^ 2 + s₀) + r ^ 2 * ((2 : F2qCarrier inp'.ops) * s₀ + (2 : F2qCarrier inp'.ops)) + 1 := by ring
            _ = r ^ 2 * r⁻¹ ^ 2 + 1 := by simp [hs₀, h2]
            _ = 1 + 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow]
            _ = 0 := CharTwo.add_self_eq_zero 1
        obtain ⟨p₁, hp₁_hit, c₁, hc₁, hp₁_vec⟩ := hquad_mk t₁ ht1_eq
        obtain ⟨p₂, hp₂_hit, c₂, hc₂, hp₂_vec⟩ := hquad_mk t₂ ht2_eq
        have hp12 : p₁ ≠ p₂ := fun heq => ht12 (by
          have hvec : c₁ • (v + t₁ • u₀) = c₂ • (v + t₂ • u₀) := by rw [← hp₁_vec, ← hp₂_vec, heq]
          have hBu := congrArg (qs'.B u₀) hvec
          rw [qs'.B_smul_right, qs'.B_smul_right, qs'.B_add_right, qs'.B_add_right,
            qs'.B_smul_right, qs'.B_smul_right, qs'.B_self, mul_zero, mul_zero,
            add_zero] at hBu
          change c₁ * r = c₂ * r at hBu
          have hc12 : c₁ = c₂ := mul_right_cancel₀ hr0 hBu
          rw [hc12] at hvec
          have hdiff : v + t₁ • u₀ = v + t₂ • u₀ :=
            funext fun k => mul_left_cancel₀ hc₂ (congrFun hvec k)
          have hBv := congrArg (qs'.B v) hdiff
          rw [qs'.B_add_right, qs'.B_add_right, qs'.B_self, zero_add, zero_add,
            qs'.B_smul_right, qs'.B_smul_right, qs'.B_symm v u₀] at hBv
          exact mul_right_cancel₀ hr0 hBv)
        have hP_eq : P_hit = {p₁, p₂} := by
          ext p
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hp
            obtain ⟨t, ht, c, hc, hpc⟩ := hP_sub p hp
            have hfac : (t + t₁) * (t + t₂) = 0 := by
              have h2 : (2 : F2qCarrier inp'.ops) = 0 := by
                rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
              have ht1t2_sum : t₁ + t₂ = r := by
                dsimp only [t₁, t₂]
                calc r * s₀ + r * (s₀ + 1) = (r * s₀ + r * s₀) + r := by ring
                  _ = r := by rw [CharTwo.add_self_eq_zero, zero_add]
              have ht1t2_prod : t₁ * t₂ = 1 := by
                dsimp only [t₁, t₂]
                calc (r * s₀) * (r * (s₀ + 1)) = r ^ 2 * (s₀ ^ 2 + s₀) := by ring
                  _ = r ^ 2 * r⁻¹ ^ 2 := by rw [hs₀]
                  _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow]
              calc (t + t₁) * (t + t₂)
                  = t ^ 2 + (t₁ + t₂) * t + t₁ * t₂ := by ring
                _ = t ^ 2 + r * t + 1 := by rw [ht1t2_sum, ht1t2_prod]
                _ = 0 := ht
            rcases mul_eq_zero.1 hfac with h | h
            · left
              have ht_eq : t = t₁ := by
                have := congrArg (· + t₁) h
                rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
              rw [ht_eq] at hpc
              have hratio : sVecAt inp' p = (c * c₁⁻¹) • sVecAt inp' p₁ := by
                rw [hpc, hp₁_vec, smul_smul, mul_assoc, inv_mul_cancel₀ hc₁, mul_one]
              exact sVecAt_prop_inj hv' hF' (mul_ne_zero hc (inv_ne_zero hc₁)) hratio
            · right
              have ht_eq : t = t₂ := by
                have := congrArg (· + t₂) h
                rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
              rw [ht_eq] at hpc
              have hratio : sVecAt inp' p = (c * c₂⁻¹) • sVecAt inp' p₂ := by
                rw [hpc, hp₂_vec, smul_smul, mul_assoc, inv_mul_cancel₀ hc₂, mul_one]
              exact sVecAt_prop_inj hv' hF' (mul_ne_zero hc (inv_ne_zero hc₂)) hratio
          · rintro (rfl | rfl)
            · exact hp₁_hit
            · exact hp₂_hit
        rw [hP_eq, Finset.card_pair hp12]
        have hsum_r : (∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp'.ops =>
              k ≠ 0 ∧ asTrace (F2qCarrier inp'.ops) k⁻¹ = 0),
            if qs'.B u₀ (n1VecAt inp' w) = k then (1 : ℂ) else 0) = 1 := by
          change (∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp'.ops =>
              k ≠ 0 ∧ asTrace (F2qCarrier inp'.ops) k⁻¹ = 0),
            if r = k then (1 : ℂ) else 0) = 1
          have hmem : r ∈ Finset.univ.filter (fun k : F2qCarrier inp'.ops =>
              k ≠ 0 ∧ asTrace (F2qCarrier inp'.ops) k⁻¹ = 0) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hr0, htr⟩
          have heq_ite : (fun a : F2qCarrier inp'.ops => if r = a then (1 : ℂ) else 0) =
              fun a => if a = r then 1 else 0 := by ext a; simp [eq_comm]
          rw [heq_ite, Finset.sum_ite_eq', ite_eq_left_iff.2 fun h => absurd hmem h]
        rw [hsum_r]; ring
      · have hP0 : P_hit = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro p hp
          obtain ⟨t, ht, _⟩ := hP_sub p hp
          apply htr
          rw [← asTrace_sq]
          refine (asTrace_eq_zero_iff (r⁻¹ ^ 2)).2 ⟨t / r, ?_⟩
          apply mul_right_cancel₀ (pow_ne_zero 2 hr0)
          calc ((t / r) ^ 2 + t / r) * r ^ 2 = t ^ 2 + r * t := by field_simp [hr0]
            _ = (t ^ 2 + r * t) + ((1 : F2qCarrier inp'.ops) + 1) := by
                rw [CharTwo.add_self_eq_zero, add_zero]
            _ = (t ^ 2 + r * t + 1) + 1 := by ring
            _ = 1 := by rw [ht, zero_add]
            _ = r⁻¹ ^ 2 * r ^ 2 := by rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow]
        rw [hP0, Finset.card_empty, Nat.cast_zero]
        have hzero : (∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp'.ops =>
              k ≠ 0 ∧ asTrace (F2qCarrier inp'.ops) k⁻¹ = 0),
            if qs'.B u₀ (n1VecAt inp' w) = k then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hktr := (Finset.mem_filter.1 hk).2.2
          change (if r = k then (1 : ℂ) else 0) = 0
          rw [ite_eq_right_iff]
          intro h; subst h; exact absurd hktr htr
        rw [hzero, mul_zero]

/-- On `O⁻_4(q)`, `{uVec' inp' α p s' | p, s' ∈ S'}` spans the full `(q² + 1)`-dimensional
range of `E_{θ'}`. -/
theorem uVec'_span_eq_top (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0) :
    Submodule.span ℂ {v | ∃ p s' : Fin inp'.sReps.length, v = uVec' inp' α p s'} =
      LinearMap.range (eThetaCMat inp' α).toLin' := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro v ⟨p, s', rfl⟩
    exact uVec'_mem_range α p s'
  · rintro _ ⟨x, rfl⟩
    have hx : x = ∑ w₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length, x w₀ • Pi.single w₀ (1 : ℂ) := by
      ext w; simp [Finset.sum_apply, Pi.single_apply]
    change eThetaCMat inp' α *ᵥ x ∈ _
    rw [hx, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun w₀ _ => ?_
    rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨hpos, heq⟩ := o4m_sum_vFiber_eq hv' hF' hm2 hε w₀
    have hmv := congrArg (eThetaCMat inp' α *ᵥ ·) heq
    rw [Matrix.mulVec_sum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_sum] at hmv
    have hfk0 : (∑ k ∈ Finset.univ.filter (fun k : F2qCarrier inp'.ops =>
          k ≠ 0 ∧ asTrace (F2qCarrier inp'.ops) k⁻¹ = 0),
        eThetaCMat inp' α *ᵥ
          (fun w => if (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
            (n1VecAt inp' w₀) (n1VecAt inp' w) = k then (1 : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun k hk =>
        eThetaCMat_F_k_eq_zero' hv' hF' hm2 hε hp₀ hα w₀
          (Finset.mem_filter.1 hk).2.1 (Finset.mem_filter.1 hk).2.2
    rw [hfk0, smul_zero, add_zero] at hmv
    have hc0 : (((Finset.univ.filter fun p : Fin inp'.sReps.length =>
        (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
          (n1VecAt inp' w₀) (sVecAt inp' p) ≠ 0).card : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    have hsing : eThetaCMat inp' α *ᵥ Pi.single w₀ (1 : ℂ) =
        (((Finset.univ.filter fun p : Fin inp'.sReps.length =>
            (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
              (n1VecAt inp' w₀) (sVecAt inp' p) ≠ 0).card : ℕ) : ℂ)⁻¹ •
          ∑ p ∈ Finset.univ.filter (fun p : Fin inp'.sReps.length =>
            (toChar2QuadSpace inp'.ops inp'.qMat hv'.hops hF').B
              (n1VecAt inp' w₀) (sVecAt inp' p) ≠ 0),
            uVec' inp' α p (HypSplitData.ksnTransvAct inp' w₀ p) := by
      change (∑ p ∈ _, uVec' inp' α p (HypSplitData.ksnTransvAct inp' w₀ p)) = _ at hmv
      rw [hmv, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hsing]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.subset_span ?_)
    exact ⟨p, HypSplitData.ksnTransvAct inp' w₀ p, rfl⟩

/-- Existence of three distinct points `(p₀, p₁, p₂)` on `O⁻_4(q)` such that
`uVec' p₁ p₂ ∉ span{uVec' p₀ s' | s'}`. -/
theorem o4m_three_point_exist (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (p₀ : Fin inp'.sReps.length) :
    ∃ p₁ p₂ : Fin inp'.sReps.length, p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      uVec' inp' α p₁ p₂ ∉
        Submodule.span ℂ {v | ∃ s' : Fin inp'.sReps.length, v = uVec' inp' α p₀ s'} := by
  let U₀ := Submodule.span ℂ {v | ∃ s' : Fin inp'.sReps.length, v = uVec' inp' α p₀ s'}
  by_contra hnone
  push Not at hnone
  have hle : LinearMap.range (eThetaCMat inp' α).toLin' ≤ U₀ := by
    rw [← uVec'_span_eq_top hv' hF' hm2 hε hp₀ hα, Submodule.span_le]
    rintro v ⟨p₁, p₂, rfl⟩
    by_cases h01 : p₀ = p₁
    · subst h01; exact Submodule.subset_span ⟨p₂, rfl⟩
    by_cases h02 : p₀ = p₂
    · subst h02; rw [uVec'_symm hv' hF']; exact Submodule.subset_span ⟨p₁, rfl⟩
    by_cases h12 : p₁ = p₂
    · subst h12; rw [uVec'_self_eq_zero hv' hF' hm2 hε hp₀ hα p₁]; exact U₀.zero_mem
    exact hnone p₁ p₂ h01 h02 h12
  have hs := o4m_sCard_eq hv' hm2 hε
  have hq2 : 2 ≤ inp'.q := hv'.hq_ge2
  have hs1 : 1 < inp'.sReps.length := by rw [hs]; nlinarith
  have hex_ne : ∃ p₁ : Fin inp'.sReps.length, p₁ ≠ p₀ := by
    by_cases h0 : p₀.1 = 0
    · exact ⟨⟨1, hs1⟩, fun h => by have := congrArg Fin.val h; rw [h0] at this; exact absurd this Nat.one_ne_zero⟩
    · exact ⟨⟨0, Nat.zero_lt_of_lt hs1⟩, fun h => h0 (congrArg Fin.val h).symm⟩
  obtain ⟨p₁, hp10⟩ := hex_ne
  let I := {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁}
  have hU₀_le : U₀ ≤ Submodule.span ℂ (Set.range fun i : I => uVec' inp' α p₀ i.1) := by
    rw [Submodule.span_le]
    rintro v ⟨s', rfl⟩
    by_cases hs0 : s' = p₀
    · rw [hs0, uVec'_self_eq_zero hv' hF' hm2 hε hp₀ hα p₀]; exact Submodule.zero_mem _
    by_cases hs1' : s' = p₁
    · subst hs1'
      have hsum := uVec'_sum_eq_zero hv' hF' hp₀ hα p₀
      have hsplit : (∑ s : Fin inp'.sReps.length, uVec' inp' α p₀ s) =
          uVec' inp' α p₀ s' + ∑ i : I, uVec' inp' α p₀ i.1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀),
          uVec'_self_eq_zero hv' hF' hm2 hε hp₀ hα p₀, zero_add,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hp10, Finset.mem_univ _⟩)]
        congr 1
        refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1,
            (Finset.mem_erase.1 hx).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, Finset.mem_erase.2 ⟨i.2.2, Finset.mem_erase.2 ⟨i.2.1, Finset.mem_univ _⟩⟩,
            rfl⟩)
          (fun _ _ => rfl)
      rw [hsplit] at hsum
      have heq : uVec' inp' α p₀ s' = - ∑ i : I, uVec' inp' α p₀ i.1 := eq_neg_of_add_eq_zero_left hsum
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨⟨s', hs0, hs1'⟩, rfl⟩
  have hdim_le : Module.finrank ℂ (LinearMap.range (eThetaCMat inp' α).toLin') ≤ Fintype.card I := by
    calc Module.finrank ℂ (LinearMap.range (eThetaCMat inp' α).toLin')
        ≤ Module.finrank ℂ U₀ := Submodule.finrank_mono hle
      _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : I => uVec' inp' α p₀ i.1)) :=
          Submodule.finrank_mono hU₀_le
      _ ≤ Fintype.card I :=
          (finrank_span_le_card _).trans (by
            rw [Set.toFinset_range]
            exact Finset.card_image_le.trans (by simp))
  have hcardI : Fintype.card I = inp'.q ^ 2 - 1 := by
    have heqv : I ≃ {s' ∈ (Finset.univ.erase p₀).erase p₁ | True} :=
      { toFun := fun i => ⟨i.1, Finset.mem_filter.2
          ⟨Finset.mem_erase.2 ⟨i.2.2, Finset.mem_erase.2 ⟨i.2.1, Finset.mem_univ _⟩⟩, trivial⟩⟩
        invFun := fun s' => ⟨s'.1,
          Finset.ne_of_mem_erase (Finset.mem_erase.1 (Finset.mem_filter.1 s'.2).1).2,
          Finset.ne_of_mem_erase (Finset.mem_filter.1 s'.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_coe]
    simp only [Finset.filter_true]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hp10, Finset.mem_univ p₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin, hs]
    omega
  rw [o4m_eTheta_range_finrank hv' hF' hm2 hε hp₀ hα, hcardI] at hdim_le
  omega

end O4mBump

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
