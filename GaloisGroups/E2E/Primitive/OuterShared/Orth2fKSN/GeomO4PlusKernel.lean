/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO4Plus

/-!
# Concrete `O⁺_4(2^f)` Base Non-Vanishing (`m₀ = 2, ε = 1`) for `mProjKSNMatrix`

Part 2 of `O⁺_4(2^f)` base non-vanishing: Fourier/Gram analysis of `o4pPhi0`, kernel
identification `o4p_ker_Mproj_1SOut`, and `o4p_mProjKSNMatrix_nonvanishing_of`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section O4pPhi0Gram

lemma o4p_add_eq_zero_iff {F : Type*} [Field F] [CharP F 2] {x y : F} :
    x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

private lemma o4p_cQ0_mulVec_chiV'_step {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (a u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (cQ0Mat d *ᵥ chiV' d a) u =
      (∑ v : {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0},
        chiV' d a v.1) * chiV' d a u := by
  simp only [Matrix.mulVec, dotProduct, cQ0Mat]
  rw [Fintype.sum_equiv (Equiv.addLeft u)
    (fun v => (if d.qs'.Q (u + v) = 0 then (1 : ℂ) else 0) * chiV' d a v)
    (fun w => (if d.qs'.Q w = 0 then (1 : ℂ) else 0) * chiV' d a (u + w))
    (fun v => by
      have hinv : u + (u + v) = v := by
        funext k; dsimp; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [show (Equiv.addLeft u) v = u + v from rfl, hinv])]
  have hterm : ∀ x, (if d.qs'.Q x = 0 then (1 : ℂ) else 0) * chiV' d a (u + x) =
      (if d.qs'.Q x = 0 then chiV' d a x else 0) * chiV' d a u := fun x => by
    by_cases h : d.qs'.Q x = 0 <;> simp [h, chiV'_add_right, mul_comm]
  have hsum_q : (∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        if d.qs'.Q x = 0 then chiV' d a x else 0) =
      ∑ v : {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0}, chiV' d a v.1 := by
    rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter fun v => d.qs'.Q v = 0)]
    exact (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp)
      (fun w : {w // d.qs'.Q w = 0} => chiV' d a w.1)
      (fun w : ↥(Finset.univ.filter fun v => d.qs'.Q v = 0) => chiV' d a w.1)
      fun _ => rfl).symm
  simp_rw [hterm, ← Finset.sum_mul, hsum_q]

lemma o4p_chiV'_sum_eq_zero {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (ha : a ≠ 0) :
    ∑ v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, chiV' d a v = 0 := by
  have hnot0 : ¬ ∀ v, d.qs'.B a v = 0 := fun h => ha (o4p_qs'_B_nondeg hv hF d a h)
  push Not at hnot0
  obtain ⟨v₀, hv₀⟩ := hnot0
  obtain ⟨c, hc⟩ := asTrace_surjective (F := F2qCarrier inp.ops) 1
  have hc_ne : asTrace (F2qCarrier inp.ops) c ≠ 0 := by rw [hc]; exact one_ne_zero
  let u₀ := (d.qs'.B a v₀)⁻¹ • v₀
  have hBv₀ : d.qs'.B a u₀ = 1 := by rw [d.qs'.B_smul_right, inv_mul_cancel₀ hv₀]
  have hshift : (∑ v, chiV' d a v) = -∑ v, chiV' d a v := by
    conv_lhs => rw [← Fintype.sum_equiv (Equiv.addLeft (c • u₀))
      (fun v => chiV' d a (c • u₀ + v)) (fun w => chiV' d a w) fun _ => rfl]
    have hBcu : chiV' d a (c • u₀) = -1 := by
      simp [chiV', d.qs'.B_smul_right, hBv₀, charTwoSign, hc_ne]
    simp_rw [add_comm (c • u₀) _, chiV'_add_right, hBcu, mul_neg_one, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ v, chiV' d a v = 0 := by linear_combination hshift
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

lemma o4p_chiV'_orthog {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (a b : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    chiV' d a ⬝ᵥ chiV' d b = if a = b then ((inp.q : ℂ) ^ (2 * (inp.m₀ - 1))) else 0 := by
  have hadd : ∀ v, chiV' d a v * chiV' d b v = chiV' d (a + b) v := by
    intro v; simp [chiV', d.qs'.B_add_left, map_add, charTwoSign_add]
  simp only [dotProduct, hadd]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, show a + a = 0 from by funext k; dsimp; exact CharTwo.add_self_eq_zero _]
    simp_rw [chiV'_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, f2qCarrier_card, nsmul_eq_mul, mul_one, Nat.cast_pow]
  · rw [if_neg hab]
    have hne : a + b ≠ 0 := fun hz => hab (by
      funext k; have := congrFun hz k
      have hk := congrArg (· + b k) this
      dsimp at hk
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hk; exact hk)
    exact o4p_chiV'_sum_eq_zero hv hF d hne

lemma o4p_chiV'_linIndep {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF) :
    LinearIndependent ℂ (chiV' d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hdot : (∑ b, g b • chiV' d b) ⬝ᵥ chiV' d a = 0 := by rw [hg, zero_dotProduct]
  rw [sum_dotProduct] at hdot
  simp_rw [smul_dotProduct, smul_eq_mul, o4p_chiV'_orthog hv hF d _ a] at hdot
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg hb, mul_zero]) (fun ha => absurd (Finset.mem_univ a) ha),
    if_pos rfl] at hdot
  have hq : ((inp.q : ℂ) ^ (2 * (inp.m₀ - 1))) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega))
  exact (mul_eq_zero.1 hdot).resolve_right hq

lemma o4p_fourier_eq_zero_of_all {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    (g : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ)
    (hall : ∀ a, chiV' d a ⬝ᵥ g = 0) : g = 0 := by
  ext v
  have hsum : (∑ a, (chiV' d a ⬝ᵥ g) • chiV' d a) v = 0 := by
    simp [hall]
  have hbasis : (∑ a, (chiV' d a ⬝ᵥ g) • chiV' d a) v =
      ((inp.q : ℂ) ^ (2 * (inp.m₀ - 1))) * g v := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    have heq : ∀ w, (∑ a, chiV' d a w * g w * chiV' d a v) =
        g w * ∑ a, chiV' d a w * chiV' d a v := fun w => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [heq]
    have horth : ∀ w, (∑ a, chiV' d a w * chiV' d a v) =
        if w = v then ((inp.q : ℂ) ^ (2 * (inp.m₀ - 1))) else 0 := fun w => by
      have hcomm : ∀ a, chiV' d a w * chiV' d a v = chiV' d w a * chiV' d v a := fun a => by
        simp [chiV', d.qs'.B_symm]
      simp_rw [hcomm]
      exact o4p_chiV'_orthog hv hF d w v
    simp_rw [horth, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ v]
    simp [mul_comm]
  rw [hbasis] at hsum
  have hq : ((inp.q : ℂ) ^ (2 * (inp.m₀ - 1))) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega))
  exact (mul_eq_zero.1 hsum).resolve_left hq

lemma o4p_cQ0Mat_mulVec_chiV' {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d)
    (a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    cQ0Mat d *ᵥ chiV' d a = cQ0Eig d a • chiV' d a := by
  ext u
  rw [o4p_cQ0_mulVec_chiV'_step hv d a u, Pi.smul_apply, smul_eq_mul]
  congr 1
  obtain ⟨⟨a₀, b₀⟩, ha₀⟩ := cd.eV2.symm.surjective a
  have ha_eq : a = a₀ • cd.e₂ + b₀ • cd.f₂ := by rw [← ha₀, cd.heV2_symm]
  let eQ0 : {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0} ≃
      F2qCarrier inp.ops ⊕ {c : F2qCarrier inp.ops // c ≠ 0} :=
    { toFun := fun ⟨v, hvQ⟩ =>
        let p := cd.eV2 v
        have hv_eq : v = p.1 • cd.e₂ + p.2 • cd.f₂ := by
          rw [← cd.heV2_symm, cd.eV2.symm_apply_apply]
        have hmul0 : p.1 * p.2 = 0 := by rw [← cd.heV2_Q, ← hv_eq, hvQ]
        if hp1 : p.1 = 0 then .inl p.2
        else .inr ⟨p.1, hp1⟩
      invFun := fun x => match x with
        | .inl b => ⟨b • cd.f₂, by rw [d.qs'.Q_smul, cd.hf₂_Q, mul_zero]⟩
        | .inr c => ⟨c.1 • cd.e₂, by rw [d.qs'.Q_smul, cd.he₂_Q, mul_zero]⟩
      left_inv := fun ⟨v, hvQ⟩ => by
        apply Subtype.ext; dsimp only
        have hv_eq : v = (cd.eV2 v).1 • cd.e₂ + (cd.eV2 v).2 • cd.f₂ := by
          rw [← cd.heV2_symm, cd.eV2.symm_apply_apply]
        have hmul0 : (cd.eV2 v).1 * (cd.eV2 v).2 = 0 := by rw [← cd.heV2_Q, ← hv_eq, hvQ]
        by_cases hp1 : (cd.eV2 v).1 = 0
        · simp only [hp1, ↓reduceDIte, zero_smul, zero_add] at hv_eq ⊢; exact hv_eq.symm
        · have hp2 : (cd.eV2 v).2 = 0 := (mul_eq_zero.1 hmul0).resolve_left hp1
          simp only [hp1, ↓reduceDIte, hp2, zero_smul, add_zero] at hv_eq ⊢; exact hv_eq.symm
      right_inv := fun x => match x with
        | .inl b => by
          have hp : cd.eV2 (b • cd.f₂) = (0, b) := by
            apply cd.eV2.symm.injective; rw [cd.eV2.symm_apply_apply, cd.heV2_symm, zero_smul, zero_add]
          simp [hp]
        | .inr c => by
          have hp : cd.eV2 (c.1 • cd.e₂) = (c.1, 0) := by
            apply cd.eV2.symm.injective; rw [cd.eV2.symm_apply_apply, cd.heV2_symm, zero_smul, add_zero]
          simp [hp, c.2] }
  rw [← Fintype.sum_equiv eQ0.symm
    (fun x => match x with
      | .inl b => chiV' d a (b • cd.f₂)
      | .inr c => chiV' d a (c.1 • cd.e₂))
    (fun v => chiV' d a v.1)
    fun x => by cases x <;> rfl]
  rw [Fintype.sum_sum_type]
  have hf_sum : (∑ b : F2qCarrier inp.ops, chiV' d a (b • cd.f₂)) =
      if a₀ = 0 then (inp.q : ℂ) else 0 := by
    have hB_f : ∀ b : F2qCarrier inp.ops, d.qs'.B a (b • cd.f₂) = a₀ * b := fun b => by
      rw [ha_eq, d.qs'.B_add_left, d.qs'.B_smul_left, d.qs'.B_smul_left, d.qs'.B_smul_right,
        d.qs'.B_smul_right, d.qs'.B_self, cd.he₂f₂_B]
      ring
    by_cases ha0 : a₀ = 0
    · rw [if_pos ha0]
      simp only [chiV', hB_f, ha0, zero_mul, map_zero, charTwoSign_zero, Int.cast_one,
        Finset.sum_const, Finset.card_univ, f2qCarrier_card, nsmul_eq_mul, mul_one]
    · rw [if_neg ha0]
      let fBij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
        { toFun := fun b => a₀ * b
          invFun := fun y => a₀⁻¹ * y
          left_inv := fun b => by simp [← mul_assoc, inv_mul_cancel₀ ha0]
          right_inv := fun y => by simp [← mul_assoc, mul_inv_cancel₀ ha0] }
      have hsub : ∀ b, chiV' d a (b • cd.f₂) =
          ((charTwoSign (asTrace (F2qCarrier inp.ops)) (a₀ * b) : ℤ) : ℂ) := fun b => by
        simp [chiV', hB_f]
      simp_rw [hsub]
      rw [Fintype.sum_equiv fBij
        (fun b => ((charTwoSign (asTrace (F2qCarrier inp.ops)) (a₀ * b) : ℤ) : ℂ))
        (fun y => ((charTwoSign (asTrace (F2qCarrier inp.ops)) y : ℤ) : ℂ))
        fun _ => rfl]
      exact_mod_cast sum_charTwoSign_eq_zero (asTrace (F2qCarrier inp.ops))
        (asTrace_surjective (F := F2qCarrier inp.ops))
  have he_sum : (∑ c : {c : F2qCarrier inp.ops // c ≠ 0}, chiV' d a (c.1 • cd.e₂)) =
      if b₀ = 0 then (inp.q : ℂ) - 1 else -1 := by
    have hB_e : ∀ c : F2qCarrier inp.ops, d.qs'.B a (c • cd.e₂) = b₀ * c := fun c => by
      rw [ha_eq, d.qs'.B_add_left, d.qs'.B_smul_left, d.qs'.B_smul_left, d.qs'.B_smul_right,
        d.qs'.B_smul_right, d.qs'.B_self, d.qs'.B_symm cd.f₂ cd.e₂, cd.he₂f₂_B]
      ring
    by_cases hb0 : b₀ = 0
    · rw [if_pos hb0]
      simp only [chiV', hB_e, hb0, zero_mul, map_zero, charTwoSign_zero, Int.cast_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl, f2qCarrier_card]
      have hc0 : Fintype.card {x : F2qCarrier inp.ops // x = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
      rw [hc0, nsmul_eq_mul, mul_one, Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
    · rw [if_neg hb0]
      have hfullZ : (∑ c : F2qCarrier inp.ops,
          ((charTwoSign (asTrace (F2qCarrier inp.ops)) (b₀ * c) : ℤ) : ℂ)) = 0 := by
        let fBij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
          { toFun := fun c => b₀ * c
            invFun := fun y => b₀⁻¹ * y
            left_inv := fun c => by simp [← mul_assoc, inv_mul_cancel₀ hb0]
            right_inv := fun y => by simp [← mul_assoc, mul_inv_cancel₀ hb0] }
        rw [Fintype.sum_equiv fBij
          (fun c => ((charTwoSign (asTrace (F2qCarrier inp.ops)) (b₀ * c) : ℤ) : ℂ))
          (fun y => ((charTwoSign (asTrace (F2qCarrier inp.ops)) y : ℤ) : ℂ))
          fun _ => rfl]
        exact_mod_cast sum_charTwoSign_eq_zero (asTrace (F2qCarrier inp.ops))
          (asTrace_surjective (F := F2qCarrier inp.ops))
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))] at hfullZ
      simp only [mul_zero, map_zero, charTwoSign_zero, Int.cast_one] at hfullZ
      have hsub : (∑ c : {c : F2qCarrier inp.ops // c ≠ 0}, chiV' d a (c.1 • cd.e₂)) =
          ∑ c ∈ Finset.univ.erase (0 : F2qCarrier inp.ops),
            ((charTwoSign (asTrace (F2qCarrier inp.ops)) (b₀ * c) : ℤ) : ℂ) := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F2qCarrier inp.ops))]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _
          fun c => by simp [chiV', hB_e]
      rw [hsub]
      exact eq_neg_of_add_eq_zero_right hfullZ
  rw [hf_sum, he_sum]
  have ha_zero_iff : a = 0 ↔ a₀ = 0 ∧ b₀ = 0 := by
    rw [ha_eq]
    constructor
    · intro h
      have h0 : a₀ • cd.e₂ + b₀ • cd.f₂ = (0 : F2qCarrier inp.ops) • cd.e₂ +
          (0 : F2qCarrier inp.ops) • cd.f₂ := by simp [h]
      rw [← cd.heV2_symm, ← cd.heV2_symm] at h0
      exact Prod.ext_iff.1 (cd.eV2.symm.injective h0)
    · rintro ⟨rfl, rfl⟩; simp
  have haQ_eq : d.qs'.Q a = a₀ * b₀ := by rw [ha_eq, cd.heV2_Q]
  simp only [cQ0Eig, hm2, hε, ha_zero_iff, haQ_eq, mul_eq_zero]
  by_cases ha0 : a₀ = 0 <;> by_cases hb0 : b₀ = 0 <;>
    simp [ha0, hb0, mul_one, mul_zero, pow_zero] <;> ring

lemma o4p_Phi_gram_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    phi0Mat d * eThetaCMat inp α * (phi0Mat d)ᵀ =
      (((inp.q : ℂ) - 1) * (inp.q : ℂ) ^ (inp.m₀ - 1)) • (1 : Matrix _ _ ℂ) -
        ((inp.q : ℂ) * (inp.ε : ℂ)) • cQ0Mat d +
        (inp.ε : ℂ) • Matrix.of (fun _ _ => (1 : ℂ)) := by
  have hQ_zero : d.qs'.Q 0 = 0 := by simpa using d.qs'.Q_smul 0 0
  have hn1B : ∀ b₁ b₂ : {b : F2qCarrier inp.ops // b ≠ 0},
      ∀ u v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
      d.qs.B (n1VecAt inp (d.n1OutVec b₁ u)) (n1VecAt inp (d.n1OutVec b₂ v)) =
        let r := b₂.1⁻¹ * b₁.1
        (r⁻¹ + r) + r * (b₂.1 ^ 2 * d.qs'.Q (u + v)) := fun b₁ b₂ u v => by
    rw [d.n1OutVec_vec, d.n1OutVec_vec, d.hypUnsplit_B, d.qs'.B_smul_left, d.qs'.B_smul_right]
    have hB_uv : d.qs'.B u v = d.qs'.Q u + d.qs'.Q v + d.qs'.Q (u + v) := by
      have hp := d.qs'.polar u v
      calc d.qs'.B u v = d.qs'.B u v + (d.qs'.Q u + d.qs'.Q u) + (d.qs'.Q v + d.qs'.Q v) := by
            simp_rw [CharTwo.add_self_eq_zero, add_zero]
        _ = d.qs'.Q u + d.qs'.Q v + (d.qs'.Q u + d.qs'.Q v + d.qs'.B u v) := by ring
        _ = d.qs'.Q u + d.qs'.Q v + d.qs'.Q (u + v) := by rw [hp]
    rw [hB_uv]
    have h1 : (b₁.1⁻¹ + b₁.1 * d.qs'.Q u) * b₂.1 + (b₂.1⁻¹ + b₂.1 * d.qs'.Q v) * b₁.1 +
        b₁.1 * (b₂.1 * (d.qs'.Q u + d.qs'.Q v + d.qs'.Q (u + v))) =
        (b₂.1 * b₁.1⁻¹ + b₁.1 * b₂.1⁻¹) +
          b₁.1 * b₂.1 * (d.qs'.Q u + d.qs'.Q u + (d.qs'.Q v + d.qs'.Q v) + d.qs'.Q (u + v)) := by
      ring
    rw [h1]
    simp_rw [CharTwo.add_self_eq_zero, zero_add]
    have hr : (b₂.1⁻¹ * b₁.1)⁻¹ = b₁.1⁻¹ * b₂.1 := by rw [mul_inv, inv_inv, mul_comm]
    rw [hr]
    field_simp [b₁.2, b₂.2]
  ext u v
  have hentry_sum : (phi0Mat d * eThetaCMat inp α * (phi0Mat d)ᵀ) u v =
      ∑ b₂ : {b : F2qCarrier inp.ops // b ≠ 0},
        ∑ b₁ : {b : F2qCarrier inp.ops // b ≠ 0},
          eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b₂ v) := by
    rw [Matrix.mul_apply]
    have hinner : ∀ w₂, (phi0Mat d * eThetaCMat inp α) u w₂ =
        ∑ b₁ : {b : F2qCarrier inp.ops // b ≠ 0}, eThetaCMat inp α (d.n1OutVec b₁ u) w₂ := fun w₂ => by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        phi0Mat_mulVec_apply d (fun w₁ => eThetaCMat inp α w₁ w₂) u
    simp_rw [hinner, Matrix.transpose_apply, mul_comm _ (phi0Mat d v _)]
    simpa [Matrix.mulVec, dotProduct] using
      phi0Mat_mulVec_apply d (fun w₂ => ∑ b₁ : {b : F2qCarrier inp.ops // b ≠ 0},
        eThetaCMat inp α (d.n1OutVec b₁ u) w₂) v
  rw [hentry_sum]
  have hnz_card : ((Finset.univ : Finset {b : F2qCarrier inp.ops // b ≠ 0}).card : ℂ) =
      (inp.q : ℂ) - 1 := by
    have h1 : (Finset.univ : Finset {b : F2qCarrier inp.ops // b ≠ 0}).card = inp.q - 1 := by
      have hcomp := Finset.card_filter_add_card_filter_not
        (fun b : F2qCarrier inp.ops => b ≠ 0) (s := Finset.univ)
      have h0 : (Finset.univ.filter fun b : F2qCarrier inp.ops => ¬ b ≠ 0).card = 1 := by
        rw [show (Finset.univ.filter fun b : F2qCarrier inp.ops => ¬ b ≠ 0) = {0} from by ext b; simp]
        simp
      rw [h0, Finset.card_univ, f2qCarrier_card] at hcomp
      rw [Finset.card_univ, Fintype.card_subtype]
      omega
    rw [h1, Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
  have hdiag_b : ∀ b : {b : F2qCarrier inp.ops // b ≠ 0},
      (∑ b₁ : {b₁ : F2qCarrier inp.ops // b₁ ≠ 0},
        eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b v)) =
        ∑ r : {r : F2qCarrier inp.ops // r ≠ 0},
          eThetaCMat inp α (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u) (d.n1OutVec b v) :=
    fun b => by
      let hbij : {r : F2qCarrier inp.ops // r ≠ 0} ≃ {b₁ : F2qCarrier inp.ops // b₁ ≠ 0} :=
        { toFun := fun r => ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩
          invFun := fun b₁ => ⟨b₁.1 * b.1⁻¹, mul_ne_zero b₁.2 (inv_ne_zero b.2)⟩
          left_inv := fun r => Subtype.ext (by simp [mul_assoc, mul_inv_cancel₀ b.2])
          right_inv := fun b₁ => Subtype.ext (by simp [mul_assoc, inv_mul_cancel₀ b.2]) }
      exact (Fintype.sum_equiv hbij _ _ fun _ => rfl).symm
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, cQ0Mat,
    Matrix.of_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, show u + u = 0 from by funext k; dsimp; exact CharTwo.add_self_eq_zero _,
      if_pos hQ_zero, mul_one, mul_one, mul_one]
    have hinner : ∀ b : {b : F2qCarrier inp.ops // b ≠ 0},
        (∑ b₁ : {b₁ : F2qCarrier inp.ops // b₁ ≠ 0},
          eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b u)) =
          (inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ) := fun b => by
      rw [hdiag_b b, ← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}))]
      have h1 : eThetaCMat inp α (d.n1OutVec ⟨1 * b.1, mul_ne_zero one_ne_zero b.2⟩ u)
          (d.n1OutVec b u) = (inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ) := by
        have heq : d.n1OutVec ⟨1 * b.1, mul_ne_zero one_ne_zero b.2⟩ u = d.n1OutVec b u := by
          congr 1; exact Subtype.ext (one_mul _)
        rw [heq, buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_pos rfl]
      have hrest : (∑ r ∈ Finset.univ.erase
            (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}),
          eThetaCMat inp α (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u) (d.n1OutVec b u)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : r.1 ≠ 1 := fun h1' => (Finset.ne_of_mem_erase hr) (Subtype.ext h1')
        have hne : d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u ≠ d.n1OutVec b u := fun h => by
          have hv_eq := congrArg (n1VecAt inp) h
          rw [d.n1OutVec_vec, d.n1OutVec_vec] at hv_eq
          have hrb := (d.hypUnsplit_inj hv_eq).2.1
          dsimp only at hrb
          apply hr1
          calc r.1 = (r.1 * b.1) * b.1⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ b.2, mul_one]
            _ = b.1 * b.1⁻¹ := by rw [hrb]
            _ = 1 := mul_inv_cancel₀ b.2
        rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg hne]
        change eThetaVal inp hv.toValidOrth2fQuad α hF (d.qs.B
          (n1VecAt inp (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u))
          (n1VecAt inp (d.n1OutVec b u))) = 0
        rw [hn1B]; dsimp only
        have hQ0 : d.qs'.Q (u + u) = 0 := by
          rw [show u + u = 0 from by funext k; dsimp; exact CharTwo.add_self_eq_zero _]; exact hQ_zero
        have hr_id : b.1⁻¹ * (r.1 * b.1) = r.1 := by
          rw [mul_comm r.1 b.1, ← mul_assoc, inv_mul_cancel₀ b.2, one_mul]
        rw [hQ0, mul_zero, mul_zero, add_zero, hr_id]
        exact eThetaVal_add_inv_eq_zero hv.toValidOrth2fQuad hF α r.2 hr1
      rw [h1, hrest, add_zero]
    simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, hnz_card]; ring
  · rw [if_neg huv, mul_zero, zero_sub, mul_one]
    have hne_all : ∀ b₁ b₂ : {b : F2qCarrier inp.ops // b ≠ 0},
        d.n1OutVec b₁ u ≠ d.n1OutVec b₂ v := fun b₁ b₂ h => by
      have hv_eq := congrArg (n1VecAt inp) h
      rw [d.n1OutVec_vec, d.n1OutVec_vec] at hv_eq
      obtain ⟨_, hb_eq, hu_eq⟩ := d.hypUnsplit_inj hv_eq
      apply huv
      calc u = b₁.1⁻¹ • (b₁.1 • u) := by rw [smul_smul, inv_mul_cancel₀ b₁.2, one_smul]
        _ = b₂.1⁻¹ • (b₂.1 • v) := by rw [hu_eq, hb_eq]
        _ = v := by rw [smul_smul, inv_mul_cancel₀ b₂.2, one_smul]
    by_cases hQ : d.qs'.Q (u + v) = 0
    · rw [if_pos hQ, mul_one]
      have hinner : ∀ b : {b : F2qCarrier inp.ops // b ≠ 0},
          (∑ b₁ : {b₁ : F2qCarrier inp.ops // b₁ ≠ 0},
            eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b v)) = -(inp.ε : ℂ) := fun b => by
        rw [hdiag_b b, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}))]
        have h1 : eThetaCMat inp α (d.n1OutVec ⟨1 * b.1, mul_ne_zero one_ne_zero b.2⟩ u)
            (d.n1OutVec b v) = -(inp.ε : ℂ) := by
          rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg (hne_all _ _)]
          change eThetaVal inp hv.toValidOrth2fQuad α hF (d.qs.B
            (n1VecAt inp (d.n1OutVec ⟨1 * b.1, mul_ne_zero one_ne_zero b.2⟩ u))
            (n1VecAt inp (d.n1OutVec b v))) = -(inp.ε : ℂ)
          rw [hn1B]; dsimp only
          rw [hQ, mul_zero, mul_zero, add_zero,
            show b.1⁻¹ * (1 * b.1) = (1 : F2qCarrier inp.ops) from by
              rw [one_mul, inv_mul_cancel₀ b.2], inv_one, CharTwo.add_self_eq_zero,
            eThetaVal_zero_eq]
        have hrest : (∑ r ∈ Finset.univ.erase
              (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}),
            eThetaCMat inp α (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u) (d.n1OutVec b v)) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr1 : r.1 ≠ 1 := fun h1' => (Finset.ne_of_mem_erase hr) (Subtype.ext h1')
          rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg (hne_all _ _)]
          change eThetaVal inp hv.toValidOrth2fQuad α hF (d.qs.B
            (n1VecAt inp (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u))
            (n1VecAt inp (d.n1OutVec b v))) = 0
          rw [hn1B]; dsimp only
          rw [hQ, mul_zero, mul_zero, add_zero,
            show b.1⁻¹ * (r.1 * b.1) = r.1 from by
              rw [mul_comm r.1 b.1, ← mul_assoc, inv_mul_cancel₀ b.2, one_mul]]
          exact eThetaVal_add_inv_eq_zero hv.toValidOrth2fQuad hF α r.2 hr1
        rw [h1, hrest, add_zero]
      simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, hnz_card]; ring
    · rw [if_neg hQ, mul_zero]; simp only [neg_zero, zero_add]
      have hswap : (∑ b : {b : F2qCarrier inp.ops // b ≠ 0},
          ∑ b₁ : {b₁ : F2qCarrier inp.ops // b₁ ≠ 0},
            eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b v)) =
          ∑ r : {r : F2qCarrier inp.ops // r ≠ 0},
            ∑ b : {b : F2qCarrier inp.ops // b ≠ 0},
              eThetaVal inp hv.toValidOrth2fQuad α hF
                ((r.1⁻¹ + r.1) + r.1 * (b.1 ^ 2 * d.qs'.Q (u + v))) := by
        simp_rw [hdiag_b]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
        rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα, if_neg (hne_all _ _)]
        change eThetaVal inp hv.toValidOrth2fQuad α hF (d.qs.B
          (n1VecAt inp (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u))
          (n1VecAt inp (d.n1OutVec b v))) = _
        rw [hn1B, show b.1⁻¹ * (r.1 * b.1) = r.1 from by
          rw [mul_comm r.1 b.1, ← mul_assoc, inv_mul_cancel₀ b.2, one_mul]]
      rw [hswap]
      have hinner_r : ∀ r : {r : F2qCarrier inp.ops // r ≠ 0},
          (∑ b : {b : F2qCarrier inp.ops // b ≠ 0},
            eThetaVal inp hv.toValidOrth2fQuad α hF
              ((r.1⁻¹ + r.1) + r.1 * (b.1 ^ 2 * d.qs'.Q (u + v)))) =
            -eThetaVal inp hv.toValidOrth2fQuad α hF (r.1⁻¹ + r.1) := fun r => by
        let fBij : F2qCarrier inp.ops → F2qCarrier inp.ops :=
          fun b => (r.1⁻¹ + r.1) + r.1 * (b ^ 2 * d.qs'.Q (u + v))
        let hbij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
          Equiv.ofBijective fBij
            ⟨fun b₁ b₂ h => by
              have h1 : r.1 * (b₁ ^ 2 * d.qs'.Q (u + v)) = r.1 * (b₂ ^ 2 * d.qs'.Q (u + v)) :=
                add_left_cancel h
              have h2 : b₁ ^ 2 = b₂ ^ 2 := mul_right_cancel₀ hQ (mul_left_cancel₀ r.2 h1)
              exact (sq_bijective_char2 (F := F2qCarrier inp.ops)).1 h2,
             fun y => by
              obtain ⟨b, hb⟩ := (sq_bijective_char2 (F := F2qCarrier inp.ops)).2
                ((r.1⁻¹ * (y + (r.1⁻¹ + r.1))) * (d.qs'.Q (u + v))⁻¹)
              dsimp only at hb
              refine ⟨b, ?_⟩
              dsimp only [fBij]
              rw [hb, mul_assoc, inv_mul_cancel₀ hQ, mul_one, ← mul_assoc, mul_inv_cancel₀ r.2,
                one_mul, add_comm y (r.1⁻¹ + r.1), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
        have hfull : (∑ b : F2qCarrier inp.ops,
            eThetaVal inp hv.toValidOrth2fQuad α hF (fBij b)) = 0 := by
          rw [Fintype.sum_equiv hbij (fun b => eThetaVal inp hv.toValidOrth2fQuad α hF (fBij b))
            (eThetaVal inp hv.toValidOrth2fQuad α hF) fun _ => rfl]
          exact eVal_sum_eq_zero hv.toValidOrth2fQuad hF hp₀ hα
        have hsplit : (∑ b : F2qCarrier inp.ops,
              eThetaVal inp hv.toValidOrth2fQuad α hF (fBij b)) =
            eThetaVal inp hv.toValidOrth2fQuad α hF (r.1⁻¹ + r.1) +
              ∑ b : {b : F2qCarrier inp.ops // b ≠ 0},
                eThetaVal inp hv.toValidOrth2fQuad α hF (fBij b.1) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))]
          congr 1
          · simp [fBij]
          · rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F2qCarrier inp.ops))]
            exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ : F2qCarrier inp.ops => by simp)
              _ _ fun _ => rfl
        rw [hsplit] at hfull
        exact eq_neg_of_add_eq_zero_right hfull
      simp_rw [hinner_r]
      rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}))]
      have h1 : -eThetaVal inp hv.toValidOrth2fQuad α hF
          (((⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}).1)⁻¹ + 1) = (inp.ε : ℂ) := by
        simp only [inv_one, CharTwo.add_self_eq_zero, eThetaVal_zero_eq, neg_neg]
      have hrest : (∑ r ∈ Finset.univ.erase
            (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}),
          -eThetaVal inp hv.toValidOrth2fQuad α hF (r.1⁻¹ + r.1)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : r.1 ≠ 1 := fun h => (Finset.ne_of_mem_erase hr) (Subtype.ext h)
        rw [eThetaVal_add_inv_eq_zero hv.toValidOrth2fQuad hF α r.2 hr1, neg_zero]
      rw [h1, hrest, add_zero]

lemma o4p_Phi_gram_mulVec_chiV' {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (phi0Mat d * eThetaCMat inp α * (phi0Mat d)ᵀ) *ᵥ chiV' d a =
      if a = 0 ∨ d.qs'.Q a = 0 then 0 else ((inp.q : ℂ) ^ inp.m₀) • chiV' d a := by
  have hsmul_mv : ∀ (c : ℂ)
      (M : Matrix (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) ℂ)
      (v : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ),
      (c • M) *ᵥ v = c • (M *ᵥ v) := fun c M v => by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [o4p_Phi_gram_eq hv hF d hp₀ hα, Matrix.add_mulVec, Matrix.sub_mulVec,
    hsmul_mv, hsmul_mv, hsmul_mv, Matrix.one_mulVec, o4p_cQ0Mat_mulVec_chiV' hv hF cd a]
  have hJ : Matrix.of (fun _ _ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops => (1 : ℂ)) *ᵥ
      chiV' d a =
      if a = 0 then ((inp.q : ℂ) ^ (2 * inp.m₀ - 2)) • chiV' d a else 0 := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
    by_cases ha0 : a = 0
    · subst ha0
      simp_rw [chiV'_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, f2qCarrier_card, nsmul_eq_mul, mul_one]
      simp [Nat.cast_pow, show 2 * (inp.m₀ - 1) = 2 * inp.m₀ - 2 from by omega, chiV'_zero_left]
    · rw [if_neg ha0, Pi.zero_apply, o4p_chiV'_sum_eq_zero hv hF d ha0]
  rw [hJ]
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_pos rfl, if_pos (Or.inl rfl)]
    simp only [cQ0Eig, ite_true]
    ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    generalize chiV' d 0 u = z
    rw [hm2, hε]; push_cast; ring
  · by_cases haQ : d.qs'.Q a = 0
    · rw [if_neg ha0, smul_zero, add_zero, if_pos (Or.inr haQ)]
      simp only [cQ0Eig, if_neg ha0, if_pos haQ]
      ext u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      generalize chiV' d a u = z
      rw [hm2, hε]; push_cast; ring
    · have hnot : ¬ (a = 0 ∨ d.qs'.Q a = 0) := fun h => h.elim ha0 haQ
      rw [if_neg ha0, smul_zero, add_zero, if_neg hnot]
      simp only [cQ0Eig, if_neg ha0, if_neg haQ]
      ext u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      generalize chiV' d a u = z
      rw [hm2, hε]; push_cast; ring

lemma o4p_phi0_eTheta_range_fourier_vanish {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin')
    {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (ha : a = 0 ∨ d.qs'.Q a = 0) :
    chiV' d a ⬝ᵥ (phi0Mat d *ᵥ y) = 0 := by
  obtain ⟨u, rfl⟩ := hy
  change chiV' d a ⬝ᵥ (phi0Mat d *ᵥ (eThetaCMat inp α *ᵥ u)) = 0
  let x := (phi0Mat d)ᵀ *ᵥ chiV' d a
  let v := eThetaCMat inp α *ᵥ x
  have hx_real : ∀ w, star (x w) = x w := fun w => by
    change (starRingEnd ℂ) (x w) = x w
    dsimp only [x]
    rw [phi0Mat_transpose_mulVec_apply, map_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split_ifs
    · simpa using chiV'_real d a _
    · simp
  have hE_real : ∀ w₁ w₂, star (eThetaCMat inp α w₁ w₂) = eThetaCMat inp α w₁ w₂ := fun w₁ w₂ => by
    rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα]
    split_ifs
    · simp
    · exact eThetaVal_real hv.toValidOrth2fQuad hF hp₀ hα _
  have hv_real : ∀ w, star (v w) = v w := fun w => by
    change (starRingEnd ℂ) (v w) = v w
    dsimp only [v]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun w₂ _ => by
      rw [show (starRingEnd ℂ) (eThetaCMat inp α w w₂) = star (eThetaCMat inp α w w₂) from rfl,
        show (starRingEnd ℂ) (x w₂) = star (x w₂) from rfl, hE_real w w₂, hx_real w₂]
  have hsmul_mv : ∀ (c : ℂ)
      (M : Matrix (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) ℂ)
      (w : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ),
      (c • M) *ᵥ w = c • (M *ᵥ w) := fun c M w => by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hdot_comm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (p : ι → ℂ) (M : Matrix ι κ ℂ) (q : κ → ℂ),
      p ⬝ᵥ (M *ᵥ q) = (Mᵀ *ᵥ p) ⬝ᵥ q := fun p M q => by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hnorm : v ⬝ᵥ v = 0 := by
    have hsymm : (eThetaCMat inp α)ᵀ = eThetaCMat inp α := eThetaCMat_symm hv.toValidOrth2fQuad hp₀ hα
    have hsq := eThetaCMat_sq_eq hv.toValidOrth2fQuad hp₀ hα
    have h1 : v ⬝ᵥ v =
        chiV' d a ⬝ᵥ ((phi0Mat d * (eThetaCMat inp α * eThetaCMat inp α) * (phi0Mat d)ᵀ) *ᵥ
          chiV' d a) := by
      calc v ⬝ᵥ v = (eThetaCMat inp α *ᵥ x) ⬝ᵥ (eThetaCMat inp α *ᵥ x) := rfl
        _ = ((eThetaCMat inp α)ᵀ *ᵥ (eThetaCMat inp α *ᵥ x)) ⬝ᵥ x := hdot_comm _ _ _
        _ = ((eThetaCMat inp α * eThetaCMat inp α) *ᵥ x) ⬝ᵥ x := by rw [hsymm, Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ ((eThetaCMat inp α * eThetaCMat inp α) *ᵥ x) := by simp only [dotProduct, mul_comm]
        _ = chiV' d a ⬝ᵥ (phi0Mat d *ᵥ ((eThetaCMat inp α * eThetaCMat inp α) *ᵥ
              ((phi0Mat d)ᵀ *ᵥ chiV' d a))) :=
          (hdot_comm (chiV' d a) (phi0Mat d)
            ((eThetaCMat inp α * eThetaCMat inp α) *ᵥ ((phi0Mat d)ᵀ *ᵥ chiV' d a))).symm
        _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hsq, Matrix.mul_smul, Matrix.smul_mul, hsmul_mv,
      o4p_Phi_gram_mulVec_chiV' hv hF cd hp₀ hα a, if_pos ha, smul_zero, dotProduct_zero]
  have hv0 : v = 0 := by
    have hre : ∑ w, Complex.normSq (v w) = 0 := by
      have h0 : (v ⬝ᵥ v).re = 0 := by rw [hnorm, Complex.zero_re]
      have hsum : (v ⬝ᵥ v) = ∑ w, ((Complex.normSq (v w) : ℝ) : ℂ) := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Complex.mul_conj, show (starRingEnd ℂ) (v w) = star (v w) from rfl, hv_real w]
      rw [hsum, Complex.re_sum] at h0
      simpa using h0
    ext w
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
      Complex.normSq_nonneg (v w))).1 hre w (Finset.mem_univ w))
  have hsymm : (eThetaCMat inp α)ᵀ = eThetaCMat inp α := eThetaCMat_symm hv.toValidOrth2fQuad hp₀ hα
  calc chiV' d a ⬝ᵥ (phi0Mat d *ᵥ (eThetaCMat inp α *ᵥ u))
      = x ⬝ᵥ (eThetaCMat inp α *ᵥ u) := hdot_comm (chiV' d a) (phi0Mat d) _
    _ = ((eThetaCMat inp α)ᵀ *ᵥ x) ⬝ᵥ u :=
        hdot_comm (M := eThetaCMat inp α) x u
    _ = v ⬝ᵥ u := by rw [hsymm]
    _ = 0 := by rw [hv0, zero_dotProduct]

lemma o4p_phi0_eTheta_inj {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin')
    (hphi : phi0Mat d *ᵥ y = 0) : y = 0 := by
  let R := LinearMap.range (eThetaCMat inp α).toLin'
  let fPhi : R →ₗ[ℂ] ((Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ) :=
    (phi0Mat d).toLin'.domRestrict R
  have hdim_R : Module.finrank ℂ R = (inp.q - 1) ^ 2 := by
    have hsp := buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofEq R _ hsp.2.2.2.symm),
      finrank_span_eq_card hsp.2.2.1, Fintype.card_fin, hsp.1, hm2, hε,
      o4p_orthD0 inp.q (by have := hv.hq_ge2; omega)]
  have hq_ne : ((inp.q : ℂ) ^ inp.m₀) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega))
  let N_ns := {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q a ≠ 0}
  have hN_card : Fintype.card N_ns = (inp.q - 1) ^ 2 := by
    let eN : N_ns ≃ {p : F2qCarrier inp.ops × F2qCarrier inp.ops // p.1 ≠ 0 ∧ p.2 ≠ 0} :=
      { toFun := fun ⟨a, ha⟩ =>
          let p := cd.eV2 a
          have ha_eq : a = p.1 • cd.e₂ + p.2 • cd.f₂ := by rw [← cd.heV2_symm, cd.eV2.symm_apply_apply]
          have hmul : p.1 * p.2 ≠ 0 := by rw [← cd.heV2_Q, ← ha_eq]; exact ha
          ⟨p, left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩
        invFun := fun ⟨p, hp1, hp2⟩ => ⟨p.1 • cd.e₂ + p.2 • cd.f₂, by
          rw [cd.heV2_Q]; exact mul_ne_zero hp1 hp2⟩
        left_inv := fun ⟨a, _⟩ => Subtype.ext (by
          dsimp only; rw [← cd.heV2_symm, cd.eV2.symm_apply_apply])
        right_inv := fun ⟨p, _⟩ => Subtype.ext (by
          dsimp only; rw [← cd.heV2_symm, cd.eV2.apply_symm_apply]) }
    have eProd : {p : F2qCarrier inp.ops × F2qCarrier inp.ops // p.1 ≠ 0 ∧ p.2 ≠ 0} ≃
        {c : F2qCarrier inp.ops // c ≠ 0} × {c : F2qCarrier inp.ops // c ≠ 0} :=
      { toFun := fun ⟨p, h1, h2⟩ => (⟨p.1, h1⟩, ⟨p.2, h2⟩)
        invFun := fun ⟨c₁, c₂⟩ => ⟨(c₁.1, c₂.1), c₁.2, c₂.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hnz_c : Fintype.card {c : F2qCarrier inp.ops // c ≠ 0} = inp.q - 1 := by
      rw [Fintype.card_subtype_compl, f2qCarrier_card]
      have h0 : Fintype.card {c : F2qCarrier inp.ops // c = 0} = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
      rw [h0]
    rw [Fintype.card_congr eN, Fintype.card_congr eProd, Fintype.card_prod, hnz_c, sq]
  let liftChi : N_ns → R := fun a =>
    ⟨eThetaCMat inp α *ᵥ ((phi0Mat d)ᵀ *ᵥ chiV' d a.1), ⟨_, rfl⟩⟩
  have h_img_eq : ∀ a : N_ns, fPhi (liftChi a) = ((inp.q : ℂ) ^ inp.m₀) • chiV' d a.1 := fun a => by
    change phi0Mat d *ᵥ (eThetaCMat inp α *ᵥ ((phi0Mat d)ᵀ *ᵥ chiV' d a.1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      o4p_Phi_gram_mulVec_chiV' hv hF cd hp₀ hα a.1]
    have hnot : ¬ (a.1 = 0 ∨ d.qs'.Q a.1 = 0) := fun h => by
      rcases h with h0 | hQ
      · exact a.2 (by rw [h0]; simpa using d.qs'.Q_smul 0 0)
      · exact a.2 hQ
    rw [if_neg hnot]
  have himg_ind : LinearIndependent ℂ (fun a : N_ns => fPhi (liftChi a)) := by
    have hcomp : (fun a : N_ns => fPhi (liftChi a)) =
        fun a : N_ns => ((inp.q : ℂ) ^ inp.m₀) • chiV' d a.1 := funext h_img_eq
    rw [hcomp, Fintype.linearIndependent_iff]
    intro g hg a
    have hsub := (o4p_chiV'_linIndep hv hF d).comp (fun a : N_ns => a.1) Subtype.val_injective
    have hg' : (∑ i : N_ns, (((inp.q : ℂ) ^ inp.m₀) * g i) • chiV' d i.1) = 0 := by
      convert hg using 2 with i
      have hsc : ((inp.q : ℂ) ^ inp.m₀) * g i = g i * ((inp.q : ℂ) ^ inp.m₀) := mul_comm _ _
      rw [smul_smul, hsc]
    have hmul0 := Fintype.linearIndependent_iff.1 hsub _ hg' a
    exact (mul_eq_zero.1 hmul0).resolve_left hq_ne
  have hle_rank : (inp.q - 1) ^ 2 ≤ Module.finrank ℂ (LinearMap.range fPhi) := by
    have hspan_le : Submodule.span ℂ (Set.range fun a : N_ns => fPhi (liftChi a)) ≤
        LinearMap.range fPhi := Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact ⟨liftChi a, rfl⟩)
    calc (inp.q - 1) ^ 2 = Fintype.card N_ns := hN_card.symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range fun a : N_ns => fPhi (liftChi a))) :=
          (finrank_span_eq_card himg_ind).symm
      _ ≤ Module.finrank ℂ (LinearMap.range fPhi) := Submodule.finrank_mono hspan_le
  have hker0 : LinearMap.ker fPhi = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker fPhi
    rw [hdim_R] at hrn
    have hkf : Module.finrank ℂ (LinearMap.ker fPhi) = 0 := by omega
    exact Submodule.finrank_eq_zero.1 hkf
  have hy_ker : (⟨y, hy⟩ : R) ∈ LinearMap.ker fPhi := by
    rw [LinearMap.mem_ker]; exact hphi
  rw [hker0, Submodule.mem_bot] at hy_ker
  exact congrArg Subtype.val hy_ker

end O4pPhi0Gram

section O4pKernelHelpers

lemma o4p_M0_col_mem_ker_PS {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {hm2 : inp.m₀ = 2} {hε : inp.ε = 1}
    {d : HypSplitData inp hv.toValidOrth2fQuad hF}
    (cd : O4pCoordData inp hv hF hm2 hε d)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    (fun s => if d.qs.B (sVecAt inp s) (n1VecAt inp w) = 0 then (1 : ℂ) else 0) ∈
      LinearMap.ker (o4pPSMat inp).toLin' := by
  let col : Fin inp.sReps.length → ℂ :=
    fun s => if d.qs.B (sVecAt inp s) (n1VecAt inp w) = 0 then 1 else 0
  have hwQ : d.qs.Q (n1VecAt inp w) = 1 := (n1Equiv hv.toValidOrth2fQuad hF w).2
  let pw := d.hypSplit (n1VecAt inp w)
  have hpw_vec : n1VecAt inp w = d.hypUnsplit (pw.1, pw.2.1, pw.2.2) :=
    (d.hypSplit.symm_apply_apply _).symm
  have hpw_Q : pw.1 * pw.2.1 + d.qs'.Q pw.2.2 = 1 := by
    rw [← d.hypUnsplit_Q, ← hpw_vec, hwQ]
  obtain ⟨⟨wa, wb⟩, hwa⟩ := cd.eV2.symm.surjective pw.2.2
  have hpw2_eq : pw.2.2 = wa • cd.e₂ + wb • cd.f₂ := by rw [← hwa, cd.heV2_symm]
  have hB_e1 : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (n1VecAt inp w) = pw.2.1 := by
    rw [hpw_vec, d.hypUnsplit_B_e₁]
  have hB_cone : ∀ c i, ∃ lam : F2qCarrier inp.ops, lam ≠ 0 ∧
      d.qs.B (sVecAt inp (cd.conePt c i)) (n1VecAt inp w) =
        lam * (c * pw.2.1 + if i = 0 then wb else wa) := fun c i => by
    rcases cd.hconePt_prop c i with ⟨lam, hlam, hvec⟩
    refine ⟨lam, hlam, ?_⟩
    rw [hvec, hpw_vec, d.qs.B_smul_left, d.hypUnsplit_B]
    congr 1; fin_cases i
    · have := cd.heV2_B 1 0 wa wb
      simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul] at this
      simp only [Fin.zero_eta, ↓reduceIte, hpw2_eq, this]; ring
    · have := cd.heV2_B 0 1 wa wb
      simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul] at this
      simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, hpw2_eq, this]; ring
  have hB_out : ∀ a b, ∃ μ : F2qCarrier inp.ops, μ ≠ 0 ∧
      d.qs.B (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) (n1VecAt inp w) =
        μ * (pw.1 + pw.2.1 * (a * b) + (a * wb + b * wa)) := fun a b => by
    rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hvo⟩
    refine ⟨μ, hμ, ?_⟩
    rw [hvo, hpw_vec, d.qs.B_smul_left, d.hypUnsplit_B, cd.heV2_Q, hpw2_eq, cd.heV2_B]
    ring
  refine o4p_mem_ker_PS_of_adj hv hm2 hε (κ := 2) ?_
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  change (adjSMat inp *ᵥ col) s = (-2 : ℂ) * col s + 2
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv cd.sEquiv4.symm _ _ fun _ => rfl,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, cd.hsEquiv4_e1]
  simp_rw [cd.hsEquiv4_cone, cd.hsEquiv4_out]
  by_cases hb0 : pw.2.1 = 0
  · have hQ_w : wa * wb = 1 := by
      rw [hb0, mul_zero, zero_add, hpw2_eq, cd.heV2_Q] at hpw_Q; exact hpw_Q
    have hwa_ne : wa ≠ 0 := left_ne_zero_of_mul (by rw [hQ_w]; exact one_ne_zero)
    have hwb_ne : wb ≠ 0 := right_ne_zero_of_mul (by rw [hQ_w]; exact one_ne_zero)
    have hcol_e1 : col ⟨d.ie, d.hie⟩ = 1 := by simp [col, hB_e1, hb0]
    have hcol_cone : ∀ c i, col (cd.conePt c i) = 0 := fun c i => by
      obtain ⟨lam, hlam, hB⟩ := hB_cone c i
      simp only [col, hB, hb0, mul_zero, zero_add, mul_eq_zero, hlam, false_or]
      fin_cases i
      · simp [hwb_ne]
      · simp [hwa_ne]
    have hcol_out : ∀ a b, col (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
        if a * wb + b * wa = pw.1 then 1 else 0 := fun a b => by
      obtain ⟨μ, hμ, hB⟩ := hB_out a b
      simp only [col, hB, hb0, zero_mul, add_zero, mul_eq_zero, hμ, false_or]
      have hiff : pw.1 + (a * wb + b * wa) = 0 ↔ a * wb + b * wa = pw.1 := by
        rw [add_comm, o4p_add_eq_zero_iff]
      split_ifs with h1 h2 h2 <;> simp_all
    simp_rw [hcol_e1, hcol_cone, hcol_out, mul_zero, Finset.sum_const_zero]
    simp_rw [Fintype.sum_prod_type]
    obtain ⟨p, hp⟩ := cd.sEquiv4.symm.surjective s
    rw [← hp]
    rcases p with ⟨⟩ | ⟨⟨c₀, i₀⟩ | ⟨a₀, b₀⟩⟩
    · rw [cd.hsEquiv4_e1, hcol_e1]
      have hdiag : adjSMat inp ⟨d.ie, d.hie⟩ ⟨d.ie, d.hie⟩ = 0 := by
        rw [o4p_adj_iff hv hF d]; simp
      have h1 : ∀ (a b : F2qCarrier inp.ops),
          adjSMat inp ⟨d.ie, d.hie⟩ (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = 0 :=
        fun a b => by
          rw [o4p_adj_iff hv hF d]
          rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hvo⟩
          have hB : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩)
              (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) ≠ 0 := by
            rw [hvo, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one]; exact hμ
          exact if_neg fun h => hB h.2
      simp [hdiag, h1]
    · rw [cd.hsEquiv4_cone, hcol_cone]
      have he1 : adjSMat inp (cd.conePt c₀ i₀) ⟨d.ie, d.hie⟩ = 1 := by
        rw [o4p_adj_iff hv hF d]
        rcases cd.hconePt_prop c₀ i₀ with ⟨lam, _, hvec⟩
        have hB : d.qs.B (sVecAt inp (cd.conePt c₀ i₀)) (sVecAt inp ⟨d.ie, d.hie⟩) = 0 := by
          rw [d.qs.B_symm, hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
        have hne : cd.conePt c₀ i₀ ≠ ⟨d.ie, d.hie⟩ := fun h => by
          rw [← cd.hsEquiv4_cone c₀ i₀, ← cd.hsEquiv4_e1] at h
          have := cd.sEquiv4.symm.injective h; simp at this
        exact if_pos ⟨hne, hB⟩
      have ho_adj : ∀ a b, adjSMat inp (cd.conePt c₀ i₀) (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
          if (i₀ = 0 ∧ b = c₀) ∨ (i₀ = 1 ∧ a = c₀) then 1 else 0 := fun a b => by
        rw [o4p_adj_iff hv hF d]
        rcases cd.hconePt_prop c₀ i₀ with ⟨lam, hlam, hvc⟩
        rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hvo⟩
        have hne : cd.conePt c₀ i₀ ≠ d.sOutPoint (a • cd.e₂ + b • cd.f₂) := fun h =>
          cd.hconePt_not_out c₀ i₀ (h ▸ d.sOutPoint_sOutPred _)
        have hB : d.qs.B (sVecAt inp (cd.conePt c₀ i₀))
            (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) = 0 ↔
            (i₀ = 0 ∧ b = c₀) ∨ (i₀ = 1 ∧ a = c₀) := by
          rw [d.qs.B_symm, hvo, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B,
            mul_eq_zero, mul_eq_zero]
          simp only [hμ, hlam, false_or]
          have h1 : d.qs'.Q (a • cd.e₂ + b • cd.f₂) * 0 + c₀ * 1 +
              d.qs'.B (a • cd.e₂ + b • cd.f₂) (if i₀ = 0 then cd.e₂ else cd.f₂) =
              c₀ + (if i₀ = 0 then b else a) := by
            fin_cases i₀
            · simp only [Fin.zero_eta, ↓reduceIte, one_mul, zero_mul, add_zero]
              have := cd.heV2_B a b 1 0
              simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one] at this
              rw [this]; ring
            · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, add_zero]
              have := cd.heV2_B a b 0 1
              simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, add_zero] at this
              rw [this]; ring
          rw [h1]
          fin_cases i₀ <;> simp [o4p_add_eq_zero_iff, eq_comm]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hB.1 h1.2) h2
        · exact absurd ⟨hne, hB.2 h2⟩ h1
        · rfl
      rw [he1, mul_one]
      simp_rw [ho_adj]
      fin_cases i₀
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, true_and, Fin.reduceEq, false_and, or_false]
        have huniq : (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
            (if y = c₀ then (1 : ℂ) else 0) * if x * wb + y * wa = pw.1 then 1 else 0) = 1 := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hbij : ∃! x : F2qCarrier inp.ops, x * wb + c₀ * wa = pw.1 := by
            refine ⟨(pw.1 + c₀ * wa) * wb⁻¹, ?_, fun x hx => ?_⟩
            · dsimp only; rw [mul_assoc, inv_mul_cancel₀ hwb_ne, mul_one, add_assoc,
                CharTwo.add_self_eq_zero, add_zero]
            · have hsub := congrArg (· + c₀ * wa) hx
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsub
              calc x = x * wb * wb⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hwb_ne, mul_one]
                _ = (pw.1 + c₀ * wa) * wb⁻¹ := by rw [hsub]
          obtain ⟨x₀, hx₀, huniq_x⟩ := hbij
          rw [Finset.sum_eq_single x₀ (fun x _ hx => if_neg fun h => hx (huniq_x x h))
            (fun h => absurd (Finset.mem_univ x₀) h), if_pos hx₀]
        rw [huniq]; ring
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, false_and, true_and, false_or]
        have huniq : (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
            (if x = c₀ then (1 : ℂ) else 0) * if x * wb + y * wa = pw.1 then 1 else 0) = 1 := by
          rw [Finset.sum_comm]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hbij : ∃! y : F2qCarrier inp.ops, c₀ * wb + y * wa = pw.1 := by
            refine ⟨(pw.1 + c₀ * wb) * wa⁻¹, ?_, fun y hy => ?_⟩
            · dsimp only
              calc c₀ * wb + (pw.1 + c₀ * wb) * wa⁻¹ * wa
                  = c₀ * wb + (pw.1 + c₀ * wb) := by rw [mul_assoc, inv_mul_cancel₀ hwa_ne, mul_one]
                _ = pw.1 + (c₀ * wb + c₀ * wb) := by ring
                _ = pw.1 := by rw [CharTwo.add_self_eq_zero, add_zero]
            · have hsub := congrArg (· + c₀ * wb) hy
              rw [add_comm (c₀ * wb) _, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsub
              calc y = y * wa * wa⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hwa_ne, mul_one]
                _ = (pw.1 + c₀ * wb) * wa⁻¹ := by rw [hsub, add_comm]
          obtain ⟨y₀, hy₀, huniq_y⟩ := hbij
          rw [Finset.sum_eq_single y₀ (fun y _ hy => if_neg fun h => hy (huniq_y y h))
            (fun h => absurd (Finset.mem_univ y₀) h), if_pos hy₀]
        rw [huniq]; ring
    · rw [cd.hsEquiv4_out, hcol_out]
      have he1_o : adjSMat inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)) ⟨d.ie, d.hie⟩ = 0 := by
        rw [o4p_adj_iff hv hF d]
        rcases d.sOutPoint_prop (a₀ • cd.e₂ + b₀ • cd.f₂) with ⟨μ, hμ, hvo⟩
        have hB : d.qs.B (sVecAt inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)))
            (sVecAt inp ⟨d.ie, d.hie⟩) ≠ 0 := by
          rw [d.qs.B_symm, hvo, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one]; exact hμ
        exact if_neg fun h => hB h.2
      have ho_o : ∀ a b, adjSMat inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂))
            (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
          if (a ≠ a₀ ∧ b = b₀) ∨ (b ≠ b₀ ∧ a = a₀) then 1 else 0 := fun a b => by
        rw [o4p_adj_iff hv hF d]
        rcases d.sOutPoint_prop (a₀ • cd.e₂ + b₀ • cd.f₂) with ⟨μ₀, hμ₀, hv₀⟩
        rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hv₁⟩
        have hne_iff : d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂) ≠ d.sOutPoint (a • cd.e₂ + b • cd.f₂) ↔
            a ≠ a₀ ∨ b ≠ b₀ := by
          rw [← cd.hsEquiv4_out a₀ b₀, ← cd.hsEquiv4_out a b, ne_eq,
            cd.sEquiv4.symm.injective.eq_iff]
          simp only [Sum.inr.injEq, Prod.mk.injEq, not_and_or, ne_eq, eq_comm]
        have hB_iff : d.qs.B (sVecAt inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)))
            (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) = 0 ↔
            a = a₀ ∨ b = b₀ := by
          rw [hv₀, hv₁, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero,
            mul_eq_zero]
          simp only [hμ₀, hμ, false_or]
          rw [cd.heV2_Q, cd.heV2_Q, cd.heV2_B]
          have heq : a₀ * b₀ * 1 + a * b * 1 + (a₀ * b + b₀ * a) =
              (a + a₀) * (b + b₀) := by ring
          rw [heq, mul_eq_zero, o4p_add_eq_zero_iff, o4p_add_eq_zero_iff]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2
          rcases hB_iff.1 h1.2 with rfl | rfl
          · exact Or.inr ⟨(hne_iff.1 h1.1).resolve_left (not_not.2 rfl), rfl⟩
          · exact Or.inl ⟨(hne_iff.1 h1.1).resolve_right (not_not.2 rfl), rfl⟩
        · exfalso; apply h1
          rcases h2 with ⟨ha', rfl⟩ | ⟨hb', rfl⟩
          · exact ⟨hne_iff.2 (Or.inl ha'), hB_iff.2 (Or.inr rfl)⟩
          · exact ⟨hne_iff.2 (Or.inr hb'), hB_iff.2 (Or.inl rfl)⟩
        · rfl
      rw [he1_o, zero_mul, zero_add]
      simp_rw [ho_o]
      have ha_sol : ∀ b, ∃! a, a * wb + b * wa = pw.1 := fun b =>
        ⟨(pw.1 + b * wa) * wb⁻¹, by dsimp only; rw [mul_assoc, inv_mul_cancel₀ hwb_ne, mul_one,
          add_assoc, CharTwo.add_self_eq_zero, add_zero], fun a ha => by
            have hsub := congrArg (· + b * wa) ha
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsub
            calc a = a * wb * wb⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hwb_ne, mul_one]
              _ = (pw.1 + b * wa) * wb⁻¹ := by rw [hsub]⟩
      have hb_sol : ∀ a, ∃! b, a * wb + b * wa = pw.1 := fun a =>
        ⟨(pw.1 + a * wb) * wa⁻¹, by
          dsimp only
          calc a * wb + (pw.1 + a * wb) * wa⁻¹ * wa
              = a * wb + (pw.1 + a * wb) := by rw [mul_assoc, inv_mul_cancel₀ hwa_ne, mul_one]
            _ = pw.1 + (a * wb + a * wb) := by ring
            _ = pw.1 := by rw [CharTwo.add_self_eq_zero, add_zero], fun b hb => by
            have hsub := congrArg (· + a * wb) hb
            rw [add_comm (a * wb) _, add_assoc, CharTwo.add_self_eq_zero, add_zero] at hsub
            calc b = b * wa * wa⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hwa_ne, mul_one]
              _ = (pw.1 + a * wb) * wa⁻¹ := by rw [hsub, add_comm]⟩
      by_cases hhit : a₀ * wb + b₀ * wa = pw.1
      · rw [if_pos hhit]
        have hnone : (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
            (if (x ≠ a₀ ∧ y = b₀) ∨ (y ≠ b₀ ∧ x = a₀) then (1 : ℂ) else 0) *
              if x * wb + y * wa = pw.1 then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          split_ifs with h1 h2
          · exfalso
            rcases h1 with ⟨hx, hy⟩ | ⟨hy, hx⟩
            · rw [hy] at h2; exact hx ((ha_sol b₀).unique h2 hhit)
            · rw [hx] at h2; exact hy ((hb_sol a₀).unique h2 hhit)
          · simp
          · simp
          · simp
        rw [hnone]; ring
      · rw [if_neg hhit]
        obtain ⟨a₁, ha₁, ha₁_u⟩ := ha_sol b₀
        obtain ⟨b₁, hb₁, hb₁_u⟩ := hb_sol a₀
        have ha₁_ne : a₁ ≠ a₀ := fun h => hhit (h ▸ ha₁)
        have hb₁_ne : b₁ ≠ b₀ := fun h => hhit (h ▸ hb₁)
        have htwo : (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
            (if (x ≠ a₀ ∧ y = b₀) ∨ (y ≠ b₀ ∧ x = a₀) then (1 : ℂ) else 0) *
              if x * wb + y * wa = pw.1 then 1 else 0) = 2 := by
          have heq : (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
              (if (x ≠ a₀ ∧ y = b₀) ∨ (y ≠ b₀ ∧ x = a₀) then (1 : ℂ) else 0) *
                if x * wb + y * wa = pw.1 then 1 else 0) =
              (∑ x : F2qCarrier inp.ops, if x * wb + b₀ * wa = pw.1 then 1 else 0) +
              (∑ y : F2qCarrier inp.ops, if a₀ * wb + y * wa = pw.1 then 1 else 0) := by
            have hs1 : (∑ x : F2qCarrier inp.ops, if x * wb + b₀ * wa = pw.1 then (1 : ℂ) else 0) =
                (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
                  (if x ≠ a₀ ∧ y = b₀ then (1 : ℂ) else 0) * if x * wb + y * wa = pw.1 then 1 else 0) := by
              rw [Finset.sum_eq_single a₁ (fun x _ hx => if_neg fun h => hx (ha₁_u x h))
                (fun h => absurd (Finset.mem_univ a₁) h), if_pos ha₁]
              rw [Finset.sum_eq_single a₁ (fun x _ hx => Finset.sum_eq_zero fun y _ => by
                split_ifs with h1 h2
                · exact absurd (ha₁_u x (by rcases h1 with ⟨_, hy'⟩; rwa [hy'] at h2)) hx
                · simp
                · simp
                · simp)
                (fun h => absurd (Finset.mem_univ a₁) h)]
              rw [Finset.sum_eq_single b₀ (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ b₀) h)]
              simp [ha₁_ne, ha₁]
            have hs2 : (∑ y : F2qCarrier inp.ops, if a₀ * wb + y * wa = pw.1 then (1 : ℂ) else 0) =
                (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
                  (if y ≠ b₀ ∧ x = a₀ then (1 : ℂ) else 0) * if x * wb + y * wa = pw.1 then 1 else 0) := by
              rw [Finset.sum_eq_single b₁ (fun y _ hy => if_neg fun h => hy (hb₁_u y h))
                (fun h => absurd (Finset.mem_univ b₁) h), if_pos hb₁]
              rw [Finset.sum_eq_single a₀ (fun x _ hx => Finset.sum_eq_zero fun y _ => by
                split_ifs with h1 <;> [exact absurd h1.2 hx; simp; simp; simp])
                (fun h => absurd (Finset.mem_univ a₀) h)]
              rw [Finset.sum_eq_single b₁ (fun y _ hy => by
                split_ifs with h1 h2
                · exact absurd (hb₁_u y (by rcases h1 with ⟨_, hx'⟩; rwa [hx'] at h2)) hy
                · simp
                · simp
                · simp)
                (fun h => absurd (Finset.mem_univ b₁) h)]
              simp [hb₁_ne, hb₁]
            rw [hs1, hs2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hxy : x * wb + y * wa = pw.1
            · by_cases hx0 : x = a₀ <;> by_cases hy0 : y = b₀ <;> simp [hx0, hy0, hxy]
            · simp [hxy]
          rw [heq]
          rw [Finset.sum_eq_single a₁ (fun x _ hx => if_neg fun h => hx (ha₁_u x h))
            (fun h => absurd (Finset.mem_univ a₁) h), if_pos ha₁,
            Finset.sum_eq_single b₁ (fun y _ hy => if_neg fun h => hy (hb₁_u y h))
            (fun h => absurd (Finset.mem_univ b₁) h), if_pos hb₁]
          norm_num
        rw [htwo]; ring
  · have hcol_e1 : col ⟨d.ie, d.hie⟩ = 0 := by simp [col, hB_e1, hb0]
    have hcol_cone : ∀ c i, col (cd.conePt c i) =
        if (i = 0 ∧ c = pw.2.1⁻¹ * wb) ∨ (i = 1 ∧ c = pw.2.1⁻¹ * wa) then 1 else 0 := fun c i => by
      obtain ⟨lam, hlam, hB⟩ := hB_cone c i
      simp only [col, hB, mul_eq_zero, hlam, false_or]
      have hiff : c * pw.2.1 + (if i = 0 then wb else wa) = 0 ↔
          (i = 0 ∧ c = pw.2.1⁻¹ * wb) ∨ (i = 1 ∧ c = pw.2.1⁻¹ * wa) := by
        fin_cases i
        · simp only [↓reduceIte, Fin.zero_eta, Fin.isValue, true_and, Fin.reduceEq, false_and, or_false]
          rw [o4p_add_eq_zero_iff]
          constructor
          · intro h; calc c = (c * pw.2.1) * pw.2.1⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
              _ = wb * pw.2.1⁻¹ := by rw [h]
              _ = pw.2.1⁻¹ * wb := mul_comm _ _
          · intro h; rw [h, mul_comm pw.2.1⁻¹, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
        · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and, true_and, false_or]
          rw [o4p_add_eq_zero_iff]
          constructor
          · intro h; calc c = (c * pw.2.1) * pw.2.1⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
              _ = wa * pw.2.1⁻¹ := by rw [h]
              _ = pw.2.1⁻¹ * wa := mul_comm _ _
          · intro h; rw [h, mul_comm pw.2.1⁻¹, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
      split_ifs with h1 h2 h2 <;> simp_all
    have hcol_out : ∀ a b, col (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
        if (a + pw.2.1⁻¹ * wa) * (b + pw.2.1⁻¹ * wb) = (pw.2.1 ^ 2)⁻¹ then 1 else 0 := fun a b => by
      obtain ⟨μ, hμ, hB⟩ := hB_out a b
      simp only [col, hB, mul_eq_zero, hμ, false_or]
      have hpw_alt : pw.1 = pw.2.1⁻¹ * (1 + wa * wb) := by
        have h1 : pw.1 * pw.2.1 = 1 + wa * wb := by
          have h2 := congrArg (· + wa * wb) (show pw.1 * pw.2.1 + wa * wb = 1 by
            rwa [hpw2_eq, cd.heV2_Q] at hpw_Q)
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h2
          exact h2
        calc pw.1 = pw.1 * pw.2.1 * pw.2.1⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
          _ = (1 + wa * wb) * pw.2.1⁻¹ := by rw [h1]
          _ = pw.2.1⁻¹ * (1 + wa * wb) := mul_comm _ _
      have halg : pw.1 + pw.2.1 * (a * b) + (a * wb + b * wa) =
          pw.2.1 * ((a + pw.2.1⁻¹ * wa) * (b + pw.2.1⁻¹ * wb) + (pw.2.1 ^ 2)⁻¹) := by
        have hbinv : pw.2.1 * pw.2.1⁻¹ = 1 := mul_inv_cancel₀ hb0
        calc pw.1 + pw.2.1 * (a * b) + (a * wb + b * wa)
            = pw.2.1⁻¹ * (1 + wa * wb) + pw.2.1 * (a * b) + (a * wb + b * wa) := by rw [hpw_alt]
          _ = pw.2.1 * (a * b) + (pw.2.1 * pw.2.1⁻¹) * (a * wb + b * wa) +
                (pw.2.1 * pw.2.1⁻¹) * pw.2.1⁻¹ * (wa * wb) + (pw.2.1 * pw.2.1⁻¹) * pw.2.1⁻¹ := by
              rw [hbinv]; ring
          _ = pw.2.1 * ((a + pw.2.1⁻¹ * wa) * (b + pw.2.1⁻¹ * wb) + (pw.2.1 ^ 2)⁻¹) := by
              rw [← inv_pow]; ring
      have hiff : pw.1 + pw.2.1 * (a * b) + (a * wb + b * wa) = 0 ↔
          (a + pw.2.1⁻¹ * wa) * (b + pw.2.1⁻¹ * wb) = (pw.2.1 ^ 2)⁻¹ := by
        rw [halg, mul_eq_zero, or_iff_right hb0, o4p_add_eq_zero_iff]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.1 h1) h2
      · exact absurd (hiff.2 h2) h1
      · rfl
    let u₀ : F2qCarrier inp.ops := pw.2.1⁻¹ * wa
    let v₀ : F2qCarrier inp.ops := pw.2.1⁻¹ * wb
    let r₀ : F2qCarrier inp.ops := (pw.2.1 ^ 2)⁻¹
    have hr₀ : r₀ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hb0)
    simp_rw [hcol_e1, hcol_cone, hcol_out, mul_zero, zero_add]
    simp_rw [Fintype.sum_prod_type]
    obtain ⟨p, hp⟩ := cd.sEquiv4.symm.surjective s
    rw [← hp]
    rcases p with ⟨⟩ | ⟨⟨c₀, i₀⟩ | ⟨a₀, b₀⟩⟩
    · rw [cd.hsEquiv4_e1, hcol_e1]
      have h1_c : ∀ c i, adjSMat inp ⟨d.ie, d.hie⟩ (cd.conePt c i) = 1 := fun c i => by
        rw [o4p_adj_iff hv hF d]
        rcases cd.hconePt_prop c i with ⟨lam, _, hvec⟩
        have hB : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp (cd.conePt c i)) = 0 := by
          rw [hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
        have hne : (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ cd.conePt c i := fun h => by
          rw [← cd.hsEquiv4_e1, ← cd.hsEquiv4_cone c i] at h
          have := cd.sEquiv4.symm.injective h; simp at this
        exact if_pos ⟨hne, hB⟩
      have h1_o : ∀ (a b : F2qCarrier inp.ops),
          adjSMat inp ⟨d.ie, d.hie⟩ (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) = 0 :=
        fun a b => by
          rw [o4p_adj_iff hv hF d]
          rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hvo⟩
          have hB : d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩)
              (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) ≠ 0 := by
            rw [hvo, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one]; exact hμ
          rw [if_neg fun h => hB h.2]
      simp_rw [h1_c, h1_o, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      simp_rw [Fin.sum_univ_two]
      simp only [↓reduceIte, true_and, Fin.reduceEq, false_and, or_false, false_or]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      norm_num
    · rw [cd.hsEquiv4_cone, hcol_cone]
      have hc_c : ∀ c i, adjSMat inp (cd.conePt c₀ i₀) (cd.conePt c i) =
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
          rw [hv₀, hv₁, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero, mul_eq_zero]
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
      have ho_c : ∀ a b, adjSMat inp (cd.conePt c₀ i₀) (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
          if (i₀ = 0 ∧ b = c₀) ∨ (i₀ = 1 ∧ a = c₀) then 1 else 0 := fun a b => by
        rw [o4p_adj_iff hv hF d]
        rcases cd.hconePt_prop c₀ i₀ with ⟨lam, hlam, hvc⟩
        rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hvo⟩
        have hne : cd.conePt c₀ i₀ ≠ d.sOutPoint (a • cd.e₂ + b • cd.f₂) := fun h =>
          cd.hconePt_not_out c₀ i₀ (h ▸ d.sOutPoint_sOutPred _)
        have hB : d.qs.B (sVecAt inp (cd.conePt c₀ i₀))
            (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) = 0 ↔
            (i₀ = 0 ∧ b = c₀) ∨ (i₀ = 1 ∧ a = c₀) := by
          rw [d.qs.B_symm, hvo, hvc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B,
            mul_eq_zero, mul_eq_zero]
          simp only [hμ, hlam, false_or]
          have h1 : d.qs'.Q (a • cd.e₂ + b • cd.f₂) * 0 + c₀ * 1 +
              d.qs'.B (a • cd.e₂ + b • cd.f₂) (if i₀ = 0 then cd.e₂ else cd.f₂) =
              c₀ + (if i₀ = 0 then b else a) := by
            fin_cases i₀
            · simp only [Fin.zero_eta, ↓reduceIte, mul_zero, mul_one, zero_add]
              have hB := cd.heV2_B a b 1 0
              simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one] at hB; rw [hB]; ring
            · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add]
              have hB := cd.heV2_B a b 0 1
              simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, add_zero] at hB
              rw [hB]
          rw [h1]
          fin_cases i₀ <;> simp [o4p_add_eq_zero_iff, eq_comm]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hB.1 h1.2) h2
        · exact absurd ⟨hne, hB.2 h2⟩ h1
        · rfl
      simp_rw [hc_c, ho_c]
      fin_cases i₀
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, true_and, Fin.reduceEq, false_and, or_false]
        have hcone_val : (∑ c : F2qCarrier inp.ops, ∑ i : Fin 2,
            (if c ≠ c₀ ∧ i = 0 then (1 : ℂ) else 0) *
              if (i = 0 ∧ c = v₀) ∨ (i = 1 ∧ c = u₀) then 1 else 0) =
            if c₀ = v₀ then 0 else 1 := by
          simp_rw [Fin.sum_univ_two]
          simp only [↓reduceIte, and_true, Fin.reduceEq, and_false, false_or, true_and, mul_zero,
            add_zero]
          by_cases hcv : c₀ = v₀
          · rw [if_pos hcv]
            exact Finset.sum_eq_zero fun c _ => by
              by_cases hc0 : c = c₀ <;> by_cases hcv' : c = v₀ <;> simp [hc0, hcv', hcv]
          · rw [if_neg hcv]
            rw [Finset.sum_eq_single v₀ (fun c _ hc => by simp [hc])
              (fun h => absurd (Finset.mem_univ v₀) h)]
            simp [Ne.symm hcv]
        have hout_val : (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
            (if y = c₀ then (1 : ℂ) else 0) *
              if (x + u₀) * (y + v₀) = r₀ then 1 else 0) =
            if c₀ = v₀ then 0 else 1 := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hcv : c₀ = v₀
          · rw [if_pos hcv]
            exact Finset.sum_eq_zero fun x _ => if_neg (by
              rw [hcv, CharTwo.add_self_eq_zero, mul_zero]; exact hr₀.symm)
          · rw [if_neg hcv]
            have hne : c₀ + v₀ ≠ 0 := by rw [ne_eq, o4p_add_eq_zero_iff]; exact hcv
            let x₁ := r₀ * (c₀ + v₀)⁻¹ + u₀
            have hx₁ : (x₁ + u₀) * (c₀ + v₀) = r₀ := by
              have hu : x₁ + u₀ = r₀ * (c₀ + v₀)⁻¹ := by
                simp only [x₁, add_assoc, CharTwo.add_self_eq_zero, add_zero]
              rw [hu, mul_assoc, inv_mul_cancel₀ hne, mul_one]
            have hux : ∀ x, (x + u₀) * (c₀ + v₀) = r₀ → x = x₁ := fun x hx => by
              have hinv := congrArg (· * (c₀ + v₀)⁻¹) hx
              rw [mul_assoc, mul_inv_cancel₀ hne, mul_one] at hinv
              have hadd := congrArg (· + u₀) hinv
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd; exact hadd
            rw [Finset.sum_eq_single x₁ (fun x _ hx => if_neg fun h => hx (hux x h))
              (fun h => absurd (Finset.mem_univ x₁) h), if_pos hx₁]
        rw [show pw.2.1⁻¹ * wa = u₀ from rfl, show pw.2.1⁻¹ * wb = v₀ from rfl,
          show (pw.2.1 ^ 2)⁻¹ = r₀ from rfl] at *
        rw [hcone_val, hout_val]
        by_cases hcv : c₀ = v₀ <;> simp [hcv] <;> ring
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, false_and, true_and, false_or]
        have hcone_val : (∑ c : F2qCarrier inp.ops, ∑ i : Fin 2,
            (if c ≠ c₀ ∧ i = 1 then (1 : ℂ) else 0) *
              if (i = 0 ∧ c = v₀) ∨ (i = 1 ∧ c = u₀) then 1 else 0) =
            if c₀ = u₀ then 0 else 1 := by
          simp_rw [Fin.sum_univ_two]
          simp only [Fin.reduceEq, and_false, ↓reduceIte, zero_mul, false_or, and_true, true_and,
            zero_add]
          by_cases hcu : c₀ = u₀
          · rw [if_pos hcu]
            exact Finset.sum_eq_zero fun c _ => by
              by_cases hc0 : c = c₀ <;> by_cases hcu' : c = u₀ <;> simp [hc0, hcu', hcu]
          · rw [if_neg hcu]
            rw [Finset.sum_eq_single u₀ (fun c _ hc => by simp [hc])
              (fun h => absurd (Finset.mem_univ u₀) h)]
            simp [Ne.symm hcu]
        have hout_val : (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
            (if x = c₀ then (1 : ℂ) else 0) *
              if (x + u₀) * (y + v₀) = r₀ then 1 else 0) =
            if c₀ = u₀ then 0 else 1 := by
          rw [Finset.sum_comm]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          by_cases hcu : c₀ = u₀
          · rw [if_pos hcu]
            exact Finset.sum_eq_zero fun y _ => if_neg (by
              rw [hcu, CharTwo.add_self_eq_zero, zero_mul]; exact hr₀.symm)
          · rw [if_neg hcu]
            have hne : c₀ + u₀ ≠ 0 := by rw [ne_eq, o4p_add_eq_zero_iff]; exact hcu
            let y₁ := (c₀ + u₀)⁻¹ * r₀ + v₀
            have hy₁ : (c₀ + u₀) * (y₁ + v₀) = r₀ := by
              have hv1 : y₁ + v₀ = (c₀ + u₀)⁻¹ * r₀ := by
                simp only [y₁, add_assoc, CharTwo.add_self_eq_zero, add_zero]
              rw [hv1, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
            have huy : ∀ y, (c₀ + u₀) * (y + v₀) = r₀ → y = y₁ := fun y hy => by
              have hinv := congrArg ((c₀ + u₀)⁻¹ * ·) hy
              rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hinv
              have hadd := congrArg (· + v₀) hinv
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd; exact hadd
            rw [Finset.sum_eq_single y₁ (fun y _ hy => if_neg fun h => hy (huy y h))
              (fun h => absurd (Finset.mem_univ y₁) h), if_pos hy₁]
        rw [show pw.2.1⁻¹ * wa = u₀ from rfl, show pw.2.1⁻¹ * wb = v₀ from rfl,
          show (pw.2.1 ^ 2)⁻¹ = r₀ from rfl] at *
        rw [hcone_val, hout_val]
        by_cases hcu : c₀ = u₀ <;> simp [hcu] <;> ring
    · rw [cd.hsEquiv4_out, hcol_out]
      have hc_o : ∀ c i, adjSMat inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)) (cd.conePt c i) =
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
          have h1 : d.qs'.Q (a₀ • cd.e₂ + b₀ • cd.f₂) * 0 + c * 1 +
              d.qs'.B (a₀ • cd.e₂ + b₀ • cd.f₂) (if i = 0 then cd.e₂ else cd.f₂) =
              c + (if i = 0 then b₀ else a₀) := by
            fin_cases i
            · simp only [Fin.zero_eta, ↓reduceIte, mul_zero, mul_one, zero_add]
              have hB := cd.heV2_B a₀ b₀ 1 0
              simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one] at hB; rw [hB]; ring
            · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add]
              have hB := cd.heV2_B a₀ b₀ 0 1
              simp only [zero_smul, one_smul, zero_add, mul_one, mul_zero, add_zero] at hB
              rw [hB]
          rw [h1]; fin_cases i <;> simp [o4p_add_eq_zero_iff]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hB.1 h1.2) h2
        · exact absurd ⟨hne, hB.2 h2⟩ h1
        · rfl
      have ho_o : ∀ a b, adjSMat inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂))
            (d.sOutPoint (a • cd.e₂ + b • cd.f₂)) =
          if (a ≠ a₀ ∧ b = b₀) ∨ (b ≠ b₀ ∧ a = a₀) then 1 else 0 := fun a b => by
        rw [o4p_adj_iff hv hF d]
        rcases d.sOutPoint_prop (a₀ • cd.e₂ + b₀ • cd.f₂) with ⟨μ₀, hμ₀, hv₀⟩
        rcases d.sOutPoint_prop (a • cd.e₂ + b • cd.f₂) with ⟨μ, hμ, hv₁⟩
        have hne_iff : d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂) ≠ d.sOutPoint (a • cd.e₂ + b • cd.f₂) ↔
            a ≠ a₀ ∨ b ≠ b₀ := by
          rw [← cd.hsEquiv4_out a₀ b₀, ← cd.hsEquiv4_out a b, ne_eq,
            cd.sEquiv4.symm.injective.eq_iff]
          simp only [Sum.inr.injEq, Prod.mk.injEq, not_and_or, ne_eq, eq_comm]
        have hB_iff : d.qs.B (sVecAt inp (d.sOutPoint (a₀ • cd.e₂ + b₀ • cd.f₂)))
            (sVecAt inp (d.sOutPoint (a • cd.e₂ + b • cd.f₂))) = 0 ↔ a = a₀ ∨ b = b₀ := by
          rw [hv₀, hv₁, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_eq_zero, mul_eq_zero]
          simp only [hμ₀, hμ, false_or]
          rw [cd.heV2_Q, cd.heV2_Q, cd.heV2_B]
          have heq : a₀ * b₀ * 1 + a * b * 1 + (a₀ * b + b₀ * a) = (a + a₀) * (b + b₀) := by ring
          rw [heq, mul_eq_zero, o4p_add_eq_zero_iff, o4p_add_eq_zero_iff]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2
          rcases hB_iff.1 h1.2 with rfl | rfl
          · exact Or.inr ⟨(hne_iff.1 h1.1).resolve_left (not_not.2 rfl), rfl⟩
          · exact Or.inl ⟨(hne_iff.1 h1.1).resolve_right (not_not.2 rfl), rfl⟩
        · exfalso; apply h1
          rcases h2 with ⟨ha', rfl⟩ | ⟨hb', rfl⟩
          · exact ⟨hne_iff.2 (Or.inl ha'), hB_iff.2 (Or.inr rfl)⟩
          · exact ⟨hne_iff.2 (Or.inr hb'), hB_iff.2 (Or.inl rfl)⟩
        · rfl
      rw [show pw.2.1⁻¹ * wa = u₀ from rfl, show pw.2.1⁻¹ * wb = v₀ from rfl,
        show (pw.2.1 ^ 2)⁻¹ = r₀ from rfl] at *
      simp_rw [hc_o, ho_o]
      have hcone_sum : (∑ c : F2qCarrier inp.ops, ∑ i : Fin 2,
          (if (i = 0 ∧ c = b₀) ∨ (i = 1 ∧ c = a₀) then (1 : ℂ) else 0) *
            if (i = 0 ∧ c = v₀) ∨ (i = 1 ∧ c = u₀) then 1 else 0) =
          (if b₀ = v₀ then (1 : ℂ) else 0) + (if a₀ = u₀ then 1 else 0) := by
        simp_rw [Fin.sum_univ_two]
        simp only [↓reduceIte, true_and, Fin.reduceEq, false_and, or_false, false_or]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single b₀ (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ b₀) h)]
          by_cases hbv : b₀ = v₀ <;> simp [hbv]
        · rw [Finset.sum_eq_single a₀ (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ a₀) h)]
          by_cases hau : a₀ = u₀ <;> simp [hau]
      have hout_split : (∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
          (if (x ≠ a₀ ∧ y = b₀) ∨ (y ≠ b₀ ∧ x = a₀) then (1 : ℂ) else 0) *
            if (x + u₀) * (y + v₀) = r₀ then 1 else 0) =
          (∑ x : F2qCarrier inp.ops,
            if x ≠ a₀ ∧ (x + u₀) * (b₀ + v₀) = r₀ then (1 : ℂ) else 0) +
          (∑ y : F2qCarrier inp.ops,
            if y ≠ b₀ ∧ (a₀ + u₀) * (y + v₀) = r₀ then (1 : ℂ) else 0) := by
        have hrow : (∑ x : F2qCarrier inp.ops,
            if x ≠ a₀ ∧ (x + u₀) * (b₀ + v₀) = r₀ then (1 : ℂ) else 0) =
            ∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
              (if x ≠ a₀ ∧ y = b₀ then (1 : ℂ) else 0) * if (x + u₀) * (y + v₀) = r₀ then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.sum_eq_single b₀ (fun y _ hy => by simp [hy])
              (fun h => absurd (Finset.mem_univ b₀) h)]
            by_cases hx : x ≠ a₀ <;> by_cases hxy : (x + u₀) * (b₀ + v₀) = r₀ <;> simp [hx, hxy]
        have hcol : (∑ y : F2qCarrier inp.ops,
            if y ≠ b₀ ∧ (a₀ + u₀) * (y + v₀) = r₀ then (1 : ℂ) else 0) =
            ∑ x : F2qCarrier inp.ops, ∑ y : F2qCarrier inp.ops,
              (if y ≠ b₀ ∧ x = a₀ then (1 : ℂ) else 0) * if (x + u₀) * (y + v₀) = r₀ then 1 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_eq_single a₀ (fun x _ hx => by simp [hx])
              (fun h => absurd (Finset.mem_univ a₀) h)]
            by_cases hy : y ≠ b₀ <;> by_cases hxy : (a₀ + u₀) * (y + v₀) = r₀ <;> simp [hy, hxy]
        rw [hrow, hcol, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : x = a₀ <;> by_cases hy : y = b₀ <;>
          by_cases hxy : (x + u₀) * (y + v₀) = r₀ <;> simp [hx, hy, hxy]
      have hrow_val : (∑ x : F2qCarrier inp.ops,
          if x ≠ a₀ ∧ (x + u₀) * (b₀ + v₀) = r₀ then (1 : ℂ) else 0) =
          if b₀ = v₀ ∨ (a₀ + u₀) * (b₀ + v₀) = r₀ then 0 else 1 := by
        by_cases hbv : b₀ = v₀
        · rw [if_pos (Or.inl hbv)]
          exact Finset.sum_eq_zero fun x _ => if_neg fun ⟨_, h⟩ =>
            hr₀ (by rw [← h, hbv, CharTwo.add_self_eq_zero, mul_zero])
        · have hne : b₀ + v₀ ≠ 0 := by rw [ne_eq, o4p_add_eq_zero_iff]; exact hbv
          let x₁ := r₀ * (b₀ + v₀)⁻¹ + u₀
          have hx₁ : (x₁ + u₀) * (b₀ + v₀) = r₀ := by
            have hu : x₁ + u₀ = r₀ * (b₀ + v₀)⁻¹ := by
              simp only [x₁, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            rw [hu, mul_assoc, inv_mul_cancel₀ hne, mul_one]
          have hux : ∀ x, (x + u₀) * (b₀ + v₀) = r₀ → x = x₁ := fun x hx => by
            have hinv := congrArg (· * (b₀ + v₀)⁻¹) hx
            rw [mul_assoc, mul_inv_cancel₀ hne, mul_one] at hinv
            have hadd := congrArg (· + u₀) hinv
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd; exact hadd
          by_cases hab : (a₀ + u₀) * (b₀ + v₀) = r₀
          · rw [if_pos (Or.inr hab)]
            have ha₁ : a₀ = x₁ := hux a₀ hab
            exact Finset.sum_eq_zero fun x _ => if_neg fun ⟨h1, h2⟩ => h1 ((hux x h2).trans ha₁.symm)
          · rw [if_neg (not_or.2 ⟨hbv, hab⟩)]
            have hx₁_ne : x₁ ≠ a₀ := fun h => hab (h ▸ hx₁)
            rw [Finset.sum_eq_single x₁ (fun x _ hx => if_neg fun ⟨_, h2⟩ => hx (hux x h2))
              (fun h => absurd (Finset.mem_univ x₁) h), if_pos ⟨hx₁_ne, hx₁⟩]
      have hcol_val : (∑ y : F2qCarrier inp.ops,
          if y ≠ b₀ ∧ (a₀ + u₀) * (y + v₀) = r₀ then (1 : ℂ) else 0) =
          if a₀ = u₀ ∨ (a₀ + u₀) * (b₀ + v₀) = r₀ then 0 else 1 := by
        by_cases hau : a₀ = u₀
        · rw [if_pos (Or.inl hau)]
          exact Finset.sum_eq_zero fun y _ => if_neg fun ⟨_, h⟩ =>
            hr₀ (by rw [← h, hau, CharTwo.add_self_eq_zero, zero_mul])
        · have hne : a₀ + u₀ ≠ 0 := by rw [ne_eq, o4p_add_eq_zero_iff]; exact hau
          let y₁ := (a₀ + u₀)⁻¹ * r₀ + v₀
          have hy₁ : (a₀ + u₀) * (y₁ + v₀) = r₀ := by
            have hv1 : y₁ + v₀ = (a₀ + u₀)⁻¹ * r₀ := by
              simp only [y₁, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            rw [hv1, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
          have huy : ∀ y, (a₀ + u₀) * (y + v₀) = r₀ → y = y₁ := fun y hy => by
            have hinv := congrArg ((a₀ + u₀)⁻¹ * ·) hy
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hinv
            have hadd := congrArg (· + v₀) hinv
            rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd; exact hadd
          by_cases hab : (a₀ + u₀) * (b₀ + v₀) = r₀
          · rw [if_pos (Or.inr hab)]
            have hb₁ : b₀ = y₁ := huy b₀ hab
            exact Finset.sum_eq_zero fun y _ => if_neg fun ⟨h1, h2⟩ => h1 ((huy y h2).trans hb₁.symm)
          · rw [if_neg (not_or.2 ⟨hau, hab⟩)]
            have hy₁_ne : y₁ ≠ b₀ := fun h => hab (h ▸ hy₁)
            rw [Finset.sum_eq_single y₁ (fun y _ hy => if_neg fun ⟨_, h2⟩ => hy (huy y h2))
              (fun h => absurd (Finset.mem_univ y₁) h), if_pos ⟨hy₁_ne, hy₁⟩]
      rw [hcone_sum, hout_split, hrow_val, hcol_val]
      by_cases hab : (a₀ + u₀) * (b₀ + v₀) = r₀
      · have hau : a₀ ≠ u₀ := fun h => hr₀ (by rw [← hab, h, CharTwo.add_self_eq_zero, zero_mul])
        have hbv : b₀ ≠ v₀ := fun h => hr₀ (by rw [← hab, h, CharTwo.add_self_eq_zero, mul_zero])
        simp [hau, hbv, hab]
      · by_cases ha : a₀ = u₀ <;> by_cases hb : b₀ = v₀ <;>
          simp [hab, ha, hb, CharTwo.add_self_eq_zero, hr₀.symm] <;> ring

lemma o4p_PSMat_symm {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    (hm2 : inp.m₀ = 2) (hε : inp.ε = 1) :
    (o4pPSMat inp)ᵀ = o4pPSMat inp := by
  let A := adjSMat inp
  let J := allOnesMat inp.sReps.length ℂ
  have hs2 : ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) = -2 := o4p_s2_eq hm2 hε
  obtain ⟨hSymm, _, hreg, _⟩ := hv.adjS_srg
  have hJsymm : Jᵀ = J := by ext i j; simp [J, allOnesMat]
  have hJA : J * A = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J := by
    have ht := congrArg Matrix.transpose hreg
    rw [Matrix.transpose_mul, Matrix.transpose_smul, hJsymm, hSymm] at ht; exact ht
  have hcomm : (A - (-2 : ℂ) • 1) * ((inp.sReps.length : ℂ) • 1 - J) =
      ((inp.sReps.length : ℂ) • 1 - J) * (A - (-2 : ℂ) • 1) := by
    have hA_comm : J * A = A * J := hJA.trans hreg.symm
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hA_comm, smul_sub, smul_smul]
    rw [mul_comm (inp.sReps.length : ℂ) (-2 : ℂ)]; abel
  dsimp only [o4pPSMat]
  rw [hs2, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    hSymm, hJsymm, hcomm]

lemma o4p_PSMat_range_spec {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    (hm2 : inp.m₀ = 2) (hε : inp.ε = 1) {u : Fin inp.sReps.length → ℂ}
    (hu : u ∈ LinearMap.range (o4pPSMat inp).toLin') :
    adjSMat inp *ᵥ u = ((inp.q : ℂ) - 1) • u ∧ ∑ s, u s = 0 := by
  rcases hu with ⟨x, hx⟩
  change o4pPSMat inp *ᵥ x = u at hx
  obtain ⟨hSymm, _, hreg, hsrg⟩ := hv.adjS_srg
  have hrS : ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) = (inp.q : ℂ) - 1 := o4p_rS_eq hm2 hε
  have hs2 : ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) = -2 := o4p_s2_eq hm2 hε
  rw [hrS, hs2] at hsrg
  let A := adjSMat inp
  let J := allOnesMat inp.sReps.length ℂ
  have hJJ : J * J = (inp.sReps.length : ℂ) • J := by
    ext i j; simp [J, allOnesMat, Matrix.mul_apply]
  have hJ_SJ : J * ((inp.sReps.length : ℂ) • (1 : Matrix _ _ ℂ) - J) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hJJ, sub_self]
  have h_ann : (A - ((inp.q : ℂ) - 1) • 1) * o4pPSMat inp = 0 := by
    dsimp only [o4pPSMat]
    rw [hs2, Matrix.mul_smul, ← Matrix.mul_assoc, hsrg, Matrix.smul_mul, hJ_SJ, smul_zero, smul_zero]
  have hJA : J * A = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • J := by
    have ht := congrArg Matrix.transpose hreg
    have hJsymm : Jᵀ = J := by ext i j; simp [J, allOnesMat]
    rw [Matrix.transpose_mul, Matrix.transpose_smul, hJsymm, hSymm] at ht; exact ht
  have hJA' : J * (A - (-2 : ℂ) • 1) =
      ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ) - (-2 : ℂ)) • J := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hJA, sub_smul]
  have hJ_PS : J * o4pPSMat inp = 0 := by
    dsimp only [o4pPSMat]
    rw [hs2, Matrix.mul_smul, ← Matrix.mul_assoc]
    change _ • (J * (A - (-2 : ℂ) • 1) * ((inp.sReps.length : ℂ) • (1 : Matrix _ _ ℂ) - J)) = 0
    rw [hJA', Matrix.smul_mul, hJ_SJ, smul_zero, smul_zero]
  have hs_pos : 0 < inp.sReps.length := by rw [o4p_sCard_eq hv hm2 hε]; positivity
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun M : Matrix _ _ ℂ => M *ᵥ x) h_ann
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    exact sub_eq_zero.1 h1
  · have h1 := congrArg (fun M : Matrix _ _ ℂ => (M *ᵥ x) ⟨0, hs_pos⟩) hJ_PS
    rw [Matrix.zero_mulVec, Pi.zero_apply, ← Matrix.mulVec_mulVec, hx] at h1
    simpa [J, allOnesMat, Matrix.mulVec, dotProduct] using h1


end O4pKernelHelpers

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
