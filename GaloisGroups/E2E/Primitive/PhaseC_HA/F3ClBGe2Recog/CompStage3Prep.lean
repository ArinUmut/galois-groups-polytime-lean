import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompNorm
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrder
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetASU
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetAOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrb
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrbOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompField

/-!
# Algebraic, Transport, and Classical-Geometry Unpacking Helpers for `CompStage3`

Supplies finite-field involution and subfield uniqueness lemmas, transport of `SLV`/`Sp`/`SUV`/`OmegaV`
along linear equivalences, and uniform extraction of the `C2GoodSetA` geometric package across all
four classical types (`SL`, `Sp`, `SU`, `Ω`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Finite-field involution, subfield uniqueness, and `c2FQInv` uniqueness -/

/-- The unique involution `σ₀ : 𝔽_{p^(2 f_u)} ≃+* 𝔽_{p^(2 f_u)}` equals `z ↦ z ^ (p ^ f_u)`. -/
lemma c2_involution_eq_frob_pow {p f_u dQ : ℕ} [hp : Fact p.Prime]
    (hdQ : dQ = 2 * f_u) (hf : 1 ≤ f_u)
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ)
    (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _) :
    ∀ z : GaloisField p dQ, σ₀ z = z ^ (p ^ f_u) := by
  classical
  let K := GaloisField p dQ
  haveI : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ dQ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  let frob : K ≃+* K := RingEquiv.ofBijective (frobenius K p)
    (Finite.injective_iff_bijective.1 (frobenius_inj K p))
  have hfrob_pow : ∀ (m : ℕ) (z : K), (frob ^ m) z = z ^ (p ^ m) := fun m => by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z; rw [pow_succ']; change frob ((frob ^ m) z) = _
      rw [ih z]; change (z ^ (p ^ m)) ^ p = _; rw [← pow_mul, ← pow_succ]
  have hord : Nat.card (K ≃+* K) = dQ := card_ringAut_galoisField p (by omega)
  have hdist : Function.Injective (fun m : Fin dQ => frob ^ m.1) := fun m₁ m₂ heq => by
    wlog hle : m₁.1 ≤ m₂.1 generalizing m₁ m₂
    · exact (this m₂ m₁ heq.symm (Nat.le_of_not_le hle)).symm
    by_contra hne
    have hlt : m₁.1 < m₂.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
    let d := m₂.1 - m₁.1
    have hfd1 : frob ^ d = 1 := mul_left_cancel (a := frob ^ m₁.1) (by
      dsimp only at heq
      rw [← pow_add, show m₁.1 + d = m₂.1 by omega, ← heq, mul_one])
    let P : Polynomial K := Polynomial.X ^ (p ^ d) - Polynomial.X
    have hP_ne : P ≠ 0 := fun h0 => by
      have hc := congrArg (fun q : Polynomial K => q.coeff 1) h0
      have hgt1 : 1 < p ^ d := Nat.one_lt_pow (by omega) hp.out.one_lt
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
        Polynomial.coeff_zero] at hc
      have hne1 : (1 : ℕ) ≠ p ^ d := by omega
      simp [hne1] at hc
    have hle_deg : Fintype.card K ≤ p ^ d :=
      (Finset.card_le_card fun z _ => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        have hz := congrArg (fun φ : K ≃+* K => φ z) hfd1
        rw [hfrob_pow d z] at hz; simp [P, hz]).trans
        ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
          ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
            (Polynomial.natDegree_X_le.trans (Nat.pow_pos hp.out.pos))))))
    rw [hcardK] at hle_deg
    have := Nat.pow_lt_pow_right hp.out.one_lt (show d < dQ by omega)
    omega
  haveI : Finite (K ≃+* K) := Finite.of_injective (fun f : K ≃+* K => (f : K → K))
    (fun _ _ h => RingEquiv.ext (congrFun h))
  haveI : Fintype (K ≃+* K) := Fintype.ofFinite _
  obtain ⟨m, hm⟩ := ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hdist, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hord]⟩).2 σ₀
  dsimp only at hm
  have hm_ne0 : m.1 ≠ 0 := fun h0 => hσ_ne (by rw [← hm, h0, pow_zero]; rfl)
  have h2m : frob ^ (2 * m.1) = 1 := by
    rw [two_mul, pow_add, hm]; ext z; change σ₀ (σ₀ z) = z
    have := RingEquiv.apply_symm_apply σ₀ z; rwa [hσ_inv] at this
  have hfdQ : frob ^ dQ = 1 := by
    ext z; rw [hfrob_pow]
    by_cases hz : z = 0
    · subst hz; simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)]
    · have h1 := FiniteField.pow_card_sub_one_eq_one z hz
      rw [hcardK] at h1
      have hp1 : 1 ≤ p ^ dQ := Nat.pow_pos hp.out.pos
      calc z ^ (p ^ dQ) = z ^ (p ^ dQ - 1) * z := by
            rw [← pow_succ, show p ^ dQ - 1 + 1 = p ^ dQ by omega]
        _ = 1 * z := by rw [h1]
        _ = z := one_mul z
  have hm_eq : m.1 = f_u := by
    by_contra hne
    have hlt : 2 * m.1 < dQ ∨ dQ < 2 * m.1 := by omega
    rcases hlt with h1 | h2
    · have h0 := hdist (a₁ := ⟨2 * m.1, h1⟩) (a₂ := ⟨0, by omega⟩) (by simpa using h2m)
      have : 2 * m.1 = 0 := congrArg Fin.val h0; omega
    · have hsub : frob ^ (2 * m.1 - dQ) = 1 := mul_left_cancel (a := frob ^ dQ) (by
        rw [← pow_add, show dQ + (2 * m.1 - dQ) = 2 * m.1 by omega, h2m, hfdQ, mul_one])
      have h0 := hdist (a₁ := ⟨2 * m.1 - dQ, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using hsub)
      have : 2 * m.1 - dQ = 0 := congrArg Fin.val h0; omega
  intro t; rw [← hm, hm_eq, hfrob_pow]

/-- Uniqueness of the subfield `range (algebraMap (GaloisField p f₀) (GaloisField p dQ))` as the
exact fixed set `{x | x ^ (p ^ f₀) = x}`. -/
lemma c2_range_algebraMap_eq_fixed {p f₀ dQ : ℕ} [hp : Fact p.Prime] (hf0 : 1 ≤ f₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ)) :
    letI := alg
    ∀ x : GaloisField p dQ,
      x ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)) ↔ x ^ (p ^ f₀) = x := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hcard_q : Fintype.card K_q = p ^ f₀ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f₀ (by omega)
  let P : Polynomial K_Q := Polynomial.X ^ (p ^ f₀) - Polynomial.X
  have hP_ne : P ≠ 0 := fun h0 => by
    have hc := congrArg (fun q : Polynomial K_Q => q.coeff 1) h0
    have hgt1 : 1 < p ^ f₀ := Nat.one_lt_pow (by omega) hp.out.one_lt
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
      Polynomial.coeff_zero] at hc
    have hne1 : (1 : ℕ) ≠ p ^ f₀ := by omega
    simp [hne1] at hc
  let S : Finset K_Q := Finset.univ.filter fun x : K_Q => x ^ (p ^ f₀) = x
  have hS_le : S.card ≤ p ^ f₀ :=
    (Finset.card_le_card fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, (Finset.mem_filter.1 hx).2]).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
          (Polynomial.natDegree_X_le.trans (Nat.pow_pos hp.out.pos))))))
  let img : Finset K_Q := Finset.univ.image (algebraMap K_q K_Q)
  have himg_sub : img ⊆ S := fun x hx => by
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [← map_pow, ← hcard_q, FiniteField.pow_card]
  have himg_card : img.card = p ^ f₀ := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, hcard_q]
  have himg_eq : img = S := Finset.eq_of_subset_of_card_le himg_sub (by omega)
  intro x
  have h1 : x ∈ img ↔ x ∈ Set.range (algebraMap K_q K_Q) := by simp [img]
  have h2 : x ∈ S ↔ x ^ (p ^ f₀) = x := by simp [S]
  rw [← h1, himg_eq, h2]

/-- `c2FQInv F x` is mapped to `(eF x)⁻¹` by any `eF` satisfying `he0, he1, heMul` once
`c2FQCheckField` succeeds on `F`. -/
lemma c2_eF_inv_of_checkField {p dQ : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ)
    {F : C2FQFieldData p dQ} (hchk : c2FQCheckField p dQ hdQ F = true)
    {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y) :
    ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹ := by
  obtain ⟨eF', he0', he1', _, heMul', _, _, _, heInv'⟩ := c2FQCheckField_sound p dQ hdQ F hchk
  intro x hx
  have hx_ne : x ≠ fun _ => 0 := fun h0 => hx (h0 ▸ he0)
  have hx' : eF' x ≠ 0 := fun h0 => hx_ne (eF'.injective (h0.trans he0'.symm))
  have hprod : c2FQMul F x (c2FQInv F x) = F.oneVec := eF'.injective (by
    rw [heMul', heInv' x hx', mul_inv_cancel₀ hx', he1'])
  have h1 := congrArg eF hprod
  rw [heMul, he1] at h1
  exact mul_left_cancel₀ hx (by rw [h1, mul_inv_cancel₀ hx])

/-! ### Section 2: Transport of `SLV`, `Sp`, `SUV`, `OmegaV` along linear equivalences -/

lemma c2_transport_SLV {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (e : A ≃ₗ[K] A) :
    (SLV K A).map (permCongrHom e.toEquiv).toMonoidHom = SLV K A := by
  ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply]
  constructor
  · rintro ⟨x, ⟨L, hdet, rfl⟩, rfl⟩
    refine ⟨e.symm.trans (L.trans e), ?_, by ext v; simp [Equiv.permCongr_apply] <;> rfl⟩
    have hconj : LinearEquiv.det (e.symm.trans (L.trans e)) = LinearEquiv.det L := by
      simpa using LinearEquiv.det_conj (f := L) (e := e)
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hdet ⊢
    rw [hconj, hdet]
  · rintro ⟨L, hdet, rfl⟩
    refine ⟨(e.trans (L.trans e.symm)).toEquiv, ⟨e.trans (L.trans e.symm), ?_, rfl⟩,
      by ext v; simp [Equiv.permCongr_apply] <;> rfl⟩
    have hconj : LinearEquiv.det (e.trans (L.trans e.symm)) = LinearEquiv.det L := by
      simpa using LinearEquiv.det_conj (f := L) (e := e.symm)
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hdet ⊢
    rw [hconj, hdet]

lemma c2_transport_Sp {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (e : A ≃ₗ[K] A) (B : LinearMap.BilinForm K A) (hAlt : B.IsAlt) (hNd : B.Nondegenerate) :
    let B' : LinearMap.BilinForm K A := B.comp e.symm.toLinearMap e.symm.toLinearMap
    B'.IsAlt ∧ B'.Nondegenerate ∧
    (Sp K A B).map (permCongrHom e.toEquiv).toMonoidHom = Sp K A B' ∧
    ∀ gA, gA ∈ GammaSp K A B → e.toEquiv.permCongr gA ∈ GammaSp K A B' := by
  let B' : LinearMap.BilinForm K A := B.comp e.symm.toLinearMap e.symm.toLinearMap
  have hB'_app : ∀ u v, B' u v = B (e.symm u) (e.symm v) := fun _ _ => rfl
  have hB'_nd : B'.Nondegenerate := by
    refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · apply e.symm.injective
      rw [map_zero]
      exact hNd.1 (e.symm u) fun w => by simpa [hB'_app] using hu (e w)
    · apply e.symm.injective
      rw [map_zero]
      exact hNd.2 (e.symm v) fun w => by simpa [hB'_app] using hv (e w)
  refine ⟨fun u => hAlt (e.symm u), hB'_nd, ?_, ?_⟩
  · ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply]
    constructor
    · rintro ⟨x, ⟨L, hLB, rfl⟩, rfl⟩
      refine ⟨e.symm.trans (L.trans e), fun u v => ?_, by ext v; simp [Equiv.permCongr_apply] <;> rfl⟩
      change B (e.symm (e (L (e.symm u)))) (e.symm (e (L (e.symm v)))) = B (e.symm u) (e.symm v)
      simpa using hLB (e.symm u) (e.symm v)
    · rintro ⟨L, hLB, rfl⟩
      refine ⟨(e.trans (L.trans e.symm)).toEquiv, ⟨e.trans (L.trans e.symm), fun u v => ?_, rfl⟩,
        by ext v; simp [Equiv.permCongr_apply] <;> rfl⟩
      have h := hLB (e u) (e v); simpa [hB'_app] using h
  · rintro gA ⟨σ, c, hc, hadd, hsmul, hB⟩
    have he_add : ∀ u v, e.toEquiv.permCongr gA (u + v) = e.toEquiv.permCongr gA u + e.toEquiv.permCongr gA v :=
      fun u v => by simp [Equiv.permCongr_apply, map_add, hadd]
    have he_smul : ∀ (r : K) u, e.toEquiv.permCongr gA (r • u) = σ r • e.toEquiv.permCongr gA u :=
      fun r u => by simp [Equiv.permCongr_apply, map_smul, hsmul]
    refine ⟨σ, c, hc, he_add, he_smul, fun u v => ?_⟩
    change B (e.symm (e (gA (e.symm u)))) (e.symm (e (gA (e.symm v)))) =
      c * σ (B (e.symm u) (e.symm v))
    simpa using hB (e.symm u) (e.symm v)

lemma c2_transport_SUV {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (e : A ≃ₗ[K] A) {σ₀ : K ≃+* K} (H : A → A → K) (hH : IsHermitianForm σ₀ H) :
    let H' : A → A → K := fun u v => H (e.symm u) (e.symm v)
    IsHermitianForm σ₀ H' ∧
    (SUV K A H).map (permCongrHom e.toEquiv).toMonoidHom = SUV K A H' ∧
    ∀ gA, gA ∈ GammaUV K A H → e.toEquiv.permCongr gA ∈ GammaUV K A H' := by
  let H' : A → A → K := fun u v => H (e.symm u) (e.symm v)
  refine ⟨⟨fun x y z => by simp [H', hH.1], fun c x y => by simp [H', hH.2.1],
      fun x y => hH.2.2.1 _ _, fun x hx => e.symm.injective (by
        rw [map_zero]; exact hH.2.2.2 (e.symm x) fun y => by simpa [H'] using hx (e y))⟩, ?_, ?_⟩
  · ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply, SUV, Subgroup.mem_inf]
    constructor
    · rintro ⟨x, ⟨⟨L, rfl, hLH⟩, hxSL⟩, rfl⟩
      refine ⟨⟨e.symm.trans (L.trans e), by ext v; simp [Equiv.permCongr_apply] <;> rfl, fun u v => by
        simp [H', hLH]⟩, ?_⟩
      have h1 : (permCongrHom e.toEquiv) L.toEquiv ∈ (SLV K A).map (permCongrHom e.toEquiv).toMonoidHom :=
        ⟨L.toEquiv, hxSL, rfl⟩
      rwa [c2_transport_SLV e] at h1
    · rintro ⟨⟨L, rfl, hLH⟩, hgSL⟩
      have h1 : L.toEquiv ∈ (SLV K A).map (permCongrHom e.toEquiv).toMonoidHom := by
        rwa [c2_transport_SLV e]
      rcases h1 with ⟨x, hxSL, hxEq⟩
      refine ⟨(e.trans (L.trans e.symm)).toEquiv, ⟨⟨e.trans (L.trans e.symm), rfl, fun u v => by
        have h := hLH (e u) (e v); simpa [H'] using h⟩, ?_⟩, by ext v; simp [Equiv.permCongr_apply] <;> rfl⟩
      have hx_eq : x = (e.trans (L.trans e.symm)).toEquiv := by
        ext v; have := congrArg (fun π : Perm A => e.symm (π (e v))) hxEq
        simpa [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
          Equiv.symm_apply_apply] using this
      exact hx_eq ▸ hxSL
  · rintro gA ⟨⟨σ, hadd, hsmul⟩, σ', c, hc, hsmul', hH'⟩
    have he_add : ∀ u v, e.toEquiv.permCongr gA (u + v) = e.toEquiv.permCongr gA u + e.toEquiv.permCongr gA v :=
      fun u v => by simp [Equiv.permCongr_apply, map_add, hadd]
    have he_smul : ∀ (r : K) u, e.toEquiv.permCongr gA (r • u) = σ' r • e.toEquiv.permCongr gA u :=
      fun r u => by simp [Equiv.permCongr_apply, map_smul, hsmul']
    refine ⟨⟨σ', he_add, he_smul⟩, σ', c, hc, he_smul, fun u v => ?_⟩
    change H (e.symm (e (gA (e.symm u)))) (e.symm (e (gA (e.symm v)))) =
      c * σ' (H (e.symm u) (e.symm v))
    simpa using hH' (e.symm u) (e.symm v)

lemma c2_transport_OmegaV {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (e : A ≃ₗ[K] A) (Q : QuadraticForm K A) (hNd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    let Q' : QuadraticForm K A := Q.comp e.symm.toLinearMap
    (QuadraticMap.polarBilin Q').Nondegenerate ∧
    (OmegaV K A Q).map (permCongrHom e.toEquiv).toMonoidHom = OmegaV K A Q' ∧
    ∀ gA, gA ∈ GammaOV K A Q → e.toEquiv.permCongr gA ∈ GammaOV K A Q' := by
  let Q' : QuadraticForm K A := Q.comp e.symm.toLinearMap
  have hQ'_app : ∀ u, Q' u = Q (e.symm u) := fun _ => rfl
  have hB'_app : ∀ u v, QuadraticMap.polarBilin Q' u v =
      QuadraticMap.polarBilin Q (e.symm u) (e.symm v) := fun u v => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply]
    change Q' (u + v) - Q' u - Q' v =
      Q (e.symm u + e.symm v) - Q (e.symm u) - Q (e.symm v)
    rw [show Q' (u + v) = Q (e.symm (u + v)) from rfl, show Q' u = Q (e.symm u) from rfl,
      show Q' v = Q (e.symm v) from rfl, map_add]
  have hGOV_map : (GOV K A Q).map (permCongrHom e.toEquiv).toMonoidHom = GOV K A Q' := by
    ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply]
    constructor
    · rintro ⟨x, ⟨L, rfl, hLQ⟩, rfl⟩
      exact ⟨e.symm.trans (L.trans e), by ext v; simp [Equiv.permCongr_apply] <;> rfl, fun u => by simp [hQ'_app, hLQ]⟩
    · rintro ⟨L, rfl, hLQ⟩
      exact ⟨(e.trans (L.trans e.symm)).toEquiv,
        ⟨e.trans (L.trans e.symm), rfl, fun u => by simpa [hQ'_app] using hLQ (e u)⟩,
        by ext v; simp [Equiv.permCongr_apply] <;> rfl⟩
  have hQ'_nd : (QuadraticMap.polarBilin Q').Nondegenerate := by
    refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · apply e.symm.injective
      rw [map_zero]
      exact hNd.1 (e.symm u) fun w => by simpa [hB'_app] using hu (e w)
    · apply e.symm.injective
      rw [map_zero]
      exact hNd.2 (e.symm v) fun w => by simpa [hB'_app] using hv (e w)
  refine ⟨hQ'_nd, ?_, ?_⟩
  · have hSOV_map : (SOV K A Q).map (permCongrHom e.toEquiv).toMonoidHom = SOV K A Q' := by
      unfold SOV
      rw [Subgroup.map_inf _ _ _ (permCongrHom e.toEquiv).injective, hGOV_map,
        c2_transport_SLV e]
    simp only [OmegaV, Subgroup.map_commutator, hSOV_map]
    rfl
  · rintro gA ⟨⟨σ, hadd, hsmul⟩, σ', c, hc, hsmul', hQ⟩
    have he_add : ∀ u v, e.toEquiv.permCongr gA (u + v) = e.toEquiv.permCongr gA u + e.toEquiv.permCongr gA v :=
      fun u v => by simp [Equiv.permCongr_apply, map_add, hadd]
    have he_smul : ∀ (r : K) u, e.toEquiv.permCongr gA (r • u) = σ' r • e.toEquiv.permCongr gA u :=
      fun r u => by simp [Equiv.permCongr_apply, map_smul, hsmul']
    refine ⟨⟨σ', he_add, he_smul⟩, σ', c, hc, he_smul, fun u => ?_⟩
    change Q (e.symm (e (gA (e.symm u)))) = c * σ' (Q (e.symm u))
    simpa using hQ (e.symm u)

/-! ### Section 3: Uniform extraction of the `C2GoodSetA` classical geometry package -/

/-- Extracts the uniform `C2GoodSetA` package, complementary-vector existence, stabilizer orbit
lower bounds, and type-tagged semilinear polar preservation across all four classical types. -/
lemma c2_unpack_geom_pkg {p f₀ k a₀ b : ℕ} [hp_fact : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hk1 : 1 ≤ k) (hb : 2 ≤ b) (hbka : b ≤ k * a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p (k * f₀)))
    (hPrimLit : PrimitiveLiterature)
    (G'' : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p (k * f₀)) (Fin b → GaloisField p f₀))))
    (hG''_big : (p ^ (k * f₀)) ^ (7 * a₀ * b) < Nat.card G'')
    (hG''_add : letI := alg; ∀ g'' ∈ G'', ∀ t₁ t₂, (g'' : Perm _) (t₁ + t₂) = g'' t₁ + g'' t₂)
    (hG''_split : letI := alg; ∀ g'' ∈ G'',
      ∃ (σ : GaloisField p (k * f₀) ≃+* GaloisField p (k * f₀)) (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p (k * f₀))) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p (k * f₀)) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p (k * f₀)) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : GaloisField p (k * f₀)) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, (g'' : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (X : Subgroup (Perm (Fin a₀ → GaloisField p (k * f₀))))
    (hX_cl :
      X = SLV (GaloisField p (k * f₀)) (Fin a₀ → GaloisField p (k * f₀)) ∨
      (∃ B₀ : LinearMap.BilinForm (GaloisField p (k * f₀)) (Fin a₀ → GaloisField p (k * f₀)),
        B₀.IsAlt ∧ B₀.Nondegenerate ∧ X = Sp (GaloisField p (k * f₀)) (Fin a₀ → GaloisField p (k * f₀)) B₀) ∨
      (∃ (f_u : ℕ) (σ₀ : GaloisField p (k * f₀) ≃+* GaloisField p (k * f₀))
        (H₀ : (Fin a₀ → GaloisField p (k * f₀)) → (Fin a₀ → GaloisField p (k * f₀)) → GaloisField p (k * f₀)),
        k * f₀ = 2 * f_u ∧ σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧
        IsHermitianForm σ₀ H₀ ∧ X = SUV (GaloisField p (k * f₀)) (Fin a₀ → GaloisField p (k * f₀)) H₀) ∨
      (∃ Q₀ : QuadraticForm (GaloisField p (k * f₀)) (Fin a₀ → GaloisField p (k * f₀)),
        (QuadraticMap.polarBilin Q₀).Nondegenerate ∧
        X = OmegaV (GaloisField p (k * f₀)) (Fin a₀ → GaloisField p (k * f₀)) Q₀))
    (Xtilde : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p (k * f₀)) (Fin b → GaloisField p f₀))))
    (hXt_le : Xtilde ≤ G'') (hXt_norm : (Xtilde.subgroupOf G'').Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : letI := alg; ∀ (x : X) (u : Fin a₀ → GaloisField p (k * f₀)) (w : Fin b → GaloisField p f₀),
      (ψ x : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = ((x : Perm _) u) ⊗ₜ[GaloisField p f₀] w) :
    letI := alg
    let dQ := k * f₀
    let K_q := GaloisField p f₀
    let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q
    let B := Fin b → K_q
    let V := TensorProduct K_q A B
    let G''_A : Set (Perm A) :=
      {gA | ∃ g'' ∈ G'', ∃ gB : Perm B, ∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w}
    (14 ≤ a₀ ∧ 6 * b ≤ a₀) ∧
    ∃ (SA : C2GoodSetA alg X G''_A),
      (∀ v₁ ∈ SA.SA, ∀ v₂ ∈ SA.SA, ∃ u ∈ SA.SA, (∀ c : K_Q, u ≠ c • v₁) ∧
        (∀ c : K_Q, c ≠ 0 → c • v₁ + u ∈ SA.SA) ∧ (∀ c : K_Q, c ≠ 0 → c • v₂ + u ∈ SA.SA)) ∧
      (∀ {r : ℕ} (_ : 1 ≤ r) (_ : r < a₀) (vBas : Fin r → A),
        LinearIndependent K_Q vBas → (∀ i, vBas i ∈ SA.SA) →
        ∃ (i : Fin r) (u : A), u ∈ SA.SA ∧ u ∉ Submodule.span K_Q (Set.range vBas) ∧
          ∀ c : K_Q, c ≠ 0 → c • vBas i + u ∈ SA.SA) ∧
      (∀ {n0Len : ℕ}, n0Len ≤ (p ^ dQ) ^ (a₀ + b) → ∀ v₁ ∈ SA.SA, ∀ u : A,
        (∀ c : K_Q, u ≠ c • v₁) →
        Nat.sqrt n0Len < Nat.card (MulAction.orbit (MulAction.stabilizer X v₁) u)) ∧
      ((X = SLV K_Q A ∧ SA.SA = {u : A | u ≠ 0}) ∨
       (∃ B₀ : LinearMap.BilinForm K_Q A, B₀.IsAlt ∧ B₀.Nondegenerate ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
          X = Sp K_Q A B₀ ∧ SA.SA = {u : A | u ≠ 0} ∧ ∀ gA ∈ G''_A, gA ∈ GammaSp K_Q A B₀) ∨
       (∃ (d0 : ℕ) (σ₀ : K_Q ≃+* K_Q) (H₀ : A → A → K_Q),
          dQ = 2 * d0 ∧ 1 ≤ d0 ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
          σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧ (∀ z : K_Q, σ₀ z = z ^ (p ^ d0)) ∧
          IsHermitianForm σ₀ H₀ ∧ X = SUV K_Q A H₀ ∧ SA.SA = {u : A | u ≠ 0 ∧ H₀ u u = 0} ∧
          ∀ gA ∈ G''_A, gA ∈ GammaUV K_Q A H₀) ∨
       (∃ Q₀ : QuadraticForm K_Q A, (QuadraticMap.polarBilin Q₀).Nondegenerate ∧ 26 ≤ a₀ ∧ 12 * b ≤ a₀ ∧
          X = OmegaV K_Q A Q₀ ∧ SA.SA = {u : A | u ≠ 0 ∧ Q₀ u = 0} ∧
          ∀ gA ∈ G''_A, gA ∈ GammaOV K_Q A Q₀)) := by
  classical
  letI := alg
  let dQ := k * f₀
  let K_q := GaloisField p f₀
  let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q
  let B := Fin b → K_q
  let V := TensorProduct K_q A B
  haveI : Fintype K_q := Fintype.ofFinite K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hp2 : 2 ≤ p := hp_fact.out.two_le
  have hdQ1 : 1 ≤ dQ := Nat.mul_pos hk1 hf0
  obtain ⟨⟨ha0_14, h6b⟩, hSp_ord, hSU_ord, hOrth_ord⟩ :=
    c2_order_bounds_and_polar (G'' := G'') hPrimLit.classicalPolarTrans hf0 hk1 hb hbka alg
      hG''_big hG''_add hG''_split hX_cl hXt_le hXt_norm ψ hψ_bij hψ_tm
  refine ⟨⟨ha0_14, h6b⟩, ?_⟩
  let G''_A : Set (Perm A) :=
    {gA | ∃ g'' ∈ G'', ∃ gB : Perm B, ∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w}
  have hG''_A_add : ∀ gA ∈ G''_A, ∀ u₁ u₂ : A, gA (u₁ + u₂) = gA u₁ + gA u₂ := by
    rintro gA ⟨g'', hg'', gB, htm⟩ u₁ u₂
    have hw0 : (Pi.single ⟨0, by omega⟩ 1 : B) ≠ 0 := fun h => by
      have h0 : (Pi.single ⟨0, by omega⟩ 1 : B) ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp at h0
    have hu0 : (Pi.single ⟨0, by omega⟩ 1 : A) ≠ 0 := fun h => by
      have h0 : (Pi.single ⟨0, by omega⟩ 1 : A) ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp at h0
    have hgB_nz : gB (Pi.single ⟨0, by omega⟩ 1) ≠ 0 := fun h0 => by
      have hg0 : (g'' : Perm V) 0 = 0 := add_left_cancel (a := (g'' : Perm V) 0) (by
        have := hG''_add g'' hg'' 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
      have h1 := htm (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨0, by omega⟩ 1)
      rw [h0, TensorProduct.tmul_zero] at h1
      exact c2_tmul_ne_zero hu0 hw0 (g''.injective (h1.trans hg0.symm))
    have hsum : gA (u₁ + u₂) ⊗ₜ[K_q] gB (Pi.single ⟨0, by omega⟩ 1) =
        (gA u₁ + gA u₂) ⊗ₜ[K_q] gB (Pi.single ⟨0, by omega⟩ 1) := by
      rw [← htm, TensorProduct.add_tmul, hG''_add g'' hg'', htm, htm, ← TensorProduct.add_tmul]
    exact sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne hgB_nz (by
      rw [TensorProduct.sub_tmul, hsum, sub_self]))
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hsqrt_lt : ∀ {n0Len t : ℕ}, n0Len ≤ (p ^ dQ) ^ (a₀ + b) → a₀ + b < 2 * t →
      Nat.sqrt n0Len < (p ^ dQ) ^ t := fun {n0Len t} hle hlt => by
    rw [Nat.sqrt_lt]
    calc n0Len ≤ (p ^ dQ) ^ (a₀ + b) := hle
      _ < (p ^ dQ) ^ (2 * t) := Nat.pow_lt_pow_right (by omega) hlt
      _ = (p ^ dQ) ^ t * (p ^ dQ) ^ t := by rw [two_mul, pow_add]
  have hSL_orth :
      (∀ v₁ ∈ ({u : A | u ≠ 0} : Set A), ∀ v₂ ∈ ({u : A | u ≠ 0} : Set A),
        ∃ u ∈ ({u : A | u ≠ 0} : Set A), (∀ c : K_Q, u ≠ c • v₁) ∧
          (∀ c : K_Q, c ≠ 0 → c • v₁ + u ∈ ({u : A | u ≠ 0} : Set A)) ∧
          (∀ c : K_Q, c ≠ 0 → c • v₂ + u ∈ ({u : A | u ≠ 0} : Set A))) ∧
      (∀ {r : ℕ} (_ : 1 ≤ r) (_ : r < a₀) (vBas : Fin r → A),
        LinearIndependent K_Q vBas → (∀ i, vBas i ∈ ({u : A | u ≠ 0} : Set A)) →
        ∃ (i : Fin r) (u : A), u ∈ ({u : A | u ≠ 0} : Set A) ∧ u ∉ Submodule.span K_Q (Set.range vBas) ∧
          ∀ c : K_Q, c ≠ 0 → c • vBas i + u ∈ ({u : A | u ≠ 0} : Set A)) := by
    refine ⟨fun v₁ _ v₂ _ => ?_, fun {r} hr1 hrlt vBas hind _ => ?_⟩
    · have hne : Submodule.span K_Q ({v₁, v₂} : Set A) ≠ ⊤ := fun htop => by
        have hspan : Submodule.span K_Q (({v₁, v₂} : Finset A) : Set A) = ⊤ := by
          simpa using htop
        have h1 : Module.finrank K_Q (Submodule.span K_Q (({v₁, v₂} : Finset A) : Set A)) ≤
            ({v₁, v₂} : Finset A).card :=
          finrank_span_finset_le_card ({v₁, v₂} : Finset A)
        rw [hspan, finrank_top, Module.finrank_fin_fun] at h1
        have h2 : ({v₁, v₂} : Finset A).card ≤ 2 := by
          have h := Finset.card_insert_le v₁ ({v₂} : Finset A)
          simpa using h
        omega
      obtain ⟨u, hu⟩ : ∃ u : A, u ∉ Submodule.span K_Q ({v₁, v₂} : Set A) := by
        by_contra h; push Not at h; exact hne (eq_top_iff.2 fun x _ => h x)
      refine ⟨u, fun h0 => hu (h0 ▸ Submodule.zero_mem _),
        fun c hc => hu (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span (Or.inl rfl))),
        fun c _ h0 => hu (by
          have : u = (-c) • v₁ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
          exact this ▸ Submodule.smul_mem _ (-c) (Submodule.subset_span (Or.inl rfl))),
        fun c _ h0 => hu (by
          have : u = (-c) • v₂ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
          exact this ▸ Submodule.smul_mem _ (-c) (Submodule.subset_span (Or.inr rfl)))⟩
    · have hne : Submodule.span K_Q (Set.range vBas) ≠ ⊤ := fun htop => by
        have h1 := finrank_span_eq_card hind
        rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1; omega
      obtain ⟨u, hu⟩ : ∃ u : A, u ∉ Submodule.span K_Q (Set.range vBas) := by
        by_contra h; push Not at h; exact hne (eq_top_iff.2 fun x _ => h x)
      refine ⟨⟨0, by omega⟩, u, fun h0 => hu (h0 ▸ Submodule.zero_mem _), hu, fun c _ h0 => hu (by
        have : u = (-c) • vBas ⟨0, by omega⟩ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
        exact this ▸ Submodule.smul_mem _ (-c) (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))⟩
  have hgA_up_to_scalar : ∀ (g'' : Perm V), g'' ∈ G'' → ∀ (gA gA' : Perm A) (gB gB' : Perm B),
      (∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
      (∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = gA' u ⊗ₜ[K_q] gB' w) →
      ∃ c : K_q, c ≠ 0 ∧ ∀ u : A, gA u = algebraMap K_q K_Q c • gA' u := by
    intro g'' hg'' gA gA' gB gB' htm htm'
    let u0 : A := Pi.single ⟨0, by omega⟩ 1
    let w0 : B := Pi.single ⟨0, by omega⟩ 1
    have hu0 : u0 ≠ 0 := fun h => by have h0 : u0 ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp [u0] at h0
    have hw0 : w0 ≠ 0 := fun h => by have h0 : w0 ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp [w0] at h0
    have hg0 : (g'' : Perm V) 0 = 0 := add_left_cancel (a := (g'' : Perm V) 0) (by
      have := hG''_add g'' hg'' 0 0; rw [add_zero] at this; rw [add_zero]; exact this.symm)
    have hA_nz : gA' u0 ≠ 0 := fun h0 => c2_tmul_ne_zero hu0 hw0 (g''.injective (by
      rw [htm' u0 w0, h0, TensorProduct.zero_tmul, hg0]))
    have hB_nz : gB' w0 ≠ 0 := fun h0 => c2_tmul_ne_zero hu0 hw0 (g''.injective (by
      rw [htm' u0 w0, h0, TensorProduct.tmul_zero, hg0]))
    obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hA_nz hB_nz).1 ((htm' u0 w0).symm.trans (htm u0 w0))
    refine ⟨c, hc, fun u => ?_⟩
    have h1 : gA u ⊗ₜ[K_q] (c⁻¹ • gB' w0) = (algebraMap K_q K_Q c • gA' u) ⊗ₜ[K_q] (c⁻¹ • gB' w0) := by
      have hbase : gA u ⊗ₜ[K_q] gB w0 = gA' u ⊗ₜ[K_q] gB' w0 :=
        (htm u w0).symm.trans (htm' u w0)
      rw [hweq] at hbase
      rw [algebraMap_smul, TensorProduct.smul_tmul_smul, mul_inv_cancel₀ hc, one_smul]
      exact hbase
    exact sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne (smul_ne_zero (inv_ne_zero hc) hB_nz) (by
      rw [TensorProduct.sub_tmul, h1, sub_self]))
  rcases hX_cl with hSL | ⟨B₀, hBalt, hBnd, hSp⟩ | ⟨f_u, σ₀, H₀, hdQ_2f, hσ_inv, hσ_ne, hH₀, hSU⟩ | ⟨Q₀, hQnd, hOrth⟩
  · subst hSL
    refine ⟨c2_goodSetA_sl hdQ1 ha0_14 alg hG''_A_add, hSL_orth.1, hSL_orth.2,
      fun {n0Len} hle v₁ hv₁ u hu => (hsqrt_lt hle (by omega : a₀ + b < 2 * (a₀ - 2))).trans_le
        (c2_stabSL_orbit_ge hdQ1 (by omega) hv₁ hu),
      Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨ha26, h12b, hG_Sp⟩ := hSp_ord B₀ hBalt hBnd hSp
    have hGA_Sp : ∀ gA ∈ G''_A, gA ∈ GammaSp K_Q A B₀ := by
      rintro gA ⟨g'', hg'', gB, htm⟩
      obtain ⟨gA', gB', hgA'_Sp, htm'⟩ := hG_Sp g'' hg''
      obtain ⟨c, hc, heq⟩ := hgA_up_to_scalar g'' hg'' gA gA' gB gB' htm htm'
      rcases hgA'_Sp with ⟨σ, μ, hμ, ha, hs, hB'⟩
      have hcQ : algebraMap K_q K_Q c ≠ 0 := (map_ne_zero _).2 hc
      refine ⟨σ, algebraMap K_q K_Q c * algebraMap K_q K_Q c * μ, mul_ne_zero (mul_ne_zero hcQ hcQ) hμ,
        fun u₁ u₂ => by simp [heq, ha, smul_add],
        fun r u => by rw [heq (r • u), heq u, hs, smul_comm],
        fun u v => by
          rw [heq u, heq v]
          simp only [map_smul, LinearMap.smul_apply, smul_smul, smul_eq_mul, hB' u v]
          ring⟩
    subst hSp
    refine ⟨c2_goodSetA_sp hdQ1 ha26 alg B₀ hBalt hBnd hG''_A_add, hSL_orth.1, hSL_orth.2,
      fun {n0Len} hle v₁ hv₁ u hu => (hsqrt_lt hle (by omega : a₀ + b < 2 * (a₀ - 3))).trans_le
        (c2_stabSp_orbit_ge hdQ1 (by omega) hBalt hBnd hv₁ hu),
      Or.inr (Or.inl ⟨B₀, hBalt, hBnd, ha26, h12b, rfl, rfl, hGA_Sp⟩)⟩
  · have hfu1 : 1 ≤ f_u := by omega
    obtain ⟨ha26, h12b, hG_SU⟩ := hSU_ord f_u σ₀ H₀ hdQ_2f hσ_inv hσ_ne hH₀ hSU
    have hσ_pow : ∀ z : K_Q, σ₀ z = z ^ (p ^ f_u) := c2_involution_eq_frob_pow hdQ_2f hfu1 σ₀ hσ_inv hσ_ne
    have hσ_idem : ∀ z : K_Q, σ₀ (σ₀ z) = z := fun z => by
      calc σ₀ (σ₀ z) = σ₀.symm (σ₀ z) := by rw [hσ_inv]
        _ = z := σ₀.symm_apply_apply z
    have hGA_SU : ∀ gA ∈ G''_A, gA ∈ GammaUV K_Q A H₀ := by
      rintro gA ⟨g'', hg'', gB, htm⟩
      obtain ⟨gA', gB', hgA'_SU, htm'⟩ := hG_SU g'' hg''
      obtain ⟨c, hc, heq⟩ := hgA_up_to_scalar g'' hg'' gA gA' gB gB' htm htm'
      rcases hgA'_SU with ⟨⟨σ, ha, hs⟩, σ', μ, hμ, hs', hH'⟩
      have hcQ : algebraMap K_q K_Q c ≠ 0 := (map_ne_zero _).2 hc
      refine ⟨⟨σ', fun u₁ u₂ => by simp [heq, ha, smul_add],
          fun r u => by rw [heq (r • u), heq u, hs', smul_comm]⟩,
        σ', σ₀ (algebraMap K_q K_Q c) * algebraMap K_q K_Q c * μ,
        mul_ne_zero (mul_ne_zero ((map_ne_zero σ₀).2 hcQ) hcQ) hμ,
        fun r u => by rw [heq (r • u), heq u, hs', smul_comm],
        fun u v => by
          rw [heq u, heq v, hH₀.smul_left, hH₀.smul_right, hH' u v]; ring⟩
    have hH_orth := c2_herm_exists_orth_in_compl (f₀ := f₀) hdQ1 ⟨f_u, hdQ_2f⟩ ha26 σ₀ hσ_idem hσ_ne H₀ hH₀
    subst hSU
    refine ⟨c2_goodSetA_su hdQ_2f hfu1 ha26 alg σ₀ hσ_inv hσ_ne H₀ hH₀ hGA_SU,
      hH_orth.1, hH_orth.2,
      fun {n0Len} hle v₁ hv₁ u hu => (hsqrt_lt hle (by omega : a₀ + b < 2 * (a₀ - 4))).trans_le
        (c2_stabSU_orbit_ge hdQ1 hdQ_2f (by omega) hσ_inv hσ_ne hH₀ hv₁.1 hv₁.2 hu),
      Or.inr (Or.inr (Or.inl ⟨f_u, σ₀, H₀, hdQ_2f, hfu1, ha26, h12b, hσ_inv, hσ_ne, hσ_pow, hH₀, rfl, rfl, hGA_SU⟩))⟩
  · obtain ⟨ha26, h12b, hG_O⟩ := hOrth_ord Q₀ hQnd hOrth
    have hGA_O : ∀ gA ∈ G''_A, gA ∈ GammaOV K_Q A Q₀ := by
      rintro gA ⟨g'', hg'', gB, htm⟩
      obtain ⟨gA', gB', hgA'_O, htm'⟩ := hG_O g'' hg''
      obtain ⟨c, hc, heq⟩ := hgA_up_to_scalar g'' hg'' gA gA' gB gB' htm htm'
      rcases hgA'_O with ⟨⟨σ, ha, hs⟩, σ', μ, hμ, hs', hQ'⟩
      have hcQ : algebraMap K_q K_Q c ≠ 0 := (map_ne_zero _).2 hc
      refine ⟨⟨σ', fun u₁ u₂ => by simp [heq, ha, smul_add],
          fun r u => by rw [heq (r • u), heq u, hs', smul_comm]⟩,
        σ', algebraMap K_q K_Q c * algebraMap K_q K_Q c * μ, mul_ne_zero (mul_ne_zero hcQ hcQ) hμ,
        fun r u => by rw [heq (r • u), heq u, hs', smul_comm],
        fun u => by rw [heq u, QuadraticMap.map_smul, smul_eq_mul, hQ' u]; ring⟩
    have hQ_orth := c2_quad_exists_orth_in_compl ha26 Q₀ hQnd
    subst hOrth
    refine ⟨c2_goodSetA_orth hdQ1 ha26 alg Q₀ hQnd hGA_O,
      hQ_orth.1, hQ_orth.2,
      fun {n0Len} hle v₁ hv₁ u hu => (hsqrt_lt hle (by omega : a₀ + b < 2 * (a₀ - 6))).trans_le
        (c2_stabOrth_orbit_ge hdQ1 (by omega) hQnd hv₁.1 hv₁.2 hu),
      Or.inr (Or.inr (Or.inr ⟨Q₀, hQnd, ha26, h12b, rfl, rfl, hGA_O⟩))⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
