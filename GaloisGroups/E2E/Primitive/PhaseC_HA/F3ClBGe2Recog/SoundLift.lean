import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.ClassicalCertPart4
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine

/-!
# Projective-to-Linear Tensor Lifting, Symplectic Elimination, and `V_sub ≤ G`

Provides the group-theoretic core of `f3ClBGe2RecogP_sound`:
1. Canonical projective projections `ρA : G₀' →* Perm (ℙ K_Q A)` and `ρB : G₀' →* Perm (ℙ K_q B)`
   plus cardinality bounds (`|ℙ(A)|^8 < |H_A|` and `[ΓX : X]` bounds for `SL, Sp, SU, Ω`);
2. `c2_lift_X_to_G0`: lifts `PX ≤ H_A` to `X ⊗ 1 ⊴ G₀'` via `ker(ρB)` and `[X, X] = X`;
3. `c2_sl_elim_sp`: elementary transvection proof that `Stab_{Sp}(e_0)` is transitive on
   `e_0^⊥ \ ⟨e_0⟩_Q`, ruling out the `PSp` disjunct in `.sl`;
4. `c2_vsub_le_G`: proves `V_sub ≤ G ∧ (V_sub.subgroupOf G).Normal` from `X ⊗ 1 ≤ G₀'`,
   `c2_n1_index_lt_n`, and `okIrredG0`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

private lemma perm_apply_inv_self {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

/-! ### Section 1: Projective tensor projections `ρA`, `ρB` and cardinality bounds -/

/-- Uniqueness up to `K_q^×` of a tensor factorization `gA ⊗ gB` on `A ⊗_{K_q} B`. -/
lemma c2_tensor_factor_unique {K_q K_Q : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    {a₀ b : ℕ} (ha0 : 1 ≤ a₀) (hb : 1 ≤ b)
    {gA₁ gA₂ : Perm (Fin a₀ → K_Q)} {gB₁ gB₂ : Perm (Fin b → K_q)}
    (hgA1_add : ∀ u₁ u₂, gA₁ (u₁ + u₂) = gA₁ u₁ + gA₁ u₂)
    (hgB1_add : ∀ w₁ w₂, gB₁ (w₁ + w₂) = gB₁ w₁ + gB₁ w₂)
    (heq : ∀ u w, gA₁ u ⊗ₜ[K_q] gB₁ w = gA₂ u ⊗ₜ[K_q] gB₂ w) :
    ∃ c : K_q, c ≠ 0 ∧ (∀ u, gA₂ u = algebraMap K_q K_Q c • gA₁ u) ∧ ∀ w, gB₂ w = c⁻¹ • gB₁ w := by
  have hgA1_0 : gA₁ 0 = 0 := by
    have h0 := hgA1_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (a := gA₁ 0) (by rw [add_zero]; exact h0.symm)
  have hgB1_0 : gB₁ 0 = 0 := by
    have h0 := hgB1_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (a := gB₁ 0) (by rw [add_zero]; exact h0.symm)
  let u0 : Fin a₀ → K_Q := Pi.single ⟨0, by omega⟩ 1
  let w0 : Fin b → K_q := Pi.single ⟨0, by omega⟩ 1
  have hu0 : u0 ≠ 0 := fun h => one_ne_zero (α := K_Q) (by simpa [u0] using congrFun h ⟨0, by omega⟩)
  have hw0 : w0 ≠ 0 := fun h => one_ne_zero (α := K_q) (by simpa [w0] using congrFun h ⟨0, by omega⟩)
  have hgu0 : gA₁ u0 ≠ 0 := fun h => hu0 (gA₁.injective (h.trans hgA1_0.symm))
  have hgw0 : gB₁ w0 ≠ 0 := fun h => hw0 (gB₁.injective (h.trans hgB1_0.symm))
  obtain ⟨i0, hi0⟩ : ∃ i, gA₁ u0 i ≠ 0 := by by_contra h; push Not at h; exact hgu0 (funext h)
  obtain ⟨m0, hm0⟩ : ∃ m, gB₁ w0 m ≠ 0 := by by_contra h; push Not at h; exact hgw0 (funext h)
  have h00 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm (heq u0 w0)) i0) m0
  rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h00
  have hgb2_m0 : gB₂ w0 m0 ≠ 0 := fun h => by
    rw [h, map_zero, zero_mul] at h00
    exact mul_ne_zero ((map_ne_zero (algebraMap K_q K_Q)).2 hm0) hi0 h00
  let c : K_q := gB₁ w0 m0 * (gB₂ w0 m0)⁻¹
  have hc0 : c ≠ 0 := mul_ne_zero hm0 (inv_ne_zero hgb2_m0)
  have hgA2_eq : ∀ u, gA₂ u = algebraMap K_q K_Q c • gA₁ u := fun u => funext fun i => by
    have h := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm (heq u w0)) i) m0
    rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at h
    simp only [c, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hgb2_m0]; linear_combination -h
  have hgB2_eq : ∀ w, gB₂ w = c⁻¹ • gB₁ w := fun w => funext fun m => (algebraMap K_q K_Q).injective (by
    have h := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm (heq u0 w)) i0) m
    rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, hgA2_eq u0] at h
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀] at h ⊢
    have hca : algebraMap K_q K_Q c ≠ 0 := (map_ne_zero _).2 hc0
    field_simp [hca, hi0] at h ⊢; linear_combination -h)
  exact ⟨c, hc0, hgA2_eq, hgB2_eq⟩

/-- Index upper bound `|H| ≤ |I| * |K|` whenever `φ : H → I` has fibers contained in cosets of `K`. -/
lemma c2_card_le_mul_of_witness {G : Type*} [Group G] (H K : Subgroup G) (hKH : K ≤ H)
    {I : Type*} [Finite I] [Finite H] (φ : H → I)
    (hfib : ∀ g₁ g₂ : H, φ g₁ = φ g₂ → (g₁⁻¹ * g₂).1 ∈ K) :
    Nat.card H ≤ Nat.card I * Nat.card K := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  haveI : Fintype I := Fintype.ofFinite I
  haveI : Finite K := Finite.of_injective (Subgroup.inclusion hKH) (Subgroup.inclusion_injective hKH)
  haveI : Fintype K := Fintype.ofFinite K
  -- Map `H ↪ I × K` by picking a representative `rep(i)` in each nonempty fiber of `φ`
  let f : H → I × K := fun g =>
    let r : H := Classical.choose (show ∃ r : H, φ r = φ g from ⟨g, rfl⟩)
    (φ g, ⟨(r⁻¹ * g).1, hfib r g (Classical.choose_spec (show ∃ r : H, φ r = φ g from ⟨g, rfl⟩))⟩)
  have hf_inj : Function.Injective f := fun g₁ g₂ h => by
    have hφ : φ g₁ = φ g₂ := congrArg Prod.fst h
    have hk := congrArg (fun p : I × K => p.2.1) h
    dsimp only [f] at hk
    have hr_eq : Classical.choose (show ∃ r : H, φ r = φ g₁ from ⟨g₁, rfl⟩) =
        Classical.choose (show ∃ r : H, φ r = φ g₂ from ⟨g₂, rfl⟩) := by
      congr 1; simp [hφ]
    rw [hr_eq] at hk
    have hk' : (Classical.choose (show ∃ r : H, φ r = φ g₂ from ⟨g₂, rfl⟩))⁻¹ * g₁ =
        (Classical.choose (show ∃ r : H, φ r = φ g₂ from ⟨g₂, rfl⟩))⁻¹ * g₂ := Subtype.ext hk
    exact mul_left_cancel hk'
  have h1 := Nat.card_le_card_of_injective f hf_inj
  rwa [Nat.card_prod] at h1

lemma c2_card_GammaL_le_mul_SLV {p dQ a₀ : ℕ} [Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 1 ≤ a₀) :
    Nat.card (GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) ≤
      dQ * (p ^ dQ - 1) * Nat.card (SLV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) := by
  classical
  let K := GaloisField p dQ; let V := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  have h1 : Nat.card (GammaL K V) ≤ Nat.card (K ≃+* K) * Nat.card (GLV K V) :=
    c2_card_le_mul_of_witness (GammaL K V) (GLV K V) (GLV_le_GammaL K V)
      (fun g => Classical.choose g.2) (fun g₁ g₂ hσ => by
        obtain ⟨ha1, hs1⟩ := Classical.choose_spec g₁.2
        obtain ⟨ha2, hs2⟩ := Classical.choose_spec g₂.2
        have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
          g₁.1.injective (by rw [perm_apply_inv_self, ha1, perm_apply_inv_self, perm_apply_inv_self])
        have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2).symm a • (g₁.1)⁻¹ x := fun a x =>
          g₁.1.injective (by rw [perm_apply_inv_self, hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self])
        refine ⟨{ toEquiv := (g₁⁻¹ * g₂).1
                  map_add' := fun x y => by
                    change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
                    rw [ha2, hg1_inv_add]
                  map_smul' := fun a x => by
                    change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
                    rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }, rfl⟩)
  have h2 : Nat.card (GLV K V) ≤ Nat.card Kˣ * Nat.card (SLV K V) :=
    c2_card_le_mul_of_witness (GLV K V) (SLV K V) (SLV_le_GLV K V)
      (fun g => LinearEquiv.det (Classical.choose g.2))
      (fun g₁ g₂ hdet => by
        let L₁ := Classical.choose g₁.2; let L₂ := Classical.choose g₂.2
        have hL1 : L₁.toEquiv = g₁.1 := Classical.choose_spec g₁.2
        have hL2 : L₂.toEquiv = g₂.1 := Classical.choose_spec g₂.2
        have hd : LinearMap.det (L₁ : V →ₗ[K] V) = LinearMap.det (L₂ : V →ₗ[K] V) := by
          simpa [LinearEquiv.coe_det] using congrArg Units.val hdet
        refine ⟨L₂.trans L₁.symm, ?_, ?_⟩
        · change LinearEquiv.det (L₂.trans L₁.symm) = 1
          apply Units.ext
          rw [LinearEquiv.coe_det,
            show (L₂.trans L₁.symm : V →ₗ[K] V) = (L₁.symm : V →ₗ[K] V).comp (L₂ : V →ₗ[K] V) from rfl,
            LinearMap.det_comp, ← hd]
          have h1' : LinearMap.det ((L₁.symm : V →ₗ[K] V).comp (L₁ : V →ₗ[K] V)) = 1 := by
            have hc : (L₁.symm : V →ₗ[K] V).comp (L₁ : V →ₗ[K] V) = LinearMap.id := by ext x; simp
            rw [hc, LinearMap.det_id]
          rwa [LinearMap.det_comp] at h1'
        · exact Equiv.ext fun x => by
            change L₁.symm (L₂ x) = (g₁.1)⁻¹ (g₂.1 x)
            rw [← hL1, ← hL2]; rfl)
  have hAut : Nat.card (K ≃+* K) = dQ := card_ringAut_galoisField p (by omega)
  have hUnits : Nat.card Kˣ = p ^ dQ - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)]
  calc Nat.card (GammaL K V) ≤ Nat.card (K ≃+* K) * Nat.card (GLV K V) := h1
    _ ≤ dQ * (Nat.card Kˣ * Nat.card (SLV K V)) := by rw [hAut]; exact Nat.mul_le_mul_left _ h2
    _ = dQ * (p ^ dQ - 1) * Nat.card (SLV K V) := by rw [hUnits]; ring

lemma c2_card_GammaSp_le_mul_Sp {p dQ a₀ : ℕ} [Fact p.Prime] (hdQ : 1 ≤ dQ)
    (Bform : LinearMap.BilinForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) :
    Nat.card (GammaSp (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Bform) ≤
      dQ * (p ^ dQ - 1) * Nat.card (Sp (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Bform) := by
  classical
  let K := GaloisField p dQ; let V := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  have hSp_le : Sp K V Bform ≤ GammaSp K V Bform := by
    rintro g ⟨L, hB, rfl⟩
    exact ⟨RingEquiv.refl K, 1, one_ne_zero, fun x y => L.map_add x y, fun a x => L.map_smul a x,
      fun x y => by change Bform (L x) (L y) = 1 * Bform x y; rw [one_mul]; exact hB x y⟩
  have h1 := c2_card_le_mul_of_witness (GammaSp K V Bform) (Sp K V Bform) hSp_le
    (fun g => (Classical.choose g.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2))
        (Classical.choose_spec (Classical.choose_spec g.2)).1))
    (fun g₁ g₂ h => by
      have hσ : Classical.choose g₁.2 = Classical.choose g₂.2 := congrArg Prod.fst h
      have hc : Classical.choose (Classical.choose_spec g₁.2) = Classical.choose (Classical.choose_spec g₂.2) :=
        congrArg Units.val (congrArg Prod.snd h)
      obtain ⟨hc1, ha1, hs1, hB1⟩ := Classical.choose_spec (Classical.choose_spec g₁.2)
      obtain ⟨_, ha2, hs2, hB2⟩ := Classical.choose_spec (Classical.choose_spec g₂.2)
      have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
        g₁.1.injective (by rw [perm_apply_inv_self, ha1, perm_apply_inv_self, perm_apply_inv_self])
      have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2).symm a • (g₁.1)⁻¹ x := fun a x =>
        g₁.1.injective (by rw [perm_apply_inv_self, hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self])
      have hg1_inv_B : ∀ x y, Bform ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
          (Classical.choose g₁.2).symm (Classical.choose (Classical.choose_spec g₁.2))⁻¹ *
            (Classical.choose g₁.2).symm (Bform x y) := fun x y => by
        have h' := hB1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y); simp only [perm_apply_inv_self] at h'
        rw [h', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]
      refine ⟨{ toEquiv := (g₁⁻¹ * g₂).1
                map_add' := fun x y => by
                  change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
                  rw [ha2, hg1_inv_add]
                map_smul' := fun a x => by
                  change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
                  rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }, fun x y => ?_, rfl⟩
      change Bform ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = Bform x y
      rw [hg1_inv_B, hB2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have hcard : Nat.card ((K ≃+* K) × Kˣ) = dQ * (p ^ dQ - 1) := by
    rw [Nat.card_prod, card_ringAut_galoisField p (by omega), Nat.card_eq_fintype_card,
      Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)]
  rwa [hcard] at h1

lemma c2_card_GammaUV_le_mul_SUV {p dQ a₀ : ℕ} [Fact p.Prime] (hdQ : 1 ≤ dQ)
    (H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ) :
    Nat.card (GammaUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H) ≤
      dQ * (p ^ dQ - 1) ^ 2 * Nat.card (SUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H) := by
  classical
  let K := GaloisField p dQ; let V := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  have hGU_le : GUV K V H ≤ GammaUV K V H := by
    rintro g ⟨L, rfl, hH⟩
    exact ⟨⟨RingEquiv.refl K, fun x y => L.map_add x y, fun a x => L.map_smul a x⟩,
      RingEquiv.refl K, 1, one_ne_zero, fun a x => L.map_smul a x, fun x y => by simpa using hH x y⟩
  have h1 := c2_card_le_mul_of_witness (GammaUV K V H) (GUV K V H) hGU_le
    (fun g => (Classical.choose g.2.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
        (Classical.choose_spec (Classical.choose_spec g.2.2)).1))
    (fun g₁ g₂ h => by
      have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
      have hc : Classical.choose (Classical.choose_spec g₁.2.2) = Classical.choose (Classical.choose_spec g₂.2.2) :=
        congrArg Units.val (congrArg Prod.snd h)
      obtain ⟨hc1, hs1, hH1⟩ := Classical.choose_spec (Classical.choose_spec g₁.2.2)
      obtain ⟨_, hs2, hH2⟩ := Classical.choose_spec (Classical.choose_spec g₂.2.2)
      obtain ⟨_, ha1, _⟩ := g₁.2.1; obtain ⟨_, ha2, _⟩ := g₂.2.1
      have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
        g₁.1.injective (by rw [perm_apply_inv_self, ha1, perm_apply_inv_self, perm_apply_inv_self])
      have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x := fun a x =>
        g₁.1.injective (by rw [perm_apply_inv_self, hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self])
      have hg1_inv_H : ∀ x y, H ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
          (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
            (Classical.choose g₁.2.2).symm (H x y) := fun x y => by
        have h' := hH1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y); simp only [perm_apply_inv_self] at h'
        rw [h', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]
      refine ⟨{ toEquiv := (g₁⁻¹ * g₂).1
                map_add' := fun x y => by
                  change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
                  rw [ha2, hg1_inv_add]
                map_smul' := fun a x => by
                  change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
                  rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }, rfl, fun x y => ?_⟩
      change H ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = H x y
      rw [hg1_inv_H, hH2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have h2 : Nat.card (GUV K V H) ≤ Nat.card Kˣ * Nat.card (SUV K V H) :=
    c2_card_le_mul_of_witness (GUV K V H) (SUV K V H) inf_le_left
      (fun g => LinearEquiv.det (Classical.choose g.2))
      (fun g₁ g₂ hdet => by
        let L₁ := Classical.choose g₁.2; let L₂ := Classical.choose g₂.2
        have hL1 := Classical.choose_spec g₁.2; have hL2 := Classical.choose_spec g₂.2
        have hd : LinearMap.det (L₁ : V →ₗ[K] V) = LinearMap.det (L₂ : V →ₗ[K] V) := by
          simpa [LinearEquiv.coe_det] using congrArg Units.val hdet
        refine ⟨⟨L₂.trans L₁.symm, ?_, fun x y => by
            have h1 := hL1.2 (L₁.symm (L₂ x)) (L₁.symm (L₂ y))
            rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hL2.2] at h1
            exact h1.symm⟩,
          ⟨L₂.trans L₁.symm, ?_, ?_⟩⟩
        · exact Equiv.ext fun x => by change (g₁.1)⁻¹ (g₂.1 x) = L₁.symm (L₂ x); rw [hL1.1, hL2.1]; rfl
        · change LinearEquiv.det (L₂.trans L₁.symm) = 1
          apply Units.ext
          rw [LinearEquiv.coe_det,
            show (L₂.trans L₁.symm : V →ₗ[K] V) = (L₁.symm : V →ₗ[K] V).comp (L₂ : V →ₗ[K] V) from rfl,
            LinearMap.det_comp, ← hd]
          have h1' : LinearMap.det ((L₁.symm : V →ₗ[K] V).comp (L₁ : V →ₗ[K] V)) = 1 := by
            have hc : (L₁.symm : V →ₗ[K] V).comp (L₁ : V →ₗ[K] V) = LinearMap.id := by ext x; simp
            rw [hc, LinearMap.det_id]
          rwa [LinearMap.det_comp] at h1'
        · exact Equiv.ext fun x => by change L₁.symm (L₂ x) = (g₁.1)⁻¹ (g₂.1 x); rw [hL1.1, hL2.1]; rfl)
  have hcard1 : Nat.card ((K ≃+* K) × Kˣ) = dQ * (p ^ dQ - 1) := by
    rw [Nat.card_prod, card_ringAut_galoisField p (by omega), Nat.card_eq_fintype_card,
      Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)]
  have hcard2 : Nat.card Kˣ = p ^ dQ - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)]
  calc Nat.card (GammaUV K V H) ≤ Nat.card ((K ≃+* K) × Kˣ) * Nat.card (GUV K V H) := h1
    _ ≤ (dQ * (p ^ dQ - 1)) * (Nat.card Kˣ * Nat.card (SUV K V H)) := by rw [hcard1]; exact Nat.mul_le_mul_left _ h2
    _ = dQ * (p ^ dQ - 1) ^ 2 * Nat.card (SUV K V H) := by rw [hcard2]; ring

lemma c2_card_GammaOV_le_mul_OmegaV (hTrans : ClassicalPolarGeneration)
    {p dQ a₀ : ℕ} [Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 5 ≤ a₀)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Nat.card (GammaOV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q) ≤
      4 * dQ * (p ^ dQ - 1) * Nat.card (OmegaV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) Q) := by
  classical
  let K := GaloisField p dQ; let V := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  have hGO_le : GOV K V Q ≤ GammaOV K V Q := by
    rintro g ⟨L, rfl, hQ⟩
    exact ⟨⟨RingEquiv.refl K, fun x y => L.map_add x y, fun a x => L.map_smul a x⟩,
      RingEquiv.refl K, 1, one_ne_zero, fun a x => L.map_smul a x, fun x => by simpa using hQ x⟩
  have h1 := c2_card_le_mul_of_witness (GammaOV K V Q) (GOV K V Q) hGO_le
    (fun g => (Classical.choose g.2.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
        (Classical.choose_spec (Classical.choose_spec g.2.2)).1))
    (fun g₁ g₂ h => by
      have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
      have hc : Classical.choose (Classical.choose_spec g₁.2.2) = Classical.choose (Classical.choose_spec g₂.2.2) :=
        congrArg Units.val (congrArg Prod.snd h)
      obtain ⟨hc1, hs1, hQ1⟩ := Classical.choose_spec (Classical.choose_spec g₁.2.2)
      obtain ⟨_, hs2, hQ2⟩ := Classical.choose_spec (Classical.choose_spec g₂.2.2)
      obtain ⟨_, ha1, _⟩ := g₁.2.1; obtain ⟨_, ha2, _⟩ := g₂.2.1
      have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
        g₁.1.injective (by rw [perm_apply_inv_self, ha1, perm_apply_inv_self, perm_apply_inv_self])
      have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x := fun a x =>
        g₁.1.injective (by rw [perm_apply_inv_self, hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self])
      have hg1_inv_Q : ∀ x, Q ((g₁.1)⁻¹ x) =
          (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
            (Classical.choose g₁.2.2).symm (Q x) := fun x => by
        have h' := hQ1 ((g₁.1)⁻¹ x); simp only [perm_apply_inv_self] at h'
        rw [h', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul]
      refine ⟨{ toEquiv := (g₁⁻¹ * g₂).1
                map_add' := fun x y => by
                  change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
                  rw [ha2, hg1_inv_add]
                map_smul' := fun a x => by
                  change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
                  rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }, rfl, fun x => ?_⟩
      change Q ((g₁.1)⁻¹ (g₂.1 x)) = Q x
      rw [hg1_inv_Q, hQ2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have hOm_le_SO : OmegaV K V Q ≤ SOV K V Q := by
    rw [OmegaV, Subgroup.commutator_le]; intro a ha b hb; rw [commutatorElement_def]
    exact (SOV K V Q).mul_mem ((SOV K V Q).mul_mem ((SOV K V Q).mul_mem ha hb) ((SOV K V Q).inv_mem ha))
      ((SOV K V Q).inv_mem hb)
  have hSO_le_GO : SOV K V Q ≤ GOV K V Q := inf_le_left
  have hOm_le_GO : OmegaV K V Q ≤ GOV K V Q := hOm_le_SO.trans hSO_le_GO
  have hGO_idx : Nat.card (GOV K V Q) ≤ 4 * Nat.card (OmegaV K V Q) := by
    obtain ⟨_, _, _, _, h2, hodd⟩ := hTrans.2 p dQ a₀ Q hdQ ha0 hQnd
    have hcard_sub : ∀ H₀ G₀ : Subgroup (Perm V), H₀ ≤ G₀ → Nat.card (H₀.subgroupOf G₀) = Nat.card H₀ := fun H₀ G₀ hHG =>
      Nat.card_congr (Equiv.ofBijective (fun x : H₀.subgroupOf G₀ => (⟨x.1.1, x.2⟩ : H₀))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : H₀ => z.1) h)),
         fun ⟨g, hg⟩ => ⟨⟨⟨g, hHG hg⟩, hg⟩, rfl⟩⟩)
    by_cases hp2 : p = 2
    · obtain ⟨hidx2, _⟩ := h2 hp2
      have hmul := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (GOV K V Q))
      rw [hidx2, hcard_sub _ _ hOm_le_GO] at hmul; omega
    · obtain ⟨hidx_so, hidx_om, _⟩ := hodd hp2
      have hmul1 := Subgroup.index_mul_card ((SOV K V Q).subgroupOf (GOV K V Q))
      have hmul2 := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (SOV K V Q))
      rw [hidx_so, hcard_sub _ _ hSO_le_GO] at hmul1
      rw [hidx_om, hcard_sub _ _ hOm_le_SO] at hmul2
      omega
  have hcard1 : Nat.card ((K ≃+* K) × Kˣ) = dQ * (p ^ dQ - 1) := by
    rw [Nat.card_prod, card_ringAut_galoisField p (by omega), Nat.card_eq_fintype_card,
      Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)]
  calc Nat.card (GammaOV K V Q) ≤ Nat.card ((K ≃+* K) × Kˣ) * Nat.card (GOV K V Q) := h1
    _ ≤ (dQ * (p ^ dQ - 1)) * (4 * Nat.card (OmegaV K V Q)) := by rw [hcard1]; exact Nat.mul_le_mul_left _ hGO_idx
    _ = 4 * dQ * (p ^ dQ - 1) * Nat.card (OmegaV K V Q) := by ring

/-! ### Section 2: Unified projective-to-linear tensor lifting `PX ≤ H_A ⇒ X ⊗ 1 ⊴ G₀'` -/

lemma c2_lift_X_to_G0 {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hdQ : 1 ≤ dQ) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {G₀' : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))}
    (hG₀'_big : (p ^ dQ) ^ (7 * a₀ * b) < Nat.card G₀')
    (hG₀'_add : letI := alg; ∀ g ∈ G₀', ∀ t₁ t₂, (g : Perm _) (t₁ + t₂) = g t₁ + g t₂)
    (hsplit : letI := alg; ∀ g ∈ G₀',
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (ρA : G₀' →* Perm (ℙ (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)))
    (ρB : G₀' →* Perm (ℙ (GaloisField p f₀) (Fin b → GaloisField p f₀)))
    (hcompat : letI := alg; letI : NeZero a₀ := ⟨by omega⟩; letI : NeZero b := ⟨by omega⟩;
      ∀ (g : G₀') (gA : Perm (Fin a₀ → GaloisField p dQ))
      (gB : Perm (Fin b → GaloisField p f₀))
      (hgA : gA ∈ GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
      (hgB : gB ∈ GammaL (GaloisField p f₀) (Fin b → GaloisField p f₀)),
      (∀ u w, (g.1 : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) →
      ρA g = projHom (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) ⟨gA, hgA⟩ ∧
      ρB g = projHom (GaloisField p f₀) (Fin b → GaloisField p f₀) ⟨gB, hgB⟩)
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    (hX_SL : X ≤ SLV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hX_perf : ⁅X, X⁆ = X)
    (hX_norm : ∀ g ∈ G₀', ∀ (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
      (∀ u w, (letI := alg; (g : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)) →
      ∀ x ∈ X, gA * x * gA⁻¹ ∈ X)
    (hPX_le : letI : NeZero a₀ := ⟨by omega⟩;
      (X.subgroupOf (GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))).map
      (projHom (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) ≤ ρA.range)
    (hPX_simp : letI : NeZero a₀ := ⟨by omega⟩;
      IsSimpleGroup ((X.subgroupOf (GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))).map
      (projHom (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))))
    (hGA_idx : letI : NeZero a₀ := ⟨by omega⟩;
      Nat.card ((ρA.range.comap (projHom (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))).map
      (GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)).subtype) <
      (p ^ dQ) ^ 6 * Nat.card ((X.subgroupOf (GammaL (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))).map
        (projHom (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)))) :
    letI := alg
    ∃ Xtilde : Subgroup (Perm (TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))),
      Xtilde ≤ G₀' ∧ (Xtilde.subgroupOf G₀').Normal ∧
      ∃ ψ : X →* Xtilde, Function.Bijective ψ ∧
        ∀ (x : X) (u : Fin a₀ → GaloisField p dQ) (w : Fin b → GaloisField p f₀),
          (ψ x : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = ((x : Perm _) u) ⊗ₜ[GaloisField p f₀] w := by
  classical
  letI := alg
  letI : NeZero a₀ := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  let H_A := ρA.range
  let G_A := (H_A.comap (projHom K_Q A)).map (GammaL K_Q A).subtype
  let H_X := (X.subgroupOf (GammaL K_Q A)).map (projHom K_Q A)
  -- Step 1: `Nat.card (PGammaL K_q B) < Nat.card H_X`
  have hG₀'_le : Nat.card G₀' ≤ Nat.card G_A * Nat.card (PGammaL K_q B) := by
    -- Map `g ∈ G₀'` to `(gA, ρB g)` modulo `K_q^×`: actually `g ↦ (gA, ρB g)` is injective once we pick `gA` with `gB` normalized!
    have hρB_le : ρB.range ≤ PGammaL K_q B := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htmul⟩ := hsplit g.1 g.2
      have hB := (hcompat g gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htmul).2
      rw [hB, PGammaL_eq_range]; exact ⟨⟨gB, ⟨σB, haB, hsB⟩⟩, rfl⟩
    have hkerB_le_GA : Nat.card ρB.ker ≤ Nat.card G_A := by
      -- Map `k ∈ ρB.ker` to the unique `gA ∈ G_A` with `k(u ⊗ w) = gA u ⊗ w`!
      have hexA : ∀ k : ρB.ker, ∃ gA : G_A, ∀ u w, (k.1.1 : Perm _) (u ⊗ₜ[K_q] w) = gA.1 u ⊗ₜ[K_q] w := by
        intro k
        obtain ⟨σ, σB, gA, gB, hσc, haA, hsA, haB, hsB, htmul⟩ := hsplit k.1.1 k.1.2
        have hcomp := hcompat k.1 gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htmul
        have hB1 : projHom K_q B ⟨gB, ⟨σB, haB, hsB⟩⟩ = 1 := hcomp.2.symm.trans k.2
        have hker_sc := gammaL_ker_projHom_eq_scalars (K := K_q) (V := B) (by rw [Module.finrank_fin_fun]; omega)
        have hgB_sc : (⟨gB, ⟨σB, haB, hsB⟩⟩ : GammaL K_q B) ∈ (projHom K_q B).ker := hB1
        rw [hker_sc] at hgB_sc
        obtain ⟨c, hc⟩ := hgB_sc
        have hgB_eq : ∀ w, gB w = c.1 • w := fun w => congrFun (congrArg DFunLike.coe (congrArg Subtype.val hc.symm)) w
        -- Absorb `c.1 ∈ K_q^×` into `gA`
        let scA : Perm A :=
          { toFun := fun u => algebraMap K_q K_Q c.1 • u
            invFun := fun u => (algebraMap K_q K_Q c.1)⁻¹ • u
            left_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero _).2 c.ne_zero), one_smul]
            right_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ ((map_ne_zero _).2 c.ne_zero), one_smul] }
        let gA_abs : Perm A := scA * gA
        have hgA_abs_gam : gA_abs ∈ GammaL K_Q A :=
          ⟨σ, fun u₁ u₂ => by change scA (gA (u₁ + u₂)) = scA (gA u₁) + scA (gA u₂); simp [scA, haA, smul_add],
            fun r u => by change scA (gA (r • u)) = σ r • scA (gA u); simp only [scA, hsA, Equiv.coe_fn_mk, smul_smul, mul_comm]⟩
        have htmul' : ∀ u w, (k.1.1 : Perm _) (u ⊗ₜ[K_q] w) = gA_abs u ⊗ₜ[K_q] w := fun u w => by
          have hsm : c.1 • gA u = algebraMap K_q K_Q c.1 • gA u := Algebra.smul_def _ _
          rw [htmul, hgB_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hsm]; rfl
        have hgA_in_GA : gA_abs ∈ G_A := by
          refine ⟨⟨gA_abs, hgA_abs_gam⟩, ?_, rfl⟩
          change projHom K_Q A ⟨gA_abs, hgA_abs_gam⟩ ∈ H_A
          have hcomp' := (hcompat k.1 gA_abs 1 hgA_abs_gam (GammaL K_q B).one_mem htmul').1
          exact ⟨k.1, hcomp'⟩
        exact ⟨⟨gA_abs, hgA_in_GA⟩, htmul'⟩
      refine Nat.card_le_card_of_injective (fun k => Classical.choose (hexA k)) fun k₁ k₂ h => ?_
      have h1 := Classical.choose_spec (hexA k₁); have h2 := Classical.choose_spec (hexA k₂)
      dsimp only at h; rw [h] at h1
      refine Subtype.ext (Subtype.ext (Equiv.ext fun t => ?_))
      induction t using TensorProduct.induction_on with
      | zero =>
        have hz : ∀ g ∈ G₀', (g : Perm _) 0 = 0 := fun g hg => by
          obtain ⟨_, _, gA, gB, _, haA, _, _, _, htm⟩ := hsplit g hg
          have hgA0 : gA 0 = 0 := by
            have h0 := haA 0 0; rw [add_zero] at h0
            exact add_left_cancel (a := gA 0) (by rw [add_zero]; exact h0.symm)
          have := htm 0 0; simpa [hgA0] using this
        rw [hz k₁.1.1 k₁.1.2, hz k₂.1.1 k₂.1.2]
      | tmul u w => rw [h1 u w, h2 u w]
      | add x y ihx ihy =>
        rw [hG₀'_add k₁.1.1 k₁.1.2, hG₀'_add k₂.1.1 k₂.1.2, ihx, ihy]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ρB.ker
    have hquot : Nat.card (G₀' ⧸ ρB.ker) = Nat.card ρB.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ρB).toEquiv
    have hrange_le : Nat.card ρB.range ≤ Nat.card (PGammaL K_q B) :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hρB_le) (Subgroup.inclusion_injective hρB_le)
    rw [hmul, hquot, mul_comm]; exact Nat.mul_le_mul hkerB_le_GA hrange_le
  -- Check `Nat.card (PGammaL K_q B) < Nat.card H_X`
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hPG_lt : Nat.card (PGammaL K_q B) < (p ^ f₀) ^ (b * b) := card_PGammaL_lt_pow hf0 hb
  have hq_le_Q : p ^ f₀ ≤ p ^ dQ := Nat.pow_le_pow_right hp.out.pos hfdQ
  have hPG_lt_Q : Nat.card (PGammaL K_q B) < (p ^ dQ) ^ (b * b) :=
    lt_of_lt_of_le hPG_lt (Nat.pow_le_pow_left hq_le_Q _)
  have hB_bound : Nat.card (PGammaL K_q B) < Nat.card H_X := by
    have hexp : 6 + (b * b + b * b) ≤ 7 * a₀ * b := by
      have hb2 : b * b ≤ a₀ * b := by nlinarith
      nlinarith
    have hpow : (p ^ dQ) ^ 6 * (Nat.card (PGammaL K_q B) * Nat.card (PGammaL K_q B)) ≤ (p ^ dQ) ^ (7 * a₀ * b) := by
      calc (p ^ dQ) ^ 6 * (Nat.card (PGammaL K_q B) * Nat.card (PGammaL K_q B))
          ≤ (p ^ dQ) ^ 6 * ((p ^ dQ) ^ (b * b) * (p ^ dQ) ^ (b * b)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hPG_lt_Q.le hPG_lt_Q.le)
        _ = (p ^ dQ) ^ (6 + (b * b + b * b)) := by rw [← pow_add, ← pow_add]
        _ ≤ (p ^ dQ) ^ (7 * a₀ * b) := Nat.pow_le_pow_right (by omega) hexp
    have hmul : (p ^ dQ) ^ 6 * Nat.card (PGammaL K_q B) * Nat.card (PGammaL K_q B) <
        (p ^ dQ) ^ 6 * Nat.card (PGammaL K_q B) * Nat.card H_X := by
      calc (p ^ dQ) ^ 6 * Nat.card (PGammaL K_q B) * Nat.card (PGammaL K_q B)
          = (p ^ dQ) ^ 6 * (Nat.card (PGammaL K_q B) * Nat.card (PGammaL K_q B)) := by ring
        _ ≤ (p ^ dQ) ^ (7 * a₀ * b) := hpow
        _ < Nat.card G₀' := hG₀'_big
        _ ≤ Nat.card G_A * Nat.card (PGammaL K_q B) := hG₀'_le
        _ < ((p ^ dQ) ^ 6 * Nat.card H_X) * Nat.card (PGammaL K_q B) :=
            Nat.mul_lt_mul_of_pos_right hGA_idx Nat.card_pos
        _ = (p ^ dQ) ^ 6 * Nat.card (PGammaL K_q B) * Nat.card H_X := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Step 2: `H_X ≤ ρA(ker ρB)` via simplicity of `H_X`
  let K_B := ρB.ker
  let H_AK : Subgroup (Perm (ℙ K_Q A)) := K_B.map ρA
  have hH_AK_norm : (H_AK.subgroupOf H_A).Normal := by
    have hKB_norm : K_B.Normal := MonoidHom.normal_ker ρB
    refine ⟨fun ⟨x, hxA⟩ hxAK ⟨y, hyA⟩ => ?_⟩
    change y * x * y⁻¹ ∈ H_AK
    obtain ⟨k, hkB, rfl⟩ := hxAK
    obtain ⟨g, rfl⟩ := hyA
    exact ⟨g * k * g⁻¹, hKB_norm.conj_mem k hkB g, by simp⟩
  have hHA_idx : Nat.card (H_A ⧸ H_AK.subgroupOf H_A) ≤ Nat.card (PGammaL K_q B) := by
    have hρB_le : ρB.range ≤ PGammaL K_q B := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htmul⟩ := hsplit g.1 g.2
      rw [(hcompat g gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htmul).2, PGammaL_eq_range]
      exact ⟨⟨gB, ⟨σB, haB, hsB⟩⟩, rfl⟩
    let ψ_B : H_A → PGammaL K_q B := fun p =>
      ⟨ρB (Classical.choose p.2), hρB_le ⟨Classical.choose p.2, rfl⟩⟩
    refine Nat.card_le_card_of_injective (fun q => ψ_B (Quotient.out q)) fun q₁ q₂ h => ?_
    let g₁ := Classical.choose (Quotient.out q₁).2
    let g₂ := Classical.choose (Quotient.out q₂).2
    have h1 : ρA g₁ = (Quotient.out q₁).1 := Classical.choose_spec (Quotient.out q₁).2
    have h2 : ρA g₂ = (Quotient.out q₂).1 := Classical.choose_spec (Quotient.out q₂).2
    have hB12 : g₁⁻¹ * g₂ ∈ K_B := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have hBeq : ρB g₁ = ρB g₂ := congrArg Subtype.val h
      rw [hBeq, inv_mul_cancel]
    have hA12 : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ H_AK.subgroupOf H_A := by
      change (Quotient.out q₁).1⁻¹ * (Quotient.out q₂).1 ∈ H_AK
      exact ⟨g₁⁻¹ * g₂, hB12, by rw [map_mul, map_inv, h1, h2]⟩
    calc q₁ = ⟦Quotient.out q₁⟧ := (Quotient.out_eq q₁).symm
      _ = ⟦Quotient.out q₂⟧ := Quotient.sound (QuotientGroup.leftRel_apply.2 hA12)
      _ = q₂ := Quotient.out_eq q₂
  have hHX_le_HAK : H_X ≤ H_AK := by
    let N_int : Subgroup H_X := (H_AK ⊓ H_X).subgroupOf H_X
    have hN_int_norm : N_int.Normal := ⟨fun ⟨x, hx⟩ hnx ⟨y, hy⟩ => by
      change (y * x * y⁻¹) ∈ H_AK ∧ (y * x * y⁻¹) ∈ H_X
      exact ⟨hH_AK_norm.conj_mem ⟨x, hPX_le hx⟩ hnx.1 ⟨y, hPX_le hy⟩,
        H_X.mul_mem (H_X.mul_mem hy hx) (H_X.inv_mem hy)⟩⟩
    letI : IsSimpleGroup H_X := hPX_simp
    rcases hN_int_norm.eq_bot_or_eq_top with hbot | htop
    · exfalso
      have hcard_int : Nat.card (H_X ⧸ N_int) = Nat.card H_X := by
        have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup N_int
        have hc1 : Nat.card N_int = 1 := by
          rw [hbot]; exact Nat.card_eq_one_iff_unique.2
            ⟨⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩, ⟨1⟩⟩
        rw [hc1, mul_one] at hkm; exact hkm.symm
      have hinj_q : Nat.card (H_X ⧸ N_int) ≤ Nat.card (H_A ⧸ H_AK.subgroupOf H_A) := by
        refine Nat.card_le_card_of_injective
          (fun q => (⟦⟨(Quotient.out q).1, hPX_le (Quotient.out q).2⟩⟧ : H_A ⧸ H_AK.subgroupOf H_A))
          fun q₁ q₂ h => ?_
        have h' : (⟨(Quotient.out q₁).1, hPX_le (Quotient.out q₁).2⟩ : H_A)⁻¹ *
            ⟨(Quotient.out q₂).1, hPX_le (Quotient.out q₂).2⟩ ∈ H_AK.subgroupOf H_A :=
          QuotientGroup.eq.1 h
        have hmem_N : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ N_int :=
          ⟨h', H_X.mul_mem (H_X.inv_mem (Quotient.out q₁).2) (Quotient.out q₂).2⟩
        calc q₁ = ⟦Quotient.out q₁⟧ := (Quotient.out_eq q₁).symm
          _ = ⟦Quotient.out q₂⟧ := Quotient.sound (QuotientGroup.leftRel_apply.2 hmem_N)
          _ = q₂ := Quotient.out_eq q₂
      omega
    · intro x hx; have : (⟨x, hx⟩ : H_X) ∈ N_int := by rw [htop]; trivial
      exact this.1
  -- Step 3: Lift every `x ∈ X = [X, X]` to `x ⊗ id_B ∈ G₀'` via commutators in `K_B`!
  have hX_gam : X ≤ GammaL K_Q A := hX_SL.trans ((SLV_le_GLV K_Q A).trans (GLV_le_GammaL K_Q A))
  have hl_lift_scalar : ∀ x ∈ X, ∃ (k : G₀') (c : K_Qˣ), ∀ u w,
      (k.1 : Perm _) (u ⊗ₜ[K_q] w) = (c.1 • x u) ⊗ₜ[K_q] w := by
    intro x hx
    have hpx : projHom K_Q A ⟨x, hX_gam hx⟩ ∈ H_AK := hHX_le_HAK ⟨⟨x, hX_gam hx⟩, hx, rfl⟩
    obtain ⟨k, hkB, hkA⟩ := hpx
    obtain ⟨σ, σB, gA, gB, _, haA, hsA, haB, hsB, htmul⟩ := hsplit k.1 k.2
    have hcomp := hcompat k gA gB ⟨σ, haA, hsA⟩ ⟨σB, haB, hsB⟩ htmul
    have hker_B := gammaL_ker_projHom_eq_scalars (K := K_q) (V := B) (by rw [Module.finrank_fin_fun]; omega)
    have hgB_ker : (⟨gB, ⟨σB, haB, hsB⟩⟩ : GammaL K_q B) ∈ (projHom K_q B).ker := hcomp.2.symm.trans hkB
    rw [hker_B] at hgB_ker
    obtain ⟨cB, hcB⟩ := hgB_ker
    have hgB_eq : ∀ w, gB w = cB.1 • w := fun w => congrFun (congrArg DFunLike.coe (congrArg Subtype.val hcB.symm)) w
    have hker_A := gammaL_ker_projHom_eq_scalars (K := K_Q) (V := A) (by rw [Module.finrank_fin_fun]; omega)
    have hgA_ker : (⟨gA, ⟨σ, haA, hsA⟩⟩ * (⟨x, hX_gam hx⟩ : GammaL K_Q A)⁻¹ : GammaL K_Q A) ∈ (projHom K_Q A).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← hcomp.1, hkA, mul_inv_cancel]
    rw [hker_A] at hgA_ker
    obtain ⟨cA, hcA⟩ := hgA_ker
    have hgA_eq : ∀ u, gA u = cA.1 • x u := fun u => by
      have h1 : (gA * x⁻¹) (x u) = cA.1 • x u :=
        congrFun (congrArg DFunLike.coe (congrArg Subtype.val hcA.symm)) (x u)
      change gA (x.symm (x u)) = cA.1 • x u at h1
      rwa [x.symm_apply_apply] at h1
    let cTot : K_Qˣ := Units.mk0 (algebraMap K_q K_Q cB.1 * cA.1)
      (mul_ne_zero ((map_ne_zero _).2 cB.ne_zero) cA.ne_zero)
    refine ⟨k, cTot, fun u w => ?_⟩
    have hsm : cB.1 • (cA.1 • x u) = algebraMap K_q K_Q cB.1 • (cA.1 • x u) := Algebra.smul_def _ _
    rw [htmul, hgA_eq, hgB_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hsm, smul_smul]; rfl
  -- Define `Xtilde` as `{g ∈ G₀' | ∃ x ∈ X, ∀ u w, g(u ⊗ w) = x u ⊗ w}`
  let Xtilde : Subgroup (Perm (TensorProduct K_q A B)) :=
    { carrier := {g | g ∈ G₀' ∧ ∃ x ∈ X, ∀ u w, g (u ⊗ₜ[K_q] w) = x u ⊗ₜ[K_q] w}
      one_mem' := ⟨G₀'.one_mem, 1, X.one_mem, fun _ _ => rfl⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨hg₁, x₁, hx₁, h₁⟩ ⟨hg₂, x₂, hx₂, h₂⟩
        exact ⟨G₀'.mul_mem hg₁ hg₂, x₁ * x₂, X.mul_mem hx₁ hx₂, fun u w => by
          rw [Perm.mul_apply, h₂, h₁]; rfl⟩
      inv_mem' := by
        rintro g ⟨hg, x, hx, h⟩
        refine ⟨G₀'.inv_mem hg, x⁻¹, X.inv_mem hx, fun u w => g.injective ?_⟩
        rw [perm_apply_inv_self, h, perm_apply_inv_self] }
  have hXtilde_le : Xtilde ≤ G₀' := fun _ h => h.1
  have hXtilde_norm : (Xtilde.subgroupOf G₀').Normal := by
    refine ⟨fun ⟨t, ht⟩ htx ⟨g, hg⟩ => ?_⟩
    rcases htx with ⟨_, x, hx, htx⟩
    change g * t * g⁻¹ ∈ Xtilde
    obtain ⟨_, _, gA, gB, _, _, _, _, _, hgt⟩ := hsplit g hg
    refine ⟨G₀'.mul_mem (G₀'.mul_mem hg ht) (G₀'.inv_mem hg), gA * x * gA⁻¹, hX_norm g hg gA gB hgt x hx, fun u w => ?_⟩
    have htx' : ∀ u w, t (u ⊗ₜ[K_q] w) = x u ⊗ₜ[K_q] w := htx
    have hginv : g⁻¹ (u ⊗ₜ[K_q] w) = gA⁻¹ u ⊗ₜ[K_q] gB⁻¹ w :=
      g.injective (by rw [perm_apply_inv_self, hgt, perm_apply_inv_self, perm_apply_inv_self])
    rw [Perm.mul_apply, Perm.mul_apply, hginv, htx', hgt, perm_apply_inv_self, Perm.mul_apply, Perm.mul_apply]
  -- Show EVERY `x ∈ X` has a unique `g ∈ Xtilde` realizing `x ⊗ id_B` (using `⁅X, X⁆ = X`!)
  have hX_in_Xtilde : ∀ x ∈ X, ∃ g : Xtilde, ∀ u w, (g.1 : Perm _) (u ⊗ₜ[K_q] w) = x u ⊗ₜ[K_q] w := by
    -- The set `{x ∈ X | ∃ g ∈ Xtilde, ∀ u w, g(u ⊗ w) = x u ⊗ w}` is a subgroup containing `[X, X] = X`!
    let Good : Subgroup (Perm A) :=
      { carrier := {x | x ∈ X ∧ ∃ g ∈ G₀', ∀ u w, g (u ⊗ₜ[K_q] w) = x u ⊗ₜ[K_q] w}
        one_mem' := ⟨X.one_mem, 1, G₀'.one_mem, fun _ _ => rfl⟩
        mul_mem' := by
          rintro x₁ x₂ ⟨hx₁, g₁, hg₁, h₁⟩ ⟨hx₂, g₂, hg₂, h₂⟩
          exact ⟨X.mul_mem hx₁ hx₂, g₁ * g₂, G₀'.mul_mem hg₁ hg₂, fun u w => by
            rw [Perm.mul_apply, h₂, h₁]; rfl⟩
        inv_mem' := by
          rintro x ⟨hx, g, hg, h⟩
          exact ⟨X.inv_mem hx, g⁻¹, G₀'.inv_mem hg, fun u w => g.injective (by rw [perm_apply_inv_self, h, perm_apply_inv_self])⟩ }
    have hcomm_good : ⁅X, X⁆ ≤ Good := by
      rw [Subgroup.commutator_le]
      intro x₁ hx₁ x₂ hx₂
      obtain ⟨k₁, c₁, hk₁⟩ := hl_lift_scalar x₁ hx₁
      obtain ⟨k₂, c₂, hk₂⟩ := hl_lift_scalar x₂ hx₂
      have hx1_lin : ∀ (r : K_Q) u, x₁ (r • u) = r • x₁ u := by
        obtain ⟨L, hL⟩ := SLV_le_GLV K_Q A (hX_SL hx₁); intro r u; rw [← hL]; exact L.map_smul r u
      have hx2_lin : ∀ (r : K_Q) u, x₂ (r • u) = r • x₂ u := by
        obtain ⟨L, hL⟩ := SLV_le_GLV K_Q A (hX_SL hx₂); intro r u; rw [← hL]; exact L.map_smul r u
      have hx1_inv_lin : ∀ (r : K_Q) u, x₁⁻¹ (r • u) = r • x₁⁻¹ u := fun r u =>
        x₁.injective (by rw [perm_apply_inv_self, hx1_lin, perm_apply_inv_self])
      have hx2_inv_lin : ∀ (r : K_Q) u, x₂⁻¹ (r • u) = r • x₂⁻¹ u := fun r u =>
        x₂.injective (by rw [perm_apply_inv_self, hx2_lin, perm_apply_inv_self])
      have hk1_inv : ∀ u w, (k₁.1⁻¹ : Perm _) (u ⊗ₜ[K_q] w) = (c₁.1⁻¹ • x₁⁻¹ u) ⊗ₜ[K_q] w := fun u w =>
        k₁.1.injective (by rw [perm_apply_inv_self, hk₁, hx1_lin, smul_smul, mul_inv_cancel₀ c₁.ne_zero,
          one_smul, perm_apply_inv_self])
      have hk2_inv : ∀ u w, (k₂.1⁻¹ : Perm _) (u ⊗ₜ[K_q] w) = (c₂.1⁻¹ • x₂⁻¹ u) ⊗ₜ[K_q] w := fun u w =>
        k₂.1.injective (by rw [perm_apply_inv_self, hk₂, hx2_lin, smul_smul, mul_inv_cancel₀ c₂.ne_zero,
          one_smul, perm_apply_inv_self])
      rw [commutatorElement_def]
      refine ⟨X.mul_mem (X.mul_mem (X.mul_mem hx₁ hx₂) (X.inv_mem hx₁)) (X.inv_mem hx₂),
        k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹, G₀'.mul_mem (G₀'.mul_mem (G₀'.mul_mem k₁.2 k₂.2) (G₀'.inv_mem k₁.2)) (G₀'.inv_mem k₂.2), fun u w => ?_⟩
      simp only [Perm.mul_apply, hk2_inv, hk1_inv, hk₂, hk₁,
        hx1_inv_lin, hx2_lin, hx1_lin, smul_smul]
      congr 1
      have hsc : c₁.1 * (c₂.1 * (c₁.1⁻¹ * c₂.1⁻¹)) = 1 := by field_simp [c₁.ne_zero, c₂.ne_zero]
      rw [hsc, one_smul]
    rw [hX_perf] at hcomm_good
    intro x hx
    obtain ⟨_, g, hg, hgx⟩ := hcomm_good hx
    exact ⟨⟨g, hg, x, hx, hgx⟩, hgx⟩
  -- Agreement on pure tensors determines any element of `G₀'` uniquely (by `hG₀'_add`)
  have hg_zero : ∀ g ∈ G₀', (g : Perm _) 0 = 0 := fun g hg => by
    have h0 := hG₀'_add g hg 0 0
    rw [add_zero] at h0; exact add_left_cancel (a := (g : Perm _) 0) (by rw [add_zero]; exact h0.symm)
  have hg_eq_of_tmul : ∀ {g₁ g₂ : Perm (TensorProduct K_q A B)}, g₁ ∈ G₀' → g₂ ∈ G₀' →
      (∀ u w, g₁ (u ⊗ₜ[K_q] w) = g₂ (u ⊗ₜ[K_q] w)) → g₁ = g₂ := fun hg₁ hg₂ h =>
    Equiv.ext fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rw [hg_zero _ hg₁, hg_zero _ hg₂]
      | tmul u w => exact h u w
      | add x y ihx ihy => rw [hG₀'_add _ hg₁, hG₀'_add _ hg₂, ihx, ihy]
  -- Conversely, `x ⊗ id_B = y ⊗ id_B` implies `x = y` (pick nonzero `w₀ ∈ B`)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : B, w₀ ≠ 0 := exists_ne 0
  have hx_eq_of_tmul : ∀ {x₁ x₂ : Perm A},
      (∀ u w, x₁ u ⊗ₜ[K_q] w = x₂ u ⊗ₜ[K_q] w) → x₁ = x₂ := fun h => by
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin b, w₀ i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hw₀ (funext hall)
    let ev : TensorProduct K_q A B →ₗ[K_q] A :=
      TensorProduct.lift (LinearMap.mk₂ K_q (fun (u : A) (w : B) => w i0 • u)
        (fun u₁ u₂ w => smul_add _ _ _) (fun c u w => by rw [smul_comm])
        (fun u w₁ w₂ => by change (w₁ i0 + w₂ i0) • u = w₁ i0 • u + w₂ i0 • u; rw [add_smul])
        (fun c u w => by change (c * w i0) • u = c • (w i0 • u); rw [mul_smul]))
    refine Equiv.ext fun u => ?_
    have h1 := congrArg ev (h u w₀)
    simp only [ev, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h1
    have h2 := congrArg (fun v : A => (w₀ i0)⁻¹ • v) h1
    simpa [smul_smul, inv_mul_cancel₀ hi0] using h2
  -- Build the bijective group hom `ψ : X →* Xtilde`
  let ψFun : X → Xtilde := fun x => Classical.choose (hX_in_Xtilde x.1 x.2)
  have hψSpec : ∀ (x : X) (u : A) (w : B), ((ψFun x).1 : Perm _) (u ⊗ₜ[K_q] w) = x.1 u ⊗ₜ[K_q] w :=
    fun x => Classical.choose_spec (hX_in_Xtilde x.1 x.2)
  let ψ : X →* Xtilde :=
    { toFun := ψFun
      map_one' := Subtype.ext (hg_eq_of_tmul (ψFun 1).2.1 G₀'.one_mem fun u w => hψSpec 1 u w)
      map_mul' := fun x₁ x₂ => Subtype.ext (hg_eq_of_tmul (ψFun (x₁ * x₂)).2.1
        (G₀'.mul_mem (ψFun x₁).2.1 (ψFun x₂).2.1) fun u w => by
          rw [hψSpec (x₁ * x₂) u w]
          change (x₁.1 (x₂.1 u)) ⊗ₜ[K_q] w = ((ψFun x₁).1 ((ψFun x₂).1 (u ⊗ₜ[K_q] w)))
          rw [hψSpec x₂ u w, hψSpec x₁ (x₂.1 u) w]) }
  have hψ_inj : Function.Injective ψ := fun x₁ x₂ h =>
    Subtype.ext (hx_eq_of_tmul fun u w => by
      rw [← hψSpec x₁ u w, ← hψSpec x₂ u w]; exact congrArg (fun g : Xtilde => g.1 (u ⊗ₜ[K_q] w)) h)
  have hψ_surj : Function.Surjective ψ := fun g => by
    obtain ⟨hgG, x, hx, hgx⟩ := g.2
    refine ⟨⟨x, hx⟩, Subtype.ext (hg_eq_of_tmul (ψ ⟨x, hx⟩).2.1 hgG fun u w => ?_)⟩
    change (ψFun ⟨x, hx⟩).1 (u ⊗ₜ[K_q] w) = g.1 (u ⊗ₜ[K_q] w)
    rw [hψSpec ⟨x, hx⟩ u w, hgx u w]
  exact ⟨Xtilde, hXtilde_le, hXtilde_norm, ψ, ⟨hψ_inj, hψ_surj⟩, hψSpec⟩

/-! ### Section 3: Eliminating `PSp` in `.sl` via symplectic transvections -/

/-- For any alternating nondegenerate bilinear form `B` on `Fin a₀ → K` (`a₀ ≥ 4`), the stabilizer
of `e₀` in `Sp(A, B)` acts transitively on `e₀^⊥ \ ⟨e₀⟩_K`. -/
lemma c2_sp_stab_transitive_perp {K : Type*} [Field K] [Fintype K] {a₀ : ℕ} (ha0 : 4 ≤ a₀)
    (B : LinearMap.BilinForm K (Fin a₀ → K)) (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {e₀ u w : Fin a₀ → K} (he₀ : e₀ ≠ 0)
    (hu_perp : B e₀ u = 0) (hu_not : ∀ c : K, u ≠ c • e₀)
    (hw_perp : B e₀ w = 0) (hw_not : ∀ c : K, w ≠ c • e₀) :
    ∃ g ∈ Sp K (Fin a₀ → K) B, g e₀ = e₀ ∧ g u = w := by
  classical
  let V := Fin a₀ → K
  have hskew : ∀ a b : V, B a b = -B b a := fun a b =>
    eq_neg_of_add_eq_zero_right (by have := hAlt (a + b); simp [map_add, hAlt a, hAlt b] at this; exact this)
  -- Symplectic transvection `T v c x := x + (c * B x v) • v` lies in `Sp K V B` and fixes `e₀` when `B e₀ v = 0`!
  let transv (v : V) (c : K) : V ≃ₗ[K] V :=
    LinearEquiv.ofLinear
      { toFun := fun x => x + (c * B x v) • v
        map_add' := fun x y => by simp [map_add, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, smul_smul]; ring_nf }
      { toFun := fun x => x + (-c * B x v) • v
        map_add' := fun x y => by simp [map_add, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, smul_smul]; ring_nf }
      (LinearMap.ext fun x => by
        change (x + (-c * B x v) • v) + (c * B (x + (-c * B x v) • v) v) • v = x
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hAlt v, mul_zero, add_zero, neg_mul, neg_smul]; abel)
      (LinearMap.ext fun x => by
        change (x + (c * B x v) • v) + (-c * B (x + (c * B x v) • v) v) • v = x
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hAlt v, mul_zero, add_zero, neg_mul, neg_smul]; abel)
  have htransv_Sp : ∀ (v : V) (c : K), (transv v c).toEquiv ∈ Sp K V B := fun v c => by
    refine ⟨transv v c, fun x y => ?_, rfl⟩
    change B (x + (c * B x v) • v) (y + (c * B y v) • v) = B x y
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hAlt v, mul_zero, add_zero]
    rw [hskew v y]; ring
  have htransv_fix : ∀ (v : V) (c : K), B e₀ v = 0 → (transv v c).toEquiv e₀ = e₀ := fun v c hv => by
    change e₀ + (c * B e₀ v) • v = e₀; simp [hv]
  -- Case 1 helper: when `B a b ≠ 0` (`a, b ∈ e₀^⊥`), a single transvection sends `a ↦ b` fixing `e₀`
  have hone_step : ∀ a b : V, B e₀ a = 0 → B e₀ b = 0 → B a b ≠ 0 →
      ∃ g ∈ Sp K V B, g e₀ = e₀ ∧ g a = b := fun a b ha hb hab => by
    refine ⟨(transv (b - a) (B a b)⁻¹).toEquiv, htransv_Sp _ _,
      htransv_fix _ _ (by simp [ha, hb]), ?_⟩
    change a + ((B a b)⁻¹ * B a (b - a)) • (b - a) = b
    rw [map_sub, hAlt a, sub_zero, inv_mul_cancel₀ hab, one_smul, add_sub_cancel]
  by_cases huw : B u w ≠ 0
  · exact hone_step u w hu_perp hw_perp huw
  · push Not at huw
    -- Case 2: pick `z ∈ e₀^⊥` with `B u z ≠ 0` AND `B w z ≠ 0` by counting hyperplanes in `e₀^⊥`!
    let P0 : Submodule K V := LinearMap.ker (B e₀)
    let Pu : Submodule K V := P0 ⊓ LinearMap.ker (B u)
    let Pw : Submodule K V := P0 ⊓ LinearMap.ker (B w)
    have hdim_P0 : Module.finrank K P0 = a₀ - 1 := by
      have hsurj : Function.Surjective (B e₀) := by
        obtain ⟨f0, hf0⟩ : ∃ f0 : V, B e₀ f0 ≠ 0 := by
          by_contra hall; push Not at hall; exact he₀ (hNd.1 e₀ hall)
        intro r; exact ⟨(r * (B e₀ f0)⁻¹) • f0, by rw [map_smul, smul_eq_mul]; field_simp [hf0]⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker (B e₀)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
      change 1 + Module.finrank K P0 = a₀ at hrk; omega
    have hlt_Pu : Pu < P0 := lt_of_le_of_ne inf_le_left fun heq => by
      -- If `ker(B e₀) ⊆ ker(B u)`, then `B u = c • B e₀`, so `u = c • e₀`, contradicting `hu_not`!
      obtain ⟨f0, hf0⟩ : ∃ f0 : V, B e₀ f0 ≠ 0 := by
        by_contra hall; push Not at hall; exact he₀ (hNd.1 e₀ hall)
      let c := B u f0 * (B e₀ f0)⁻¹
      refine hu_not c (sub_eq_zero.1 (hNd.1 (u - c • e₀) fun x => ?_))
      have hker : x - (B e₀ x * (B e₀ f0)⁻¹) • f0 ∈ P0 := by
        change B e₀ (x - (B e₀ x * (B e₀ f0)⁻¹) • f0) = 0
        rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring
      have hker_u : B u (x - (B e₀ x * (B e₀ f0)⁻¹) • f0) = 0 := (heq ▸ hker : _ ∈ Pu).2
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hker_u ⊢
      have h1 := sub_eq_zero.1 hker_u
      simp only [c]; rw [h1]; ring
    have hlt_Pw : Pw < P0 := lt_of_le_of_ne inf_le_left fun heq => by
      obtain ⟨f0, hf0⟩ : ∃ f0 : V, B e₀ f0 ≠ 0 := by
        by_contra hall; push Not at hall; exact he₀ (hNd.1 e₀ hall)
      let c := B w f0 * (B e₀ f0)⁻¹
      refine hw_not c (sub_eq_zero.1 (hNd.1 (w - c • e₀) fun x => ?_))
      have hker : x - (B e₀ x * (B e₀ f0)⁻¹) • f0 ∈ P0 := by
        change B e₀ (x - (B e₀ x * (B e₀ f0)⁻¹) • f0) = 0
        rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring
      have hker_w : B w (x - (B e₀ x * (B e₀ f0)⁻¹) • f0) = 0 := (heq ▸ hker : _ ∈ Pw).2
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hker_w ⊢
      have h1 := sub_eq_zero.1 hker_w
      simp only [c]; rw [h1]; ring
    -- `Pu ∪ Pw ⊊ P0` since `0 ∈ Pu ∩ Pw` and `|Pu|, |Pw| ≤ |P0| / 2`, so `|Pu ∪ Pw| ≤ |P0| - 1`!
    obtain ⟨z, hz0, hzu, hzw⟩ : ∃ z : V, z ∈ P0 ∧ z ∉ Pu ∧ z ∉ Pw := by
      haveI : Fintype P0 := Fintype.ofFinite P0
      haveI : Fintype Pu := Fintype.ofFinite Pu
      haveI : Fintype Pw := Fintype.ofFinite Pw
      let q := Fintype.card K
      have hq2 : 2 ≤ q := Fintype.one_lt_card
      have hPu_dim : Module.finrank K Pu ≤ Module.finrank K P0 - 1 := by
        have := Submodule.finrank_lt_finrank_of_lt hlt_Pu; omega
      have hPw_dim : Module.finrank K Pw ≤ Module.finrank K P0 - 1 := by
        have := Submodule.finrank_lt_finrank_of_lt hlt_Pw; omega
      have hcard_P0 : Fintype.card P0 = q ^ (a₀ - 1) := by rw [Module.card_eq_pow_finrank (K := K), hdim_P0]
      have hcard_Pu : Fintype.card Pu ≤ q ^ (a₀ - 2) := by
        rw [Module.card_eq_pow_finrank (K := K)]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hcard_Pw : Fintype.card Pw ≤ q ^ (a₀ - 2) := by
        rw [Module.card_eq_pow_finrank (K := K)]; exact Nat.pow_le_pow_right (by omega) (by omega)
      by_contra hall; push Not at hall
      let S_u : Finset P0 := Finset.univ.filter fun x => x.1 ∈ Pu
      let S_w : Finset P0 := Finset.univ.filter fun x => x.1 ∈ Pw
      have hcov : S_u ∪ S_w = Finset.univ := by
        ext x; simp only [Finset.mem_union, S_u, S_w, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h1 : x.1 ∈ Pu
        · exact Or.inl h1
        · exact Or.inr (hall x.1 x.2 h1)
      have h0_inter : (0 : P0) ∈ S_u ∩ S_w := by simp [S_u, S_w]
      have hinter_pos : 1 ≤ (S_u ∩ S_w).card := Finset.card_pos.2 ⟨0, h0_inter⟩
      have hSu_card : S_u.card = Fintype.card Pu :=
        (Fintype.card_coe S_u).symm.trans (Fintype.card_congr (Equiv.ofBijective
          (fun x : {y : P0 // y ∈ S_u} => (⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩ : Pu))
          ⟨fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
           fun ⟨v, hv⟩ => ⟨⟨⟨v, hv.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩⟩))
      have hSw_card : S_w.card = Fintype.card Pw :=
        (Fintype.card_coe S_w).symm.trans (Fintype.card_congr (Equiv.ofBijective
          (fun x : {y : P0 // y ∈ S_w} => (⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩ : Pw))
          ⟨fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
           fun ⟨v, hv⟩ => ⟨⟨⟨v, hv.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩⟩))
      have huw_card := Finset.card_union_add_card_inter S_u S_w
      rw [hcov, Finset.card_univ, hcard_P0, hSu_card, hSw_card] at huw_card
      have hpow_ge : 2 * q ^ (a₀ - 2) ≤ q ^ (a₀ - 1) := by
        rw [show a₀ - 1 = (a₀ - 2) + 1 by omega, pow_succ']; exact Nat.mul_le_mul_right _ hq2
      omega
    have hBuz : B u z ≠ 0 := fun h => hzu ⟨hz0, h⟩
    have hBwz : B w z ≠ 0 := fun h => hzw ⟨hz0, h⟩
    have hBzw : B z w ≠ 0 := fun h => hBwz (by rw [hskew w z, h, neg_zero])
    obtain ⟨g₁, hg₁, hg₁e, hg₁u⟩ := hone_step u z hu_perp hz0 hBuz
    obtain ⟨g₂, hg₂, hg₂e, hg₂z⟩ := hone_step z w hz0 hw_perp hBzw
    exact ⟨g₂ * g₁, (Sp K V B).mul_mem hg₂ hg₁, by simp [hg₁e, hg₂e], by simp [hg₁u, hg₂z]⟩

/-! ### Section 4: `V_sub ≤ G ∧ (V_sub.subgroupOf G).Normal` from `X ⊗ 1 ≤ G₀'`, `c2_n1_index_lt_n`, `okIrredG0` -/

lemma c2_vsub_le_G {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (hf0 : 1 ≤ f₀) (hdQ : 1 ≤ dQ) (hfdQ : f₀ ≤ dQ)
    (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀) (hn : f.natDegree = p ^ e) (he_eq : e = dQ * a₀ * b)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {transGens : List (Perm (Fin f.natDegree))}
    {vecIdx : Fin f.natDegree → Fin e → ZMod p}
    {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    {src0 : Fin f.natDegree} (hsrc0_zero : vecIdx src0 = 0)
    (hV_iff : ∀ π : Perm (Fin f.natDegree),
      π ∈ Subgroup.closure (transGens.toFinset : Set (Perm (Fin f.natDegree))) ↔
        ∃ v : Fin e → ZMod p, ∀ x, vecIdx (π x) = vecIdx x + v)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    (hprimG : IsPrimitiveGal f)
    {graphs : List GraphData} (hgraphs : graphs = (symOrbitalGraphsP f a).run O)
    (hokIrred : graphs.all (fun Γ' =>
      if hN' : Γ'.N = f.natDegree then
        let nbrs := c2Nbrs Γ' (Fin.cast hN'.symm src0)
        nbrs.isEmpty || (c2NullspaceZMod p e (nbrs.map fun u => vecIdx (Fin.cast hN' u))).isEmpty
      else false) = true)
    (hW_idx_lt : Nat.card (c2LinPartHom hvi hiv hAGL).range <
      f.natDegree * Nat.card (MulAction.stabilizer (GalLab f ℓ) src0)) :
    let V_sub := Subgroup.closure (transGens.toFinset : Set (Perm (Fin f.natDegree)))
    V_sub ≤ GalLab f ℓ ∧ (V_sub.subgroupOf (GalLab f ℓ)).Normal := by
  classical
  let G := GalLab f ℓ
  let V_sub := Subgroup.closure (transGens.toFinset : Set (Perm (Fin f.natDegree)))
  let π_GL := c2LinPartHom hvi hiv hAGL
  -- Step 1: Since `G` is transitive on `Fin f.natDegree`, `Nat.card G = f.natDegree * Nat.card G₀`!
  have htrans : MulAction.IsPretransitive G (Fin f.natDegree) :=
    ((isPrimitiveGal_iff ℓ).1 hprimG).toIsPretransitive
  have hG_card : Nat.card G = f.natDegree * Nat.card (MulAction.stabilizer G src0) := by
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G src0
    simp only [← Nat.card_eq_fintype_card] at horb
    have horb_eq : Nat.card (MulAction.orbit G src0) = f.natDegree := by
      have huniv : MulAction.orbit G src0 = Set.univ := Set.eq_univ_iff_forall.2 fun y => by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G src0 y
        exact ⟨g, hg⟩
      rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [horb_eq] at horb; exact horb.symm
  -- Step 2: `Nat.card (ker π_GL) > 1` (else `|range π_GL| = |G| = n * |G₀|`, contradicting `hW_idx_lt`)!
  have hker_nontriv : ∃ g : G, g ∈ π_GL.ker ∧ g ≠ 1 := by
    by_contra hall; push Not at hall
    have hker1 : Nat.card π_GL.ker = 1 := Nat.card_eq_one_iff_unique.2
      ⟨⟨fun a b => Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩, ⟨1⟩⟩
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup π_GL.ker
    have hquot : Nat.card (G ⧸ π_GL.ker) = Nat.card π_GL.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange π_GL).toEquiv
    rw [hquot, hker1, mul_one, hG_card] at hmul
    dsimp only [G, π_GL] at hmul; omega
  obtain ⟨g0, hg0_ker, hg0_ne1⟩ := hker_nontriv
  obtain ⟨v0, hv0⟩ := (c2LinPartHom_ker_iff hvi hiv hAGL g0).1 hg0_ker
  have hv0_nz : v0 ≠ 0 := fun h0 => hg0_ne1 (Subtype.ext (Equiv.ext fun x => by
    have hx := hv0 x; rw [h0, add_zero] at hx
    have := congrArg idxVec hx; simpa [hvi] using this))
  -- Step 3: `T_sub := {v | ∃ g ∈ G, ∀ x, vecIdx (g x) = vecIdx x + v}` is a `G₀`-invariant `𝔽_p`-subspace containing `v0 ≠ 0`!
  let T_sub : Submodule (ZMod p) (Fin e → ZMod p) :=
    { carrier := {v | ∃ g ∈ G, ∀ x, vecIdx (g x) = vecIdx x + v}
      add_mem' := by
        rintro v₁ v₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
        exact ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, fun x => by rw [Perm.mul_apply, h₁, h₂, add_assoc, add_comm v₂ v₁]⟩
      zero_mem' := ⟨1, G.one_mem, fun x => by simp⟩
      smul_mem' := by
        rintro c v ⟨g, hg, h⟩
        have hpow : ∀ k : ℕ, ∀ x, vecIdx ((g ^ k) x) = vecIdx x + (k : ZMod p) • v := fun k => by
          induction k with
          | zero => intro x; simp
          | succ k ih =>
            intro x; rw [pow_succ', Perm.mul_apply, h, ih, Nat.cast_succ, add_smul, one_smul]; abel
        refine ⟨g ^ c.val, G.pow_mem hg c.val, fun x => ?_⟩
        simpa [ZMod.natCast_zmod_val] using hpow c.val x }
  -- Every neighbor `u` of `src0` in the orbital graph `Γ' ∈ graphs` of `(src0, idxVec v0)` lies in `T_sub`!
  have hsrc0_ne_v0 : src0 ≠ idxVec v0 := fun h => hv0_nz (by rw [← hiv v0, ← h, hsrc0_zero])
  let x₀ : Fin 2 ↪ Fin f.natDegree :=
    ⟨fun i => if i.1 = 0 then src0 else idxVec v0, by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [hsrc0_ne_v0.symm]⟩
  obtain ⟨Γ', hΓ'_mem, hΓ'_N, hΓ'_symm, hΓ'_irrefl, hΓ'_iff⟩ := (symOrbitalGraphsP_spec hO hg).2 x₀
  rw [← hgraphs] at hΓ'_mem
  have hΓ'_ok := List.all_eq_true.1 hokIrred Γ' hΓ'_mem
  rw [dite_eq_left hΓ'_N] at hΓ'_ok
  have hcast_eq : ∀ z : Fin f.natDegree, finCongr hΓ'_N.symm z = Fin.cast hΓ'_N.symm z := fun _ => rfl
  have hv0_adj : Γ'.toGraph.Adj (Fin.cast hΓ'_N.symm src0) (Fin.cast hΓ'_N.symm (idxVec v0)) := by
    rw [← hcast_eq, ← hcast_eq, hΓ'_iff]
    exact Or.inl ⟨1, G.one_mem, rfl, rfl⟩
  have hv0_in_nbrs : Fin.cast hΓ'_N.symm (idxVec v0) ∈ c2Nbrs Γ' (Fin.cast hΓ'_N.symm src0) := by
    simp only [c2Nbrs, List.mem_filter, List.mem_finRange, true_and, c2Adj, Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne]
    exact ⟨hv0_adj.1, hv0_adj.2⟩
  have hnbrs_ne : (c2Nbrs Γ' (Fin.cast hΓ'_N.symm src0)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨_, hv0_in_nbrs⟩
  dsimp only at hΓ'_ok; rw [hnbrs_ne, Bool.false_or] at hΓ'_ok
  -- Every `u ∈ nbrs` has `vecIdx (Fin.cast hΓ'_N u) ∈ T_sub`!
  have hnbrs_in_T : ∀ u ∈ c2Nbrs Γ' (Fin.cast hΓ'_N.symm src0), vecIdx (Fin.cast hΓ'_N u) ∈ T_sub := by
    intro u hu
    simp only [c2Nbrs, List.mem_filter, List.mem_finRange, true_and, c2Adj, Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne] at hu
    have hadj : Γ'.toGraph.Adj (finCongr hΓ'_N.symm src0) (finCongr hΓ'_N.symm (Fin.cast hΓ'_N u)) := by
      have hu' : finCongr hΓ'_N.symm (Fin.cast hΓ'_N u) = u := Fin.ext rfl
      rw [hu']; exact hu
    have hor := (hΓ'_iff src0 (Fin.cast hΓ'_N u)).1 hadj
    rcases hor with ⟨g, hgG, hs, hu'⟩ | ⟨g, hgG, hs, hu'⟩
    · -- `g src0 = src0 ∧ g (idxVec v0) = u` ⇒ `g * g0 * g⁻¹ ∈ G` translates by `π_GL g v0 = vecIdx u`!
      refine ⟨g * g0.1 * g⁻¹, G.mul_mem (G.mul_mem hgG g0.2) (G.inv_mem hgG), fun x => ?_⟩
      have hc := c2LinPartHom_conj_trans hvi hiv hAGL ⟨g, hgG⟩ g0.1 v0 hv0 x
      have hlv : π_GL ⟨g, hgG⟩ v0 = vecIdx (Fin.cast hΓ'_N u) := by
        have h1 := c2LinPartHom_diff hvi hiv hAGL ⟨g, hgG⟩ src0 (idxVec v0)
        change g src0 = src0 at hs; change g (idxVec v0) = Fin.cast hΓ'_N u at hu'
        rw [hsrc0_zero, hiv, sub_zero, hs, hu', hsrc0_zero, sub_zero] at h1; exact h1
      rwa [hlv] at hc
    · -- `g src0 = u ∧ g (idxVec v0) = src0` ⇒ `g * g0⁻¹ * g⁻¹ ∈ G` translates by `-π_GL g v0 = vecIdx u`!
      have hg0_inv : ∀ x, vecIdx (g0.1⁻¹ x) = vecIdx x + (-v0) := fun x => by
        have := hv0 (g0.1⁻¹ x); simp only [perm_apply_inv_self] at this; rw [this, add_neg_cancel_right]
      refine ⟨g * g0.1⁻¹ * g⁻¹, G.mul_mem (G.mul_mem hgG (G.inv_mem g0.2)) (G.inv_mem hgG), fun x => ?_⟩
      have hc := c2LinPartHom_conj_trans hvi hiv hAGL ⟨g, hgG⟩ g0.1⁻¹ (-v0) hg0_inv x
      have hlv : π_GL ⟨g, hgG⟩ (-v0) = vecIdx (Fin.cast hΓ'_N u) := by
        have h1 := c2LinPartHom_diff hvi hiv hAGL ⟨g, hgG⟩ (idxVec v0) src0
        change g src0 = Fin.cast hΓ'_N u at hs; change g (idxVec v0) = src0 at hu'
        rw [hsrc0_zero, hiv, zero_sub, hs, hu', hsrc0_zero, sub_zero] at h1; exact h1
      rwa [hlv] at hc
  -- Since `c2NullspaceZMod p e rows = []`, every functional vanishing on `rows` is `0`, so `T_sub = ⊤`!
  have hT_top : T_sub = ⊤ := by
    by_contra hne
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl T_sub
    have hU_ne : U ≠ ⊥ := fun hbot => hne (by
      have h1 := hU.sup_eq_top; rw [hbot, sup_bot_eq] at h1; exact h1)
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    obtain ⟨j0, hj0⟩ : ∃ j0 : Fin e, u j0 ≠ 0 := by
      by_contra h; push Not at h; exact hu0 (funext h)
    let pU := Submodule.linearProjOfIsCompl U T_sub hU.symm
    let φ : (Fin e → ZMod p) →ₗ[ZMod p] ZMod p := (LinearMap.proj j0).comp (U.subtype.comp pU)
    have hφ_ne : φ ≠ 0 := fun h0 => hj0 (by
      have h1 : φ u = 0 := congrArg (fun f => f u) h0
      have h2 : pU u = ⟨u, huU⟩ := Submodule.linearProjOfIsCompl_apply_left hU.symm ⟨u, huU⟩
      simpa [φ, h2] using h1)
    have hφ_ker : T_sub ≤ LinearMap.ker φ := fun t ht => by
      change ((U.subtype (pU t)) j0) = 0
      have h2 : pU t = 0 := Submodule.linearProjOfIsCompl_apply_right hU.symm ⟨t, ht⟩
      simp [h2]
    let w : Fin e → ZMod p := fun j => φ (Pi.single j 1)
    have hw_nz : w ≠ 0 := fun h0 => hφ_ne (LinearMap.ext fun v => by
      have hv : v = ∑ j : Fin e, v j • Pi.single j (1 : ZMod p) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]; exact Finset.sum_eq_zero fun j _ => by
        rw [map_smul, smul_eq_mul, show φ (Pi.single j 1) = 0 from congrFun h0 j, mul_zero])
    have hw_orth : ∀ row ∈ (c2Nbrs Γ' (Fin.cast hΓ'_N.symm src0)).map (fun u => vecIdx (Fin.cast hΓ'_N u)),
        ∑ j : Fin e, row j * w j = 0 := by
      intro row hrow
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hrow
      have hrow_in : vecIdx (Fin.cast hΓ'_N u) ∈ T_sub := hnbrs_in_T u hu
      have hφ_row : φ (vecIdx (Fin.cast hΓ'_N u)) = 0 := hφ_ker hrow_in
      have hexp : vecIdx (Fin.cast hΓ'_N u) = ∑ j : Fin e, vecIdx (Fin.cast hΓ'_N u) j • Pi.single j (1 : ZMod p) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [hexp, map_sum] at hφ_row
      simpa [w, map_smul, smul_eq_mul] using hφ_row
    obtain ⟨cs, hcs⟩ := c2NullspaceZMod_span_ker _ w hw_orth
    rw [List.isEmpty_iff] at hΓ'_ok
    have hw0 : w = 0 := by
      rw [hcs]; funext j; simp [hΓ'_ok]
    exact hw_nz hw0
  -- Hence `V_sub ≤ G`, and `(V_sub.subgroupOf G).Normal` follows directly from `c2LinPartHom_conj_trans`!
  have hV_le_G : V_sub ≤ G := fun π hπ => by
    obtain ⟨v, hv⟩ := (hV_iff π).1 hπ
    have hvT : v ∈ T_sub := hT_top ▸ trivial
    obtain ⟨g, hgG, hgv⟩ := hvT
    have hπeq : π = g := Equiv.ext fun x => by
      have h1 := (hv x).trans (hgv x).symm
      have h2 := congrArg idxVec h1; simpa [hvi] using h2
    exact hπeq ▸ hgG
  refine ⟨hV_le_G, ⟨fun ⟨t, htG⟩ htV ⟨g, hgG⟩ => ?_⟩⟩
  change g * t * g⁻¹ ∈ V_sub
  obtain ⟨v, hv⟩ := (hV_iff t).1 htV
  exact (hV_iff _).2 ⟨π_GL ⟨g, hgG⟩ v, c2LinPartHom_conj_trans hvi hiv hAGL ⟨g, hgG⟩ t v hv⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
