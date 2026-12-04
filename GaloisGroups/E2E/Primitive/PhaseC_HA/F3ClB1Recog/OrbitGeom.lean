import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Geometry.CollinearFam
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.Prog

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical commutatorElement

/-!
# Classical Group Indices, Normality, Hyperbolic Counting, and Orbit Bounds

Provides:
* `card_le_mul_of_witness`, `normal_GammaUV_SUV`, `normal_GammaOV_OmegaV`,
  `card_GUV_le_mul_SUV`, `card_GammaUV_le_mul_SUV`, `card_GOV_le_mul_OmegaV`,
  `card_GammaOV_le_mul_OmegaV`, `card_GammaSp_le_mul_Sp`;
* unified hyperbolic-pair level counting `card_quad_eq_c_ge` and `card_herm_eq_c_ge`;
* Witt-extension orbit bounds `orth_orbit_card_ge`, `unitary_orbit_card_ge`,
  `orth_hmany_of_omegaV`, `unitary_hmany_of_suV`, and `orth_two_stab_move` (`q = 2`).
-/

noncomputable section

/-! ### 1. Index bounds and normality in `ΓU`, `ΓO`, `ΓSp` -/

private theorem card_subgroupOf_eq {G : Type*} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    Nat.card (A.subgroupOf B) = Nat.card A :=
  Nat.card_congr (Equiv.ofBijective (fun x : A.subgroupOf B => (⟨x.1.1, x.2⟩ : A))
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
     fun ⟨x, hx⟩ => ⟨⟨⟨x, hAB hx⟩, hx⟩, rfl⟩⟩)

theorem card_le_mul_of_witness {V α : Type*} [Finite V] [Finite α]
    (G₀ N₀ : Subgroup (Perm V)) (hNG : N₀ ≤ G₀) (φ : G₀ → α)
    (hfib : ∀ g₁ g₂ : G₀, φ g₁ = φ g₂ → (g₁⁻¹ * g₂).1 ∈ N₀) :
    Nat.card G₀ ≤ Nat.card α * Nat.card N₀ := by
  let _ : Finite (G₀ ⧸ N₀.subgroupOf G₀) := inferInstance
  have hinj : Function.Injective (fun q : G₀ ⧸ N₀.subgroupOf G₀ => φ q.out) := by
    intro q₁ q₂ h
    have hmem : (q₁.out⁻¹ * q₂.out : G₀) ∈ N₀.subgroupOf G₀ := hfib q₁.out q₂.out h
    have hq : (q₁.out : G₀ ⧸ N₀.subgroupOf G₀) = (q₂.out : G₀ ⧸ N₀.subgroupOf G₀) :=
      QuotientGroup.eq.2 hmem
    simpa [Quotient.out_eq] using hq
  have hqle : Nat.card (G₀ ⧸ N₀.subgroupOf G₀) ≤ Nat.card α :=
    Nat.card_le_card_of_injective _ hinj
  have hsub : Nat.card (N₀.subgroupOf G₀) = Nat.card N₀ := card_subgroupOf_eq hNG
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (N₀.subgroupOf G₀)
  rw [hsub] at hlag
  rw [hlag]
  exact Nat.mul_le_mul_right _ hqle

theorem normal_GammaUV_SUV {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (B : (Fin d → K) → (Fin d → K) → K) :
    ((SUV K (Fin d → K) B).subgroupOf (GammaUV K (Fin d → K) B)).Normal := by
  refine ⟨fun ⟨x, hx⟩ hxSU ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ SUV K (Fin d → K) B
  refine ⟨?_, ?_⟩
  · obtain ⟨L, rfl, hBL⟩ := hxSU.1
    obtain ⟨hg1, σ, c, hc, hs, hb⟩ := hg
    obtain ⟨_, ha, _⟩ := hg1
    have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
    have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
    have hg_inv_B : ∀ u v, B (g⁻¹ u) (g⁻¹ v) = σ.symm c⁻¹ * σ.symm (B u v) := fun u v => by
      have h := hb (g⁻¹ u) (g⁻¹ v)
      simp only [perm_apply_inv_self] at h
      rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
        map_one, one_mul]
    let L' : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
      { toEquiv := g * L.toEquiv * g⁻¹
        map_add' := fun u v => by
          change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v))
          rw [hg_inv_add, map_add, ha]
        map_smul' := fun a u => by
          change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u))
          rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
    refine ⟨L', rfl, fun u v => ?_⟩
    change B (g (L (g⁻¹ u))) (g (L (g⁻¹ v))) = B u v
    rw [hb, hBL, hg_inv_B, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · have hnorm := SLV_normal_GammaL (K := K) (d := d) hd
    have hmem := hnorm.conj_mem ⟨x, GLV_le_GammaL K _ (SLV_le_GLV K _ hxSU.2)⟩ hxSU.2 ⟨g, hg.1⟩
    simpa [Subgroup.mem_subgroupOf] using hmem

theorem normal_GammaOV_OmegaV {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (Q : QuadraticForm K (Fin d → K)) :
    ((OmegaV K (Fin d → K) Q).subgroupOf (GammaOV K (Fin d → K) Q)).Normal := by
  have hSOV_norm : ((SOV K (Fin d → K) Q).subgroupOf (GammaOV K (Fin d → K) Q)).Normal := by
    refine ⟨fun ⟨x, hx⟩ hxSO ⟨g, hg⟩ => ?_⟩
    change g * x * g⁻¹ ∈ SOV K (Fin d → K) Q
    refine ⟨?_, ?_⟩
    · obtain ⟨L, rfl, hQL⟩ := hxSO.1
      obtain ⟨hg1, σ, c, hc, hs, hq⟩ := hg
      obtain ⟨_, ha, _⟩ := hg1
      have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
      have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
      have hg_inv_Q : ∀ u, Q (g⁻¹ u) = σ.symm c⁻¹ * σ.symm (Q u) := fun u => by
        have h := hq (g⁻¹ u)
        simp only [perm_apply_inv_self] at h
        rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
          map_one, one_mul]
      let L' : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
        { toEquiv := g * L.toEquiv * g⁻¹
          map_add' := fun u v => by
            change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v))
            rw [hg_inv_add, map_add, ha]
          map_smul' := fun a u => by
            change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u))
            rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
      refine ⟨L', rfl, fun u => ?_⟩
      change Q (g (L (g⁻¹ u))) = Q u
      rw [hq, hQL, hg_inv_Q, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · have hnorm := SLV_normal_GammaL (K := K) (d := d) hd
      have hmem := hnorm.conj_mem ⟨x, GLV_le_GammaL K _ (SLV_le_GLV K _ hxSO.2)⟩ hxSO.2 ⟨g, hg.1⟩
      simpa [Subgroup.mem_subgroupOf] using hmem
  refine ⟨fun ⟨x, hx⟩ hxOm ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ OmegaV K (Fin d → K) Q
  have hx' : x ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ := hxOm
  clear hxOm hx
  induction hx' using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    have hca : g * a * g⁻¹ ∈ SOV K (Fin d → K) Q :=
      hSOV_norm.conj_mem ⟨a, GOV_le_GammaOV Q ha.1⟩ ha ⟨g, hg⟩
    have hcb : g * b * g⁻¹ ∈ SOV K (Fin d → K) Q :=
      hSOV_norm.conj_mem ⟨b, GOV_le_GammaOV Q hb.1⟩ hb ⟨g, hg⟩
    have hceq : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [hceq]
    exact Subgroup.subset_closure ⟨_, hca, _, hcb, rfl⟩
  | one => simp [(OmegaV K (Fin d → K) Q).one_mem]
  | mul a b _ _ ha hb =>
    have hmeq : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [hmeq]; exact (OmegaV K (Fin d → K) Q).mul_mem ha hb
  | inv a _ ha =>
    have hieq : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [hieq]; exact (OmegaV K (Fin d → K) Q).inv_mem ha

theorem OmegaV_le_SOV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : OmegaV K V Q ≤ SOV K V Q := by
  rw [OmegaV, Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact (SOV K V Q).mul_mem ((SOV K V Q).mul_mem ((SOV K V Q).mul_mem ha hb)
    ((SOV K V Q).inv_mem ha)) ((SOV K V Q).inv_mem hb)

theorem OmegaV_le_GOV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : OmegaV K V Q ≤ GOV K V Q :=
  (OmegaV_le_SOV Q).trans inf_le_left

theorem GUV_det_witness {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (B : (Fin d → K) → (Fin d → K) → K) :
    ∃ φ : GUV K (Fin d → K) B → Kˣ,
      ∀ g₁ g₂ : GUV K (Fin d → K) B, φ g₁ = φ g₂ → (g₁⁻¹ * g₂).1 ∈ SUV K (Fin d → K) B := by
  refine ⟨fun g => LinearEquiv.det (Classical.choose g.2), fun g₁ g₂ h => ?_⟩
  have h1 := Classical.choose_spec g₁.2
  have h2 := Classical.choose_spec g₂.2
  let L₁ := Classical.choose g₁.2
  let L₂ := Classical.choose g₂.2
  refine ⟨(GUV K (Fin d → K) B).mul_mem ((GUV K (Fin d → K) B).inv_mem g₁.2) g₂.2,
    L₂.trans L₁.symm, ?_, ?_⟩
  · change LinearEquiv.det (L₂.trans L₁.symm) = 1
    have hdet_symm : L₁.symm.det * L₁.det = 1 := by
      rw [← LinearEquiv.det_trans, LinearEquiv.self_trans_symm, LinearEquiv.det_refl]
    rw [LinearEquiv.det_trans]
    have hd : L₁.det = L₂.det := h
    rw [← hd, hdet_symm]
  · apply Equiv.ext; intro x
    change L₁.symm (L₂ x) = (g₁.1)⁻¹ (g₂.1 x)
    have hL1 : ∀ y, L₁ y = g₁.1 y := fun y => (congrArg (fun e : Perm (Fin d → K) => e y) h1.1).symm
    have hL2 : ∀ y, L₂ y = g₂.1 y := fun y => (congrArg (fun e : Perm (Fin d → K) => e y) h2.1).symm
    rw [hL2]
    exact g₁.1.injective (by
      rw [perm_apply_inv_self, ← hL1]; exact L₁.apply_symm_apply _)

theorem card_GUV_le_mul_SUV {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (B : (Fin d → K) → (Fin d → K) → K) :
    Nat.card (GUV K (Fin d → K) B) ≤ (Fintype.card K - 1) * Nat.card (SUV K (Fin d → K) B) := by
  obtain ⟨φ, hφ⟩ := GUV_det_witness B
  have h := card_le_mul_of_witness (GUV K (Fin d → K) B) (SUV K (Fin d → K) B) inf_le_left φ hφ
  rwa [Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units] at h

theorem card_GammaUV_le_mul_SUV {p f d : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (B : (Fin d → GaloisField p f) → (Fin d → GaloisField p f) → GaloisField p f) :
    Nat.card (GammaUV (GaloisField p f) (Fin d → GaloisField p f) B) ≤
      f * (p ^ f - 1) ^ 2 * Nat.card (SUV (GaloisField p f) (Fin d → GaloisField p f) B) := by
  let K := GaloisField p f; let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaUV K V B → (K ≃+* K) × Kˣ := fun g =>
    (Classical.choose g.2.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
        (Classical.choose_spec (Classical.choose_spec g.2.2)).1)
  have h1 := card_le_mul_of_witness (GammaUV K V B) (GUV K V B) (GUV_le_GammaUV B) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2.2)
    have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2.2) =
        Classical.choose (Classical.choose_spec g₂.2.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, hs1, hb1⟩ := h1; obtain ⟨hc2, hs2, hb2⟩ := h2
    obtain ⟨_, ha1, _⟩ := g₁.2.1; obtain ⟨_, ha2, _⟩ := g₂.2.1
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by simp [ha1])
    have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x :=
      fun a x => g₁.1.injective (by
        rw [hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
    have hg1_inv_B : ∀ x y, B ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y) =
        (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
          (Classical.choose g₁.2.2).symm (B x y) := fun x y => by
      have hb' := hb1 ((g₁.1)⁻¹ x) ((g₁.1)⁻¹ y)
      simp only [perm_apply_inv_self] at hb'
      rw [hb', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let L : V ≃ₗ[K] V :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨L, rfl, fun x y => ?_⟩
    change B ((g₁.1)⁻¹ (g₂.1 x)) ((g₁.1)⁻¹ (g₂.1 y)) = B x y
    rw [hg1_inv_B, hb2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have h2 := card_GUV_le_mul_SUV B
  have hcardK : Fintype.card K = p ^ f := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p f (by omega)]
  have hcard1 : Nat.card ((K ≃+* K) × Kˣ) = f * (p ^ f - 1) := by
    rw [Nat.card_prod, card_ringAut_galoisField p (by omega : f ≠ 0), card_units_galoisField_eq p f hf]
  rw [hcardK] at h2
  calc Nat.card (GammaUV K V B) ≤ Nat.card ((K ≃+* K) × Kˣ) * Nat.card (GUV K V B) := h1
    _ ≤ (f * (p ^ f - 1)) * ((p ^ f - 1) * Nat.card (SUV K V B)) := Nat.mul_le_mul hcard1.le h2
    _ = f * (p ^ f - 1) ^ 2 * Nat.card (SUV K V B) := by ring

theorem card_GOV_index_OmegaV (hTrans : ClassicalPolarGeneration)
    {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 5 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ((OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q).subgroupOf
      (GOV (GaloisField p e) (Fin d → GaloisField p e) Q)).index = if p = 2 then 2 else 4 := by
  let K := GaloisField p e; let V := Fin d → K
  obtain ⟨_, _, _, _, h2, hodd⟩ := hTrans.2 p e d Q he hd hQnd
  split_ifs with hp2
  · exact (h2 hp2).1
  · obtain ⟨hGS, hSO, _⟩ := hodd hp2
    have hSO_le : SOV K V Q ≤ GOV K V Q := inf_le_left
    have h1 := Subgroup.index_mul_card ((SOV K V Q).subgroupOf (GOV K V Q))
    have h2' := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (SOV K V Q))
    have h3 := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (GOV K V Q))
    rw [hGS, card_subgroupOf_eq hSO_le] at h1
    rw [hSO, card_subgroupOf_eq (OmegaV_le_SOV Q)] at h2'
    rw [card_subgroupOf_eq (OmegaV_le_GOV Q)] at h3
    have hpos : 0 < Nat.card (OmegaV K V Q) := Nat.card_pos
    have hmul : ((OmegaV K V Q).subgroupOf (GOV K V Q)).index * Nat.card (OmegaV K V Q) =
        4 * Nat.card (OmegaV K V Q) := by
      calc _ = Nat.card (GOV K V Q) := h3
        _ = 2 * Nat.card (SOV K V Q) := h1.symm
        _ = 2 * (2 * Nat.card (OmegaV K V Q)) := by rw [← h2']
        _ = 4 * Nat.card (OmegaV K V Q) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul

theorem card_GammaOV_le_mul_OmegaV (hTrans : ClassicalPolarGeneration)
    {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 5 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    Nat.card (GammaOV (GaloisField p e) (Fin d → GaloisField p e) Q) ≤
      4 * e * (p ^ e - 1) * Nat.card (OmegaV (GaloisField p e) (Fin d → GaloisField p e) Q) := by
  let K := GaloisField p e; let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  let φ : GammaOV K V Q → (K ≃+* K) × Kˣ := fun g =>
    (Classical.choose g.2.2,
      Units.mk0 (Classical.choose (Classical.choose_spec g.2.2))
        (Classical.choose_spec (Classical.choose_spec g.2.2)).1)
  have h1 := card_le_mul_of_witness (GammaOV K V Q) (GOV K V Q) (GOV_le_GammaOV Q) φ (fun g₁ g₂ h => by
    have h1 := Classical.choose_spec (Classical.choose_spec g₁.2.2)
    have h2 := Classical.choose_spec (Classical.choose_spec g₂.2.2)
    have hσ : Classical.choose g₁.2.2 = Classical.choose g₂.2.2 := congrArg Prod.fst h
    have hc : Classical.choose (Classical.choose_spec g₁.2.2) =
        Classical.choose (Classical.choose_spec g₂.2.2) := congrArg Units.val (congrArg Prod.snd h)
    obtain ⟨hc1, hs1, hq1⟩ := h1; obtain ⟨hc2, hs2, hq2⟩ := h2
    obtain ⟨_, ha1, _⟩ := g₁.2.1; obtain ⟨_, ha2, _⟩ := g₂.2.1
    have hg1_inv_add : ∀ x y, (g₁.1)⁻¹ (x + y) = (g₁.1)⁻¹ x + (g₁.1)⁻¹ y := fun x y =>
      g₁.1.injective (by simp [ha1])
    have hg1_inv_smul : ∀ (a : K) x, (g₁.1)⁻¹ (a • x) = (Classical.choose g₁.2.2).symm a • (g₁.1)⁻¹ x :=
      fun a x => g₁.1.injective (by
        rw [hs1, RingEquiv.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
    have hg1_inv_Q : ∀ x, Q ((g₁.1)⁻¹ x) =
        (Classical.choose g₁.2.2).symm (Classical.choose (Classical.choose_spec g₁.2.2))⁻¹ *
          (Classical.choose g₁.2.2).symm (Q x) := fun x => by
      have hq' := hq1 ((g₁.1)⁻¹ x); simp only [perm_apply_inv_self] at hq'
      rw [hq', map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1,
        map_one, one_mul]
    let L : V ≃ₗ[K] V :=
      { toEquiv := (g₁⁻¹ * g₂).1
        map_add' := fun x y => by
          change (g₁.1)⁻¹ (g₂.1 (x + y)) = (g₁.1)⁻¹ (g₂.1 x) + (g₁.1)⁻¹ (g₂.1 y)
          rw [ha2, hg1_inv_add]
        map_smul' := fun a x => by
          change (g₁.1)⁻¹ (g₂.1 (a • x)) = a • (g₁.1)⁻¹ (g₂.1 x)
          rw [hs2, hg1_inv_smul, ← hσ, RingEquiv.symm_apply_apply] }
    refine ⟨L, rfl, fun x => ?_⟩
    change Q ((g₁.1)⁻¹ (g₂.1 x)) = Q x
    rw [hg1_inv_Q, hq2, map_mul, ← hc, ← hσ, RingEquiv.symm_apply_apply,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_mul])
  have hcard1 : Nat.card ((K ≃+* K) × Kˣ) = e * (p ^ e - 1) := by
    rw [Nat.card_prod, card_ringAut_galoisField p (by omega : e ≠ 0), card_units_galoisField_eq p e he]
  have hidx := card_GOV_index_OmegaV hTrans he hd Q hQnd
  have h2 : Nat.card (GOV K V Q) ≤ 4 * Nat.card (OmegaV K V Q) := by
    have hlag := Subgroup.index_mul_card ((OmegaV K V Q).subgroupOf (GOV K V Q))
    rw [card_subgroupOf_eq (OmegaV_le_GOV Q), hidx] at hlag
    dsimp only [K, V] at hlag ⊢
    rw [← hlag]; split_ifs <;> omega
  calc Nat.card (GammaOV K V Q) ≤ Nat.card ((K ≃+* K) × Kˣ) * Nat.card (GOV K V Q) := h1
    _ ≤ (e * (p ^ e - 1)) * (4 * Nat.card (OmegaV K V Q)) := Nat.mul_le_mul hcard1.le h2
    _ = 4 * e * (p ^ e - 1) * Nat.card (OmegaV K V Q) := by ring

/-! ### 2. Orbit-size transfer across bounded-index subgroups -/

/-- If `A ≤ B` and `φ : B → α` separates cosets of `A`, then for any subgroup `C`,
`|orbit (B ⊓ C) v| ≤ |α| * |orbit (A ⊓ C) v|`. -/
theorem orbit_card_le_mul_of_witness {V α : Type*} [Finite V] [Finite α]
    {A B C : Subgroup (Perm V)} (hAB : A ≤ B) (φ : B → α)
    (hfib : ∀ g₁ g₂ : B, φ g₁ = φ g₂ → (g₁⁻¹ * g₂).1 ∈ A) (v : V) :
    Nat.card (MulAction.orbit (B ⊓ C : Subgroup (Perm V)) v) ≤
      Nat.card α * Nat.card (MulAction.orbit (A ⊓ C : Subgroup (Perm V)) v) := by
  have hAC : A ⊓ C ≤ B ⊓ C := inf_le_inf_right C hAB
  have hcardBC : Nat.card (B ⊓ C : Subgroup (Perm V)) ≤
      Nat.card α * Nat.card (A ⊓ C : Subgroup (Perm V)) :=
    card_le_mul_of_witness (B ⊓ C) (A ⊓ C) hAC (fun g => φ ⟨g.1, g.2.1⟩) fun g₁ g₂ h =>
      ⟨hfib ⟨g₁.1, g₁.2.1⟩ ⟨g₂.1, g₂.2.1⟩ h, C.mul_mem (C.inv_mem g₁.2.2) g₂.2.2⟩
  have hOS : ∀ (G : Subgroup (Perm V)),
      Nat.card (MulAction.orbit G v) * Nat.card (MulAction.stabilizer G v) = Nat.card G := fun G => by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G v)]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G v)).symm
  have hOS_B := hOS (B ⊓ C)
  have hOS_A := hOS (A ⊓ C)
  have hstab : Nat.card (MulAction.stabilizer (A ⊓ C : Subgroup (Perm V)) v) ≤
      Nat.card (MulAction.stabilizer (B ⊓ C : Subgroup (Perm V)) v) :=
    Nat.card_le_card_of_injective (fun g => ⟨⟨g.1.1, hAC g.1.2⟩, g.2⟩) fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h))
  have hpos : 0 < Nat.card (MulAction.stabilizer (B ⊓ C : Subgroup (Perm V)) v) := Nat.card_pos
  have hmul : Nat.card (MulAction.orbit (B ⊓ C : Subgroup (Perm V)) v) *
        Nat.card (MulAction.stabilizer (B ⊓ C : Subgroup (Perm V)) v) ≤
      (Nat.card α * Nat.card (MulAction.orbit (A ⊓ C : Subgroup (Perm V)) v)) *
        Nat.card (MulAction.stabilizer (B ⊓ C : Subgroup (Perm V)) v) := by
    calc _ = Nat.card (B ⊓ C : Subgroup (Perm V)) := hOS_B
      _ ≤ Nat.card α * Nat.card (A ⊓ C : Subgroup (Perm V)) := hcardBC
      _ = Nat.card α * (Nat.card (MulAction.orbit (A ⊓ C : Subgroup (Perm V)) v) *
            Nat.card (MulAction.stabilizer (A ⊓ C : Subgroup (Perm V)) v)) := by rw [← hOS_A]
      _ ≤ Nat.card α * (Nat.card (MulAction.orbit (A ⊓ C : Subgroup (Perm V)) v) *
            Nat.card (MulAction.stabilizer (B ⊓ C : Subgroup (Perm V)) v)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hstab)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-! ### 3. Unified hyperbolic-pair level counting -/

/-- For a nondegenerate quadratic form `Q` on `W` (`dim W ≥ 3`) over a finite field `K`,
every value `c : K` is attained by at least `(|K| - 1) * |K|^(dim W - 2)` nonzero vectors. -/
theorem card_quad_eq_c_ge {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W]
    (Q : QuadraticForm K W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (h3 : 3 ≤ Module.finrank K W) (c : K) :
    (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W - 2) ≤
      Nat.card {w : W // w ≠ 0 ∧ Q w = c} := by
  let _ : Module.Finite K W := Module.Finite.of_finite
  obtain ⟨e, f, -, hee, hff, hef⟩ := exists_hyperbolic_pair_quadratic Q hQ h3
  have he_self : QuadraticMap.polarBilin Q e e = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hee, smul_zero]
  have hf_self : QuadraticMap.polarBilin Q f f = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hff, smul_zero]
  have hfe : QuadraticMap.polarBilin Q f e = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact hef
  let U : Submodule K W := LinearMap.ker (QuadraticMap.polarBilin Q e) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q f)
  have hUdim : Module.finrank K W - 2 ≤ Module.finrank K U := by
    let φ : W →ₗ[K] (K × K) :=
      { toFun := fun w => (QuadraticMap.polarBilin Q e w, QuadraticMap.polarBilin Q f w)
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have hker : LinearMap.ker φ = U := by ext w; simp [φ, U, LinearMap.mem_ker]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hker] at hrn
    have hrg : Module.finrank K (LinearMap.range φ) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa [Module.finrank_prod, Module.finrank_self] using this
    omega
  have hcardU : Fintype.card K ^ (Module.finrank K W - 2) ≤ Nat.card U := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right Fintype.card_pos hUdim
  let ψ : Kˣ × U → {w : W // w ≠ 0 ∧ Q w = c} := fun ⟨a, u⟩ =>
    ⟨(a : K) • e + ((c - Q u.1) * (a : K)⁻¹) • f + u.1, by
      have hpf : QuadraticMap.polarBilin Q ((a : K) • e + ((c - Q u.1) * (a : K)⁻¹) • f + u.1) f = (a : K) := by
        have huf : QuadraticMap.polarBilin Q u.1 f = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact u.2.2
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hef, hf_self, huf]; ring
      refine ⟨fun h0 => a.ne_zero (by rw [h0, map_zero, LinearMap.zero_apply] at hpf; exact hpf.symm), ?_⟩
      have heu : QuadraticMap.polarBilin Q e u.1 = 0 := LinearMap.mem_ker.1 u.2.1
      have hfu : QuadraticMap.polarBilin Q f u.1 = 0 := LinearMap.mem_ker.1 u.2.2
      rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
        hee, hff, smul_zero, smul_zero, zero_add, zero_add,
        ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hef, heu, hfu, mul_zero, add_zero]
      have ha : (a : K) ≠ 0 := a.ne_zero
      field_simp [ha]; ring⟩
  have hinj : Function.Injective ψ := by
    rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ h
    have hval : (a₁ : K) • e + ((c - Q u₁.1) * (a₁ : K)⁻¹) • f + u₁.1 =
        (a₂ : K) • e + ((c - Q u₂.1) * (a₂ : K)⁻¹) • f + u₂.1 := congrArg Subtype.val h
    have hpf : ∀ (a : Kˣ) (u : U),
        QuadraticMap.polarBilin Q ((a : K) • e + ((c - Q u.1) * (a : K)⁻¹) • f + u.1) f = (a : K) := by
      intro a u
      have huf : QuadraticMap.polarBilin Q u.1 f = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact u.2.2
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hef, hf_self, huf]; ring
    have ha_eq : a₁ = a₂ := Units.ext (by
      have := congrArg (fun w => QuadraticMap.polarBilin Q w f) hval
      rwa [hpf, hpf] at this)
    subst ha_eq
    have hpe : ∀ (u : U),
        QuadraticMap.polarBilin Q ((a₁ : K) • e + ((c - Q u.1) * (a₁ : K)⁻¹) • f + u.1) e =
          (c - Q u.1) * (a₁ : K)⁻¹ := by
      intro u
      have hue : QuadraticMap.polarBilin Q u.1 e = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact u.2.1
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        he_self, hfe, hue]; ring
    have hcoeff : (c - Q u₁.1) * (a₁ : K)⁻¹ = (c - Q u₂.1) * (a₁ : K)⁻¹ := by
      have := congrArg (fun w => QuadraticMap.polarBilin Q w e) hval
      rwa [hpe, hpe] at this
    rw [hcoeff] at hval
    have hu_eq : u₁ = u₂ := Subtype.ext (add_left_cancel hval)
    rw [hu_eq]
  have hle := Nat.card_le_card_of_injective ψ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units] at hle
  exact (Nat.mul_le_mul_left _ hcardU).trans hle

/-- For a nondegenerate `σ`-Hermitian form `B` on `W` (`dim W ≥ 2`), every `σ`-fixed value `c : K`
is attained by at least `(|K| - 1) * |K|^(dim W - 2)` nonzero vectors. -/
theorem card_herm_eq_c_ge {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : W → W → K} (hB : IsHermitianForm σ B)
    (h2 : 2 ≤ Module.finrank K W) {c : K} (hc : σ c = c) :
    (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W - 2) ≤
      Nat.card {w : W // w ≠ 0 ∧ B w w = c} := by
  let _ : Module.Finite K W := Module.Finite.of_finite
  obtain ⟨e, f, -, hee, hff, hef⟩ := exists_hyperbolic_pair_hermitian hσ hne hB h2
  have hfe : B f e = 1 := by rw [hB.2.2.1, hef, map_one]
  have hσσ : ∀ x : K, σ (σ x) = x := fun x => by
    have := congrArg (fun f : K ≃+* K => f (σ x)) hσ.symm; simpa using this
  let U : Submodule K W :=
    { carrier := {w | B e w = 0 ∧ B f w = 0}
      add_mem' := fun hx hy => ⟨by rw [hB.1, hx.1, hy.1, add_zero], by rw [hB.1, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨hermitian_zero_right hB e, hermitian_zero_right hB f⟩
      smul_mem' := fun a _ hx => ⟨by rw [hB.2.1, hx.1, mul_zero], by rw [hB.2.1, hx.2, mul_zero]⟩ }
  have hUdim : Module.finrank K W - 2 ≤ Module.finrank K U := by
    let φ : W →ₗ[K] (K × K) :=
      { toFun := fun w => (B e w, B f w)
        map_add' := fun _ _ => by simp [hB.1]
        map_smul' := fun _ _ => by simp [hB.2.1] }
    have hker : LinearMap.ker φ = U := by ext w; simp [φ, U, LinearMap.mem_ker]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hker] at hrn
    have hrg : Module.finrank K (LinearMap.range φ) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa [Module.finrank_prod, Module.finrank_self] using this
    omega
  have hcardU : Fintype.card K ^ (Module.finrank K W - 2) ≤ Nat.card U := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right Fintype.card_pos hUdim
  have htr : ∀ u : U, ∃ t : K, t + σ t = c - B u.1 u.1 := fun u =>
    (hermitian_norm_trace_surjective σ hσ hne).2 (c - B u.1 u.1)
      (by rw [map_sub, hc, hermitian_self_fixed hB u.1])
  let tOf : U → K := fun u => Classical.choose (htr u)
  have htOf : ∀ u : U, tOf u + σ (tOf u) = c - B u.1 u.1 := fun u => Classical.choose_spec (htr u)
  let ψ : Kˣ × U → {w : W // w ≠ 0 ∧ B w w = c} := fun ⟨a, u⟩ =>
    ⟨(a : K) • e + (tOf u * (σ (a : K))⁻¹) • f + u.1, by
      have hbf : B f ((a : K) • e + (tOf u * (σ (a : K))⁻¹) • f + u.1) = (a : K) := by
        simp only [hB.1, hB.2.1, hfe, hff, u.2.2]; ring
      refine ⟨fun h0 => a.ne_zero (by rw [h0, hermitian_zero_right hB] at hbf; exact hbf.symm), ?_⟩
      have hue : B u.1 e = 0 := by rw [hB.2.2.1, u.2.1, map_zero]
      have huf : B u.1 f = 0 := by rw [hB.2.2.1, u.2.2, map_zero]
      have hσa : σ (a : K) ≠ 0 := by rw [ne_eq, map_eq_zero]; exact a.ne_zero
      simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
        hee, hff, hef, hfe, u.2.1, u.2.2, hue, huf, mul_zero, mul_one, add_zero, zero_add]
      rw [map_mul, map_inv₀, hσσ]
      have h1 : σ (a : K) * (tOf u * (σ (a : K))⁻¹) = tOf u := by field_simp [hσa]
      have h2 : σ (tOf u) * (a : K)⁻¹ * (a : K) = σ (tOf u) := by field_simp [a.ne_zero]
      rw [h1, h2]; linear_combination htOf u⟩
  have hinj : Function.Injective ψ := by
    rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ h
    have hval : (a₁ : K) • e + (tOf u₁ * (σ (a₁ : K))⁻¹) • f + u₁.1 =
        (a₂ : K) • e + (tOf u₂ * (σ (a₂ : K))⁻¹) • f + u₂.1 := congrArg Subtype.val h
    have hbf : ∀ (a : Kˣ) (u : U),
        B f ((a : K) • e + (tOf u * (σ (a : K))⁻¹) • f + u.1) = (a : K) := fun a u => by
      simp only [hB.1, hB.2.1, hfe, hff, u.2.2]; ring
    have ha_eq : a₁ = a₂ := Units.ext (by
      have := congrArg (B f) hval; rwa [hbf, hbf] at this)
    subst ha_eq
    have hbe : ∀ (u : U),
        B e ((a₁ : K) • e + (tOf u * (σ (a₁ : K))⁻¹) • f + u.1) = tOf u * (σ (a₁ : K))⁻¹ := fun u => by
      simp only [hB.1, hB.2.1, hee, hef, u.2.1]; ring
    have hcoeff : tOf u₁ * (σ (a₁ : K))⁻¹ = tOf u₂ * (σ (a₁ : K))⁻¹ := by
      have := congrArg (B e) hval; rwa [hbe, hbe] at this
    rw [hcoeff] at hval
    have hu_eq : u₁ = u₂ := Subtype.ext (add_left_cancel hval)
    rw [hu_eq]
  have hle := Nat.card_le_card_of_injective ψ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units] at hle
  exact (Nat.mul_le_mul_left _ hcardU).trans hle

/-! ### 4. Orthogonal complement and Witt-extension orbit lemmas -/

private theorem exists_nondeg_perp_general {K : Type*} [Field K] [Fintype K] {a0 : ℕ}
    (B : (Fin a0 → K) → (Fin a0 → K) → K)
    (haddL : ∀ x y z, B (x + y) z = B x z + B y z)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmulR : ∀ x (c : K) y, B x (c • y) = c * B x y)
    (hsmulL_zero : ∀ (c : K) x y, B x y = 0 → B (c • x) y = 0)
    (hsym0 : ∀ x y, B x y = 0 ↔ B y x = 0)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (T : Submodule K (Fin a0 → K)) :
    ∃ U₁ : Submodule K (Fin a0 → K),
      a0 - 2 * Module.finrank K T ≤ Module.finrank K U₁ ∧
      Disjoint T U₁ ∧
      (∀ t ∈ T, ∀ u ∈ U₁, B t u = 0) ∧
      (∀ u ∈ U₁, (∀ v ∈ U₁, B u v = 0) → u = 0) := by
  let V := Fin a0 → K
  have h0R : ∀ x : V, B x 0 = 0 := fun x => by
    have h := hsmulR x 0 0; simpa using h
  have h0L : ∀ y : V, B 0 y = 0 := fun y => (hsym0 0 y).2 (h0R y)
  have hsumL_zero : ∀ {m : ℕ} (s : Finset (Fin m)) (f : Fin m → V) (y : V),
      (∀ i ∈ s, B (f i) y = 0) → B (∑ i ∈ s, f i) y = 0 := by
    intro m s f y hf
    induction s using Finset.induction_on with
    | empty => simp [h0L]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, haddL, hf a (Finset.mem_insert_self a s),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), add_zero]
  have hspan_zero : ∀ (M : Submodule K V) (v : V),
      (∀ i, B ((Module.finBasis K M) i).1 v = 0) → ∀ w ∈ M, B w v = 0 := by
    intro M v hv w hw
    have hrepr := (Module.finBasis K M).sum_repr ⟨w, hw⟩
    have hw_eq : w = ∑ i, ((Module.finBasis K M).repr ⟨w, hw⟩ i) • ((Module.finBasis K M) i).1 := by
      calc w = M.subtype (∑ i, ((Module.finBasis K M).repr ⟨w, hw⟩ i) • (Module.finBasis K M) i) :=
            congrArg Subtype.val hrepr.symm
        _ = _ := by rw [map_sum]; rfl
    rw [hw_eq]
    exact hsumL_zero Finset.univ _ v fun i _ => hsmulL_zero _ _ _ (hv i)
  let perp : Submodule K V → Submodule K V := fun W =>
    { carrier := {v | ∀ w ∈ W, B w v = 0}
      add_mem' := fun hx hy w hw => by rw [haddR, hx w hw, hy w hw, add_zero]
      zero_mem' := fun w _ => h0R w
      smul_mem' := fun c _ hx w hw => by rw [hsmulR, hx w hw, mul_zero] }
  have hperp_dim : ∀ W : Submodule K V,
      Module.finrank K (perp W) + Module.finrank K W = a0 := by
    intro W
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let b := Module.finBasis K W
    let b' := Module.finBasis K W'
    let E : V →ₗ[K] (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W') → K) :=
      { toFun := fun v x => Sum.elim (fun i => B (b i).1 v) (fun j => B (b' j).1 v) x
        map_add' := fun u v => funext fun x => by cases x <;> simp [haddR]
        map_smul' := fun c u => funext fun x => by cases x <;> simp [hsmulR] }
    have hkerE : LinearMap.ker E = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      rw [Submodule.mem_bot]
      have hv1 : ∀ w ∈ W, B w v = 0 := hspan_zero W v fun i => by
        have := congrFun hv (Sum.inl i); simpa [E] using this
      have hv2 : ∀ w' ∈ W', B w' v = 0 := hspan_zero W' v fun j => by
        have := congrFun hv (Sum.inr j); simpa [E] using this
      refine hnd v fun x => (hsym0 v x).2 ?_
      have hx : x ∈ W ⊔ W' := by rw [hW'.sup_eq_top]; trivial
      obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 hx
      rw [haddL, hv1 w hw, hv2 w' hw', add_zero]
    have hW_add : Module.finrank K W + Module.finrank K W' = a0 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W W'
      rw [hW'.sup_eq_top, hW'.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun] at h
      exact h.symm
    have hE_surj : Function.Surjective E := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      have hrn := LinearMap.finrank_range_add_finrank_ker E
      rw [hkerE, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      have hcod : Module.finrank K (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W') → K) = a0 := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin, hW_add]
      omega
    let evalW : V →ₗ[K] (Fin (Module.finrank K W) → K) :=
      { toFun := fun v i => B (b i).1 v
        map_add' := fun u v => funext fun i => haddR _ u v
        map_smul' := fun c u => funext fun i => hsmulR _ c u }
    have hkerW : LinearMap.ker evalW = perp W := by
      ext v; constructor
      · intro hv; exact hspan_zero W v fun i => congrFun hv i
      · intro hv; funext i; exact hv (b i).1 (b i).2
    have hsurjW : Function.Surjective evalW := by
      intro g
      obtain ⟨v, hv⟩ := hE_surj (Sum.elim g 0)
      refine ⟨v, funext fun i => ?_⟩
      have := congrFun hv (Sum.inl i); simpa [E, evalW] using this
    have hrn := LinearMap.finrank_range_add_finrank_ker evalW
    rw [hkerW, LinearMap.range_eq_top.2 hsurjW, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  let U : Submodule K V := perp T
  have hU_dim : Module.finrank K U + Module.finrank K T = a0 := hperp_dim T
  have hUU_dim : Module.finrank K (perp U) + Module.finrank K U = a0 := hperp_dim U
  have hT_le : T ≤ perp U := fun t ht u hu => (hsym0 u t).2 (hu t ht)
  have hT_dim_eq : Module.finrank K T = Module.finrank K (perp U) := by omega
  have hperpU_eq : T = perp U := Submodule.eq_of_le_of_finrank_eq hT_le hT_dim_eq
  let R : Submodule K V := T ⊓ U
  let R_in_U : Submodule K U := R.comap U.subtype
  obtain ⟨U₁', hU₁'⟩ := Submodule.exists_isCompl R_in_U
  let U₁ : Submodule K V := U₁'.map U.subtype
  have hU₁_le_U : U₁ ≤ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hDisj : Disjoint T U₁ := by
    rw [Submodule.disjoint_def]; rintro x hxT ⟨u, hu, rfl⟩
    have hbot : u ∈ R_in_U ⊓ U₁' := ⟨⟨hxT, u.2⟩, hu⟩
    rw [hU₁'.inf_eq_bot, Submodule.mem_bot] at hbot
    exact congrArg Subtype.val hbot
  have hsup : R ⊔ U₁ = U := by
    ext x; constructor
    · intro hx; exact sup_le inf_le_right hU₁_le_U hx
    · intro hx
      have hmem : (⟨x, hx⟩ : U) ∈ R_in_U ⊔ U₁' := by rw [hU₁'.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
      exact Submodule.mem_sup.2 ⟨a.1, ha, b.1, ⟨b, hb, rfl⟩, congrArg Subtype.val hab⟩
  have hinf : R ⊓ U₁ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hxR, hxU₁⟩
    exact (Submodule.mem_bot K).2 (Submodule.disjoint_def.1 hDisj x hxR.1 hxU₁)
  have hdimU₁ : a0 - 2 * Module.finrank K T ≤ Module.finrank K U₁ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq R U₁
    rw [hsup, hinf, finrank_bot, add_zero] at h
    have hRle : Module.finrank K R ≤ Module.finrank K T := Submodule.finrank_mono inf_le_left
    omega
  refine ⟨U₁, hdimU₁, hDisj, fun t ht u hu => hU₁_le_U hu t ht, fun u hu huv => ?_⟩
  have hu_perpU : u ∈ perp U := by
    intro w hw
    rw [← hsup] at hw
    obtain ⟨r, hr, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    rw [haddL, hU₁_le_U hu r hr.1, (hsym0 v u).2 (huv v hv), add_zero]
  rw [← hperpU_eq] at hu_perpU
  exact Submodule.disjoint_def.1 hDisj u hu_perpU hu

private theorem exists_nondeg_perp_quad {K : Type*} [Field K] [Fintype K] {a0 : ℕ}
    (Q : QuadraticForm K (Fin a0 → K)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (T : Submodule K (Fin a0 → K)) :
    ∃ U₁ : Submodule K (Fin a0 → K),
      a0 - 2 * Module.finrank K T ≤ Module.finrank K U₁ ∧
      Disjoint T U₁ ∧
      (∀ t ∈ T, ∀ u ∈ U₁, QuadraticMap.polarBilin Q t u = 0) ∧
      (QuadraticMap.polarBilin (Q.comp U₁.subtype)).Nondegenerate := by
  obtain ⟨U₁, hdim, hdisj, horth, hnd⟩ :=
    exists_nondeg_perp_general (fun x y => QuadraticMap.polarBilin Q x y)
      (fun x y z => by simp) (fun x y z => by simp)
      (fun x c y => by simp) (fun c x y h => by simp [h])
      (fun x y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        ← QuadraticMap.polarBilin_apply_apply])
      (fun v hv => hQ.1 v hv) T
  refine ⟨U₁, hdim, hdisj, horth, ?_⟩
  refine ⟨fun ⟨u, hu⟩ huv => Subtype.ext (hnd u hu fun v hv => ?_),
          fun ⟨v, hv⟩ hvu => Subtype.ext (hnd v hv fun u hu => ?_)⟩
  · have h := huv ⟨v, hv⟩
    simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using h
  · have h := hvu ⟨u, hu⟩
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] at h
    simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using h

private theorem exists_nondeg_perp_herm {K : Type*} [Field K] [Fintype K] {a0 : ℕ}
    {σ : K ≃+* K} {B : (Fin a0 → K) → (Fin a0 → K) → K} (hB : IsHermitianForm σ B)
    (T : Submodule K (Fin a0 → K)) :
    ∃ U₁ : Submodule K (Fin a0 → K),
      a0 - 2 * Module.finrank K T ≤ Module.finrank K U₁ ∧
      Disjoint T U₁ ∧
      (∀ t ∈ T, ∀ u ∈ U₁, B t u = 0) ∧
      IsHermitianForm σ (fun x y : U₁ => B x.1 y.1) := by
  obtain ⟨U₁, hdim, hdisj, horth, hnd⟩ :=
    exists_nondeg_perp_general B
      (fun x y z => hermitian_add_left hB x y z)
      (fun x y z => hB.1 x y z)
      (fun x c y => hB.2.1 c x y)
      (fun c x y h => by rw [hermitian_smul_left hB, h, mul_zero])
      (fun x y => by rw [hB.2.2.1 x y, map_eq_zero])
      (fun v hv => hB.2.2.2 v hv) T
  exact ⟨U₁, hdim, hdisj, horth,
    fun x y z => hB.1 x.1 y.1 z.1,
    fun c x y => hB.2.1 c x.1 y.1,
    fun x y => hB.2.2.1 x.1 y.1,
    fun ⟨u, hu⟩ huv => Subtype.ext (hnd u hu fun v hv => huv ⟨v, hv⟩)⟩

/-- Coordinate isomorphism `S × K ≃ₗ[K] (S ⊔ K ∙ v)` when `v ∉ S`. -/
private def supSpanEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) {v : V} (hv : v ∉ S) :
    (S × K) ≃ₗ[K] ↥(S ⊔ K ∙ v) :=
  LinearEquiv.ofBijective
    ({ toFun := fun p => ⟨p.1.1 + p.2 • v, Submodule.add_mem_sup p.1.2
         (Submodule.smul_mem _ _ (Submodule.subset_span rfl))⟩
       map_add' := fun _ _ => Subtype.ext (by simp [add_smul]; abel)
       map_smul' := fun _ _ => Subtype.ext (by simp [smul_add, smul_smul]) } :
      (S × K) →ₗ[K] ↥(S ⊔ K ∙ v))
    ⟨by
      rintro ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ h
      have hval : s₁.1 + c₁ • v = s₂.1 + c₂ • v := congrArg Subtype.val h
      have hc : c₁ = c₂ := by
        by_contra hne
        have hsub : (c₁ - c₂) • v = s₂.1 - s₁.1 := by
          rw [sub_smul, sub_eq_sub_iff_add_eq_add]
          calc c₁ • v + s₁.1 = s₁.1 + c₁ • v := add_comm _ _
            _ = s₂.1 + c₂ • v := hval
        have hvmem : v ∈ S := by
          have : v = (c₁ - c₂)⁻¹ • (s₂.1 - s₁.1) := by
            rw [← hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]
          rw [this]; exact S.smul_mem _ (S.sub_mem s₂.2 s₁.2)
        exact hv hvmem
      subst hc
      exact Prod.ext (Subtype.ext (add_right_cancel hval)) rfl,
     fun ⟨x, hx⟩ => by
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      exact ⟨(⟨s, hs⟩, c), rfl⟩⟩

/-- Witt extension fixing a subspace `S` pointwise and shifting `v ∉ S` to `v + r` for a singular
vector `r ⊥ (S ⊔ K ∙ v)` with `v + r ∉ S`. -/
private theorem witt_shift_quad (hWitt : WittGeneral) {K : Type} [Field K] [Fintype K] {a0 : ℕ}
    (Q : QuadraticForm K (Fin a0 → K)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (S : Submodule K (Fin a0 → K)) {v r : Fin a0 → K}
    (hv : v ∉ S) (hvr : v + r ∉ S) (hr0 : Q r = 0)
    (horth : ∀ x ∈ S ⊔ K ∙ v, QuadraticMap.polarBilin Q x r = 0) :
    ∃ g ∈ GOV K (Fin a0 → K) Q, (∀ s ∈ S, g s = s) ∧ g v = v + r := by
  let e1 := supSpanEquiv S hv
  let e2 := supSpanEquiv S hvr
  let φ : ↥(S ⊔ K ∙ v) ≃ₗ[K] ↥(S ⊔ K ∙ (v + r)) := e1.symm.trans e2
  have hφ_apply : ∀ (s : S) (c : K),
      (φ (e1 (s, c))).1 = s.1 + c • (v + r) := fun s c => by
    change (e2 (e1.symm (e1 (s, c)))).1 = _
    rw [e1.symm_apply_apply]; rfl
  have hQφ : ∀ x : ↥(S ⊔ K ∙ v), Q (φ x).1 = Q x.1 := by
    intro x
    obtain ⟨⟨s, c⟩, rfl⟩ := e1.surjective x
    rw [hφ_apply]
    change Q (s.1 + c • (v + r)) = Q (s.1 + c • v)
    have hadd : s.1 + c • (v + r) = (s.1 + c • v) + c • r := by rw [smul_add]; abel
    have horth_sc : QuadraticMap.polarBilin Q (s.1 + c • v) r = 0 := horth _ (e1 (s, c)).2
    rw [hadd, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hr0, smul_zero, add_zero,
      ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul,
      horth_sc, mul_zero, add_zero]
  obtain ⟨L, hQL, hLφ⟩ := hWitt.2 K a0 Q hQ _ _ φ hQφ
  refine ⟨L.toEquiv, ⟨L, rfl, hQL⟩, ?_, ?_⟩
  · intro s hs
    have h2 := hLφ (e1 (⟨s, hs⟩, 0))
    rw [hφ_apply] at h2
    change L (s + (0 : K) • v) = s + (0 : K) • (v + r) at h2
    simpa using h2
  · have h2 := hLφ (e1 (0, 1))
    rw [hφ_apply] at h2
    change L ((0 : Fin a0 → K) + (1 : K) • v) = (0 : Fin a0 → K) + (1 : K) • (v + r) at h2
    simpa using h2

/-- Witt extension fixing a subspace `S` pointwise and shifting `v ∉ S` to `v + r` for an isotropic
vector `r ⊥ (S ⊔ K ∙ v)` with `v + r ∉ S`. -/
private theorem witt_shift_herm (hWitt : WittGeneral) {K : Type} [Field K] [Fintype K] {a0 : ℕ}
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : (Fin a0 → K) → (Fin a0 → K) → K} (hB : IsHermitianForm σ B)
    (S : Submodule K (Fin a0 → K)) {v r : Fin a0 → K}
    (hv : v ∉ S) (hvr : v + r ∉ S) (hr0 : B r r = 0)
    (horth : ∀ x ∈ S ⊔ K ∙ v, B x r = 0) :
    ∃ g ∈ GUV K (Fin a0 → K) B, (∀ s ∈ S, g s = s) ∧ g v = v + r := by
  let e1 := supSpanEquiv S hv
  let e2 := supSpanEquiv S hvr
  let φ : ↥(S ⊔ K ∙ v) ≃ₗ[K] ↥(S ⊔ K ∙ (v + r)) := e1.symm.trans e2
  have hφ_apply : ∀ (s : S) (c : K),
      (φ (e1 (s, c))).1 = s.1 + c • (v + r) := fun s c => by
    change (e2 (e1.symm (e1 (s, c)))).1 = _
    rw [e1.symm_apply_apply]; rfl
  have horth' : ∀ x ∈ S ⊔ K ∙ v, B r x = 0 := fun x hx => by
    rw [hB.2.2.1, horth x hx, map_zero]
  have hBφ : ∀ x y : ↥(S ⊔ K ∙ v), B (φ x).1 (φ y).1 = B x.1 y.1 := by
    intro x y
    obtain ⟨⟨s₁, c₁⟩, rfl⟩ := e1.surjective x
    obtain ⟨⟨s₂, c₂⟩, rfl⟩ := e1.surjective y
    rw [hφ_apply, hφ_apply]
    change B (s₁.1 + c₁ • (v + r)) (s₂.1 + c₂ • (v + r)) = B (s₁.1 + c₁ • v) (s₂.1 + c₂ • v)
    have h1 : s₁.1 + c₁ • (v + r) = (s₁.1 + c₁ • v) + c₁ • r := by rw [smul_add]; abel
    have h2 : s₂.1 + c₂ • (v + r) = (s₂.1 + c₂ • v) + c₂ • r := by rw [smul_add]; abel
    have horth1 : B (s₁.1 + c₁ • v) r = 0 := horth _ (e1 (s₁, c₁)).2
    have horth2 : B r (s₂.1 + c₂ • v) = 0 := horth' _ (e1 (s₂, c₂)).2
    rw [h1, h2, hermitian_add_left hB, hB.1 (s₁.1 + c₁ • v), hB.1 (c₁ • r),
      hermitian_smul_left hB, hermitian_smul_left hB, hB.2.1, hB.2.1, hr0, horth1, horth2]
    ring
  obtain ⟨L, hBL, hLφ⟩ := hWitt.1 K σ a0 B hσ hne hB _ _ φ hBφ
  refine ⟨L.toEquiv, ⟨L, rfl, hBL⟩, ?_, ?_⟩
  · intro s hs
    have h2 := hLφ (e1 (⟨s, hs⟩, 0))
    rw [hφ_apply] at h2
    change L (s + (0 : K) • v) = s + (0 : K) • (v + r) at h2
    simpa using h2
  · have h2 := hLφ (e1 (0, 1))
    rw [hφ_apply] at h2
    change L ((0 : Fin a0 → K) + (1 : K) • v) = (0 : Fin a0 → K) + (1 : K) • (v + r) at h2
    simpa using h2

/-- 1D coordinate isomorphism `K ≃ₗ[K] (K ∙ v)` when `v ≠ 0`. -/
private def spanSingletonEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : V} (hv : v ≠ 0) : K ≃ₗ[K] ↥(K ∙ v) :=
  LinearEquiv.ofBijective
    ({ toFun := fun c => ⟨c • v, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
       map_add' := fun _ _ => Subtype.ext (add_smul _ _ _)
       map_smul' := fun c x => Subtype.ext (mul_smul c x v) } : K →ₗ[K] ↥(K ∙ v))
    ⟨fun a b h => smul_left_injective K hv (Subtype.mk.inj h),
     fun ⟨x, hx⟩ => by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx; exact ⟨c, rfl⟩⟩

private theorem finrank_span_singleton_le_one {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (v : V) :
    Module.finrank K (K ∙ v) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [(spanSingletonEquiv (K := K) hv).symm.finrank_eq, Module.finrank_self]

/-- Orbit lower bound for any `G₀ ≥ Ω(V, Q)`: `q^{a0} ≤ 4 * q^2 * |G₀ · v|` for all `v ≠ 0`. -/
theorem orth_orbit_card_ge (hWitt : WittGeneral) (hTrans : ClassicalPolarGeneration)
    {p e a0 : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha0 : 5 ≤ a0)
    (Q : QuadraticForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G₀ : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hOm : OmegaV (GaloisField p e) (Fin a0 → GaloisField p e) Q ≤ G₀)
    {v : Fin a0 → GaloisField p e} (hv : v ≠ 0) :
    (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 * Nat.card (MulAction.orbit G₀ v) := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hq2 : 2 ≤ p ^ e := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hlev := card_quad_eq_c_ge Q hQnd (by rw [Module.finrank_fin_fun]; omega) (Q v)
  rw [Module.finrank_fin_fun, hcardK] at hlev
  have hsub : ∀ w : {w : V // w ≠ 0 ∧ Q w = Q v}, w.1 ∈ MulAction.orbit (GOV K V Q) v := by
    rintro ⟨w, hw0, hQw⟩
    let φ : ↥(K ∙ v) ≃ₗ[K] ↥(K ∙ w) :=
      (spanSingletonEquiv hv).symm.trans (spanSingletonEquiv hw0)
    have hQφ : ∀ x : ↥(K ∙ v), Q (φ x).1 = Q x.1 := by
      intro x
      obtain ⟨c, rfl⟩ := (spanSingletonEquiv hv).surjective x
      have h1 : (φ (spanSingletonEquiv hv c)).1 = c • w := by
        change (spanSingletonEquiv hw0 ((spanSingletonEquiv hv).symm (spanSingletonEquiv hv c))).1 = _
        rw [(spanSingletonEquiv hv).symm_apply_apply]; rfl
      rw [h1]
      change Q (c • w) = Q (c • v)
      rw [QuadraticMap.map_smul, QuadraticMap.map_smul, hQw]
    obtain ⟨L, hQL, hLφ⟩ := hWitt.2 K a0 Q hQnd _ _ φ hQφ
    refine ⟨⟨L.toEquiv, L, rfl, hQL⟩, ?_⟩
    change L v = w
    have h2 := hLφ (spanSingletonEquiv hv 1)
    change L ((1 : K) • v) = (φ (spanSingletonEquiv hv 1)).1 at h2
    have h3 : (φ (spanSingletonEquiv hv 1)).1 = w := by
      change (spanSingletonEquiv hw0 ((spanSingletonEquiv hv).symm (spanSingletonEquiv hv 1))).1 = w
      rw [(spanSingletonEquiv hv).symm_apply_apply]
      change (1 : K) • w = w; rw [one_smul]
    rw [one_smul, h3] at h2; exact h2
  have hGOV_ge : (p ^ e - 1) * (p ^ e) ^ (a0 - 2) ≤ Nat.card (MulAction.orbit (GOV K V Q) v) :=
    hlev.trans (Nat.card_le_card_of_injective (fun w => ⟨w.1, hsub w⟩) fun _ _ h =>
      Subtype.ext (Subtype.mk.inj h))
  let Qgrp := GOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GOV K V Q)
  let _ : Finite Qgrp := inferInstance
  have hidx_eq : Nat.card Qgrp = if p = 2 then 2 else 4 := by
    change ((OmegaV K V Q).subgroupOf (GOV K V Q)).index = _
    exact card_GOV_index_OmegaV hTrans he ha0 Q hQnd
  have horb := orbit_card_le_mul_of_witness (A := OmegaV K V Q) (B := GOV K V Q) (C := ⊤)
    (OmegaV_le_GOV Q) (QuotientGroup.mk : GOV K V Q → Qgrp)
    (fun g₁ g₂ h => (QuotientGroup.eq (s := (OmegaV K V Q).subgroupOf (GOV K V Q))).1 h) v
  have hinf_eq : ∀ H : Subgroup (Perm V),
      Nat.card (MulAction.orbit (H ⊓ ⊤ : Subgroup (Perm V)) v) = Nat.card (MulAction.orbit H v) := fun H =>
    Nat.card_congr (Equiv.subtypeEquivRight fun w => by simp [MulAction.mem_orbit_iff])
  rw [hinf_eq, hinf_eq, hidx_eq] at horb
  have hOm_le_G0 : Nat.card (MulAction.orbit (OmegaV K V Q) v) ≤ Nat.card (MulAction.orbit G₀ v) :=
    Nat.card_le_card_of_injective
      (fun w => ⟨w.1, by obtain ⟨⟨g, hg⟩, hgw⟩ := w.2; exact ⟨⟨g, hOm hg⟩, hgw⟩⟩)
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have h4Om : (p ^ e - 1) * (p ^ e) ^ (a0 - 2) ≤ 4 * Nat.card (MulAction.orbit G₀ v) := by
    have hle4 : (if p = 2 then 2 else 4) ≤ 4 := by split_ifs <;> omega
    exact hGOV_ge.trans (horb.trans ((Nat.mul_le_mul_right _ hle4).trans (Nat.mul_le_mul_left _ hOm_le_G0)))
  have hpow : (p ^ e) ^ 2 * (p ^ e) ^ (a0 - 2) = (p ^ e) ^ a0 := by
    rw [← pow_add, show 2 + (a0 - 2) = a0 by omega]
  calc (p ^ e) ^ a0 ≤ (p ^ e - 1) * (p ^ e) ^ a0 :=
        Nat.le_mul_of_pos_left _ (by omega)
    _ = (p ^ e) ^ 2 * ((p ^ e - 1) * (p ^ e) ^ (a0 - 2)) := by rw [← hpow]; ring
    _ ≤ (p ^ e) ^ 2 * (4 * Nat.card (MulAction.orbit G₀ v)) := Nat.mul_le_mul_left _ h4Om
    _ = 4 * (p ^ e) ^ 2 * Nat.card (MulAction.orbit G₀ v) := by ring

/-- Orbit lower bound for any `G₀ ≥ SU(V, B)`: `q^{a0} ≤ 4 * q^2 * |G₀ · v|` for all `v ≠ 0`. -/
theorem unitary_orbit_card_ge (hWitt : WittGeneral)
    {p f a0 : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (ha0 : 2 ≤ a0)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    {B : (Fin a0 → GaloisField p (2 * f)) → (Fin a0 → GaloisField p (2 * f)) → GaloisField p (2 * f)}
    (hB : IsHermitianForm σ B)
    {G₀ : Subgroup (Perm (Fin a0 → GaloisField p (2 * f)))}
    (hSU : SUV (GaloisField p (2 * f)) (Fin a0 → GaloisField p (2 * f)) B ≤ G₀)
    {v : Fin a0 → GaloisField p (2 * f)} (hv : v ≠ 0) :
    (p ^ (2 * f)) ^ a0 ≤ 4 * (p ^ (2 * f)) ^ 2 * Nat.card (MulAction.orbit G₀ v) := by
  let K := GaloisField p (2 * f); let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ (2 * f) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * f) (by omega)]
  have hq2 : 2 ≤ p ^ (2 * f) := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ (2 * f) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlev := card_herm_eq_c_ge hσ hne hB (by rw [Module.finrank_fin_fun]; omega)
    (hermitian_self_fixed hB v)
  rw [Module.finrank_fin_fun, hcardK] at hlev
  have hsub : ∀ w : {w : V // w ≠ 0 ∧ B w w = B v v}, w.1 ∈ MulAction.orbit (GUV K V B) v := by
    rintro ⟨w, hw0, hBw⟩
    let φ : ↥(K ∙ v) ≃ₗ[K] ↥(K ∙ w) :=
      (spanSingletonEquiv hv).symm.trans (spanSingletonEquiv hw0)
    have hBφ : ∀ x y : ↥(K ∙ v), B (φ x).1 (φ y).1 = B x.1 y.1 := by
      intro x y
      obtain ⟨c₁, rfl⟩ := (spanSingletonEquiv hv).surjective x
      obtain ⟨c₂, rfl⟩ := (spanSingletonEquiv hv).surjective y
      have h1 : (φ (spanSingletonEquiv hv c₁)).1 = c₁ • w := by
        change (spanSingletonEquiv hw0 ((spanSingletonEquiv hv).symm (spanSingletonEquiv hv c₁))).1 = _
        rw [(spanSingletonEquiv hv).symm_apply_apply]; rfl
      have h2 : (φ (spanSingletonEquiv hv c₂)).1 = c₂ • w := by
        change (spanSingletonEquiv hw0 ((spanSingletonEquiv hv).symm (spanSingletonEquiv hv c₂))).1 = _
        rw [(spanSingletonEquiv hv).symm_apply_apply]; rfl
      rw [h1, h2]
      change B (c₁ • w) (c₂ • w) = B (c₁ • v) (c₂ • v)
      rw [hermitian_smul_left hB, hB.2.1, hermitian_smul_left hB, hB.2.1, hBw]
    obtain ⟨L, hBL, hLφ⟩ := hWitt.1 K σ a0 B hσ hne hB _ _ φ hBφ
    refine ⟨⟨L.toEquiv, L, rfl, hBL⟩, ?_⟩
    change L v = w
    have h2 := hLφ (spanSingletonEquiv hv 1)
    change L ((1 : K) • v) = (φ (spanSingletonEquiv hv 1)).1 at h2
    have h3 : (φ (spanSingletonEquiv hv 1)).1 = w := by
      change (spanSingletonEquiv hw0 ((spanSingletonEquiv hv).symm (spanSingletonEquiv hv 1))).1 = w
      rw [(spanSingletonEquiv hv).symm_apply_apply]
      change (1 : K) • w = w; rw [one_smul]
    rw [one_smul, h3] at h2; exact h2
  have hGUV_ge : (p ^ (2 * f) - 1) * (p ^ (2 * f)) ^ (a0 - 2) ≤
      Nat.card (MulAction.orbit (GUV K V B) v) :=
    hlev.trans (Nat.card_le_card_of_injective (fun w => ⟨w.1, hsub w⟩) fun _ _ h =>
      Subtype.ext (Subtype.mk.inj h))
  obtain ⟨φdet, hφdet⟩ := GUV_det_witness B
  have horb := orbit_card_le_mul_of_witness (A := SUV K V B) (B := GUV K V B) (C := ⊤)
    inf_le_left φdet hφdet v
  have hinf_eq : ∀ H : Subgroup (Perm V),
      Nat.card (MulAction.orbit (H ⊓ ⊤ : Subgroup (Perm V)) v) = Nat.card (MulAction.orbit H v) := fun H =>
    Nat.card_congr (Equiv.subtypeEquivRight fun w => by simp [MulAction.mem_orbit_iff])
  rw [hinf_eq, hinf_eq, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units, hcardK] at horb
  have hSU_ge : (p ^ (2 * f)) ^ (a0 - 2) ≤ Nat.card (MulAction.orbit (SUV K V B) v) :=
    Nat.le_of_mul_le_mul_left (hGUV_ge.trans horb) (by omega)
  have hSU_le_G0 : Nat.card (MulAction.orbit (SUV K V B) v) ≤ Nat.card (MulAction.orbit G₀ v) :=
    Nat.card_le_card_of_injective
      (fun w => ⟨w.1, by obtain ⟨⟨g, hg⟩, hgw⟩ := w.2; exact ⟨⟨g, hSU hg⟩, hgw⟩⟩)
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have hpow : (p ^ (2 * f)) ^ 2 * (p ^ (2 * f)) ^ (a0 - 2) = (p ^ (2 * f)) ^ a0 := by
    rw [← pow_add, show 2 + (a0 - 2) = a0 by omega]
  calc (p ^ (2 * f)) ^ a0 = (p ^ (2 * f)) ^ 2 * (p ^ (2 * f)) ^ (a0 - 2) := hpow.symm
    _ ≤ (p ^ (2 * f)) ^ 2 * Nat.card (MulAction.orbit G₀ v) :=
        Nat.mul_le_mul_left _ (hSU_ge.trans hSU_le_G0)
    _ ≤ 4 * (p ^ (2 * f)) ^ 2 * Nat.card (MulAction.orbit G₀ v) := by
        nlinarith [Nat.zero_le ((p ^ (2 * f)) ^ 2 * Nat.card (MulAction.orbit G₀ v))]

/-- `hmany` hypothesis for `Geometry.cstar_iff_aff` when `VTrans ⊔ Ω(V, Q) ≤ tr ι G` (`a0 ≥ 14`). -/
theorem orth_hmany_of_omegaV (hWitt : WittGeneral) (hTrans : ClassicalPolarGeneration)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {p e a0 : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    (Q : QuadraticForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G : Subgroup (Perm Ω)} (ι : Ω ≃ (Fin a0 → GaloisField p e))
    (hT : VTrans (GaloisField p e) a0 ≤ Geometry.tr ι G)
    (hOm : OmegaV (GaloisField p e) (Fin a0 → GaloisField p e) Q ≤ Geometry.tr ι G)
    {x y z : Ω} (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z)
    (hnc : ¬ AffOnLine (K := GaloisField p e) (ι x) (ι y) (ι z)) :
    Fintype.card Ω ≤ Nat.card {z' : Ω // z' ≠ x ∧ z' ≠ y ∧
      ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'} ^ 2 := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hcardΩ : Fintype.card Ω = (p ^ e) ^ a0 := by
    rw [Geometry.card_V ι, Nat.card_eq_fintype_card, hcardK]
  let u : V := ι y - ι x
  let v : V := ι z - ι x
  have hv_not_S : v ∉ K ∙ u := by
    intro hv; obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hv
    change t • (ι y - ι x) = ι z - ι x at ht
    exact hnc ⟨t, by rw [ht]; abel⟩
  let S : Submodule K V := K ∙ u
  let T : Submodule K V := S ⊔ K ∙ v
  have hTdim : Module.finrank K T ≤ 2 := by
    have h1 : Module.finrank K T + Module.finrank K ↥(S ⊓ (K ∙ v)) =
        Module.finrank K S + Module.finrank K ↥(K ∙ v) :=
      Submodule.finrank_sup_add_finrank_inf_eq S (K ∙ v)
    have hS : Module.finrank K S ≤ 1 := finrank_span_singleton_le_one u
    have hV : Module.finrank K ↥(K ∙ v) ≤ 1 := finrank_span_singleton_le_one v
    omega
  obtain ⟨U₁, hU₁dim, hDisj, horth, hU₁nd⟩ := exists_nondeg_perp_quad Q hQnd T
  have hU₁ge : a0 - 4 ≤ Module.finrank (GaloisField p e) U₁ :=
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hTdim) a0).trans hU₁dim
  have hU₁geK : a0 - 4 ≤ Module.finrank K U₁ := hU₁ge
  have hlev := card_quad_eq_c_ge (Q.comp U₁.subtype) hU₁nd (by omega) 0
  rw [hcardK] at hlev
  have hq2 : 2 ≤ p ^ e := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hlev2 : (p ^ e - 1) * (p ^ e) ^ (a0 - 6) ≤
      Nat.card {r : U₁ // r ≠ 0 ∧ Q r.1 = 0} := by
    refine le_trans ?_ hlev
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  let Cstab : Subgroup (Perm V) := MulAction.stabilizer (Perm V) u
  have hGOV_orb : (p ^ e - 1) * (p ^ e) ^ (a0 - 6) ≤
      Nat.card (MulAction.orbit (GOV K V Q ⊓ Cstab : Subgroup (Perm V)) v) := by
    refine hlev2.trans (Nat.card_le_card_of_injective
      (fun r : {r : U₁ // r ≠ 0 ∧ Q r.1 = 0} => ⟨v + r.1.1, by
        have hvr : v + r.1.1 ∉ S := fun hmem => by
          have hrT : r.1.1 ∈ T := by
            have hvT : v ∈ T := Submodule.mem_sup_right (Submodule.subset_span rfl)
            have hvrT : v + r.1.1 ∈ T := Submodule.mem_sup_left hmem
            simpa using T.sub_mem hvrT hvT
          exact r.2.1 (Subtype.ext (Submodule.disjoint_def.1 hDisj r.1.1 hrT r.1.2))
        obtain ⟨g, hg, hgS, hgv⟩ := witt_shift_quad hWitt Q hQnd S hv_not_S hvr r.2.2
          fun t ht => horth t ht r.1.1 r.1.2
        exact ⟨⟨g, hg, hgS u (Submodule.subset_span rfl)⟩, hgv⟩⟩)
      fun r₁ r₂ h => Subtype.ext (Subtype.ext (add_left_cancel (congrArg Subtype.val h))))
  let Qgrp := GOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GOV K V Q)
  let _ : Finite Qgrp := inferInstance
  have hidx_eq : Nat.card Qgrp = if p = 2 then 2 else 4 := by
    change ((OmegaV K V Q).subgroupOf (GOV K V Q)).index = _
    exact card_GOV_index_OmegaV hTrans he (by omega) Q hQnd
  have horb := orbit_card_le_mul_of_witness (A := OmegaV K V Q) (B := GOV K V Q) (C := Cstab)
    (OmegaV_le_GOV Q) (QuotientGroup.mk : GOV K V Q → Qgrp)
    (fun g₁ g₂ h => (QuotientGroup.eq (s := (OmegaV K V Q).subgroupOf (GOV K V Q))).1 h) v
  rw [hidx_eq] at horb
  -- Embed `orbit (OmegaV ⊓ stab u) v` into `{z' // z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'}`.
  have hemb : Nat.card (MulAction.orbit (OmegaV K V Q ⊓ Cstab : Subgroup (Perm V)) v) ≤
      Nat.card {z' : Ω // z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'} := by
    refine Nat.card_le_card_of_injective
      (fun w : MulAction.orbit (OmegaV K V Q ⊓ Cstab : Subgroup (Perm V)) v => ⟨ι.symm (ι x + w.1), by
        obtain ⟨⟨g₀, hg₀Om, hg₀u⟩, hw⟩ := w.2
        change g₀ v = w.1 at hw
        change g₀ u = u at hg₀u
        obtain ⟨L, hLg₀, _⟩ := (OmegaV_le_GOV Q hg₀Om)
        have hg₀_eq : ∀ y, g₀ y = L y := fun y => congrArg (fun e : Perm V => e y) hLg₀
        have hg₀_add : ∀ a b, g₀ (a + b) = g₀ a + g₀ b := fun a b => by
          rw [hg₀_eq, hg₀_eq, hg₀_eq, L.map_add]
        have hg₀_0 : g₀ 0 = 0 := by rw [hg₀_eq, L.map_zero]
        have hw_ne0 : w.1 ≠ 0 := by
          rw [← hw]; intro h0
          have hv0 : v = 0 := g₀.injective (h0.trans hg₀_0.symm)
          exact hv_not_S (hv0 ▸ S.zero_mem)
        have hw_neu : w.1 ≠ u := by
          rw [← hw]; intro hu'
          have hvu : v = u := g₀.injective (hu'.trans hg₀u.symm)
          exact hv_not_S (hvu ▸ Submodule.subset_span rfl)
        have hzx : ι.symm (ι x + w.1) ≠ x := fun h => hw_ne0 (by
          have := congrArg ι h; simp only [Equiv.apply_symm_apply] at this
          exact add_left_cancel (this.trans (add_zero (ι x)).symm))
        have hzy : ι.symm (ι x + w.1) ≠ y := fun h => hw_neu (by
          have := congrArg ι h; simp only [Equiv.apply_symm_apply] at this
          exact eq_sub_of_add_eq' this)
        refine ⟨hzx, hzy, ?_⟩
        let g' : Perm V := Equiv.addRight (ι x - g₀ (ι x)) * g₀
        have hg'_mem : g' ∈ Geometry.tr ι G :=
          (Geometry.tr ι G).mul_mem (hT ⟨ι x - g₀ (ι x), rfl⟩) (hOm hg₀Om)
        obtain ⟨g, hg, hgg'⟩ := Geometry.exists_of_mem_tr hg'_mem
        have hmove := Geometry.affine_move hg₀_add (ι x) v
        have hmoveU := Geometry.affine_move hg₀_add (ι x) u
        refine ⟨g, hg, ?_, ?_, ?_⟩
        · exact ι.injective (by rw [← hgg']; exact hmove.1)
        · exact ι.injective (by
            rw [← hgg', show ι y = ι x + u from by simp [u]]
            rw [hmoveU.2, hg₀u])
        · exact ι.injective (by
            rw [← hgg', Equiv.apply_symm_apply, show ι z = ι x + v from by simp [v], hmove.2, hw])⟩)
      fun w₁ w₂ h => by
        dsimp only at h
        exact Subtype.ext (add_left_cancel (ι.symm.injective (congrArg Subtype.val h)))
  set O := Nat.card {z' : Ω // z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'}
  have hO_bound : (p ^ e - 1) * (p ^ e) ^ (a0 - 6) ≤ (if p = 2 then 2 else 4) * O :=
    hGOV_orb.trans (horb.trans (Nat.mul_le_mul_left _ hemb))
  rw [hcardΩ]
  split_ifs at hO_bound with hp2
  · -- `p = 2`: `2 * O ≥ (q - 1) * q^(a0 - 6) ≥ q^(a0 - 6)`, so `4 * O^2 ≥ q^(2*a0 - 12) ≥ 4 * q^a0`.
    have h1 : (p ^ e) ^ (a0 - 6) ≤ 2 * O :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < p ^ e - 1)).trans hO_bound
    have h2 : ((p ^ e) ^ (a0 - 6)) ^ 2 ≤ (2 * O) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (p ^ e) ^ 2 * (p ^ e) ^ a0 ≤ ((p ^ e) ^ (a0 - 6)) ^ 2 := by
      rw [← pow_add, ← pow_mul (p ^ e)]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 4 * (p ^ e) ^ a0 ≤ 4 * O ^ 2 := by
      have hq4 : 4 ≤ (p ^ e) ^ 2 := by nlinarith
      calc 4 * (p ^ e) ^ a0 ≤ (p ^ e) ^ 2 * (p ^ e) ^ a0 := Nat.mul_le_mul_right _ hq4
        _ ≤ ((p ^ e) ^ (a0 - 6)) ^ 2 := h3
        _ ≤ (2 * O) ^ 2 := h2
        _ = 4 * O ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
  · -- `p ≠ 2`, so `q ≥ 3`: `4 * O ≥ 2 * q^(a0 - 6)`, so `16 * O^2 ≥ 4 * q^(2*a0 - 12) ≥ 16 * q^a0`.
    have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    have hq3 : 3 ≤ p ^ e :=
      calc 3 ≤ p ^ 1 := by simpa using hp3
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    have h1 : 2 * (p ^ e) ^ (a0 - 6) ≤ 4 * O :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ p ^ e - 1)).trans hO_bound
    have h2 : (2 * (p ^ e) ^ (a0 - 6)) ^ 2 ≤ (4 * O) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (p ^ e) ^ 2 * (p ^ e) ^ a0 ≤ ((p ^ e) ^ (a0 - 6)) ^ 2 := by
      rw [← pow_add, ← pow_mul (p ^ e)]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 16 * (p ^ e) ^ a0 ≤ 16 * O ^ 2 := by
      have hq9 : 9 ≤ (p ^ e) ^ 2 := by nlinarith
      calc 16 * (p ^ e) ^ a0 ≤ 4 * ((p ^ e) ^ 2 * (p ^ e) ^ a0) := by nlinarith
        _ ≤ 4 * ((p ^ e) ^ (a0 - 6)) ^ 2 := Nat.mul_le_mul_left 4 h3
        _ = (2 * (p ^ e) ^ (a0 - 6)) ^ 2 := by ring
        _ ≤ (4 * O) ^ 2 := h2
        _ = 16 * O ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

/-- `hmany` hypothesis for `Geometry.cstar_iff_aff` when `VTrans ⊔ SU(V, B) ≤ tr ι G` (`a0 ≥ 12`). -/
theorem unitary_hmany_of_suV (hWitt : WittGeneral)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {p f a0 : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (ha0 : 12 ≤ a0)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    {B : (Fin a0 → GaloisField p (2 * f)) → (Fin a0 → GaloisField p (2 * f)) → GaloisField p (2 * f)}
    (hB : IsHermitianForm σ B)
    {G : Subgroup (Perm Ω)} (ι : Ω ≃ (Fin a0 → GaloisField p (2 * f)))
    (hT : VTrans (GaloisField p (2 * f)) a0 ≤ Geometry.tr ι G)
    (hSU : SUV (GaloisField p (2 * f)) (Fin a0 → GaloisField p (2 * f)) B ≤ Geometry.tr ι G)
    {x y z : Ω} (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z)
    (hnc : ¬ AffOnLine (K := GaloisField p (2 * f)) (ι x) (ι y) (ι z)) :
    Fintype.card Ω ≤ Nat.card {z' : Ω // z' ≠ x ∧ z' ≠ y ∧
      ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'} ^ 2 := by
  let K := GaloisField p (2 * f); let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ (2 * f) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * f) (by omega)]
  have hcardΩ : Fintype.card Ω = (p ^ (2 * f)) ^ a0 := by
    rw [Geometry.card_V ι, Nat.card_eq_fintype_card, hcardK]
  have hq2 : 2 ≤ p ^ (2 * f) := by
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p ^ 1 := by simpa using hp
      _ ≤ p ^ (2 * f) := Nat.pow_le_pow_right (by omega) (by omega)
  let u : V := ι y - ι x
  let v : V := ι z - ι x
  have hv_not_S : v ∉ K ∙ u := by
    intro hv; obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hv
    change t • (ι y - ι x) = ι z - ι x at ht
    exact hnc ⟨t, by rw [ht]; abel⟩
  let S : Submodule K V := K ∙ u
  let T : Submodule K V := S ⊔ K ∙ v
  have hTdim : Module.finrank K T ≤ 2 := by
    have h1 : Module.finrank K T + Module.finrank K ↥(S ⊓ (K ∙ v)) =
        Module.finrank K S + Module.finrank K ↥(K ∙ v) :=
      Submodule.finrank_sup_add_finrank_inf_eq S (K ∙ v)
    have hS : Module.finrank K S ≤ 1 := finrank_span_singleton_le_one u
    have hV : Module.finrank K ↥(K ∙ v) ≤ 1 := finrank_span_singleton_le_one v
    omega
  obtain ⟨U₁, hU₁dim, hDisj, horth, hU₁herm⟩ := exists_nondeg_perp_herm hB T
  have hU₁ge : a0 - 4 ≤ Module.finrank (GaloisField p (2 * f)) U₁ :=
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hTdim) a0).trans hU₁dim
  have hU₁geK : a0 - 4 ≤ Module.finrank K U₁ := hU₁ge
  have hlev := card_herm_eq_c_ge hσ hne hU₁herm (by omega) (map_zero σ)
  rw [hcardK] at hlev
  have hlev2 : (p ^ (2 * f) - 1) * (p ^ (2 * f)) ^ (a0 - 6) ≤
      Nat.card {r : U₁ // r ≠ 0 ∧ B r.1 r.1 = 0} :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))).trans hlev
  let Cstab : Subgroup (Perm V) := MulAction.stabilizer (Perm V) u
  have hGUV_orb : (p ^ (2 * f) - 1) * (p ^ (2 * f)) ^ (a0 - 6) ≤
      Nat.card (MulAction.orbit (GUV K V B ⊓ Cstab : Subgroup (Perm V)) v) := by
    refine hlev2.trans (Nat.card_le_card_of_injective
      (fun r : {r : U₁ // r ≠ 0 ∧ B r.1 r.1 = 0} => ⟨v + r.1.1, by
        have hvr : v + r.1.1 ∉ S := fun hmem => by
          have hrT : r.1.1 ∈ T := by
            have hvT : v ∈ T := Submodule.mem_sup_right (Submodule.subset_span rfl)
            have hvrT : v + r.1.1 ∈ T := Submodule.mem_sup_left hmem
            simpa using T.sub_mem hvrT hvT
          exact r.2.1 (Subtype.ext (Submodule.disjoint_def.1 hDisj r.1.1 hrT r.1.2))
        obtain ⟨g, hg, hgS, hgv⟩ := witt_shift_herm hWitt hσ hne hB S hv_not_S hvr r.2.2
          fun t ht => horth t ht r.1.1 r.1.2
        exact ⟨⟨g, hg, hgS u (Submodule.subset_span rfl)⟩, hgv⟩⟩)
      fun r₁ r₂ h => Subtype.ext (Subtype.ext (add_left_cancel (congrArg Subtype.val h))))
  obtain ⟨φdet, hφdet⟩ := GUV_det_witness B
  have horb := orbit_card_le_mul_of_witness (A := SUV K V B) (B := GUV K V B) (C := Cstab)
    inf_le_left φdet hφdet v
  rw [Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units, hcardK] at horb
  have hSU_orb : (p ^ (2 * f)) ^ (a0 - 6) ≤
      Nat.card (MulAction.orbit (SUV K V B ⊓ Cstab : Subgroup (Perm V)) v) :=
    Nat.le_of_mul_le_mul_left (hGUV_orb.trans horb) (by omega)
  have hemb : Nat.card (MulAction.orbit (SUV K V B ⊓ Cstab : Subgroup (Perm V)) v) ≤
      Nat.card {z' : Ω // z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'} := by
    refine Nat.card_le_card_of_injective
      (fun w : MulAction.orbit (SUV K V B ⊓ Cstab : Subgroup (Perm V)) v => ⟨ι.symm (ι x + w.1), by
        obtain ⟨⟨g₀, hg₀SU, hg₀u⟩, hw⟩ := w.2
        change g₀ v = w.1 at hw
        change g₀ u = u at hg₀u
        obtain ⟨L, hLg₀, _⟩ := hg₀SU.1
        have hg₀_eq : ∀ y, g₀ y = L y := fun y => congrArg (fun e : Perm V => e y) hLg₀
        have hg₀_add : ∀ a b, g₀ (a + b) = g₀ a + g₀ b := fun a b => by
          rw [hg₀_eq, hg₀_eq, hg₀_eq, L.map_add]
        have hg₀_0 : g₀ 0 = 0 := by rw [hg₀_eq, L.map_zero]
        have hw_ne0 : w.1 ≠ 0 := by
          rw [← hw]; intro h0
          have hv0 : v = 0 := g₀.injective (h0.trans hg₀_0.symm)
          exact hv_not_S (hv0 ▸ S.zero_mem)
        have hw_neu : w.1 ≠ u := by
          rw [← hw]; intro hu'
          have hvu : v = u := g₀.injective (hu'.trans hg₀u.symm)
          exact hv_not_S (hvu ▸ Submodule.subset_span rfl)
        have hzx : ι.symm (ι x + w.1) ≠ x := fun h => hw_ne0 (by
          have := congrArg ι h; simp only [Equiv.apply_symm_apply] at this
          exact add_left_cancel (this.trans (add_zero (ι x)).symm))
        have hzy : ι.symm (ι x + w.1) ≠ y := fun h => hw_neu (by
          have := congrArg ι h; simp only [Equiv.apply_symm_apply] at this
          exact eq_sub_of_add_eq' this)
        refine ⟨hzx, hzy, ?_⟩
        let g' : Perm V := Equiv.addRight (ι x - g₀ (ι x)) * g₀
        have hg'_mem : g' ∈ Geometry.tr ι G :=
          (Geometry.tr ι G).mul_mem (hT ⟨ι x - g₀ (ι x), rfl⟩) (hSU hg₀SU)
        obtain ⟨g, hg, hgg'⟩ := Geometry.exists_of_mem_tr hg'_mem
        have hmove := Geometry.affine_move hg₀_add (ι x) v
        have hmoveU := Geometry.affine_move hg₀_add (ι x) u
        refine ⟨g, hg, ?_, ?_, ?_⟩
        · exact ι.injective (by rw [← hgg']; exact hmove.1)
        · exact ι.injective (by
            rw [← hgg', show ι y = ι x + u from by simp [u]]
            rw [hmoveU.2, hg₀u])
        · exact ι.injective (by
            rw [← hgg', Equiv.apply_symm_apply, show ι z = ι x + v from by simp [v], hmove.2, hw])⟩)
      fun w₁ w₂ h => by
        dsimp only at h
        exact Subtype.ext (add_left_cancel (ι.symm.injective (congrArg Subtype.val h)))
  rw [hcardΩ]
  calc (p ^ (2 * f)) ^ a0 ≤ (p ^ (2 * f)) ^ ((a0 - 6) * 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((p ^ (2 * f)) ^ (a0 - 6)) ^ 2 := by rw [pow_mul]
    _ ≤ Nat.card {z' : Ω // z' ≠ x ∧ z' ≠ y ∧ ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'} ^ 2 :=
        Nat.pow_le_pow_left (hSU_orb.trans hemb) 2

/-- For `q = 2` (`K = 𝔽₂`) and `Ω(V, Q) ≤ G₀` (`a0 ≥ 10`), the 3-point stabilizer of any three
distinct points `x, y, z` moves every point `w` outside the affine 2-plane `{x, y, z, x+y+z}`. -/
theorem orth_two_stab_move (hWitt : WittGeneral) (hTrans : ClassicalPolarGeneration)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {a0 : ℕ} (ha0 : 10 ≤ a0)
    (Q : QuadraticForm (GaloisField 2 1) (Fin a0 → GaloisField 2 1))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G : Subgroup (Perm Ω)} (ι : Ω ≃ (Fin a0 → GaloisField 2 1))
    (hT : VTrans (GaloisField 2 1) a0 ≤ Geometry.tr ι G)
    (hOm : OmegaV (GaloisField 2 1) (Fin a0 → GaloisField 2 1) Q ≤ Geometry.tr ι G)
    {x y z w : Ω} (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hw4 : ι w ≠ ι x + ι y + ι z) :
    ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z ∧ g w ≠ w := by
  let K := GaloisField 2 1; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 1 (by omega)]; norm_num
  have hK2 : ∀ c : K, c = 0 ∨ c = 1 := by
    intro c
    have huniv : ({0, 1} : Finset K) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_pair zero_ne_one, hcardK])
    have hc : c ∈ ({0, 1} : Finset K) := by rw [huniv]; exact Finset.mem_univ c
    simpa using hc
  have hchar2 : ∀ a : K, a + a = 0 := fun a => by
    rcases hK2 a with rfl | rfl
    · simp
    · exact CharTwo.add_self_eq_zero 1
  have hV_sub : ∀ a b : V, a - b = a + b := fun a b => funext fun i => by
    rw [Pi.sub_apply, Pi.add_apply, sub_eq_iff_eq_add, add_assoc, hchar2, add_zero]
  let u : V := ι y - ι x
  let w₀ : V := ι z - ι x
  let v : V := ι w - ι x
  let S : Submodule K V := K ∙ u ⊔ K ∙ w₀
  have hv_not_S : v ∉ S := by
    intro hv
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
    rcases hK2 c₁ with rfl | rfl <;> rcases hK2 c₂ with rfl | rfl
    · simp only [zero_smul, add_zero] at hab
      exact hwx (ι.injective (sub_eq_zero.1 hab.symm))
    · simp only [zero_smul, one_smul, zero_add] at hab
      exact hwz (ι.injective (sub_left_inj.1 hab.symm))
    · simp only [one_smul, zero_smul, add_zero] at hab
      exact hwy (ι.injective (sub_left_inj.1 hab.symm))
    · simp only [one_smul] at hab
      apply hw4
      have h1 : ι w + ι x = (ι y + ι x) + (ι z + ι x) := by
        simpa [v, u, w₀, hV_sub] using hab.symm
      have h2 : ι w + (ι x + ι x) = ι x + ι y + ι z + (ι x + ι x) := by
        calc ι w + (ι x + ι x) = (ι w + ι x) + ι x := by abel
          _ = ((ι y + ι x) + (ι z + ι x)) + ι x := by rw [h1]
          _ = ι x + ι y + ι z + (ι x + ι x) := by abel
      have hxx : ι x + ι x = 0 := funext fun i => hchar2 (ι x i)
      simpa [hxx] using h2
  let T : Submodule K V := S ⊔ K ∙ v
  have hTdim : Module.finrank K T ≤ 3 := by
    have h1 : Module.finrank K T + Module.finrank K ↥(S ⊓ (K ∙ v)) =
        Module.finrank K S + Module.finrank K ↥(K ∙ v) :=
      Submodule.finrank_sup_add_finrank_inf_eq S (K ∙ v)
    have h2 : Module.finrank K S + Module.finrank K ↥((K ∙ u) ⊓ (K ∙ w₀)) =
        Module.finrank K ↥(K ∙ u) + Module.finrank K ↥(K ∙ w₀) :=
      Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u) (K ∙ w₀)
    have hu : Module.finrank K ↥(K ∙ u) ≤ 1 := finrank_span_singleton_le_one u
    have hw' : Module.finrank K ↥(K ∙ w₀) ≤ 1 := finrank_span_singleton_le_one w₀
    have hv' : Module.finrank K ↥(K ∙ v) ≤ 1 := finrank_span_singleton_le_one v
    omega
  obtain ⟨U₁, hU₁dim, hDisj, horth, hU₁nd⟩ := exists_nondeg_perp_quad Q hQnd T
  have hU₁ge : 4 ≤ Module.finrank (GaloisField 2 1) U₁ :=
    (show 4 ≤ a0 - 2 * 3 by omega).trans
      ((Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hTdim) a0).trans hU₁dim)
  have hU₁geK : 4 ≤ Module.finrank K U₁ := hU₁ge
  have hlev := card_quad_eq_c_ge (Q.comp U₁.subtype) hU₁nd (by omega) 0
  rw [hcardK] at hlev
  have hlev4 : 4 ≤ Nat.card {r : U₁ // r ≠ 0 ∧ Q r.1 = 0} :=
    (show 4 ≤ (2 - 1) * 2 ^ (Module.finrank K U₁ - 2) by
      have : 2 ^ 2 ≤ 2 ^ (Module.finrank K U₁ - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega).trans hlev
  let Cstab : Subgroup (Perm V) := MulAction.stabilizer (Perm V) u ⊓ MulAction.stabilizer (Perm V) w₀
  have hGOV_orb : 4 ≤ Nat.card (MulAction.orbit (GOV K V Q ⊓ Cstab : Subgroup (Perm V)) v) := by
    refine hlev4.trans (Nat.card_le_card_of_injective
      (fun r : {r : U₁ // r ≠ 0 ∧ Q r.1 = 0} => ⟨v + r.1.1, by
        have hvr : v + r.1.1 ∉ S := fun hmem => by
          have hrT : r.1.1 ∈ T := by
            have hvT : v ∈ T := Submodule.mem_sup_right (Submodule.subset_span rfl)
            have hvrT : v + r.1.1 ∈ T := Submodule.mem_sup_left hmem
            simpa using T.sub_mem hvrT hvT
          exact r.2.1 (Subtype.ext (Submodule.disjoint_def.1 hDisj r.1.1 hrT r.1.2))
        obtain ⟨g, hg, hgS, hgv⟩ := witt_shift_quad hWitt Q hQnd S hv_not_S hvr r.2.2
          fun t ht => horth t ht r.1.1 r.1.2
        exact ⟨⟨g, hg, hgS u (Submodule.mem_sup_left (Submodule.subset_span rfl)),
          hgS w₀ (Submodule.mem_sup_right (Submodule.subset_span rfl))⟩, hgv⟩⟩)
      fun r₁ r₂ h => Subtype.ext (Subtype.ext (add_left_cancel (congrArg Subtype.val h))))
  let Qgrp := GOV K V Q ⧸ (OmegaV K V Q).subgroupOf (GOV K V Q)
  let _ : Finite Qgrp := inferInstance
  have hidx_eq : Nat.card Qgrp = 2 := by
    change ((OmegaV K V Q).subgroupOf (GOV K V Q)).index = 2
    simpa using card_GOV_index_OmegaV hTrans (p := 2) (e := 1) (d := a0) (by omega) (by omega) Q hQnd
  have horb := orbit_card_le_mul_of_witness (A := OmegaV K V Q) (B := GOV K V Q) (C := Cstab)
    (OmegaV_le_GOV Q) (QuotientGroup.mk : GOV K V Q → Qgrp)
    (fun g₁ g₂ h => (QuotientGroup.eq (s := (OmegaV K V Q).subgroupOf (GOV K V Q))).1 h) v
  rw [hidx_eq] at horb
  have hOm_ge2 : 2 ≤ Nat.card (MulAction.orbit (OmegaV K V Q ⊓ Cstab : Subgroup (Perm V)) v) := by omega
  have hex_ne : ∃ v' ∈ MulAction.orbit (OmegaV K V Q ⊓ Cstab : Subgroup (Perm V)) v, v' ≠ v := by
    by_contra hall; push Not at hall
    have hle1 : Nat.card (MulAction.orbit (OmegaV K V Q ⊓ Cstab : Subgroup (Perm V)) v) ≤ 1 := by
      have : Nat.card (MulAction.orbit (OmegaV K V Q ⊓ Cstab : Subgroup (Perm V)) v) ≤
          Nat.card Unit :=
        Nat.card_le_card_of_injective (fun _ => ()) fun a b _ =>
          Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)
      simpa using this
    omega
  obtain ⟨v', ⟨⟨g₀, hg₀Om, hg₀u, hg₀w⟩, hg₀v⟩, hv'ne⟩ := hex_ne
  change g₀ v = v' at hg₀v
  change g₀ u = u at hg₀u
  change g₀ w₀ = w₀ at hg₀w
  obtain ⟨L, hLg₀, _⟩ := OmegaV_le_GOV Q hg₀Om
  have hg₀_eq : ∀ y, g₀ y = L y := fun y => congrArg (fun e : Perm V => e y) hLg₀
  have hg₀_add : ∀ a b, g₀ (a + b) = g₀ a + g₀ b := fun a b => by
    rw [hg₀_eq, hg₀_eq, hg₀_eq, L.map_add]
  let g' : Perm V := Equiv.addRight (ι x - g₀ (ι x)) * g₀
  have hg'_mem : g' ∈ Geometry.tr ι G :=
    (Geometry.tr ι G).mul_mem (hT ⟨ι x - g₀ (ι x), rfl⟩) (hOm hg₀Om)
  obtain ⟨g, hg, hgg'⟩ := Geometry.exists_of_mem_tr hg'_mem
  have hmx := Geometry.affine_move hg₀_add (ι x) v
  have hmu := Geometry.affine_move hg₀_add (ι x) u
  have hmw := Geometry.affine_move hg₀_add (ι x) w₀
  refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
  · exact ι.injective (by rw [← hgg']; exact hmx.1)
  · exact ι.injective (by rw [← hgg', show ι y = ι x + u from by simp [u], hmu.2, hg₀u])
  · exact ι.injective (by rw [← hgg', show ι z = ι x + w₀ from by simp [w₀], hmw.2, hg₀w])
  · intro hgw; apply hv'ne
    have h1 := congrArg ι hgw
    rw [← hgg', show ι w = ι x + v from by simp [v], hmx.2, hg₀v] at h1
    exact add_left_cancel h1

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
