import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.VTransHelpers

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical

noncomputable section

/-! ### 4. Main translation-subgroup certification `vTrans_le_of_form_and_orbits` -/

/-- Linear part homomorphism `AGammaL K V →* Perm V`, sending `x ↦ L x + b` to `L`. -/
private def agammaLinPart (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    AGammaL K V →* Perm V where
  toFun g := Equiv.addRight (-g.1 0) * g.1
  map_one' := Equiv.ext fun x => by simp
  map_mul' g₁ g₂ := by
    obtain ⟨L₁, ⟨_, ha1, hs1⟩, b₁, hb1⟩ := g₁.2
    obtain ⟨L₂, ⟨_, ha2, hs2⟩, b₂, hb2⟩ := g₂.2
    have hL10 : L₁ 0 = 0 := by have := hs1 0 0; simpa using this
    have hL20 : L₂ 0 = 0 := by have := hs2 0 0; simpa using this
    have hb1' : g₁.1 0 = b₁ := by rw [hb1, hL10, zero_add]
    have hb2' : g₂.1 0 = b₂ := by rw [hb2, hL20, zero_add]
    apply Equiv.ext; intro x
    change g₁.1 (g₂.1 x) + -(g₁.1 (g₂.1 0)) = g₁.1 (g₂.1 x + -(g₂.1 0)) + -(g₁.1 0)
    rw [hb2, hb2', add_neg_cancel_right, hb1', hb1, hb1, hb1, ha1]
    abel

/-- Main translation-subgroup certification: any primitive `G' ≤ AGammaL K V` (`|G'| > q^{8 a0}`,
`G₀ ≤ ΓO(V, Q)` with `a0 ≥ 15` or `G₀ ≤ ΓU(V, B)` with `a0 ≥ 14, e = 2 f0`, nonzero `G₀`-orbits
`≥ q^{a0} / (4 q^2)`, and `Cstar G'` containing only `K`-collinear triples) contains `VTrans K a0`. -/
theorem vTrans_le_of_form_and_orbits (hPrimLit : PrimitiveLiterature)
    {p e a0 : ℕ} [Fact p.Prime] [Fintype (GaloisField p e)] (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    {G' : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hprim : IsPreprimitive G' (Fin a0 → GaloisField p e))
    (hAGL : G' ≤ AGammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hcard : (p ^ e) ^ (8 * a0) < Nat.card G')
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 *
        Nat.card (MulAction.orbit ↥(G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p e)) (0 : Fin a0 → GaloisField p e)) v))
    (hcstar : ∀ x y z : Fin a0 → GaloisField p e, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin a0 → GaloisField p e)) ∈ Geometry.Cstar G' →
      AffOnLine (K := GaloisField p e) x y z)
    (hForm :
      (15 ≤ a0 ∧ ∃ Q : QuadraticForm (GaloisField p e) (Fin a0 → GaloisField p e),
        (QuadraticMap.polarBilin Q).Nondegenerate ∧
        (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p e)) (0 : Fin a0 → GaloisField p e)) ≤
          GammaOV (GaloisField p e) (Fin a0 → GaloisField p e) Q) ∨
      (∃ (f0 : ℕ) (σ : GaloisField p e ≃+* GaloisField p e)
          (B : (Fin a0 → GaloisField p e) → (Fin a0 → GaloisField p e) → GaloisField p e),
        1 ≤ f0 ∧ e = 2 * f0 ∧ σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧ IsHermitianForm σ B ∧
        (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p e)) (0 : Fin a0 → GaloisField p e)) ≤
          GammaUV (GaloisField p e) (Fin a0 → GaloisField p e) B)) :
    VTrans (GaloisField p e) a0 ≤ G' := by
  let K := GaloisField p e; let V := Fin a0 → K
  let G₀ := G' ⊓ MulAction.stabilizer (Perm V) (0 : V)
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hcardV : Nat.card V = (p ^ e) ^ a0 := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin a0), Fintype.card_fin,
      Nat.card_eq_fintype_card, hcardK]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := calc 2 ≤ p ^ 1 := by simpa using hp2
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have he_lt_q : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 e)
  have he1_ha15 : e = 1 → 15 ≤ a0 := by
    intro he1
    rcases hForm with ⟨h15, _⟩ | ⟨f0, _, _, hf0, he2, _⟩
    · exact h15
    · omega
  -- Check `VTrans ⊓ G' ⊴ G'`: by primitivity, either `VTrans ≤ G'` or `VTrans ⊓ G' = ⊥`.
  by_contra hnotVT
  have hdisjVT : G' ⊓ VTrans K a0 = ⊥ := by
    by_contra hne
    have hnormVT : ((G' ⊓ VTrans K a0).subgroupOf G').Normal := by
      refine ⟨fun ⟨t, htG⟩ ht ⟨g, hgG⟩ => ?_⟩
      refine ⟨G'.mul_mem (G'.mul_mem hgG ht.1) (G'.inv_mem hgG), ?_⟩
      obtain ⟨v, hv⟩ := ht.2
      change t = Equiv.addRight v at hv
      obtain ⟨L, ⟨σ, hLadd, _⟩, b, hgb⟩ := hAGL hgG
      have hg_inv_sub : ∀ x, g⁻¹ x = L⁻¹ (x - b) := fun x => g.injective (by
        rw [perm_apply_inv_self, hgb, perm_apply_inv_self, sub_add_cancel])
      refine ⟨L v, Equiv.ext fun x => ?_⟩
      change g (t (g⁻¹ x)) = x + L v
      rw [hv]
      change g (g⁻¹ x + v) = x + L v
      rw [hgb, hLadd, hg_inv_sub, perm_apply_inv_self]
      abel
    have htr := normal_isPretransitive_of_preprimitive hprim inf_le_left hnormVT hne
    apply hnotVT
    rintro _ ⟨v, rfl⟩
    obtain ⟨⟨t, htG, ⟨w, hw⟩⟩, htv⟩ :=
      MulAction.exists_smul_eq (G' ⊓ VTrans K a0 : Subgroup (Perm V)) (0 : V) v
    change t 0 = v at htv
    rw [hw] at htv
    change 0 + w = v at htv
    rw [zero_add] at htv
    subst htv; rw [← hw]; exact htG
  -- Linear-part homomorphism `linPart : AGammaL K V →* GammaL K V`.
  let linPart : AGammaL K V →* Perm V := agammaLinPart K V
  have hlinPart_mem : ∀ g : AGammaL K V, linPart g ∈ GammaL K V := fun g => by
    obtain ⟨L, hL, b, hb⟩ := g.2
    have ⟨_, _, hs⟩ := hL
    have hL0 : L 0 = 0 := by have := hs 0 0; simpa using this
    have heq : linPart g = L := Equiv.ext fun x => by
      change g.1 x + -(g.1 0) = L x
      rw [hb, hb, hL0, zero_add]; abel
    rw [heq]; exact hL
  have hlinPart_inj : Function.Injective (fun g : G' => linPart ⟨g.1, hAGL g.2⟩) := by
    intro g₁ g₂ h
    dsimp only at h
    have hmem : (g₁⁻¹ * g₂).1 ∈ G' ⊓ VTrans K a0 := by
      refine ⟨G'.mul_mem (G'.inv_mem g₁.2) g₂.2, ?_⟩
      have h1 : linPart ⟨(g₁⁻¹ * g₂).1, hAGL (G'.mul_mem (G'.inv_mem g₁.2) g₂.2)⟩ = 1 := by
        have hm : (⟨(g₁⁻¹ * g₂).1, hAGL (G'.mul_mem (G'.inv_mem g₁.2) g₂.2)⟩ : AGammaL K V) =
            (⟨g₁.1, hAGL g₁.2⟩ : AGammaL K V)⁻¹ * ⟨g₂.1, hAGL g₂.2⟩ := Subtype.ext rfl
        rw [hm, map_mul, map_inv, h, inv_mul_cancel]
      refine ⟨(g₁⁻¹ * g₂).1 0, Equiv.ext fun x => ?_⟩
      have hx := congrArg (fun π : Perm V => π x) h1
      change (g₁⁻¹ * g₂).1 x + -((g₁⁻¹ * g₂).1 0) = x at hx
      change (g₁⁻¹ * g₂).1 x = x + (g₁⁻¹ * g₂).1 0
      calc (g₁⁻¹ * g₂).1 x = ((g₁⁻¹ * g₂).1 x + -((g₁⁻¹ * g₂).1 0)) + (g₁⁻¹ * g₂).1 0 := by abel
        _ = x + (g₁⁻¹ * g₂).1 0 := by rw [hx]
    rw [hdisjVT, Subgroup.mem_bot] at hmem
    exact inv_mul_eq_one.1 (Subtype.ext hmem)
  let H : Subgroup (Perm V) := (G'.subgroupOf (AGammaL K V)).map linPart
  have hH_GL : H ≤ GammaL K V := by rintro _ ⟨g, _, rfl⟩; exact hlinPart_mem g
  have hG0_le_H : G₀ ≤ H := fun g hg => ⟨⟨g, hAGL hg.1⟩, hg.1, Equiv.ext fun x => by
    change g x + -(g 0) = g x; rw [show g 0 = 0 from hg.2, neg_zero, add_zero]⟩
  have hcardH : Nat.card H = Nat.card G' := by
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun g : G' => (⟨linPart ⟨g.1, hAGL g.2⟩, ⟨⟨g.1, hAGL g.2⟩, g.2, rfl⟩⟩ : H))
      ⟨fun _ _ h => hlinPart_inj (Subtype.mk.inj h),
       fun ⟨_, ⟨g, hg, rfl⟩⟩ => ⟨⟨g.1, hg⟩, rfl⟩⟩)
  have hcardG'_eq : Nat.card G' = (p ^ e) ^ a0 * Nat.card G₀ := by
    have htr := hprim.toIsPretransitive
    have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G' (0 : V)
    simp only [← Nat.card_eq_fintype_card] at hOS
    have horb_all : Nat.card (MulAction.orbit G' (0 : V)) = Nat.card V :=
      Nat.card_congr (Equiv.ofBijective Subtype.val
        ⟨Subtype.val_injective, fun v => ⟨⟨v, MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq G' 0 v)⟩, rfl⟩⟩)
    have hstab_eq : Nat.card (MulAction.stabilizer G' (0 : V)) = Nat.card G₀ :=
      Nat.card_congr
        { toFun := fun g => ⟨g.1.1, g.1.2, g.2⟩
          invFun := fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [horb_all, hcardV, hstab_eq] at hOS; exact hOS.symm
  have hcardG0_gt : (p ^ e) ^ (7 * a0) < Nat.card G₀ := by
    have h1 : (p ^ e) ^ a0 * (p ^ e) ^ (7 * a0) < (p ^ e) ^ a0 * Nat.card G₀ := by
      rw [← hcardG'_eq, ← pow_add, show a0 + 7 * a0 = 8 * a0 by omega]; exact hcard
    exact Nat.lt_of_mul_lt_mul_left h1
  have horbH : ∀ v : V, v ≠ 0 → (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 * Nat.card (MulAction.orbit H v) := fun v hv =>
    (horb v hv).trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
      (fun w : MulAction.orbit G₀ v => (⟨w.1, by obtain ⟨⟨g, hg⟩, hgv⟩ := w.2; exact ⟨⟨g, hG0_le_H hg⟩, hgv⟩⟩ : MulAction.orbit H v))
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)))
  -- For any nontrivial normal subgroup `N ⊴ H`, `[N : N ⊓ G₀] = q^a0` by primitivity of `G' ≅ H`.
  have hN_index : ∀ N : Subgroup (Perm V), N ≤ H → (N.subgroupOf H).Normal → N ≠ ⊥ →
      Nat.card N = (p ^ e) ^ a0 * Nat.card (N ⊓ G₀ : Subgroup (Perm V)) := by
    intro N hNH hNnorm hNne
    let linPartH : G' →* H :=
      ((agammaLinPart K V).comp (Subgroup.inclusion hAGL)).codRestrict H
        fun g => ⟨⟨g.1, hAGL g.2⟩, g.2, rfl⟩
    let N' : Subgroup (Perm V) := ((N.subgroupOf H).comap linPartH).map G'.subtype
    have hN'_mem : ∀ g : Perm V, g ∈ N' ↔ ∃ hg : g ∈ G', linPart ⟨g, hAGL hg⟩ ∈ N := by
      intro g; constructor
      · rintro ⟨⟨x, hxG⟩, hxN, rfl⟩; exact ⟨hxG, hxN⟩
      · rintro ⟨hgG, hgN⟩; exact ⟨⟨g, hgG⟩, hgN, rfl⟩
    have hN'_le : N' ≤ G' := Subgroup.map_subtype_le _
    have hN'_norm : (N'.subgroupOf G').Normal :=
      ⟨fun ⟨x, hxG⟩ hxN' ⟨g, hgG⟩ => by
        have hx' : linPartH ⟨x, hxG⟩ ∈ N.subgroupOf H := by
          obtain ⟨_, hxN⟩ := (hN'_mem x).1 hxN'; exact hxN
        have hconj := hNnorm.conj_mem (linPartH ⟨x, hxG⟩) hx' (linPartH ⟨g, hgG⟩)
        have hmem : linPartH (⟨g, hgG⟩ * ⟨x, hxG⟩ * ⟨g, hgG⟩⁻¹) ∈ N.subgroupOf H := by
          rwa [map_mul, map_mul, map_inv]
        exact (hN'_mem (g * x * g⁻¹)).2 ⟨G'.mul_mem (G'.mul_mem hgG hxG) (G'.inv_mem hgG), hmem⟩⟩
    have hN'_ne : N' ≠ ⊥ := by
      intro hbot
      apply hNne; rw [eq_bot_iff]; intro y hyN
      obtain ⟨⟨g, hgAGL⟩, hgG, rfl⟩ := hNH hyN
      have hgN' : g ∈ N' := (hN'_mem g).2 ⟨hgG, hyN⟩
      rw [hbot, Subgroup.mem_bot] at hgN'
      subst hgN'
      exact Subgroup.mem_bot.2 (map_one (agammaLinPart K V))
    have htrN' := normal_isPretransitive_of_preprimitive hprim hN'_le hN'_norm hN'_ne
    have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N' (0 : V)
    simp only [← Nat.card_eq_fintype_card] at hOS
    have horb_all : Nat.card (MulAction.orbit N' (0 : V)) = (p ^ e) ^ a0 := by
      rw [← hcardV]
      exact Nat.card_congr (Equiv.ofBijective Subtype.val
        ⟨Subtype.val_injective, fun v => ⟨⟨v, MulAction.mem_orbit_iff.2 (MulAction.exists_smul_eq N' 0 v)⟩, rfl⟩⟩)
    have hcardN' : Nat.card N' = Nat.card N :=
      Nat.card_congr (Equiv.ofBijective
        (fun g : N' => (⟨linPart ⟨g.1, hAGL (hN'_le g.2)⟩, ((hN'_mem g.1).1 g.2).2⟩ : N))
        ⟨fun a b h => Subtype.ext (Subtype.mk.inj (@hlinPart_inj ⟨a.1, hN'_le a.2⟩ ⟨b.1, hN'_le b.2⟩
          (Subtype.mk.inj h))),
         fun ⟨y, hyN⟩ => by
          obtain ⟨⟨g, _⟩, hgG, rfl⟩ := hNH hyN
          exact ⟨⟨g, (hN'_mem g).2 ⟨hgG, hyN⟩⟩, rfl⟩⟩)
    have hstab_eq : Nat.card (MulAction.stabilizer N' (0 : V)) = Nat.card (N ⊓ G₀ : Subgroup (Perm V)) :=
      Nat.card_congr
        { toFun := fun g => ⟨g.1.1, by
            have heq : linPart ⟨g.1.1, hAGL (hN'_le g.1.2)⟩ = g.1.1 := Equiv.ext fun x => by
              change g.1.1 x + -(g.1.1 0) = g.1.1 x; rw [show g.1.1 0 = 0 from g.2, neg_zero, add_zero]
            rw [← heq]; exact ((hN'_mem g.1.1).1 g.1.2).2, hN'_le g.1.2, g.2⟩
          invFun := fun g => ⟨⟨g.1, (hN'_mem g.1).2 ⟨g.2.2.1, by
            have heq : linPart ⟨g.1, hAGL g.2.2.1⟩ = g.1 := Equiv.ext fun x => by
              change g.1 x + -(g.1 0) = g.1 x; rw [show g.1 0 = 0 from g.2.2.2, neg_zero, add_zero]
            rw [heq]; exact g.2.1⟩⟩, g.2.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [horb_all, hcardN', hstab_eq] at hOS; exact hOS.symm
  have hH_K'_implies_G' : ∀ (K' : Type) [Field K'] [Finite K'] [Algebra K K']
      [Module K' V] [IsScalarTower K K' V], H ≤ GammaL K' V → G' ≤ AGammaL K' V := by
    intro K' _ _ _ _ _ hHK' g hg
    have hL : linPart ⟨g, hAGL hg⟩ ∈ GammaL K' V := hHK' ⟨⟨g, hAGL hg⟩, hg, rfl⟩
    exact ⟨linPart ⟨g, hAGL hg⟩, hL, g 0, fun x => by
      change g x = (g x + -(g 0)) + g 0; abel⟩
  have hG0_upper : Nat.card G₀ ≤ e * (p ^ e - 1) * (p ^ e) ^ (a0 * (a0 + 1) / 2) := by
    rcases hForm with ⟨_, Q, hQnd, hG0Q⟩ | ⟨f0, σ, B, hf0, he2, _, _, hB, hG0B⟩
    · have h1 := card_GammaOV_any_le Q hQnd
      rw [card_ringAut_galoisField p (by omega : e ≠ 0), hcardK, Module.finrank_fin_fun] at h1
      exact (Nat.card_le_card_of_injective (fun g : G₀ => (⟨g.1, hG0Q g.2⟩ : GammaOV K V Q))
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)).trans h1
    · have h1 := card_GammaUV_any_le hB
      rw [card_ringAut_galoisField p (by omega : e ≠ 0), hcardK, Module.finrank_fin_fun] at h1
      exact (Nat.card_le_card_of_injective (fun g : G₀ => (⟨g.1, hG0B g.2⟩ : GammaUV K V B))
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)).trans h1
  -- Eliminate `C₁`, `C₂`, `C₄`, `C₅`, `C₆`, `C₇`, `S`, and `SL ≤ H`.
  have hnot_C1_H : ¬ IsAschbacherC1 (K := K) H := by
    intro hC1
    have hC1_G0 : IsAschbacherC1 (K := K) G₀ := by
      obtain ⟨W, h1, h2, h3⟩ := hC1; exact ⟨W, h1, h2, fun g hg => h3 g (hG0_le_H hg)⟩
    have h4q2 : 4 * (p ^ e) ^ 2 ≤ (p ^ e) ^ 4 := by
      have : 4 ≤ (p ^ e) ^ 2 := by nlinarith
      calc 4 * (p ^ e) ^ 2 ≤ (p ^ e) ^ 2 * (p ^ e) ^ 2 := Nat.mul_le_mul_right _ this
        _ = (p ^ e) ^ 4 := by ring
    have hC : 4 * (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ a0 := by
      calc 4 * (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ 4 * (p ^ e) ^ (a0 / 2) := Nat.mul_le_mul_right _ h4q2
        _ = (p ^ e) ^ (4 + a0 / 2) := (pow_add _ _ _).symm
        _ ≤ (p ^ e) ^ a0 := Nat.pow_le_pow_right (by omega) (by omega)
    rcases hForm with ⟨_, Q, hQnd, hG0Q⟩ | ⟨_, σ, B, _, _, _, _, hB, hG0B⟩
    · exact not_C1_of_GammaOV_orbit he Q hQnd hG0Q horb hC hC1_G0
    · exact not_C1_of_GammaUV_orbit he hB hG0B horb hC hC1_G0
  have hnot_C2_H : ¬ IsAschbacherC2 (K := K) H :=
    not_C2_of_orbit he horbH (vtrans_C2a_H_bound hp2 he ha0) (vtrans_C2b_H_bound hp2 he ha0)
  have hnot_C4_H : ¬ IsAschbacherC4 (K := K) H := by
    refine not_C4_of_orbit he horbH ?_
    have h4q2 : 4 * (p ^ e) ^ 2 ≤ (p ^ e) ^ 4 := by
      have : 4 ≤ (p ^ e) ^ 2 := by nlinarith
      calc 4 * (p ^ e) ^ 2 ≤ (p ^ e) ^ 2 * (p ^ e) ^ 2 := Nat.mul_le_mul_right _ this
        _ = (p ^ e) ^ 4 := by ring
    calc 4 * (p ^ e) ^ 2 * (p ^ e) ^ (2 + a0 / 2) ≤ (p ^ e) ^ 4 * (p ^ e) ^ (2 + a0 / 2) :=
          Nat.mul_le_mul_right _ h4q2
      _ = (p ^ e) ^ (6 + a0 / 2) := by rw [← pow_add]; congr 1; omega
      _ < (p ^ e) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hnot_C5_H : ¬ IsAschbacherC5 (K := K) H := by
    refine not_C5_of_orbit he (by omega) horbH ?_
    intro he2
    have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
    calc (4 * (p ^ e) ^ 2 * (p ^ e - 1)) ^ 2 < ((p ^ e) ^ 4) ^ 2 := by
          apply Nat.pow_lt_pow_left _ (by norm_num)
          calc 4 * (p ^ e) ^ 2 * (p ^ e - 1) ≤ (p ^ e) * (p ^ e) ^ 2 * (p ^ e - 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq4)
            _ < (p ^ e) * (p ^ e) ^ 2 * (p ^ e) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
            _ = (p ^ e) ^ 4 := by ring
      _ = (p ^ e) ^ 8 := by ring
      _ < (p ^ e) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hcardH6 : (p ^ e) ^ (6 * a0) < Nat.card H := by
    rw [hcardH]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hcard
  have hnot_C6_H : ¬ IsAschbacherC6 p (K := K) a0 H := not_C6_of_card he ha0 hH_GL hcardH6
  have hnot_C7_H : ¬ IsAschbacherC7 (K := K) a0 H := not_C7_of_card he ha0 hH_GL hcardH6
  have hnot_S_H : ∀ M_S : Subgroup (Perm V), H ≤ M_S → ¬ IsAschbacherClassS p e a0 M_S := fun M_S hHM hS =>
    not_ClassS_of_card_and_orbit hPrimLit.liebeckClassS he ha0 hHM hS hcardH6 horbH fun he1 => by
      rw [he1, pow_one]; exact vtrans_S_H_bound hp2 ha0
  have hnot_SL : ¬ SLV K V ≤ H := by
    intro hSL
    have hSL_le : Nat.card (SLV K V) ≤ Nat.card H :=
      Nat.card_le_card_of_injective (fun g : SLV K V => (⟨g.1, hSL g.2⟩ : H))
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hSL_ge := card_SLV_ge_pow (K := K) (d := a0) (by omega)
    rw [hcardK] at hSL_ge
    change (p ^ e) ^ (a0 * a0 - a0 - 1) ≤ Nat.card (SLV K V) at hSL_ge
    have hH_le : Nat.card H < (p ^ e) ^ (a0 * a0 - a0 - 1) := by
      rw [hcardH, hcardG'_eq]
      have hexp : a0 + (a0 * (a0 + 1) / 2) + 2 ≤ a0 * a0 - a0 - 1 := by
        have : 2 * (a0 * (a0 + 1) / 2) ≤ a0 * (a0 + 1) := Nat.mul_div_le _ 2
        have hsub : a0 * a0 - a0 - 1 + a0 + 1 = a0 * a0 := by
          have : a0 + 1 ≤ a0 * a0 := by nlinarith
          omega
        nlinarith
      calc (p ^ e) ^ a0 * Nat.card G₀
          ≤ (p ^ e) ^ a0 * (e * (p ^ e - 1) * (p ^ e) ^ (a0 * (a0 + 1) / 2)) := Nat.mul_le_mul_left _ hG0_upper
        _ < (p ^ e) ^ a0 * ((p ^ e) ^ 2 * (p ^ e) ^ (a0 * (a0 + 1) / 2)) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
            have : e * (p ^ e - 1) < p ^ e * p ^ e :=
              Nat.mul_lt_mul_of_lt_of_le he_lt_q (Nat.sub_le _ 1) (by omega)
            rwa [← sq] at this
        _ = (p ^ e) ^ (a0 + (a0 * (a0 + 1) / 2) + 2) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ (p ^ e) ^ (a0 * a0 - a0 - 1) := Nat.pow_le_pow_right (by omega) hexp
    omega
  -- Apply Aschbacher's theorem to `H ≤ GammaL K V` and eliminate `C₁`–`C₈` and `S`.
  rcases hPrimLit.aschbacher.1 p e a0 H he (by omega) hH_GL hnot_SL with
    hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | hC8 | ⟨M_S, hHM, hS⟩
  · exact hnot_C1_H hC1
  · exact hnot_C2_H hC2
  · obtain ⟨K', _, _, _, _, _, r, hr, hfin, hHK'⟩ := hC3
    exact not_C3_of_AGammaL_cstar he ha0 hcstar K' hr hfin (hH_K'_implies_G' K' hHK')
  · exact hnot_C4_H hC4
  · exact hnot_C5_H hC5
  · exact hnot_C6_H hC6
  · exact hnot_C7_H hC7
  · rcases hC8 with ⟨hEv, B, hBa, hBnd, hHSp⟩ | ⟨f, σ', B, he2f, hσ', hne', hB', hHU⟩ | ⟨Q, hQnd, hHO⟩
    · exact vtrans_kill_H_GammaSp hPrimLit he ha0 he1_ha15 hEv hH_GL hG0_le_H hcardG0_gt horb hcstar
        hH_K'_implies_G' hN_index hnot_C1_H hnot_C2_H hnot_C4_H hnot_C5_H hnot_C6_H hnot_C7_H hnot_S_H
        B hBa hBnd hHSp
    · exact vtrans_kill_H_GammaUV_eq hPrimLit he he2f ha0 hH_GL hG0_le_H hcardG0_gt horb hcstar
        hH_K'_implies_G' hN_index hnot_C1_H hnot_C2_H hnot_C4_H hnot_C5_H hnot_C6_H hnot_C7_H hnot_S_H
        σ' B hσ' hne' hB' hHU
    · exact vtrans_kill_H_GammaOV hPrimLit he ha0 he1_ha15 hH_GL hG0_le_H hcardG0_gt horb hcstar
        hH_K'_implies_G' hN_index hnot_C1_H hnot_C2_H hnot_C4_H hnot_C5_H hnot_C6_H hnot_C7_H hnot_S_H
        Q hQnd hHO
  · exact hnot_S_H M_S hHM hS

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
