import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebra
import GaloisGroups.E2E.Primitive.ClassicalCertPart4
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.ClassicalUpper

/-!
# Tier-0 Affine & Hering/`C₃` Recognition Bridge (`AffineHeringBridge.lean`)

Provides the affine component specification (`AffineCompRecogSpec`), dimension bounds
(`paAffineDimBounds`, `paProjDimBounds`), Hering / `C₃` discharge (`f3_hering_c3_bridge`),
and socle-in-base certification (`paAffineSocleEqBase`, `paClassicalPointStabSocle`) for
`PhaseB_PA_Classical`, reusing `SetupCore`, `ProductAlgebra`, `ClassicalCertPart4`,
`LiteratureExt`, `Classical.Orders`, and `ClassicalUpper`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Equiv MulAction Finset GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped Classical LinearAlgebra.Projectivization

noncomputable section

/-! ### 1. Affine translations, point stabilizer, and projective image -/

/-- Translation subgroup `{x ↦ x + v | v ∈ V}` inside `Perm V`. -/
def paAffTransGroup (V : Type*) [AddCommGroup V] : Subgroup (Perm V) where
  carrier := {π | ∃ v : V, π = Equiv.addRight v}
  one_mem' := ⟨0, Equiv.ext fun _ => (add_zero _).symm⟩
  mul_mem' := by rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩; exact ⟨v₂ + v₁, Equiv.ext fun x => add_assoc x v₂ v₁⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩; refine ⟨-v, Equiv.ext fun x => ?_⟩
    change (Equiv.addRight v)⁻¹ x = x + -v
    rw [Perm.inv_eq_iff_eq]; change x = (x + -v) + v; abel

private lemma perm_apply_inv {α : Type*} (g : Perm α) (x : α) : g (g⁻¹ x) = x :=
  show (g * g⁻¹) x = (1 : Perm α) x by rw [mul_inv_cancel]

private lemma perm_inv_apply {α : Type*} (g : Perm α) (x : α) : g⁻¹ (g x) = x :=
  show (g⁻¹ * g) x = (1 : Perm α) x by rw [inv_mul_cancel]

theorem paAffTransGroup_le_AGammaL (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    paAffTransGroup V ≤ AGammaL K V := by
  rintro _ ⟨v, rfl⟩; exact ⟨1, (GammaL K V).one_mem, v, fun _ => rfl⟩

theorem paAffTransGroup_normal_AGammaL (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    ((paAffTransGroup V).subgroupOf (AGammaL K V)).Normal := by
  refine ⟨fun ⟨t, _⟩ ⟨v, htv⟩ ⟨g, L, hLG, b, hgb⟩ => ?_⟩
  have hg_inv : ∀ x : V, g⁻¹ x = L⁻¹ (x - b) := fun x => g.injective (by
    rw [perm_apply_inv, hgb, perm_apply_inv, sub_add_cancel])
  refine ⟨L v, Equiv.ext fun x => ?_⟩; change g (t (g⁻¹ x)) = x + L v
  have htv' : ∀ y : V, t y = y + v := fun y => congrArg (fun π : Perm V => π y) htv
  rw [htv', hgb, GammaL_add K V hLG, hg_inv, perm_apply_inv]; abel

theorem card_paAffTransGroup (V : Type*) [AddCommGroup V] [Finite V] :
    Nat.card (paAffTransGroup V) = Nat.card V := by
  let e : V ≃ paAffTransGroup V := ⟨fun v => ⟨Equiv.addRight v, ⟨v, rfl⟩⟩, fun π => π.1 0, fun v => zero_add v,
    fun x => Subtype.ext (by rcases x.2 with ⟨v, hv⟩; ext y; dsimp only; rw [hv]; change y + (0 + v) = y + v; rw [zero_add])⟩
  exact (Nat.card_congr e).symm

theorem centralizer_paAffTransGroup_inf_AGammaL (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Subgroup.centralizer (paAffTransGroup V : Set (Perm V)) ⊓ AGammaL K V = paAffTransGroup V := by
  apply le_antisymm
  · rintro g ⟨hgC, L, hLG, b, hgb⟩
    have hL_id : L = 1 := Equiv.ext fun v => by
      have h0 := congrArg (fun π : Perm V => π 0) (Subgroup.mem_centralizer_iff.1 hgC (Equiv.addRight v) ⟨v, rfl⟩)
      have hL0 : L 0 = 0 := by simpa using GammaL_add K V hLG 0 0
      have h1 : g (0 + v) = g 0 + v := h0.symm
      rw [hgb, hgb, zero_add, hL0, zero_add, add_comm b v] at h1; exact add_right_cancel (b := b) h1
    exact ⟨b, Equiv.ext fun x => by rw [hgb, hL_id]; rfl⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨Subgroup.mem_centralizer_iff.2 ?_, paAffTransGroup_le_AGammaL K V ⟨v, rfl⟩⟩
    rintro _ ⟨w, rfl⟩; ext y; rw [Perm.mul_apply, Perm.mul_apply]; change (y + v) + w = (y + w) + v; abel

/-- Point stabilizer of `0` inside `H ≤ Perm V`. -/
def paAffStabZero (V : Type*) [AddCommGroup V] (H : Subgroup (Perm V)) : Subgroup (Perm V) :=
  H ⊓ MulAction.stabilizer (Perm V) (0 : V)

theorem paAffStabZero_le_GammaL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {H : Subgroup (Perm V)} (hH : H ≤ AGammaL K V) : paAffStabZero V H ≤ GammaL K V := by
  rintro g ⟨hgH, hg0⟩; obtain ⟨L, hLG, b, hgb⟩ := hH hgH
  have hL0 : L 0 = 0 := by simpa using GammaL_add K V hLG 0 0
  have hb0 : b = 0 := by have hg0' : g 0 = 0 := hg0; rw [hgb, hL0, zero_add] at hg0'; exact hg0'
  exact (Equiv.ext fun x => by rw [hgb, hb0, add_zero] : g = L) ▸ hLG

/-- Projective image of `H₀ ≤ GammaL K V` on `ℙ K V`. -/
def paProjImage (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (H₀ : Subgroup (Perm V)) (_hH₀ : H₀ ≤ GammaL K V) : Subgroup (Perm (ℙ K V)) :=
  (H₀.subgroupOf (GammaL K V)).map (projHom K V)

theorem paProjImage_le_PGammaL (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (H₀ : Subgroup (Perm V)) (hH₀ : H₀ ≤ GammaL K V) : paProjImage K V H₀ hH₀ ≤ PGammaL K V := by
  rintro _ ⟨⟨g, hg⟩, -, rfl⟩; exact ⟨g, hg, fun v hv => ⟨GammaL_apply_ne_zero ⟨g, hg⟩ hv, rfl⟩⟩

theorem card_le_mul_paAffStabZero {V : Type*} [AddCommGroup V] [Fintype V]
    (H : Subgroup (Perm V)) : Nat.card H ≤ Nat.card V * Nat.card (paAffStabZero V H) := by
  haveI : Fintype H := Fintype.ofFinite H
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (0 : V)
  simp only [← Nat.card_eq_fintype_card] at horb
  let eStab : MulAction.stabilizer H (0 : V) ≃ paAffStabZero V H :=
    { toFun := fun g => ⟨g.1.1, g.1.2, g.2⟩, invFun := fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have horb_le : Nat.card (MulAction.orbit H (0 : V)) ≤ Nat.card V :=
    Nat.card_le_card_of_injective (fun x : MulAction.orbit H (0 : V) => x.1) Subtype.val_injective
  rw [← horb, Nat.card_congr eStab]; exact Nat.mul_le_mul_right _ horb_le

theorem card_le_mul_paProjImage {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Nontrivial V] [Fintype V] {d : ℕ} (hd : 2 ≤ d) (hdim : Module.finrank K V = d)
    (H₀ : Subgroup (Perm V)) (hH₀ : H₀ ≤ GammaL K V) :
    Nat.card H₀ ≤ Nat.card (paProjImage K V H₀ hH₀) * (Nat.card K - 1) := by
  have hcard := card_map_mul_card_inf_ker (projHom K V) (H₀.subgroupOf (GammaL K V))
  have hker_le : H₀.subgroupOf (GammaL K V) ⊓ (projHom K V).ker ≤ (scalarHom K V).range := fun g hg => by
    have hk : g ∈ (projHom K V).ker := hg.2; rwa [gammaL_ker_projHom_eq_scalars (hdim ▸ hd)] at hk
  have hker_card := (Subgroup.card_le_of_le hker_le).trans_eq (card_scalars (K := K) (V := V))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH₀).toEquiv] at hcard
  change Nat.card (paProjImage K V H₀ hH₀) * Nat.card ↥(H₀.subgroupOf (GammaL K V) ⊓ (projHom K V).ker) =
    Nat.card H₀ at hcard
  rw [← hcard]; exact Nat.mul_le_mul_left _ hker_card

/-! ### 2. `AffineCompRecogSpec`: specification for an affine component -/

/-- Projective point-stabilizer classification for an affine component `H ≤ AΓL_{a₀}(p^e)`. -/
inductive AffineCompProjClass (p e a₀ : ℕ) [Fact p.Prime]
    (Hbar : Subgroup (Perm (ℙ (GaloisField p e) (Fin a₀ → GaloisField p e)))) : Prop
  | psl : PSL (GaloisField p e) (Fin a₀ → GaloisField p e) ≤ Hbar → AffineCompProjClass p e a₀ Hbar
  | psp (B : LinearMap.BilinForm (GaloisField p e) (Fin a₀ → GaloisField p e)) :
      B.IsAlt → B.Nondegenerate → PSp (GaloisField p e) (Fin a₀ → GaloisField p e) B ≤ Hbar →
      Hbar ≤ PGammaSp (GaloisField p e) (Fin a₀ → GaloisField p e) B → AffineCompProjClass p e a₀ Hbar
  | psu (f₀ : ℕ) (_ : e = 2 * f₀) (σ : GaloisField p e ≃+* GaloisField p e)
      (B : (Fin a₀ → GaloisField p e) → (Fin a₀ → GaloisField p e) → GaloisField p e) :
      1 ≤ f₀ → σ.symm = σ → σ ≠ RingEquiv.refl _ → IsHermitianForm σ B →
      PSU (GaloisField p e) (Fin a₀ → GaloisField p e) B ≤ Hbar →
      Hbar ≤ PGammaU (GaloisField p e) (Fin a₀ → GaloisField p e) B → AffineCompProjClass p e a₀ Hbar
  | pomega (Q : QuadraticForm (GaloisField p e) (Fin a₀ → GaloisField p e)) :
      (QuadraticMap.polarBilin Q).Nondegenerate → POmega (GaloisField p e) (Fin a₀ → GaloisField p e) Q ≤ Hbar →
      Hbar ≤ PGammaO (GaloisField p e) (Fin a₀ → GaloisField p e) Q → AffineCompProjClass p e a₀ Hbar
  | c3Subfield : PreservesC3FieldExt Hbar → AffineCompProjClass p e a₀ Hbar

/-- Specification structure for a primitive affine component `H ≤ Perm Ω` (`H' ≤ AΓL_{a₀}(p^e)`). -/
structure AffineCompRecogSpec (p e a₀ : ℕ) [Fact p.Prime]
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (H : Subgroup (Perm Ω)) where
  he : 1 ≤ e
  ha₀ : 2 ≤ a₀
  coordEquiv : Ω ≃ (Fin a₀ → GaloisField p e)
  le_AGammaL : H.map (Equiv.permCongrHom coordEquiv).toMonoidHom ≤
    AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e)
  trans_le : paAffTransGroup (Fin a₀ → GaloisField p e) ≤
    H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
  projClass : let H' := H.map (Equiv.permCongrHom coordEquiv).toMonoidHom
    let H₀ := paAffStabZero (Fin a₀ → GaloisField p e) H'
    letI : Nontrivial (Fin a₀ → GaloisField p e) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    AffineCompProjClass p e a₀ (paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e) H₀
      (paAffStabZero_le_GammaL le_AGammaL))

/-! ### 3. `paAffineDimBounds` & `paProjDimBounds`: reusing `SetupCore` & `ClassicalUpper` -/

private lemma card_PG_lt_card_vec {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] : Nat.card (ℙ K V) < Nat.card V := by
  let f : Option (ℙ K V) → V := fun o => match o with | none => 0 | some P => P.rep
  have hinj : Function.Injective f := fun x y h => by
    cases x with
    | none => cases y with | none => rfl | some Q => exact absurd h.symm Q.rep_ne_zero
    | some P => cases y with
      | none => exact absurd h P.rep_ne_zero
      | some Q =>
        have hmk : Projectivization.mk K P.rep P.rep_ne_zero =
            Projectivization.mk K Q.rep Q.rep_ne_zero := by
          rw [Projectivization.mk_eq_mk_iff]; exact ⟨1, by rw [one_smul]; exact h.symm⟩
        rw [← P.mk_rep, ← Q.mk_rep, hmk]
  have hle := Nat.card_le_card_of_injective f hinj
  haveI : Fintype (ℙ K V) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option] at hle
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Nat.lt_of_succ_le hle

/-- Dimension and projective cardinality bounds for an affine component `H ≤ AΓL_{a₀}(p^e)` with
`|H| > ((p^e)^a₀)^10`, reusing `Classical.Orders`, `ClassicalUpper`, and `SetupCore`. -/
theorem paAffineDimBounds {p e a₀ : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha₀ : 2 ≤ a₀)
    {H : Subgroup (Perm (Fin a₀ → GaloisField p e))}
    (hH : H ≤ AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    (hcard : ((p ^ e) ^ a₀) ^ 10 < Nat.card H) :
    let K := GaloisField p e; let V := Fin a₀ → K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    let H₀ := paAffStabZero V H; let Hbar := paProjImage K V H₀ (paAffStabZero_le_GammaL hH)
    9 ≤ a₀ ∧ Nat.card (ℙ K V) ^ 8 < Nat.card Hbar ∧
    (∀ (B : LinearMap.BilinForm K V), B.IsAlt → B.Nondegenerate → H₀ ≤ GammaSp K V B → 9 ≤ a₀) ∧
    (∀ (Q : QuadraticForm K V), (QuadraticMap.polarBilin Q).Nondegenerate →
      H₀ ≤ GammaOV K V Q → 9 ≤ a₀ ∧ (∀ m₀ : ℕ, a₀ = 2 * m₀ → 5 ≤ m₀)) := by
  let K := GaloisField p e; let V := Fin a₀ → K; haveI : Fintype K := Fintype.ofFinite K
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let H₀ := paAffStabZero V H; let Hbar := paProjImage K V H₀ (paAffStabZero_le_GammaL hH)
  have hq : Fintype.card K = p ^ e := by rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hq_nat : Nat.card K = p ^ e := by rw [Nat.card_eq_fintype_card, hq]
  have hV_nat : Nat.card V = (p ^ e) ^ a₀ := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin a₀), Fintype.card_fin, hq_nat]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := le_trans (by simpa using hp2) (Nat.pow_le_pow_right (by omega) he)
  have hpos_pe : 0 < p ^ e := lt_of_lt_of_le (by omega) hq2
  have hAG_le : Nat.card H ≤ (p ^ e) ^ (a₀ * a₀ + a₀ + 1) := by
    have h1 := Subgroup.card_le_of_le hH; rw [card_AGammaL, hV_nat] at h1
    have hgl := card_GammaL_le (p := p) (f := e) (d := a₀) he (by omega)
    have he_le : e ≤ p ^ e := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hp2 e)
    calc Nat.card H ≤ Nat.card (GammaL K V) * (p ^ e) ^ a₀ := h1
      _ ≤ (e * ((p ^ e) ^ (a₀ * a₀) - 1)) * (p ^ e) ^ a₀ := Nat.mul_le_mul_right _ hgl
      _ ≤ ((p ^ e) * (p ^ e) ^ (a₀ * a₀)) * (p ^ e) ^ a₀ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul he_le (Nat.sub_le _ _))
      _ = (p ^ e) ^ (a₀ * a₀ + a₀ + 1) := by ring
  have hd9 : 9 ≤ a₀ := by
    by_contra hlt; push Not at hlt
    have hpow : (p ^ e) ^ (a₀ * a₀ + a₀ + 1) ≤ ((p ^ e) ^ a₀) ^ 10 := calc
      (p ^ e) ^ (a₀ * a₀ + a₀ + 1) ≤ (p ^ e) ^ (a₀ * 10) := Nat.pow_le_pow_right hpos_pe (by nlinarith)
      _ = ((p ^ e) ^ a₀) ^ 10 := pow_mul _ _ _
    exact absurd (hcard.trans_le (hAG_le.trans hpow)) (lt_irrefl _)
  have hstab := card_le_mul_paAffStabZero H; rw [hV_nat] at hstab
  have hproj := card_le_mul_paProjImage (K := K) (V := V) ha₀ (Module.finrank_fin_fun K) H₀ (paAffStabZero_le_GammaL hH)
  rw [hq_nat] at hproj
  have hcard_bar : Nat.card (ℙ K V) ^ 8 < Nat.card Hbar := by
    have hPG_lt : Nat.card (ℙ K V) < (p ^ e) ^ a₀ := hV_nat ▸ card_PG_lt_card_vec
    have hq_lt_V : p ^ e - 1 < (p ^ e) ^ a₀ := calc
      p ^ e - 1 < p ^ e := Nat.sub_lt hpos_pe Nat.zero_lt_one
      _ ≤ (p ^ e) ^ a₀ := Nat.le_self_pow (by omega) _
    have hcomb : ((p ^ e) ^ a₀) ^ 10 < (p ^ e) ^ a₀ * (Nat.card Hbar * (p ^ e - 1)) :=
      hcard.trans_le (hstab.trans (Nat.mul_le_mul_left _ hproj))
    have hmul_lt : (p ^ e) ^ a₀ * (Nat.card Hbar * (p ^ e - 1)) ≤ ((p ^ e) ^ a₀) ^ 2 * Nat.card Hbar :=
      calc (p ^ e) ^ a₀ * (Nat.card Hbar * (p ^ e - 1)) = ((p ^ e) ^ a₀ * (p ^ e - 1)) * Nat.card Hbar := by ring
        _ ≤ ((p ^ e) ^ a₀ * (p ^ e) ^ a₀) * Nat.card Hbar := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq_lt_V.le)
        _ = ((p ^ e) ^ a₀) ^ 2 * Nat.card Hbar := by ring
    have hm8_lt : ((p ^ e) ^ a₀) ^ 8 < Nat.card Hbar := by
      by_contra hle; push Not at hle; exact absurd (hcomb.trans_le (hmul_lt.trans ((Nat.mul_le_mul_left _ hle).trans_eq (by ring)))) (lt_irrefl _)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hPG_lt.le 8) hm8_lt
  exact ⟨hd9, hcard_bar, fun _ _ _ _ => hd9, fun _ _ _ => ⟨hd9, fun m₀ hm₀ => by omega⟩⟩

/-- Direct alias for `SetupCore.d_ge_nine_of_card_gt_pow10`. -/
abbrev paProjDimBounds := @d_ge_nine_of_card_gt_pow10

/-! ### 4. `f3_hering_c3_bridge`: discharging Hering / `C₃` subfield cases -/

/-- Discharges `PreservesC3FieldExt H` via `not_isPreprimitive_of_preservesC3FieldExt` in
`ClassicalCertPart4.psl_cert_of_aschbacher`. -/
theorem f3_hering_c3_bridge (hPrimLit : PrimitiveLiterature) {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH_PG : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (hprim : IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H) :
    PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ H ∨
    (Even d ∧ ∃ B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e),
      B.IsAlt ∧ B.Nondegenerate ∧ PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H ∧
      H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B) := by
  rcases psl_cert_of_aschbacher hPrimLit p e d he hd9 H hH_PG hprim hcard with hPSL | hC3 | hSp
  · exact Or.inl hPSL
  · exact absurd hprim (not_isPreprimitive_of_preservesC3FieldExt H hC3)
  · exact Or.inr hSp

theorem f3_hering_c3_psp_bridge (hPrimLit : PrimitiveLiterature) {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e)) (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH_Sp : H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)
    (hprim : IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H) :
    PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H := by
  rcases psp_cert_of_aschbacher hPrimLit p e d B he hd9 hAlt hNd H hH_Sp hprim hcard with hPSp | hC3
  · exact hPSp
  · exact absurd hprim (not_isPreprimitive_of_preservesC3FieldExt H hC3)

theorem f3_hering_c3_affine_bridge (hPrimLit : PrimitiveLiterature) {p e a₀ : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha₀ : 2 ≤ a₀)
    {H : Subgroup (Perm (Fin a₀ → GaloisField p e))} (hAGL : H ≤ AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    (hcard : ((p ^ e) ^ a₀) ^ 10 < Nat.card H)
    (hprim : letI : Nontrivial (Fin a₀ → GaloisField p e) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      IsPreprimitive (paProjImage (GaloisField p e) (Fin a₀ → GaloisField p e)
        (paAffStabZero (Fin a₀ → GaloisField p e) H) (paAffStabZero_le_GammaL hAGL))
        (ℙ (GaloisField p e) (Fin a₀ → GaloisField p e))) :
    let K := GaloisField p e; let V := Fin a₀ → K
    letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    let Hbar := paProjImage K V (paAffStabZero V H) (paAffStabZero_le_GammaL hAGL)
    9 ≤ a₀ ∧ (PSL K V ≤ Hbar ∨ (Even a₀ ∧ ∃ B : LinearMap.BilinForm K V,
      B.IsAlt ∧ B.Nondegenerate ∧ PSp K V B ≤ Hbar ∧ Hbar ≤ PGammaSp K V B)) := by
  obtain ⟨hd9, hcard_bar, _, _⟩ := paAffineDimBounds he ha₀ hAGL hcard
  haveI : Nontrivial (Fin a₀ → GaloisField p e) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  exact ⟨hd9, f3_hering_c3_bridge hPrimLit he hd9 (paProjImage_le_PGammaL _ _ _ _) hprim hcard_bar⟩

/-! ### 5. `paAffineSocleEqBase` and `paClassicalPointStabSocle` -/

private theorem pa_normal_isPretransitive {Ω : Type*} [Fintype Ω]
    {G N : Subgroup (Perm Ω)} (hprim : IsPreprimitive G Ω)
    (hNG : N ≤ G) (hnorm : (N.subgroupOf G).Normal) (hNne : N ≠ ⊥) :
    MulAction.IsPretransitive N Ω := by
  obtain ⟨g, hgN, hg1⟩ : ∃ g ∈ N, g ≠ 1 := by
    by_contra hall; push Not at hall; exact hNne (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (hall x hx))
  obtain ⟨x, hgx⟩ : ∃ x : Ω, g x ≠ x := by by_contra hall; push Not at hall; exact hg1 (Equiv.ext hall)
  let B : Set Ω := MulAction.orbit N x
  have hblock : MulAction.IsBlock G B := fun g₁ g₂ hne => by
    by_contra hnd; apply hne; rw [Set.not_disjoint_iff] at hnd
    obtain ⟨_, ⟨_, ⟨⟨n₁, hn₁⟩, rfl⟩, hy1⟩, ⟨_, ⟨⟨n₂, hn₂⟩, rfl⟩, hy2⟩⟩ := hnd
    have h1 : g₁.1 (n₁ x) = g₂.1 (n₂ x) := hy1.trans hy2.symm
    ext u; constructor
    · rintro ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
      have hc := hnorm.conj_mem ⟨n * n₁⁻¹, hNG (N.mul_mem hn (N.inv_mem hn₁))⟩
        (N.mul_mem hn (N.inv_mem hn₁)) (g₂⁻¹ * g₁)
      refine ⟨(g₂.1⁻¹ * g₁.1 * (n * n₁⁻¹) * (g₂.1⁻¹ * g₁.1)⁻¹) (n₂ x), ⟨⟨_ * n₂, N.mul_mem hc hn₂⟩, rfl⟩, ?_⟩
      change g₂.1 ((g₂.1⁻¹ * g₁.1) (n (n₁⁻¹ ((g₁.1⁻¹ * g₂.1) (n₂ x))))) = g₁.1 (n x); simp [← h1]
    · rintro ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
      have hc := hnorm.conj_mem ⟨n * n₂⁻¹, hNG (N.mul_mem hn (N.inv_mem hn₂))⟩
        (N.mul_mem hn (N.inv_mem hn₂)) (g₁⁻¹ * g₂)
      refine ⟨(g₁.1⁻¹ * g₂.1 * (n * n₂⁻¹) * (g₁.1⁻¹ * g₂.1)⁻¹) (n₁ x), ⟨⟨_ * n₁, N.mul_mem hc hn₁⟩, rfl⟩, ?_⟩
      change g₁.1 ((g₁.1⁻¹ * g₂.1) (n (n₂⁻¹ ((g₂.1⁻¹ * g₁.1) (n₁ x))))) = g₂.1 (n x); simp [h1]
  rcases hprim.isTrivialBlock_of_isBlock hblock with hsub | huniv
  · exact absurd (hsub ⟨⟨g, hgN⟩, rfl⟩ ⟨1, rfl⟩) hgx
  · refine ⟨fun a b => ?_⟩
    obtain ⟨⟨n₁, hn₁⟩, h1⟩ := (huniv.symm ▸ Set.mem_univ a : a ∈ B)
    obtain ⟨⟨n₂, hn₂⟩, h2⟩ := (huniv.symm ▸ Set.mem_univ b : b ∈ B)
    exact ⟨⟨n₂ * n₁⁻¹, N.mul_mem hn₂ (N.inv_mem hn₁)⟩, by
      have h1' : n₁ x = a := h1; have h2' : n₂ x = b := h2
      change n₂ (n₁⁻¹ a) = b; rw [← h1', perm_inv_apply, h2']⟩

private theorem pa_affine_abelian_normal_eq_trans
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    {H_c A : Subgroup (Perm V)} (hHc_prim : IsPreprimitive H_c V)
    (hHc_AGL : H_c ≤ AGammaL K V) (hVT_le : paAffTransGroup V ≤ H_c)
    (hA_le : A ≤ H_c) (hA_norm : (A.subgroupOf H_c).Normal) (hA_ne : A ≠ ⊥)
    (hA_ab : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) : A = paAffTransGroup V := by
  have hVT_norm : ((paAffTransGroup V).subgroupOf H_c).Normal := ⟨fun ⟨t, htH⟩ htVT ⟨g, hgH⟩ =>
    (paAffTransGroup_normal_AGammaL K V).conj_mem ⟨t, hHc_AGL htH⟩ htVT ⟨g, hHc_AGL hgH⟩⟩
  have hI_ne : A ⊓ paAffTransGroup V ≠ ⊥ := fun hbot => by
    have hA_cent : A ≤ Subgroup.centralizer (paAffTransGroup V : Set (Perm V)) := fun a ha =>
      Subgroup.mem_centralizer_iff.2 fun t ht => by
        have h1 : t * a * t⁻¹ ∈ A := hA_norm.conj_mem ⟨a, hA_le ha⟩ ha ⟨t, hVT_le ht⟩
        have h2 : a * t⁻¹ * a⁻¹ ∈ paAffTransGroup V := hVT_norm.conj_mem
          ⟨t⁻¹, hVT_le ((paAffTransGroup V).inv_mem ht)⟩ ((paAffTransGroup V).inv_mem ht) ⟨a, hA_le ha⟩
        have hcomm : t * a * t⁻¹ * a⁻¹ ∈ A ⊓ paAffTransGroup V :=
          ⟨A.mul_mem h1 (A.inv_mem ha), by rw [show t * a * t⁻¹ * a⁻¹ = t * (a * t⁻¹ * a⁻¹) by group]; exact (paAffTransGroup V).mul_mem ht h2⟩
        rw [hbot, Subgroup.mem_bot] at hcomm
        calc t * a = (t * a * t⁻¹ * a⁻¹) * (a * t) := by group
          _ = a * t := by rw [hcomm, one_mul]
    have hA_le_VT : A ≤ paAffTransGroup V := (centralizer_paAffTransGroup_inf_AGammaL K V) ▸ le_inf hA_cent (hA_le.trans hHc_AGL)
    rw [inf_of_le_left hA_le_VT] at hbot; exact hA_ne hbot
  have hI_norm : ((A ⊓ paAffTransGroup V).subgroupOf H_c).Normal :=
    ⟨fun ⟨x, hxH⟩ hx ⟨g, hgH⟩ => ⟨hA_norm.conj_mem ⟨x, hxH⟩ hx.1 ⟨g, hgH⟩, hVT_norm.conj_mem ⟨x, hxH⟩ hx.2 ⟨g, hgH⟩⟩⟩
  have hI_tr := pa_normal_isPretransitive hHc_prim (inf_le_left.trans hA_le) hI_norm hI_ne
  have hVT_le_A : paAffTransGroup V ≤ A := by
    rintro _ ⟨v, rfl⟩; obtain ⟨⟨t, htA, w, hw⟩, htv⟩ := hI_tr.exists_smul_eq (0 : V) v
    have htv0 : t 0 = v := htv
    rw [hw] at htv0; have htv' : (0 : V) + w = v := htv0
    rw [zero_add] at htv'; subst htv'; exact hw ▸ htA
  have hA_le_VT : A ≤ paAffTransGroup V := (centralizer_paAffTransGroup_inf_AGammaL K V) ▸
    le_inf (fun a ha => Subgroup.mem_centralizer_iff.2 fun t ht => (hA_ab a ha t (hVT_le_A ht)).symm) (hA_le.trans hHc_AGL)
  exact le_antisymm hA_le_VT hVT_le_A

/-- Affine-component socle theorem for `G' ≤ productGroup H l` (`H ≤ AΓL_{a₀}(p^e)`,
`paAffTransGroup ≤ paProdCompGroup G' c₀`, `IsAffineType G'`, `IsPreprimitive G'`), reusing
`hPrimLit.bpsSocleInBase`, `prodCompGroup_isPreprimitive_of_global`, and `top_transitive_of_isPreprimitive`. -/
theorem paAffineSocleEqBase (hPrimLit : PrimitiveLiterature)
    {p e a₀ l : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha₀ : 1 ≤ a₀) (hl : 2 ≤ l)
    {H : Subgroup (Perm (Fin a₀ → GaloisField p e))} (hH_AGL : H ≤ AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e))
    {G' : Subgroup (Perm (Fin l → (Fin a₀ → GaloisField p e)))}
    (hprim : IsPreprimitive G' (Fin l → (Fin a₀ → GaloisField p e)))
    (haff : IsAffineType G') (hTop : G' ≤ productGroup H l)
    (c₀ : Fin l) (hVT₀ : paAffTransGroup (Fin a₀ → GaloisField p e) ≤ paProdCompGroup G' c₀) :
    let V := Fin a₀ → GaloisField p e
    baseGroup (paAffTransGroup V) l ≤ G' ∧
    (∀ M : Subgroup G', IsMinimalNormal M → M.map G'.subtype = baseGroup (paAffTransGroup V) l) := by
  let K := GaloisField p e; let V := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  have hV_card : 2 ≤ Fintype.card V := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hK2 : 2 ≤ Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
      exact le_trans (by simpa using hp2) (Nat.pow_le_pow_right (by omega) he)
    change 2 ≤ Fintype.card (Fin a₀ → K); rw [Fintype.card_fun, Fintype.card_fin]
    exact le_trans hK2 (Nat.le_self_pow (by omega) _)
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have htop_tr := top_transitive_of_isPreprimitive (G := G')
    (fun g hg => mem_wreathProd.1 ((hTop.trans (productGroup_mono le_top l)) hg))
  have hVTc : ∀ c : Fin l, paAffTransGroup V ≤ paProdCompGroup G' c := fun c t ht => by
    obtain ⟨g, hgG, τ, σ, hf, hτ⟩ := htop_tr c₀ c; obtain ⟨τ', σ', hσ', hf'⟩ := hTop hgG
    have hτ_eq : τ = τ' := productForm_unique hf hf'
    have hσc_eq : σ c₀ = σ' c₀ := Equiv.ext fun x => by
      have hfx := hf (fun _ => x) c₀; rw [hτ_eq, hf'] at hfx; exact hfx.symm
    have hσc : σ c₀ ∈ H := hσc_eq ▸ hσ' c₀
    have hconj : (σ c₀)⁻¹ * t * σ c₀ ∈ paAffTransGroup V :=
      (paAffTransGroup_normal_AGammaL K V).conj_mem ⟨t, paAffTransGroup_le_AGammaL K V ht⟩ ht
        ⟨(σ c₀)⁻¹, (AGammaL K V).inv_mem (hH_AGL hσc)⟩
    obtain ⟨g₁, hg₁, τ₁, σ₁, hf₁, hτ₁, hσ₁⟩ := hVT₀ hconj
    have hinv : τ⁻¹ c = c₀ := by rw [← hτ]; exact τ.left_inv c₀
    exact ⟨g * g₁ * g⁻¹, G'.mul_mem (G'.mul_mem hgG hg₁) (G'.inv_mem hgG),
      τ * τ₁ * τ⁻¹, _, productForm_mul (productForm_mul hf hf₁) (productForm_inv hf),
      by simp [Perm.mul_apply, hinv, hτ₁, hτ], by simp [hinv, hτ₁, hσ₁, mul_assoc]⟩
  obtain ⟨N, hNG', hN_norm, hN_reg, hN_ab, _⟩ := haff
  have hN_min : IsMinimalNormal (N.subgroupOf G') := by
    refine ⟨hN_norm, fun hbot => ?_, fun K₀ hK₀_norm hK₀_le => ?_⟩
    · obtain ⟨g, hgN, hgv⟩ := hN_reg.1 (fun _ => 0)
        (Function.update (fun _ => 0) ⟨0, by omega⟩ (Pi.single ⟨0, by omega⟩ (1 : K)))
      have hg1' : g = 1 := congrArg Subtype.val (Subgroup.mem_bot.1 (hbot ▸ hgN) : (⟨g, hNG' hgN⟩ : G') = 1)
      rw [hg1', Perm.one_apply] at hgv; simpa using congrFun (congrFun hgv ⟨0, by omega⟩) ⟨0, by omega⟩
    · by_cases hbot : K₀ = ⊥
      · exact Or.inl hbot
      · refine Or.inr (le_antisymm hK₀_le fun ⟨x, hxG⟩ hxN => ?_)
        have hK₀_map_norm : ((K₀.map G'.subtype).subgroupOf G').Normal := ⟨fun ⟨n, _⟩ ⟨k, hkK, hkn⟩ g =>
          ⟨g * k * g⁻¹, hK₀_norm.conj_mem k hkK g, by change g.1 * k.1 * g.1⁻¹ = g.1 * n * g.1⁻¹; rw [show k.1 = n from hkn]⟩⟩
        have hK₀_ne : K₀.map G'.subtype ≠ ⊥ := fun h => hbot (eq_bot_iff.2 fun k hk =>
          Subgroup.mem_bot.2 (Subtype.ext (Subgroup.mem_bot.1 (h ▸ ⟨k, hk, rfl⟩))))
        obtain ⟨⟨_, hx'⟩, hkx⟩ := (pa_normal_isPretransitive hprim (by rintro _ ⟨k, _, rfl⟩; exact k.2)
          hK₀_map_norm hK₀_ne).exists_smul_eq (fun _ : Fin l => (0 : V)) (x (fun _ => 0))
        obtain ⟨k, hkK, hkeq⟩ := hx'
        have hkx' : k.1 (fun _ => 0) = x (fun _ => 0) := by simpa [← hkeq] using hkx
        have hxeq : k.1 = x := eq_of_inv_mul_eq_one (hN_reg.2 _ (N.mul_mem
          (N.inv_mem (show k.1 ∈ N from hK₀_le hkK)) (show x ∈ N from hxN)) _
          (by change k.1⁻¹ (x (fun _ => 0)) = _; rw [← hkx', perm_inv_apply]))
        have hk_eq : k = ⟨x, hxG⟩ := Subtype.ext hxeq
        exact hk_eq ▸ hkK
  have hN_baseH : (N.subgroupOf G').map G'.subtype ≤ baseGroup H l :=
    hPrimLit.bpsSocleInBase V H l G' hV_card hl hTop (N.subgroupOf G') hN_min (isPretransitive_of_minimalNormal hprim hN_min)
  have hN_eq_map : (N.subgroupOf G').map G'.subtype = N := by ext x; exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hNG' hx⟩, hx, rfl⟩⟩
  rw [hN_eq_map] at hN_baseH
  have hN_baseVT : N ≤ baseGroup (paAffTransGroup V) l := by
    let eBase : baseGroup H l ≃* (Fin l → H) := baseGroupEquivPi H
    let toH : N →* (Fin l → H) := eBase.toMonoidHom.comp (MonoidHom.codRestrict N.subtype (baseGroup H l) fun x => hN_baseH x.2)
    have htoH_eval : ∀ x : N, baseHom V l (fun j => (toH x j).1) = x.1 := fun x =>
      congrArg Subtype.val (eBase.symm_apply_apply ⟨x.1, hN_baseH x.2⟩)
    intro x hxN
    refine mem_baseGroup.2 ⟨fun c => (toH ⟨x, hxN⟩ c).1, fun c => ?_, htoH_eval ⟨x, hxN⟩⟩
    let πc : Subgroup (Perm V) := (H.subtype.comp ((Pi.evalMonoidHom (fun _ : Fin l => H) c).comp toH)).range
    have hπc_le : πc ≤ paProdCompGroup G' c := by
      rintro _ ⟨y, rfl⟩; exact ⟨y.1, hNG' y.2, 1, fun j => (toH y j).1, fun z k => by rw [← htoH_eval y]; rfl, rfl, rfl⟩
    have hπc_norm : (πc.subgroupOf (paProdCompGroup G' c)).Normal := by
      refine ⟨fun ⟨_, _⟩ ⟨y, hy⟩ ⟨_, g, hgG, τ, σ, hf, hτc, h_eq⟩ => ?_⟩
      have hconjN := hN_norm.conj_mem ⟨y.1, hNG' y.2⟩ y.2 ⟨g, hgG⟩
      refine ⟨⟨g * y.1 * g⁻¹, hconjN⟩, ?_⟩
      have hinv : τ⁻¹ c = c := Perm.inv_eq_iff_eq.2 hτc.symm
      have hval : (⟨g * y.1 * g⁻¹, hconjN⟩ : N).1 = g * baseHom V l (fun j => (toH y j).1) * g⁻¹ := by
        change g * y.1 * g⁻¹ = _; rw [htoH_eval y]
      have h2 := congrFun (baseHom_injective ((htoH_eval ⟨g * y.1 * g⁻¹, hconjN⟩).trans
        (hval.trans (baseHom_conj_productForm hf)))) c
      have hy' : (toH y c).1 = _ := hy
      simpa [← h_eq, hinv, hy'] using h2
    have hπc_ab : ∀ u ∈ πc, ∀ w ∈ πc, u * w = w * u := by
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
      have hc' : y₁ * y₂ = y₂ * y₁ := Subtype.ext (hN_ab y₁.1 y₁.2 y₂.1 y₂.2)
      simpa [map_mul] using congrArg (fun z : N => (toH z c).1) hc'
    have hπc_ne : πc ≠ ⊥ := fun hbot => by
      obtain ⟨v₀, v₁, hv₀₁⟩ := exists_pair_ne V
      obtain ⟨y, hyN, hy⟩ := hN_reg.1 (fun _ : Fin l => v₀) (fun _ : Fin l => v₁)
      have hy_id : (toH ⟨y, hyN⟩ c).1 = 1 := Subgroup.mem_bot.1 (hbot ▸ (⟨⟨y, hyN⟩, rfl⟩ : _ ∈ πc))
      have h2 : (⟨y, hyN⟩ : N).1 (fun _ : Fin l => v₀) c = v₁ := congrFun hy c
      rw [← htoH_eval ⟨y, hyN⟩, baseHom_apply, hy_id, Perm.one_apply] at h2; exact hv₀₁ h2
    have hcomp_prim : IsPreprimitive (paProdCompGroup G' c) V :=
      prodCompGroup_isPreprimitive_of_global hprim (hTop.trans (productGroup_mono le_top l)) c
    exact (pa_affine_abelian_normal_eq_trans hcomp_prim
      ((prodCompGroup_le_of_le_productGroup hTop c).trans hH_AGL) (hVTc c)
      hπc_le hπc_norm hπc_ne hπc_ab) ▸ ⟨⟨x, hxN⟩, rfl⟩
  have hcard_N : Nat.card N = Nat.card (baseGroup (paAffTransGroup V) l) := by
    let invF : (Fin l → V) → N := fun z => ⟨(hN_reg.1 (fun _ => 0) z).choose, (hN_reg.1 (fun _ => 0) z).choose_spec.1⟩
    have hL : ∀ g : N, invF (g.1 (fun _ => 0)) = g := fun g => Subtype.ext (eq_of_inv_mul_eq_one (hN_reg.2 _
      (N.mul_mem (N.inv_mem (invF (g.1 (fun _ => 0))).2) g.2) (fun _ => 0) (by
        have hw : (invF (g.1 (fun _ => 0))).1 (fun _ => 0) = g.1 (fun _ => 0) :=
          (hN_reg.1 (fun _ => 0) (g.1 (fun _ => 0))).choose_spec.2
        have hstep : ((invF (g.1 (fun _ => 0))).1⁻¹ * g.1) (fun _ => 0) =
            (invF (g.1 (fun _ => 0))).1⁻¹ ((invF (g.1 (fun _ => 0))).1 (fun _ => 0)) :=
          congrArg (fun x => (invF (g.1 (fun _ => 0))).1⁻¹ x) hw.symm
        exact hstep.trans (perm_inv_apply _ _))))
    have hN_card_V : Nat.card N = Nat.card (Fin l → V) := Nat.card_congr
      ⟨fun g => g.1 (fun _ => 0), invF, hL, fun z => (hN_reg.1 (fun _ => 0) z).choose_spec.2⟩
    have hB_card : Nat.card (baseGroup (paAffTransGroup V) l) = Nat.card (Fin l → V) := by
      rw [Nat.card_congr (baseGroupEquivPi (paAffTransGroup V)).toEquiv, Nat.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, card_paAffTransGroup V, Nat.card_fun]; simp [Nat.card_eq_fintype_card, V]
    rw [hN_card_V, hB_card]
  have hN_eq_base : N = baseGroup (paAffTransGroup V) l := Subgroup.eq_of_le_of_card_ge hN_baseVT hcard_N.ge
  refine ⟨hN_eq_base ▸ hNG', fun M hM => ?_⟩
  have hMN : (M.map G'.subtype).subgroupOf G' = N.subgroupOf G' := by
    by_contra hne
    have hI_eq : M ⊓ N.subgroupOf G' = ⊥ := by
      rcases hM.2.2 (M ⊓ N.subgroupOf G') (@Subgroup.normal_inf_normal _ _ M (N.subgroupOf G') hM.1 hN_min.1) inf_le_left with hbot | htop
      · exact hbot
      · rcases hN_min.2.2 M hM.1 (le_trans (le_of_eq htop.symm) inf_le_right) with hM_bot | hM_top
        · exact absurd hM_bot hM.2.1
        · exact absurd (by ext x; exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ (hM_top ▸ hy), fun hx => ⟨x, hM_top ▸ hx, rfl⟩⟩) hne
    have hM_cent : ∀ m ∈ M, ∀ n ∈ N, m.1 * n = n * m.1 := fun m hm n hn => by
      have hcomm : m * ⟨n, hNG' hn⟩ * m⁻¹ * ⟨n, hNG' hn⟩⁻¹ ∈ M ⊓ N.subgroupOf G' := ⟨by
          rw [show m * ⟨n, hNG' hn⟩ * m⁻¹ * ⟨n, hNG' hn⟩⁻¹ = m * (⟨n, hNG' hn⟩ * m⁻¹ * ⟨n, hNG' hn⟩⁻¹) by group]
          exact M.mul_mem hm (hM.1.conj_mem m⁻¹ (M.inv_mem hm) ⟨n, hNG' hn⟩), N.mul_mem (hN_norm.conj_mem ⟨n, hNG' hn⟩ hn m) (N.inv_mem hn)⟩
      rw [hI_eq, Subgroup.mem_bot] at hcomm; have hval : m.1 * n * m.1⁻¹ * n⁻¹ = 1 := congrArg Subtype.val hcomm
      calc m.1 * n = (m.1 * n * m.1⁻¹ * n⁻¹) * (n * m.1) := by group
        _ = n * m.1 := by rw [hval, one_mul]
    have hM_baseH := hPrimLit.bpsSocleInBase V H l G' hV_card hl hTop M hM (isPretransitive_of_minimalNormal hprim hM)
    obtain ⟨m, hmM, hmne⟩ : ∃ m ∈ M, m ≠ 1 := by by_contra hall; push Not at hall; exact hM.2.1 (eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 (hall x hx))
    obtain ⟨σ, hσ, hmσ⟩ := mem_baseGroup.1 (hM_baseH ⟨m, hmM, rfl⟩)
    have hm_in_VT : m.1 ∈ baseGroup (paAffTransGroup V) l := mem_baseGroup.2 ⟨σ, fun c => by
      rw [← centralizer_paAffTransGroup_inf_AGammaL K V]; refine ⟨Subgroup.mem_centralizer_iff.2 fun t ht => ?_, hH_AGL (hσ c)⟩
      have ht_base : baseHom V l (Function.update 1 c t) ∈ baseGroup (paAffTransGroup V) l := mem_baseGroup.2
        ⟨Function.update 1 c t, fun j => by by_cases hj : j = c <;> simp [hj, (paAffTransGroup V).one_mem]; simpa using ht, rfl⟩
      have hmul : baseHom V l σ * baseHom V l (Function.update 1 c t) = baseHom V l (Function.update 1 c t) * baseHom V l σ := by simpa [hmσ] using hM_cent m hmM _ (hN_eq_base ▸ ht_base)
      rw [← map_mul, ← map_mul] at hmul; simpa using (congrFun (baseHom_injective hmul) c).symm, hmσ⟩
    exact hmne (Subgroup.mem_bot.1 (by rw [← hI_eq]; exact ⟨hmM, hN_eq_base ▸ hm_in_VT⟩))
  calc M.map G'.subtype = ((M.map G'.subtype).subgroupOf G').map G'.subtype := by ext x; exact ⟨fun hx => ⟨⟨x, let ⟨y, _, hyx⟩ := hx; hyx ▸ y.2⟩, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ hy⟩
    _ = (N.subgroupOf G').map G'.subtype := by rw [hMN]
    _ = baseGroup (paAffTransGroup V) l := hN_eq_map.trans hN_eq_base
abbrev paClassicalPointStabSocle := @pa_socle_of_classical_comp
end
end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
