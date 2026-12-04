import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.OuterSubs.ChebGoodScan
import GaloisGroups.E2E.NumberTheoryProg.P49Final

/-!
# Certified Unconditional-Soundness Normal-Quotient Chebotarev Engine

Shared certified Chebotarev outer engine consumed by `PhaseD_AS/G4Outer` (normal `PSU`),
`PhaseD_AS/F2LKSpace` (normal `PΓL`), and `PhaseD_AS/G3Flag` (`Z = C_g ⊴ C_g : (C_f × C_2)`).

1. **Pure Group-Theoretic Theorems (`PureGroupTheory`)**:
   * `cyclicNormal_abQuot_cheb_sound`: unconditional soundness on finite quotient `Abar`
     (without assuming `Gbar ⊴ Abar` or `IsCyclic Z`).
   * `cyclicNormal_abQuot_cheb_complete`: completeness when `Gbar ⊴ Abar` and `Z` is cyclic.
   * `cyclicNormal_lift_cheb_sound` / `cyclicNormal_lift_cheb_complete`: lifted versions on
     subgroups `T ≤ Z_lift ≤ A` of any finite group `Γ`, expressing Cert 2 via the Schreier–Sims
     order equation `|⟨r₀, T⟩| · |H ⊔ Z_lift| = |H| · |Z_lift|`.

2. **Computable `GProg` Engine (`ComputableEngine`)**:
   `resRootsBound`, `certReadingP`, `cert2LoopP`, `cyclicNormalChebCertP`, `chebCertBound`
   (`#assert_computable`).

3. **Specifications, QRH Bridge, and Cost (`ReadingSpecs`, `ChebQRHBridge`, `MainTheorems`)**:
   * `exists_chebHitsAt_of_qrh`, `exists_chebCert_cutoff`: bridge from
     `OuterSubs.chebScanQuotAvoid` under `QRH δ` and `AnalyticLiterature`.
   * `cyclicNormalChebCertP_sound`, `cyclicNormalChebCertP_complete`,
     `cyclicNormalChebCertP_cost`, `cyclicNormalChebCertP_cost_polyB`.
-/

set_option autoImplicit false

open Polynomial Equiv IntermediateField NumberField

namespace GaloisGroups.E2E.Primitive.OuterShared

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.NumberTheory GaloisGroups.E2E.NumberTheoryProg
open GaloisGroups.E2E.OuterSubs

/-! ## Section 1: Pure Group-Theoretic Soundness & Completeness -/

section PureGroupTheory

/-- Two subgroups `H ≤ K` of a finite group with equal cardinality are equal. -/
theorem subgroup_eq_of_le_of_card_eq {Γ : Type*} [Group Γ] [Finite Γ]
    {H K : Subgroup Γ} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  have : Fintype Γ := Fintype.ofFinite Γ
  have hsub : (H : Set Γ).toFinset ⊆ (K : Set Γ).toFinset := fun x hx =>
    Set.mem_toFinset.2 (hle (Set.mem_toFinset.1 hx))
  have hfc : (H : Set Γ).toFinset.card = (K : Set Γ).toFinset.card := by
    simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using hcard
  have hfeq := Finset.eq_of_subset_of_card_le hsub hfc.ge
  ext x; simpa only [Set.mem_toFinset, SetLike.mem_coe] using Finset.ext_iff.1 hfeq x

/-- First Isomorphism cardinality formula: `|K| = |φ(K)| · |K ⊓ ker φ|` for finite `Γ`. -/
theorem card_subgroup_eq_card_map_mul_card_inf_ker {Γ Q : Type*} [Group Γ] [Finite Γ] [Group Q]
    (φ : Γ →* Q) (K : Subgroup Γ) :
    Nat.card K = Nat.card (K.map φ) * Nat.card (K ⊓ φ.ker : Subgroup Γ) := by
  let f : K →* Q := φ.comp K.subtype
  have hrange : f.range = K.map φ := by
    ext y; simp only [MonoidHom.mem_range, Subgroup.mem_map, f, MonoidHom.comp_apply,
      Subgroup.coe_subtype]
    exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩
  have hker_card : Nat.card f.ker = Nat.card (K ⊓ φ.ker : Subgroup Γ) :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hquot_card : Nat.card (K ⧸ f.ker) = Nat.card (K.map φ) := by
    rw [← hrange]; exact Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hlag := Subgroup.index_mul_card f.ker
  rw [Subgroup.index_eq_card, hquot_card, hker_card] at hlag
  exact hlag.symm

/-- Conjugation preserves `orderOf`. -/
theorem orderOf_conj_eq {Γ : Type*} [Group Γ] (a x : Γ) : orderOf (a * x * a⁻¹) = orderOf x := by
  simpa [MulAut.conj_apply] using (MulAut.conj a).orderOf_eq x

/-- Cardinality of `K.subgroupOf A` equals cardinality of `K` when `K ≤ A`. -/
theorem card_subgroupOf_eq {Γ : Type*} [Group Γ] {K A : Subgroup Γ} (hKA : K ≤ A) :
    Nat.card (K.subgroupOf A) = Nat.card K :=
  Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hKA y.2⟩, y.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- `subgroupOf` preserves binary suprema for subgroups contained in `A`. -/
theorem subgroupOf_sup_eq {Γ : Type*} [Group Γ] {H K A : Subgroup Γ} (hHA : H ≤ A) (hKA : K ≤ A) :
    (H ⊔ K).subgroupOf A = H.subgroupOf A ⊔ K.subgroupOf A := by
  refine le_antisymm ?_ (sup_le (Subgroup.subgroupOf_mono A le_sup_left)
    (Subgroup.subgroupOf_mono A le_sup_right))
  have hle : H ⊔ K ≤ (H.subgroupOf A ⊔ K.subgroupOf A).map A.subtype :=
    sup_le (fun x hx => ⟨⟨x, hHA hx⟩, le_sup_left (α := Subgroup A) hx, rfl⟩)
      (fun x hx => ⟨⟨x, hKA hx⟩, le_sup_right (α := Subgroup A) hx, rfl⟩)
  intro x hx; obtain ⟨y, hy, hyx⟩ := hle hx; rwa [← Subtype.ext hyx]

/-- Quotient map distributes over `⊓` when one subgroup contains the kernel. -/
theorem map_inf_eq_of_ker_le {Γ Q : Type*} [Group Γ] [Group Q] (φ : Γ →* Q)
    {H K : Subgroup Γ} (hker : φ.ker ≤ H) : (H ⊓ K).map φ = H.map φ ⊓ K.map φ := by
  refine le_antisymm (Subgroup.map_inf_le H K φ) ?_
  rintro y ⟨⟨h, hh, rfl⟩, ⟨k, hk, hkh⟩⟩
  have hdiff : h⁻¹ * k ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hkh, inv_mul_cancel]
  exact ⟨k, ⟨by rw [show k = h * (h⁻¹ * k) by group]; exact H.mul_mem hh (hker hdiff), hk⟩, hkh⟩

/-- **Unconditional Soundness (`cyclicNormal_abQuot_cheb_sound`)**:
For finite `Abar` with normal `Z ⊴ Abar` and abelian `Abar / Z`, if `Hbar = Subgroup.closure rs`
satisfies Cert 1 (`Hbar.Normal`), every `g ∈ Gbar` has an `Abar`-conjugate in `rs`, every `r ∈ rs`
is `Abar`-conjugate to some `g ∈ Gbar`, and Cert 2 (`∃ r₀ ∈ rs, r₀ ∈ Z ∧ orderOf r₀ = |Hbar ⊓ Z|`),
then **`Gbar = Hbar`** unconditionally (without assuming `Gbar.Normal` or `IsCyclic Z`). -/
theorem cyclicNormal_abQuot_cheb_sound {Abar : Type*} [Group Abar] [Finite Abar]
    (Z : Subgroup Abar) [Z.Normal]
    (hAb : ∀ x y : Abar ⧸ Z, x * y = y * x)
    (Gbar Hbar : Subgroup Abar) (rs : Set Abar)
    (hH_eq : Hbar = Subgroup.closure rs)
    (hHnorm : Hbar.Normal)
    (hG_to_rs : ∀ g ∈ Gbar, ∃ a : Abar, ∃ r ∈ rs, a * g * a⁻¹ = r)
    (hrs_to_G : ∀ r ∈ rs, ∃ a : Abar, ∃ g ∈ Gbar, a * r * a⁻¹ = g)
    (hCert2 : ∃ r₀ ∈ rs, r₀ ∈ Z ∧ orderOf r₀ = Nat.card (Hbar ⊓ Z : Subgroup Abar)) :
    Gbar = Hbar := by
  have hGH : Gbar ≤ Hbar := fun g hg => by
    obtain ⟨a, r, hr, har⟩ := hG_to_rs g hg
    have hc := hHnorm.conj_mem r (hH_eq ▸ Subgroup.subset_closure hr) a⁻¹
    rwa [show a⁻¹ * r * a⁻¹⁻¹ = g by rw [← har]; group] at hc
  let π : Abar →* Abar ⧸ Z := QuotientGroup.mk' Z
  have hπ_conj : ∀ a x : Abar, π (a * x * a⁻¹) = π x := fun a x => by
    rw [map_mul, map_mul, map_inv, hAb (π a) (π x), mul_assoc, mul_inv_cancel, mul_one]
  have hmap_eq : Gbar.map π = Hbar.map π := by
    refine le_antisymm (Subgroup.map_mono hGH) ?_
    rw [hH_eq, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨a, g, hg, hag⟩ := hrs_to_G r hr
    rw [← hπ_conj a r, hag]; exact Subgroup.mem_map_of_mem π hg
  have hinf_eq : (Gbar ⊓ Z : Subgroup Abar) = (Hbar ⊓ Z : Subgroup Abar) := by
    have hinf_le : (Gbar ⊓ Z : Subgroup Abar) ≤ (Hbar ⊓ Z : Subgroup Abar) := inf_le_inf_right Z hGH
    obtain ⟨r₀, hr₀_rs, hr₀_Z, hr₀_ord⟩ := hCert2
    obtain ⟨a, g₀, hg₀_G, hag₀⟩ := hrs_to_G r₀ hr₀_rs
    have hg₀_Z : g₀ ∈ Z := hag₀ ▸ (‹Z.Normal›).conj_mem r₀ hr₀_Z a
    have hdvd : orderOf (⟨g₀, hg₀_G, hg₀_Z⟩ : (Gbar ⊓ Z : Subgroup Abar)) ∣
        Nat.card (Gbar ⊓ Z : Subgroup Abar) := orderOf_dvd_natCard _
    have hle1 : Nat.card (Hbar ⊓ Z : Subgroup Abar) ≤ Nat.card (Gbar ⊓ Z : Subgroup Abar) := by
      rw [← hr₀_ord, ← orderOf_conj_eq a r₀, hag₀,
        ← Subgroup.orderOf_mk (H := (Gbar ⊓ Z : Subgroup Abar)) g₀ ⟨hg₀_G, hg₀_Z⟩]
      exact Nat.le_of_dvd Nat.card_pos hdvd
    have hle2 := Nat.card_le_card_of_injective (Subgroup.inclusion hinf_le)
      (Subgroup.inclusion_injective hinf_le)
    exact subgroup_eq_of_le_of_card_eq hinf_le (le_antisymm hle2 hle1)
  have hker : π.ker = Z := QuotientGroup.ker_mk' Z
  have hcardG := card_subgroup_eq_card_map_mul_card_inf_ker π Gbar
  have hcardH := card_subgroup_eq_card_map_mul_card_inf_ker π Hbar
  rw [hker] at hcardG hcardH
  exact subgroup_eq_of_le_of_card_eq hGH (by rw [hcardG, hcardH, hmap_eq, hinf_eq])

/-- **Completeness (`cyclicNormal_abQuot_cheb_complete`)**:
When `Gbar ⊴ Abar`, `Z ⊴ Abar` is cyclic with `Abar / Z` abelian, every `g ∈ Gbar` has an
`Abar`-conjugate in `rs`, and every `r ∈ rs` is `Abar`-conjugate to some `g ∈ Gbar`, then
`Hbar := Subgroup.closure rs` equals `Gbar`, satisfies Cert 1 (`Hbar.Normal`), and satisfies
Cert 2 (`∃ r₀ ∈ rs, r₀ ∈ Z ∧ orderOf r₀ = |Hbar ⊓ Z|`). -/
theorem cyclicNormal_abQuot_cheb_complete {Abar : Type*} [Group Abar] [Finite Abar]
    (Z : Subgroup Abar) [Z.Normal] [IsCyclic Z]
    (hAb : ∀ x y : Abar ⧸ Z, x * y = y * x)
    (Gbar : Subgroup Abar) [hGnorm : Gbar.Normal] (rs : Set Abar)
    (hG_to_rs : ∀ g ∈ Gbar, ∃ a : Abar, ∃ r ∈ rs, a * g * a⁻¹ = r)
    (hrs_to_G : ∀ r ∈ rs, ∃ a : Abar, ∃ g ∈ Gbar, a * r * a⁻¹ = g) :
    let Hbar := Subgroup.closure rs
    Hbar = Gbar ∧ Hbar.Normal ∧
      ∃ r₀ ∈ rs, r₀ ∈ Z ∧ orderOf r₀ = Nat.card (Hbar ⊓ Z : Subgroup Abar) := by
  dsimp only
  set Hbar : Subgroup Abar := Subgroup.closure rs
  have hHG : Hbar ≤ Gbar := (Subgroup.closure_le Gbar).2 fun r hr => by
    obtain ⟨a, g, hg, hag⟩ := hrs_to_G r hr
    have hc := hGnorm.conj_mem g hg a⁻¹
    rwa [show a⁻¹ * g * a⁻¹⁻¹ = r by rw [← hag]; group] at hc
  let π : Abar →* Abar ⧸ Z := QuotientGroup.mk' Z
  have hπ_conj : ∀ a x : Abar, π (a * x * a⁻¹) = π x := fun a x => by
    rw [map_mul, map_mul, map_inv, hAb (π a) (π x), mul_assoc, mul_inv_cancel, mul_one]
  have hmap_eq : Hbar.map π = Gbar.map π := by
    refine le_antisymm (Subgroup.map_mono hHG) ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, r, hr, har⟩ := hG_to_rs g hg
    rw [← hπ_conj a g, har]; exact Subgroup.mem_map_of_mem π (Subgroup.subset_closure hr)
  obtain ⟨⟨⟨g₀, hg₀Z⟩, hg₀G⟩, hgen⟩ := IsCyclic.exists_generator (α := Gbar.subgroupOf Z)
  have hcard_GZ : Nat.card (Gbar.subgroupOf Z) = Nat.card (Gbar ⊓ Z : Subgroup Abar) :=
    Nat.card_congr ⟨fun x => ⟨x.1.1, x.2, x.1.2⟩, fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hg₀_ord : orderOf g₀ = Nat.card (Gbar ⊓ Z : Subgroup Abar) := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hgen
    have h2 : orderOf (⟨⟨g₀, hg₀Z⟩, hg₀G⟩ : Gbar.subgroupOf Z) = orderOf g₀ := by
      rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
    rw [← h2, h1, hcard_GZ]
  obtain ⟨a₀, r₀, hr₀_rs, ha₀⟩ := hG_to_rs g₀ hg₀G
  have hr₀_Z : r₀ ∈ Z := ha₀ ▸ (‹Z.Normal›).conj_mem g₀ hg₀Z a₀
  have hr₀_H : r₀ ∈ Hbar := Subgroup.subset_closure hr₀_rs
  have hr₀_ord : orderOf r₀ = Nat.card (Gbar ⊓ Z : Subgroup Abar) := by
    rw [← ha₀, orderOf_conj_eq, hg₀_ord]
  have hinf_eq : (Hbar ⊓ Z : Subgroup Abar) = (Gbar ⊓ Z : Subgroup Abar) := by
    have hinf_le : (Hbar ⊓ Z : Subgroup Abar) ≤ (Gbar ⊓ Z : Subgroup Abar) := inf_le_inf_right Z hHG
    have hdvd : orderOf (⟨r₀, hr₀_H, hr₀_Z⟩ : (Hbar ⊓ Z : Subgroup Abar)) ∣
        Nat.card (Hbar ⊓ Z : Subgroup Abar) := orderOf_dvd_natCard _
    have hle1 : Nat.card (Gbar ⊓ Z : Subgroup Abar) ≤ Nat.card (Hbar ⊓ Z : Subgroup Abar) := by
      rw [← hr₀_ord, ← Subgroup.orderOf_mk (H := (Hbar ⊓ Z : Subgroup Abar)) r₀ ⟨hr₀_H, hr₀_Z⟩]
      exact Nat.le_of_dvd Nat.card_pos hdvd
    have hle2 := Nat.card_le_card_of_injective (Subgroup.inclusion hinf_le)
      (Subgroup.inclusion_injective hinf_le)
    exact subgroup_eq_of_le_of_card_eq hinf_le (le_antisymm hle2 hle1)
  have hker : π.ker = Z := QuotientGroup.ker_mk' Z
  have hcardG := card_subgroup_eq_card_map_mul_card_inf_ker π Gbar
  have hcardH := card_subgroup_eq_card_map_mul_card_inf_ker π Hbar
  rw [hker] at hcardG hcardH
  have hHeq : Hbar = Gbar :=
    subgroup_eq_of_le_of_card_eq hHG (by rw [hcardH, hcardG, hmap_eq, hinf_eq])
  exact ⟨hHeq, hHeq ▸ hGnorm, r₀, hr₀_rs, hr₀_Z, by rw [hHeq, hr₀_ord]⟩

/-! ### Lifted Ambient-Subgroup Identities & Theorems -/

section Lifted

variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- Product-cardinality identity `|H ⊔ Z_lift| · |H ⊓ Z_lift| = |H| · |Z_lift|` when
`H ≤ A`, `Z_lift ≤ A`, and `Z_lift ⊴ A`. -/
theorem card_sup_mul_card_inf_eq {H Z_lift A : Subgroup Γ} (hHA : H ≤ A) (hZA : Z_lift ≤ A)
    (hZnorm : ∀ a ∈ A, ∀ z ∈ Z_lift, a * z * a⁻¹ ∈ Z_lift) :
    Nat.card (H ⊔ Z_lift : Subgroup Γ) * Nat.card (H ⊓ Z_lift : Subgroup Γ) =
      Nat.card H * Nat.card Z_lift := by
  let H' : Subgroup A := H.subgroupOf A
  let Z' : Subgroup A := Z_lift.subgroupOf A
  have hZ'n : Z'.Normal := ⟨fun z hz a => by
    rw [Subgroup.mem_subgroupOf] at hz ⊢; simpa using hZnorm a.1 a.2 z.1 hz⟩
  let q : A →* A ⧸ Z' := QuotientGroup.mk' Z'
  have hqker : q.ker = Z' := QuotientGroup.ker_mk' Z'
  have hmap_sup : (H' ⊔ Z').map q = H'.map q := by
    rw [Subgroup.map_sup]
    have hZbot : Z'.map q = ⊥ := eq_bot_iff.2 fun _ ⟨z, hz, h⟩ =>
      Subgroup.mem_bot.2 (h ▸ (QuotientGroup.eq_one_iff z).2 hz)
    rw [hZbot, sup_bot_eq]
  have h1 := card_subgroup_eq_card_map_mul_card_inf_ker q H'
  have h2 := card_subgroup_eq_card_map_mul_card_inf_ker q (H' ⊔ Z')
  rw [hqker] at h1 h2; rw [hmap_sup, inf_eq_right.2 le_sup_right] at h2
  have hcH : Nat.card H' = Nat.card H := card_subgroupOf_eq hHA
  have hcZ : Nat.card Z' = Nat.card Z_lift := card_subgroupOf_eq hZA
  have hcInf : Nat.card (H' ⊓ Z' : Subgroup A) = Nat.card (H ⊓ Z_lift : Subgroup Γ) :=
    card_subgroupOf_eq (inf_le_left.trans hHA)
  have hcSup : Nat.card (H' ⊔ Z' : Subgroup A) = Nat.card (H ⊔ Z_lift : Subgroup Γ) := by
    rw [← subgroupOf_sup_eq hHA hZA, card_subgroupOf_eq (sup_le hHA hZA)]
  rw [← hcSup, ← hcInf, ← hcH, ← hcZ, h1, h2]; ring

/-- `|⟨r, T⟩| = orderOf (r mod T) · |T|` for `T ⊴ A` and `r ∈ A`. -/
theorem card_zpowers_sup_eq_orderOf_mul_card {T A : Subgroup Γ} (hTA : T ≤ A)
    [hTn : (T.subgroupOf A).Normal] {r : Γ} (hrA : r ∈ A) :
    Nat.card (Subgroup.zpowers r ⊔ T : Subgroup Γ) =
      orderOf (QuotientGroup.mk' (T.subgroupOf A) ⟨r, hrA⟩) * Nat.card T := by
  let π := QuotientGroup.mk' (T.subgroupOf A)
  have hzrA : Subgroup.zpowers r ≤ A := Subgroup.zpowers_le.2 hrA
  let K' : Subgroup A := (Subgroup.zpowers r ⊔ T).subgroupOf A
  have hmap : K'.map π = Subgroup.zpowers (π ⟨r, hrA⟩) := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨⟨r, hrA⟩, Subgroup.mem_sup_left (Subgroup.mem_zpowers r), rfl⟩)
    rw [Subgroup.map_le_iff_le_comap]
    intro x hx
    have hsup : Subgroup.zpowers r ⊔ T ≤ (Subgroup.comap π (Subgroup.zpowers (π ⟨r, hrA⟩))).map A.subtype :=
      sup_le (Subgroup.zpowers_le.2 ⟨⟨r, hrA⟩, Subgroup.mem_zpowers _, rfl⟩) fun t ht =>
        ⟨⟨t, hTA ht⟩, by
          change π ⟨t, hTA ht⟩ ∈ Subgroup.zpowers (π ⟨r, hrA⟩)
          have h1 : π ⟨t, hTA ht⟩ = 1 :=
            (QuotientGroup.eq_one_iff (N := T.subgroupOf A) ⟨t, hTA ht⟩).2 ht
          rw [h1]; exact Subgroup.one_mem _, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hsup hx; rwa [← Subtype.ext hyx]
  have hker : π.ker = T.subgroupOf A := QuotientGroup.ker_mk' _
  have hinf : K' ⊓ π.ker = T.subgroupOf A := by rw [hker]; exact inf_eq_right.2 (Subgroup.subgroupOf_mono A le_sup_right)
  have hc := card_subgroup_eq_card_map_mul_card_inf_ker π K'
  rw [hmap, hinf, Nat.card_zpowers, card_subgroupOf_eq hTA, card_subgroupOf_eq (sup_le hzrA hTA)] at hc
  exact hc

/-- Equivalence between quotient Cert 2 (`orderOf (r₀ mod T) = |H̄ ⊓ Z|`) and the Schreier–Sims
order equation `|⟨r₀, T⟩| · |H ⊔ Z_lift| = |H| · |Z_lift|`. -/
theorem cert2_card_iff_orderOf {T Z_lift A H : Subgroup Γ}
    (hTZ : T ≤ Z_lift) (hZA : Z_lift ≤ A) (hTH : T ≤ H) (hHA : H ≤ A)
    [hTn : (T.subgroupOf A).Normal]
    (hZnorm : ∀ a ∈ A, ∀ z ∈ Z_lift, a * z * a⁻¹ ∈ Z_lift)
    {r₀ : Γ} (hr₀A : r₀ ∈ A) :
    orderOf (QuotientGroup.mk' (T.subgroupOf A) ⟨r₀, hr₀A⟩) =
      Nat.card (((H.subgroupOf A).map (QuotientGroup.mk' (T.subgroupOf A)) ⊓
        (Z_lift.subgroupOf A).map (QuotientGroup.mk' (T.subgroupOf A)) :
        Subgroup (A ⧸ T.subgroupOf A))) ↔
      Nat.card (Subgroup.zpowers r₀ ⊔ T : Subgroup Γ) * Nat.card (H ⊔ Z_lift : Subgroup Γ) =
        Nat.card H * Nat.card Z_lift := by
  let π := QuotientGroup.mk' (T.subgroupOf A)
  have hTA : T ≤ A := hTZ.trans hZA
  have hker : π.ker = T.subgroupOf A := QuotientGroup.ker_mk' _
  have hinf_map : ((H ⊓ Z_lift).subgroupOf A).map π = (H.subgroupOf A).map π ⊓ (Z_lift.subgroupOf A).map π :=
    map_inf_eq_of_ker_le π (H := H.subgroupOf A) (K := Z_lift.subgroupOf A)
      (by rw [hker]; exact Subgroup.subgroupOf_mono A hTH)
  have hc_inf : Nat.card (H ⊓ Z_lift : Subgroup Γ) =
      Nat.card (((H.subgroupOf A).map π ⊓ (Z_lift.subgroupOf A).map π : Subgroup _)) * Nat.card T := by
    have h1 := card_subgroup_eq_card_map_mul_card_inf_ker π ((H ⊓ Z_lift).subgroupOf A)
    rw [hinf_map, hker, card_subgroupOf_eq (inf_le_left.trans hHA),
      inf_eq_right.2 (Subgroup.subgroupOf_mono A (le_inf hTH hTZ)), card_subgroupOf_eq hTA] at h1
    exact h1
  rw [card_zpowers_sup_eq_orderOf_mul_card hTA hr₀A, ← card_sup_mul_card_inf_eq hHA hZA hZnorm, hc_inf]
  refine ⟨fun h => by rw [h]; ring, fun h => Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.card_pos (α := T)) (Nat.card_pos (α := (H ⊔ Z_lift : Subgroup Γ))))
    (by linarith)⟩

omit [Finite Γ] in
/-- Helper: commutators in `Z_lift` imply `(A / T) / (Z_lift / T)` is abelian. -/
theorem abQuot_of_commutator_mem {T Z_lift A : Subgroup Γ}
    [hTn : (T.subgroupOf A).Normal]
    (hZnorm : ∀ a ∈ A, ∀ z ∈ Z_lift, a * z * a⁻¹ ∈ Z_lift)
    (hAb : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z_lift) :
    let π := QuotientGroup.mk' (T.subgroupOf A)
    let Z : Subgroup (A ⧸ T.subgroupOf A) := (Z_lift.subgroupOf A).map π
    have : Z.Normal := Subgroup.Normal.map
      ⟨fun z hz a => by rw [Subgroup.mem_subgroupOf] at hz ⊢; simpa using hZnorm a.1 a.2 z.1 hz⟩
      π (QuotientGroup.mk'_surjective _)
    ∀ x y : (A ⧸ T.subgroupOf A) ⧸ Z, x * y = y * x := by
  dsimp only
  let π := QuotientGroup.mk' (T.subgroupOf A)
  let Z : Subgroup (A ⧸ T.subgroupOf A) := (Z_lift.subgroupOf A).map π
  have : (Z_lift.subgroupOf A).Normal :=
    ⟨fun z hz a => by rw [Subgroup.mem_subgroupOf] at hz ⊢; simpa using hZnorm a.1 a.2 z.1 hz⟩
  have : Z.Normal := Subgroup.Normal.map ‹_› π (QuotientGroup.mk'_surjective _)
  intro x y
  obtain ⟨x', rfl⟩ := QuotientGroup.mk'_surjective Z x
  obtain ⟨y', rfl⟩ := QuotientGroup.mk'_surjective Z y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (T.subgroupOf A) x'
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (T.subgroupOf A) y'
  change QuotientGroup.mk' Z (π a) * QuotientGroup.mk' Z (π b) =
    QuotientGroup.mk' Z (π b) * QuotientGroup.mk' Z (π a)
  rw [← (QuotientGroup.mk' Z).map_mul, ← (QuotientGroup.mk' Z).map_mul,
    QuotientGroup.mk'_apply (N := Z), QuotientGroup.mk'_apply (N := Z), QuotientGroup.eq]
  refine ⟨⟨(a.1 * b.1)⁻¹ * (b.1 * a.1),
    A.mul_mem (A.inv_mem (A.mul_mem a.2 b.2)) (A.mul_mem b.2 a.2)⟩, ?_, ?_⟩
  · show (a.1 * b.1)⁻¹ * (b.1 * a.1) ∈ Z_lift
    have hconj := hZnorm (a.1 * b.1)⁻¹ (A.inv_mem (A.mul_mem a.2 b.2)) _ (hAb b.1 b.2 a.1 a.2)
    have heq : (a.1 * b.1)⁻¹ * (b.1 * a.1 * b.1⁻¹ * a.1⁻¹) * (a.1 * b.1)⁻¹⁻¹ =
        (a.1 * b.1)⁻¹ * (b.1 * a.1) := by group
    rwa [heq] at hconj
  · show π ((a * b)⁻¹ * (b * a)) = (π a * π b)⁻¹ * (π b * π a)
    simp [map_mul, map_inv]

omit [Finite Γ] in
/-- Helper: an explicit generator modulo `T` implies `IsCyclic (Z_lift / T)`. -/
theorem isCyclic_quot_of_exists_gen {T Z_lift A : Subgroup Γ}
    (hTZ : T ≤ Z_lift) (hZA : Z_lift ≤ A) [hTn : (T.subgroupOf A).Normal]
    (hgen : ∃ z ∈ Z_lift, ∀ x ∈ Z_lift, ∃ k : ℤ, x * (z ^ k)⁻¹ ∈ T) :
    IsCyclic ((Z_lift.subgroupOf A).map (QuotientGroup.mk' (T.subgroupOf A))) := by
  let π := QuotientGroup.mk' (T.subgroupOf A)
  obtain ⟨z, hzZ, hzgen⟩ := hgen
  refine ⟨⟨⟨π ⟨z, hZA hzZ⟩, ⟨⟨z, hZA hzZ⟩, hzZ, rfl⟩⟩, fun ⟨y, hy⟩ => ?_⟩⟩
  obtain ⟨⟨x, hxA⟩, hxZ, rfl⟩ := hy
  obtain ⟨k, hk⟩ := hzgen x hxZ
  refine ⟨k, Subtype.ext ?_⟩
  change π ⟨z, hZA hzZ⟩ ^ k = π ⟨x, hxA⟩
  rw [← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  have hzkA : z ^ k ∈ A := A.zpow_mem (hZA hzZ) k
  have hconj := hTn.conj_mem ⟨x * (z ^ k)⁻¹, (hTZ.trans hZA) hk⟩ hk ⟨(z ^ k)⁻¹, A.inv_mem hzkA⟩
  rw [Subgroup.mem_subgroupOf] at hconj
  have hval : (z ^ k)⁻¹ * (x * (z ^ k)⁻¹) * (z ^ k)⁻¹⁻¹ = (z ^ k)⁻¹ * x := by group
  have hmem : (z ^ k)⁻¹ * (x * (z ^ k)⁻¹) * (z ^ k)⁻¹⁻¹ ∈ T := by simpa using hconj
  rw [hval] at hmem
  exact hmem

omit [Finite Γ] in
private lemma quot_eq_of_div {T A : Subgroup Γ}
    (hTnorm : ∀ a ∈ A, ∀ t ∈ T, a * t * a⁻¹ ∈ T) [hTn : (T.subgroupOf A).Normal]
    {x y : A} (hxy : x.1 * y.1⁻¹ ∈ T) :
    QuotientGroup.mk' (T.subgroupOf A) x = QuotientGroup.mk' (T.subgroupOf A) y := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have h1 := hTnorm x.1⁻¹ (A.inv_mem x.2) _ (T.inv_mem hxy)
  have e : x.1⁻¹ * (x.1 * y.1⁻¹)⁻¹ * x.1⁻¹⁻¹ = x.1⁻¹ * y.1 := by group
  rw [e] at h1; exact h1

omit [Finite Γ] in
private lemma map_sup_closure_eq {T A : Subgroup Γ} {rs : Set Γ}
    (hTA : T ≤ A) [hTn : (T.subgroupOf A).Normal] (hrsA : ∀ r ∈ rs, r ∈ A) :
    let π := QuotientGroup.mk' (T.subgroupOf A)
    let rsBar : Set (A ⧸ T.subgroupOf A) := {y | ∃ (r : Γ) (hr : r ∈ rs), π ⟨r, hrsA r hr⟩ = y}
    ((T ⊔ Subgroup.closure rs).subgroupOf A).map π = Subgroup.closure rsBar := by
  dsimp only
  let π := QuotientGroup.mk' (T.subgroupOf A)
  let rsBar : Set (A ⧸ T.subgroupOf A) := {y | ∃ (r : Γ) (hr : r ∈ rs), π ⟨r, hrsA r hr⟩ = y}
  refine le_antisymm ?_ ((Subgroup.closure_le _).2 fun _ ⟨r, hr, h⟩ =>
    ⟨⟨r, hrsA r hr⟩, Subgroup.mem_sup_right (Subgroup.subset_closure hr), h⟩)
  rintro _ ⟨⟨x, hxA⟩, hxH, rfl⟩
  have hsub : T ⊔ Subgroup.closure rs ≤ ((Subgroup.closure rsBar).comap π).map A.subtype :=
    sup_le (fun t ht => ⟨⟨t, hTA ht⟩, by
        change π ⟨t, hTA ht⟩ ∈ Subgroup.closure rsBar
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (N := T.subgroupOf A) ⟨t, hTA ht⟩).2 ht]
        exact Subgroup.one_mem _, rfl⟩)
      ((Subgroup.closure_le _).2 fun r hr => ⟨⟨r, hrsA r hr⟩, Subgroup.subset_closure ⟨r, hr, rfl⟩, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := hsub hxH
  have hxy : y = ⟨x, hxA⟩ := Subtype.ext hyx
  rwa [← hxy]

omit [Finite Γ] in
private lemma eq_of_map_quot_eq {T A G H : Subgroup Γ}
    [hTn : (T.subgroupOf A).Normal] (hTG : T ≤ G) (hGA : G ≤ A) (hTH : T ≤ H) (hHA : H ≤ A)
    (heq : (G.subgroupOf A).map (QuotientGroup.mk' (T.subgroupOf A)) =
      (H.subgroupOf A).map (QuotientGroup.mk' (T.subgroupOf A))) : G = H := by
  let π := QuotientGroup.mk' (T.subgroupOf A)
  have hmem : ∀ {U V : Subgroup Γ}, T ≤ V → U ≤ A →
      (U.subgroupOf A).map π ≤ (V.subgroupOf A).map π → U ≤ V := fun {U V} hTV hUA hle x hxU => by
    obtain ⟨⟨y, _⟩, hyV, hyx⟩ := hle ⟨⟨x, hUA hxU⟩, hxU, rfl⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf] at hyx
    rw [show x = y * (y⁻¹ * x) by group]; exact V.mul_mem hyV (hTV hyx)
  exact le_antisymm (hmem hTH hGA heq.le) (hmem hTG hHA heq.symm.le)

/-- **Lifted Unconditional Soundness (`cyclicNormal_lift_cheb_sound`)** on subgroups
`T ≤ Z_lift ≤ A` of finite `Γ`: Cert 1 (`H ⊴ A`) + Schreier–Sims Cert 2 forces `G = H`
unconditionally (without assuming `G ⊴ A` or `IsCyclic (Z_lift / T)`). -/
theorem cyclicNormal_lift_cheb_sound {T Z_lift A G H : Subgroup Γ} {rs : Set Γ}
    (hTZ : T ≤ Z_lift) (hZA : Z_lift ≤ A)
    (hTnorm : ∀ a ∈ A, ∀ t ∈ T, a * t * a⁻¹ ∈ T)
    (hZnorm : ∀ a ∈ A, ∀ z ∈ Z_lift, a * z * a⁻¹ ∈ Z_lift)
    (hAb : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z_lift)
    (hTG : T ≤ G) (hGA : G ≤ A) (hTH : T ≤ H) (hHA : H ≤ A)
    (hH_eq : H = T ⊔ Subgroup.closure rs)
    (hHnorm : ∀ a ∈ A, ∀ h ∈ H, a * h * a⁻¹ ∈ H)
    (hrsA : ∀ r ∈ rs, r ∈ A)
    (hG_to_rs : ∀ g ∈ G, ∃ a ∈ A, ∃ r ∈ rs, (a * g * a⁻¹) * r⁻¹ ∈ T)
    (hrs_to_G : ∀ r ∈ rs, ∃ a ∈ A, ∃ g ∈ G, a * r * a⁻¹ = g)
    (hCert2 : ∃ r₀ ∈ rs, r₀ ∈ Z_lift ∧
      Nat.card (Subgroup.zpowers r₀ ⊔ T : Subgroup Γ) * Nat.card (H ⊔ Z_lift : Subgroup Γ) =
        Nat.card H * Nat.card Z_lift) : G = H := by
  have hTA : T ≤ A := hTZ.trans hZA
  have hTn : (T.subgroupOf A).Normal := ⟨fun t ht a => by
    rw [Subgroup.mem_subgroupOf] at ht ⊢; simpa using hTnorm a.1 a.2 t.1 ht⟩
  let π := QuotientGroup.mk' (T.subgroupOf A)
  let Z : Subgroup (A ⧸ T.subgroupOf A) := (Z_lift.subgroupOf A).map π
  have hZ'n : (Z_lift.subgroupOf A).Normal := ⟨fun z hz a => by
    rw [Subgroup.mem_subgroupOf] at hz ⊢; simpa using hZnorm a.1 a.2 z.1 hz⟩
  have hZn : Z.Normal := Subgroup.Normal.map hZ'n π (QuotientGroup.mk'_surjective _)
  let Gbar := (G.subgroupOf A).map π
  let Hbar := (H.subgroupOf A).map π
  have hH'n : (H.subgroupOf A).Normal := ⟨fun h hh a => by
    rw [Subgroup.mem_subgroupOf] at hh ⊢; simpa using hHnorm a.1 a.2 h.1 hh⟩
  have hHbarN : Hbar.Normal := Subgroup.Normal.map hH'n π (QuotientGroup.mk'_surjective _)
  let rsBar : Set (A ⧸ T.subgroupOf A) := {y | ∃ (r : Γ) (hr : r ∈ rs), π ⟨r, hrsA r hr⟩ = y}
  have hbar_eq : Gbar = Hbar := cyclicNormal_abQuot_cheb_sound Z
    (abQuot_of_commutator_mem hZnorm hAb) Gbar Hbar rsBar
    (by dsimp only [Hbar]; rw [hH_eq]; exact map_sup_closure_eq hTA hrsA) hHbarN
    (fun _ ⟨⟨g, hgA⟩, hgG, hgq⟩ => by
      obtain ⟨a, haA, r, hr, hdiv⟩ := hG_to_rs g hgG
      refine ⟨π ⟨a, haA⟩, π ⟨r, hrsA r hr⟩, ⟨r, hr, rfl⟩, ?_⟩
      rw [← hgq, ← map_inv, ← map_mul, ← map_mul]
      exact quot_eq_of_div hTnorm (x := ⟨a * g * a⁻¹, A.mul_mem (A.mul_mem haA hgA) (A.inv_mem haA)⟩)
        (y := ⟨r, hrsA r hr⟩) hdiv)
    (fun _ ⟨r, hr, hrq⟩ => by
      obtain ⟨a, haA, g, hgG, hag⟩ := hrs_to_G r hr
      refine ⟨π ⟨a, haA⟩, π ⟨g, hGA hgG⟩, ⟨⟨g, hGA hgG⟩, hgG, rfl⟩, ?_⟩
      rw [← hrq, ← map_inv, ← map_mul, ← map_mul]; congr 1; exact Subtype.ext hag)
    (by obtain ⟨r₀, hr₀_rs, hr₀_Z, hr₀_eq⟩ := hCert2
        exact ⟨π ⟨r₀, hrsA r₀ hr₀_rs⟩, ⟨r₀, hr₀_rs, rfl⟩, ⟨⟨r₀, hrsA r₀ hr₀_rs⟩, hr₀_Z, rfl⟩,
          (cert2_card_iff_orderOf hTZ hZA hTH hHA hZnorm (hrsA r₀ hr₀_rs)).2 hr₀_eq⟩)
  exact eq_of_map_quot_eq hTG hGA hTH hHA hbar_eq

/-- **Lifted Completeness (`cyclicNormal_lift_cheb_complete`)** on subgroups `T ≤ Z_lift ≤ A`
of finite `Γ`: when `G ⊴ A` and `Z_lift / T` is cyclic, `H := T ⊔ Subgroup.closure rs` equals `G`,
is normalized by `A`, and satisfies the Schreier–Sims Cert 2 equation. -/
theorem cyclicNormal_lift_cheb_complete {T Z_lift A G : Subgroup Γ} {rs : Set Γ}
    (hTZ : T ≤ Z_lift) (hZA : Z_lift ≤ A)
    (hTnorm : ∀ a ∈ A, ∀ t ∈ T, a * t * a⁻¹ ∈ T)
    (hZnorm : ∀ a ∈ A, ∀ z ∈ Z_lift, a * z * a⁻¹ ∈ Z_lift)
    (hAb : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ Z_lift)
    [hTn : (T.subgroupOf A).Normal]
    [hZcyc : IsCyclic ((Z_lift.subgroupOf A).map (QuotientGroup.mk' (T.subgroupOf A)))]
    (hTG : T ≤ G) (hGA : G ≤ A)
    (hGnorm : ∀ a ∈ A, ∀ g ∈ G, a * g * a⁻¹ ∈ G)
    (hrsA : ∀ r ∈ rs, r ∈ A)
    (hG_to_rs : ∀ g ∈ G, ∃ a ∈ A, ∃ r ∈ rs, (a * g * a⁻¹) * r⁻¹ ∈ T)
    (hrs_to_G : ∀ r ∈ rs, ∃ a ∈ A, ∃ g ∈ G, a * r * a⁻¹ = g) :
    let H := T ⊔ Subgroup.closure rs
    H = G ∧ (∀ a ∈ A, ∀ h ∈ H, a * h * a⁻¹ ∈ H) ∧
      ∃ r₀ ∈ rs, r₀ ∈ Z_lift ∧
        Nat.card (Subgroup.zpowers r₀ ⊔ T : Subgroup Γ) * Nat.card (H ⊔ Z_lift : Subgroup Γ) =
          Nat.card H * Nat.card Z_lift := by
  dsimp only
  set H : Subgroup Γ := T ⊔ Subgroup.closure rs
  have hTA : T ≤ A := hTZ.trans hZA
  have hTH : T ≤ H := le_sup_left
  have hHA : H ≤ A := sup_le hTA ((Subgroup.closure_le A).2 hrsA)
  let π := QuotientGroup.mk' (T.subgroupOf A)
  let Z : Subgroup (A ⧸ T.subgroupOf A) := (Z_lift.subgroupOf A).map π
  have hZ'n : (Z_lift.subgroupOf A).Normal := ⟨fun z hz a => by
    rw [Subgroup.mem_subgroupOf] at hz ⊢; simpa using hZnorm a.1 a.2 z.1 hz⟩
  have hZn : Z.Normal := Subgroup.Normal.map hZ'n π (QuotientGroup.mk'_surjective _)
  let Gbar := (G.subgroupOf A).map π
  have hG'n : (G.subgroupOf A).Normal := ⟨fun g hg a => by
    rw [Subgroup.mem_subgroupOf] at hg ⊢; simpa using hGnorm a.1 a.2 g.1 hg⟩
  have hGbarN : Gbar.Normal := Subgroup.Normal.map hG'n π (QuotientGroup.mk'_surjective _)
  let rsBar : Set (A ⧸ T.subgroupOf A) := {y | ∃ (r : Γ) (hr : r ∈ rs), π ⟨r, hrsA r hr⟩ = y}
  obtain ⟨hHbar_eq, -, r₀bar, ⟨r₀, hr₀_rs, rfl⟩, hr₀_Zbar, hr₀_ord⟩ :=
    cyclicNormal_abQuot_cheb_complete Z (abQuot_of_commutator_mem hZnorm hAb) Gbar rsBar
      (fun _ ⟨⟨g, hgA⟩, hgG, hgq⟩ => by
        obtain ⟨a, haA, r, hr, hdiv⟩ := hG_to_rs g hgG
        refine ⟨π ⟨a, haA⟩, π ⟨r, hrsA r hr⟩, ⟨r, hr, rfl⟩, ?_⟩
        rw [← hgq, ← map_inv, ← map_mul, ← map_mul]
        exact quot_eq_of_div hTnorm (x := ⟨a * g * a⁻¹, A.mul_mem (A.mul_mem haA hgA) (A.inv_mem haA)⟩)
          (y := ⟨r, hrsA r hr⟩) hdiv)
      (fun _ ⟨r, hr, hrq⟩ => by
        obtain ⟨a, haA, g, hgG, hag⟩ := hrs_to_G r hr
        refine ⟨π ⟨a, haA⟩, π ⟨g, hGA hgG⟩, ⟨⟨g, hGA hgG⟩, hgG, rfl⟩, ?_⟩
        rw [← hrq, ← map_inv, ← map_mul, ← map_mul]; congr 1; exact Subtype.ext hag)
  have hHbar : (H.subgroupOf A).map π = Subgroup.closure rsBar := map_sup_closure_eq hTA hrsA
  have hHeq : H = G := eq_of_map_quot_eq hTH hHA hTG hGA (hHbar.trans hHbar_eq)
  have hr₀_Z : r₀ ∈ Z_lift := by
    obtain ⟨⟨z, _⟩, hzZ, hzr⟩ := hr₀_Zbar
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf] at hzr
    rw [show r₀ = z * (z⁻¹ * r₀) by group]; exact Z_lift.mul_mem hzZ (hTZ hzr)
  refine ⟨hHeq, hHeq ▸ hGnorm, r₀, hr₀_rs, hr₀_Z, ?_⟩
  exact (cert2_card_iff_orderOf hTZ hZA hTH hHA hZnorm (hrsA r₀ hr₀_rs)).1 (by rw [hHbar]; exact hr₀_ord)

end Lifted

end PureGroupTheory

/-! ## Section 2: Computable `GProg` Engine -/

section ComputableEngine

/-- Residue-root search up to extension degree `κMax`.
When `κMax = f.natDegree ^ 2`, this is definitionally `NumberTheoryProg.resRoots f p`.

Uncharged local steps: those of `resStep` (at most `κMax` pairs of `finiteField`/`ffRoots`). -/
def resRootsBound (f : ℤ[X]) (p κMax : ℕ) : GProg (Option (ℤ[X] × List ℤ[X])) :=
  (List.range κMax).foldlM (NumberTheoryProg.resStep f p) none

/-- Compute a table-normalized Frobenius reading `F_p = ι_p φ_p ι_p⁻¹` at prime `p` via
residue coordinatizer `coord`.

Uncharged local steps: those of `resRootsBound`, `coord`, `frobPerm`, and `normPerm`. -/
def certReadingP (f : ℤ[X]) (κMax : ℕ)
    (coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree))))
    (p : ℕ) : GProg (Option (Perm (Fin f.natDegree))) := do
  let res ← resRootsBound f p κMax
  match res with
  | none => pure none
  | some (m, R) => do
    let ιo ← coord p m R
    match ιo with
    | none => pure none
    | some ι => pure (some (normPerm (ι * NumberTheoryProg.frobPerm p m R * ι⁻¹)))

/-- Computable Cert 2 loop: checks whether some `r₀ ∈ cands` satisfies `r₀ ∈ Z_lift` (via `chainZ`)
and `|⟨r₀, T⟩| · |H ⊔ Z_lift| = |H| · |Z_lift|`.

Uncharged local steps: those of `memChainP` and `groupOrderP`, plus one integer multiplication
and equality check per candidate. -/
def cert2LoopP (n : ℕ) (tGens : List (Perm (Fin n))) (chainZ : StabChain n)
    (ordH ordZ ordHZ : ℕ) (cands : List (Perm (Fin n))) : GProg Bool :=
  cands.foldlM (fun (acc : Bool) r₀ =>
    if acc = true then pure true
    else do
      let inZ ← memChainP chainZ r₀
      if !inZ then pure false
      else do
        let ordR ← groupOrderP n (r₀ :: tGens)
        pure (decide (ordR * ordHZ = ordH * ordZ))) false

/-- **Certified Normal-Quotient Chebotarev Engine (`cyclicNormalChebCertP`)**:
scans primes `p ≤ B`, collects Frobenius readings via `coord`, forms `H = ⟨tGens, rs⟩` reduced by
Sims' filter, checks `H ≤ A`, Cert 1 (`H ⊴ A` via `PolyTools.isNormalGenP`), and Cert 2
(`∃ r₀ ∈ 1 :: rs, r₀ ∈ Z_lift ∧ |⟨r₀, T⟩| · |H ⊔ Z_lift| = |H| · |Z_lift|` via `cert2LoopP`),
and returns `ι₀⁻¹ H ι₀` iff all certificates pass.

Uncharged local steps: `scanPrimes f B` (`B + 1` primality/separability checks, charged by
`stepsLinP (B + 1)`), `List.filterMap id` (`O(B)`), and those of `certReadingP`, `simsReduceP`,
`isSubgroupGenP`, `isNormalGenP`, `groupOrderP`, `stabChainP`, `cert2LoopP`, `conjGensP`. -/
def cyclicNormalChebCertP (f : ℤ[X]) (B κMax : ℕ)
    (ι₀ : Perm (Fin f.natDegree))
    (tGens zGens aGens : List (Perm (Fin f.natDegree)))
    (coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  stepsLinP (B + 1)
  let rds ← (NumberTheoryProg.scanPrimes f B).mapM (certReadingP f κMax coord)
  let rs := rds.filterMap id
  let hGens ← simsReduceP (tGens ++ rs)
  let okSub ← isSubgroupGenP f.natDegree hGens aGens
  if !okSub then pure none
  else
    let okNorm ← isNormalGenP f.natDegree hGens aGens
    if !okNorm then pure none
    else
      let ordH ← groupOrderP f.natDegree hGens
      let ordZ ← groupOrderP f.natDegree zGens
      let ordHZ ← groupOrderP f.natDegree (hGens ++ zGens)
      let chainZ ← stabChainP f.natDegree zGens
      let okCert2 ← cert2LoopP f.natDegree tGens chainZ ordH ordZ ordHZ
        ((1 : Perm (Fin f.natDegree)) :: rs)
      if !okCert2 then pure none
      else
        let outGens ← conjGensP f.natDegree ι₀⁻¹ hGens
        pure (some outGens)

/-- Standard polynomial scan bound `c · (inSize f a + 2)^c` for `IsASBranchAlg` cutoffs. -/
def chebCertBound (c : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) : ℕ :=
  c * (inSize f a + 2) ^ c

#assert_computable resRootsBound certReadingP cert2LoopP cyclicNormalChebCertP chebCertBound

end ComputableEngine

/-! ## Section 3: Reading, Loop, and Subgroup Specifications -/

section ReadingSpecs

variable {O : GOracle}

theorem genGroup_append {n : ℕ} (l₁ l₂ : List (Perm (Fin n))) :
    genGroup (l₁ ++ l₂) = genGroup l₁ ⊔ genGroup l₂ := by
  unfold genGroup; rw [← Subgroup.closure_union]; congr 1; ext x; simp

theorem genGroup_cons {n : ℕ} (g : Perm (Fin n)) (l : List (Perm (Fin n))) :
    genGroup (g :: l) = Subgroup.zpowers g ⊔ genGroup l := by
  unfold genGroup; rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union]; congr 1; ext x; simp

theorem map_permCongrHom_eq_conjSub {n : ℕ} (t : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) :
    H.map (Equiv.permCongrHom t).toMonoidHom = conjSub t H := by
  ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
    permCongr_eq_conj, conjSub, MulAut.conj_apply]

/-- Generalized `resRoots_ok` for `resRootsBound f p κMax`. -/
theorem resRootsBound_ok (hO : Level0Spec O) {f : ℤ[X]} (hf : f.Monic) {p κMax : ℕ}
    [hp : Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
    (h : (resRootsBound f p κMax).run O = some (m, R)) : ResRootsOK f p m R := by
  obtain ⟨κ, -, hr, hlen⟩ := (foldl_resStep_none (O := O) f p _).1 _ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
  obtain ⟨hm, hirr, -⟩ := hO.shoup p (κ + 1) hp.out (by omega)
  have : Fact (Irreducible (mP p (ansField O p (κ + 1)))) := ⟨hirr⟩
  obtain ⟨hnd, hiff⟩ := hO.berlekamp p (ansField O p (κ + 1)) f hm hirr (hf.map _).ne_zero
  refine ⟨hm, hirr, hlen, hnd, fun r hr => ?_⟩
  have := (hiff _).1 (List.mem_map.2 ⟨r, hr, rfl⟩)
  rwa [fP_map_eq f p (AdjoinRoot (mP p (ansField O p (κ + 1))))] at this

/-- Generalized `resRoots_ne_none` for `resRootsBound f p κMax`. -/
theorem resRootsBound_ne_none (hO : Level0Spec O) {f : ℤ[X]} (hf : f.Monic) {p κMax : ℕ}
    [hp : Fact p.Prime] (hd : ¬ (p : ℤ) ∣ f.discr) {κ : ℕ} (hκ1 : 1 ≤ κ) (hκn : κ ≤ κMax)
    (hsplit : ∀ m : ℤ[X], (mP p m).Monic → Irreducible (mP p m) → (mP p m).natDegree = κ →
      Splits ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m))))) :
    (resRootsBound f p κMax).run O ≠ none := by
  classical
  refine (foldl_resStep_none (O := O) f p _).2 ⟨κ - 1, List.mem_range.2 (by omega), ?_⟩
  rw [show κ - 1 + 1 = κ by omega]
  set m := ansField O p κ
  obtain ⟨hm, hirr, hdeg⟩ := hO.shoup p κ hp.out hκ1
  have : Fact (Irreducible (mP p m)) := ⟨hirr⟩
  obtain ⟨hnd, hiff⟩ := hO.berlekamp p m f hm hirr (hf.map _).ne_zero
  have hs := hsplit m hm hirr hdeg
  have hsepP : (fP f p).Separable := separable_map_of_discr hf _ (by
    rwa [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])
  have hsepg := hsepP.map (f := algebraMap (ZMod p) (AdjoinRoot (mP p m)))
  have hg0 : (fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m))) ≠ 0 :=
    ((hf.map _).map _).ne_zero
  have hcard : ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))).roots.toFinset.card =
      f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsepg), splits_iff_card_roots.1 hs,
      (hf.map (Int.castRingHom (ZMod p))).natDegree_map, hf.natDegree_map]
  have key : ((ansFFRoots O p m f).map fun r =>
      AdjoinRoot.mk (mP p m) (r.map (Int.castRingHom (ZMod p)))).toFinset =
      ((fP f p).map (algebraMap (ZMod p) (AdjoinRoot (mP p m)))).roots.toFinset := by
    ext z; rw [List.mem_toFinset, Multiset.mem_toFinset, mem_roots hg0]
    have := hiff z; rwa [fP_map_eq f p (AdjoinRoot (mP p m))] at this
  have h1 := List.toFinset_card_of_nodup hnd
  rw [key, hcard, List.length_map] at h1; exact h1.symm

/-- Decomposition of a successful `certReadingP` run. -/
theorem certReadingP_some {f : ℤ[X]} {κMax : ℕ}
    {coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))}
    {p : ℕ} {F : Perm (Fin f.natDegree)}
    (h : (certReadingP f κMax coord p).run O = some F) :
    ∃ m R ι, (resRootsBound f p κMax).run O = some (m, R) ∧
      (coord p m R).run O = some ι ∧
      F = ι * NumberTheoryProg.frobPerm p m R * ι⁻¹ := by
  simp only [certReadingP, Prog.run_bind] at h
  rcases hres : (resRootsBound f p κMax).run O with _ | ⟨m, R⟩
  · rw [hres] at h; simp at h
  · rw [hres] at h; simp only [Prog.run_bind] at h
    rcases hco : (coord p m R).run O with _ | ι
    · rw [hco] at h; simp at h
    · rw [hco] at h; simp only [Prog.run_pure', Option.some.injEq, normPerm_eq] at h
      exact ⟨m, R, ι, rfl, hco, h.symm⟩

/-- Per-prime existence of a reading when `coord` succeeds at `p` and element orders in `A`
are `≤ κMax`. -/
theorem certReadingP_isSome (hO : Level0Spec O) {f : ℤ[X]} (hf : f.Monic) {κMax : ℕ}
    {ℓ : Labelling f} {A : Subgroup (Perm (Fin f.natDegree))} {ι₀ : Perm (Fin f.natDegree)}
    {coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))}
    (hord : ∀ x ∈ A, orderOf x ≤ κMax) (hGA : conjSub ι₀ (GalLab f ℓ) ≤ A)
    {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ f.discr)
    (hco : ∀ m R, ResRootsOK f p m R → ∃ ιp, (coord p m R).run O = some ιp) :
    ∃ F, (certReadingP f κMax coord p).run O = some F := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨π, hπG, 𝔓, h𝔓, hp𝔓, hcong⟩ := exists_frobLab hf ℓ hd
  have := h𝔓
  have := isMaximal_quot hf 𝔓 hp𝔓
  have : CharP (rootRing f ⧸ 𝔓) p := charP_quot 𝔓 hp𝔓
  let : Algebra (ZMod p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  obtain ⟨κ, hκ1, hκo, hsplit⟩ := exists_split hf ℓ hd 𝔓 hp𝔓 hcong
  have hπo : orderOf π ≤ κMax := by
    have := hord _ (hGA (conj_mem_conjSub hπG)); rwa [orderOf_conj_eq] at this
  obtain ⟨⟨m, R⟩, hres⟩ := Option.ne_none_iff_exists'.1
    (resRootsBound_ne_none hO hf hd hκ1 (hκo.trans hπo) hsplit)
  obtain ⟨ι, hι⟩ := hco m R (resRootsBound_ok hO hf hres)
  exact ⟨normPerm (ι * NumberTheoryProg.frobPerm p m R * ι⁻¹), by
    simp only [certReadingP, Prog.run_bind, hres, hι, Prog.run_pure']⟩

/-- Per-prime Frobenius conjugacy (D.22): any reading returned by `certReadingP` at `p ∤ disc f`
is an `A`-conjugate of `ι₀ π ι₀⁻¹` for every Frobenius `π` at `p`. -/
theorem certReadingP_frob (hO : Level0Spec O) {f : ℤ[X]} (hf : f.Monic) {κMax : ℕ}
    {ℓ : Labelling f} {A : Subgroup (Perm (Fin f.natDegree))} {ι₀ : Perm (Fin f.natDegree)}
    {coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))}
    {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ f.discr)
    (hco : ∀ m R, ResRootsOK f p m R → ∀ ιp, (coord p m R).run O = some ιp →
      ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
        ResidueCompatible ℓ' φ (fun i =>
          AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
        ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ A)
    {F : Perm (Fin f.natDegree)} (hr : (certReadingP f κMax coord p).run O = some F)
    {π : Perm (Fin f.natDegree)} (hπ : π ∈ GalLab f ℓ) (hfr : IsFrobLab ℓ p π) :
    ∃ c ∈ A, F = c * (ι₀ * π * ι₀⁻¹) * c⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, R, ι, hres, hι, hF⟩ := certReadingP_some hr
  have hR := resRootsBound_ok hO hf hres
  obtain ⟨σ, 𝔓, h𝔓, hp𝔓, hσπ, hcong⟩ := frob_of_frobLab ℓ hπ hfr
  have := h𝔓
  have := isMaximal_quot hf 𝔓 hp𝔓
  have : CharP (rootRing f ⧸ 𝔓) p := charP_quot 𝔓 hp𝔓
  let : Algebra (ZMod p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  obtain ⟨φ, ℓ', hφ𝔓, hcomp⟩ := exists_compat hf ℓ hd 𝔓 hp𝔓 hR
  have hfp := frobPerm_eq_galLab hR φ ℓ' hcomp σ fun α => hφ𝔓 _ (hcong α)
  refine ⟨ι * relab ℓ ℓ' * ι₀⁻¹, hco m R hR ι hι φ ℓ' hcomp, ?_⟩
  rw [hF, hfp, galLabEquiv_relab ℓ ℓ' σ, hσπ]; group

/-- Exact specification of `cert2LoopP`. -/
theorem cert2LoopP_spec (O : GOracle) (n : ℕ) (tGens : List (Perm (Fin n))) (chainZ : StabChain n)
    (ordH ordZ ordHZ : ℕ) (cands : List (Perm (Fin n))) :
    (cert2LoopP n tGens chainZ ordH ordZ ordHZ cands).run O = true ↔
      ∃ r₀ ∈ cands, memChain chainZ r₀ = true ∧
        Nat.card (genGroup (r₀ :: tGens)) * ordHZ = ordH * ordZ := by
  unfold cert2LoopP
  have key : ∀ (l : List (Perm (Fin n))) (acc : Bool),
      (l.foldlM (fun (acc : Bool) r₀ =>
        if acc = true then pure true
        else do
          let inZ ← memChainP chainZ r₀
          if !inZ then pure false
          else do
            let ordR ← groupOrderP n (r₀ :: tGens)
            pure (decide (ordR * ordHZ = ordH * ordZ))) acc).run O = true ↔
        acc = true ∨ ∃ r₀ ∈ l, memChain chainZ r₀ = true ∧
          Nat.card (genGroup (r₀ :: tGens)) * ordHZ = ordH * ordZ := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons r₀ l ih =>
      intro acc
      rw [List.foldlM_cons, Prog.run_bind, ih]
      cases acc
      · simp only [Bool.false_eq_true, ↓reduceIte, Prog.run_bind, run_memChainP, false_or, List.mem_cons]
        cases hmem : memChain chainZ r₀
        · simp only [Bool.not_false, ↓reduceIte, Prog.run_pure', Bool.false_eq_true, false_or]
          exact ⟨fun ⟨r, hr, h1, h2⟩ => ⟨r, Or.inr hr, h1, h2⟩,
            fun ⟨r, hr, h1, h2⟩ => hr.elim (fun h => absurd (h ▸ h1) (by rw [hmem]; decide)) (fun h => ⟨r, h, h1, h2⟩)⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind,
            run_groupOrderP, Prog.run_pure', decide_eq_true_eq]
          exact ⟨fun h => h.elim (fun heq => ⟨r₀, Or.inl rfl, hmem, heq⟩) (fun ⟨r, hr, h1, h2⟩ => ⟨r, Or.inr hr, h1, h2⟩),
            fun ⟨r, hr, h1, h2⟩ => hr.elim (fun h => Or.inl (h ▸ h2)) (fun h => Or.inr ⟨r, h, h1, h2⟩)⟩
      · simp
  simpa using key cands false

end ReadingSpecs

/-! ## Section 4: QRH Chebotarev Bridge (`chebScanQuotAvoid`) -/

section ChebQRHBridge

/-- Chebotarev hitting predicate on primes `p ≤ B` avoiding a finite bad-prime set `S`:
whenever `conjSub ι₀ (GalLab f ℓ)` properly contains `T_sub`, every `x ∈ GalLab f ℓ` is congruent
modulo `T_sub` (in coordinates `ι₀`) to a conjugate of a Frobenius at some good prime `p ≤ B`,
`p ∉ S`, `p ∤ disc f`. -/
def ChebHitsAt (f : ℤ[X]) (ℓ : Labelling f)
    (T_sub : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree))
    (S : Finset ℕ) (B : ℕ) : Prop :=
  ¬ conjSub ι₀ (GalLab f ℓ) ≤ T_sub →
    ∀ x ∈ GalLab f ℓ, ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ∉ S ∧ ¬ (p : ℤ) ∣ f.discr ∧
      ∃ π ∈ GalLab f ℓ, IsFrobLab ℓ p π ∧
        ∃ h ∈ GalLab f ℓ, ι₀ * (x * (h * π * h⁻¹)⁻¹) * ι₀⁻¹ ∈ T_sub

/-- **QRH Chebotarev bridge (`exists_chebHitsAt_of_qrh`)**:
under `QRH δ` (`0 < δ ≤ 1/2`) and `AnalyticLiterature`, there is `K : ℕ` such that
`ChebHitsAt f ℓ T_sub ι₀ S B` holds whenever a nonzero bad integer `D` (divisible by
`f.discr.natAbs` and all primes in `S`) and parameter `T_param` satisfy
`T_sub.relIndex A + deg f + polySize f + 2 ≤ T_param`, `log D ≤ T_param^2`, and
`K * T_param ^ K ≤ B`. -/
theorem exists_chebHitsAt_of_qrh {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (ℓ : Labelling f), f.Monic → f.discr ≠ 0 →
      ∀ (T_sub A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
        T_sub ≤ conjSub ι₀ (GalLab f ℓ) → conjSub ι₀ (GalLab f ℓ) ≤ A →
        (∀ a ∈ A, ∀ t ∈ T_sub, a * t * a⁻¹ ∈ T_sub) →
        ∀ (S : Finset ℕ) (D T_param B : ℕ),
          D ≠ 0 → f.discr.natAbs ∣ D → (∀ p ∈ S, p.Prime → (p : ℤ) ∣ (D : ℤ)) →
          T_sub.relIndex A + f.natDegree + polySize f + 2 ≤ T_param →
          Real.log (D : ℝ) ≤ (T_param : ℝ) ^ 2 →
          K * T_param ^ K ≤ B →
          ChebHitsAt f ℓ T_sub ι₀ S B := by
  classical
  obtain ⟨K₁, hK₁⟩ := chebScanQuotAvoid hδ hδ2 hQRH hlit
  set K : ℕ := K₁ + ⌈(K₁ : ℝ) / δ⌉₊ with hKdef
  refine ⟨K, fun f ℓ hf hd T_sub A ι₀ _ hGA hTnorm S D T_param B hD hdvd hSD hT hlogD hB => ?_⟩
  intro hnotle x hx
  set L := (fQ f).SplittingField
  have hsep : (fQ f).Separable :=
    separable_map_of_discr hf _ (by rw [eq_intCast, Int.cast_ne_zero]; exact hd)
  have : NumberField L := ⟨⟩
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  obtain ⟨χ, hχ, hrange⟩ : ∃ χ : (L ≃ₐ[ℚ] L) →* Perm (Fin f.natDegree),
      (∀ σ, χ σ = ι₀ * (galLabEquiv ℓ σ : Perm (Fin f.natDegree)) * ι₀⁻¹) ∧
      χ.range = conjSub ι₀ (GalLab f ℓ) := ⟨chiHom ℓ ι₀, chiHom_apply ℓ ι₀, range_chiHom ℓ ι₀⟩
  have hχA : ∀ σ, χ σ ∈ A := fun σ => hGA (hrange ▸ ⟨σ, rfl⟩)
  set N : Subgroup (L ≃ₐ[ℚ] L) := T_sub.comap χ with hNdef
  have hNn : N.Normal := ⟨fun s hs g => by
    show χ (g * s * g⁻¹) ∈ T_sub; rw [map_mul, map_mul, map_inv]; exact hTnorm _ (hχA g) _ hs⟩
  have hNtop : N ≠ ⊤ := fun htop => hnotle (by
    rw [← hrange]; rintro _ ⟨σ, rfl⟩; exact (htop ▸ Subgroup.mem_top σ : σ ∈ N))
  have hidxN : N.index ≤ T_sub.relIndex A := by
    rw [hNdef, Subgroup.index_comap, hrange]
    exact Subgroup.relIndex_le_of_le_right hGA Subgroup.index_ne_zero_of_finite
  have hidx1 : 1 < N.index := by
    have h0 : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : N.index ≠ 1 := fun h => hNtop (Subgroup.index_eq_one.1 h)
    omega
  have hfin : Module.finrank ℚ (fixedField N) = N.index := by
    have e3 := Module.finrank_mul_finrank ℚ (fixedField N) L
    rw [IntermediateField.finrank_fixedField_eq_card N, ← IsGalois.card_aut_eq_finrank ℚ L,
      ← N.card_mul_index] at e3
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (by rw [mul_comm]; exact e3)
  have hcard : Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) ≤ T_sub.relIndex A := by
    rw [IsGalois.card_aut_eq_finrank, hfin]; exact hidxN
  have hΔ : 3 ≤ absDisc (fixedField N) := by
    have h2 := NumberField.abs_discr_gt_two (K := fixedField N) (by rw [hfin]; exact hidx1)
    have : 3 ≤ (NumberField.discr (fixedField N)).natAbs := by rw [← Int.natCast_natAbs] at h2; omega
    rw [absDisc, ← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast this
  have hTm : Nat.card (fixedField N ≃ₐ[ℚ] fixedField N) + f.natDegree + polySize f + 2 ≤ T_param :=
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hcard _) _) _).trans hT
  obtain ⟨g, hg⟩ := (galLabEquiv ℓ).surjective ⟨x, hx⟩
  have hxg : (galLabEquiv ℓ g : Perm (Fin f.natDegree)) = x := by rw [hg]
  obtain ⟨p, hp, hpD, hpx, h, σ, hN, hfrob⟩ :=
    hK₁ f hf hd ℓ N hΔ D T_param hD hdvd hTm hlogD g
  have hp_le : p ≤ B := by
    have hKδ : (K₁ : ℝ) / δ ≤ (K : ℝ) := by
      have h1 := Nat.le_ceil ((K₁ : ℝ) / δ)
      have h2 : (⌈(K₁ : ℝ) / δ⌉₊ : ℝ) ≤ (K : ℝ) := by
        rw [hKdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K₁]
      linarith
    exact (nat_bound_of_real (by omega) hpx (by omega) hKδ).trans hB
  refine ⟨p, hp, hp_le, fun hm => hpD (hSD p hm hp),
    fun hd' => hpD (Int.natCast_dvd_natCast.2 (Nat.dvd_trans (Int.ofNat_dvd_left.1 hd') hdvd)),
    _, (galLabEquiv ℓ σ).2, hfrob,
    (galLabEquiv ℓ h : Perm (Fin f.natDegree))⁻¹, (GalLab f ℓ).inv_mem (galLabEquiv ℓ h).2, ?_⟩
  obtain ⟨h', rfl⟩ : ∃ h' : L ≃ₐ[ℚ] L, h' = h := ⟨h, rfl⟩
  obtain ⟨g', rfl⟩ : ∃ g' : L ≃ₐ[ℚ] L, g' = g := ⟨g, rfl⟩
  have hu : χ (σ * (h' * g' * h'⁻¹)⁻¹) ∈ T_sub := hN
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, hχ, hχ, hχ, hxg] at hu
  have hc : ι₀ * (galLabEquiv ℓ h' : Perm (Fin f.natDegree))⁻¹ * ι₀⁻¹ ∈ A := by
    have := hχA h'⁻¹
    have e : galLabEquiv ℓ (h'⁻¹ : L ≃ₐ[ℚ] L) = (galLabEquiv ℓ h')⁻¹ := map_inv (galLabEquiv ℓ) h'
    rw [hχ, e] at this
    simpa using this
  have hres := T_sub.inv_mem (hTnorm _ hc _ hu)
  convert hres using 1; group

/-- Polynomial cutoff wrapper for `IsASBranchAlg`: given `T_param ≤ C_poly * (inSize f a + 2)^C_poly`,
produces a single `c : ℕ` such that `ChebHitsAt f ℓ T_sub ι₀ S (chebCertBound c f a)`. -/
theorem exists_chebCert_cutoff {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) (C_poly : ℕ) :
    ∃ c : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f), f.Monic → f.discr ≠ 0 →
      ∀ (T_sub A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
        T_sub ≤ conjSub ι₀ (GalLab f ℓ) → conjSub ι₀ (GalLab f ℓ) ≤ A →
        (∀ a' ∈ A, ∀ t ∈ T_sub, a' * t * a'⁻¹ ∈ T_sub) →
        ∀ (S : Finset ℕ) (D T_param : ℕ),
          D ≠ 0 → f.discr.natAbs ∣ D → (∀ p ∈ S, p.Prime → (p : ℤ) ∣ (D : ℤ)) →
          T_sub.relIndex A + f.natDegree + polySize f + 2 ≤ T_param →
          Real.log (D : ℝ) ≤ (T_param : ℝ) ^ 2 →
          T_param ≤ C_poly * (inSize f a + 2) ^ C_poly →
          ChebHitsAt f ℓ T_sub ι₀ S (chebCertBound c f a) := by
  obtain ⟨K, hK⟩ := exists_chebHitsAt_of_qrh hδ hδ2 hQRH hlit
  refine ⟨K * C_poly ^ K + K * C_poly + 1,
    fun f a ℓ hf hd T_sub A ι₀ hTG hGA hTnorm S D T_param hD hdvd hSD hT hlogD hTp =>
      hK f ℓ hf hd T_sub A ι₀ hTG hGA hTnorm S D T_param _ hD hdvd hSD hT hlogD ?_⟩
  unfold chebCertBound
  set X := inSize f a + 2
  calc K * T_param ^ K
      ≤ K * (C_poly * X ^ C_poly) ^ K := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hTp K)
    _ = K * C_poly ^ K * X ^ (K * C_poly) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (K * C_poly ^ K + K * C_poly + 1) * X ^ (K * C_poly ^ K + K * C_poly + 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- Convenience `log |disc f|` bound when no extra bad primes beyond `disc f` are avoided. -/
theorem log_discr_le_sq_of_bound {f : ℤ[X]} (hf : f.Monic) {T_param : ℕ}
    (hT : 3 * (f.natDegree + polySize f + 2) ≤ T_param) :
    Real.log (f.discr.natAbs : ℝ) ≤ (T_param : ℝ) ^ 2 := by
  have h1 := log_discr_le_six_sq hf (T := (f.natDegree : ℝ) + polySize f + 2) le_rfl
  have hT' : (3 : ℝ) * ((f.natDegree : ℝ) + polySize f + 2) ≤ (T_param : ℝ) := by exact_mod_cast hT
  have hpos : (0 : ℝ) ≤ (f.natDegree : ℝ) + polySize f + 2 := by positivity
  nlinarith

end ChebQRHBridge

/-! ## Section 5: Main Theorems (Soundness, Completeness, and Cost) -/

section MainTheorems

variable {O : GOracle}

private theorem chebCert_readings_facts (hO : Level0Spec O)
    {f : ℤ[X]} (hf : f.Monic) (hpos : 0 < f.natDegree) {B κMax : ℕ}
    {ℓ : Labelling f} {ι₀ : Perm (Fin f.natDegree)}
    {tGens aGens : List (Perm (Fin f.natDegree))}
    {coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))}
    {S : Finset ℕ}
    (hTnorm : ∀ a ∈ genGroup aGens, ∀ t ∈ genGroup tGens, a * t * a⁻¹ ∈ genGroup tGens)
    (hGA : conjSub ι₀ (GalLab f ℓ) ≤ genGroup aGens)
    (hord : ∀ x ∈ genGroup aGens, orderOf x ≤ κMax)
    (hco_sound : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∀ ιp, (coord p m R).run O = some ιp →
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ genGroup aGens)
    (hco_good : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R → ∃ ιp, (coord p m R).run O = some ιp)
    (hHits : ChebHitsAt f ℓ (genGroup tGens) ι₀ S B) :
    let rs := (((NumberTheoryProg.scanPrimes f B).map
        (fun p => (certReadingP f κMax coord p).run O)).filterMap id)
    let cands : Set (Perm (Fin f.natDegree)) := {r | r ∈ (1 : Perm (Fin f.natDegree)) :: rs}
    (∀ r ∈ cands, r ∈ genGroup aGens) ∧
    (genGroup (tGens ++ rs) = genGroup tGens ⊔ Subgroup.closure cands) ∧
    (∀ g ∈ conjSub ι₀ (GalLab f ℓ),
      ∃ a ∈ genGroup aGens, ∃ r ∈ cands, (a * g * a⁻¹) * r⁻¹ ∈ genGroup tGens) ∧
    (∀ r ∈ cands, ∃ a ∈ genGroup aGens, ∃ g ∈ conjSub ι₀ (GalLab f ℓ), a * r * a⁻¹ = g) := by
  dsimp only
  set T := genGroup tGens
  set A := genGroup aGens
  set G := conjSub ι₀ (GalLab f ℓ)
  set rs := (((NumberTheoryProg.scanPrimes f B).map
      (fun p => (certReadingP f κMax coord p).run O)).filterMap id)
  set cands : Set (Perm (Fin f.natDegree)) := {r | r ∈ (1 : Perm (Fin f.natDegree)) :: rs}
  have hmem_rs : ∀ r, r ∈ rs ↔
      ∃ p ∈ NumberTheoryProg.scanPrimes f B, (certReadingP f κMax coord p).run O = some r := fun r =>
    ⟨fun h => by obtain ⟨o, ho, hor⟩ := List.mem_filterMap.1 h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho; exact ⟨p, hp, hor⟩,
     fun ⟨p, hp, hr⟩ => List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, hr⟩⟩
  have hrs_to_G : ∀ r ∈ cands, ∃ a ∈ A, ∃ g ∈ G, a * r * a⁻¹ = g := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr_rs
    · exact ⟨1, A.one_mem, 1, G.one_mem, by group⟩
    · obtain ⟨p, hp_scan, hpr⟩ := (hmem_rs r).1 hr_rs
      obtain ⟨-, hp, hd⟩ := (mem_scanPrimes hf hpos B p).1 hp_scan
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨π, hπ, hfr⟩ := exists_frobLab hf ℓ hd
      obtain ⟨c, hcA, hF⟩ := certReadingP_frob hO hf hp hd (hco_sound p hd) hpr hπ hfr
      exact ⟨c⁻¹, A.inv_mem hcA, ι₀ * π * ι₀⁻¹, conj_mem_conjSub hπ, by rw [hF]; group⟩
  have hcandsA : ∀ r ∈ cands, r ∈ A := fun r hr => by
    obtain ⟨a, haA, g, hgG, har⟩ := hrs_to_G r hr
    rw [show r = a⁻¹ * g * a by rw [← har]; group]
    exact A.mul_mem (A.mul_mem (A.inv_mem haA) (hGA hgG)) haA
  have hH_eq : genGroup (tGens ++ rs) = T ⊔ Subgroup.closure cands := by
    rw [genGroup_append]; congr 1; unfold genGroup
    exact le_antisymm (Subgroup.closure_mono fun r hr => List.mem_cons_of_mem _ hr)
      ((Subgroup.closure_le _).2 fun r hr =>
        (List.mem_cons.1 hr).elim (fun h => h ▸ Subgroup.one_mem _) fun hr' =>
          Subgroup.subset_closure hr')
  have hG_to_cands : ∀ g ∈ G, ∃ a ∈ A, ∃ r ∈ cands, (a * g * a⁻¹) * r⁻¹ ∈ T := fun g hgG => by
    by_cases hGT : G ≤ T
    · exact ⟨1, A.one_mem, 1, List.mem_cons_self, by simpa using hGT hgG⟩
    · obtain ⟨p, hp, hpB, hpS, hpd, π, hπ, hfr, h, hh, ht⟩ := hHits hGT _ (mem_conjSub.1 hgG)
      have : Fact p.Prime := ⟨hp⟩
      have hp_scan := (mem_scanPrimes hf hpos B p).2 ⟨hpB, hp, hpd⟩
      obtain ⟨r, hpr⟩ := certReadingP_isSome hO hf hord hGA hp hpd (hco_good p hpS hpd)
      obtain ⟨c, hcA, hF⟩ := certReadingP_frob hO hf hp hpd (hco_sound p hpd) hpr hπ hfr
      have haA : c * (ι₀ * h * ι₀⁻¹)⁻¹ ∈ A := A.mul_mem hcA (A.inv_mem (hGA (conj_mem_conjSub hh)))
      refine ⟨c * (ι₀ * h * ι₀⁻¹)⁻¹, haA, r, List.mem_cons_of_mem _ ((hmem_rs r).2 ⟨p, hp_scan, hpr⟩), ?_⟩
      have hconj := hTnorm _ haA _ ht
      convert hconj using 1; rw [hF]; group
  exact ⟨hcandsA, hH_eq, hG_to_cands, hrs_to_G⟩

/-- **Unconditional Soundness (`cyclicNormalChebCertP_sound`)**:
if `cyclicNormalChebCertP` returns `some gens`, then `genGroup gens = GalLab f ℓ`
unconditionally — without assuming `conjSub ι₀ (GalLab f ℓ) ⊴ A` or `IsCyclic (Z_lift / T)`. -/
theorem cyclicNormalChebCertP_sound (hO : Level0Spec O)
    {f : ℤ[X]} (hf : f.Monic) (hpos : 0 < f.natDegree) {B κMax : ℕ}
    {ℓ : Labelling f} {ι₀ : Perm (Fin f.natDegree)}
    {tGens zGens aGens : List (Perm (Fin f.natDegree))}
    {coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))}
    {S : Finset ℕ}
    (hTZ : genGroup tGens ≤ genGroup zGens)
    (hZA : genGroup zGens ≤ genGroup aGens)
    (hTnorm : ∀ a ∈ genGroup aGens, ∀ t ∈ genGroup tGens, a * t * a⁻¹ ∈ genGroup tGens)
    (hZnorm : ∀ a ∈ genGroup aGens, ∀ z ∈ genGroup zGens, a * z * a⁻¹ ∈ genGroup zGens)
    (hAb : ∀ a ∈ genGroup aGens, ∀ b ∈ genGroup aGens, a * b * a⁻¹ * b⁻¹ ∈ genGroup zGens)
    (hTG : genGroup tGens ≤ conjSub ι₀ (GalLab f ℓ))
    (hGA : conjSub ι₀ (GalLab f ℓ) ≤ genGroup aGens)
    (hord : ∀ x ∈ genGroup aGens, orderOf x ≤ κMax)
    (hco_sound : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∀ ιp, (coord p m R).run O = some ιp →
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ genGroup aGens)
    (hco_good : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R → ∃ ιp, (coord p m R).run O = some ιp)
    (hHits : ChebHitsAt f ℓ (genGroup tGens) ι₀ S B)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (cyclicNormalChebCertP f B κMax ι₀ tGens zGens aGens coord).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  simp only [cyclicNormalChebCertP, Prog.run_bind, Prog.run_mapM] at hrun
  set rs := (((NumberTheoryProg.scanPrimes f B).map
      (fun p => (certReadingP f κMax coord p).run O)).filterMap id)
  set hGens := (simsReduceP (tGens ++ rs)).run O
  have hhGens_eq : genGroup hGens = genGroup (tGens ++ rs) := (simsReduceP_spec O _).1
  cases hsub : (isSubgroupGenP f.natDegree hGens aGens).run O
  · rw [hsub] at hrun; simp at hrun
  · rw [hsub] at hrun
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
    cases hnorm : (isNormalGenP f.natDegree hGens aGens).run O
    · rw [hnorm] at hrun; simp at hrun
    · rw [hnorm] at hrun
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind,
        run_groupOrderP, run_stabChainP] at hrun
      cases hcert2 : (cert2LoopP f.natDegree tGens (stabChain f.natDegree zGens)
          (Nat.card (genGroup hGens)) (Nat.card (genGroup zGens))
          (Nat.card (genGroup (hGens ++ zGens))) ((1 : Perm (Fin f.natDegree)) :: rs)).run O
      · rw [hcert2] at hrun; simp at hrun
      · rw [hcert2] at hrun
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind,
          Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        have hHA := (isSubgroupGenP_spec O f.natDegree hGens aGens).1 hsub
        have hHnorm := (isNormalGenP_spec O f.natDegree hGens aGens).1 hnorm
        obtain ⟨r₀, hr₀_mem, hr₀_chain, hr₀_ord⟩ :=
          (cert2LoopP_spec O f.natDegree tGens (stabChain f.natDegree zGens) _ _ _ _).1 hcert2
        have hr₀_Z := (memChain_iff (stabChain_spec f.natDegree zGens) r₀).1 hr₀_chain
        rw [genGroup_cons, genGroup_append] at hr₀_ord
        obtain ⟨hcandsA, hH_eq, hG_to_cands, hrs_to_G⟩ :=
          chebCert_readings_facts hO hf hpos hTnorm hGA hord hco_sound hco_good hHits
        have hTH : genGroup tGens ≤ genGroup hGens := by rw [hhGens_eq, hH_eq]; exact le_sup_left
        have hGH := cyclicNormal_lift_cheb_sound hTZ hZA hTnorm hZnorm hAb hTG hGA hTH hHA
          (hhGens_eq.trans hH_eq) hHnorm hcandsA hG_to_cands hrs_to_G ⟨r₀, hr₀_mem, hr₀_Z, hr₀_ord⟩
        rw [conjGensP_spec, map_permCongrHom_eq_conjSub, ← hGH, conjSub_inv_conjSub]

/-- **Completeness (`cyclicNormalChebCertP_complete`)**:
when `conjSub ι₀ (GalLab f ℓ) ⊴ A` and `Z_lift / T` is cyclic, `cyclicNormalChebCertP` succeeds
and returns generators of `GalLab f ℓ`. -/
theorem cyclicNormalChebCertP_complete (hO : Level0Spec O)
    {f : ℤ[X]} (hf : f.Monic) (hpos : 0 < f.natDegree) {B κMax : ℕ}
    {ℓ : Labelling f} {ι₀ : Perm (Fin f.natDegree)}
    {tGens zGens aGens : List (Perm (Fin f.natDegree))}
    {coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))}
    {S : Finset ℕ}
    (hTZ : genGroup tGens ≤ genGroup zGens)
    (hZA : genGroup zGens ≤ genGroup aGens)
    (hTnorm : ∀ a ∈ genGroup aGens, ∀ t ∈ genGroup tGens, a * t * a⁻¹ ∈ genGroup tGens)
    (hZnorm : ∀ a ∈ genGroup aGens, ∀ z ∈ genGroup zGens, a * z * a⁻¹ ∈ genGroup zGens)
    (hAb : ∀ a ∈ genGroup aGens, ∀ b ∈ genGroup aGens, a * b * a⁻¹ * b⁻¹ ∈ genGroup zGens)
    [hTn : ((genGroup tGens).subgroupOf (genGroup aGens)).Normal]
    [hZcyc : IsCyclic (((genGroup zGens).subgroupOf (genGroup aGens)).map
      (QuotientGroup.mk' ((genGroup tGens).subgroupOf (genGroup aGens))))]
    (hTG : genGroup tGens ≤ conjSub ι₀ (GalLab f ℓ))
    (hGA : conjSub ι₀ (GalLab f ℓ) ≤ genGroup aGens)
    (hGnorm : ∀ a ∈ genGroup aGens, ∀ g ∈ conjSub ι₀ (GalLab f ℓ),
      a * g * a⁻¹ ∈ conjSub ι₀ (GalLab f ℓ))
    (hord : ∀ x ∈ genGroup aGens, orderOf x ≤ κMax)
    (hco_sound : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∀ ιp, (coord p m R).run O = some ιp →
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ genGroup aGens)
    (hco_good : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R → ∃ ιp, (coord p m R).run O = some ιp)
    (hHits : ChebHitsAt f ℓ (genGroup tGens) ι₀ S B) :
    ∃ gens, (cyclicNormalChebCertP f B κMax ι₀ tGens zGens aGens coord).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  set rs := (((NumberTheoryProg.scanPrimes f B).map
      (fun p => (certReadingP f κMax coord p).run O)).filterMap id)
  set hGens := (simsReduceP (tGens ++ rs)).run O
  have hhGens_eq : genGroup hGens = genGroup (tGens ++ rs) := (simsReduceP_spec O _).1
  obtain ⟨hcandsA, hH_eq, hG_to_cands, hrs_to_G⟩ :=
    chebCert_readings_facts hO hf hpos hTnorm hGA hord hco_sound hco_good hHits
  obtain ⟨hHeq, -, r₀, hr₀_mem, hr₀_Z, hr₀_ord⟩ :=
    cyclicNormal_lift_cheb_complete hTZ hZA hTnorm hZnorm hAb hTG hGA hGnorm
      hcandsA hG_to_cands hrs_to_G
  have hH_is_G : genGroup hGens = conjSub ι₀ (GalLab f ℓ) := by rw [hhGens_eq, hH_eq, hHeq]
  have hokSub : (isSubgroupGenP f.natDegree hGens aGens).run O = true :=
    (isSubgroupGenP_spec O f.natDegree hGens aGens).2 (hH_is_G ▸ hGA)
  have hokNorm : (isNormalGenP f.natDegree hGens aGens).run O = true :=
    (isNormalGenP_spec O f.natDegree hGens aGens).2 (hH_is_G ▸ hGnorm)
  have hokCert2 : (cert2LoopP f.natDegree tGens (stabChain f.natDegree zGens)
      (Nat.card (genGroup hGens)) (Nat.card (genGroup zGens))
      (Nat.card (genGroup (hGens ++ zGens))) ((1 : Perm (Fin f.natDegree)) :: rs)).run O = true := by
    rw [cert2LoopP_spec]
    refine ⟨r₀, hr₀_mem, (memChain_iff (stabChain_spec f.natDegree zGens) r₀).2 hr₀_Z, ?_⟩
    rw [genGroup_cons, genGroup_append, hhGens_eq, hH_eq]; exact hr₀_ord
  refine ⟨(conjGensP f.natDegree ι₀⁻¹ hGens).run O, ?_, ?_⟩
  · simp only [cyclicNormalChebCertP, Prog.run_bind, Prog.run_mapM]
    change (if (!(isSubgroupGenP f.natDegree hGens aGens).run O) = true then pure none else
      do let okNorm ← isNormalGenP f.natDegree hGens aGens
         if (!okNorm) = true then pure none else do
           let ordH ← groupOrderP f.natDegree hGens
           let ordZ ← groupOrderP f.natDegree zGens
           let ordHZ ← groupOrderP f.natDegree (hGens ++ zGens)
           let chainZ ← stabChainP f.natDegree zGens
           let okCert2 ← cert2LoopP f.natDegree tGens chainZ ordH ordZ ordHZ
             ((1 : Perm (Fin f.natDegree)) :: rs)
           if (!okCert2) = true then pure none else do
             let outGens ← conjGensP f.natDegree ι₀⁻¹ hGens
             pure (some outGens)).run O = _
    simp only [hokSub, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind,
      hokNorm, run_groupOrderP, run_stabChainP, hokCert2, Prog.run_pure']
  · rw [conjGensP_spec, map_permCongrHom_eq_conjSub, hH_is_G, conjSub_inv_conjSub]

/-! ### Polynomial Cost Bounds -/

private theorem natDegree_lt_polySize' (f : ℤ[X]) : f.natDegree < polySize f := by
  have h1 : f.natDegree + 1 ≤ polySize f := by
    unfold polySize
    calc f.natDegree + 1 = ∑ _ ∈ Finset.range (f.natDegree + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
          Finset.sum_le_sum fun _ _ => Nat.succ_le_succ (Nat.zero_le _)
  omega

private theorem cost_resRootsBound_le (O : GOracle) (f : ℤ[X]) (p κMax : ℕ) {C : ℕ}
    (h : ∀ κ < κMax, O.cost (.finiteField p (κ + 1)) +
      O.cost (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) ≤ C) :
    (resRootsBound f p κMax).cost O ≤ κMax * C := by
  unfold resRootsBound
  have key := Prog.cost_foldlM_le (O := O) (c := C) (NumberTheoryProg.resStep f p)
    (List.range κMax) none fun s κ hκ => by
      cases s with
      | some _ => simp [NumberTheoryProg.resStep]
      | none =>
        simp only [NumberTheoryProg.resStep, Prog.cost_bind, Prog.cost_ask, Prog.run_ask,
          Prog.cost_pure', add_zero]
        exact h κ (List.mem_range.1 hκ)
  rwa [List.length_range] at key

private theorem cost_certReadingP_le (O : GOracle) (f : ℤ[X]) (κMax : ℕ)
    (coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))) (p : ℕ) {X Y : ℕ}
    (h1 : (resRootsBound f p κMax).cost O ≤ X)
    (h2 : ∀ m R, (resRootsBound f p κMax).run O = some (m, R) → (coord p m R).cost O ≤ Y) :
    (certReadingP f κMax coord p).cost O ≤ X + Y := by
  simp only [certReadingP, Prog.cost_bind]
  split
  · simp only [Prog.cost_pure']; omega
  · rename_i m R hres
    have h3 := h2 m R hres
    simp only [Prog.cost_bind]; split <;> (simp only [Prog.cost_pure']; omega)

private theorem cost_cert2LoopP_le (O : GOracle) (n : ℕ) (tGens : List (Perm (Fin n)))
    (chainZ : StabChain n) (ordH ordZ ordHZ : ℕ) (cands : List (Perm (Fin n))) {C : ℕ}
    (hstep : ∀ r₀ ∈ cands, (memChainP chainZ r₀).cost O + (groupOrderP n (r₀ :: tGens)).cost O ≤ C) :
    (cert2LoopP n tGens chainZ ordH ordZ ordHZ cands).cost O ≤ cands.length * C := by
  unfold cert2LoopP
  refine Prog.cost_foldlM_le (O := O) (c := C) _ cands false fun acc r₀ hr₀ => ?_
  cases acc
  · simp only [Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
    have h1 := hstep r₀ hr₀
    cases (memChainP chainZ r₀).run O
    · simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, Prog.cost_pure', add_zero]; omega
  · simp

/-- Uniform polynomial cost bound for `cyclicNormalChebCertP` under `Level0Spec O` and
`AnsSizeBound O`, parameterized only by the polynomial cost constant `Km` of `coord`. -/
theorem cyclicNormalChebCertP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (Km : ℕ) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (I B κMax : ℕ) (ι₀ : Perm (Fin f.natDegree))
      (tGens zGens aGens : List (Perm (Fin f.natDegree)))
      (coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))),
      polySize f ≤ I →
      (∀ p m R, (coord p m R).cost O ≤
        Km * (I + p + polySize m + (R.map polySize).sum + 2) ^ Km) →
      (cyclicNormalChebCertP f B κMax ι₀ tGens zGens aGens coord).cost O ≤
        K * (I + B + κMax + tGens.length + zGens.length + aGens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost; obtain ⟨KA, hKA⟩ := hA
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO; obtain ⟨Ksub, hKsub⟩ := cost_isSubgroupGenP hO
  obtain ⟨Knrm, hKnrm⟩ := cost_isNormalGenP hO; obtain ⟨Ko, hKo⟩ := cost_groupOrderP hO
  obtain ⟨Ksc, hKsc⟩ := cost_stabChainP hO; obtain ⟨Kcj, hKcj⟩ := cost_conjGensP hO
  let pm : ℕ → ℕ := fun X => KA * (2 * X + 2) ^ KA
  let pr : ℕ → ℕ := fun X => KA * (2 * X + pm X + 2) ^ KA
  let st : ℕ → ℕ := fun X => K₀ * (2 * X + 2) ^ K₀ + K₀ * (2 * X + pm X + 2) ^ K₀
  let rd : ℕ → ℕ := fun X => X * st X + Km * (2 * X + pm X + pr X + 2) ^ Km
  let tot : ℕ → ℕ := fun X =>
    (X + 1) * (K₀ * 3 ^ K₀) + (X + 1) * rd X + Kr * (3 * X + 3) ^ Kr +
    Ksub * (X ^ 2 + 2 * X + 2) ^ Ksub + Knrm * (X ^ 2 + 2 * X + 2) ^ Knrm +
    Ko * (X ^ 2 + X + 2) ^ Ko + Ko * (2 * X + 2) ^ Ko + Ko * (X ^ 2 + 2 * X + 2) ^ Ko +
    Ksc * (2 * X + 2) ^ Ksc + (X + 2) * ((X ^ 2 + 1) * (K₀ * 3 ^ K₀) + Ko * (2 * X + 3) ^ Ko) +
    Kcj * (X ^ 2 + X + 2) ^ Kcj
  have h2X : PolyB fun X => 2 * X := polyB_mul (polyB_const 2) polyB_id
  have hX2 : PolyB fun X => X ^ 2 := polyB_pow polyB_id 2
  have hpm : PolyB pm := polyB_mul (polyB_const _) (polyB_pow (polyB_add h2X (polyB_const 2)) _)
  have hpr : PolyB pr := polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add h2X hpm) (polyB_const 2)) _)
  have hst : PolyB st := polyB_add
    (polyB_mul (polyB_const _) (polyB_pow (polyB_add h2X (polyB_const 2)) _))
    (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add h2X hpm) (polyB_const 2)) _))
  have hrd : PolyB rd := polyB_add (polyB_mul polyB_id hst)
    (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add (polyB_add h2X hpm) hpr) (polyB_const 2)) _))
  have htot : PolyB tot :=
    polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_const _))
      (polyB_mul (polyB_add polyB_id (polyB_const 1)) hrd))
      (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_mul (polyB_const 3) polyB_id) (polyB_const 3)) _)))
      (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add hX2 h2X) (polyB_const 2)) _)))
      (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add hX2 h2X) (polyB_const 2)) _)))
      (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add hX2 polyB_id) (polyB_const 2)) _)))
      (polyB_mul (polyB_const _) (polyB_pow (polyB_add h2X (polyB_const 2)) _)))
      (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add hX2 h2X) (polyB_const 2)) _)))
      (polyB_mul (polyB_const _) (polyB_pow (polyB_add h2X (polyB_const 2)) _)))
      (polyB_mul (polyB_add polyB_id (polyB_const 2))
        (polyB_add (polyB_mul (polyB_add hX2 (polyB_const 1)) (polyB_const _))
          (polyB_mul (polyB_const _) (polyB_pow (polyB_add h2X (polyB_const 3)) _)))))
      (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add hX2 polyB_id) (polyB_const 2)) _))
  obtain ⟨K, hK⟩ := htot
  refine ⟨K, fun f I B κMax ι₀ tGens zGens aGens coord hfI hcoord => ?_⟩
  set X := I + B + κMax + tGens.length + zGens.length + aGens.length
  refine le_trans ?_ (hK X)
  have hnX : f.natDegree ≤ X := ((natDegree_lt_polySize' f).le.trans hfI).trans (by omega)
  have hscan_len : (NumberTheoryProg.scanPrimes f B).length ≤ B + 1 :=
    (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hcStep : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  have h1 : (stepsLinP (B + 1)).cost O ≤ (X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ (B + 1)).trans (Nat.mul_le_mul_right _ (by omega))
  have h2 : ((NumberTheoryProg.scanPrimes f B).mapM (certReadingP f κMax coord)).cost O ≤
      (X + 1) * rd X := by
    refine (Prog.cost_mapM_le O _ _ fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ (hscan_len.trans (by omega)))
    have hpB : p ≤ B := by
      have := List.mem_range.1 (List.mem_filter.1 hp).1; omega
    have hm : ∀ κ < κMax, polySize (O.ans (.finiteField p (κ + 1))) ≤ pm X := fun κ hκ => by
      have hq : polySize (O.ans (.finiteField p (κ + 1))) ≤ KA * (p + (κ + 1) + 2) ^ KA :=
        hKA (.finiteField p (κ + 1))
      exact hq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hst_p : ∀ κ < κMax, O.cost (.finiteField p (κ + 1)) +
        O.cost (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) ≤ st X := fun κ hκ => by
      have hmκ := hm κ hκ
      have c1 : O.cost (.finiteField p (κ + 1)) ≤ K₀ * (p + (κ + 1) + 2) ^ K₀ := hK₀ _
      have c2 : O.cost (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) ≤
          K₀ * (p + polySize (O.ans (.finiteField p (κ + 1))) + polySize f + 2) ^ K₀ := hK₀ _
      exact Nat.add_le_add
        (c1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
        (c2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    refine cost_certReadingP_le O f κMax coord p
      ((cost_resRootsBound_le O f p κMax hst_p).trans (Nat.mul_le_mul_right _ (by omega)))
      fun m R hmR => ?_
    obtain ⟨κ, hκ, hr, -⟩ := (foldl_resStep_none (O := O) f p _).1 _ hmR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
    have hmκ := hm κ (List.mem_range.1 hκ)
    have hR0 : ((O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) : List ℤ[X]).map polySize).sum + 1
        ≤ KA * (p + polySize (O.ans (.finiteField p (κ + 1))) + polySize f + 2) ^ KA :=
      hKA (.ffRoots p (O.ans (.finiteField p (κ + 1))) f)
    have hR : ((O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) : List ℤ[X]).map polySize).sum + 1
        ≤ pr X :=
      hR0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    exact (hcoord p _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  simp only [cyclicNormalChebCertP, Prog.cost_bind, Prog.run_mapM]
  set rs := (((NumberTheoryProg.scanPrimes f B).map
      (fun p => (certReadingP f κMax coord p).run O)).filterMap id)
  have hrs_len : rs.length ≤ B + 1 :=
    (List.length_filterMap_le _ _).trans (by rw [List.length_map]; exact hscan_len)
  set hGens := (simsReduceP (tGens ++ rs)).run O
  have hh_X2 : hGens.length ≤ X ^ 2 := by
    have hnn : f.natDegree * f.natDegree ≤ X * X := Nat.mul_le_mul hnX hnX
    simpa [sq] using (simsReduceP_spec O (tGens ++ rs)).2.trans hnn
  have h3 : (simsReduceP (tGens ++ rs)).cost O ≤ Kr * (3 * X + 3) ^ Kr :=
    (hKr f.natDegree (tGens ++ rs)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [List.length_append]; omega) _))
  have h4 := (hKsub f.natDegree hGens aGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : f.natDegree + hGens.length + aGens.length + 2 ≤ X ^ 2 + 2 * X + 2) _))
  have h5 := (hKnrm f.natDegree hGens aGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : f.natDegree + hGens.length + aGens.length + 2 ≤ X ^ 2 + 2 * X + 2) _))
  have h6 := (hKo f.natDegree hGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : f.natDegree + hGens.length + 2 ≤ X ^ 2 + X + 2) _))
  have h7 := (hKo f.natDegree zGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : f.natDegree + zGens.length + 2 ≤ 2 * X + 2) _))
  have h8 := (hKo f.natDegree (hGens ++ zGens)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [List.length_append]; omega : f.natDegree + (hGens ++ zGens).length + 2 ≤ X ^ 2 + 2 * X + 2) _))
  have h9 := (hKsc f.natDegree zGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : f.natDegree + zGens.length + 2 ≤ 2 * X + 2) _))
  have h10 : (cert2LoopP f.natDegree tGens (stabChain f.natDegree zGens)
      (Nat.card (genGroup hGens)) (Nat.card (genGroup zGens))
      (Nat.card (genGroup (hGens ++ zGens))) ((1 : Perm (Fin f.natDegree)) :: rs)).cost O ≤
      (X + 2) * ((X ^ 2 + 1) * (K₀ * 3 ^ K₀) + Ko * (2 * X + 3) ^ Ko) := by
    obtain ⟨hlen, hL⟩ := chainInv_length_le (stabChain_spec f.natDegree zGens)
    rw [List.length_finRange] at hlen
    refine (cost_cert2LoopP_le O f.natDegree tGens (stabChain f.natDegree zGens) _ _ _ _ fun r₀ _ => ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [List.length_cons]; omega))
    have hnn : f.natDegree * f.natDegree ≤ X ^ 2 := by simpa [sq] using Nat.mul_le_mul hnX hnX
    exact Nat.add_le_add
      ((cost_memChainP_le O _ r₀ hL).trans (by rw [hlen]; exact Nat.mul_le_mul (by omega) hcStep))
      ((hKo f.natDegree (r₀ :: tGens)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) _)))
  have h11 := (hKcj f.natDegree ι₀⁻¹ hGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : f.natDegree + hGens.length + 2 ≤ X ^ 2 + X + 2) _))
  dsimp only [tot]
  cases (isSubgroupGenP f.natDegree hGens aGens).run O
  · simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]; omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
    cases (isNormalGenP f.natDegree hGens aGens).run O
    · simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, run_groupOrderP, run_stabChainP]
      cases (cert2LoopP f.natDegree tGens (stabChain f.natDegree zGens)
          (Nat.card (genGroup hGens)) (Nat.card (genGroup zGens))
          (Nat.card (genGroup (hGens ++ zGens))) ((1 : Perm (Fin f.natDegree)) :: rs)).run O
      · simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]; omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind, Prog.cost_pure', add_zero]; omega

/-- `PolyB` composition wrapper for `cyclicNormalChebCertP_cost`. -/
theorem cyclicNormalChebCertP_cost_polyB {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (Km : ℕ) {B_fn κ_fn L_fn : ℕ → ℕ}
    (hB : PolyB B_fn) (hκ : PolyB κ_fn) (hL : PolyB L_fn) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (B κMax : ℕ) (ι₀ : Perm (Fin f.natDegree))
      (tGens zGens aGens : List (Perm (Fin f.natDegree)))
      (coord : ℕ → ℤ[X] → List ℤ[X] → GProg (Option (Perm (Fin f.natDegree)))),
      B ≤ B_fn (inSize f a) → κMax ≤ κ_fn (inSize f a) →
      tGens.length ≤ L_fn (inSize f a) → zGens.length ≤ L_fn (inSize f a) →
      aGens.length ≤ L_fn (inSize f a) →
      (∀ p m R, (coord p m R).cost O ≤
        Km * (inSize f a + p + polySize m + (R.map polySize).sum + 2) ^ Km) →
      (cyclicNormalChebCertP f B κMax ι₀ tGens zGens aGens coord).cost O ≤
        K * (inSize f a + 2) ^ K := by
  obtain ⟨Kc, hKc⟩ := cyclicNormalChebCertP_cost hO hA Km
  have hsum : PolyB fun X => X + B_fn X + κ_fn X + L_fn X + L_fn X + L_fn X + 2 :=
    polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id hB) hκ) hL) hL) hL)
      (polyB_const 2)
  obtain ⟨K, hK⟩ := polyB_mul (polyB_const Kc) (polyB_pow hsum Kc)
  refine ⟨K, fun f a B κMax ι₀ tGens zGens aGens coord hBl hκl htl hzl hal hcoord => ?_⟩
  refine (hKc f (inSize f a) B κMax ι₀ tGens zGens aGens coord (Nat.le_add_right _ _) hcoord).trans ?_
  exact (Nat.mul_le_mul_left Kc (Nat.pow_le_pow_left (by omega) Kc)).trans (hK (inSize f a))

end MainTheorems

end GaloisGroups.E2E.Primitive.OuterShared
