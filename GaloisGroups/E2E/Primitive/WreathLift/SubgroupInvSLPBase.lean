import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSub4b
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvLeaf
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPAux
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPCands

/-!
# Foundations & Leaf Builders for Non-Normal Subgroup Invariant (`SubgroupInvSLPBase`)

Supporting building blocks for Theorem 2.2 (`ConstructInv`, `Full_B_Algorithm.md` §2.1):
1. Theorem 1.3 (`O2_GiantCoreTree.md`): `derivedSeries_index_le` and `solvable_residual_relIndex_le`,
   proving `[H : H^∞] ≤ 6 ^ (d - 1)` for every `H ≤ Perm (Fin d)` (`1 ≤ d`, CFSG-free using
   `PraegerSaxl1980`).
2. `ConstructInvSpecOut`, `constructInvNonGiantLeafP`, and `constructInvPrimLeafP` + specs + costs:
   primitive leaf builders (giant point-stabilizer single-block form, `m = 6, PSL_2(5)`, and
   Praeger–Saxl non-giant `4 ^ d` leaf) without normality hypotheses.
3. Arithmetic bounds (`constructInv_leaf_meas_le`, `constructInv_rec_meas_le`,
   `constructInv_step1_meas_le`) and group-theoretic descent lemmas for Theorem 2.2.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators SimpleQuotients Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.OuterShared
open scoped commutatorElement Pointwise

/-! ## 1. Solvable-Residual Index Bound `[H : H^∞] ≤ 6 ^ (d - 1)` (Theorem 1.3) -/

section SolvableResidualIndex

private lemma derivedSeries_map_le_of_le {G : Type*} [Group G] {K H : Subgroup G}
    (hKH : K ≤ H) (j : ℕ) :
    (Subgroup.derivedSeries K j).map K.subtype ≤
      (Subgroup.derivedSeries H j).map H.subtype := by
  induction j with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]
    rintro x ⟨y, _, rfl⟩
    exact ⟨⟨y.1, hKH y.2⟩, Subgroup.mem_top _, rfl⟩
  | succ j ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator,
      Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

private lemma derivedSeries_subgroup_le_subgroupOf {G : Type*} [Group G] {K H : Subgroup G}
    (hKH : K ≤ H) (j : ℕ) :
    Subgroup.derivedSeries K j ≤ ((Subgroup.derivedSeries H j).map H.subtype).subgroupOf K := by
  intro x hx
  have h1 := derivedSeries_map_le_of_le hKH j ⟨x, hx, rfl⟩
  exact h1

private lemma slpBase_derivedSeries_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (j : ℕ) :
    (Subgroup.derivedSeries G₁ j).map e.toMonoidHom = Subgroup.derivedSeries G₂ j := by
  induction j with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]
    ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  | succ j ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]

private lemma mulEquiv_quotient_index_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (H₁ : Subgroup G₁) (H₂ : Subgroup G₂) (he : H₁.map e.toMonoidHom = H₂) :
    H₁.index = H₂.index := by
  let q : G₁ ⧸ H₁ ≃ G₂ ⧸ H₂ :=
    Quotient.congr e.toEquiv fun a b => by
      simp only [QuotientGroup.leftRel_apply, ← he, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      exact ⟨fun h => ⟨a⁻¹ * b, h, by simp [map_mul, map_inv]⟩,
        fun ⟨x, hx, hxe⟩ => by
          have hx' : x = a⁻¹ * b := e.injective (by simpa [map_mul, map_inv] using hxe)
          rwa [← hx']⟩
  exact Nat.card_congr q

private lemma card_map_subtype_eq {G : Type*} [Group G] (K : Subgroup G) (H : Subgroup K) :
    Nat.card ↥(H.map K.subtype) = Nat.card ↥H :=
  Nat.card_congr (H.equivMapOfInjective K.subtype K.subtype_injective).toEquiv.symm

private lemma card_quotient_eq_mul_of_le {G : Type*} [Group G] [Finite G]
    (D K : Subgroup G) (hDK : D ≤ K) :
    D.index = D.relIndex K * K.index :=
  (Subgroup.relIndex_mul_index hDK).symm

private lemma subgroup_index_mul_card_quot {G Q : Type*} [Group G] [Group Q] [Finite G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (D : Subgroup G) :
    D.index * Nat.card ↥(D ⊓ φ.ker) = (D.map φ).index * Nat.card ↥φ.ker := by
  have : Finite Q := Finite.of_surjective φ hφ
  let ψ : D →* D.map φ :=
    { toFun := fun x => ⟨φ x.1, x.1, x.2, rfl⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a.1 b.1) }
  have hψ_surj : Function.Surjective ψ := fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩
  have hψ_ker : Nat.card ψ.ker = Nat.card ↥(D ⊓ φ.ker) := by
    let e : ψ.ker ≃ ↥(D ⊓ φ.ker) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact Nat.card_congr e
  have hcardD : Nat.card D = Nat.card ↥(D ⊓ φ.ker) * Nat.card ↥(D.map φ) := by
    have h1 := Subgroup.index_mul_card ψ.ker
    have h2 : ψ.ker.index = Nat.card ↥(D.map φ) := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
    rw [h2, hψ_ker, mul_comm] at h1; exact h1.symm
  have hcardG : Nat.card G = Nat.card ↥φ.ker * Nat.card Q := by
    have h1 := Subgroup.index_mul_card φ.ker
    have h2 : φ.ker.index = Nat.card Q := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
    rw [h2, mul_comm] at h1; exact h1.symm
  have hidxD := Subgroup.index_mul_card D
  have hidxM := Subgroup.index_mul_card (D.map φ)
  have hposM : 0 < Nat.card ↥(D.map φ) := Nat.card_pos
  have hmul : (D.index * Nat.card ↥(D ⊓ φ.ker)) * Nat.card ↥(D.map φ) =
      ((D.map φ).index * Nat.card ↥φ.ker) * Nat.card ↥(D.map φ) := by
    calc (D.index * Nat.card ↥(D ⊓ φ.ker)) * Nat.card ↥(D.map φ)
        = D.index * (Nat.card ↥(D ⊓ φ.ker) * Nat.card ↥(D.map φ)) := by ring
      _ = D.index * Nat.card D := by rw [← hcardD]
      _ = Nat.card G := hidxD
      _ = Nat.card ↥φ.ker * Nat.card Q := hcardG
      _ = Nat.card ↥φ.ker * ((D.map φ).index * Nat.card ↥(D.map φ)) := by rw [hidxM]
      _ = ((D.map φ).index * Nat.card ↥φ.ker) * Nat.card ↥(D.map φ) := by ring
  exact Nat.eq_of_mul_eq_mul_right hposM hmul

private lemma derivedSeries_index_le_of_hom {G Q : Type*} [Group G] [Group Q] [Finite G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (j : ℕ) :
    (Subgroup.derivedSeries G j).index ≤
      (Subgroup.derivedSeries Q j).index * (Subgroup.derivedSeries (↥φ.ker) j).index := by
  let D := Subgroup.derivedSeries G j
  have hD_map : D.map φ = Subgroup.derivedSeries Q j := by
    induction j with
    | zero =>
      dsimp only [D]; rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]
      ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]; exact hφ y
    | succ j ih =>
      dsimp only [D] at ih ⊢; rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]
  have heq := subgroup_index_mul_card_quot φ hφ D
  rw [hD_map] at heq
  have hDS_ker : Subgroup.derivedSeries (↥φ.ker) j ≤ D.subgroupOf φ.ker := by
    intro x hx
    have : ∀ k : ℕ, (Subgroup.derivedSeries (↥φ.ker) k).map φ.ker.subtype ≤ Subgroup.derivedSeries G k := by
      intro k; induction k with
      | zero => rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]; exact le_top
      | succ k ihk =>
        rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
        exact Subgroup.commutator_mono ihk ihk
    exact this j ⟨x, hx, rfl⟩
  have h_sub_eq : (D ⊓ φ.ker).subgroupOf φ.ker = D.subgroupOf φ.ker := by
    ext x; exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩
  have hcard_ker : Nat.card ↥φ.ker = (D ⊓ φ.ker).relIndex φ.ker * Nat.card ↥(D ⊓ φ.ker) := by
    let eSub : ↥(D.subgroupOf φ.ker) ≃ ↥(D ⊓ φ.ker) :=
      { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsub_card : Nat.card ↥(D.subgroupOf φ.ker) = Nat.card ↥(D ⊓ φ.ker) := Nat.card_congr eSub
    have hrel := Subgroup.index_mul_card (D.subgroupOf φ.ker)
    rw [hsub_card] at hrel; rw [Subgroup.relIndex, h_sub_eq]; exact hrel.symm
  have hrel_le : (D ⊓ φ.ker).relIndex φ.ker ≤ (Subgroup.derivedSeries (↥φ.ker) j).index := by
    rw [Subgroup.relIndex, h_sub_eq]
    have h1 := Subgroup.index_mul_card (D.subgroupOf φ.ker)
    have h2 := Subgroup.index_mul_card (Subgroup.derivedSeries (↥φ.ker) j)
    have hc : Nat.card ↥(Subgroup.derivedSeries (↥φ.ker) j) ≤ Nat.card ↥(D.subgroupOf φ.ker) :=
      Subgroup.card_le_of_le hDS_ker
    have hpos : 0 < Nat.card ↥(Subgroup.derivedSeries (↥φ.ker) j) := Nat.card_pos
    nlinarith only [h1, h2, hc, hpos]
  have hpos_dk : 0 < Nat.card ↥(D ⊓ φ.ker) := Nat.card_pos
  have hmul_eq : D.index * Nat.card ↥(D ⊓ φ.ker) =
      ((Subgroup.derivedSeries Q j).index * (D ⊓ φ.ker).relIndex φ.ker) * Nat.card ↥(D ⊓ φ.ker) := by
    rw [heq, hcard_ker]; ring
  have hd_eq : D.index = (Subgroup.derivedSeries Q j).index * (D ⊓ φ.ker).relIndex φ.ker :=
    Nat.eq_of_mul_eq_mul_right hpos_dk hmul_eq
  rw [hd_eq]
  exact Nat.mul_le_mul_left _ hrel_le

private lemma four_pow_le_six_pow_sub {d : ℕ} (hd : 5 ≤ d) : 4 ^ d ≤ 6 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 6 ^ k = 6 * 6 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    calc 4 ^ (k + 1) = 4 * 4 ^ k := by ring
      _ ≤ 6 * 6 ^ (k - 1) := Nat.mul_le_mul (by omega) ih
      _ = 6 ^ ((k + 1) - 1) := by rw [← hstep]; simp

private lemma derivedSeries_index_small {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    (H : Subgroup (Perm (Fin d))) (j : ℕ) : (Subgroup.derivedSeries H j).index ≤ 6 ^ (d - 1) := by
  have hle_H : (Subgroup.derivedSeries H j).index ≤ Nat.card ↥H := by
    have hm := Subgroup.index_mul_card (Subgroup.derivedSeries H j)
    have hpos : 0 < Nat.card ↥(Subgroup.derivedSeries H j) := Nat.card_pos
    nlinarith only [hm, hpos]
  have hcard_H : Nat.card ↥H ≤ d.factorial := by
    have htop : Nat.card (⊤ : Subgroup (Perm (Fin d))) = d.factorial := by
      rw [Nat.card_congr (Subgroup.topEquiv (G := Perm (Fin d))).toEquiv, Nat.card_eq_fintype_card,
        Fintype.card_perm, Fintype.card_fin]
    exact (Subgroup.card_le_of_le (show H ≤ ⊤ from le_top)).trans htop.le
  have hfact : d.factorial ≤ 6 ^ (d - 1) := by interval_cases d <;> norm_num
  exact hle_H.trans (hcard_H.trans hfact)

private noncomputable def finsetRestrictEquiv {d : ℕ} (S : Finset (Fin d)) :
    { x : Fin d // x ∈ S } ≃ Fin S.card :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe S))

private noncomputable def finsetRestrictHom {d : ℕ} (H : Subgroup (Perm (Fin d)))
    (S : Finset (Fin d)) (hS : ∀ h ∈ H, ∀ x ∈ S, h x ∈ S) :
    H →* Perm (Fin S.card) :=
  let e := finsetRestrictEquiv S
  { toFun := fun h => Equiv.permCongr e (Equiv.Perm.subtypePerm h.1 fun x => ⟨fun hx => by simpa using hS h.1⁻¹ (H.inv_mem h.2) (h.1 x) hx, fun hx => hS h.1 h.2 x hx⟩)
    map_one' := by apply Equiv.Perm.ext; intro i; simp [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply]
    map_mul' := fun h₁ h₂ => by apply Equiv.Perm.ext; intro i; simp [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply] }

private lemma finsetRestrictHom_mem_ker_iff {d : ℕ} {H : Subgroup (Perm (Fin d))}
    {S : Finset (Fin d)} (hS : ∀ h ∈ H, ∀ x ∈ S, h x ∈ S) (h : H) :
    h ∈ (finsetRestrictHom H S hS).ker ↔ ∀ x ∈ S, h.1 x = x := by
  simp only [MonoidHom.mem_ker, finsetRestrictHom]
  constructor
  · intro heq x hx
    have h1 := congrArg (fun p : Perm (Fin S.card) => ((finsetRestrictEquiv S).symm (p (finsetRestrictEquiv S ⟨x, hx⟩))).1) heq
    simpa [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply] using h1
  · intro hfix; apply Equiv.Perm.ext; intro i; simp [hfix]

private lemma derivedSeries_index_filter_le
    {d : ℕ}
    (ih : ∀ m : ℕ, m < d → 1 ≤ m → ∀ (M : Subgroup (Perm (Fin m))) (j : ℕ),
      (Subgroup.derivedSeries M j).index ≤ 6 ^ (m - 1))
    (L : List (Finset (Fin d))) :
    ∀ (K : Subgroup (Perm (Fin d))),
      (∀ S ∈ L, S.card < d) →
      (∀ k ∈ K, ∀ S ∈ L, ∀ x ∈ S, k x ∈ S) →
      (∀ k ∈ K, ∀ x : Fin d, (∀ S ∈ L, x ∉ S) → k x = x) →
      ∀ j : ℕ, (Subgroup.derivedSeries K j).index ≤ 6 ^ (L.map fun S => S.card - 1).sum := by
  induction L with
  | nil =>
    intro K _ _ hfix j
    have hK_bot : K = ⊥ := by
      rw [eq_bot_iff]
      intro k hk
      rw [Subgroup.mem_bot]
      exact Equiv.Perm.ext fun x => hfix k hk x (fun _ hc => nomatch hc)
    have hSub : Subsingleton ↥K := ⟨fun a b => Subtype.ext (by
      have ha : a.1 = 1 := hK_bot ▸ a.2
      have hb : b.1 = 1 := hK_bot ▸ b.2
      rw [ha, hb])⟩
    have hidx1 : (Subgroup.derivedSeries K j).index = 1 := by
      have hm := Subgroup.index_mul_card (Subgroup.derivedSeries K j)
      have hK1 : Nat.card ↥K = 1 := @Nat.card_unique _ _ hSub
      rw [hK1] at hm
      have hpos : 0 < Nat.card ↥(Subgroup.derivedSeries K j) := Nat.card_pos
      nlinarith only [hm, hpos]
    rw [hidx1]
    exact Nat.one_le_pow _ _ (by omega)
  | cons S rest ihL =>
    intro K hLt hStab hFix j
    by_cases hSc : S.card = 0
    · have hS_emp : S = ∅ := Finset.card_eq_zero.1 hSc
      have hsub := ihL K (fun T hT => hLt T (List.mem_cons_of_mem _ hT))
        (fun k hk T hT => hStab k hk T (List.mem_cons_of_mem _ hT))
        (fun k hk x hx => hFix k hk x fun T hT => by
          rcases List.mem_cons.1 hT with rfl | hT
          · simp [hS_emp]
          · exact hx T hT) j
      simpa [hSc] using hsub
    · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hSc
      have hS_lt : S.card < d := hLt S List.mem_cons_self
      let φS : K →* Perm (Fin S.card) :=
        finsetRestrictHom K S fun k hk x hx => hStab k hk S List.mem_cons_self x hx
      let K₁ := (φS.ker).map K.subtype
      have hle_hom := derivedSeries_index_le_of_hom φS.rangeRestrict
        (fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩) j
      have hker_eq : φS.rangeRestrict.ker = φS.ker := by
        ext x; simp [MonoidHom.mem_ker]
      have hQ : (Subgroup.derivedSeries φS.range j).index ≤ 6 ^ (S.card - 1) :=
        ih S.card hS_lt hS1 φS.range j
      have hker_iso : (Subgroup.derivedSeries (↥φS.rangeRestrict.ker) j).index =
          (Subgroup.derivedSeries K₁ j).index := by
        let e : ↥φS.rangeRestrict.ker ≃* ↥K₁ :=
          { toFun := fun x => ⟨x.1.1, x.1, hker_eq ▸ x.2, rfl⟩
            invFun := fun y =>
              ⟨⟨y.1, by obtain ⟨z, _, hzy⟩ := y.2; exact hzy ▸ z.2⟩,
                by
                  rw [hker_eq]
                  obtain ⟨z, hz, hzy⟩ := y.2
                  have hze : z = ⟨y.1, hzy ▸ z.2⟩ := Subtype.ext hzy
                  exact hze ▸ hz⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl
            map_mul' := fun _ _ => rfl }
        exact mulEquiv_quotient_index_eq e _ _ (slpBase_derivedSeries_map_mulEquiv e j)
      have hK₁_fix_S : ∀ k ∈ K₁, ∀ x ∈ S, k x = x := by
        rintro k ⟨z, hz, rfl⟩ x hx
        exact (finsetRestrictHom_mem_ker_iff _ z).1 hz x hx
      have hK₁_sub : K₁ ≤ K := by rintro k ⟨z, _, rfl⟩; exact z.2
      have hK₁_rest := ihL K₁
        (fun T hT => hLt T (List.mem_cons_of_mem _ hT))
        (fun k hk T hT => hStab k (hK₁_sub hk) T (List.mem_cons_of_mem _ hT))
        (fun k hk x hx => by
          by_cases hxS : x ∈ S
          · exact hK₁_fix_S k hk x hxS
          · exact hFix k (hK₁_sub hk) x fun T hT => by
              rcases List.mem_cons.1 hT with rfl | hT
              · exact hxS
              · exact hx T hT) j
      have htot := hle_hom.trans (Nat.mul_le_mul hQ (hker_iso ▸ hK₁_rest))
      simpa [List.map_cons, List.sum_cons, pow_add] using htot

private lemma base_alt_le_derivedSeries {m : ℕ} (hm : 5 ≤ m)
    {H : Subgroup (Perm (Fin m))} (hH : alternatingGroup (Fin m) ≤ H) (k : ℕ) :
    (alternatingGroup (Fin m)).subgroupOf H ≤ Subgroup.derivedSeries H k := by
  induction k with
  | zero => rw [Subgroup.derivedSeries_zero]; exact le_top
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ]
    have hcomm_top : ⁅(⊤ : Subgroup (alternatingGroup (Fin m))),
        (⊤ : Subgroup (alternatingGroup (Fin m)))⁆ = ⊤ :=
      commutator_alternatingGroup_eq_top (by simpa [Fintype.card_fin] using hm)
    have hcomm : ⁅alternatingGroup (Fin m), alternatingGroup (Fin m)⁆ = alternatingGroup (Fin m) := by
      have hmap := Subgroup.map_commutator (⊤ : Subgroup (alternatingGroup (Fin m))) ⊤
        (alternatingGroup (Fin m)).subtype
      have htop_map : (⊤ : Subgroup (alternatingGroup (Fin m))).map (alternatingGroup (Fin m)).subtype =
          alternatingGroup (Fin m) := by
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.coe_subtype]
        exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
      rw [hcomm_top, htop_map] at hmap
      exact hmap.symm
    have hcomm_sub : ⁅(alternatingGroup (Fin m)).subgroupOf H,
        (alternatingGroup (Fin m)).subgroupOf H⁆ = (alternatingGroup (Fin m)).subgroupOf H := by
      apply le_antisymm
      · rw [Subgroup.commutator_le]; intro a ha b hb
        exact ((alternatingGroup (Fin m)).subgroupOf H).mul_mem
          (((alternatingGroup (Fin m)).subgroupOf H).mul_mem
            (((alternatingGroup (Fin m)).subgroupOf H).mul_mem ha hb)
            (((alternatingGroup (Fin m)).subgroupOf H).inv_mem ha))
          (((alternatingGroup (Fin m)).subgroupOf H).inv_mem hb)
      · intro a ha
        have hmap := Subgroup.map_commutator
          ((alternatingGroup (Fin m)).subgroupOf H) ((alternatingGroup (Fin m)).subgroupOf H) H.subtype
        have him : ((alternatingGroup (Fin m)).subgroupOf H).map H.subtype = alternatingGroup (Fin m) := by
          ext y; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
          exact ⟨fun ⟨z, hz, hze⟩ => hze ▸ hz, fun hy => ⟨⟨y, hH hy⟩, hy, rfl⟩⟩
        rw [him, hcomm] at hmap
        have ha' : a.1 ∈ (Subgroup.map H.subtype
            ⁅(alternatingGroup (Fin m)).subgroupOf H,
              (alternatingGroup (Fin m)).subgroupOf H⁆) := hmap.symm ▸ ha
        obtain ⟨z, hz, hza⟩ := ha'
        exact (Subtype.ext hza) ▸ hz
    intro x hx
    have hx' : x ∈ ⁅(alternatingGroup (Fin m)).subgroupOf H,
        (alternatingGroup (Fin m)).subgroupOf H⁆ := by rw [hcomm_sub]; exact hx
    exact Subgroup.commutator_mono ih ih hx'

/-- Theorem 1.3 (`O2_GiantCoreTree.md`): for every `H ≤ Perm (Fin d)` (`1 ≤ d`) and `k : ℕ`,
`[H : derivedSeries H k] ≤ 6 ^ (d - 1)` (unconditional, CFSG-free). -/
theorem derivedSeries_index_le (hPS : PraegerSaxl1980) :
    ∀ (d : ℕ), 1 ≤ d → ∀ (H : Subgroup (Perm (Fin d))) (k : ℕ),
      (Subgroup.derivedSeries H k).index ≤ 6 ^ (d - 1) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with | _ d ih =>
  intro hd1 H k
  by_cases hd4 : d ≤ 4
  · exact derivedSeries_index_small hd1 hd4 H k
  · have hd5 : 5 ≤ d := by omega
    by_cases hprim : MulAction.IsPreprimitive H (Fin d)
    · by_cases hgiant : alternatingGroup (Fin d) ≤ H
      · have hds := base_alt_le_derivedSeries hd5 hgiant k
        have hrel_le : (Subgroup.derivedSeries H k).index ≤
            (alternatingGroup (Fin d)).relIndex H := by
          have h1 := Subgroup.index_mul_card (Subgroup.derivedSeries H k)
          have h2 := Subgroup.index_mul_card ((alternatingGroup (Fin d)).subgroupOf H)
          have h3 := Subgroup.card_le_of_le hds
          have hpos : 0 < Nat.card ↥((alternatingGroup (Fin d)).subgroupOf H) := Nat.card_pos
          by_contra hlt; push Not at hlt
          have hm : (alternatingGroup (Fin d)).relIndex H *
              Nat.card ↥((alternatingGroup (Fin d)).subgroupOf H) <
              (Subgroup.derivedSeries H k).index * Nat.card ↥(Subgroup.derivedSeries H k) :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hpos) (Nat.mul_le_mul_left _ h3)
          change ((alternatingGroup (Fin d)).subgroupOf H).index * _ < _ at hm
          rw [h1, h2] at hm; exact lt_irrefl _ hm
        have hrel_alt : (alternatingGroup (Fin d)).relIndex H ≤ 2 := by
          let sgnH : H →* ℤˣ := Equiv.Perm.sign.comp H.subtype
          have hker_eq : sgnH.ker = (alternatingGroup (Fin d)).subgroupOf H := by
            ext x
            change Equiv.Perm.sign x.1 = 1 ↔ x ∈ (alternatingGroup (Fin d)).subgroupOf H
            rw [Subgroup.mem_subgroupOf, Equiv.Perm.mem_alternatingGroup]
          have hidx_ker : sgnH.ker.index = Nat.card ↥sgnH.range :=
            Nat.card_congr (QuotientGroup.quotientKerEquivRange sgnH).toEquiv
          have hcard_range : Nat.card ↥sgnH.range ≤ 2 := by
            have h1 := Subgroup.card_le_of_le (show sgnH.range ≤ ⊤ from le_top)
            have h2 : Nat.card (⊤ : Subgroup ℤˣ) = 2 := by
              rw [Nat.card_congr (Subgroup.topEquiv (G := ℤˣ)).toEquiv, Nat.card_eq_fintype_card]
              decide
            exact h1.trans h2.le
          have hrel_eq : (alternatingGroup (Fin d)).relIndex H = sgnH.ker.index := by
            rw [hker_eq]; rfl
          rw [hrel_eq, hidx_ker]
          exact hcard_range
        have h2_le : 2 ≤ 6 ^ (d - 1) := by
          have : 6 ^ 1 ≤ 6 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        exact hrel_le.trans (hrel_alt.trans h2_le)
      · have hcard : Nat.card ↥H < 4 ^ d := by
          simpa [Fintype.card_fin] using hPS (Fin d) H (by simpa using hd1) hprim hgiant
        have hidx_H : (Subgroup.derivedSeries H k).index ≤ Nat.card ↥H := by
          have hm := Subgroup.index_mul_card (Subgroup.derivedSeries H k)
          have hpos : 0 < Nat.card ↥(Subgroup.derivedSeries H k) := Nat.card_pos
          nlinarith only [hm, hpos]
        exact hidx_H.trans (hcard.le.trans (four_pow_le_six_pow_sub hd5))
    · by_cases htrans : MulAction.IsPretransitive H (Fin d)
      · have hnot_triv : ∃ B : Set (Fin d), MulAction.IsBlock H B ∧ ¬ MulAction.IsTrivialBlock B := by
          by_contra hall
          push Not at hall
          exact hprim ⟨fun hB => hall _ hB⟩
        obtain ⟨B, hB, hnt⟩ := hnot_triv
        unfold MulAction.IsTrivialBlock at hnt
        rw [not_or] at hnt
        obtain ⟨hnot_sub, hne_univ⟩ := hnt
        have hBne : B.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
          exact hnot_sub Set.subsingleton_empty
        obtain ⟨x₀, hx₀⟩ := hBne
        have hB_gt1 : 1 < B.toFinset.card := by
          by_contra hle; push Not at hle
          exact hnot_sub fun a ha b hb =>
            Finset.card_le_one.1 hle a (Set.mem_toFinset.2 ha) b (Set.mem_toFinset.2 hb)
        have hB_lt : B.toFinset.card < d := by
          by_contra hge; push Not at hge
          have hcard_eq : B.toFinset.card = Fintype.card (Fin d) :=
            le_antisymm (Finset.card_le_univ _) (by simpa using hge)
          have htop : B.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_eq
          apply hne_univ; ext x; simp only [Set.mem_univ, iff_true]
          exact Set.mem_toFinset.1 (htop ▸ Finset.mem_univ x)
        let T : Finset (Finset (Fin d)) :=
          Finset.univ.image fun g : H => B.toFinset.image (fun x => g.1 x)
        have hT_nonempty : ∀ S ∈ T, S.Nonempty := fun S hS => by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hS
          exact ⟨g.1 x₀, Finset.mem_image.2 ⟨x₀, Set.mem_toFinset.2 hx₀, rfl⟩⟩
        have hT_card_eq : ∀ S ∈ T, S.card = B.toFinset.card := fun S hS => by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hS
          exact Finset.card_image_of_injective _ g.1.injective
        have hT_cov : ∀ x : Fin d, ∃ S ∈ T, x ∈ S := fun x => by
          obtain ⟨g, hgx⟩ := MulAction.exists_smul_eq H x₀ x
          refine ⟨B.toFinset.image (fun y => g.1 y), Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩, ?_⟩
          exact Finset.mem_image.2 ⟨x₀, Set.mem_toFinset.2 hx₀, hgx⟩
        have hT_disj : (T : Set (Finset (Fin d))).PairwiseDisjoint id := fun S₁ hS₁ S₂ hS₂ hne => by
          obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.1 hS₁
          obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.1 hS₂
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨y₁, hy₁, hyx₁⟩ := Finset.mem_image.1 hx₁
          obtain ⟨y₂, hy₂, hyx₂⟩ := Finset.mem_image.1 hx₂
          have hm1 : x ∈ (g₁ • B : Set (Fin d)) := ⟨y₁, Set.mem_toFinset.1 hy₁, hyx₁⟩
          have hm2 : x ∈ (g₂ • B : Set (Fin d)) := ⟨y₂, Set.mem_toFinset.1 hy₂, hyx₂⟩
          have hset_eq : (g₁ • B : Set (Fin d)) = g₂ • B := by
            by_contra hns
            exact Set.disjoint_left.1 (hB hns) hm1 hm2
          apply hne
          ext z
          simp only [Finset.mem_image, Set.mem_toFinset]
          change z ∈ (g₁ • B : Set (Fin d)) ↔ z ∈ (g₂ • B : Set (Fin d))
          rw [hset_eq]
        have hT_sum : (T.toList.map fun S => S.card).sum = d := by
          have hsum1 : T.sum Finset.card = (T.biUnion id).card :=
            (Finset.card_biUnion hT_disj).symm
          have hbiu : T.biUnion id = Finset.univ := by
            ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
            exact hT_cov x
          rw [hbiu, Finset.card_univ, Fintype.card_fin] at hsum1
          have hls : (T.toList.map fun S => S.card).sum = T.sum Finset.card := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
          exact hls.trans hsum1
        have hT_sum_gt : 1 ≤ T.card := by
          have h1 : B.toFinset ∈ T := Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp⟩
          exact Finset.card_pos.2 ⟨B.toFinset, h1⟩
        have hT_lt : T.card < d := by
          have hls : (T.toList.map fun S => S.card).sum = T.sum Finset.card := by
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
          have hprod : T.sum Finset.card = d := hls.symm.trans hT_sum
          have hconst : T.sum Finset.card = T.card * B.toFinset.card := by
            rw [Finset.sum_congr rfl fun S hS => hT_card_eq S hS, Finset.sum_const, smul_eq_mul]
          have h2le : T.card * 2 ≤ T.card * B.toFinset.card := Nat.mul_le_mul_left _ hB_gt1
          omega
        have hT_act : ∀ (h : H) (S : Finset (Fin d)), S ∈ T →
            S.image (fun x => h.1 x) ∈ T := fun h S hS => by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hS
          refine Finset.mem_image.2 ⟨h * g, Finset.mem_univ _, ?_⟩
          ext z; simp [Finset.mem_image]
        let eT : { S : Finset (Fin d) // S ∈ T } ≃ Fin T.card :=
          (Fintype.equivFin _).trans (finCongr (Fintype.card_coe T))
        let φTop : H →* Perm (Fin T.card) :=
          { toFun := fun h => Equiv.permCongr eT
              { toFun := fun S => ⟨S.1.image (fun x => h.1 x), hT_act h S.1 S.2⟩
                invFun := fun S => ⟨S.1.image (fun x => h.1⁻¹ x), hT_act h⁻¹ S.1 S.2⟩
                left_inv := fun S => Subtype.ext (by ext z; simp)
                right_inv := fun S => Subtype.ext (by ext z; simp) }
            map_one' := by apply Equiv.Perm.ext; intro i; simp [Equiv.permCongr_apply]
            map_mul' := fun h₁ h₂ => by
              apply Equiv.Perm.ext; intro i
              simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
              apply congrArg eT; apply Subtype.ext; ext z; simp [Finset.mem_image] }
        have hle_top := derivedSeries_index_le_of_hom φTop.rangeRestrict
          (fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩) k
        have hker_eq : φTop.rangeRestrict.ker = φTop.ker := by
          ext x; simp [MonoidHom.mem_ker]
        have hQ_top : (Subgroup.derivedSeries φTop.range k).index ≤ 6 ^ (T.card - 1) :=
          ih T.card hT_lt hT_sum_gt φTop.range k
        let K₀ := (φTop.ker).map H.subtype
        have hK₀_stab : ∀ m ∈ K₀, ∀ S ∈ T.toList, ∀ x ∈ S, m x ∈ S := by
          rintro m ⟨z, hz, rfl⟩ S hS x hx
          have hST : S ∈ T := Finset.mem_toList.1 hS
          have hz1 : φTop z = 1 := hz
          have hS_eq := congrArg (fun p : Perm (Fin T.card) => (eT.symm (p (eT ⟨S, hST⟩))).1) hz1
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.one_apply,
            φTop, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk] at hS_eq
          rw [← hS_eq]
          exact Finset.mem_image.2 ⟨x, hx, rfl⟩
        have hker_iso : (Subgroup.derivedSeries (↥φTop.rangeRestrict.ker) k).index =
            (Subgroup.derivedSeries K₀ k).index := by
          let e : ↥φTop.rangeRestrict.ker ≃* ↥K₀ :=
            { toFun := fun x => ⟨x.1.1, x.1, hker_eq ▸ x.2, rfl⟩
              invFun := fun y =>
                ⟨⟨y.1, by obtain ⟨z, _, hzy⟩ := y.2; exact hzy ▸ z.2⟩,
                  by
                    rw [hker_eq]
                    obtain ⟨z, hz, hzy⟩ := y.2
                    have hze : z = ⟨y.1, hzy ▸ z.2⟩ := Subtype.ext hzy
                    exact hze ▸ hz⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl
              map_mul' := fun _ _ => rfl }
          exact mulEquiv_quotient_index_eq e _ _ (slpBase_derivedSeries_map_mulEquiv e k)
        have hK₀_bot := derivedSeries_index_filter_le ih T.toList K₀
          (fun S hS => by rw [hT_card_eq S (Finset.mem_toList.1 hS)]; exact hB_lt)
          hK₀_stab
          (fun _ _ x hx => by obtain ⟨S, hST, hxS⟩ := hT_cov x; exfalso; exact hx S (Finset.mem_toList.2 hST) hxS)
          k
        have hsum_sub : (T.toList.map fun S => S.card - 1).sum = d - T.card := by
          have haux : ∀ L : List (Finset (Fin d)), (∀ S ∈ L, 1 ≤ S.card) →
              (L.map fun S => S.card - 1).sum + L.length = (L.map Finset.card).sum := by
            intro L; induction L with
            | nil => intro _; simp
            | cons S Ls ihs =>
              intro h1
              have hs1 : 1 ≤ S.card := h1 S List.mem_cons_self
              have hls := ihs fun x hx => h1 x (List.mem_cons_of_mem _ hx)
              simp only [List.map_cons, List.sum_cons, List.length_cons] at hls ⊢
              omega
          have h1 : ∀ S ∈ T.toList, 1 ≤ S.card := fun S hS =>
            Finset.card_pos.2 (hT_nonempty S (Finset.mem_toList.1 hS))
          have htot := haux T.toList h1
          rw [hT_sum, Finset.length_toList] at htot
          omega
        have hexp_eq : (T.card - 1) + (T.toList.map fun S => S.card - 1).sum = d - 1 := by
          rw [hsum_sub]; omega
        calc (Subgroup.derivedSeries H k).index
            ≤ (Subgroup.derivedSeries φTop.range k).index * (Subgroup.derivedSeries K₀ k).index := by
              rw [← hker_iso]; exact hle_top
          _ ≤ 6 ^ (T.card - 1) * 6 ^ (T.toList.map fun S => S.card - 1).sum :=
              Nat.mul_le_mul hQ_top hK₀_bot
          _ = 6 ^ ((T.card - 1) + (T.toList.map fun S => S.card - 1).sum) := (pow_add _ _ _).symm
          _ = 6 ^ (d - 1) := by rw [hexp_eq]
      · have hnot_t : ∃ x y : Fin d, ∀ h ∈ H, h x ≠ y := by
          by_contra hall
          push Not at hall
          exact htrans ⟨fun x y => by obtain ⟨h, hh, hxy⟩ := hall x y; exact ⟨⟨h, hh⟩, hxy⟩⟩
        obtain ⟨x₀, y₀, hno⟩ := hnot_t
        let O₁ : Finset (Fin d) := Finset.univ.filter fun y => ∃ h ∈ H, h x₀ = y
        let O₂ : Finset (Fin d) := O₁ᶜ
        have hx₀_O₁ : x₀ ∈ O₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨1, H.one_mem, rfl⟩⟩
        have hy₀_O₂ : y₀ ∈ O₂ := by
          simp only [O₂, Finset.mem_compl, O₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact not_exists.2 fun h => not_and.2 (fun hh => hno h hh)
        have hO₁_1 : 1 ≤ O₁.card := Finset.card_pos.2 ⟨x₀, hx₀_O₁⟩
        have hO₂_1 : 1 ≤ O₂.card := Finset.card_pos.2 ⟨y₀, hy₀_O₂⟩
        have hO_sum : O₁.card + O₂.card = d := by
          simp [O₂, Fintype.card_fin]
        have hO₁_lt : O₁.card < d := by omega
        have hO₂_lt : O₂.card < d := by omega
        have hO_stab : ∀ h ∈ H, ∀ S ∈ [O₁, O₂], ∀ x ∈ S, h x ∈ S := by
          intro h hh S hS x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
          rcases hS with rfl | rfl
          · obtain ⟨g, hg, rfl⟩ := (Finset.mem_filter.1 hx).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h * g, H.mul_mem hh hg, rfl⟩
          · simp only [O₂, Finset.mem_compl, O₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rintro ⟨g, hg, hgx⟩
            apply hx
            exact ⟨h⁻¹ * g, H.mul_mem (H.inv_mem hh) hg, by
              change h⁻¹ (g x₀) = x; rw [hgx]; exact h.symm_apply_apply x⟩
        have hO_cov : ∀ (h : Perm (Fin d)), h ∈ H → ∀ x : Fin d, (∀ S ∈ [O₁, O₂], x ∉ S) → h x = x := by
          intro _ _ x hx
          exfalso
          by_cases hx1 : x ∈ O₁
          · exact hx O₁ List.mem_cons_self hx1
          · exact hx O₂ (List.mem_cons_of_mem _ List.mem_cons_self) (Finset.mem_compl.2 hx1)
        have hres := derivedSeries_index_filter_le ih [O₁, O₂] H
          (fun S hS => by rcases List.mem_cons.1 hS with rfl | hS <;> [exact hO₁_lt;
            exact (List.mem_singleton.1 hS) ▸ hO₂_lt])
          hO_stab hO_cov k
        have hexp : ([O₁, O₂].map fun S => S.card - 1).sum ≤ d - 1 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
        exact hres.trans (Nat.pow_le_pow_right (by omega) hexp)

/-- Theorem 1.3 corollary: any normal subgroup `G <| H ≤ Perm (Fin d)` (`1 ≤ d`) containing
`derivedSeries H k` satisfies `[H : G] ≤ 6 ^ (d - 1)`. -/
theorem solvable_residual_relIndex_le (hPS : PraegerSaxl1980) {d : ℕ} (hd : 1 ≤ d)
    {H G : Subgroup (Perm (Fin d))} (_hGH : G ≤ H)
    (hDS : ∃ k : ℕ, Subgroup.derivedSeries H k ≤ G.subgroupOf H) :
    G.relIndex H ≤ 6 ^ (d - 1) := by
  obtain ⟨k, hk⟩ := hDS
  have hle : G.relIndex H ≤ (Subgroup.derivedSeries H k).index := by
    change (G.subgroupOf H).index ≤ (Subgroup.derivedSeries H k).index
    have h1 := Subgroup.index_mul_card (G.subgroupOf H)
    have h2 := Subgroup.index_mul_card (Subgroup.derivedSeries H k)
    have h3 := Subgroup.card_le_of_le hk
    have hpos : 0 < Nat.card ↥(Subgroup.derivedSeries H k) := Nat.card_pos
    nlinarith only [h1, h2, h3, hpos]
  exact hle.trans (derivedSeries_index_le hPS d hd H k)

end SolvableResidualIndex


/-! ## 2. Output Invariant & Descent / Measure Helpers -/

section DescentAndArithmetic

/-- Parameterized output invariant for `ConstructInv` (`coef = 6` at perfect level `G`,
`coef = 36` after Step 1 symmetrization `H -> G = H^infty`). -/
def ConstructInvSpecOut (coef : ℕ) (f : ℤ[X]) (ℓ : Labelling f) (M_amb : ℕ)
    (hGens k1Gens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
    (z : SLP f.natDegree) : Prop :=
  z.WellFormed ∧
  z.VarsIn pts ∧
  z.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) ∧
  z.gates.length + 3 ≤ 100 * pts.length * coef ^ pts.length * (f.natDegree + 2) ∧
  z.deg ≤ 100 * pts.length * coef ^ pts.length * (f.natDegree + 2) ∧
  (∀ h ∈ genGroup hGens, slpVal ℓ (z.relabel h) = slpVal ℓ z ↔ h ∈ genGroup k1Gens)

/-- Every subgroup `M₁` of index `m` in `G` with `G ≃* A_m` (`5 ≤ m`) is maximal in `G`. -/
theorem constructInv_sub_maximal_in_alt {m : ℕ} (hm : 5 ≤ m) {G : Type*} [Group G] [Finite G]
    (hAG : Nonempty (G ≃* alternatingGroup (Fin m)))
    {M₁ W : Subgroup G} (hM₁_idx : M₁.index = m) (hMW : M₁ ≤ W) :
    W = M₁ ∨ W = ⊤ := by
  classical
  rcases hAG with ⟨e⟩
  let W' : Subgroup (alternatingGroup (Fin m)) := W.map e.toMonoidHom
  let M' : Subgroup (alternatingGroup (Fin m)) := M₁.map e.toMonoidHom
  have hM'_idx : M'.index = m :=
    (mulEquiv_quotient_index_eq e M₁ M' rfl).symm.trans hM₁_idx
  by_cases htop : W' = ⊤
  · right; ext g; simp only [Subgroup.mem_top, iff_true]
    obtain ⟨w, _, hwe⟩ := htop ▸ Subgroup.mem_top (e g); rwa [← e.injective hwe]
  · left
    have hge : m ≤ W'.index := alt_no_proper_sub_index_lt hm W' htop
    have hMW' : M' ≤ W' := Subgroup.map_mono hMW
    have hcard_eq : Nat.card ↥M' = Nat.card ↥W' := by
      have hm1 := Subgroup.index_mul_card M'
      have hm2 := Subgroup.index_mul_card W'
      have hcard_le : Nat.card ↥M' ≤ Nat.card ↥W' := Subgroup.card_le_of_le hMW'
      rw [hM'_idx] at hm1
      by_contra hne
      have hlt : Nat.card ↥M' < Nat.card ↥W' := lt_of_le_of_ne hcard_le hne
      have hpos : 0 < W'.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hmul : m * Nat.card ↥M' < W'.index * Nat.card ↥W' :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hge) (Nat.mul_lt_mul_of_pos_left hlt hpos)
      rw [hm1, hm2] at hmul
      exact lt_irrefl _ hmul
    have hM'_eq_W' : M' = W' := Subgroup.eq_of_le_of_card_ge hMW' hcard_eq.symm.le
    apply le_antisymm _ hMW
    intro w hw
    have hw' : e w ∈ M' := hM'_eq_W'.symm ▸ (⟨w, hw, rfl⟩ : e w ∈ W')
    obtain ⟨u, hu, hue⟩ := hw'
    rwa [← e.injective hue]

/-- Any subgroup `K₁ ≤ H` of index `m` (`5 ≤ m`) containing `ker φ` where
`A_m ≤ φ.range ≤ S_m` is maximal in `H`. -/
theorem constructInv_sub_maximal_in_giantQuot {m : ℕ} (hm : 5 ≤ m) {H : Type*} [Group H] [Finite H]
    (φ : H →* Perm (Fin m)) (hAlt_le : alternatingGroup (Fin m) ≤ φ.range)
    (K₁ : Subgroup H) (hKer : φ.ker ≤ K₁) (hK₁_idx : K₁.index = m) :
    ∀ W : Subgroup H, K₁ ≤ W → W = K₁ ∨ W = ⊤ := by
  classical
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  let U : Subgroup φ.range := (K₁.map φ).subgroupOf φ.range
  have hU_idx : U.index = m := by
    have hbij : Function.Bijective (Quotient.lift (fun h : H => QuotientGroup.mk (⟨φ h, h, rfl⟩ : φ.range) :
        H → φ.range ⧸ U) fun a b hab => by
          apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
          have h1 : a⁻¹ * b ∈ K₁ := QuotientGroup.leftRel_apply.1 hab
          exact ⟨a⁻¹ * b, h1, by simp [map_mul, map_inv]⟩) := by
      refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
      · induction q₁ using Quotient.inductionOn' with | _ a =>
        induction q₂ using Quotient.inductionOn' with | _ b =>
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        have hq : ((⟨φ a, a, rfl⟩ : φ.range)⁻¹ * ⟨φ b, b, rfl⟩) ∈ U := QuotientGroup.eq.1 h
        obtain ⟨k, hk, hke⟩ := hq
        have hke' : φ k = φ (a⁻¹ * b) := by simpa [map_mul, map_inv] using hke
        have hker_mem : k⁻¹ * (a⁻¹ * b) ∈ φ.ker := by
          change φ (k⁻¹ * (a⁻¹ * b)) = 1; rw [map_mul, map_inv, hke', inv_mul_cancel]
        have heq : a⁻¹ * b = k * (k⁻¹ * (a⁻¹ * b)) := by group
        rw [heq]; exact K₁.mul_mem hk (hKer hker_mem)
      · induction q using Quotient.inductionOn' with | _ y =>
        rcases y.2 with ⟨a, ha⟩
        exact ⟨QuotientGroup.mk a, congrArg QuotientGroup.mk (Subtype.ext ha)⟩
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans hK₁_idx
  intro W hKW
  by_cases hW_top : W = ⊤
  · exact Or.inr hW_top
  · left
    let VW : Subgroup φ.range := (W.map φ).subgroupOf φ.range
    have hUV : U ≤ VW := fun x ⟨y, hy, hyx⟩ => ⟨y, hKW hy, hyx⟩
    have hVW_ne : VW ≠ ⊤ := fun htop => hW_top (le_antisymm le_top fun h _ => by
      have hm : (⟨φ h, h, rfl⟩ : φ.range) ∈ VW := htop ▸ Subgroup.mem_top _
      obtain ⟨w, hw, hwe⟩ := hm
      have hk : w⁻¹ * h ∈ φ.ker := by
        change φ (w⁻¹ * h) = 1
        have hv : φ w = φ h := hwe
        rw [map_mul, map_inv, hv, inv_mul_cancel]
      have heq : h = w * (w⁻¹ * h) := by group
      rw [heq]; exact W.mul_mem hw (hKW (hKer hk)))
    have hVW_idx : m ≤ VW.index := by
      rcases alt_le_subgroup_cases (by omega : 2 ≤ m) hAlt_le with hA | hT
      · let e : φ.range ≃* alternatingGroup (Fin m) := MulEquiv.subgroupCongr hA
        have hne : VW.map e.toMonoidHom ≠ ⊤ := fun ht => hVW_ne (by
          ext x; simp only [Subgroup.mem_top, iff_true]
          obtain ⟨v, hv, hve⟩ := ht ▸ Subgroup.mem_top (e x)
          rwa [← e.injective hve])
        have hge := alt_no_proper_sub_index_lt hm (VW.map e.toMonoidHom) hne
        have heq : VW.index = (VW.map e.toMonoidHom).index :=
          mulEquiv_quotient_index_eq e VW _ rfl
        exact heq ▸ hge
      · let V_amb : Subgroup (Perm (Fin m)) := VW.map φ.range.subtype
        have hV_ne : V_amb ≠ ⊤ := fun ht => hVW_ne (by
          ext x; simp only [Subgroup.mem_top, iff_true]
          obtain ⟨v, hv, hve⟩ := ht ▸ Subgroup.mem_top x.1
          rwa [← Subtype.ext hve])
        let VA : Subgroup (alternatingGroup (Fin m)) := V_amb.comap (alternatingGroup (Fin m)).subtype
        have hVA_ne : VA ≠ ⊤ := by
          intro ht
          have hA_le : alternatingGroup (Fin m) ≤ V_amb := fun g hg => by
            have h1 : (⟨g, hg⟩ : alternatingGroup (Fin m)) ∈ VA := ht ▸ Subgroup.mem_top _
            exact h1
          have hidx_v : V_amb.index ≤ 2 := by
            have h1 := Subgroup.index_mul_card V_amb
            have hA2 := two_mul_nat_card_alternatingGroup (α := Fin m)
            have hP : Nat.card (Perm (Fin m)) = m.factorial := by
              rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
            have hc : Nat.card ↥(alternatingGroup (Fin m)) ≤ Nat.card ↥V_amb :=
              Subgroup.card_le_of_le hA_le
            have hpos : 0 < Nat.card ↥V_amb := Nat.card_pos
            nlinarith only [h1, hA2, hP, hc, hpos]
          have hV_idx2 : V_amb.index = 2 := by
            have hpos : 0 < V_amb.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
            have hne1 : V_amb.index ≠ 1 := fun h1 => hV_ne (Subgroup.index_eq_one.1 h1)
            omega
          have hV_eqA : V_amb = alternatingGroup (Fin m) := by
            have hc : Nat.card ↥(alternatingGroup (Fin m)) = Nat.card ↥V_amb := by
              have h1 := Subgroup.index_mul_card V_amb
              have hA2 := two_mul_nat_card_alternatingGroup (α := Fin m)
              have hP : Nat.card (Perm (Fin m)) = m.factorial := by
                rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
              rw [hV_idx2, hP] at h1; omega
            exact (Subgroup.eq_of_le_of_card_ge hA_le hc.symm.le).symm
          have hU_amb_le : U.map φ.range.subtype ≤ alternatingGroup (Fin m) :=
            hV_eqA ▸ Subgroup.map_mono hUV
          let UA : Subgroup (alternatingGroup (Fin m)) :=
            (U.map φ.range.subtype).comap (alternatingGroup (Fin m)).subtype
          have hUA_ne : UA ≠ ⊤ := fun htA => by
            have hA_eq : U.map φ.range.subtype = alternatingGroup (Fin m) := by
              refine le_antisymm hU_amb_le fun g hg => ?_
              have h1 : (⟨g, hg⟩ : alternatingGroup (Fin m)) ∈ UA := htA ▸ Subgroup.mem_top _
              exact h1
            have hU_idx2 : U.index = 2 := by
              have hc : Nat.card ↥U = Nat.card ↥(U.map φ.range.subtype) :=
                (card_map_subtype_eq φ.range U).symm
              have htop_c : Nat.card ↥φ.range = m.factorial := by
                rw [hT]; rw [Nat.card_congr (Subgroup.topEquiv (G := Perm (Fin m))).toEquiv,
                  Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
              have h1 := Subgroup.index_mul_card U
              have hA2 := two_mul_nat_card_alternatingGroup (α := Fin m)
              have hP : Nat.card (Perm (Fin m)) = m.factorial := by
                rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
              rw [hA_eq] at hc; rw [hc, htop_c] at h1
              exact Nat.eq_of_mul_eq_mul_right (by simpa [Fintype.card_fin] using (Nat.card_pos : 0 < Nat.card ↥(alternatingGroup (Fin m))))
                (h1.trans (hP ▸ hA2).symm)
            omega
          have hge_A := alt_no_proper_sub_index_lt hm UA hUA_ne
          have hU_card : Nat.card ↥U = Nat.card ↥UA := by
            have h1 := (card_map_subtype_eq φ.range U).symm
            have h2 := (card_map_subtype_eq (alternatingGroup (Fin m)) UA).symm
            have h_eq : UA.map (alternatingGroup (Fin m)).subtype = U.map φ.range.subtype := by
              ext g; simp only [UA, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
              exact ⟨fun ⟨x, hx, hxe⟩ => hxe ▸ hx, fun hg => ⟨⟨g, hU_amb_le hg⟩, hg, rfl⟩⟩
            rw [h1, ← h_eq, ← h2]
          have h1 := Subgroup.index_mul_card U
          have h2 := Subgroup.index_mul_card UA
          have htop_c : Nat.card ↥φ.range = m.factorial := by
            rw [hT]; rw [Nat.card_congr (Subgroup.topEquiv (G := Perm (Fin m))).toEquiv,
              Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
          have hA2 := two_mul_nat_card_alternatingGroup (α := Fin m)
          have hP : Nat.card (Perm (Fin m)) = m.factorial := by
            rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
          rw [hU_idx, htop_c] at h1; rw [← hU_card] at h2
          have hposU : 0 < Nat.card ↥U := Nat.card_pos
          have h2m : 2 * UA.index * Nat.card ↥U = m * Nat.card ↥U := by
            calc 2 * UA.index * Nat.card ↥U = 2 * (UA.index * Nat.card ↥U) := by ring
              _ = 2 * Nat.card ↥(alternatingGroup (Fin m)) := by rw [h2]
              _ = m.factorial := by rw [hA2, hP]
              _ = m * Nat.card ↥U := h1.symm
          have h2eq : 2 * UA.index = m := Nat.eq_of_mul_eq_mul_right hposU h2m
          omega
        have hVA_ge := alt_no_proper_sub_index_lt hm VA hVA_ne
        have hVA_idx_le : VA.index ≤ V_amb.index := by
          let f : alternatingGroup (Fin m) ⧸ VA → Perm (Fin m) ⧸ V_amb :=
            Quotient.lift (fun g : alternatingGroup (Fin m) => QuotientGroup.mk g.1) fun a b hab => by
              apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
              have h1 : a⁻¹ * b ∈ VA := QuotientGroup.leftRel_apply.1 hab
              exact h1
          have hinj : Function.Injective f := fun q₁ q₂ h => by
            induction q₁ using Quotient.inductionOn with | h a =>
            induction q₂ using Quotient.inductionOn with | h b =>
            change QuotientGroup.mk a.1 = QuotientGroup.mk b.1 at h
            apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
            exact (@QuotientGroup.eq (Perm (Fin m)) _ V_amb a.1 b.1).1 h
          exact Nat.card_le_card_of_injective f hinj
        have hVW_eq_amb : VW.index = V_amb.index := by
          have h1 := Subgroup.index_mul_card VW
          have h2 := Subgroup.index_mul_card V_amb
          have hc : Nat.card ↥VW = Nat.card ↥V_amb :=
            (card_map_subtype_eq φ.range VW).symm
          have htc : Nat.card ↥φ.range = Nat.card (Perm (Fin m)) := by
            rw [hT]; exact Nat.card_congr (Subgroup.topEquiv (G := Perm (Fin m))).toEquiv
          rw [hc, htc] at h1
          have hpos : 0 < Nat.card ↥V_amb := Nat.card_pos
          exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
        omega
    have hU_eq_VW : U = VW := by
      have hc : Nat.card ↥U = Nat.card ↥VW := by
        have h1 := Subgroup.index_mul_card U; have h2 := Subgroup.index_mul_card VW
        have hle := Subgroup.card_le_of_le hUV
        rw [hU_idx] at h1
        by_contra hne
        have hlt : Nat.card ↥U < Nat.card ↥VW := lt_of_le_of_ne hle hne
        have hpos : 0 < VW.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hmul : m * Nat.card ↥U < VW.index * Nat.card ↥VW :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hVW_idx) (Nat.mul_lt_mul_of_pos_left hlt hpos)
        rw [h1, h2] at hmul
        exact lt_irrefl _ hmul
      exact Subgroup.eq_of_le_of_card_ge hUV hc.symm.le
    apply le_antisymm _ hKW
    intro w hw
    have hm : (⟨φ w, w, rfl⟩ : φ.range) ∈ U := hU_eq_VW ▸ ⟨w, hw, rfl⟩
    obtain ⟨k, hk, hke⟩ := hm
    have hker_mem : k⁻¹ * w ∈ φ.ker := by
      change φ (k⁻¹ * w) = 1
      have hv : φ k = φ w := hke
      rw [map_mul, map_inv, hv, inv_mul_cancel]
    have heq : w = k * (k⁻¹ * w) := by group
    rw [heq]; exact K₁.mul_mem hk (hKer hker_mem)

private lemma simple_alt_inf_ker_le {G : Type*} [Group G] {m : ℕ} (hm : 5 ≤ m)
    {k : ℕ} (K : Fin (k + 1) → Subgroup G) (hnorm : ∀ j, (K j).Normal)
    (φ : G →* alternatingGroup (Fin m)) (hφ : Function.Surjective φ)
    (hinf : ⨅ j : Fin (k + 1), K j ≤ φ.ker) :
    ∃ j : Fin (k + 1), K j ≤ φ.ker := by
  classical
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  by_contra hnone
  push Not at hnone
  have hsimpA := alternatingGroup.isSimpleGroup (by simpa using hm : 5 ≤ Nat.card (Fin m))
  have hK_surj : ∀ a : Fin (k + 1), (K a).map φ = ⊤ := fun a => by
    have : ((K a).map φ).Normal := ⟨fun y hy q => by
      rcases hy with ⟨x, hx, rfl⟩; obtain ⟨g, rfl⟩ := hφ q
      exact ⟨g * x * g⁻¹, (hnorm a).conj_mem x hx g, by simp [map_mul, map_inv]⟩⟩
    rcases hsimpA.eq_bot_or_eq_top_of_normal ((K a).map φ) with hbot | htop
    · exfalso; apply hnone a; intro x hx
      have hm : φ x ∈ (K a).map φ := ⟨x, hx, rfl⟩
      rwa [hbot, Subgroup.mem_bot] at hm
    · exact htop
  have hcommA : ⁅(⊤ : Subgroup (alternatingGroup (Fin m))), (⊤ : Subgroup (alternatingGroup (Fin m)))⁆ = ⊤ :=
    commutator_alternatingGroup_eq_top (by simpa using hm)
  have hI_step : ∀ j ≤ k, ∃ I : Subgroup G, I.Normal ∧
      I ≤ (⨅ a : { a : Fin (k + 1) // a.1 ≤ j }, K a.1) ∧ I.map φ = ⊤ := by
    intro j
    induction j with
    | zero =>
      intro _; refine ⟨K ⟨0, Nat.zero_lt_succ _⟩, hnorm _, ?_, hK_surj _⟩
      intro x hx; rw [Subgroup.mem_iInf]; intro ⟨a, ha⟩
      have h_eq : a = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (Nat.le_zero.1 ha)
      exact (congrArg (fun u => x ∈ K u) h_eq).mpr hx
    | succ j ih =>
      intro hj
      obtain ⟨I, hI_norm, hI_le, hI_top⟩ := ih (by omega)
      let a' : Fin (k + 1) := ⟨j + 1, by omega⟩
      have hinf_norm : (I ⊓ K a').Normal :=
        ⟨fun x ⟨hxI, hxK⟩ g => ⟨hI_norm.conj_mem x hxI g, (hnorm a').conj_mem x hxK g⟩⟩
      refine ⟨I ⊓ K a', hinf_norm, ?_, ?_⟩
      · intro x ⟨hxI, hxK⟩; rw [Subgroup.mem_iInf]; intro ⟨a, ha⟩
        rcases Nat.lt_or_eq_of_le ha with hlt | heq
        · exact Subgroup.mem_iInf.1 (hI_le hxI) ⟨a, by omega⟩
        · have h_eq : a = a' := Fin.ext heq
          exact (congrArg (fun u => x ∈ K u) h_eq).mpr hxK
      · have hcomm_le : ⁅I, K a'⁆ ≤ I ⊓ K a' := by
          rw [Subgroup.commutator_le]
          intro x hx y hy
          exact ⟨by simpa [commutatorElement_def, mul_assoc] using I.mul_mem hx (hI_norm.conj_mem x⁻¹ (I.inv_mem hx) y),
            by simpa [commutatorElement_def, mul_assoc] using (K a').mul_mem ((hnorm a').conj_mem y hy x) ((K a').inv_mem hy)⟩
        have hmt : ⁅I, K a'⁆.map φ = ⊤ := by rw [Subgroup.map_commutator, hI_top, hK_surj a', hcommA]
        exact le_antisymm le_top (hmt ▸ Subgroup.map_mono hcomm_le)
  obtain ⟨I, _, hI_le, hI_top⟩ := hI_step k le_rfl
  have hI_bot : I ≤ φ.ker := fun x hx => hinf (Subgroup.mem_iInf.2 fun a =>
    Subgroup.mem_iInf.1 (hI_le hx) ⟨a, by omega⟩)
  have htop_bot : (⊤ : Subgroup (alternatingGroup (Fin m))) = ⊥ :=
    le_antisymm (hI_top ▸ fun y ⟨x, hx, hxy⟩ => hxy ▸ hI_bot hx) bot_le
  have hcard : Nat.card (alternatingGroup (Fin m)) = 1 := by
    have hSub : Subsingleton (alternatingGroup (Fin m)) := ⟨fun a b => by
      have ha : a ∈ (⊥ : Subgroup (alternatingGroup (Fin m))) := htop_bot ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup (alternatingGroup (Fin m))) := htop_bot ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb; rw [ha, hb]⟩
    exact @Nat.card_unique _ _ hSub
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin m)
  have hP : Nat.card (Perm (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hcard, hP] at h2
  have hfac : 120 ≤ m.factorial := by
    calc 120 = Nat.factorial 5 := by decide
      _ ≤ m.factorial := Nat.factorial_le hm
  omega

/-- Orbit descent for `ConstructInv` when `G` is intransitive on `pts`:
if `G ⊓ fixKer (.star pts) ≤ M <| G`, `φ : G →* A_m` (`5 ≤ m`) is surjective with `ker φ = M.subgroupOf G`,
and `os` is a non-empty list of `G`-invariant index lists covering `Fin pts.length`,
then some `o ∈ os` satisfies `G ⊓ fixKer (.star (o.map fun i => pts[i])) ≤ M₁`. -/
theorem intrans_orbit_exists_fixKer {n m : ℕ} (hm : 5 ≤ m)
    {G M₁ M : Subgroup (Perm (Fin n))} {pts : List (Fin n)} (_hpts_nd : pts.Nodup)
    (hMM₁ : M ≤ M₁)
    (hKer : G ⊓ fixKer (.star pts) ≤ M)
    (φ : G →* alternatingGroup (Fin m)) (hφ_surj : Function.Surjective φ)
    (hφ_ker : φ.ker = M.subgroupOf G)
    {os : List (List (Fin pts.length))}
    (hos_ne : os ≠ [])
    (hos_inv : ∀ o ∈ os, ∀ g ∈ G, ∀ i ∈ o, ∃ j ∈ o, g pts[i] = pts[j])
    (hos_cov : ∀ x : Fin pts.length, ∃ o ∈ os, x ∈ o) :
    ∃ o ∈ os, G ⊓ fixKer (.star (o.map fun i => pts[i])) ≤ M₁ := by
  classical
  let k : ℕ := os.length - 1
  have hos_len : k + 1 = os.length := Nat.succ_pred_eq_of_pos (List.length_pos_of_ne_nil hos_ne)
  let oPtsOf : Fin (k + 1) → List (Fin n) := fun a =>
    (os[a.1]'(hos_len ▸ a.isLt)).map fun i => pts[i]
  let K : Fin (k + 1) → Subgroup G := fun a => (G ⊓ fixKer (.star (oPtsOf a))).subgroupOf G
  have hK_norm : ∀ a, (K a).Normal := fun a => ⟨fun x hx g => by
    refine ⟨G.mul_mem (G.mul_mem g.2 x.2) (G.inv_mem g.2), fun y hy => ?_⟩
    rw [RootTree.leaves_star] at hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨j, hj, hgj⟩ := hos_inv _ (List.getElem_mem _) g.1⁻¹ (G.inv_mem g.2) i hi
    have hx_fix : x.1 pts[j] = pts[j] :=
      hx.2 pts[j] (by rw [RootTree.leaves_star]; exact List.mem_map.2 ⟨j, hj, rfl⟩)
    change (g.1 * x.1 * g.1⁻¹) pts[i] = pts[i]
    rw [Perm.mul_apply, Perm.mul_apply, hgj, hx_fix, ← hgj]
    exact g.1.apply_symm_apply pts[i]⟩
  have hinf : ⨅ a : Fin (k + 1), K a ≤ φ.ker := fun x hx => by
    rw [hφ_ker]
    refine hKer ⟨x.2, fun y hy => ?_⟩
    rw [RootTree.leaves_star] at hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    obtain ⟨o, ho_mem, hio⟩ := hos_cov ⟨i, hi⟩
    obtain ⟨a, ha, ha_eq⟩ := List.mem_iff_getElem.1 ho_mem
    have hx_a := Subgroup.mem_iInf.1 hx ⟨a, by omega⟩
    exact hx_a.2 pts[i] (by rw [RootTree.leaves_star]; exact List.mem_map.2 ⟨⟨i, hi⟩, ha_eq ▸ hio, rfl⟩)
  obtain ⟨a, ha_le⟩ := simple_alt_inf_ker_le hm K hK_norm φ hφ_surj hinf
  refine ⟨os[a.1]'(hos_len ▸ a.isLt), List.getElem_mem _, fun g hg => ?_⟩
  have hmem : (⟨g, hg.1⟩ : G) ∈ M.subgroupOf G := hφ_ker ▸ ha_le (show (⟨g, hg.1⟩ : G) ∈ K a from hg)
  exact hMM₁ hmem

/-- Imprimitive Case 2 test: for `M <| G`, surjective `φ : G →* A_m` (`5 ≤ m`) with `ker φ = M.subgroupOf G`,
`M ≤ M₁ ≤ G`, `[G : M₁] = m`, and `φ_top : G →* Perm (Fin d)` with `K_blk := φ_top.ker.map G.subtype`:
1. `K_blk ≤ M₁ ↔ K_blk ≤ M`,
2. `(M₁.subgroupOf G).map φ_top = (⊤ : Subgroup G).map φ_top ↔ ¬ K_blk ≤ M₁`. -/
theorem imprim_surj_iff_not_kblk_le {n d m : ℕ} (hm : 5 ≤ m)
    {G M₁ M : Subgroup (Perm (Fin n))} (_hMG : M ≤ G)
    (hM₁G : M₁ ≤ G) (hMM₁ : M ≤ M₁) (hM₁_idx : M₁.relIndex G = m)
    (φ : G →* alternatingGroup (Fin m)) (hφ_surj : Function.Surjective φ)
    (hφ_ker : φ.ker = M.subgroupOf G)
    (φ_top : G →* Perm (Fin d)) :
    let K_blk : Subgroup (Perm (Fin n)) := φ_top.ker.map G.subtype
    (K_blk ≤ M₁ ↔ K_blk ≤ M) ∧
    ((M₁.subgroupOf G).map φ_top = (⊤ : Subgroup G).map φ_top ↔ ¬ K_blk ≤ M₁) := by
  classical
  intro K_blk
  have hK_norm : (K_blk.subgroupOf G).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hx
    have hy_eq : g * y * g⁻¹ ∈ φ_top.ker := by
      change φ_top (g * y * g⁻¹) = 1
      have hy1 : φ_top y = 1 := hy
      rw [map_mul, map_mul, map_inv, hy1, mul_one, mul_inv_cancel]
    refine ⟨g * y * g⁻¹, hy_eq, ?_⟩
    exact congrArg (fun u : G => (g * u * g⁻¹).1) (Subtype.ext hyx)
  have hK_iff : K_blk ≤ M₁ ↔ K_blk ≤ M := by
    refine ⟨fun hKM₁ => ?_, fun hKM => hKM.trans hMM₁⟩
    by_contra hnot
    have hK_not_ker : ¬ K_blk.subgroupOf G ≤ φ.ker := fun hle => hnot fun k hk => by
      obtain ⟨x, hx, rfl⟩ := hk
      have h1 : x ∈ φ.ker := hle (show x ∈ K_blk.subgroupOf G from ⟨x, hx, rfl⟩)
      have h2 : x ∈ M.subgroupOf G := hφ_ker ▸ h1
      exact h2
    have hsimpA : IsSimpleGroup (alternatingGroup (Fin m)) :=
      alternatingGroup.isSimpleGroup (by simpa using hm)
    have : ((K_blk.subgroupOf G).map φ).Normal := by
      refine ⟨fun y hy q => ?_⟩
      rcases hy with ⟨x, hx, rfl⟩; obtain ⟨g, rfl⟩ := hφ_surj q
      exact ⟨g * x * g⁻¹, hK_norm.conj_mem x hx g, by simp [map_mul, map_inv]⟩
    have hmap_top : (K_blk.subgroupOf G).map φ = ⊤ := by
      rcases hsimpA.eq_bot_or_eq_top_of_normal ((K_blk.subgroupOf G).map φ) with hbot | htop
      · exfalso; apply hK_not_ker; intro x hx
        have hm' : φ x ∈ (K_blk.subgroupOf G).map φ := ⟨x, hx, rfl⟩
        rwa [hbot, Subgroup.mem_bot] at hm'
      · exact htop
    have hM₁_top : (M₁.subgroupOf G).map φ = ⊤ :=
      le_antisymm le_top (hmap_top ▸ Subgroup.map_mono fun x hx =>
        hKM₁ (show x.1 ∈ K_blk from hx))
    have hM₁_eq_G : M₁ = G := by
      apply le_antisymm hM₁G; intro g hg
      have hm' : φ ⟨g, hg⟩ ∈ (M₁.subgroupOf G).map φ := hM₁_top ▸ Subgroup.mem_top _
      obtain ⟨x, hxM₁, hxeq⟩ := hm'
      have hker : x⁻¹ * ⟨g, hg⟩ ∈ M.subgroupOf G := by
        rw [← hφ_ker]; change φ (x⁻¹ * ⟨g, hg⟩) = 1
        rw [map_mul, map_inv, hxeq, inv_mul_cancel]
      have heq : g = x.1 * (x⁻¹ * ⟨g, hg⟩).1 := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
      rw [heq]; exact M₁.mul_mem hxM₁ (hMM₁ hker)
    have hidx1 : M₁.relIndex G = 1 := by
      rw [hM₁_eq_G]; exact Subgroup.relIndex_self G
    omega
  refine ⟨hK_iff, ?_⟩
  constructor
  · intro hsurj hKM₁
    have h1_idx : ((M₁.subgroupOf G).map φ_top).relIndex ((⊤ : Subgroup G).map φ_top) = 1 := by
      rw [hsurj]; exact Subgroup.relIndex_self _
    let U_top : Subgroup φ_top.range := ((M₁.subgroupOf G).map φ_top).subgroupOf φ_top.range
    have hG_top_eq : (⊤ : Subgroup G).map φ_top = φ_top.range := by
      ext y; simp [Subgroup.mem_map]
    have hU_idx1 : U_top.index = 1 := by
      change ((M₁.subgroupOf G).map φ_top).relIndex φ_top.range = 1
      rwa [← hG_top_eq]
    have hbij : Function.Bijective (Quotient.lift (fun g : G => QuotientGroup.mk (⟨φ_top g, g, rfl⟩ : φ_top.range) :
        G → φ_top.range ⧸ U_top) fun a b hab => by
          apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
          exact ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.1 hab, by simp [map_mul, map_inv]⟩) := by
      refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
      · induction q₁ using Quotient.inductionOn' with | _ a =>
        induction q₂ using Quotient.inductionOn' with | _ b =>
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        obtain ⟨u, hu, hue⟩ := QuotientGroup.eq.1 h
        have hke : φ_top u = φ_top (a⁻¹ * b) := by simpa [map_mul, map_inv] using hue
        have hker_in : (u⁻¹ * (a⁻¹ * b)).1 ∈ K_blk := by
          refine ⟨u⁻¹ * (a⁻¹ * b), ?_, rfl⟩
          change φ_top (u⁻¹ * (a⁻¹ * b)) = 1; rw [map_mul, map_inv, hke, inv_mul_cancel]
        have heq : a⁻¹ * b = u * (u⁻¹ * (a⁻¹ * b)) := by group
        rw [heq]; exact (M₁.subgroupOf G).mul_mem hu (hKM₁ hker_in)
      · induction q using Quotient.inductionOn' with | _ y =>
        rcases y.2 with ⟨g, hg⟩; exact ⟨QuotientGroup.mk g, congrArg QuotientGroup.mk (Subtype.ext hg)⟩
    have hidx_eq : M₁.relIndex G = U_top.index := Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [hM₁_idx, hU_idx1] at hidx_eq
    omega
  · intro hnot
    have hK_not_M : ¬ K_blk ≤ M := fun hKM => hnot (hK_iff.2 hKM)
    have hK_not_ker : ¬ K_blk.subgroupOf G ≤ φ.ker := fun hle => hK_not_M fun k hk => by
      obtain ⟨x, hx, rfl⟩ := hk
      have h1 : x ∈ φ.ker := hle (show x ∈ K_blk.subgroupOf G from ⟨x, hx, rfl⟩)
      have h2 : x ∈ M.subgroupOf G := hφ_ker ▸ h1
      exact h2
    have hsimpA : IsSimpleGroup (alternatingGroup (Fin m)) :=
      alternatingGroup.isSimpleGroup (by simpa using hm)
    have : ((K_blk.subgroupOf G).map φ).Normal := by
      refine ⟨fun y hy q => ?_⟩
      rcases hy with ⟨x, hx, rfl⟩; obtain ⟨g, rfl⟩ := hφ_surj q
      exact ⟨g * x * g⁻¹, hK_norm.conj_mem x hx g, by simp [map_mul, map_inv]⟩
    have hmap_top : (K_blk.subgroupOf G).map φ = ⊤ := by
      rcases hsimpA.eq_bot_or_eq_top_of_normal ((K_blk.subgroupOf G).map φ) with hbot | htop
      · exfalso; apply hK_not_ker; intro x hx
        have hm' : φ x ∈ (K_blk.subgroupOf G).map φ := ⟨x, hx, rfl⟩
        rwa [hbot, Subgroup.mem_bot] at hm'
      · exact htop
    apply le_antisymm (Subgroup.map_mono le_top)
    rintro y ⟨g, _, rfl⟩
    have hg_mem : φ g ∈ (K_blk.subgroupOf G).map φ := hmap_top ▸ Subgroup.mem_top _
    obtain ⟨k, hk, hkg⟩ := hg_mem
    have hk_ker : φ_top k = 1 := by
      obtain ⟨z, hz, hzx⟩ := hk
      have hze : z = k := Subtype.ext hzx
      exact hze ▸ hz
    have hdiff_M : k⁻¹ * g ∈ M.subgroupOf G := by
      rw [← hφ_ker]; change φ (k⁻¹ * g) = 1
      rw [map_mul, map_inv, hkg, inv_mul_cancel]
    refine ⟨k⁻¹ * g, hMM₁ hdiff_M, ?_⟩
    rw [map_mul, map_inv, hk_ker, inv_one, one_mul]

/-- Subcase `K_blk ≰ M` descent properties on block `B = b0 :: rest`:
1. `G_B0.relIndex G = B.length`
2. `∀ a ∈ G_B0, ∀ x ∈ M ⊓ G_B0, a * x * a⁻¹ ∈ M ⊓ G_B0`
3. `φ_B0 := φ.comp (Subgroup.inclusion G_B0_le)` is surjective onto `A_m` with `φ_B0.ker = (M ⊓ G_B0).subgroupOf G_B0`
4. `(M₁ ⊓ G_B0).relIndex G_B0 = m`
5. `(M₁ ⊓ G_B0).relIndex M₁ = B.length`
6. `G_B0 ⊓ fixKer (.star b0) ≤ M ⊓ G_B0`. -/
theorem imprim_kblk_not_le_subprops {n m : ℕ} (hm : 5 ≤ m)
    {pts : List (Fin n)} {B : List (List (Fin n))} {b0 : List (Fin n)} {rest : List (List (Fin n))}
    (hB_eq : B = b0 :: rest)
    {G M₁ M : Subgroup (Perm (Fin n))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    (hTrans : ∀ i j : Fin B.length, ∃ g ∈ G, blockPermOf B g i = j)
    (hMG : M ≤ G)
    (hM₁G : M₁ ≤ G) (hMM₁ : M ≤ M₁) (hM₁_idx : M₁.relIndex G = m)
    (hKer : G ⊓ fixKer (.star pts) ≤ M)
    (φ : G →* alternatingGroup (Fin m)) (hφ_surj : Function.Surjective φ)
    (hφ_ker : φ.ker = M.subgroupOf G)
    (hNotK : ¬ (induceOnPtsBlocksHom pts B G hB hGpts).ker.map G.subtype ≤ M) :
    let idx0 : Fin B.length := ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩
    let G_B0 : Subgroup (Perm (Fin n)) :=
      { carrier := { g | g ∈ G ∧ blockPermOf B g idx0 = idx0 }
        one_mem' := ⟨G.one_mem, by
          have := (induceOnPtsBlocksHom pts B G hB hGpts).map_one
          change blockPermOf B 1 = 1 at this; simp [this]⟩
        mul_mem' := fun {a b} ha hb => ⟨G.mul_mem ha.1 hb.1, by
          have := (induceOnPtsBlocksHom pts B G hB hGpts).map_mul ⟨a, ha.1⟩ ⟨b, hb.1⟩
          change blockPermOf B (a * b) = blockPermOf B a * blockPermOf B b at this
          rw [this, Perm.mul_apply, hb.2, ha.2]⟩
        inv_mem' := fun {a} ha => ⟨G.inv_mem ha.1, by
          have := (induceOnPtsBlocksHom pts B G hB hGpts).map_inv ⟨a, ha.1⟩
          change blockPermOf B a⁻¹ = (blockPermOf B a)⁻¹ at this
          rw [this, Perm.inv_def, Equiv.symm_apply_eq]; exact ha.2.symm⟩ }
    let G_B0_le : G_B0 ≤ G := fun _ h => h.1
    let φ_B0 : G_B0 →* alternatingGroup (Fin m) := φ.comp (Subgroup.inclusion G_B0_le)
    G_B0.relIndex G = B.length ∧
    (∀ a ∈ G_B0, ∀ x ∈ M ⊓ G_B0, a * x * a⁻¹ ∈ M ⊓ G_B0) ∧
    (Function.Surjective φ_B0 ∧ φ_B0.ker = (M ⊓ G_B0).subgroupOf G_B0) ∧
    (M₁ ⊓ G_B0).relIndex G_B0 = m ∧
    (M₁ ⊓ G_B0).relIndex M₁ = B.length ∧
    G_B0 ⊓ fixKer (.star b0) ≤ M ⊓ G_B0 := by
  classical
  intro idx0 G_B0 G_B0_le φ_B0
  have hMN : ∀ g ∈ G, ∀ x ∈ M, g * x * g⁻¹ ∈ M := fun g hg x hx => by
    have hx_ker : (⟨x, hMG hx⟩ : G) ∈ φ.ker := hφ_ker ▸ hx
    have hc : (⟨g, hg⟩ * ⟨x, hMG hx⟩ * ⟨g, hg⟩⁻¹ : G) ∈ φ.ker := by
      change φ _ = 1; rw [map_mul, map_mul, map_inv, hx_ker, mul_one, mul_inv_cancel]
    have hc' : (⟨g, hg⟩ * ⟨x, hMG hx⟩ * ⟨g, hg⟩⁻¹ : G) ∈ M.subgroupOf G := hφ_ker ▸ hc
    exact hc'
  let φ_top := induceOnPtsBlocksHom pts B G hB hGpts
  have hbp_mul : ∀ x y, x ∈ G → y ∈ G → blockPermOf B (x * y) = blockPermOf B x * blockPermOf B y :=
    fun x y hx hy => φ_top.map_mul ⟨x, hx⟩ ⟨y, hy⟩
  have hbp_inv : ∀ x, x ∈ G → blockPermOf B x⁻¹ = (blockPermOf B x)⁻¹ :=
    fun x hx => φ_top.map_inv ⟨x, hx⟩
  let K_blk := φ_top.ker.map G.subtype
  have hK_le_B0 : K_blk ≤ G_B0 := by
    rintro k ⟨z, hz, rfl⟩
    refine ⟨z.2, ?_⟩
    have hz1 : blockPermOf B z.1 = 1 := hz
    simp [hz1]
  have hK_norm : (K_blk.subgroupOf G).Normal := ⟨fun x ⟨z, hz, hzx⟩ g =>
    ⟨g * z * g⁻¹, by
      change φ_top (g * z * g⁻¹) = 1
      have hz1 : φ_top z = 1 := hz
      rw [map_mul, map_mul, map_inv, hz1, mul_one, mul_inv_cancel],
      congrArg (fun u : G => (g * u * g⁻¹).1) (Subtype.ext hzx)⟩⟩
  have hK_surj : (K_blk.subgroupOf G).map φ = ⊤ := by
    have hsimpA := alternatingGroup.isSimpleGroup (by simpa using hm : 5 ≤ Nat.card (Fin m))
    have : ((K_blk.subgroupOf G).map φ).Normal := by
      refine ⟨fun y hy q => ?_⟩
      rcases hy with ⟨x, hx, rfl⟩; obtain ⟨g, rfl⟩ := hφ_surj q
      exact ⟨g * x * g⁻¹, hK_norm.conj_mem x hx g, by simp [map_mul, map_inv]⟩
    rcases hsimpA.eq_bot_or_eq_top_of_normal ((K_blk.subgroupOf G).map φ) with hbot | htop
    · exfalso; apply hNotK; rintro k ⟨z, hz, rfl⟩
      have hm' : φ z ∈ (K_blk.subgroupOf G).map φ := ⟨z, ⟨z, hz, rfl⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hm'
      have hzk : z ∈ φ.ker := hm'
      rw [hφ_ker] at hzk; exact hzk
    · exact htop
  have hGB0_idx : G_B0.relIndex G = B.length := by
    let f : G ⧸ G_B0.subgroupOf G → Fin B.length :=
      Quotient.lift (fun g : G => blockPermOf B g.1 idx0) fun a b hab => by
        have h1 : a⁻¹ * b ∈ G_B0.subgroupOf G := QuotientGroup.leftRel_apply.1 hab
        have hfix : blockPermOf B (a.1⁻¹ * b.1) idx0 = idx0 := h1.2
        rw [hbp_mul _ _ (G.inv_mem a.2) b.2, hbp_inv _ a.2, Perm.mul_apply, Perm.inv_def,
          Equiv.symm_apply_eq] at hfix
        exact hfix.symm
    have hbij : Function.Bijective f := by
      refine ⟨fun q₁ q₂ h => ?_, fun j => ?_⟩
      · induction q₁ using Quotient.inductionOn' with | _ a =>
        induction q₂ using Quotient.inductionOn' with | _ b =>
        dsimp only [f] at h
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        refine ⟨(a⁻¹ * b).2, ?_⟩
        change blockPermOf B (a.1⁻¹ * b.1) idx0 = idx0
        rw [hbp_mul _ _ (G.inv_mem a.2) b.2, hbp_inv _ a.2, Perm.mul_apply, Perm.inv_def,
          Equiv.symm_apply_eq]
        exact h.symm
      · obtain ⟨g, hg, hgj⟩ := hTrans idx0 j
        exact ⟨QuotientGroup.mk ⟨g, hg⟩, hgj⟩
    exact Nat.card_congr (Equiv.ofBijective f hbij) |>.trans (Nat.card_fin B.length)
  have hB0_norm : ∀ a ∈ G_B0, ∀ x ∈ M ⊓ G_B0, a * x * a⁻¹ ∈ M ⊓ G_B0 := fun a ha x hx =>
    ⟨hMN a ha.1 x hx.1, G_B0.mul_mem (G_B0.mul_mem ha hx.2) (G_B0.inv_mem ha)⟩
  have hφB0_surj : Function.Surjective φ_B0 := fun q => by
    obtain ⟨k, hk, hkq⟩ := hK_surj ▸ Subgroup.mem_top q
    exact ⟨⟨k.1, hK_le_B0 hk⟩, hkq⟩
  have hφB0_ker : φ_B0.ker = (M ⊓ G_B0).subgroupOf G_B0 := by
    ext x
    change φ ⟨x.1, G_B0_le x.2⟩ = 1 ↔ x.1 ∈ M ∧ x.1 ∈ G_B0
    have hmem : (⟨x.1, G_B0_le x.2⟩ : G) ∈ φ.ker ↔ x.1 ∈ M := by
      rw [hφ_ker]; rfl
    exact ⟨fun hx => ⟨hmem.1 hx, x.2⟩, fun hx => hmem.2 hx.1⟩
  have hM₁B0_idx : (M₁ ⊓ G_B0).relIndex G_B0 = m := by
    let f : G_B0 ⧸ (M₁ ⊓ G_B0).subgroupOf G_B0 → G ⧸ M₁.subgroupOf G :=
      Quotient.lift (fun x : G_B0 => QuotientGroup.mk (⟨x.1, G_B0_le x.2⟩ : G)) fun a b hab => by
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        exact (QuotientGroup.leftRel_apply.1 hab).1
    have hbij : Function.Bijective f := by
      refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
      · induction q₁ using Quotient.inductionOn' with | _ a =>
        induction q₂ using Quotient.inductionOn' with | _ b =>
        dsimp only [f] at h
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        have hq := QuotientGroup.eq.1 h
        have hq' : (a.1⁻¹ * b.1) ∈ M₁ := hq
        exact ⟨hq', (a⁻¹ * b).2⟩
      · induction q using Quotient.inductionOn' with | _ g =>
        obtain ⟨k, hk, hkg⟩ := hK_surj ▸ Subgroup.mem_top (φ g)
        have hker_M : k⁻¹ * g ∈ M.subgroupOf G := by
          rw [← hφ_ker]; change φ (k⁻¹ * g) = 1; rw [map_mul, map_inv, hkg, inv_mul_cancel]
        refine ⟨QuotientGroup.mk ⟨k.1, hK_le_B0 hk⟩, ?_⟩
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        exact hMM₁ hker_M
    exact (Nat.card_congr (Equiv.ofBijective f hbij)).trans hM₁_idx
  have hM₁B0_relM₁ : (M₁ ⊓ G_B0).relIndex M₁ = B.length := by
    have h_eq : ((M₁ ⊓ G_B0).subgroupOf G).relIndex (G_B0.subgroupOf G) = (M₁.subgroupOf G).index := by
      have hc1 : ((M₁ ⊓ G_B0).subgroupOf G).relIndex (G_B0.subgroupOf G) = (M₁ ⊓ G_B0).relIndex G_B0 := by
        let e' : (G_B0.subgroupOf G) ⧸ ((M₁ ⊓ G_B0).subgroupOf G).subgroupOf (G_B0.subgroupOf G) ≃
            G_B0 ⧸ (M₁ ⊓ G_B0).subgroupOf G_B0 :=
          Quotient.congr ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, G_B0_le y.2⟩, y.2⟩,
            fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩ fun a b => by
              simp only [QuotientGroup.leftRel_apply]; rfl
        exact Nat.card_congr e'
      rw [hc1, hM₁B0_idx]; exact hM₁_idx.symm
    have h_sub_inf : (M₁ ⊓ G_B0).subgroupOf G = M₁.subgroupOf G ⊓ G_B0.subgroupOf G := by ext x; rfl
    rw [h_sub_inf] at h_eq
    have h_trans := constructInv_transitivity_index (M₁.subgroupOf G) (G_B0.subgroupOf G) h_eq
    have hc2 : (M₁.subgroupOf G ⊓ G_B0.subgroupOf G).relIndex (M₁.subgroupOf G) = (M₁ ⊓ G_B0).relIndex M₁ := by
      let e' : (M₁.subgroupOf G) ⧸ (M₁.subgroupOf G ⊓ G_B0.subgroupOf G).subgroupOf (M₁.subgroupOf G) ≃
          M₁ ⧸ (M₁ ⊓ G_B0).subgroupOf M₁ :=
        Quotient.congr ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hM₁G y.2⟩, y.2⟩,
          fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩ fun a b => by
            simp only [QuotientGroup.leftRel_apply]; rfl
      exact Nat.card_congr e'
    have hc3 : (G_B0.subgroupOf G).index = G_B0.relIndex G := rfl
    rw [hc2, hc3, hGB0_idx] at h_trans
    exact h_trans
  have hKblk_b0_le_M : K_blk ⊓ fixKer (.star b0) ≤ M := by
    have hK_b_exists : ∃ j : Fin B.length, K_blk ⊓ fixKer (.star B[j]) ≤ M := by
      let len' := B.length - 1
      have hlen' : len' + 1 = B.length := by dsimp only [len']; rw [hB_eq]; simp
      let KJ : Fin (len' + 1) → Subgroup K_blk := fun j =>
        (K_blk ⊓ fixKer (.star (B[j.1]'(hlen' ▸ j.isLt)))).subgroupOf K_blk
      have hKJ_norm : ∀ j, (KJ j).Normal := fun j => by
        refine ⟨fun x hx k => ?_⟩
        refine ⟨K_blk.mul_mem (K_blk.mul_mem k.2 x.2) (K_blk.inv_mem k.2), fun y hy => ?_⟩
        rw [RootTree.leaves_star] at hy
        obtain ⟨zk, hzk, hzk_eq⟩ := k.2
        have hzk1 : blockPermOf B k.1 = 1 := by
          have : blockPermOf B zk.1 = 1 := hzk
          rwa [← hzk_eq]
        have hkG : k.1 ∈ G := hzk_eq ▸ zk.2
        have hkinv_mem : k.1⁻¹ y ∈ B[j.1]'(hlen' ▸ j.isLt) := by
          have hkinv1 : blockPermOf B k.1⁻¹ = 1 := by
            rw [hbp_inv _ hkG, hzk1, inv_one]
          have hm' := blockPermOf_pts_spec hB hGpts (G.inv_mem hkG) ⟨j.1, hlen' ▸ j.isLt⟩ y hy
          simpa [hkinv1] using hm'
        have hx_fix : x.1 (k.1⁻¹ y) = k.1⁻¹ y :=
          hx.2 (k.1⁻¹ y) (by rw [RootTree.leaves_star]; exact hkinv_mem)
        change (k.1 * x.1 * k.1⁻¹) y = y
        rw [Perm.mul_apply, Perm.mul_apply, hx_fix]
        exact k.1.apply_symm_apply y
      let inclK : K_blk →* G :=
        { toFun := fun k => ⟨k.1, by obtain ⟨z, _, hzx⟩ := k.2; rw [← hzx]; exact z.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      let φK : K_blk →* alternatingGroup (Fin m) := φ.comp inclK
      have hφK_surj : Function.Surjective φK := fun q => by
        obtain ⟨k, hk, hkq⟩ := hK_surj ▸ Subgroup.mem_top q
        exact ⟨⟨k.1, hk⟩, hkq⟩
      have hφK_ker : φK.ker = (M ⊓ K_blk).subgroupOf K_blk := by
        ext x
        have hmem : inclK x ∈ φ.ker ↔ x.1 ∈ M := by rw [hφ_ker]; rfl
        change inclK x ∈ φ.ker ↔ x.1 ∈ M ∧ x.1 ∈ K_blk
        exact ⟨fun hx => ⟨hmem.1 hx, x.2⟩, fun hx => hmem.2 hx.1⟩
      have hinf : ⨅ j : Fin (len' + 1), KJ j ≤ φK.ker := fun x hx => by
        rw [hφK_ker]
        refine ⟨hKer ⟨by obtain ⟨z, _, hzx⟩ := x.2; change x.1 ∈ G; rw [← hzx]; exact z.2, fun y hy => ?_⟩, x.2⟩
        rw [RootTree.leaves_star] at hy
        obtain ⟨j, hyj, _⟩ := hB.2.2.1 y hy
        have hx_j := Subgroup.mem_iInf.1 hx ⟨j.1, by omega⟩
        exact hx_j.2 y (by rw [RootTree.leaves_star]; exact hyj)
      obtain ⟨j, hj⟩ := simple_alt_inf_ker_le hm KJ hKJ_norm φK hφK_surj hinf
      refine ⟨⟨j.1, hlen' ▸ j.isLt⟩, fun g hg => ?_⟩
      have hmem : (⟨g, hg.1⟩ : K_blk) ∈ (M ⊓ K_blk).subgroupOf K_blk :=
        hφK_ker ▸ hj (show (⟨g, hg.1⟩ : K_blk) ∈ KJ j from hg)
      exact hmem.1
    obtain ⟨j, hj⟩ := hK_b_exists
    obtain ⟨g, hg, hgj⟩ := hTrans idx0 j
    intro x ⟨hxK, hxFix⟩
    have hgx_K : g * x * g⁻¹ ∈ K_blk := by
      obtain ⟨zx, hzx, hzx_eq⟩ := hxK
      refine ⟨⟨g, hg⟩ * zx * ⟨g, hg⟩⁻¹, ?_, ?_⟩
      · change φ_top (⟨g, hg⟩ * zx * ⟨g, hg⟩⁻¹) = 1
        have hzx1 : φ_top zx = 1 := hzx
        rw [map_mul, map_mul, map_inv, hzx1, mul_one, mul_inv_cancel]
      · exact congrArg (fun u : Perm (Fin n) => g * u * g⁻¹) hzx_eq
    have hgx_fix : g * x * g⁻¹ ∈ fixKer (.star B[j]) := fun y hy => by
      rw [RootTree.leaves_star] at hy
      have hginv_mem : g⁻¹ y ∈ b0 := by
        have hm' := blockPermOf_pts_spec hB hGpts (G.inv_mem hg) j y hy
        have h1 : blockPermOf B g⁻¹ j = idx0 := by
          rw [hbp_inv _ hg, Perm.inv_def, Equiv.symm_apply_eq]; exact hgj.symm
        simp only [h1] at hm'; simpa [hB_eq, idx0] using hm'
      have hx_f := hxFix (g⁻¹ y) (by rw [RootTree.leaves_star]; exact hginv_mem)
      change (g * x * g⁻¹) y = y
      rw [Perm.mul_apply, Perm.mul_apply, hx_f]
      exact g.apply_symm_apply y
    have hgx_M : g * x * g⁻¹ ∈ M := hj ⟨hgx_K, hgx_fix⟩
    have hx_back := hMN g⁻¹ (G.inv_mem hg) (g * x * g⁻¹) hgx_M
    simpa [mul_assoc] using hx_back
  refine ⟨hGB0_idx, hB0_norm, ⟨hφB0_surj, hφB0_ker⟩, hM₁B0_idx, hM₁B0_relM₁, fun x ⟨hxB0, hxFix⟩ => ⟨?_, hxB0⟩⟩
  let J : Subgroup G_B0 := (G_B0 ⊓ fixKer (.star b0)).subgroupOf G_B0
  have hJ_norm : J.Normal := ⟨fun u hu a => by
    refine ⟨G_B0.mul_mem (G_B0.mul_mem a.2 u.2) (G_B0.inv_mem a.2), fun y hy => ?_⟩
    rw [RootTree.leaves_star] at hy
    have hainv_mem : a.1⁻¹ y ∈ b0 := by
      have hm' := blockPermOf_pts_spec hB hGpts (G_B0_le (G_B0.inv_mem a.2)) idx0 y
        (by simpa [hB_eq, idx0] using hy)
      have hfix0 : blockPermOf B a.1⁻¹ idx0 = idx0 := (G_B0.inv_mem a.2).2
      simp only [hfix0] at hm'; simpa [hB_eq, idx0] using hm'
    have hu_f := hu.2 (a.1⁻¹ y) (by rw [RootTree.leaves_star]; exact hainv_mem)
    change u.1 (a.1⁻¹ y) = a.1⁻¹ y at hu_f
    change (a.1 * u.1 * a.1⁻¹) y = y
    rw [Perm.mul_apply, Perm.mul_apply, hu_f]; exact a.1.apply_symm_apply y⟩
  have hKB0_norm : (K_blk.subgroupOf G_B0).Normal := ⟨fun u hu a => by
    obtain ⟨zu, hzu, hzu_eq⟩ := hu
    refine ⟨⟨a.1, G_B0_le a.2⟩ * zu * ⟨a.1, G_B0_le a.2⟩⁻¹, ?_, ?_⟩
    · change φ_top _ = 1
      have hzu1 : φ_top zu = 1 := hzu
      rw [map_mul, map_mul, map_inv, hzu1, mul_one, mul_inv_cancel]
    · exact congrArg (fun v : Perm (Fin n) => a.1 * v * a.1⁻¹) hzu_eq⟩
  have hJK_comm : ∀ (u : J) (k : K_blk.subgroupOf G_B0), φ_B0 ⁅u.1, k.1⁆ = 1 := fun u k => by
    change ⁅u.1, k.1⁆ ∈ φ_B0.ker
    rw [hφB0_ker]
    have hcomm_in : ⁅u.1, k.1⁆.1 ∈ K_blk ⊓ fixKer (.star b0) := by
      have h1 : ⁅u.1, k.1⁆ ∈ J := by
        simpa [commutatorElement_def, mul_assoc] using J.mul_mem u.2 (hJ_norm.conj_mem u.1⁻¹ (J.inv_mem u.2) k.1)
      have h2 : ⁅u.1, k.1⁆ ∈ K_blk.subgroupOf G_B0 := by
        simpa [commutatorElement_def, mul_assoc] using
          (K_blk.subgroupOf G_B0).mul_mem (hKB0_norm.conj_mem k.1 k.2 u.1) ((K_blk.subgroupOf G_B0).inv_mem k.2)
      exact ⟨h2, h1.2⟩
    exact ⟨hKblk_b0_le_M hcomm_in, ⁅u.1, k.1⁆.2⟩
  have hcomm_bot : (φ_B0 ⟨x, hxB0⟩).1 = 1 := by
    apply perm_centralizer_eq_bot_of_alt (by omega : 4 ≤ m)
    intro τ hτ
    obtain ⟨k, hkK, hke⟩ := hK_surj ▸ Subgroup.mem_top (⟨τ, hτ⟩ : alternatingGroup (Fin m))
    have hkc : φ_B0 ⁅(⟨x, hxB0⟩ : G_B0), ⟨k.1, hK_le_B0 hkK⟩⁆ = 1 :=
      hJK_comm ⟨⟨x, hxB0⟩, hxB0, hxFix⟩ ⟨⟨k.1, hK_le_B0 hkK⟩, hkK⟩
    have hk_eq : φ_B0 ⟨k.1, hK_le_B0 hkK⟩ = ⟨τ, hτ⟩ := hke
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hk_eq] at hkc
    have hval := congrArg Subtype.val hkc
    change (φ_B0 ⟨x, hxB0⟩).1 * τ * (φ_B0 ⟨x, hxB0⟩).1⁻¹ * τ⁻¹ = 1 at hval
    exact mul_inv_eq_one.1 (by simpa [mul_inv_rev, mul_assoc] using hval)
  have hmem : (⟨x, hxB0⟩ : G_B0) ∈ φ_B0.ker := Subtype.ext hcomm_bot
  exact (hφB0_ker ▸ hmem).1

/-- Leaf gate & degree bound for `ConstructInvSpecOut 6`. -/
lemma constructInv_leaf_meas_le {r n g d : ℕ} (hr : 5 ≤ r)
    (hg : g ≤ 40 * 4 ^ r * r * (n + 2)) (hd : d ≤ 40 * 4 ^ r * r * (n + 2)) :
    g + 3 ≤ 100 * r * 6 ^ r * (n + 2) ∧ d ≤ 100 * r * 6 ^ r * (n + 2) := by
  have h6 : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
  have h46 : 4 ^ r ≤ 6 ^ r := Nat.pow_le_pow_left (by omega) r
  have h40g : 40 * 4 ^ r * r * (n + 2) ≤ 40 * r * 6 ^ r * (n + 2) := by
    calc 40 * 4 ^ r * r * (n + 2) = 40 * r * 4 ^ r * (n + 2) := by ring
      _ ≤ 40 * r * 6 ^ r * (n + 2) := by gcongr
  have h3_le : 3 ≤ 60 * r * 6 ^ r * (n + 2) := by
    calc 3 ≤ 60 * 5 * 1 * 2 := by norm_num
      _ ≤ 60 * r * 6 ^ r * (n + 2) := by gcongr; omega
  have h40_100 : 40 * r * 6 ^ r * (n + 2) ≤ 100 * r * 6 ^ r * (n + 2) := by gcongr; omega
  have h100 : 40 * r * 6 ^ r * (n + 2) + 60 * r * 6 ^ r * (n + 2) = 100 * r * 6 ^ r * (n + 2) := by ring
  exact ⟨by linarith only [hg, h40g, h3_le, h100], hd.trans (h40g.trans h40_100)⟩

/-- Imprimitive Step-2 recursion gate & degree bound preserving `ConstructInvSpecOut 6`. -/
lemma constructInv_rec_meas_le {r d b n kts wpg wpd : ℕ}
    (hd2 : 2 ≤ d) (hb5 : 5 ≤ b) (hdbr : d * b = r) (hkts : kts ≤ 6 ^ (b - 1))
    (hwpg : wpg + 3 ≤ 100 * b * 6 ^ b * (n + 2)) (hwpd : wpd ≤ 100 * b * 6 ^ b * (n + 2)) :
    let w1g := 2 + kts * (wpg + 2); let w1d := 1 + kts * (max wpd 1 + 1)
    let w1'g := w1g + (2 * b + 3) + 3; let w1'd := max w1d (2 * b + 1) + 2
    let wg := 2 + d * (w1'g + 2); let wd := 1 + d * (max w1'd 1 + 1)
    wg + 3 ≤ 100 * r * 6 ^ r * (n + 2) ∧ wd ≤ 100 * r * 6 ^ r * (n + 2) := by
  intro w1g w1d w1'g w1'd wg wd
  have hb6_1 : 1 ≤ 6 ^ (b - 1) := Nat.one_le_pow (b - 1) 6 (by omega)
  have h6b : 1 ≤ 6 ^ b := Nat.one_le_pow b 6 (by omega)
  have h2b_r : 2 * b ≤ r := by nlinarith only [hd2, hdbr]
  have hpow_drop : 6 * 6 ^ (2 * b - 1) ≤ 6 ^ r := by
    rw [show 6 * 6 ^ (2 * b - 1) = 6 ^ (2 * b) from by
      conv_rhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ']]
    exact Nat.pow_le_pow_right (by omega) h2b_r
  have h6_split : 6 ^ (b - 1) * 6 ^ b = 6 ^ (2 * b - 1) := by rw [← pow_add]; congr 1; omega
  have h6p : 1 ≤ 6 ^ (2 * b - 1) := Nat.one_le_pow _ 6 (by omega)
  have hmain_bound : d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) =
      100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    calc d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2))
        = 100 * (d * b) * (6 ^ (b - 1) * 6 ^ b) * (n + 2) := by ring
      _ = 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by rw [hdbr, h6_split]
  have hslack : 100 * r * 6 ^ (2 * b - 1) * (n + 2) * 6 ≤ 100 * r * 6 ^ r * (n + 2) := by
    calc 100 * r * 6 ^ (2 * b - 1) * (n + 2) * 6 = 100 * r * (6 * 6 ^ (2 * b - 1)) * (n + 2) := by ring
      _ ≤ 100 * r * 6 ^ r * (n + 2) := by gcongr
  have hbase_r : 1 ≤ r := by nlinarith only [hd2, hb5, hdbr]
  have hdr : d ≤ r := by nlinarith only [hb5, hdbr]
  have h6b1_r : 6 ^ (b - 1) ≤ 6 ^ (2 * b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hw1g_le : w1g + (2 * b + 10) ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 2 * b + 12 := by
    dsimp only [w1g]; have := Nat.mul_le_mul hkts (show wpg + 2 ≤ 100 * b * 6 ^ b * (n + 2) by omega); omega
  have hg_final : wg + 3 ≤ d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + (2 * r + 12 * d + 5) := by
    dsimp only [wg, w1'g]; have hmul := Nat.mul_le_mul_left d hw1g_le
    have h2db : d * (2 * b + 12) = 2 * r + 12 * d := by rw [← hdbr]; ring
    linarith only [hmul, h2db]
  have hadd_g : 2 * r + 12 * d + 5 ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    calc 2 * r + 12 * d + 5 ≤ 2 * r + 12 * r + 5 * r := by gcongr; omega
      _ = 19 * r * 1 * 1 := by ring
      _ ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by gcongr; omega; omega
  refine ⟨by linarith only [hg_final, hmain_bound, hadd_g, hslack], ?_⟩
  have h1le : 1 ≤ 100 * b * 6 ^ b * (n + 2) := by
    calc 1 ≤ 100 * 5 * 1 * 2 := by norm_num
      _ ≤ 100 * b * 6 ^ b * (n + 2) := by gcongr; omega
  have hw1d_le : w1d ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 1 := by
    dsimp only [w1d]; have := Nat.mul_le_mul hkts (show max wpd 1 + 1 ≤ 100 * b * 6 ^ b * (n + 2) + 1 by omega); linarith only [this]
  have h2b_le : 2 * b + 1 ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 1 := by
    have h_b : 2 * b ≤ 100 * b * 6 ^ b * (n + 2) := by
      calc 2 * b = 2 * b * 1 * 1 := by ring
        _ ≤ 100 * b * 6 ^ b * (n + 2) := by gcongr; omega; omega
    have h2b_m := h_b.trans (Nat.le_mul_of_pos_left _ hb6_1); omega
  have hwd_le : wd ≤ d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + (d * 6 ^ (b - 1) + 4 * d + 1) := by
    dsimp only [wd]; have h1 : max w1'd 1 + 1 ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 4 := by dsimp only [w1'd]; omega
    linarith only [Nat.mul_le_mul_left d h1]
  have hadd_d : d * 6 ^ (b - 1) + 4 * d + 1 ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    have h1 := Nat.mul_le_mul hdr h6b1_r
    have h2 : 4 * d + 1 ≤ 5 * r * 6 ^ (2 * b - 1) := by
      calc 4 * d + 1 ≤ 4 * r + r := by omega
        _ = 5 * r * 1 := by ring
        _ ≤ 5 * r * 6 ^ (2 * b - 1) := by gcongr
    have h3 : 6 * r * 6 ^ (2 * b - 1) ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
      calc 6 * r * 6 ^ (2 * b - 1) = 6 * r * 6 ^ (2 * b - 1) * 1 := by ring
        _ ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by gcongr; omega; omega
    have hadd : r * 6 ^ (2 * b - 1) + 5 * r * 6 ^ (2 * b - 1) = 6 * r * 6 ^ (2 * b - 1) := by ring
    linarith only [h1, h2, h3, hadd]
  linarith only [hwd_le, hmain_bound, hadd_d, hslack]

/-- Step 1 symmetrization gate & degree bound (`coef = 6` -> `coef = 36`). -/
lemma constructInv_step1_meas_le {r n kts wg wd : ℕ}
    (hr : 5 ≤ r) (hkts : kts ≤ 6 ^ (r - 1))
    (hwg : wg + 3 ≤ 100 * r * 6 ^ r * (n + 2)) (hwd : wd ≤ 100 * r * 6 ^ r * (n + 2)) :
    2 + kts * (wg + 2) + 3 ≤ 100 * r * 36 ^ r * (n + 2) ∧
    1 + kts * (max wd 1 + 1) ≤ 100 * r * 36 ^ r * (n + 2) := by
  have h36 : 6 ^ (r - 1) * 6 ^ r * 6 = 36 ^ r := by
    rw [show (36 : ℕ) ^ r = 6 ^ (2 * r) by rw [show (36 : ℕ) = 6 ^ 2 by norm_num, ← pow_mul],
      ← pow_add, show r - 1 + r = 2 * r - 1 by omega]
    conv_rhs => rw [show 2 * r = (2 * r - 1) + 1 by omega, pow_succ]
  set M := 100 * r * (6 ^ (r - 1) * 6 ^ r) * (n + 2)
  have hmain : 6 ^ (r - 1) * (100 * r * 6 ^ r * (n + 2)) = M := by dsimp only [M]; ring
  have hslack : M * 6 = 100 * r * 36 ^ r * (n + 2) := by
    dsimp only [M]; calc 100 * r * (6 ^ (r - 1) * 6 ^ r) * (n + 2) * 6 = 100 * r * (6 ^ (r - 1) * 6 ^ r * 6) * (n + 2) := by ring
      _ = 100 * r * 36 ^ r * (n + 2) := by rw [h36]
  have h6r1 : 1 ≤ 6 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
  have h6r : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
  have h1_pow : 1 ≤ 6 ^ (r - 1) * 6 ^ r := Nat.mul_pos h6r1 h6r
  refine ⟨?_, ?_⟩
  · have := Nat.mul_le_mul hkts (show wg + 2 ≤ 100 * r * 6 ^ r * (n + 2) by omega)
    have h5 : 5 ≤ M := by dsimp only [M]; calc 5 ≤ 100 * 5 * 1 * 2 := by norm_num
      _ ≤ 100 * r * (6 ^ (r - 1) * 6 ^ r) * (n + 2) := by gcongr; omega
    omega
  · have h1wd : 1 ≤ 100 * r * 6 ^ r * (n + 2) := by calc 1 ≤ 100 * 5 * 1 * 2 := by norm_num
      _ ≤ 100 * r * 6 ^ r * (n + 2) := by gcongr; omega
    have hdist : 6 ^ (r - 1) * (100 * r * 6 ^ r * (n + 2) + 1) = M + 6 ^ (r - 1) := by
      dsimp only [M]; ring
    have hstep := (Nat.mul_le_mul hkts (show max wd 1 + 1 ≤ 100 * r * 6 ^ r * (n + 2) + 1 by omega)).trans_eq hdist
    have hadd : 6 ^ (r - 1) + 1 ≤ M := by
      have h6_le : 6 ^ (r - 1) ≤ 6 ^ (r - 1) * 6 ^ r := Nat.le_mul_of_pos_right _ h6r
      have h2_le : 2 ≤ 100 * r * (n + 2) := by calc 2 ≤ 100 * 5 * 2 := by norm_num
        _ ≤ 100 * r * (n + 2) := by gcongr; omega
      dsimp only [M]; calc 6 ^ (r - 1) + 1 ≤ 6 ^ (r - 1) * 6 ^ r + 6 ^ (r - 1) * 6 ^ r := by gcongr
        _ = 2 * (6 ^ (r - 1) * 6 ^ r) := by ring
        _ ≤ (100 * r * (n + 2)) * (6 ^ (r - 1) * 6 ^ r) := Nat.mul_le_mul_right _ h2_le
        _ = 100 * r * (6 ^ (r - 1) * 6 ^ r) * (n + 2) := by ring
    omega
end DescentAndArithmetic
end GaloisGroups.E2E.Primitive
