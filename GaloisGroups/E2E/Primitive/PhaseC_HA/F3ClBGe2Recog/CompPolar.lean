import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundLift
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompRescale
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompPolarBase

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 3: Completeness of `c2RecoverPolarForm` for `SL` and `Sp` -/

private lemma c2_nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨fun h => by
        have h1 := (List.mem_filter.1 (List.mem_eraseDups.1 h)).2
        simp at h1,
      c2_nodup_eraseDups (as.filter fun b => !b == a)⟩
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

set_option maxHeartbeats 600000 in
/-- For `SL` (`14 ≤ a₀`), `Stab_{SLV}(u)` acts transitively on `A \ (K • u)`. -/
lemma c2_slv_stab_trans_compl {K : Type*} [Field K] {a₀ : ℕ} (ha0 : 3 ≤ a₀)
    {u v₁ v₂ : Fin a₀ → K} (hu : u ≠ 0)
    (hv₁ : ∀ c : K, v₁ ≠ c • u) (hv₂ : ∀ c : K, v₂ ≠ c • u) :
    ∃ g ∈ SLV K (Fin a₀ → K), g u = u ∧ g v₁ = v₂ := by
  classical
  let A := Fin a₀ → K
  have hmkBas : ∀ v : A, (∀ c : K, v ≠ c • u) → ∃ bas : Module.Basis (Fin a₀) K A,
      bas ⟨0, by omega⟩ = u ∧ bas ⟨1, by omega⟩ = v := fun v hv => by
    let pair : Fin 2 → A := ![u, v]
    have hli : LinearIndependent K pair := by
      rw [Fintype.linearIndependent_iff]; intro g hsum
      have h0 : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two, pair] using hsum
      have hg1 : g 1 = 0 := by
        by_contra h1; refine hv (-(g 1)⁻¹ * g 0) ?_
        have h2 := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right h0)
        rw [inv_smul_smul₀ h1, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2; exact h2
      have hg0 : g 0 = 0 := by rw [hg1, zero_smul, add_zero] at h0; exact (smul_eq_zero.1 h0).resolve_right hu
      intro i; fin_cases i; exact hg0; exact hg1
    let S : Submodule K A := Submodule.span K (Set.range pair)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
    let bS : Module.Basis (Fin 2) K S := Module.Basis.span hli
    let bC : Module.Basis (Fin (Module.finrank K C)) K C := Module.finBasis K C
    have hdimS : Module.finrank K S = 2 := by
      rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
    have hdimC : Module.finrank K C = a₀ - 2 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq S C
      rw [hC.codisjoint.eq_top, hC.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hdimS] at h1
      omega
    let eSC : (S × C) ≃ₗ[K] A := Submodule.prodEquivOfIsCompl S C hC
    let bSum : Module.Basis (Fin 2 ⊕ Fin (Module.finrank K C)) K A :=
      (bS.prod bC).map eSC
    let eIdx : Fin 2 ⊕ Fin (Module.finrank K C) ≃ Fin a₀ :=
      (Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr hdimC)).trans
        ((finSumFinEquiv (m := 2) (n := a₀ - 2)).trans (finCongr (by omega)))
    refine ⟨bSum.reindex eIdx, ?_, ?_⟩
    · have h0 : eIdx (Sum.inl 0) = ⟨0, by omega⟩ := Fin.ext (by simp [eIdx])
      rw [← h0, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [show bSum (Sum.inl 0) = eSC (bS.prod bC (Sum.inl 0)) from Module.Basis.map_apply _ _ _]
      rw [Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
        Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
      exact congrArg Subtype.val (Module.Basis.span_apply hli 0)
    · have h1 : eIdx (Sum.inl 1) = ⟨1, by omega⟩ := Fin.ext (by simp [eIdx])
      rw [← h1, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [show bSum (Sum.inl 1) = eSC (bS.prod bC (Sum.inl 1)) from Module.Basis.map_apply _ _ _]
      rw [Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
        Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
      exact congrArg Subtype.val (Module.Basis.span_apply hli 1)
  obtain ⟨b₁, hb₁0, hb₁1⟩ := hmkBas v₁ hv₁
  obtain ⟨b₂, hb₂0, hb₂1⟩ := hmkBas v₂ hv₂
  let L₀ : A ≃ₗ[K] A := b₁.equiv b₂ (Equiv.refl (Fin a₀))
  let d : K := LinearEquiv.det L₀
  have hd : d ≠ 0 := (LinearEquiv.det L₀).ne_zero
  let scaleMid : (Fin a₀ → K) ≃ₗ[K] (Fin a₀ → K) :=
    { toFun := fun c i => if i.1 = 2 then d⁻¹ * c i else c i
      invFun := fun c i => if i.1 = 2 then d * c i else c i
      left_inv := fun c => funext fun i => by dsimp only; split_ifs <;> simp [← mul_assoc, mul_inv_cancel₀ hd]
      right_inv := fun c => funext fun i => by dsimp only; split_ifs <;> simp [← mul_assoc, inv_mul_cancel₀ hd]
      map_add' := fun x y => funext fun i => by
        change (if i.1 = 2 then d⁻¹ * (x i + y i) else x i + y i) =
          (if i.1 = 2 then d⁻¹ * x i else x i) + (if i.1 = 2 then d⁻¹ * y i else y i)
        split_ifs <;> ring
      map_smul' := fun r x => funext fun i => by
        change (if i.1 = 2 then d⁻¹ * (r * x i) else r * x i) =
          r * (if i.1 = 2 then d⁻¹ * x i else x i)
        split_ifs <;> ring }
  let scale : A ≃ₗ[K] A := b₂.equivFun.trans (scaleMid.trans b₂.equivFun.symm)
  have hsc_apply : ∀ j : Fin a₀, scale (b₂ j) = (if j.1 = 2 then d⁻¹ else 1) • b₂ j := fun j => by
    have hfn : scaleMid (Pi.single (M := fun _ => K) j (1 : K)) =
        (if j.1 = 2 then d⁻¹ else 1) • Pi.single (M := fun _ => K) j (1 : K) := funext fun i => by
      change (if i.1 = 2 then d⁻¹ * Pi.single (M := fun _ => K) j (1 : K) i
        else Pi.single (M := fun _ => K) j (1 : K) i) =
        (if j.1 = 2 then d⁻¹ else 1) * Pi.single (M := fun _ => K) j (1 : K) i
      by_cases hij : i = j
      · subst hij; split_ifs <;> simp [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (M := fun _ => K) hij 1]; split_ifs <;> ring
    have hev : b₂.equivFun (b₂ j) = Pi.single (M := fun _ => K) j (1 : K) :=
      funext fun i => by rw [b₂.equivFun_self j]; simp [Pi.single_apply, eq_comm]
    change b₂.equivFun.symm (scaleMid (b₂.equivFun (b₂ j))) = _
    rw [hev, hfn, map_smul, ← hev, b₂.equivFun.symm_apply_apply]
  have hsc_det : (scale : A →ₗ[K] A).det = d⁻¹ := by
    rw [← LinearMap.det_toMatrix b₂]
    have hmat : LinearMap.toMatrix b₂ b₂ (scale : A →ₗ[K] A) =
        Matrix.diagonal (fun i : Fin a₀ => if i.1 = 2 then d⁻¹ else 1) := by
      ext i j
      rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hsc_apply j, map_smul, b₂.repr_self,
        Finsupp.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [Finsupp.single_eq_same]
      · simp [hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
    rw [hmat, Matrix.det_diagonal, Finset.prod_eq_single (⟨2, by omega⟩ : Fin a₀)
      (fun i _ hi => by simp [show i.1 ≠ 2 from fun h => hi (Fin.ext h)]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hsc_fix : ∀ j : Fin a₀, j.1 ≠ 2 → scale (b₂ j) = b₂ j := fun j hj => by
    rw [hsc_apply j, if_neg hj, one_smul]
  let L := L₀.trans scale
  have hdetL : LinearEquiv.det L = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_one]
    change (scale.toLinearMap.comp L₀.toLinearMap).det = 1
    rw [LinearMap.det_comp, hsc_det, ← LinearEquiv.coe_det L₀]; exact inv_mul_cancel₀ hd
  refine ⟨linearToPerm K A L, ⟨L, hdetL, rfl⟩, ?_, ?_⟩
  · change scale (L₀ u) = u
    have h1 : L₀ u = b₂ ⟨0, by omega⟩ := by
      rw [← hb₁0]; exact b₁.equiv_apply (b' := b₂) (e := Equiv.refl _) ⟨0, by omega⟩
    rw [h1, hsc_fix ⟨0, by omega⟩ (by simp), hb₂0]
  · change scale (L₀ v₁) = v₂
    have h1 : L₀ v₁ = b₂ ⟨1, by omega⟩ := by
      rw [← hb₁1]; exact b₁.equiv_apply (b' := b₂) (e := Equiv.refl _) ⟨1, by omega⟩
    rw [h1, hsc_fix ⟨1, by omega⟩ (by simp), hb₂1]

/-- For `Sp(A, B)` (`4 ≤ a₀`), `Stab_{Sp}(u)` acts transitively on each non-orthogonal affine
hyperplane `{v | B u v = c}` (`c ≠ 0`). -/
lemma c2_sp_stab_trans_nonperp {K : Type*} [Field K] [Fintype K] {a₀ : ℕ} (ha0 : 4 ≤ a₀)
    (B : LinearMap.BilinForm K (Fin a₀ → K)) (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {u v₁ v₂ : Fin a₀ → K} (hB1 : B u v₁ ≠ 0) (hBeq : B u v₂ = B u v₁) :
    ∃ g ∈ Sp K (Fin a₀ → K) B, g u = u ∧ g v₁ = v₂ := by
  classical
  let A := Fin a₀ → K
  have hskew : ∀ a b : A, B a b = -B b a := fun a b =>
    eq_neg_of_add_eq_zero_right (by have := hAlt (a + b); simp [map_add, hAlt a, hAlt b] at this; exact this)
  have hu : u ≠ 0 := fun h0 => hB1 (by rw [h0]; simp)
  let transv (w : A) (c : K) : A ≃ₗ[K] A :=
    LinearEquiv.ofLinearMap
      { toFun := fun x => x + (c * B x w) • w
        map_add' := fun x y => by simp [map_add, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, smul_smul]; ring_nf }
      { toFun := fun x => x + (-c * B x w) • w
        map_add' := fun x y => by simp [map_add, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, smul_smul]; ring_nf }
      (LinearMap.ext fun x => by
        change (x + (-c * B x w) • w) + (c * B (x + (-c * B x w) • w) w) • w = x
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero, neg_mul, neg_smul]; abel)
      (LinearMap.ext fun x => by
        change (x + (c * B x w) • w) + (-c * B (x + (c * B x w) • w) w) • w = x
        rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero, neg_mul, neg_smul]; abel)
  have hT_Sp : ∀ w c, (transv w c).toEquiv ∈ Sp K A B := fun w c =>
    ⟨transv w c, fun x y => by
      change B (x + (c * B x w) • w) (y + (c * B y w) • w) = B x y
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero]
      rw [hskew w y]; ring, rfl⟩
  have h1step : ∀ a b : A, B u b = B u a → B a b ≠ 0 → ∃ g ∈ Sp K A B, g u = u ∧ g a = b := fun a b heq hab => by
    refine ⟨(transv (b - a) (B a b)⁻¹).toEquiv, hT_Sp _ _, ?_, ?_⟩
    · change u + ((B a b)⁻¹ * B u (b - a)) • (b - a) = u; simp [map_sub, heq]
    · change a + ((B a b)⁻¹ * B a (b - a)) • (b - a) = b
      rw [map_sub, hAlt a, sub_zero, inv_mul_cancel₀ hab, one_smul, add_sub_cancel]
  by_cases hv12 : B v₁ v₂ ≠ 0
  · exact h1step v₁ v₂ hBeq hv12
  · push Not at hv12
    -- Pick `w ∈ u^⊥` with `B v₁ w ≠ 0` and `B v₂ w ≠ 0` by counting hyperplanes in `u^⊥`!
    let P0 := LinearMap.ker (B u)
    let P1 := P0 ⊓ LinearMap.ker (B v₁)
    let P2 := P0 ⊓ LinearMap.ker (B v₂)
    have hP0_dim : Module.finrank K P0 = a₀ - 1 := by
      have hsurj : Function.Surjective (B u) := fun r =>
        ⟨(r * (B u v₁)⁻¹) • v₁, by rw [map_smul, smul_eq_mul]; field_simp [hB1]⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker (B u)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
      change 1 + Module.finrank K P0 = a₀ at hrk; omega
    have hltP : ∀ v : A, B u v ≠ 0 → P0 ⊓ LinearMap.ker (B v) < P0 := fun v hBv =>
      lt_of_le_of_ne inf_le_left fun heq => by
        let c := B v v₁ * (B u v₁)⁻¹
        have hv_eq : v = c • u := sub_eq_zero.1 (hNd.1 (v - c • u) fun x => by
          have hk : x - (B u x * (B u v₁)⁻¹) • v₁ ∈ P0 := by
            change B u (x - (B u x * (B u v₁)⁻¹) • v₁) = 0; rw [map_sub, map_smul, smul_eq_mul]; field_simp [hB1]; ring
          have hkv_mem : x - (B u x * (B u v₁)⁻¹) • v₁ ∈ P0 ⊓ LinearMap.ker (B v) := heq.symm ▸ hk
          have hkv : B v (x - (B u x * (B u v₁)⁻¹) • v₁) = 0 := hkv_mem.2
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hkv ⊢
          have h1 := sub_eq_zero.1 hkv; simp only [c]; rw [h1]; ring)
        exact hBv (by rw [hv_eq, map_smul, smul_eq_mul, hAlt u, mul_zero])
    have hlt1 : P1 < P0 := hltP v₁ hB1
    have hlt2 : P2 < P0 := hltP v₂ (hBeq.symm ▸ hB1)
    obtain ⟨w, hw0, hw1, hw2⟩ : ∃ w ∈ P0, w ∉ P1 ∧ w ∉ P2 := by
      haveI : Fintype P0 := Fintype.ofFinite P0; haveI : Fintype P1 := Fintype.ofFinite P1; haveI : Fintype P2 := Fintype.ofFinite P2
      let q := Fintype.card K; have hq2 : 2 ≤ q := Fintype.one_lt_card
      have hd1 := Submodule.finrank_lt_finrank_of_lt hlt1; have hd2 := Submodule.finrank_lt_finrank_of_lt hlt2
      have hc0 : Fintype.card P0 = q ^ (a₀ - 1) := by rw [Module.card_eq_pow_finrank (K := K), hP0_dim]
      have hc1 : Fintype.card P1 ≤ q ^ (a₀ - 2) := by rw [Module.card_eq_pow_finrank (K := K)]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hc2 : Fintype.card P2 ≤ q ^ (a₀ - 2) := by rw [Module.card_eq_pow_finrank (K := K)]; exact Nat.pow_le_pow_right (by omega) (by omega)
      by_contra hall; push Not at hall
      let S1 : Finset P0 := Finset.univ.filter fun x => x.1 ∈ P1
      let S2 : Finset P0 := Finset.univ.filter fun x => x.1 ∈ P2
      have hcov : S1 ∪ S2 = Finset.univ := by
        ext x; simp only [Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h1 : x.1 ∈ P1; exact Or.inl h1; exact Or.inr (hall x.1 x.2 h1)
      have h0_in : (0 : P0) ∈ S1 ∩ S2 := by simp [S1, S2]
      have hS1 : S1.card = Fintype.card P1 := (Fintype.card_coe S1).symm.trans (Fintype.card_congr (Equiv.ofBijective
        (fun x : {y : P0 // y ∈ S1} => (⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩ : P1))
        ⟨fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
         fun ⟨v, hv⟩ => ⟨⟨⟨v, hv.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩⟩))
      have hS2 : S2.card = Fintype.card P2 := (Fintype.card_coe S2).symm.trans (Fintype.card_congr (Equiv.ofBijective
        (fun x : {y : P0 // y ∈ S2} => (⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩ : P2))
        ⟨fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
         fun ⟨v, hv⟩ => ⟨⟨⟨v, hv.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩⟩))
      have hu := Finset.card_union_add_card_inter S1 S2
      rw [hcov, Finset.card_univ, hc0, hS1, hS2] at hu
      have hpow : q ^ (a₀ - 1) = q * q ^ (a₀ - 2) := by rw [← pow_succ']; congr 1; omega
      have hpos : 1 ≤ (S1 ∩ S2).card := Finset.card_pos.2 ⟨0, h0_in⟩
      nlinarith
    have hBuw : B u w = 0 := hw0
    have hBv1w : B v₁ w ≠ 0 := fun h => hw1 ⟨hw0, h⟩
    have hBv2w : B v₂ w ≠ 0 := fun h => hw2 ⟨hw0, h⟩
    obtain ⟨g₁, hg₁, hg₁u, hg₁v⟩ := h1step v₁ (v₁ + w) (by rw [map_add, hBuw, add_zero])
      (by rw [map_add, hAlt v₁, zero_add]; exact hBv1w)
    obtain ⟨g₂, hg₂, hg₂u, hg₂v⟩ := h1step (v₁ + w) v₂ (by rw [map_add, hBuw, add_zero, hBeq])
      (by rw [map_add, LinearMap.add_apply, hv12, zero_add, hskew w v₂]; exact neg_ne_zero.2 hBv2w)
    exact ⟨g₂ * g₁, (Sp K A B).mul_mem hg₂ hg₁, by simp [hg₁u, hg₂u], by simp [hg₁v, hg₂v]⟩

set_option maxHeartbeats 800000 in
/-- Completeness of `c2RecoverPolarForm` in the full-slice cases (`.sl` and `.sp`). -/
lemma c2RecoverPolarForm_complete_sl_sp {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (hfn : f.natDegree = n)
    (hdQ1 : 1 ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    {src0 : Fin n} (hsrc0_zero : vecIdx src0 = 0)
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    {r0 a0 : List (Fin n)} {saBig : List (List (Fin n))}
    {coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p}
    (ha0_nd : a0.Nodup) (hr0_nd : r0.Nodup)
    (ha0_iff : letI := alg; ∀ x : Fin n, x ∈ a0 ↔
      ∃ u : Fin a₀ → GaloisField p dQ, ι (vecIdx x) = u ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hr0_iff : ∀ x : Fin n, x ∈ r0 ↔ x ∈ a0 ∧ x ≠ src0)
    (hcoordsA : letI := alg; ∀ x ∈ a0,
      ι (vecIdx x) = (fun i => eF (coordsA x i)) ⊗ₜ[GaloisField p f₀] (Pi.single ⟨0, by omega⟩ 1 : Fin b → GaloisField p f₀))
    (hG_aff : letI := alg; ∀ g ∈ GalLab f ℓ,
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ) (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀))
        (L : Perm (TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))),
        (∀ x y : Fin n, ι (fun k => vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm y))) k -
            vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (X : Subgroup (Perm (Fin a₀ → GaloisField p dQ)))
    (hX_in : letI := alg; ∀ x ∈ X, ∃ g ∈ GalLab f ℓ,
      Fin.cast hfn (g (Fin.cast hfn.symm src0)) = src0 ∧
      ∀ (u : Fin a₀ → GaloisField p dQ) (w : Fin b → GaloisField p f₀),
        ι (vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm (idxVec (ι.symm (u ⊗ₜ[GaloisField p f₀] w))))))) =
          x u ⊗ₜ[GaloisField p f₀] w) :
    letI := alg
    let K_Q := GaloisField p dQ; let A := Fin a₀ → K_Q
    let orb3 := ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr hfn).toEmbedding)
    (X = SLV K_Q A →
      c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 =
        some { xType := .sl, spB := none, suH := none, omegaQ := none }) ∧
    (∀ (B₀ : LinearMap.BilinForm K_Q A), B₀.IsAlt → B₀.Nondegenerate → 26 ≤ a₀ → X = Sp K_Q A B₀ →
      (∀ g ∈ GalLab f ℓ, ∀ (gA : Perm A) (gB : Perm (Fin b → GaloisField p f₀))
        (L : Perm (TensorProduct (GaloisField p f₀) A (Fin b → GaloisField p f₀))),
        (∀ x y : Fin n, ι (fun k => vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm y))) k -
            vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) →
        (∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) →
        gA ∈ GammaSp K_Q A B₀) →
      ∃ (Bmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p) (c : K_Q),
        c ≠ 0 ∧
        c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 =
          some { xType := .sp, spB := some Bmat, suH := none, omegaQ := none } ∧
        ∀ i j : Fin a₀, eF (Bmat i j) = c * B₀ (Pi.single i 1) (Pi.single j 1)) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  let w₀ : B := Pi.single ⟨0, by omega⟩ 1
  have hw₀ : w₀ ≠ 0 := fun h => by
    have h0 : w₀ ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩
    simp [w₀] at h0
  have htmul_nz : ∀ {u : A} {w : B}, u ≠ 0 → w ≠ 0 → u ⊗ₜ[K_q] w ≠ 0 := fun {u w} hu hw h0 => by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
    have h1 := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h0) i) j
    rw [map_zero, c2MatTensorEquiv_symm_tmul] at h1
    exact mul_ne_zero ((map_ne_zero (algebraMap K_q K_Q)).2 hj) hi h1
  let ptA (u : A) : Fin n := idxVec (ι.symm (u ⊗ₜ[K_q] w₀))
  have hptA_ι : ∀ u : A, ι (vecIdx (ptA u)) = u ⊗ₜ[K_q] w₀ := fun u => by simp [ptA, hiv]
  have hptA_in : ∀ u : A, ptA u ∈ a0 := fun u => (ha0_iff _).2 ⟨u, hptA_ι u⟩
  have hptA_inj : Function.Injective ptA := fun u₁ u₂ h => by
    have h1 := (hptA_ι u₁).symm.trans ((congrArg (fun z => ι (vecIdx z)) h).trans (hptA_ι u₂))
    exact sub_eq_zero.1 (by by_contra hne; exact htmul_nz hne hw₀ (by rw [TensorProduct.sub_tmul, h1, sub_self]))
  have hvecA_ptA : ∀ u : A, (fun i => eF (coordsA (ptA u) i)) = u := fun u => by
    have h1 := (hcoordsA (ptA u) (hptA_in u)).symm.trans (hptA_ι u)
    exact sub_eq_zero.1 (by by_contra hne; exact htmul_nz hne hw₀ (by rw [TensorProduct.sub_tmul, h1, sub_self]))
  have hptA_0 : ptA 0 = src0 := by
    apply (Equiv.mk vecIdx idxVec hvi hiv).injective; change vecIdx (ptA 0) = vecIdx src0
    rw [hsrc0_zero]; apply ι.injective; rw [hptA_ι, TensorProduct.zero_tmul, map_zero]
  have hptA_r0 : ∀ u : A, ptA u ∈ r0 ↔ u ≠ 0 := fun u => by
    rw [hr0_iff, and_iff_right (hptA_in u)]; exact ⟨fun h h0 => h (h0 ▸ hptA_0), fun h h0 => h (hptA_inj (h0.trans hptA_0.symm))⟩
  have ha0_eq_ptA : ∀ x ∈ a0, x = ptA (fun i => eF (coordsA x i)) := fun x hx => by
    apply (Equiv.mk vecIdx idxVec hvi hiv).injective; change vecIdx x = vecIdx (ptA _)
    apply ι.injective; rw [hptA_ι]; exact hcoordsA x hx
  have ha0_len : a0.length = (p ^ dQ) ^ a₀ := by
    rw [← List.toFinset_card_of_nodup ha0_nd]
    have hcard : a0.toFinset.card = Fintype.card A := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.ofBijective
        (fun x : a0.toFinset => fun i => eF (coordsA x.1 i))
        ⟨fun x y h => Subtype.ext ((ha0_eq_ptA x.1 (List.mem_toFinset.1 x.2)).trans
          ((congrArg ptA h).trans (ha0_eq_ptA y.1 (List.mem_toFinset.1 y.2)).symm)),
         fun u => ⟨⟨ptA u, List.mem_toFinset.2 (hptA_in u)⟩, hvecA_ptA u⟩⟩)
    rw [hcard, Fintype.card_fun, hQcard, Fintype.card_fin]
  have hr0_len : r0.length = a0.length - 1 := by
    have h1 : r0.toFinset = a0.toFinset.erase src0 := by
      ext x; simp [hr0_iff, and_comm]
    rw [← List.toFinset_card_of_nodup hr0_nd, h1, Finset.card_erase_of_mem (List.mem_toFinset.2 (hptA_0 ▸ hptA_in 0)),
      List.toFinset_card_of_nodup ha0_nd]
  -- Exact evaluation of `basisU` and `probeU`
  let e_i (i : Fin a₀) : A := Pi.single i 1
  have hbasisU_find : ∀ i : Fin a₀, (r0.find? fun u => (List.finRange a₀).all fun j =>
      if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k else c2IsZeroQ (coordsA u j)) =
      some (ptA (e_i i)) := fun i => by
    have hpred : ∀ u ∈ r0, ((List.finRange a₀).all fun j =>
        if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k else c2IsZeroQ (coordsA u j)) = true ↔
        u = ptA (e_i i) := fun u hu => by
      simp only [List.all_eq_true, List.mem_finRange, true_implies]
      constructor
      · intro h
        have hvec : (fun j => eF (coordsA u j)) = e_i i := funext fun j => by
          have hj := h j
          by_cases hji : j = i
          · subst hji; simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hj
            rw [funext hj, he1]; simp [e_i]
          · simp only [beq_eq_false_iff_ne.2 hji, Bool.false_eq_true, ↓reduceIte] at hj
            rw [(c2IsZeroQ_iff he0 _).1 hj]; simp [e_i, Pi.single_eq_of_ne hji]
        rw [ha0_eq_ptA u (hr0_iff u |>.1 hu).1, hvec]
      · rintro rfl j
        by_cases hji : j = i
        · subst hji; simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
          have h1 : coordsA (ptA (e_i j)) j = F.oneVec := eF.injective (by
            have := congrFun (hvecA_ptA (e_i j)) j; simpa [e_i, he1] using this)
          intro k; exact congrFun h1 k
        · simp only [beq_eq_false_iff_ne.2 hji, Bool.false_eq_true, ↓reduceIte]
          refine (c2IsZeroQ_iff he0 _).2 ?_
          have := congrFun (hvecA_ptA (e_i i)) j; simpa [e_i, Pi.single_eq_of_ne hji] using this
    cases hf : r0.find? fun u => (List.finRange a₀).all fun j =>
        if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k else c2IsZeroQ (coordsA u j) with
    | none =>
      exfalso
      have he_r0 : ptA (e_i i) ∈ r0 := (hptA_r0 _).2 (fun h => by
        have h0 : e_i i i = 0 := congrFun h i
        simp [e_i] at h0)
      have hn := List.find?_eq_none.1 hf (ptA (e_i i)) he_r0
      exact hn ((hpred _ he_r0).2 rfl)
    | some u =>
      exact congrArg some ((hpred u (List.mem_of_find?_eq_some hf)).1 (List.find?_some (p := fun u =>
        (List.finRange a₀).all fun j =>
          if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k else c2IsZeroQ (coordsA u j)) hf))
  let basisU := (List.finRange a₀).filterMap fun i => r0.find? fun u =>
    (List.finRange a₀).all fun j =>
      if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k else c2IsZeroQ (coordsA u j)
  have hbasisU_eq : basisU = (List.finRange a₀).map fun i => ptA (e_i i) := by
    have haux : ∀ l : List (Fin a₀), (l.filterMap fun i => r0.find? fun u =>
        (List.finRange a₀).all fun j =>
          if j == i then (List.finRange dQ).all fun k => coordsA u j k == F.oneVec k else c2IsZeroQ (coordsA u j)) =
        l.map fun i => ptA (e_i i) := fun l => by
      induction l with | nil => rfl | cons i is ih => simp only [List.filterMap_cons, hbasisU_find i, List.map_cons, ih]
    exact haux (List.finRange a₀)
  have hbasisU_len : basisU.length = a₀ := by rw [hbasisU_eq]; simp
  let u0 := basisU.getD 0 src0
  have hu0_eq : u0 = ptA (e_i ⟨0, by omega⟩) := by
    rw [show u0 = basisU.getD 0 src0 from rfl, hbasisU_eq, List.getD_eq_getElem _ _ (by simp; omega)]; simp
  let sumU := ((List.finRange a₀).filter (·.1 != 0)).map fun i =>
    idxVec (fun k => vecIdx u0 k + vecIdx (basisU.getD i.1 src0) k)
  have hsumU_eq : sumU = ((List.finRange a₀).filter (·.1 != 0)).map fun i => ptA (e_i ⟨0, by omega⟩ + e_i i) := by
    refine List.map_congr_left fun i _ => ?_
    have hbi : basisU.getD i.1 src0 = ptA (e_i i) := by rw [hbasisU_eq, List.getD_eq_getElem _ _ (by simp)]; simp
    rw [hu0_eq, hbi]; apply (Equiv.mk vecIdx idxVec hvi hiv).injective; change vecIdx _ = vecIdx _
    apply ι.injective; rw [hiv, hptA_ι, TensorProduct.add_tmul, ← hptA_ι, ← hptA_ι, ← map_add]; rfl
  let probeU := basisU ++ sumU
  have hprobeU_nz : ∀ ui ∈ probeU, ∃ u : A, u ≠ 0 ∧ ui = ptA u := fun ui hui => by
    rcases List.mem_append.1 hui with h | h
    · rw [hbasisU_eq] at h; rcases List.mem_map.1 h with ⟨i, -, rfl⟩
      exact ⟨e_i i, fun h0 => by have h1 : e_i i i = 0 := congrFun h0 i; simp [e_i] at h1, rfl⟩
    · rw [hsumU_eq] at h; rcases List.mem_map.1 h with ⟨i, hi, rfl⟩
      have hi0 : i ≠ ⟨0, by omega⟩ := fun h => by have := (List.mem_filter.1 hi).2; simp [h] at this
      exact ⟨e_i ⟨0, by omega⟩ + e_i i, fun h0 => by
        have h1 : (e_i ⟨0, by omega⟩ i + e_i i i : K_Q) = 0 := congrFun h0 i
        rw [show e_i ⟨0, by omega⟩ i = 0 from Pi.single_eq_of_ne hi0 1,
          show e_i i i = 1 from Pi.single_eq_same i 1, zero_add] at h1
        exact one_ne_zero h1, rfl⟩
  -- Orbit-slice characterization for `orb3` via `c2_tupleOrbBoundedP_block_spec`
  let orb3 := ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr hfn).toEmbedding)
  obtain ⟨horb3_nd_raw, horb3_blk_raw⟩ := c2_tupleOrbBoundedP_block_spec hO hg 3 (by decide)
  obtain ⟨horb3_cov_raw, _⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  have horb3_nd : ∀ B_orb ∈ orb3, B_orb.Nodup := fun B_orb hB => by
    rcases List.mem_map.1 hB with ⟨B0, hB0, rfl⟩
    exact (horb3_nd_raw B0 hB0).map fun t₁ t₂ h => Function.Embedding.ext fun k =>
      (finCongr hfn).injective (congrArg (fun e : Fin 3 ↪ Fin n => e k) h)
  have horb3_cov : ∀ t : Fin 3 ↪ Fin n, ∃ B_orb ∈ orb3, t ∈ B_orb := fun t => by
    let t' : Fin 3 ↪ Fin f.natDegree := t.trans (finCongr hfn.symm).toEmbedding
    obtain ⟨B0, hB0, ht'⟩ := horb3_cov_raw t'
    exact ⟨B0.map fun e => e.trans (finCongr hfn).toEmbedding, List.mem_map.2 ⟨B0, hB0, rfl⟩,
      List.mem_map.2 ⟨t', ht', by ext k; simp [t']⟩⟩
  have horb3_blk : ∀ (B_orb : List (Fin 3 ↪ Fin n)), B_orb ∈ orb3 → ∀ t₁ ∈ B_orb, ∀ t₂ : Fin 3 ↪ Fin n,
      t₂ ∈ B_orb ↔ ∃ g ∈ GalLab f ℓ, ∀ k : Fin 3, t₂ k = Fin.cast hfn (g (Fin.cast hfn.symm (t₁ k))) := by
    intro B_orb hB t₁ ht₁ t₂
    rcases List.mem_map.1 hB with ⟨B0, hB0, rfl⟩
    rcases List.mem_map.1 ht₁ with ⟨t₁', ht₁', rfl⟩
    let t₂' : Fin 3 ↪ Fin f.natDegree := t₂.trans (finCongr hfn.symm).toEmbedding
    have ht₂_eq : t₂ = t₂'.trans (finCongr hfn).toEmbedding := Function.Embedding.ext fun k => by simp [t₂']
    constructor
    · intro ht₂; rcases List.mem_map.1 ht₂ with ⟨s, hs, hse⟩
      obtain ⟨g, hgG, hge⟩ := (horb3_blk_raw B0 hB0 t₁' ht₁' s).1 hs
      exact ⟨g, hgG, fun k => by
        rw [← hse]; have := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e k) hge.symm
        simpa [Fin.cast] using congrArg (Fin.cast hfn) this⟩
    · rintro ⟨g, hgG, hgt⟩
      rw [ht₂_eq]; refine List.mem_map.2 ⟨t₂', (horb3_blk_raw B0 hB0 t₁' ht₁' t₂').2 ⟨g, hgG, ?_⟩, rfl⟩
      exact Function.Embedding.ext fun k => by simpa [t₂', Fin.cast] using (congrArg (Fin.cast hfn.symm) (hgt k)).symm
  -- Helper: count of `hitsOf u B_orb` and its `vecA`-image
  let targetSz := (p ^ dQ) ^ (a₀ - 1) - p ^ dQ
  let hitsOf (u : A) (B_orb : List (Fin 3 ↪ Fin n)) :=
    B_orb.filter fun t => t 0 == src0 && t 1 == ptA u && a0.any (· == t 2)
  have hhits_vecA : ∀ (u : A) (B_orb : List (Fin 3 ↪ Fin n)), B_orb ∈ orb3 →
      ((hitsOf u B_orb).map fun t i => eF (coordsA (t 2) i)).Nodup ∧
      (hitsOf u B_orb).length = ((hitsOf u B_orb).map fun t i => eF (coordsA (t 2) i)).toFinset.card := by
    intro u B_orb hB
    have hnd : (hitsOf u B_orb).Nodup := (horb3_nd B_orb hB).filter _
    have hnd_v : ((hitsOf u B_orb).map fun t i => eF (coordsA (t 2) i)).Nodup :=
      hnd.map_on fun t₁ ht₁ t₂ ht₂ hv => Function.Embedding.ext fun k => by
        have h1 := (List.mem_filter.1 ht₁).2; have h2 := (List.mem_filter.1 ht₂).2
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h1 h2
        fin_cases k
        · exact h1.1.1.trans h2.1.1.symm
        · exact h1.1.2.trans h2.1.2.symm
        · obtain ⟨_, hz1, h1e⟩ := h1.2; obtain ⟨_, hz2, h2e⟩ := h2.2
          change t₁ 2 = t₂ 2
          rw [ha0_eq_ptA (t₁ 2) (h1e ▸ hz1), ha0_eq_ptA (t₂ 2) (h2e ▸ hz2), hv]
    refine ⟨hnd_v, ?_⟩
    rw [List.toFinset_card_of_nodup hnd_v, List.length_map]
  -- Helper: from `t₀, t ∈ hitsOf u B_orb`, extract `gA, σ, c_B` with `c_B • gA u = u` and `vecA (t 2) = c_B • gA (vecA (t₀ 2))`
  have hhits_step : ∀ (u : A) (B_orb : List (Fin 3 ↪ Fin n)) (t0 t : Fin 3 ↪ Fin n),
      u ≠ 0 → B_orb ∈ orb3 → t0 ∈ hitsOf u B_orb → t ∈ hitsOf u B_orb →
      ∃ (g : Perm (Fin f.natDegree)) (σ : K_Q ≃+* K_Q) (gA : Perm A) (gB : Perm B)
        (L : Perm (TensorProduct K_q A B)) (cB : K_Q),
        g ∈ GalLab f ℓ ∧ cB ≠ 0 ∧
        (∀ x y : Fin n, ι (fun k => vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm y))) k -
            vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) k) = L (ι (fun k => vecIdx y k - vecIdx x k))) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K_Q) v, gA (c • v) = σ c • gA v) ∧
        (∀ v w, L (v ⊗ₜ[K_q] w) = gA v ⊗ₜ[K_q] gB w) ∧
        cB • gA u = u ∧ (fun i => eF (coordsA (t 2) i)) = cB • gA (fun i => eF (coordsA (t0 2) i)) := by
    intro u B_orb t0 t hu hB ht0 ht
    have h0f := (List.mem_filter.1 ht0).2; have htf := (List.mem_filter.1 ht).2
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h0f htf
    obtain ⟨_, hz0, hz0e⟩ := h0f.2; obtain ⟨_, hzt, hzte⟩ := htf.2
    have ht0_a0 : t0 2 ∈ a0 := hz0e ▸ hz0; have ht_a0 : t 2 ∈ a0 := hzte ▸ hzt
    obtain ⟨g, hgG, hgt⟩ := (horb3_blk B_orb hB t0 (List.mem_filter.1 ht0).1 t).1 (List.mem_filter.1 ht).1
    obtain ⟨σ, σB, gA, gB, L, hL_diff, hgA_add, hgA_smul, _, _, hL_tmul⟩ := hG_aff g hgG
    have hact_pt : ∀ z ∈ a0, ι (vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm z)))) =
        gA (fun i => eF (coordsA z i)) ⊗ₜ[K_q] gB w₀ := fun z hz => by
      have h1 := hL_diff src0 z
      have hsrc_fix : Fin.cast hfn (g (Fin.cast hfn.symm src0)) = src0 := by
        have := hgt 0; rw [h0f.1.1, htf.1.1] at this; exact this.symm
      rw [hsrc_fix, hsrc0_zero, show (fun k => vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm z))) k - (0 : Fin e → ZMod p) k) =
          vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm z))) from funext fun k => sub_zero _,
        show (fun k => vecIdx z k - (0 : Fin e → ZMod p) k) = vecIdx z from funext fun k => sub_zero _,
        hcoordsA z hz, hL_tmul] at h1
      exact h1
    have hu_fix : gA u ⊗ₜ[K_q] gB w₀ = u ⊗ₜ[K_q] w₀ := by
      have h1 := hact_pt (ptA u) (hptA_in u); rw [hvecA_ptA u] at h1
      have h2 : Fin.cast hfn (g (Fin.cast hfn.symm (ptA u))) = ptA u := by
        have := hgt 1; rw [h0f.1.2, htf.1.2] at this; exact this.symm
      rw [h2, hptA_ι] at h1; exact h1.symm
    obtain ⟨i0, hi0⟩ : ∃ i0, u i0 ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    have hmat_u := congrArg (c2MatTensorEquiv a₀ b).symm hu_fix
    have hgBw0_nz : gB w₀ ⟨0, by omega⟩ ≠ 0 := fun h0 => hi0 (by
      have h1 := congrFun (congrFun hmat_u i0) ⟨0, by omega⟩
      rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, h0, map_zero, zero_mul] at h1
      simp only [w₀, Pi.single_eq_same, map_one, one_mul] at h1
      exact h1.symm)
    have hgBw0_eq : gB w₀ = gB w₀ ⟨0, by omega⟩ • w₀ := funext fun m => by
      by_cases hm0 : m.1 = 0
      · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm0
        rw [hmeq]; change gB w₀ ⟨0, by omega⟩ = gB w₀ ⟨0, by omega⟩ * w₀ ⟨0, by omega⟩
        simp [w₀]
      · have hwm : w₀ m = 0 := Pi.single_eq_of_ne (M := fun _ => K_q) (fun h => hm0 (congrArg Fin.val h)) 1
        have hgAu_nz : gA u ≠ 0 := fun h0 => hi0 (by
          have h1 := congrFun (congrFun hmat_u i0) ⟨0, by omega⟩
          rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, h0] at h1
          simp only [Pi.zero_apply, mul_zero, w₀, Pi.single_eq_same, map_one, one_mul] at h1
          exact h1.symm)
        obtain ⟨i1, hi1⟩ : ∃ i1, gA u i1 ≠ 0 := by by_contra h; push Not at h; exact hgAu_nz (funext h)
        have h0 := congrFun (congrFun hmat_u i1) m
        rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul, hwm, map_zero, zero_mul] at h0
        have hm_zero : gB w₀ m = 0 := (algebraMap K_q K_Q).injective (by
          rw [map_zero]; exact (mul_eq_zero.1 h0).resolve_right hi1)
        change gB w₀ m = gB w₀ ⟨0, by omega⟩ * w₀ m
        rw [hm_zero, hwm, mul_zero]
    let cB : K_Q := algebraMap K_q K_Q (gB w₀ ⟨0, by omega⟩)
    have hcB_nz : cB ≠ 0 := (map_ne_zero _).2 hgBw0_nz
    have htm_eq : ∀ v : A, v ⊗ₜ[K_q] gB w₀ = (cB • v) ⊗ₜ[K_q] w₀ := fun v => by
      have hsc : (gB w₀ ⟨0, by omega⟩ : K_q) • v = cB • v := funext fun i => by
        change (gB w₀ ⟨0, by omega⟩ : K_q) • v i = cB * v i
        rw [Algebra.smul_def]
      rw [hgBw0_eq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hsc]
    have hcBu : cB • gA u = u := by
      rw [htm_eq] at hu_fix
      exact sub_eq_zero.1 (by by_contra hne; exact htmul_nz hne hw₀ (by rw [TensorProduct.sub_tmul, hu_fix, sub_self]))
    have ht2_eq : (fun i => eF (coordsA (t 2) i)) = cB • gA (fun i => eF (coordsA (t0 2) i)) := by
      have h1 := hact_pt (t0 2) ht0_a0; rw [← hgt 2, hcoordsA (t 2) ht_a0, htm_eq] at h1
      exact sub_eq_zero.1 (by by_contra hne; exact htmul_nz hne hw₀ (by rw [TensorProduct.sub_tmul, h1, sub_self]))
    exact ⟨g, σ, gA, gB, L, cB, hgG, hcB_nz, hL_diff, hgA_add, hgA_smul, hL_tmul, hcBu, ht2_eq⟩
  -- Helper: any `x ∈ X` with `x u = u` pushes `t0 ∈ hitsOf u B_orb` to `ptA (x (vecA (t0 2)))` in `hitsOf u B_orb`
  have hhits_pushX : ∀ (u : A) (B_orb : List (Fin 3 ↪ Fin n)) (t0 : Fin 3 ↪ Fin n) (x : Perm A),
      u ≠ 0 → B_orb ∈ orb3 → t0 ∈ hitsOf u B_orb → x ∈ X → x u = u →
      x (fun i => eF (coordsA (t0 2) i)) ∈ ((hitsOf u B_orb).map fun t i => eF (coordsA (t 2) i)).toFinset := by
    intro u B_orb t0 x hu hB ht0 hx hxu
    have h0f := (List.mem_filter.1 ht0).2; simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h0f
    obtain ⟨_, hz0, hz0e⟩ := h0f.2; have ht0_a0 : t0 2 ∈ a0 := hz0e ▸ hz0
    obtain ⟨g, hgG, hgs0, hgx⟩ := hX_in x hx
    let t2 : Fin 3 ↪ Fin n := t0.trans (Equiv.toEmbedding ((finCongr hfn).permCongr g))
    have ht2_in_B : t2 ∈ B_orb := (horb3_blk B_orb hB t0 (List.mem_filter.1 ht0).1 t2).2
      ⟨g, hgG, fun k => by simp [t2, Equiv.permCongr_apply, Fin.cast]⟩
    have ht2_0 : t2 0 = src0 := by simp [t2, Equiv.permCongr_apply, h0f.1.1]; exact hgs0
    have hgx_pt : ∀ v : A, Fin.cast hfn (g (Fin.cast hfn.symm (ptA v))) = ptA (x v) := fun v => by
      apply (Equiv.mk vecIdx idxVec hvi hiv).injective; change vecIdx _ = vecIdx _
      apply ι.injective; rw [hptA_ι]; exact hgx v w₀
    have ht2_1 : t2 1 = ptA u := by
      simp only [t2, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.permCongr_apply, h0f.1.2]
      exact (hgx_pt u).trans (congrArg ptA hxu)
    have ht2_2 : t2 2 = ptA (x (fun i => eF (coordsA (t0 2) i))) := by
      simp only [t2, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.permCongr_apply]
      conv_lhs => rw [ha0_eq_ptA (t0 2) ht0_a0]
      exact hgx_pt _
    have ht2_hits : t2 ∈ hitsOf u B_orb := List.mem_filter.2 ⟨ht2_in_B, by
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
      exact ⟨⟨ht2_0, ht2_1⟩, ⟨t2 2, ht2_2 ▸ hptA_in _, rfl⟩⟩⟩
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨t2, ht2_hits, by rw [ht2_2, hvecA_ptA]⟩)
  -- Helper: if `vecA (t0 2) ∈ K_Q • u`, then `(hitsOf u B_orb).length ≤ Q - 2 < targetSz`!
  have hhits_line_lt : ∀ (u : A) (B_orb : List (Fin 3 ↪ Fin n)) (t0 : Fin 3 ↪ Fin n),
      u ≠ 0 → B_orb ∈ orb3 → t0 ∈ hitsOf u B_orb →
      (∃ c : K_Q, (fun i => eF (coordsA (t0 2) i)) = c • u) →
      (hitsOf u B_orb).length < targetSz := by
    intro u B_orb t0 hu hB ht0 ⟨c0, hc0⟩
    have hsub : ((hitsOf u B_orb).map fun t i => eF (coordsA (t 2) i)).toFinset ⊆
        (Finset.univ.filter fun c : K_Q => c ≠ 0 ∧ c ≠ 1).image (· • u) := by
      intro v hv; rcases List.mem_map.1 (List.mem_toFinset.1 hv) with ⟨t, ht, rfl⟩
      obtain ⟨_, σ, gA, _, _, cB, _, hcB, _, _, hgA_smul, _, hcBu, ht2_eq⟩ := hhits_step u B_orb t0 t hu hB ht0 ht
      have htf := (List.mem_filter.1 ht).2; simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at htf
      obtain ⟨_, hzt, hzte⟩ := htf.2; have ht_a0 : t 2 ∈ a0 := hzte ▸ hzt
      have hveq : (fun i => eF (coordsA (t 2) i)) = σ c0 • u := by
        rw [ht2_eq, hc0, hgA_smul, smul_comm, hcBu]
      have hσ0 : σ c0 ≠ 0 := fun h0 => by
        have ht20 : t 2 = src0 := by rw [ha0_eq_ptA (t 2) ht_a0, hveq, h0, zero_smul, hptA_0]
        exact (t.injective.ne (by decide : (2 : Fin 3) ≠ 0)) (ht20.trans htf.1.1.symm)
      have hσ1 : σ c0 ≠ 1 := fun h1 => by
        have ht21 : t 2 = ptA u := by rw [ha0_eq_ptA (t 2) ht_a0, hveq, h1, one_smul]
        exact (t.injective.ne (by decide : (2 : Fin 3) ≠ 1)) (ht21.trans htf.1.2.symm)
      exact Finset.mem_image.2 ⟨σ c0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ0, hσ1⟩, hveq.symm⟩
    have hle : (hitsOf u B_orb).length ≤ p ^ dQ - 2 := by
      rw [(hhits_vecA u B_orb hB).2]
      calc _ ≤ ((Finset.univ.filter fun c : K_Q => c ≠ 0 ∧ c ≠ 1).image (· • u)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter fun c : K_Q => c ≠ 0 ∧ c ≠ 1).card := Finset.card_image_le
        _ = p ^ dQ - 2 := by
            have heq : (Finset.univ.filter fun c : K_Q => c ≠ 0 ∧ c ≠ 1) = (Finset.univ : Finset K_Q) \ {0, 1} := by
              ext c; simp [not_or]
            rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hQcard,
              Finset.card_pair (zero_ne_one : (0 : K_Q) ≠ 1)]
    have hgt : p ^ dQ - 2 < targetSz := by
      dsimp only [targetSz]
      have hpow : (p ^ dQ) ^ 3 ≤ (p ^ dQ) ^ (a₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hq3 : 4 * p ^ dQ ≤ (p ^ dQ) ^ 3 := by
        have hq2 : 4 ≤ (p ^ dQ) ^ 2 := by nlinarith
        have h1 : 4 * p ^ dQ ≤ (p ^ dQ) ^ 2 * p ^ dQ := Nat.mul_le_mul_right _ hq2
        linarith [show (p ^ dQ) ^ 2 * p ^ dQ = (p ^ dQ) ^ 3 by ring]
      omega
    omega
  -- Common `c2RecoverPolarForm` unfolding for full-slice case (`r0.length == a0.length - 1`, `basisU.length == a₀`)
  have hpol_unfold : c2RecoverPolarForm F vecIdx idxVec r0 a0 saBig coordsA orb3 src0 =
      let perpLists := probeU.map fun ui =>
        (orb3.filterMap fun B =>
          let hits := B.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
          if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups
      if perpLists.all (·.isEmpty) then some { xType := .sl, spB := none, suH := none, omegaQ := none }
      else if perpLists.all (·.length == targetSz) then
        let nVars := a₀ * (a₀ - 1) / 2
        let varIdx (j k : ℕ) : ℕ := if j < k then j * (2 * a₀ - j - 1) / 2 + (k - j - 1) else 0
        let pairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 < ·.1)).map (j, ·)
        let eqRows : List (Fin nVars → Fin dQ → ZMod p) :=
          (probeU.zip perpLists).flatMap fun (ui, perps) =>
            let cui := coordsA ui
            (ui :: perps).map fun v varCol =>
              let cv := coordsA v
              match pairs.find? fun pr => varIdx pr.1.1 pr.2.1 == varCol.1 with
              | none => fun _ => 0
              | some (j, k) => let t1 := c2FQMul F (cui j) (cv k); let t2 := c2FQMul F (cui k) (cv j); fun m => t1 m - t2 m
        match c2FQNullspace F nVars eqRows with
        | [sol] =>
          let getSol (idx : ℕ) : Fin dQ → ZMod p := if h : idx < nVars then sol ⟨idx, h⟩ else fun _ => 0
          let B : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
            if j.1 == k.1 then fun _ => 0 else if j.1 < k.1 then getSol (varIdx j.1 k.1) else fun m => -(getSol (varIdx k.1 j.1) m)
          if c2IsZeroQ (c2FQDet F a₀ B) then none else some { xType := .sp, spB := some B, suH := none, omegaQ := none }
        | _ => none
      else none := by
    unfold c2RecoverPolarForm; dsimp only
    rw [if_pos (beq_iff_eq.2 hr0_len)]
    have hnb : (basisU.length != a₀) = false := by simp [hbasisU_len]
    change (if (basisU.length != a₀) = true then none else _) = _
    rw [if_neg (by simp [hnb])]; rfl
  constructor
  · -- Case `.sl`
    intro hX_sl; rw [hpol_unfold]; dsimp only
    have hall_emp : (probeU.map fun ui =>
        (orb3.filterMap fun B =>
          let hits := B.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
          if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups).all (·.isEmpty) = true := by
      refine List.all_eq_true.2 fun l hl => ?_
      rcases List.mem_map.1 hl with ⟨ui, hui, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hprobeU_nz ui hui
      rw [List.isEmpty_iff]; refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
      have hw1 := List.mem_flatten.1 (List.mem_eraseDups.1 hw)
      rcases hw1 with ⟨lst, hlst, _⟩
      rcases List.mem_filterMap.1 hlst with ⟨B_orb, hB, hite⟩
      by_cases hlen : (hitsOf u B_orb).length = targetSz
      · have htgt_pos : 0 < targetSz := by
          dsimp only [targetSz]
          have h1 : p ^ dQ < (p ^ dQ) ^ 2 := by nlinarith
          have h2 : (p ^ dQ) ^ 2 ≤ (p ^ dQ) ^ (a₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        cases hhs : hitsOf u B_orb with
        | nil => rw [hhs] at hlen; simp at hlen; omega
        | cons t0 _ =>
          have ht0 : t0 ∈ hitsOf u B_orb := by rw [hhs]; exact List.mem_cons_self
          by_cases hcol : ∃ c : K_Q, (fun i => eF (coordsA (t0 2) i)) = c • u
          · exact absurd hlen (ne_of_lt (hhits_line_lt u B_orb t0 hu hB ht0 hcol))
          · push Not at hcol
            have hsup : (Finset.univ.filter fun v : A => ∀ c : K_Q, v ≠ c • u) ⊆
                ((hitsOf u B_orb).map fun t i => eF (coordsA (t 2) i)).toFinset := fun v hv => by
              obtain ⟨x, hx, hxu, hxv⟩ := c2_slv_stab_trans_compl (by omega) hu hcol (Finset.mem_filter.1 hv).2
              rw [← hxv]; exact hhits_pushX u B_orb t0 x hu hB ht0 (hX_sl.symm ▸ hx) hxu
            have hge : (p ^ dQ) ^ a₀ - p ^ dQ ≤ (hitsOf u B_orb).length := by
              rw [(hhits_vecA u B_orb hB).2]
              have hcard_c : (Finset.univ.filter fun v : A => ∀ c : K_Q, v ≠ c • u).card = (p ^ dQ) ^ a₀ - p ^ dQ := by
                have heq : (Finset.univ.filter fun v : A => ∀ c : K_Q, v ≠ c • u) =
                    (Finset.univ : Finset A) \ (Finset.univ.image fun c : K_Q => c • u) := by ext v; simp [eq_comm]
                rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun, hQcard, Fintype.card_fin,
                  Finset.card_image_of_injective _ (fun c₁ c₂ h => by
                    obtain ⟨i0, hi0⟩ : ∃ i0, u i0 ≠ 0 := by by_contra h'; push Not at h'; exact hu (funext h')
                    exact mul_right_cancel₀ hi0 (congrFun h i0)), Finset.card_univ, hQcard]
              rw [← hcard_c]; exact Finset.card_le_card hsup
            have hlt_tgt : targetSz < (p ^ dQ) ^ a₀ - p ^ dQ := by
              dsimp only [targetSz]
              have h1 : (p ^ dQ) ^ (a₀ - 1) < (p ^ dQ) ^ a₀ := Nat.pow_lt_pow_right (by omega) (by omega)
              have h2 : p ^ dQ ≤ (p ^ dQ) ^ (a₀ - 1) := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ a₀ - 1))
              omega
            omega
      · simp [hitsOf, beq_eq_false_iff_ne.2 hlen] at hite
    rw [if_pos hall_emp]
  · -- Case `.sp`
    intro B₀ hAlt hNd ha0_26 hX_sp hG_sp
    rw [hpol_unfold]; dsimp only
    have hskew : ∀ x y : A, B₀ x y = -B₀ y x := fun x y =>
      eq_neg_of_add_eq_zero_right (by have := hAlt (x + y); simp [map_add, hAlt x, hAlt y] at this; exact this)
    -- Characterize every `perpList` for `ui = ptA u`: exact set `{ptA v | B₀ u v = 0 ∧ ∀ c, v ≠ c • u}`, length `targetSz`!
    have hperp_card : ∀ u : A, u ≠ 0 →
        (Finset.univ.filter fun v : A => B₀ u v = 0 ∧ ∀ c : K_Q, v ≠ c • u).card = targetSz := by
      intro u hu
      let P0 := LinearMap.ker (B₀ u)
      haveI : Fintype P0 := Fintype.ofFinite P0
      have hP0_dim : Module.finrank K_Q P0 = a₀ - 1 := by
        obtain ⟨f0, hf0⟩ : ∃ f0, B₀ u f0 ≠ 0 := by by_contra h; push Not at h; exact hu (hNd.1 u h)
        have hsurj : Function.Surjective (B₀ u) := fun r =>
          ⟨(r * (B₀ u f0)⁻¹) • f0, by rw [map_smul, smul_eq_mul]; field_simp [hf0]⟩
        have hrk := LinearMap.finrank_range_add_finrank_ker (B₀ u)
        rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
        change 1 + Module.finrank K_Q P0 = a₀ at hrk; omega
      have hcardP0 : (Finset.univ.filter fun v : A => B₀ u v = 0).card = (p ^ dQ) ^ (a₀ - 1) := by
        rw [← Fintype.card_coe]; trans Fintype.card P0
        · exact Fintype.card_congr (Equiv.ofBijective (fun x => ⟨x.1, (Finset.mem_filter.1 x.2).2⟩)
            ⟨fun _ _ h => Subtype.ext (Subtype.mk.inj h), fun ⟨v, hv⟩ => ⟨⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩⟩)
        · rw [Module.card_eq_pow_finrank (K := K_Q), hQcard, hP0_dim]
      have heq : (Finset.univ.filter fun v : A => B₀ u v = 0 ∧ ∀ c : K_Q, v ≠ c • u) =
          (Finset.univ.filter fun v : A => B₀ u v = 0) \ (Finset.univ.image fun c : K_Q => c • u) := by
        ext v; simp [and_comm, eq_comm]
      have hsub_line : (Finset.univ.image fun c : K_Q => c • u) ⊆ Finset.univ.filter fun v : A => B₀ u v = 0 := by
        intro v hv; rcases Finset.mem_image.1 hv with ⟨c, _, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [map_smul, smul_eq_mul, hAlt u, mul_zero]⟩
      rw [heq, Finset.card_sdiff, Finset.inter_eq_left.2 hsub_line, hcardP0,
        Finset.card_image_of_injective _ (fun c₁ c₂ h => by
          obtain ⟨i0, hi0⟩ : ∃ i0, u i0 ≠ 0 := by by_contra h'; push Not at h'; exact hu (funext h')
          exact mul_right_cancel₀ hi0 (congrFun h i0)), Finset.card_univ, hQcard]
    have hperp_spec : ∀ u : A, u ≠ 0 →
        let pl := (orb3.filterMap fun B =>
          let hits := B.filter fun t => t 0 == src0 && t 1 == ptA u && a0.any (· == t 2)
          if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups
        pl.length = targetSz ∧ ∀ w : Fin n, w ∈ pl ↔ ∃ v : A, w = ptA v ∧ B₀ u v = 0 ∧ ∀ c : K_Q, v ≠ c • u := by
      intro u hu
      have htgt_pos : 0 < targetSz := by
        dsimp only [targetSz]
        have h1 : p ^ dQ < (p ^ dQ) ^ 2 := by nlinarith
        have h2 : (p ^ dQ) ^ 2 ≤ (p ^ dQ) ^ (a₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hB_exact : ∀ B_orb ∈ orb3, (hitsOf u B_orb).length = targetSz →
          ∀ w : Fin n, w ∈ (hitsOf u B_orb).map (· 2) ↔ ∃ v : A, w = ptA v ∧ B₀ u v = 0 ∧ ∀ c : K_Q, v ≠ c • u := by
        intro B_orb hB hlen
        cases hhs : hitsOf u B_orb with
        | nil => rw [hhs] at hlen; simp at hlen; omega
        | cons t0 _ =>
          have ht0 : t0 ∈ hitsOf u B_orb := by rw [hhs]; exact List.mem_cons_self
          have hv0_not : ∀ c : K_Q, (fun i => eF (coordsA (t0 2) i)) ≠ c • u := fun c hc =>
            ne_of_lt (hhits_line_lt u B_orb t0 hu hB ht0 ⟨c, hc⟩) hlen
          have hv0_perp : B₀ u (fun i => eF (coordsA (t0 2) i)) = 0 := by
            by_contra hnz
            -- Non-perp affine hyperplane has size `Q ^ (a₀ - 1) > targetSz`!
            have hsup : (Finset.univ.filter fun v : A => B₀ u v = B₀ u (fun i => eF (coordsA (t0 2) i))) ⊆
                ((hitsOf u B_orb).map fun t i => eF (coordsA (t 2) i)).toFinset := fun v hv => by
              obtain ⟨x, hx, hxu, hxv⟩ := c2_sp_stab_trans_nonperp (by omega) B₀ hAlt hNd hnz (Finset.mem_filter.1 hv).2
              rw [← hxv]; exact hhits_pushX u B_orb t0 x hu hB ht0 (hX_sp.symm ▸ hx) hxu
            have hcard_aff : (Finset.univ.filter fun v : A => B₀ u v = B₀ u (fun i => eF (coordsA (t0 2) i))).card =
                (p ^ dQ) ^ (a₀ - 1) := by
              let v0 : A := fun i => eF (coordsA (t0 2) i)
              have heq : (Finset.univ.filter fun v : A => B₀ u v = B₀ u v0) =
                  (Finset.univ.filter fun w : A => B₀ u w = 0).image (· + v0) := by
                ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro hv; exact ⟨v - v0, by rw [map_sub, hv, sub_self], sub_add_cancel v v0⟩
                · rintro ⟨w, hw, rfl⟩; rw [map_add, hw, zero_add]
              rw [heq, Finset.card_image_of_injective _ (add_left_injective v0)]
              let P0 := LinearMap.ker (B₀ u); haveI : Fintype P0 := Fintype.ofFinite P0
              have hP0_dim : Module.finrank K_Q P0 = a₀ - 1 := by
                have hsurj : Function.Surjective (B₀ u) := fun r =>
                  ⟨(r * (B₀ u v0)⁻¹) • v0, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hnz, mul_one]⟩
                have hrk := LinearMap.finrank_range_add_finrank_ker (B₀ u)
                rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_self] at hrk
                change 1 + Module.finrank K_Q P0 = a₀ at hrk; omega
              rw [← Fintype.card_coe]; trans Fintype.card P0
              · exact Fintype.card_congr (Equiv.ofBijective (fun x => ⟨x.1, (Finset.mem_filter.1 x.2).2⟩)
                  ⟨fun _ _ h => Subtype.ext (Subtype.mk.inj h), fun ⟨v, hv⟩ => ⟨⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩⟩)
              · rw [Module.card_eq_pow_finrank (K := K_Q), hQcard, hP0_dim]
            have hge : (p ^ dQ) ^ (a₀ - 1) ≤ (hitsOf u B_orb).length := by
              rw [(hhits_vecA u B_orb hB).2, ← hcard_aff]; exact Finset.card_le_card hsup
            have hlt : targetSz < (p ^ dQ) ^ (a₀ - 1) := by dsimp only [targetSz]; omega
            omega
          intro w; constructor
          · intro hw; rcases List.mem_map.1 hw with ⟨t, ht', rfl⟩
            have ht : t ∈ hitsOf u B_orb := hhs.symm ▸ ht'
            obtain ⟨g, σ, gA, gB, L, cB, hgG, hcB, hL_diff, hgA_add, hgA_smul, hL_tmul, hcBu, ht2_eq⟩ :=
              hhits_step u B_orb t0 t hu hB ht0 ht
            have htf := (List.mem_filter.1 ht).2; simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at htf
            obtain ⟨_, hzt, hzte⟩ := htf.2; have ht_a0 : t 2 ∈ a0 := hzte ▸ hzt
            have hgA_sp : gA ∈ GammaSp K_Q A B₀ := hG_sp g hgG gA gB L hL_diff hL_tmul
            obtain ⟨τ, μ, hμ, _, _, hB_sim⟩ := hgA_sp
            refine ⟨fun i => eF (coordsA (t 2) i), ha0_eq_ptA (t 2) ht_a0, ?_, fun c hc => ?_⟩
            · rw [ht2_eq, ← hcBu, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
                hB_sim, hv0_perp, map_zero, mul_zero, mul_zero, mul_zero]
            · rw [ht2_eq, ← hcBu, smul_comm] at hc
              have hgA_eq : gA (fun i => eF (coordsA (t0 2) i)) = gA (σ.symm c • u) := by
                rw [hgA_smul, σ.apply_symm_apply]; exact smul_right_injective A hcB hc
              exact hv0_not (σ.symm c) (gA.injective hgA_eq)
          · rintro ⟨v, rfl, hvp, hvnot⟩
            obtain ⟨x, hx, hxu, hxv⟩ := c2_sp_stab_transitive_perp (by omega) B₀ hAlt hNd hu hv0_perp hv0_not hvp hvnot
            have hmem := hhits_pushX u B_orb t0 x hu hB ht0 (hX_sp.symm ▸ hx) hxu
            rcases List.mem_map.1 (List.mem_toFinset.1 hmem) with ⟨t, ht, htv⟩
            have htf := (List.mem_filter.1 ht).2; simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at htf
            obtain ⟨_, hzt, hzte⟩ := htf.2
            exact List.mem_map.2 ⟨t, hhs ▸ ht, by rw [ha0_eq_ptA (t 2) (hzte ▸ hzt), htv, hxv]⟩
      -- Existence of a `B_orb ∈ orb3` achieving `targetSz`
      have hB_ex : ∃ B_orb ∈ orb3, (hitsOf u B_orb).length = targetSz := by
        have hne_p : (Finset.univ.filter fun v : A => B₀ u v = 0 ∧ ∀ c : K_Q, v ≠ c • u).Nonempty :=
          Finset.card_pos.1 (by rw [hperp_card u hu]; exact htgt_pos)
        obtain ⟨v0, hv0_f⟩ := hne_p
        obtain ⟨hv0_p, hv0_not⟩ := (Finset.mem_filter.1 hv0_f).2
        have hv0_nz : v0 ≠ 0 := fun h0 => hv0_not 0 (by simp [h0])
        have h01 : src0 ≠ ptA u := fun h => hu (hptA_inj (hptA_0.trans h)).symm
        have h02 : src0 ≠ ptA v0 := fun h => hv0_nz (hptA_inj (hptA_0.trans h)).symm
        have h12 : ptA u ≠ ptA v0 := fun h => hv0_not 1 (by simpa using (hptA_inj h).symm)
        let t0 : Fin 3 ↪ Fin n := ⟨![src0, ptA u, ptA v0], fun a1 a2 h => by
          fin_cases a1 <;> fin_cases a2 <;>
            first | rfl | exact absurd h h01 | exact absurd h h01.symm | exact absurd h h02
                  | exact absurd h h02.symm | exact absurd h h12 | exact absurd h h12.symm⟩
        obtain ⟨B_orb, hB, ht0_B⟩ := horb3_cov t0
        have ht0_h : t0 ∈ hitsOf u B_orb := List.mem_filter.2 ⟨ht0_B, by
          simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
          exact ⟨⟨rfl, rfl⟩, ⟨ptA v0, hptA_in v0, rfl⟩⟩⟩
        have hset_eq : ((hitsOf u B_orb).map fun t i => eF (coordsA (t 2) i)).toFinset =
            Finset.univ.filter fun v : A => B₀ u v = 0 ∧ ∀ c : K_Q, v ≠ c • u := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hv; rcases List.mem_map.1 (List.mem_toFinset.1 hv) with ⟨t, ht, rfl⟩
            obtain ⟨g, σ, gA, gB, L, cB, hgG, hcB, hL_diff, _, hgA_smul, hL_tmul, hcBu, ht2_eq⟩ :=
              hhits_step u B_orb t0 t hu hB ht0_h ht
            obtain ⟨τ, μ, hμ, _, _, hB_sim⟩ := hG_sp g hgG gA gB L hL_diff hL_tmul
            have ht02 : (fun i => eF (coordsA (t0 2) i)) = v0 := hvecA_ptA v0
            rw [ht02] at ht2_eq
            refine ⟨by rw [ht2_eq, ← hcBu, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
              hB_sim, hv0_p, map_zero, mul_zero, mul_zero, mul_zero], fun c hc => ?_⟩
            rw [ht2_eq, ← hcBu, smul_comm] at hc
            exact hv0_not (σ.symm c) (gA.injective (by rw [hgA_smul, σ.apply_symm_apply]; exact smul_right_injective A hcB hc))
          · rintro ⟨hvp, hvnot⟩
            obtain ⟨x, hx, hxu, hxv⟩ := c2_sp_stab_transitive_perp (by omega) B₀ hAlt hNd hu hv0_p hv0_not hvp hvnot
            have h1 := hhits_pushX u B_orb t0 x hu hB ht0_h (hX_sp.symm ▸ hx) hxu
            rwa [show (fun i => eF (coordsA (t0 2) i)) = v0 from hvecA_ptA v0, hxv] at h1
        exact ⟨B_orb, hB, by rw [(hhits_vecA u B_orb hB).2, hset_eq, hperp_card u hu]⟩
      set pl := (orb3.filterMap fun B =>
        let hits := B.filter fun t => t 0 == src0 && t 1 == ptA u && a0.any (· == t 2)
        if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups
      have hpl_iff : ∀ w : Fin n, w ∈ pl ↔ ∃ v : A, w = ptA v ∧ B₀ u v = 0 ∧ ∀ c : K_Q, v ≠ c • u := fun w => by
        constructor
        · intro hw
          rcases List.mem_flatten.1 (List.mem_eraseDups.1 hw) with ⟨lst, hlst, hwl⟩
          rcases List.mem_filterMap.1 hlst with ⟨B_orb, hB, hite⟩
          by_cases hl : (hitsOf u B_orb).length = targetSz
          · simp only [hitsOf, hl, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hite
            exact (hB_exact B_orb hB hl w).1 (hite ▸ hwl)
          · simp [hitsOf, beq_eq_false_iff_ne.2 hl] at hite
        · intro hw
          obtain ⟨B_orb, hB, hlen⟩ := hB_ex
          refine List.mem_eraseDups.2 (List.mem_flatten.2 ⟨(hitsOf u B_orb).map (· 2),
            List.mem_filterMap.2 ⟨B_orb, hB, by simp [hitsOf, hlen]⟩, (hB_exact B_orb hB hlen w).2 hw⟩)
      have hpl_len : pl.length = targetSz := by
        rw [← List.toFinset_card_of_nodup (c2_nodup_eraseDups _),
          show pl.toFinset = (Finset.univ.filter fun v : A => B₀ u v = 0 ∧ ∀ c : K_Q, v ≠ c • u).image ptA from by
            ext w; simp only [List.mem_toFinset, hpl_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨v, hw, h1, h2⟩ => ⟨v, ⟨h1, h2⟩, hw.symm⟩, fun ⟨v, ⟨h1, h2⟩, hw⟩ => ⟨v, hw.symm, h1, h2⟩⟩,
          Finset.card_image_of_injective _ hptA_inj, hperp_card u hu]
      exact ⟨hpl_len, hpl_iff⟩
    set perpLists := probeU.map fun ui =>
      (orb3.filterMap fun B =>
        let hits := B.filter fun t => t 0 == src0 && t 1 == ui && a0.any (· == t 2)
        if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups
    have hnot_emp : perpLists.all (·.isEmpty) = false := by
      refine Bool.eq_false_iff.2 fun h => ?_
      have hu0_in : ptA (e_i ⟨0, by omega⟩) ∈ probeU := List.mem_append_left _ (by rw [hbasisU_eq]; exact List.mem_map.2 ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩)
      have h1 := List.all_eq_true.1 h _ (List.mem_map.2 ⟨ptA (e_i ⟨0, by omega⟩), hu0_in, rfl⟩)
      have hlen := (hperp_spec (e_i ⟨0, by omega⟩) (fun h0 => by
        have h2 : e_i ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
        simp [e_i] at h2)).1
      rw [List.isEmpty_iff] at h1; rw [h1] at hlen; simp only [List.length_nil] at hlen
      dsimp only [targetSz] at hlen
      have hq2 : p ^ dQ < (p ^ dQ) ^ 2 := by nlinarith
      have hq3 : (p ^ dQ) ^ 2 ≤ (p ^ dQ) ^ (a₀ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hall_sz : perpLists.all (·.length == targetSz) = true := List.all_eq_true.2 fun l hl => by
      rcases List.mem_map.1 hl with ⟨ui, hui, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hprobeU_nz ui hui
      exact beq_iff_eq.2 (hperp_spec u hu).1
    rw [if_neg (by simp [hnot_emp]), if_pos hall_sz]
    -- Exact bijection between `{(j, k) | j < k < a₀}` and `Fin nVars` via `varIdx`!
    set nVars := a₀ * (a₀ - 1) / 2
    set varIdx : ℕ → ℕ → ℕ := fun j k => if j < k then j * (2 * a₀ - j - 1) / 2 + (k - j - 1) else 0
    set pairs := (List.finRange a₀).flatMap fun j => ((List.finRange a₀).filter (j.1 < ·.1)).map (j, ·)
    have heven_f : ∀ m : ℕ, m ≤ a₀ → 2 ∣ m * (2 * a₀ - m - 1) := fun m hm => by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨t * (2 * a₀ - (t + t) - 1), by ring⟩
      · rw [ht]
        refine ⟨(2 * t + 1) * (a₀ - t - 1), ?_⟩
        zify [show 2 * t + 1 ≤ 2 * a₀ by omega, show 1 ≤ 2 * a₀ - (2 * t + 1) by omega,
          show t ≤ a₀ by omega, show 1 ≤ a₀ - t by omega]
        ring
    have hcmp_nat : ∀ j k m : ℕ, j < k → k < a₀ → j < m → m ≤ a₀ →
        j * (2 * a₀ - j - 1) + 2 * (k - j - 1) < m * (2 * a₀ - m - 1) := fun j k m hjk hka hjm hma => by
      zify [show j ≤ 2 * a₀ by omega, show 1 ≤ 2 * a₀ - j by omega,
        show m ≤ 2 * a₀ by omega, show 1 ≤ 2 * a₀ - m by omega,
        show j ≤ k by omega, show 1 ≤ k - j by omega]
      nlinarith [show (j : ℤ) + 1 ≤ (m : ℤ) by omega, show (k : ℤ) ≤ (a₀ : ℤ) - 1 by omega,
        show (m : ℤ) ≤ (a₀ : ℤ) by omega]
    have hvar_lt : ∀ j k : Fin a₀, j.1 < k.1 → varIdx j.1 k.1 < nVars := fun j k hjk => by
      dsimp only [varIdx, nVars]; rw [if_pos hjk]
      have hk_lt : k.1 < a₀ := k.2
      have h1 := Nat.mul_div_cancel' (heven_f j.1 (by omega))
      have h2 := Nat.mul_div_cancel' (show 2 ∣ a₀ * (a₀ - 1) by simpa [show 2 * a₀ - a₀ - 1 = a₀ - 1 by omega] using heven_f a₀ le_rfl)
      have hcmp : j.1 * (2 * a₀ - j.1 - 1) + 2 * (k.1 - j.1 - 1) < a₀ * (a₀ - 1) := by
        simpa [show 2 * a₀ - a₀ - 1 = a₀ - 1 by omega] using hcmp_nat j.1 k.1 a₀ hjk hk_lt (by omega) le_rfl
      omega
    have hvar_inj : ∀ j₁ k₁ j₂ k₂ : Fin a₀, j₁.1 < k₁.1 → j₂.1 < k₂.1 →
        varIdx j₁.1 k₁.1 = varIdx j₂.1 k₂.1 → j₁ = j₂ ∧ k₁ = k₂ := by
      have hmono : ∀ j₁ k₁ j₂ k₂ : Fin a₀, j₁.1 < k₁.1 → j₂.1 < k₂.1 → j₁.1 < j₂.1 →
          varIdx j₁.1 k₁.1 < varIdx j₂.1 k₂.1 := fun j₁ k₁ j₂ k₂ h1 h2 hj => by
        dsimp only [varIdx]; rw [if_pos h1, if_pos h2]
        have hk1_lt : k₁.1 < a₀ := k₁.2; have hk2_lt : k₂.1 < a₀ := k₂.2
        have h1' := Nat.mul_div_cancel' (heven_f j₁.1 (by omega))
        have h2' := Nat.mul_div_cancel' (heven_f j₂.1 (by omega))
        have hcmp := hcmp_nat j₁.1 k₁.1 j₂.1 h1 hk1_lt hj (by omega)
        omega
      intro j₁ k₁ j₂ k₂ h1 h2 heq
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | hej | hgt
      · exact absurd heq (ne_of_lt (hmono j₁ k₁ j₂ k₂ h1 h2 hlt))
      · have hj : j₁ = j₂ := Fin.ext hej; subst hj
        dsimp only [varIdx] at heq; rw [if_pos h1, if_pos h2] at heq
        exact ⟨rfl, Fin.ext (by omega)⟩
      · exact absurd heq.symm (ne_of_lt (hmono j₂ k₂ j₁ k₁ h2 h1 hgt))
    let pairType := {pr : Fin a₀ × Fin a₀ // pr.1.1 < pr.2.1}
    have hpair_card : Fintype.card pairType = nVars := by
      have hcard : (Finset.univ.filter fun pr : Fin a₀ × Fin a₀ => pr.1.1 < pr.2.1).card = nVars := by
        have hsum : (Finset.univ.filter fun pr : Fin a₀ × Fin a₀ => pr.1.1 < pr.2.1).card =
            ∑ j : Fin a₀, (a₀ - 1 - j.1) := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.card_filter]
          have hbij : (Finset.univ.filter fun k : Fin a₀ => j.1 < k.1).card = (Finset.range (a₀ - 1 - j.1)).card :=
            Finset.card_bij (fun k _ => k.1 - j.1 - 1) (fun k hk => by simp at hk ⊢; have := k.2; omega)
              (fun k₁ h₁ k₂ h₂ h => by simp at h₁ h₂; exact Fin.ext (by omega))
              (fun m hm => by
                simp only [Finset.mem_range] at hm
                exact ⟨⟨j.1 + 1 + m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
                  by dsimp only; omega⟩)
          rw [hbij, Finset.card_range]
        rw [hsum]
        have hind_s : ∀ m : ℕ, ∑ i ∈ Finset.range m, (m - 1 - i) = m * (m - 1) / 2 := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, add_zero]
            have h1 : ∑ i ∈ Finset.range m, (m - i) = ∑ i ∈ Finset.range m, ((m - 1 - i) + 1) :=
              Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.1 hi; omega
            rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, ih]
            have he : 2 ∣ m * (m - 1) := by
              rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact ⟨t * (t + t - 1), by ring⟩
              · exact ⟨(2 * t + 1) * t, by zify [show 1 ≤ 2 * t + 1 by omega]; ring⟩
            have he2 : 2 ∣ (m + 1) * m := by
              rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact ⟨(t + t + 1) * t, by ring⟩
              · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
            have h2 := Nat.mul_div_cancel' he; have h3 := Nat.mul_div_cancel' he2
            cases m with | zero => simp | succ m' => simp only [Nat.add_sub_cancel] at *; nlinarith
        rw [Fin.sum_univ_eq_sum_range (fun i => a₀ - 1 - i), hind_s]
      rw [← hcard, ← Fintype.card_coe]; exact Fintype.card_congr (Equiv.ofBijective
        (fun x => ⟨x.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩)
        ⟨fun _ _ h => Subtype.ext (Subtype.mk.inj h), fun ⟨p, hp⟩ => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, rfl⟩⟩)
    let ePair : pairType ≃ Fin nVars := Equiv.ofBijective
      (fun x => ⟨varIdx x.1.1.1 x.1.2.1, hvar_lt x.1.1 x.1.2 x.2⟩)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h =>
        Subtype.ext (Prod.ext (hvar_inj x.1.1 x.1.2 y.1.1 y.1.2 x.2 y.2 (congrArg Fin.val h)).1
          (hvar_inj x.1.1 x.1.2 y.1.1 y.1.2 x.2 y.2 (congrArg Fin.val h)).2), by rw [hpair_card, Fintype.card_fin]⟩)
    have hpairs_find : ∀ varCol : Fin nVars,
        (pairs.find? fun pr => varIdx pr.1.1 pr.2.1 == varCol.1) = some (ePair.symm varCol).1 := fun varCol => by
      have hmem_p : ∀ pr : Fin a₀ × Fin a₀, pr ∈ pairs ↔ pr.1.1 < pr.2.1 := fun pr => by
        simp only [pairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨a, b, hlt, heq⟩ => by rw [← heq]; exact hlt, fun h => ⟨pr.1, pr.2, h, rfl⟩⟩
      cases hf : pairs.find? fun pr => varIdx pr.1.1 pr.2.1 == varCol.1 with
      | none =>
        exfalso
        have hn := List.find?_eq_none.1 hf (ePair.symm varCol).1 ((hmem_p _).2 (ePair.symm varCol).2)
        have hv : varIdx (ePair.symm varCol).1.1.1 (ePair.symm varCol).1.2.1 = varCol.1 :=
          congrArg Fin.val (ePair.apply_symm_apply varCol)
        simp [hv] at hn
      | some pr =>
        have hpr_lt : pr.1.1 < pr.2.1 := (hmem_p pr).1 (List.mem_of_find?_eq_some hf)
        have hpr_eq : varIdx pr.1.1 pr.2.1 = varCol.1 :=
          beq_iff_eq.1 (List.find?_some (p := fun pr : Fin a₀ × Fin a₀ => varIdx pr.1.1 pr.2.1 == varCol.1) hf)
        have h1 : ePair ⟨pr, hpr_lt⟩ = varCol := Fin.ext hpr_eq
        exact congrArg some (congrArg Subtype.val ((ePair.eq_symm_apply.2 h1)))
    -- Evaluate `∑ varCol, eF (row varCol) * x varCol = B_x (vecA ui) (vecA w)`!
    let mkB (x : Fin nVars → K_Q) : LinearMap.BilinForm K_Q A :=
      LinearMap.mk₂ K_Q
        (fun u v => ∑ j : Fin a₀, ∑ k : Fin a₀,
          u j * (if h1 : j.1 = k.1 then 0 else if h2 : j.1 < k.1 then x ⟨varIdx j.1 k.1, hvar_lt j k h2⟩
            else -x ⟨varIdx k.1 j.1, hvar_lt k j (by omega)⟩) * v k)
        (fun u₁ u₂ v => by
          change ∑ j : Fin a₀, ∑ k : Fin a₀, (u₁ j + u₂ j) * _ * v k = _
          simp only [add_mul, Finset.sum_add_distrib])
        (fun c u v => by
          change ∑ j : Fin a₀, ∑ k : Fin a₀, (c * u j) * _ * v k = c * ∑ j : Fin a₀, ∑ k : Fin a₀, _
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring)
        (fun u v₁ v₂ => by
          change ∑ j : Fin a₀, ∑ k : Fin a₀, u j * _ * (v₁ k + v₂ k) = _
          simp only [mul_add, Finset.sum_add_distrib])
        (fun c u v => by
          change ∑ j : Fin a₀, ∑ k : Fin a₀, u j * _ * (c * v k) = c * ∑ j : Fin a₀, ∑ k : Fin a₀, _
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring)
    have hmkB_alt : ∀ x u, mkB x u u = 0 := fun x u => by
      change ∑ j : Fin a₀, ∑ k : Fin a₀, u j * _ * u k = 0
      let term (j k : Fin a₀) : K_Q := u j * (if h1 : j.1 = k.1 then 0 else if h2 : j.1 < k.1 then x ⟨varIdx j.1 k.1, hvar_lt j k h2⟩
        else -x ⟨varIdx k.1 j.1, hvar_lt k j (by omega)⟩) * u k
      have hanti : ∀ j k, term j k + term k j = 0 := fun j k => by
        dsimp only [term]; rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
        · rw [dif_neg (ne_of_lt hlt), dif_pos hlt, dif_neg (ne_of_gt hlt), dif_neg (not_lt.2 (le_of_lt hlt))]; ring
        · rw [dif_pos heq, dif_pos heq.symm]; ring
        · rw [dif_neg (ne_of_gt hgt), dif_neg (not_lt.2 (le_of_lt hgt)), dif_neg (ne_of_lt hgt), dif_pos hgt]; ring
      -- Split into `j < k` and `k < j`!
      have hsum_split : ∑ j : Fin a₀, ∑ k : Fin a₀, term j k =
          ∑ p : pairType, (term p.1.1 p.1.2 + term p.1.2 p.1.1) := by
        rw [← Fintype.sum_prod_type']
        let Slt := Finset.univ.filter fun p : Fin a₀ × Fin a₀ => p.1.1 < p.2.1
        let Sgt := Finset.univ.filter fun p : Fin a₀ × Fin a₀ => p.2.1 < p.1.1
        have hzero_eq : ∀ p : Fin a₀ × Fin a₀, p ∉ Slt ∪ Sgt → term p.1 p.2 = 0 := fun p hp => by
          simp only [Finset.mem_union, Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
          have heq : p.1.1 = p.2.1 := by omega
          simp [term, heq]
        rw [← Finset.sum_subset (Finset.subset_univ (Slt ∪ Sgt)) (fun p _ hp => hzero_eq p hp),
          Finset.sum_union (Finset.disjoint_filter.2 fun p _ h1 h2 => by omega)]
        have hswap : ∑ p ∈ Sgt, term p.1 p.2 = ∑ p ∈ Slt, term p.2 p.1 :=
          Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => by simp [Slt, Sgt] at hp ⊢; exact hp)
            (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
            (fun p hp => ⟨(p.2, p.1), by simp [Slt, Sgt] at hp ⊢; exact hp, rfl⟩) (fun _ _ => rfl)
        rw [hswap, ← Finset.sum_add_distrib]
        exact (Finset.sum_bij (fun (p : pairType) _ => p.1) (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      rw [hsum_split]; exact Finset.sum_eq_zero fun p _ => hanti p.1.1 p.1.2
    have hrow_eval : ∀ (ui w : Fin n) (x : Fin nVars → K_Q),
        ∑ varCol : Fin nVars, eF (match pairs.find? fun pr => varIdx pr.1.1 pr.2.1 == varCol.1 with
          | none => fun _ => 0
          | some (j, k) => let t1 := c2FQMul F (coordsA ui j) (coordsA w k); let t2 := c2FQMul F (coordsA ui k) (coordsA w j); fun m => t1 m - t2 m) * x varCol =
        mkB x (fun i => eF (coordsA ui i)) (fun i => eF (coordsA w i)) := fun ui w x => by
      have h1 : ∀ varCol : Fin nVars,
          eF (match pairs.find? fun pr => varIdx pr.1.1 pr.2.1 == varCol.1 with
            | none => fun _ => 0
            | some (j, k) => let t1 := c2FQMul F (coordsA ui j) (coordsA w k); let t2 := c2FQMul F (coordsA ui k) (coordsA w j); fun m => t1 m - t2 m) * x varCol =
          (eF (coordsA ui (ePair.symm varCol).1.1) * eF (coordsA w (ePair.symm varCol).1.2) -
            eF (coordsA ui (ePair.symm varCol).1.2) * eF (coordsA w (ePair.symm varCol).1.1)) * x varCol := fun varCol => by
        rw [hpairs_find varCol]; dsimp only; rw [c2FQ_map_sub he0 heAdd, heMul, heMul]
      simp_rw [h1]; rw [← Equiv.sum_comp ePair]
      simp only [Equiv.symm_apply_apply]
      change ∑ p : pairType, (eF (coordsA ui p.1.1) * eF (coordsA w p.1.2) - eF (coordsA ui p.1.2) * eF (coordsA w p.1.1)) * x (ePair p) =
        ∑ j : Fin a₀, ∑ k : Fin a₀, eF (coordsA ui j) * _ * eF (coordsA w k)
      rw [← Fintype.sum_prod_type']
      let Slt := Finset.univ.filter fun p : Fin a₀ × Fin a₀ => p.1.1 < p.2.1
      let Sgt := Finset.univ.filter fun p : Fin a₀ × Fin a₀ => p.2.1 < p.1.1
      rw [← Finset.sum_subset (Finset.subset_univ (Slt ∪ Sgt)) (fun p _ hp => by
          simp only [Finset.mem_union, Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
          have heq : p.1.1 = p.2.1 := by omega
          rw [dif_pos heq, mul_zero, zero_mul]),
        Finset.sum_union (Finset.disjoint_filter.2 fun p _ h1 h2 => by omega)]
      have hswap : ∑ p ∈ Sgt, eF (coordsA ui p.1) *
            (if h1 : p.1.1 = p.2.1 then 0 else if h2 : p.1.1 < p.2.1 then x ⟨varIdx p.1.1 p.2.1, hvar_lt p.1 p.2 h2⟩
              else -x ⟨varIdx p.2.1 p.1.1, hvar_lt p.2 p.1 (by omega)⟩) * eF (coordsA w p.2) =
          ∑ p ∈ Slt, eF (coordsA ui p.2) *
            (if h1 : p.2.1 = p.1.1 then 0 else if h2 : p.2.1 < p.1.1 then x ⟨varIdx p.2.1 p.1.1, hvar_lt p.2 p.1 h2⟩
              else -x ⟨varIdx p.1.1 p.2.1, hvar_lt p.1 p.2 (by omega)⟩) * eF (coordsA w p.1) :=
        Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => by simp [Slt, Sgt] at hp ⊢; exact hp)
          (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun p hp => ⟨(p.2, p.1), by simp [Slt, Sgt] at hp ⊢; exact hp, rfl⟩)
          (fun _ _ => rfl)
      symm
      rw [hswap, ← Finset.sum_add_distrib]
      refine (Finset.sum_bij (fun (p : pairType) _ => p.1) (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun p _ => ?_)).symm
      rw [dif_neg (ne_of_lt p.2), dif_pos p.2, dif_neg (ne_of_gt p.2), dif_neg (not_lt.2 (le_of_lt p.2))]
      change (eF (coordsA ui p.1.1) * eF (coordsA w p.1.2) - eF (coordsA ui p.1.2) * eF (coordsA w p.1.1)) *
        x ⟨varIdx p.1.1.1 p.1.2.1, hvar_lt p.1.1 p.1.2 p.2⟩ = _
      ring
    -- Characterize the kernel of `eqRows` as exact 1D line `K_Q • x₀`!
    set eqRows : List (Fin nVars → Fin dQ → ZMod p) :=
      (probeU.zip perpLists).flatMap fun (ui, perps) =>
        let cui := coordsA ui
        (ui :: perps).map fun v varCol =>
          let cv := coordsA v
          match pairs.find? fun pr => varIdx pr.1.1 pr.2.1 == varCol.1 with
          | none => fun _ => 0
          | some (j, k) => let t1 := c2FQMul F (cui j) (cv k); let t2 := c2FQMul F (cui k) (cv j); fun m => t1 m - t2 m
    let x₀ : Fin nVars → K_Q := fun varCol => B₀ (e_i (ePair.symm varCol).1.1) (e_i (ePair.symm varCol).1.2)
    have hmkB_x₀ : ∀ u v : A, mkB x₀ u v = B₀ u v := fun u v => by
      have hB_exp : B₀ u v = ∑ j : Fin a₀, ∑ k : Fin a₀, u j * B₀ (e_i j) (e_i k) * v k := by
        have hu_e : u = ∑ j : Fin a₀, u j • e_i j := by
          ext i; rw [Finset.sum_apply, Finset.sum_eq_single i
            (fun j _ hj => by change u j * e_i j i = 0; rw [show e_i j i = 0 from Pi.single_eq_of_ne (Ne.symm hj) 1, mul_zero])
            (fun h => absurd (Finset.mem_univ i) h)]
          change u i = u i * e_i i i; rw [show e_i i i = 1 from Pi.single_eq_same i 1, mul_one]
        have hv_e : v = ∑ k : Fin a₀, v k • e_i k := by
          ext i; rw [Finset.sum_apply, Finset.sum_eq_single i
            (fun k _ hk => by change v k * e_i k i = 0; rw [show e_i k i = 0 from Pi.single_eq_of_ne (Ne.symm hk) 1, mul_zero])
            (fun h => absurd (Finset.mem_univ i) h)]
          change v i = v i * e_i i i; rw [show e_i i i = 1 from Pi.single_eq_same i 1, mul_one]
        conv_lhs => rw [hu_e, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hv_e, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul]; ring
      rw [hB_exp]; change ∑ j : Fin a₀, ∑ k : Fin a₀, u j * _ * v k = _
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      congr 2; rcases lt_trichotomy j.1 k.1 with hlt | heq | hgt
      · rw [dif_neg (ne_of_lt hlt), dif_pos hlt]
        have heq_p : ePair.symm ⟨varIdx j.1 k.1, hvar_lt j k hlt⟩ = ⟨(j, k), hlt⟩ := ePair.symm_apply_eq.2 rfl
        simp [x₀, heq_p]
      · have hjk : j = k := Fin.ext heq; subst hjk; rw [dif_pos rfl, hAlt]
      · rw [dif_neg (ne_of_gt hgt), dif_neg (not_lt.2 (le_of_lt hgt))]
        have heq_p : ePair.symm ⟨varIdx k.1 j.1, hvar_lt k j hgt⟩ = ⟨(k, j), hgt⟩ := ePair.symm_apply_eq.2 rfl
        simp [x₀, heq_p, hskew (e_i j) (e_i k)]
    have hx₀_nz : x₀ ≠ 0 := fun h0 => by
      have h1 : ∀ v : A, B₀ (e_i ⟨0, by omega⟩) v = 0 := fun v => by
        rw [← hmkB_x₀]; change ∑ j : Fin a₀, ∑ k : Fin a₀, _ = 0
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
          split_ifs <;> simp [h0]
      have h0 : e_i ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := congrFun (hNd.1 _ h1) ⟨0, by omega⟩
      simp [e_i] at h0
    have hker_iff : ∀ x : Fin nVars → K_Q, (∀ row ∈ eqRows, ∑ j : Fin nVars, eF (row j) * x j = 0) ↔ ∃ c : K_Q, x = c • x₀ := by
      intro x; constructor
      · intro horth
        have hprobe_perp : ∀ (u : A), ptA u ∈ probeU → u ≠ 0 → ∀ w : A, B₀ u w = 0 → mkB x u w = 0 := by
          intro u hui hu w hBw
          by_cases hcol : ∃ c : K_Q, w = c • u
          · rcases hcol with ⟨c, rfl⟩; rw [map_smul, smul_eq_mul, hmkB_alt x u, mul_zero]
          · push Not at hcol
            have hzip_mem : (ptA u, (orb3.filterMap fun B =>
                let hits := B.filter fun t => t 0 == src0 && t 1 == ptA u && a0.any (· == t 2)
                if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups) ∈ probeU.zip perpLists := by
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hui
              refine List.mem_iff_getElem.2 ⟨idx, by simp [perpLists, hidx], ?_⟩
              simp [perpLists, hget]
            have hw_in_p := (hperp_spec u hu).2 (ptA w) |>.2 ⟨w, rfl, hBw, hcol⟩
            have hrow_in : (fun varCol : Fin nVars =>
                match pairs.find? fun pr => varIdx pr.1.1 pr.2.1 == varCol.1 with
                | none => fun _ => 0
                | some (j, k) => let t1 := c2FQMul F (coordsA (ptA u) j) (coordsA (ptA w) k);
                    let t2 := c2FQMul F (coordsA (ptA u) k) (coordsA (ptA w) j); fun m => t1 m - t2 m) ∈ eqRows :=
              List.mem_flatMap.2 ⟨_, hzip_mem, List.mem_map.2 ⟨ptA w, List.mem_cons_of_mem _ hw_in_p, rfl⟩⟩
            have h1 := horth _ hrow_in
            rw [hrow_eval (ptA u) (ptA w) x, hvecA_ptA u, hvecA_ptA w] at h1; exact h1
        have hprop : ∀ (u : A), ptA u ∈ probeU → u ≠ 0 → ∃ lam : K_Q, ∀ w : A, mkB x u w = lam * B₀ u w := fun u hui hu => by
          obtain ⟨f0, hf0⟩ : ∃ f0, B₀ u f0 ≠ 0 := by by_contra h; push Not at h; exact hu (hNd.1 u h)
          refine ⟨mkB x u f0 * (B₀ u f0)⁻¹, fun w => ?_⟩
          have h0 := hprobe_perp u hui hu (w - (B₀ u w * (B₀ u f0)⁻¹) • f0) (by
            rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring)
          rw [map_sub, map_smul, smul_eq_mul] at h0
          have h1 := sub_eq_zero.1 h0; rw [h1]; ring
        have hei_mem : ∀ i : Fin a₀, ptA (e_i i) ∈ probeU := fun i =>
          List.mem_append_left _ (by rw [hbasisU_eq]; exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
        have hei_nz : ∀ i : Fin a₀, e_i i ≠ 0 := fun i h => by
          have h0 : e_i i i = 0 := congrFun h i
          simp [e_i] at h0
        obtain ⟨c0, hc0⟩ := hprop (e_i ⟨0, by omega⟩) (hei_mem ⟨0, by omega⟩) (hei_nz ⟨0, by omega⟩)
        have hall_c : ∀ i : Fin a₀, ∀ w : A, mkB x (e_i i) w = c0 * B₀ (e_i i) w := fun i => by
          by_cases hi0 : i = ⟨0, by omega⟩
          · subst hi0; exact hc0
          · obtain ⟨ci, hci⟩ := hprop (e_i i) (hei_mem i) (hei_nz i)
            have hsum_mem : ptA (e_i ⟨0, by omega⟩ + e_i i) ∈ probeU :=
              List.mem_append_right _ (by rw [hsumU_eq]; exact List.mem_map.2 ⟨i,
                List.mem_filter.2 ⟨List.mem_finRange i, bne_iff_ne.2 (fun h => hi0 (Fin.ext h))⟩, rfl⟩)
            have hsum_nz : e_i ⟨0, by omega⟩ + e_i i ≠ 0 := fun h => by
              have h0 : (e_i ⟨0, by omega⟩ i + e_i i i : K_Q) = 0 := congrFun h i
              rw [show e_i ⟨0, by omega⟩ i = 0 from Pi.single_eq_of_ne hi0 1,
                show e_i i i = 1 from Pi.single_eq_same i 1, zero_add] at h0
              exact one_ne_zero h0
            obtain ⟨cm, hcm⟩ := hprop _ hsum_mem hsum_nz
            have hlin : (c0 - cm) • e_i ⟨0, by omega⟩ + (ci - cm) • e_i i = 0 := hNd.1 _ fun w => by
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
              have h1 := hcm w; rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hc0 w, hci w] at h1
              linear_combination h1
            have hc0m : c0 = cm := sub_eq_zero.1 (by
              have h0 : (c0 - cm) * e_i ⟨0, by omega⟩ ⟨0, by omega⟩ + (ci - cm) * e_i i ⟨0, by omega⟩ = 0 := congrFun hlin ⟨0, by omega⟩
              rw [show e_i ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 from Pi.single_eq_same _ 1,
                show e_i i ⟨0, by omega⟩ = 0 from Pi.single_eq_of_ne (Ne.symm hi0) 1,
                mul_one, mul_zero, add_zero] at h0
              exact h0)
            have hcim : ci = cm := sub_eq_zero.1 (by
              have h0 : (c0 - cm) * e_i ⟨0, by omega⟩ i + (ci - cm) * e_i i i = 0 := congrFun hlin i
              rw [show e_i ⟨0, by omega⟩ i = 0 from Pi.single_eq_of_ne hi0 1,
                show e_i i i = 1 from Pi.single_eq_same _ 1,
                mul_zero, mul_one, zero_add] at h0
              exact h0)
            rw [hcim, ← hc0m] at hci; exact hci
        refine ⟨c0, funext fun varCol => ?_⟩
        let pr := (ePair.symm varCol).1
        have hlt : pr.1.1 < pr.2.1 := (ePair.symm varCol).2
        have h1 := hall_c pr.1 (e_i pr.2)
        have h2 : mkB x (e_i pr.1) (e_i pr.2) = x varCol := by
          change ∑ j : Fin a₀, ∑ k : Fin a₀, e_i pr.1 j * _ * e_i pr.2 k = x varCol
          rw [Finset.sum_eq_single pr.1 (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [e_i, Pi.single_eq_of_ne hj])
            (fun h => absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single pr.2 (fun k _ hk => by simp [e_i, Pi.single_eq_of_ne hk])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [e_i, Pi.single_eq_same, one_mul, mul_one, dif_neg (ne_of_lt hlt), dif_pos hlt]
          congr 1; exact ePair.apply_symm_apply varCol
        rw [h2] at h1; exact h1
      · rintro ⟨c, rfl⟩ row hrow
        rcases List.mem_flatMap.1 hrow with ⟨⟨ui, perps⟩, hzip, hrm⟩
        rcases List.mem_map.1 hrm with ⟨w, hw, rfl⟩
        rw [hrow_eval ui w (c • x₀)]
        have hmk_sm : mkB (c • x₀) (fun i => eF (coordsA ui i)) (fun i => eF (coordsA w i)) =
            c * mkB x₀ (fun i => eF (coordsA ui i)) (fun i => eF (coordsA w i)) := by
          change ∑ j : Fin a₀, ∑ k : Fin a₀, _ = c * ∑ j : Fin a₀, ∑ k : Fin a₀, _
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring
        rw [hmk_sm, hmkB_x₀]
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hzip
        have hidx1 : idx < probeU.length := by simp [perpLists] at hidx; omega
        have hui_eq : ui = probeU[idx]'hidx1 := by
          have := congrArg Prod.fst hget; simpa [List.getElem_zip] using this.symm
        have hperps_eq : perps = perpLists[idx]'(by simp [perpLists, hidx1]) := by
          have := congrArg Prod.snd hget; simpa [List.getElem_zip] using this.symm
        obtain ⟨u, hu, hu_eq⟩ := hprobeU_nz ui (hui_eq ▸ List.getElem_mem hidx1)
        rcases List.mem_cons.1 hw with rfl | hwp
        · rw [hAlt, mul_zero]
        · rw [hperps_eq] at hwp
          have hpl_eq : perpLists[idx]'(by simp [perpLists, hidx1]) = (orb3.filterMap fun B =>
              let hits := B.filter fun t => t 0 == src0 && t 1 == ptA u && a0.any (· == t 2)
              if hits.length == targetSz then some (hits.map (· 2)) else none).flatten.eraseDups := by
            simp [perpLists, ← hui_eq, hu_eq]
          rw [hpl_eq] at hwp
          obtain ⟨v, rfl, hvp, _⟩ := (hperp_spec u hu).2 w |>.1 hwp
          rw [hu_eq, hvecA_ptA u, hvecA_ptA v, hvp, mul_zero]
    -- `c2FQNullspace F nVars eqRows` has length `1`!
    have hns_len : (c2FQNullspace F nVars eqRows).length = 1 := by
      rw [c2FQNullspace_length_eq_finrank_ker F eF he0 heAdd heMul heInv eqRows]
      let Ksub : Submodule K_Q (Fin nVars → K_Q) :=
        { carrier := {v | ∀ row ∈ eqRows, ∑ j : Fin nVars, eF (row j) * v j = 0}
          add_mem' := fun ha hb row hrow => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha row hrow, hb row hrow, add_zero]
          zero_mem' := fun row _ => by simp
          smul_mem' := fun c v hv row hrow => by
            change ∑ j : Fin nVars, eF (row j) * (c * v j) = 0
            have h1 : ∑ j : Fin nVars, eF (row j) * (c * v j) = c * ∑ j : Fin nVars, eF (row j) * v j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [h1, hv row hrow, mul_zero] }
      have hsp : Ksub = Submodule.span K_Q {x₀} := by
        ext v; change (∀ row ∈ eqRows, ∑ j : Fin nVars, eF (row j) * v j = 0) ↔ v ∈ Submodule.span K_Q {x₀}
        rw [hker_iff v, Submodule.mem_span_singleton]; exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
      exact (congrArg (fun S : Submodule K_Q (Fin nVars → K_Q) => Module.finrank K_Q S) hsp).trans
        (finrank_span_singleton hx₀_nz)
    obtain ⟨sol, hsol_eq⟩ := List.length_eq_one_iff.1 hns_len
    rw [hsol_eq]; dsimp only
    obtain ⟨hsol_orth, ⟨j0, hj0⟩, _⟩ := c2FQNullspace_singleton_spec he0 he1 heAdd heMul heInv eqRows hsol_eq
    obtain ⟨c, hc_sol⟩ := (hker_iff fun j => eF (sol j)).1 hsol_orth
    have hc_nz : c ≠ 0 := fun h0 => hj0 (by have := congrFun hc_sol j0; simp [h0] at this; exact this)
    let getSol (idx : ℕ) : Fin dQ → ZMod p := if h : idx < nVars then sol ⟨idx, h⟩ else fun _ => 0
    let Bmat : Fin a₀ → Fin a₀ → (Fin dQ → ZMod p) := fun j k =>
      if j.1 == k.1 then fun _ => 0
      else if j.1 < k.1 then getSol (varIdx j.1 k.1)
      else fun m => -(getSol (varIdx k.1 j.1) m)
    have hBmat_eF : ∀ i j : Fin a₀, eF (Bmat i j) = c * B₀ (e_i i) (e_i j) := fun i j => by
      dsimp only [Bmat]
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · simp only [beq_eq_false_iff_ne.2 (ne_of_lt hlt), Bool.false_eq_true, ↓reduceIte, hlt, getSol, dif_pos (hvar_lt i j hlt)]
        have h1 := congrFun hc_sol ⟨varIdx i.1 j.1, hvar_lt i j hlt⟩
        have heq_p : ePair.symm ⟨varIdx i.1 j.1, hvar_lt i j hlt⟩ = ⟨(i, j), hlt⟩ := ePair.symm_apply_eq.2 rfl
        simpa [x₀, heq_p, Pi.smul_apply, smul_eq_mul] using h1
      · have hij : i = j := Fin.ext heq; subst hij
        simp only [beq_self_eq_true, ↓reduceIte, he0]; rw [hAlt, mul_zero]
      · simp only [beq_eq_false_iff_ne.2 (ne_of_gt hgt), Bool.false_eq_true, ↓reduceIte, not_lt.2 (le_of_lt hgt), getSol, dif_pos (hvar_lt j i hgt)]
        rw [c2FQ_map_neg he0 heAdd]
        have h1 := congrFun hc_sol ⟨varIdx j.1 i.1, hvar_lt j i hgt⟩
        have heq_p : ePair.symm ⟨varIdx j.1 i.1, hvar_lt j i hgt⟩ = ⟨(j, i), hgt⟩ := ePair.symm_apply_eq.2 rfl
        have h2 : eF (sol ⟨varIdx j.1 i.1, hvar_lt j i hgt⟩) = c * B₀ (e_i j) (e_i i) := by
          simpa [x₀, heq_p, Pi.smul_apply, smul_eq_mul] using h1
        rw [h2, hskew (e_i j) (e_i i)]; ring
    have hdet_nz : c2IsZeroQ (c2FQDet F a₀ Bmat) = false :=
      c2FQDet_ne_zero_of_no_orth F eF he0 he1 heAdd heMul heInv Bmat fun v hv => by
        by_contra hall; push Not at hall
        exact hv (hNd.2 v fun u => by
          have hu_e : u = ∑ i : Fin a₀, u i • e_i i := by
            ext k; rw [Finset.sum_apply, Finset.sum_eq_single k
              (fun i _ hi => by change u i * e_i i k = 0; rw [show e_i i k = 0 from Pi.single_eq_of_ne (Ne.symm hi) 1, mul_zero])
              (fun h => absurd (Finset.mem_univ k) h)]
            change u k = u k * e_i k k; rw [show e_i k k = 1 from Pi.single_eq_same k 1, mul_one]
          have hv_e : v = ∑ j : Fin a₀, v j • e_i j := by
            ext k; rw [Finset.sum_apply, Finset.sum_eq_single k
              (fun j _ hj => by change v j * e_i j k = 0; rw [show e_i j k = 0 from Pi.single_eq_of_ne (Ne.symm hj) 1, mul_zero])
              (fun h => absurd (Finset.mem_univ k) h)]
            change v k = v k * e_i k k; rw [show e_i k k = 1 from Pi.single_eq_same k 1, mul_one]
          rw [hu_e, map_sum, LinearMap.sum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hv_e, map_sum]
          simp only [map_smul, smul_eq_mul]
          have hi := hall i; simp_rw [hBmat_eF] at hi
          have hsum0 : ∑ j : Fin a₀, B₀ (e_i i) (e_i j) * v j = 0 :=
            mul_left_cancel₀ hc_nz (by rw [Finset.mul_sum, mul_zero]; simpa [mul_assoc] using hi)
          rw [show ∑ j : Fin a₀, v j * B₀ (e_i i) (e_i j) = ∑ j : Fin a₀, B₀ (e_i i) (e_i j) * v j from
            Finset.sum_congr rfl fun j _ => mul_comm _ _, hsum0, mul_zero])
    have hif : (if c2IsZeroQ (c2FQDet F a₀ Bmat) = true then none
        else some ({ xType := C2XType.sp, spB := some Bmat, suH := none, omegaQ := none } : C2PolarData p dQ a₀)) =
        some { xType := C2XType.sp, spB := some Bmat, suH := none, omegaQ := none } := by
      rw [if_neg (by rw [hdet_nz]; decide)]
    exact ⟨Bmat, c, hc_nz, hif, hBmat_eF⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

