import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompNorm
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrder

/-!
# Completeness Setup: Classical Vector Sets `S_A` (`SL`, `Sp`) and Hermitian Helpers

Defines `C2GoodSetA`, proves `c2_goodSetA_sl` and `c2_goodSetA_sp`, and provides reusable
Hermitian trace/norm surjectivity (`c2_herm_trace_surj`, `c2_herm_norm_surj`) and hyperbolic
pair extraction (`c2_herm_hyp_in_perp`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Uniform classical vector set `C2GoodSetA` -/

/-- Uniform geometric/combinatorial package for the `X`-orbit `S_A ⊆ A \ {0}` used to build
pure-tensor orbital graphs across all four classical types (`SL`, `Sp`, `SU`, `Ω`). -/
structure C2GoodSetA {p f₀ dQ a₀ : ℕ} [Fact p.Prime]
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (X : Subgroup (Perm (Fin a₀ → GaloisField p dQ)))
    (G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))) where
  SA : Set (Fin a₀ → GaloisField p dQ)
  zero_nmem : (0 : Fin a₀ → GaloisField p dQ) ∉ SA
  nonempty : SA.Nonempty
  smul_closed : ∀ c : GaloisField p dQ, c ≠ 0 → ∀ v ∈ SA, c • v ∈ SA
  X_trans : ∀ u ∈ SA, ∀ v ∈ SA, ∃ x ∈ X, x u = v
  G''_pres : ∀ gA ∈ G''_A, ∀ v ∈ SA, gA v ∈ SA
  sum_two : ∀ a : Fin a₀ → GaloisField p dQ, a ≠ 0 → a ∈ SA ∨ ∃ v₁ ∈ SA, ∃ v₂ ∈ SA, v₁ + v₂ = a
  card_ge : (p ^ dQ) ^ (a₀ - 2) ≤ Nat.card SA
  common_ge : ∀ v₁ ∈ SA, ∀ v₂ ∈ SA, v₁ ≠ v₂ →
    (p ^ dQ) ^ (a₀ - 4) ≤
      Nat.card {v : Fin a₀ → GaloisField p dQ // v ∈ SA ∧ v - v₁ ∈ SA ∧ v - v₂ ∈ SA}

/-! ### Section 2: `SL` and `Sp` `C2GoodSetA` constructions -/

private lemma c2_exists_basis_first {K : Type*} [Field K] {a₀ : ℕ} (ha0 : 1 ≤ a₀)
    {u : Fin a₀ → K} (hu : u ≠ 0) :
    ∃ b : Module.Basis (Fin a₀) K (Fin a₀ → K), b ⟨0, by omega⟩ = u := by
  classical
  let A := Fin a₀ → K
  let f : Fin 1 → A := fun _ => u
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [Finset.sum_eq_single (0 : Fin 1) (fun j _ hj => absurd (Subsingleton.elim j 0) hj)
      (fun h => absurd (Finset.mem_univ _) h)] at hsum
    exact (smul_eq_zero.1 hsum).resolve_right hu
  let S : Submodule K A := Submodule.span K (Set.range f)
  let bS : Module.Basis (Fin 1) K S := Module.Basis.span hli
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  let bC0 := Module.finBasis K C
  have hrankS : Module.finrank K S = 1 := by
    rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
  have hrankC : Module.finrank K C = a₀ - 1 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    rw [Module.finrank_fin_fun, hrankS] at h1; omega
  let bC : Module.Basis (Fin (a₀ - 1)) K C := bC0.reindex (finCongr hrankC)
  let eSC : (S × C) ≃ₗ[K] A := Submodule.prodEquivOfIsCompl S C hC
  let bSum : Module.Basis (Fin 1 ⊕ Fin (a₀ - 1)) K A := (bS.prod bC).map eSC
  let eIdx : (Fin 1 ⊕ Fin (a₀ - 1)) ≃ Fin a₀ :=
    { toFun := fun x => match x with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr j => ⟨j.1 + 1, by omega⟩
      invFun := fun k => if h : k.1 < 1 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 1, by omega⟩
      left_inv := fun x => by
        rcases x with i | j
        · simp only [i.2, ↓reduceDIte]
        · have h1 : ¬ j.1 + 1 < 1 := by omega
          simp [h1]
      right_inv := fun k => by
        by_cases h : k.1 < 1
        · simp [h]
        · have hk1 : 1 ≤ k.1 := by omega
          simp only [h, ↓reduceDIte]
          exact Fin.ext (by dsimp only; omega) }
  refine ⟨bSum.reindex eIdx, ?_⟩
  have h0 : eIdx (Sum.inl 0) = ⟨0, by omega⟩ := Fin.ext (by simp [eIdx])
  rw [← h0, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  rw [show bSum (Sum.inl 0) = eSC (bS.prod bC (Sum.inl 0)) from Module.Basis.map_apply _ _ _]
  rw [Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inl_fst,
    Module.Basis.prod_apply_inl_snd, Submodule.coe_zero, add_zero]
  exact congrArg Subtype.val (Module.Basis.span_apply hli 0)

private lemma c2_slv_trans {K : Type*} [Field K] {a₀ : ℕ} (ha0 : 2 ≤ a₀)
    {u v : Fin a₀ → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ g ∈ SLV K (Fin a₀ → K), g u = v := by
  classical
  let A := Fin a₀ → K
  obtain ⟨b₁, hb₁⟩ := c2_exists_basis_first (by omega : 1 ≤ a₀) hu
  obtain ⟨b₂, hb₂⟩ := c2_exists_basis_first (by omega : 1 ≤ a₀) hv
  let L₀ : A ≃ₗ[K] A := b₁.equiv b₂ (Equiv.refl (Fin a₀))
  let d : K := LinearEquiv.det L₀
  have hd : d ≠ 0 := (LinearEquiv.det L₀).ne_zero
  let scaleMid : (Fin a₀ → K) ≃ₗ[K] (Fin a₀ → K) :=
    { toFun := fun c i => if i.1 = 1 then d⁻¹ * c i else c i
      invFun := fun c i => if i.1 = 1 then d * c i else c i
      left_inv := fun c => funext fun i => by dsimp only; split_ifs <;> simp [← mul_assoc, mul_inv_cancel₀ hd]
      right_inv := fun c => funext fun i => by dsimp only; split_ifs <;> simp [← mul_assoc, inv_mul_cancel₀ hd]
      map_add' := fun x y => funext fun i => by
        change (if i.1 = 1 then d⁻¹ * (x i + y i) else x i + y i) =
          (if i.1 = 1 then d⁻¹ * x i else x i) + (if i.1 = 1 then d⁻¹ * y i else y i)
        split_ifs <;> ring
      map_smul' := fun r x => funext fun i => by
        change (if i.1 = 1 then d⁻¹ * (r * x i) else r * x i) =
          r * (if i.1 = 1 then d⁻¹ * x i else x i)
        split_ifs <;> ring }
  let scale : A ≃ₗ[K] A := b₂.equivFun.trans (scaleMid.trans b₂.equivFun.symm)
  have hsc_apply : ∀ j : Fin a₀, scale (b₂ j) = (if j.1 = 1 then d⁻¹ else 1) • b₂ j := fun j => by
    have hfn : scaleMid (Pi.single (M := fun _ => K) j (1 : K)) =
        (if j.1 = 1 then d⁻¹ else 1) • Pi.single (M := fun _ => K) j (1 : K) := funext fun i => by
      change (if i.1 = 1 then d⁻¹ * Pi.single (M := fun _ => K) j (1 : K) i
        else Pi.single (M := fun _ => K) j (1 : K) i) =
        (if j.1 = 1 then d⁻¹ else 1) * Pi.single (M := fun _ => K) j (1 : K) i
      by_cases hij : i = j
      · subst hij; split_ifs <;> simp [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (M := fun _ => K) hij 1]; split_ifs <;> ring
    have hev : b₂.equivFun (b₂ j) = Pi.single (M := fun _ => K) j (1 : K) :=
      funext fun i => by rw [b₂.equivFun_self j]; simp [Pi.single_apply, eq_comm]
    change b₂.equivFun.symm (scaleMid (b₂.equivFun (b₂ j))) = _
    rw [hev, hfn, map_smul, ← hev, b₂.equivFun.symm_apply_apply]
  have hscale_det : (scale : A →ₗ[K] A).det = d⁻¹ := by
    rw [← LinearMap.det_toMatrix b₂]
    have hmat : LinearMap.toMatrix b₂ b₂ (scale : A →ₗ[K] A) =
        Matrix.diagonal (fun i : Fin a₀ => if i.1 = 1 then d⁻¹ else 1) := by
      ext i j
      rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hsc_apply j, map_smul, b₂.repr_self,
        Finsupp.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp [Finsupp.single_eq_same]
      · simp [hij]
    rw [hmat, Matrix.det_diagonal]
    rw [Finset.prod_eq_single (⟨1, by omega⟩ : Fin a₀)
      (fun i _ hi => by have hne : i.1 ≠ 1 := fun h => hi (Fin.ext h); simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  let L : A ≃ₗ[K] A := L₀.trans scale
  have hL_det : LinearEquiv.det L = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_one]
    change (scale.toLinearMap.comp L₀.toLinearMap).det = 1
    rw [LinearMap.det_comp, hscale_det, ← LinearEquiv.coe_det L₀]
    exact inv_mul_cancel₀ hd
  refine ⟨linearToPerm K A L, ⟨L, hL_det, rfl⟩, ?_⟩
  change scale (L₀ u) = v
  have hL₀u : L₀ u = b₂ ⟨0, by omega⟩ := by
    rw [← hb₁]; exact b₁.equiv_apply (b' := b₂) (e := Equiv.refl _) ⟨0, by omega⟩
  rw [hL₀u, hsc_apply ⟨0, by omega⟩, if_neg (by simp), one_smul, hb₂]

/-- `C2GoodSetA` for `SL(A)` (`14 ≤ a₀`). -/
def c2_goodSetA_sl {p f₀ dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ1 : 1 ≤ dQ) (ha0 : 14 ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    (hG''_add : ∀ gA ∈ G''_A, ∀ u v, gA (u + v) = gA u + gA v) :
    C2GoodSetA alg (SLV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) G''_A := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  have hQcard : Fintype.card K = p ^ dQ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  refine
    { SA := {v : A | v ≠ 0}
      zero_nmem := fun h => h rfl
      nonempty := ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩
      smul_closed := fun c hc v hv h0 => hv ((smul_eq_zero.1 h0).resolve_left hc)
      X_trans := fun u hu v hv => c2_slv_trans (by omega) hu hv
      G''_pres := fun gA hgA v hv h0 => by
        have hg0 : gA 0 = 0 := by
          have h := hG''_add gA hgA 0 0; rw [add_zero] at h
          exact add_left_cancel (a := gA 0) (by rw [add_zero]; exact h.symm)
        exact hv (gA.injective (h0.trans hg0.symm))
      sum_two := fun a ha => Or.inl ha
      card_ge := ?_
      common_ge := ?_ }
  · have hcard : Nat.card ↑({v : A | v ≠ 0}) = (p ^ dQ) ^ a₀ - 1 := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card {v : A // v ≠ 0} = _
      rw [Fintype.card_subtype_compl, Fintype.card_fun, hQcard, Fintype.card_fin, Fintype.card_unique]
    rw [hcard]
    have hpow : (p ^ dQ) ^ (a₀ - 2) * (p ^ dQ) ^ 2 = (p ^ dQ) ^ a₀ := by
      rw [← pow_add]; congr 1; omega
    have hge4 : 4 ≤ (p ^ dQ) ^ 2 := by nlinarith
    have hpos : 1 ≤ (p ^ dQ) ^ (a₀ - 2) := Nat.one_le_pow _ _ (by omega)
    have hmul4 : 4 * (p ^ dQ) ^ (a₀ - 2) ≤ (p ^ dQ) ^ a₀ := by
      calc 4 * (p ^ dQ) ^ (a₀ - 2) ≤ (p ^ dQ) ^ 2 * (p ^ dQ) ^ (a₀ - 2) := Nat.mul_le_mul_right _ hge4
        _ = (p ^ dQ) ^ a₀ := by rw [mul_comm, hpow]
    omega
  · intro v₁ hv₁ v₂ hv₂ _
    have hcard : (p ^ dQ) ^ a₀ - 3 ≤ Nat.card ↑({v : A | v ≠ 0} ∩ {v : A | v - v₁ ≠ 0} ∩ {v : A | v - v₂ ≠ 0}) := by
      rw [Nat.card_eq_fintype_card]
      let S : Finset A := Finset.univ \ {0, v₁, v₂}
      let fInj : S → {v : A // v ≠ 0 ∧ v - v₁ ≠ 0 ∧ v - v₂ ≠ 0} := fun x =>
        ⟨x.1, by
          have hx := Finset.mem_sdiff.1 x.2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          exact ⟨hx.2.1, sub_ne_zero.2 hx.2.2.1, sub_ne_zero.2 hx.2.2.2⟩⟩
      have hsub : S.card ≤ Fintype.card {v : A // v ≠ 0 ∧ v - v₁ ≠ 0 ∧ v - v₂ ≠ 0} := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective fInj (fun x y h =>
          Subtype.ext (congrArg (fun z : {v : A // v ≠ 0 ∧ v - v₁ ≠ 0 ∧ v - v₂ ≠ 0} => z.1) h))
      have hScard : (p ^ dQ) ^ a₀ - 3 ≤ S.card := by
        have h1 : S.card + (Finset.univ ∩ ({0, v₁, v₂} : Finset A)).card = (Finset.univ : Finset A).card :=
          Finset.card_sdiff_add_card_inter (Finset.univ : Finset A) {0, v₁, v₂}
        have hle : (Finset.univ ∩ ({0, v₁, v₂} : Finset A)).card ≤ ({0, v₁, v₂} : Finset A).card :=
          Finset.card_le_card Finset.inter_subset_right
        have h3 : ({0, v₁, v₂} : Finset A).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
        have hu : (Finset.univ : Finset A).card = (p ^ dQ) ^ a₀ := by
          rw [Finset.card_univ, Fintype.card_fun, hQcard, Fintype.card_fin]
        omega
      refine hScard.trans (hsub.trans ?_)
      let T : Set A := {v : A | v ≠ 0} ∩ {v : A | v - v₁ ≠ 0} ∩ {v : A | v - v₂ ≠ 0}
      let fInj2 : {v : A // v ≠ 0 ∧ v - v₁ ≠ 0 ∧ v - v₂ ≠ 0} → T :=
        fun z => ⟨z.1, ⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩
      exact Fintype.card_le_of_injective fInj2 (fun x y h => Subtype.ext (congrArg (fun z : T => z.1) h))
    have hcard' : (p ^ dQ) ^ a₀ - 3 ≤ Nat.card ↑{v : A | v ∈ ({v : A | v ≠ 0} : Set A) ∧
        v - v₁ ∈ ({v : A | v ≠ 0} : Set A) ∧ v - v₂ ∈ ({v : A | v ≠ 0} : Set A)} := by
      refine hcard.trans (le_of_eq (Nat.card_congr
        { toFun := fun z => ⟨z.1, z.2.1.1, z.2.1.2, z.2.2⟩
          invFun := fun z => ⟨z.1, ⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }))
    refine le_trans ?_ hcard'
    have hpow : (p ^ dQ) ^ (a₀ - 4) * (p ^ dQ) ^ 4 = (p ^ dQ) ^ a₀ := by
      rw [← pow_add]; congr 1; omega
    have hge16 : 16 ≤ (p ^ dQ) ^ 4 := by
      have : 2 ^ 4 ≤ (p ^ dQ) ^ 4 := Nat.pow_le_pow_left hQ2 4; omega
    have hpos : 1 ≤ (p ^ dQ) ^ (a₀ - 4) := Nat.one_le_pow _ _ (by omega)
    have hmul16 : 16 * (p ^ dQ) ^ (a₀ - 4) ≤ (p ^ dQ) ^ a₀ := by
      calc 16 * (p ^ dQ) ^ (a₀ - 4) ≤ (p ^ dQ) ^ 4 * (p ^ dQ) ^ (a₀ - 4) := Nat.mul_le_mul_right _ hge16
        _ = (p ^ dQ) ^ a₀ := by rw [mul_comm, hpow]
    omega

/-- `C2GoodSetA` for `Sp(A, B)` (`26 ≤ a₀`). -/
def c2_goodSetA_sp {p f₀ dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ1 : 1 ≤ dQ) (ha0 : 26 ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (B : LinearMap.BilinForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hBalt : B.IsAlt) (hBnd : B.Nondegenerate)
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    (hG''_add : ∀ gA ∈ G''_A, ∀ u v, gA (u + v) = gA u + gA v) :
    C2GoodSetA alg (Sp (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) B) G''_A := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  have hSL := c2_goodSetA_sl hdQ1 (by omega : 14 ≤ a₀) alg hG''_add
  haveI : Fintype K := Fintype.ofFinite K
  have hBskew : ∀ x y : A, B x y = -B y x := fun x y => by
    have h0 := hBalt (x + y)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hBalt x, hBalt y, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  let mkTrans (w : A) (c : K) : Perm A :=
    { toFun := fun x => x + (c * B x w) • w
      invFun := fun x => x + (-c * B x w) • w
      left_inv := fun x => by
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hBalt w, mul_zero, add_zero, neg_mul, neg_smul, add_neg_cancel_right]
      right_inv := fun x => by
        simp only [map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul, hBalt w, mul_zero, add_zero, neg_mul, neg_smul]
        abel }
  have hTrans_mem : ∀ (w : A) (c : K), mkTrans w c ∈ Sp K A B := fun w c => by
    let L : A ≃ₗ[K] A :=
      { toFun := fun x => x + (c * B x w) • w
        invFun := fun x => x + (-c * B x w) • w
        left_inv := (mkTrans w c).left_inv
        right_inv := (mkTrans w c).right_inv
        map_add' := fun x y => by simp [map_add, mul_add, add_smul]; abel
        map_smul' := fun r x => by simp [map_smul, smul_add, smul_smul]; ring_nf }
    refine ⟨L, fun x y => ?_, rfl⟩
    change B (x + (c * B x w) • w) (y + (c * B y w) • w) = B x y
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hBalt w, mul_zero, add_zero, hBskew w y]
    ring
  have hSp_trans : ∀ u v : A, u ≠ 0 → v ≠ 0 → ∃ g ∈ Sp K A B, g u = v := by
    intro u v hu hv
    by_cases hBuv : B u v ≠ 0
    · refine ⟨mkTrans (v - u) (B u v)⁻¹, hTrans_mem _ _, ?_⟩
      change u + ((B u v)⁻¹ * B u (v - u)) • (v - u) = v
      rw [map_sub, hBalt u, sub_zero, inv_mul_cancel₀ hBuv, one_smul, add_sub_cancel]
    · push Not at hBuv
      have hz_ex : ∃ z : A, B u z ≠ 0 ∧ B v z ≠ 0 := by
        let kerU : Submodule K A := (B u).ker
        let kerV : Submodule K A := (B v).ker
        have hU_ne : kerU ≠ ⊤ := fun h => hu (hBnd.1 u fun y => by
          have hy : y ∈ kerU := by rw [h]; trivial
          exact hy)
        have hV_ne : kerV ≠ ⊤ := fun h => hv (hBnd.1 v fun y => by
          have hy : y ∈ kerV := by rw [h]; trivial
          exact hy)
        have hcard_lt : ∀ W : Submodule K A, W ≠ ⊤ → 2 * Nat.card W ≤ Nat.card A := fun W hW => by
          have hfr : Module.finrank K W + 1 ≤ a₀ := by
            have hlt : Module.finrank K W < Module.finrank K (⊤ : Submodule K A) :=
              Submodule.finrank_lt_finrank_of_lt hW.lt_top
            rw [finrank_top, Module.finrank_fin_fun] at hlt; omega
          have hQ2 : 2 ≤ Fintype.card K := by
            rw [← Nat.card_eq_fintype_card, GaloisField.card p dQ (by omega)]
            exact le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
          have hWcard : Nat.card W = (Fintype.card K) ^ Module.finrank K W := by
            rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := W)]
          have hAcard : Nat.card A = (Fintype.card K) ^ a₀ := by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
          rw [hWcard, hAcard]
          calc 2 * (Fintype.card K) ^ Module.finrank K W
              ≤ Fintype.card K * (Fintype.card K) ^ Module.finrank K W := Nat.mul_le_mul_right _ hQ2
            _ = (Fintype.card K) ^ (Module.finrank K W + 1) := by rw [pow_succ']
            _ ≤ (Fintype.card K) ^ a₀ := Nat.pow_le_pow_right (by omega) hfr
        by_contra hnone; push Not at hnone
        have hcov : (Finset.univ : Finset A) ⊆
            (Finset.univ.filter (· ∈ kerU)) ∪ (Finset.univ.filter (· ∈ kerV)) := fun z _ => by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases h1 : B u z = 0
          · exact Or.inl ⟨Finset.mem_univ z, h1⟩
          · exact Or.inr ⟨Finset.mem_univ z, hnone z h1⟩
        have h0_inter : (0 : A) ∈ (Finset.univ.filter (· ∈ kerU)) ∩ (Finset.univ.filter (· ∈ kerV)) := by
          simp [kerU, kerV]
        have hinter_pos : 1 ≤ ((Finset.univ.filter (· ∈ kerU)) ∩ (Finset.univ.filter (· ∈ kerV))).card :=
          Finset.card_pos.2 ⟨0, h0_inter⟩
        have hle := Finset.card_le_card hcov
        have hu_eq := Finset.card_union_add_card_inter (Finset.univ.filter (· ∈ kerU)) (Finset.univ.filter (· ∈ kerV))
        have hU_c : (Finset.univ.filter (· ∈ kerU)).card = Nat.card kerU := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        have hV_c : (Finset.univ.filter (· ∈ kerV)).card = Nat.card kerV := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        have hA_c : (Finset.univ : Finset A).card = Nat.card A := by
          rw [Finset.card_univ, Nat.card_eq_fintype_card]
        have h1 := hcard_lt kerU hU_ne
        have h2 := hcard_lt kerV hV_ne
        omega
      obtain ⟨z, huz, hvz⟩ := hz_ex
      have hzv : B z v ≠ 0 := by rw [hBskew]; exact neg_ne_zero.2 hvz
      let g₁ := mkTrans (z - u) (B u z)⁻¹
      let g₂ := mkTrans (v - z) (B z v)⁻¹
      refine ⟨g₂ * g₁, (Sp K A B).mul_mem (hTrans_mem _ _) (hTrans_mem _ _), ?_⟩
      have hg₁ : g₁ u = z := by
        change u + ((B u z)⁻¹ * B u (z - u)) • (z - u) = z
        rw [map_sub, hBalt u, sub_zero, inv_mul_cancel₀ huz, one_smul, add_sub_cancel]
      have hg₂ : g₂ z = v := by
        change z + ((B z v)⁻¹ * B z (v - z)) • (v - z) = v
        rw [map_sub, hBalt z, sub_zero, inv_mul_cancel₀ hzv, one_smul, add_sub_cancel]
      rw [Perm.mul_apply, hg₁, hg₂]
  exact
    { SA := hSL.SA
      zero_nmem := hSL.zero_nmem
      nonempty := hSL.nonempty
      smul_closed := hSL.smul_closed
      X_trans := fun u hu v hv => hSp_trans u v (fun h => hSL.zero_nmem (h ▸ hu)) (fun h => hSL.zero_nmem (h ▸ hv))
      G''_pres := hSL.G''_pres
      sum_two := hSL.sum_two
      card_ge := hSL.card_ge
      common_ge := hSL.common_ge }

/-! ### Section 3: Hermitian trace/norm surjectivity and hyperbolic pairs -/

/-- For a degree-2 Galois involution `σ₀` on `K = GaloisField p (2*f_u)`, the trace `x ↦ x + σ₀ x`
is surjective onto the fixed subfield `Fix(σ₀)` (size `p^f_u`), and every fiber has size `p^f_u`. -/
lemma c2_herm_trace_surj {p f_u dQ : ℕ} [hp : Fact p.Prime] (hdQ : dQ = 2 * f_u) (hf : 1 ≤ f_u)
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ) (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _) :
    let K := GaloisField p dQ
    (∀ y : K, σ₀ y = y → ∃ x : K, x + σ₀ x = y) ∧
    (∀ y : K, σ₀ y = y → Nat.card {x : K // x + σ₀ x = y} = p ^ f_u) := by
  classical
  let K := GaloisField p dQ
  haveI : Fintype K := Fintype.ofFinite K
  have hσ2 : ∀ x : K, σ₀ (σ₀ x) = x := fun x => by
    have := σ₀.apply_symm_apply x; rwa [hσ_inv] at this
  let Fsub : Subfield K :=
    { carrier := {x : K | σ₀ x = x}
      zero_mem' := map_zero σ₀
      one_mem' := map_one σ₀
      add_mem' := fun ha hb => by change σ₀ (_ + _) = _; rw [map_add, ha, hb]
      neg_mem' := fun ha => by change σ₀ (-_) = _; rw [map_neg, ha]
      mul_mem' := fun ha hb => by change σ₀ (_ * _) = _; rw [map_mul, ha, hb]
      inv_mem' := fun a ha => by change σ₀ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  letI : Algebra Fsub K := Fsub.subtype.toAlgebra
  have hcardK : Fintype.card K = p ^ (2 * f_u) := by
    rw [← Nat.card_eq_fintype_card]; dsimp only [K]; rw [hdQ]; exact GaloisField.card p (2 * f_u) (by omega)
  have hdim2 : Module.finrank Fsub K = 2 := by
    have hle2 : Module.finrank Fsub K ≤ 2 := by
      obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
      have hgen' : IntermediateField.adjoin Fsub ({(ζ : K)} : Set K) = ⊤ := by
        rw [eq_top_iff]; intro x _
        by_cases hx : x = 0
        · rw [hx]; exact IntermediateField.zero_mem _
        · obtain ⟨m, hm⟩ := hζ (Units.mk0 x hx)
          have hxm : (ζ : K) ^ m = x := by
            have := congrArg (fun u : Kˣ => (u : K)) hm; simpa using this
          rw [← hxm]
          exact zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) m
      let a1 : Fsub := ⟨(ζ : K) + σ₀ ζ, by change σ₀ _ = _; rw [map_add, hσ2, add_comm]⟩
      let a0 : Fsub := ⟨(ζ : K) * σ₀ ζ, by change σ₀ _ = _; rw [map_mul, hσ2, mul_comm]⟩
      let P : Polynomial Fsub := Polynomial.X ^ 2 - Polynomial.C a1 * Polynomial.X + Polynomial.C a0
      have hP_deg : P.natDegree = 2 := by
        have h1 : (Polynomial.X ^ 2 - Polynomial.C a1 * Polynomial.X : Polynomial Fsub).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · simp
          · simp only [Polynomial.natDegree_X_pow]
            exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact h1
        · rw [h1, Polynomial.natDegree_C]; omega
      have hP_ne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
      have hP_root : Polynomial.aeval (ζ : K) P = 0 := by
        simp only [P, map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
        change (ζ : K) ^ 2 - ((ζ : K) + σ₀ ζ) * ζ + (ζ : K) * σ₀ ζ = 0; ring
      have hint : IsIntegral Fsub (ζ : K) := ⟨P, by
        have hP_mon : P.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
          simp [P, Polynomial.coeff_X_pow]
        exact hP_mon, hP_root⟩
      have hmin_le : (minpoly Fsub (ζ : K)).natDegree ≤ 2 := by
        rw [← hP_deg]; exact Polynomial.natDegree_le_of_dvd (minpoly.dvd Fsub (ζ : K) hP_root) hP_ne
      have hfr := IntermediateField.adjoin.finrank hint
      rw [hgen', IntermediateField.finrank_top'] at hfr
      exact hfr ▸ hmin_le
    have hge2 : 2 ≤ Module.finrank Fsub K := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < Module.finrank Fsub K := Module.finrank_pos
      have h1 : Module.finrank Fsub K = 1 := by omega
      have hcard_eq : Fintype.card K = Fintype.card Fsub := by
        rw [Module.card_eq_pow_finrank (K := Fsub) (V := K), h1, pow_one]
      have hsurj : Function.Surjective (Subtype.val : Fsub → K) :=
        (Fintype.bijective_iff_injective_and_card _).2 ⟨Subtype.val_injective, hcard_eq.symm⟩ |>.2
      apply hσ_ne; ext x
      obtain ⟨⟨y, hy⟩, rfl⟩ := hsurj x; exact hy
    omega
  have hcardF : Fintype.card Fsub = p ^ f_u := by
    have h1 := Module.card_eq_pow_finrank (K := Fsub) (V := K)
    rw [hdim2, hcardK, show 2 * f_u = f_u * 2 by ring, pow_mul] at h1
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) h1.symm
  let tr : K →ₗ[Fsub] Fsub :=
    { toFun := fun x => ⟨x + σ₀ x, by change σ₀ _ = _; rw [map_add, hσ2, add_comm]⟩
      map_add' := fun x y => Subtype.ext (by
        change (x + y) + σ₀ (x + y) = (x + σ₀ x) + (y + σ₀ y)
        rw [map_add]; ring)
      map_smul' := fun c x => Subtype.ext (by
        change (c : K) * x + σ₀ ((c : K) * x) = (c : K) * (x + σ₀ x)
        rw [map_mul, c.2, mul_add]) }
  have htr_ne0 : tr ≠ 0 := fun h0 => by
    apply hσ_ne; ext x
    have hx := congrArg Subtype.val (LinearMap.congr_fun h0 x)
    have h1 := congrArg Subtype.val (LinearMap.congr_fun h0 1)
    change x + σ₀ x = 0 at hx; change (1 : K) + σ₀ 1 = 0 at h1
    rw [map_one] at h1
    have hneg : σ₀ x = -x := eq_neg_of_add_eq_zero_right hx
    have hneg1 : (-1 : K) = 1 := (eq_neg_of_add_eq_zero_right h1).symm
    rw [hneg, ← neg_one_mul, hneg1, one_mul]; rfl
  have htr_surj : Function.Surjective tr := by
    have hrg : LinearMap.range tr = ⊤ := by
      have hne : LinearMap.range tr ≠ ⊥ := fun h => htr_ne0 (LinearMap.range_eq_bot.1 h)
      have hle : Module.finrank Fsub (LinearMap.range tr) ≤ 1 := by
        have := Submodule.finrank_le (LinearMap.range tr)
        rwa [Module.finrank_self] at this
      obtain ⟨y, hy, hynz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      haveI : Nontrivial (LinearMap.range tr) := ⟨⟨⟨y, hy⟩, 0, fun h => hynz (congrArg Subtype.val h)⟩⟩
      have hpos : 0 < Module.finrank Fsub (LinearMap.range tr) := Module.finrank_pos
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega)
    intro y; exact (LinearMap.mem_range.1 (hrg.symm ▸ Submodule.mem_top))
  have hker_card : Nat.card (LinearMap.ker tr) = p ^ f_u := by
    have h1 := LinearMap.finrank_range_add_finrank_ker tr
    have hrg : Module.finrank Fsub (LinearMap.range tr) = 1 := by
      rw [LinearMap.range_eq_top.2 htr_surj, finrank_top, Module.finrank_self]
    rw [hrg, hdim2] at h1
    have hker1 : Module.finrank Fsub (LinearMap.ker tr) = 1 := by omega
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fsub), hker1, pow_one, hcardF]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx⟩ := htr_surj ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · obtain ⟨x₀, hx₀⟩ := htr_surj ⟨y, hy⟩
    let eFib : LinearMap.ker tr ≃ {x : K // x + σ₀ x = y} :=
      { toFun := fun k => ⟨x₀ + k.1, by
          have hk : k.1 + σ₀ k.1 = 0 := congrArg Subtype.val k.2
          have h0 : x₀ + σ₀ x₀ = y := congrArg Subtype.val hx₀
          rw [map_add]; linear_combination h0 + hk⟩
        invFun := fun x => ⟨x.1 - x₀, Subtype.ext (by
          change (x.1 - x₀) + σ₀ (x.1 - x₀) = 0
          have h0 : x₀ + σ₀ x₀ = y := congrArg Subtype.val hx₀
          rw [map_sub]; linear_combination x.2 - h0)⟩
        left_inv := fun k => Subtype.ext (add_sub_cancel_left x₀ k.1)
        right_inv := fun x => Subtype.ext (add_sub_cancel x₀ x.1) }
    rw [← Nat.card_congr eFib, hker_card]

/-- For a degree-2 Galois involution `σ₀` on `K = GaloisField p (2*f_u)`:
1. `σ₀ t = t ^ (p ^ f_u)` for every `t : K`;
2. The norm map `c ↦ σ₀ c * c` is surjective from `K` onto `Fix(σ₀)`. -/
lemma c2_herm_norm_surj {p f_u dQ : ℕ} [hp : Fact p.Prime] (hdQ : dQ = 2 * f_u) (hf : 1 ≤ f_u)
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ) (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _) :
    let K := GaloisField p dQ
    (∀ t : K, σ₀ t = t ^ (p ^ f_u)) ∧
    (∀ r : K, σ₀ r = r → ∃ c : K, σ₀ c * c = r) := by
  classical
  let K := GaloisField p dQ
  haveI : Fintype K := Fintype.ofFinite K
  have hσ2 : ∀ x : K, σ₀ (σ₀ x) = x := fun x => by
    have := σ₀.apply_symm_apply x; rwa [hσ_inv] at this
  let Fsub : Subfield K :=
    { carrier := {t : K | σ₀ t = t}
      zero_mem' := map_zero σ₀
      one_mem' := map_one σ₀
      add_mem' := fun ha hb => by change σ₀ (_ + _) = _; rw [map_add, ha, hb]
      neg_mem' := fun ha => by change σ₀ (-_) = _; rw [map_neg, ha]
      mul_mem' := fun ha hb => by change σ₀ (_ * _) = _; rw [map_mul, ha, hb]
      inv_mem' := fun a ha => by change σ₀ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  have hcardF : Fintype.card Fsub = p ^ f_u := by
    have htr := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).2 0 (map_zero σ₀)
    let tr : K →+ K :=
      { toFun := fun t => t + σ₀ t
        map_zero' := by simp
        map_add' := fun a b => by rw [map_add]; ring }
    have hcardK : Nat.card K = p ^ (2 * f_u) := by dsimp only [K]; rw [hdQ]; exact GaloisField.card p (2 * f_u) (by omega)
    have hrg : (tr.range : Set K) = (Fsub : Set K) := Set.ext fun t => by
      simp only [AddMonoidHom.mem_range, SetLike.mem_coe, Fsub, Subfield.mem_mk, Subring.mem_mk,
        Subsemiring.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_setOf_eq]
      exact ⟨fun ⟨a, ha⟩ => by rw [← ha]; change σ₀ (a + σ₀ a) = a + σ₀ a; rw [map_add, hσ2, add_comm],
        (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 t⟩
    have hmul := AddSubgroup.card_mul_index tr.ker
    have hidx : tr.ker.index = Nat.card tr.range := by
      rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange tr).toEquiv]; rfl
    have hker : Nat.card tr.ker = p ^ f_u := htr
    have hrg_c : Nat.card tr.range = Fintype.card Fsub := by
      rw [← Nat.card_eq_fintype_card]
      exact congrArg (fun s : Set K => Nat.card s) hrg
    rw [hidx, hker, hrg_c, hcardK, show 2 * f_u = f_u + f_u by omega, pow_add] at hmul
    exact mul_left_cancel₀ (pow_ne_zero f_u hp.out.ne_zero) hmul
  have hσ_pow : ∀ t : K, σ₀ t = t ^ (p ^ f_u) := by
    let frobK : K →+* K :=
      { toFun := fun t => t ^ (p ^ f_u)
        map_one' := one_pow _
        map_mul' := fun a b => mul_pow a b _
        map_zero' := zero_pow (pow_ne_zero f_u hp.out.ne_zero)
        map_add' := fun a b => by
          have hadd : ∀ m (u v : K), (u + v) ^ (p ^ m) = u ^ (p ^ m) + v ^ (p ^ m) := fun m => by
            induction m with
            | zero => simp
            | succ m ih => intro u v; rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
          exact hadd f_u a b }
    have hfrob_fix : ∀ t : Fsub, frobK t.1 = t.1 := fun t => by
      by_cases ht : t = 0
      · rw [ht]; exact map_zero frobK
      · have hord : t ^ (p ^ f_u - 1) = 1 := by
          have := FiniteField.pow_card_sub_one_eq_one t ht; rwa [hcardF] at this
        have hmul : t ^ (p ^ f_u) = t := by
          have h1 : p ^ f_u = (p ^ f_u - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)).symm
          rw [h1, pow_succ, hord, one_mul]
        exact congrArg Subtype.val hmul
    have hfrob_ne : ∃ t : K, frobK t ≠ t := by
      by_contra hall; push Not at hall
      let P : Polynomial K := Polynomial.X ^ (p ^ f_u) - Polynomial.X
      have hP_ne : P ≠ 0 := fun h0 => by
        have hc := congrArg (fun q : Polynomial K => q.coeff 1) h0
        have hgt : 1 < p ^ f_u := Nat.one_lt_pow (by omega) hp.out.one_lt
        simp [P, Polynomial.coeff_X_pow, show (1 : ℕ) ≠ p ^ f_u by omega] at hc
      have hle : Fintype.card K ≤ p ^ f_u := by
        have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := fun t _ => by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
          exact sub_eq_zero.2 (hall t)
        calc Fintype.card K = (Finset.univ : Finset K).card := (Finset.card_univ).symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ p ^ f_u := (Polynomial.natDegree_sub_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (Nat.one_le_pow _ _ hp.out.pos)))
      have hcardK : Fintype.card K = (p ^ f_u) ^ 2 := by
        rw [← Nat.card_eq_fintype_card]; dsimp only [K]
        rw [hdQ, GaloisField.card p (2 * f_u) (by omega), show 2 * f_u = f_u * 2 by ring, pow_mul]
      have hgt : 1 < p ^ f_u := Nat.one_lt_pow (by omega) hp.out.one_lt
      rw [hcardK] at hle; nlinarith
    obtain ⟨ζ, hζ⟩ := hfrob_ne
    have hζ_nf : ζ ∉ Fsub := fun hm => hζ (hfrob_fix ⟨ζ, hm⟩)
    have hroot : (frobK ζ - ζ) * (frobK ζ - σ₀ ζ) = 0 := by
      have h1 : frobK ((ζ + σ₀ ζ)) = ζ + σ₀ ζ := hfrob_fix ⟨ζ + σ₀ ζ, by change σ₀ _ = _; rw [map_add, hσ2, add_comm]⟩
      have h2 : frobK (ζ * σ₀ ζ) = ζ * σ₀ ζ := hfrob_fix ⟨ζ * σ₀ ζ, by change σ₀ _ = _; rw [map_mul, hσ2, mul_comm]⟩
      have h3 : (frobK ζ) ^ 2 - (ζ + σ₀ ζ) * frobK ζ + ζ * σ₀ ζ = 0 := by
        have := congrArg frobK (show ζ ^ 2 - (ζ + σ₀ ζ) * ζ + ζ * σ₀ ζ = 0 by ring)
        simp only [map_add, map_sub, map_mul, map_pow, map_zero, h1, h2] at this
        exact this
      linear_combination h3
    have hfrob_eq_σ : frobK ζ = σ₀ ζ := sub_eq_zero.1 ((mul_eq_zero.1 hroot).resolve_left (sub_ne_zero.2 hζ))
    have hspan : ∀ t : K, ∃ a b : Fsub, t = a.1 + b.1 * ζ := by
      let f : Fsub × Fsub → K := fun ab => ab.1.1 + ab.2.1 * ζ
      have hfinj : Function.Injective f := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have hb : b₁ = b₂ := by
          by_contra hne
          have hdiff : (b₁.1 - b₂.1) * ζ = a₂.1 - a₁.1 := by linear_combination h
          have hnz : b₁.1 - b₂.1 ≠ 0 := sub_ne_zero.2 (fun he => hne (Subtype.ext he))
          have hζin : ζ = (b₁.1 - b₂.1)⁻¹ * (a₂.1 - a₁.1) := by
            rw [← hdiff, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
          exact hζ_nf (by rw [hζin]; exact Fsub.mul_mem (Fsub.inv_mem (Fsub.sub_mem b₁.2 b₂.2)) (Fsub.sub_mem a₂.2 a₁.2))
        subst hb
        exact Prod.ext (Subtype.ext (by linear_combination h)) rfl
      have hcardK : Fintype.card K = Fintype.card (Fsub × Fsub) := by
        rw [Fintype.card_prod, hcardF, ← Nat.card_eq_fintype_card]; dsimp only [K]
        rw [hdQ, GaloisField.card p (2 * f_u) (by omega), show 2 * f_u = f_u + f_u by omega, pow_add]
      intro t; obtain ⟨⟨a, b⟩, hab⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcardK.symm⟩).2 t
      exact ⟨a, b, hab.symm⟩
    intro t; obtain ⟨a, b, rfl⟩ := hspan t
    conv_lhs => rw [map_add, map_mul, a.2, b.2, ← hfrob_eq_σ, ← hfrob_fix a, ← hfrob_fix b, ← map_mul, ← map_add]
    rfl
  refine ⟨hσ_pow, fun r hrf => ?_⟩
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  let N : Kˣ →* Fsubˣ :=
    { toFun := fun c => Units.mk0 ⟨σ₀ c.1 * c.1, by change σ₀ _ = _; rw [map_mul, hσ2, mul_comm]⟩
        (Subtype.coe_ne_coe.1 (mul_ne_zero ((map_ne_zero σ₀).2 c.ne_zero) c.ne_zero))
      map_one' := Units.ext (Subtype.ext (by simp))
      map_mul' := fun a b => Units.ext (Subtype.ext (by
        change σ₀ (a.1 * b.1) * (a.1 * b.1) = (σ₀ a.1 * a.1) * (σ₀ b.1 * b.1)
        rw [map_mul]; ring)) }
  have hker_le : Nat.card N.ker ≤ p ^ f_u + 1 := by
    let P : Polynomial K := Polynomial.X ^ (p ^ f_u + 1) - 1
    have hP_ne : P ≠ 0 := fun h0 => by
      have hc := congrArg (fun q : Polynomial K => q.coeff 0) h0
      simp [P, Polynomial.coeff_X_pow] at hc
    have hsub : (Finset.univ.image fun c : N.ker => (c.1 : K)) ⊆ P.roots.toFinset := fun t ht => by
      rcases Finset.mem_image.1 ht with ⟨⟨c, hc⟩, -, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have h1 : σ₀ c.1 * c.1 = 1 := congrArg (fun u : Fsubˣ => (u.1 : K)) hc
      rw [hσ_pow, ← pow_succ] at h1
      exact sub_eq_zero.2 h1
    have hinj : Function.Injective (fun c : N.ker => (c.1 : K)) := fun a b h =>
      Subtype.ext (Units.ext h)
    calc Nat.card N.ker = Fintype.card N.ker := Nat.card_eq_fintype_card
      _ = (Finset.univ.image fun c : N.ker => (c.1 : K)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p ^ f_u + 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (by simp))
  have hcard_Ku : Nat.card Kˣ = (p ^ f_u) ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]; dsimp only [K]
    rw [hdQ, GaloisField.card p (2 * f_u) (by omega), show 2 * f_u = f_u * 2 by ring, pow_mul]
  have hcard_Fu : Nat.card Fsubˣ = p ^ f_u - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardF]
  have hrg_ge : p ^ f_u - 1 ≤ Nat.card N.range := by
    have hmul := Subgroup.card_mul_index N.ker
    have hidx : N.ker.index = Nat.card N.range := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange N).toEquiv]; rfl
    rw [hidx, hcard_Ku] at hmul
    have hfac : (p ^ f_u) ^ 2 - 1 = (p ^ f_u + 1) * (p ^ f_u - 1) := by
      have hpos : 1 ≤ p ^ f_u := Nat.one_le_pow _ _ hp.out.pos
      zify [hpos, show 1 ≤ (p ^ f_u) ^ 2 by nlinarith]; ring
    rw [hfac] at hmul
    have hpos : 0 < p ^ f_u + 1 := Nat.succ_pos _
    by_contra hlt; push Not at hlt
    have : Nat.card N.ker * Nat.card N.range < (p ^ f_u + 1) * (p ^ f_u - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hker_le) (Nat.mul_lt_mul_of_pos_left hlt hpos)
    omega
  have hrg_eq : N.range = ⊤ := Subgroup.eq_top_of_card_eq N.range
    (le_antisymm (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) (hcard_Fu.symm ▸ hrg_ge))
  have hmem : Units.mk0 ⟨r, hrf⟩ (Subtype.coe_ne_coe.1 hr) ∈ N.range := hrg_eq.symm ▸ Subgroup.mem_top _
  obtain ⟨c, hc⟩ := hmem
  exact ⟨c.1, congrArg (fun u : Fsubˣ => (u.1 : K)) hc⟩

/-- Any subspace `W` of a finite nondegenerate Hermitian space with `3 ≤ finrank W` contains a
nonzero isotropic vector (`H u u = 0`). -/
lemma c2_herm_exists_iso_3d {p f_u dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ : dQ = 2 * f_u) (hf : 1 ≤ f_u)
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ) (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _)
    (H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hH : IsHermitianForm σ₀ H)
    {W : Submodule (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)}
    (hdim : 3 ≤ Module.finrank (GaloisField p dQ) W) :
    ∃ u ∈ W, u ≠ 0 ∧ H u u = 0 := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  have hdim' : 3 ≤ Module.finrank K W := hdim
  let bas := Module.finBasis K W
  let x : A := (bas ⟨0, by omega⟩).1
  let y : A := (bas ⟨1, by omega⟩).1
  have hxW : x ∈ W := (bas ⟨0, by omega⟩).2
  have hyW : y ∈ W := (bas ⟨1, by omega⟩).2
  have hxy_ind : ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have hW : a • bas ⟨0, by omega⟩ + b • bas ⟨1, by omega⟩ = 0 := Subtype.ext h
    have hli := linearIndependent_iff'.1 bas.linearIndependent ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset _)
      (fun i => if i.1 = 0 then a else b)
    have hsum : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset _), (if i.1 = 0 then a else b) • bas i = 0 := by
      rw [Finset.sum_pair (by intro heq; have := congrArg Fin.val heq; simp at this)]
      simpa using hW
    have hall := hli hsum
    exact ⟨by simpa using hall ⟨0, by omega⟩ (by simp), by simpa using hall ⟨1, by omega⟩ (by simp)⟩
  by_cases hx0 : H x x = 0
  · exact ⟨x, hxW, fun h => one_ne_zero (hxy_ind 1 0 (by simp [h])).1, hx0⟩
  let y' : A := y - ((H x x)⁻¹ * H x y) • x
  have hy'W : y' ∈ W := W.sub_mem hyW (W.smul_mem _ hxW)
  have hxy' : H x y' = 0 := by
    simp only [y', sub_eq_add_neg, hH.add_right, ← neg_smul, hH.smul_right, neg_mul]
    rw [mul_comm (H x x)⁻¹, mul_assoc, inv_mul_cancel₀ hx0, mul_one, add_neg_cancel]
  have hy'x : H y' x = 0 := by rw [hH.herm_symm, hxy', map_zero]
  by_cases hy'0 : H y' y' = 0
  · refine ⟨y', hy'W, fun h => one_ne_zero (hxy_ind (-((H x x)⁻¹ * H x y)) 1 ?_).2, hy'0⟩
    rw [neg_smul, one_smul, add_comm, ← sub_eq_add_neg]; exact h
  have hr_fix : σ₀ (-H y' y' * (H x x)⁻¹) = -H y' y' * (H x x)⁻¹ := by
    rw [map_mul, map_neg, map_inv₀, ← hH.herm_symm y' y', ← hH.herm_symm x x]
  obtain ⟨c, hc⟩ := (c2_herm_norm_surj hdQ hf σ₀ hσ_inv hσ_ne).2 _ hr_fix
  refine ⟨c • x + y', W.add_mem (W.smul_mem c hxW) hy'W, fun h => one_ne_zero (hxy_ind (c - (H x x)⁻¹ * H x y) 1 ?_).2, ?_⟩
  · have h1 : (c - (H x x)⁻¹ * H x y) • x + (1 : K) • y = c • x + y' := by
      simp only [y', sub_smul, one_smul]; abel
    exact h1.trans h
  · rw [hH.add_left, hH.add_right, hH.add_right, hH.smul_left, hH.smul_right, hH.smul_left, hH.smul_right,
      hxy', hy'x, mul_zero, mul_zero, add_zero, zero_add, ← mul_assoc, hc]
    rw [neg_mul, neg_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one, neg_add_cancel]

/-- Clean hyperbolic-pair extractor for Hermitian spaces: given `S : Finset A`, inside
`W := {w | ∀ s ∈ S, H s w = 0}` when `a₀ ≥ 2 * S.card + 3`, there exists a hyperbolic pair
`e, f ∈ W` (`H e e = 0, H f f = 0, H e f = 1`). -/
lemma c2_herm_hyp_in_perp {p f_u dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ : dQ = 2 * f_u) (hf : 1 ≤ f_u)
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ) (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _)
    (H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hH : IsHermitianForm σ₀ H)
    (S : Finset (Fin a₀ → GaloisField p dQ)) (hdim : 2 * S.card + 3 ≤ a₀) :
    ∃ e f : Fin a₀ → GaloisField p dQ,
      (∀ s ∈ S, H s e = 0) ∧ (∀ s ∈ S, H s f = 0) ∧ H e e = 0 ∧ H f f = 0 ∧ H e f = 1 := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  let W : Submodule K A :=
    { carrier := {w : A | ∀ s ∈ S, H s w = 0}
      zero_mem' := fun s _ => hH.zero_right s
      add_mem' := fun ha hb s hs => by rw [hH.add_right, ha s hs, hb s hs, add_zero]
      smul_mem' := fun c _ ha s hs => by rw [hH.smul_right, ha s hs, mul_zero] }
  let ev : A →ₗ[K] (S → K) :=
    { toFun := fun w s => H s.1 w
      map_add' := fun u v => by ext s; exact hH.add_right s.1 u v
      map_smul' := fun c u => by ext s; exact hH.smul_right s.1 c u }
  have hW_ker : W = LinearMap.ker ev := by
    ext w; simp [W, ev, funext_iff]
  have hW_dim : a₀ - S.card ≤ Module.finrank K W := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ev
    rw [Module.finrank_fin_fun, ← hW_ker] at h1
    have h2 : Module.finrank K (LinearMap.range ev) ≤ S.card := by
      calc Module.finrank K (LinearMap.range ev) ≤ Module.finrank K (S → K) := Submodule.finrank_le _
        _ = S.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    omega
  let R : Submodule K W := (Submodule.span K (S : Set A)).comap W.subtype
  have hR_dim : Module.finrank K R ≤ S.card := by
    have hle1 : Module.finrank K R ≤ Module.finrank K (Submodule.span K (S : Set A)) := by
      let f : R →ₗ[K] Submodule.span K (S : Set A) :=
        { toFun := fun r => ⟨r.1.1, r.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := f) (fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : Submodule.span K (S : Set A) => z.1) h)))
    exact hle1.trans ((finrank_span_le_card (S : Set A)).trans (by simp))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl R
  have hC_dim : 3 ≤ Module.finrank K C := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    omega
  let W₀ : Submodule K A := C.map W.subtype
  have hW₀_dim : 3 ≤ Module.finrank K W₀ := by
    rwa [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype W.subtype_injective C).symm]
  obtain ⟨e, heW₀, he_nz, he_iso⟩ := c2_herm_exists_iso_3d hdQ hf σ₀ hσ_inv hσ_ne H hH hW₀_dim
  rcases Submodule.mem_map.1 heW₀ with ⟨⟨e', he'W⟩, he'C, rfl⟩
  change H e' e' = 0 at he_iso
  have he_nspan : e' ∉ Submodule.span K (S : Set A) := fun hsp => by
    have hmemR : (⟨e', he'W⟩ : W) ∈ R := hsp
    have h0 : (⟨e', he'W⟩ : W) = 0 := by
      have : (⟨e', he'W⟩ : W) ∈ R ⊓ C := ⟨hmemR, he'C⟩
      rw [hC.inf_eq_bot] at this; exact this
    exact he_nz (congrArg Subtype.val h0)
  have hf0_ex : ∃ f₀ ∈ W, H e' f₀ ≠ 0 := by
    by_contra hall; push Not at hall
    let φ_e : Module.Dual K A := ⟨⟨fun w => H e' w, hH.add_right e'⟩, hH.smul_right e'⟩
    let φ_s : S → Module.Dual K A := fun s => ⟨⟨fun w => H s.1 w, hH.add_right s.1⟩, hH.smul_right s.1⟩
    have hmem_span : φ_e ∈ Submodule.span K (Set.range φ_s) := by
      let U : Submodule K (Module.Dual K A) := Submodule.span K (Set.range φ_s)
      by_contra hnot
      let evU (M : Submodule K (Module.Dual K A)) : A →ₗ[K] (M →ₗ[K] K) :=
        { toFun := fun w => ⟨⟨fun f => f.1 w, fun _ _ => rfl⟩, fun _ _ => rfl⟩
          map_add' := fun u v => by ext f; exact map_add f.1 u v
          map_smul' := fun c u => by ext f; exact map_smul f.1 c u }
      have hkerU_dim : ∀ M : Submodule K (Module.Dual K A),
          Module.finrank K (LinearMap.ker (evU M)) + Module.finrank K M = a₀ := fun M => by
        have h1 := LinearMap.finrank_range_add_finrank_ker (evU M)
        rw [Module.finrank_fin_fun] at h1
        haveI : Module.Free K M := Module.Free.of_divisionRing K M
        let bM := Module.finBasis K M
        let dualEquiv : (M →ₗ[K] K) ≃ₗ[K] (Fin (Module.finrank K M) → K) :=
          { toFun := fun f i => f (bM i)
            invFun := fun c =>
              { toFun := fun m => ∑ i, bM.repr m i * c i
                map_add' := fun x y => by simp [map_add, add_mul, Finset.sum_add_distrib]
                map_smul' := fun r x => by simp [map_smul, mul_assoc, Finset.mul_sum] }
            left_inv := fun f => LinearMap.ext fun m => by
              conv_rhs => rw [← bM.sum_repr m]
              simp only [map_sum, map_smul, smul_eq_mul]; rfl
            right_inv := fun c => funext fun i => by
              change ∑ j, bM.repr (bM i) j * c j = c i
              rw [Finset.sum_eq_single i (fun j _ hj => by rw [bM.repr_self, Finsupp.single_eq_of_ne hj, zero_mul])
                (fun h => absurd (Finset.mem_univ i) h), bM.repr_self, Finsupp.single_eq_same, one_mul]
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hsurj : Function.Surjective (evU M) := by
          rw [← LinearMap.range_eq_top]
          by_contra hne
          obtain ⟨ψ, hψ_ne, hψ_ker⟩ := (evU M).range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
          let m₀ : M := ∑ i, ψ (dualEquiv.symm (Pi.single i 1)) • bM i
          have hψ_eval : ∀ f : M →ₗ[K] K, ψ f = f m₀ := fun f => by
            have hf_exp : f = ∑ i, f (bM i) • dualEquiv.symm (Pi.single i 1) := by
              apply dualEquiv.injective; ext j
              simp only [map_sum, map_smul, dualEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne (Ne.symm hi), mul_zero])
                (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one]; rfl
            conv_lhs => rw [hf_exp]
            simp only [map_sum, map_smul, smul_eq_mul, m₀]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          have hm₀_zero : m₀.1 = 0 := LinearMap.ext fun w => by
            have h := hψ_ker (LinearMap.mem_range_self (evU M) w)
            change ψ (evU M w) = 0 at h
            rw [hψ_eval] at h; exact h
          apply hψ_ne; ext f
          rw [hψ_eval f, show m₀ = 0 from Subtype.ext hm₀_zero, map_zero, LinearMap.zero_apply]
        rw [LinearMap.range_eq_top.2 hsurj, finrank_top, LinearEquiv.finrank_eq dualEquiv, Module.finrank_fin_fun] at h1
        omega
      change φ_e ∉ U at hnot
      let U' := U ⊔ Submodule.span K {φ_e}
      have hU_lt : U < U' := lt_of_le_of_ne le_sup_left fun heq =>
        hnot (by
          rw [heq]
          exact (le_sup_right : Submodule.span K {φ_e} ≤ U') (Submodule.subset_span (Set.mem_singleton φ_e)))
      have hdim_lt : Module.finrank K U < Module.finrank K U' := Submodule.finrank_lt_finrank_of_lt hU_lt
      have hker_eq' : LinearMap.ker (evU U) = LinearMap.ker (evU U') := by
        ext w; simp only [LinearMap.mem_ker, LinearMap.ext_iff, evU, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
        constructor
        · intro hw ⟨f, hf⟩
          rcases Submodule.mem_sup.1 hf with ⟨u, hu, v, hv, rfl⟩
          rw [LinearMap.add_apply, hw ⟨u, hu⟩, zero_add]
          rcases Submodule.mem_span_singleton.1 hv with ⟨c, rfl⟩
          rw [LinearMap.smul_apply, smul_eq_mul]
          have hwW : w ∈ W := fun s hs => hw ⟨φ_s ⟨s, hs⟩, Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩⟩
          rw [show φ_e w = H e' w from rfl, hall w hwW, mul_zero]
        · intro hw ⟨u, hu⟩; exact hw ⟨u, (le_sup_left : U ≤ U') hu⟩
      have h1 := hkerU_dim U; have h2 := hkerU_dim U'
      rw [hker_eq'] at h1; omega
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
    obtain ⟨c, hc⟩ := hmem_span
    let linComb : A := ∑ s : S, σ₀.symm (c s) • s.1
    have hdiff_zero : e' - linComb = 0 := hH.nondeg _ fun w => by
      have hw : φ_e w = (c.sum fun s a => a • φ_s s) w := congrArg (fun f : Module.Dual K A => f w) hc.symm
      have hlin : H linComb w = ∑ s : S, c s * H s.1 w := by
        have hsum : ∀ (t : Finset S) (g : S → A), H (∑ s ∈ t, g s) w = ∑ s ∈ t, H (g s) w := fun t g => by
          induction t using Finset.induction_on with
          | empty => simp [hH.zero_left]
          | insert a t ha ih => rw [Finset.sum_insert ha, hH.add_left, ih, Finset.sum_insert ha]
        rw [hsum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [hH.smul_left, σ₀.apply_symm_apply]
      rw [sub_eq_add_neg, hH.add_left, hH.neg_left, hlin]
      have hsum_c : (c.sum fun s a => a • φ_s s) w = ∑ s : S, c s * H s.1 w := by
        rw [Finsupp.sum_fintype c (fun s a => a • φ_s s) (fun _ => zero_smul K _), LinearMap.sum_apply]
        simp [φ_s]
      rw [hsum_c] at hw
      change H e' w + -∑ s : S, c s * H s.1 w = 0
      rw [← sub_eq_add_neg]; exact sub_eq_zero.2 hw
    have he_eq : e' = linComb := sub_eq_zero.1 hdiff_zero
    exact he_nspan (he_eq ▸ Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span s.2))
  obtain ⟨f₀, hf₀W, hef₀⟩ := hf0_ex
  set f₁ : A := (H e' f₀)⁻¹ • f₀
  have hf₁W : f₁ ∈ W := W.smul_mem _ hf₀W
  have hef₁ : H e' f₁ = 1 := by simp only [f₁, hH.smul_right, inv_mul_cancel₀ hef₀]
  have hf₁e : H f₁ e' = 1 := by rw [hH.herm_symm, hef₁, map_one]
  have hf1_fix : σ₀ (-H f₁ f₁) = -H f₁ f₁ := by rw [map_neg, ← hH.herm_symm]
  obtain ⟨lam, hlam⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 _ hf1_fix
  let f : A := f₁ + lam • e'
  refine ⟨e', f, he'W, W.add_mem hf₁W (W.smul_mem lam he'W), he_iso, ?_, ?_⟩
  · simp only [f, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
      he_iso, hef₁, hf₁e, mul_zero, add_zero, mul_one]
    linear_combination hlam
  · simp only [f, hH.add_right, hH.smul_right, he_iso, mul_zero, add_zero, hef₁]

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
