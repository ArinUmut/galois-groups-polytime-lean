import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Action
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.ArtinSchreier
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.SpAction

/-!
# Family `G5` 2-Step Connectivity, Incidence Injectivity, and Pair-Orbital Connectivity
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.OrbitGeom`)

Proves `two_step_connectivity_G5`, `inc_injective_G5`, `exists_mem_OmegaEpsF`,
`exists_form_vanishing_pair`, `exists_dom_witness_sep`, and `psp_pairOrb_connected`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Geometry (tr mem_tr)
open scoped LinearAlgebra.Projectivization

/-- Artin–Schreier 2-step connectivity in `E(u)` (`m ≥ 5`): any two distinct forms `P₁, P₂ ∈ Ω^ε`
vanishing at `u ≠ 0` are connected by 2 parallelogram steps `P₁ → P' → P₂` inside `E(u)`. -/
theorem two_step_connectivity_G5 {f m : ℕ} (hf : 1 ≤ f) (hm : 5 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {u : Fin (2 * m) → K} (hu0 : u ≠ 0)
    {P₁ P₂ : OmegaEpsF K m ε} (hP₁u : P₁.1.1 u = 0) (hP₂u : P₂.1.1 u = 0) (hne : P₁ ≠ P₂) :
    ∃ (P' : OmegaEpsF K m ε) (w₁ w₂ : Fin (2 * m) → K),
      P'.1 = quadShift P₁.1 w₁ ∧ P₂.1 = quadShift P'.1 w₂ ∧
      P₁.1.1 w₁ = 0 ∧ stdSympEven K m u w₁ = 0 ∧
      (∀ a b : K, a • u + b • w₁ = 0 → a = 0 ∧ b = 0) ∧
      P'.1.1 w₂ = 0 ∧ stdSympEven K m u w₂ = 0 ∧
      (∀ a b : K, a • u + b • w₂ = 0 → a = 0 ∧ b = 0) := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hswap : ∀ x w : V, B x w = B w x := fun x w => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg]
  obtain ⟨y, hy, -⟩ := exists_unique_quadShift P₁.1 P₂.1
  have hy0 : y ≠ 0 := fun h0 => hne (Subtype.ext (by rw [hy, h0, quadShift_zero]))
  have hBuy : B u y = 0 := by
    have h0 := hP₂u
    rw [hy, quadShift_apply, hP₁u, zero_add] at h0
    have := sq_eq_zero_iff.1 h0
    rwa [hswap] at this
  have htr : trAS f (P₁.1.1 y) = 0 :=
    (quadShift_mem_OmegaEpsF_iff hf (by omega) hcard hε P₁ y).1 (by rw [← hy]; exact P₂.2)
  obtain ⟨t, ht⟩ := (trAS_eq_zero_iff f hf hcard (P₁.1.1 y)).1 htr
  by_cases hy_span : y ∈ Submodule.span K ({u} : Set V)
  · -- `y = c • u` (`c ≠ 0`): pick a hyperbolic pair `(e, f0)` in `{u, u'}^⊥`, step by `w₁ = e`, `w₂ = y + e`.
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy_span
    have hex_u' : ∃ u' : V, B u u' = 1 := by
      by_contra hall; push Not at hall
      exact hu0 (hB_nd.1 u fun w => by
        by_contra hne'; exact hall ((B u w)⁻¹ • w) (by rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hne']))
    obtain ⟨u', hBuu'⟩ := hex_u'
    let Hu : Submodule K (Fin (2 * m) → K) := Submodule.span K {u, u'}
    have hHu_nd : Hu ⊓ B.orthogonal Hu = ⊥ := by
      rw [eq_bot_iff]; rintro v ⟨hvH, hvO⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hvH
      have h1 : B u (a • u + b • u') = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) u (Submodule.subset_span (by simp))
      have h2 : B u' (a • u + b • u') = 0 :=
        (LinearMap.BilinForm.mem_orthogonal_iff.1 hvO) u' (Submodule.subset_span (by simp))
      simp only [map_add, LinearMap.BilinForm.smul_right, hB_alt u, hB_alt u', hBuu', hswap u' u,
        mul_zero, mul_one, add_zero, zero_add] at h1 h2
      rw [h2, h1, zero_smul, zero_smul, add_zero]; rfl
    let W : Submodule K (Fin (2 * m) → K) := B.orthogonal Hu
    have hW_nd : W ⊓ B.orthogonal W = ⊥ := by
      rw [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl, inf_comm]; exact hHu_nd
    have hW_dim : 4 ≤ Module.finrank K W := by
      have hW_eq : Module.finrank K W = 2 * m - Module.finrank K Hu := by
        dsimp only [W]; rw [LinearMap.BilinForm.finrank_orthogonal hB_nd, Module.finrank_fin_fun K]
      have hle : Module.finrank K Hu ≤ 2 :=
        (finrank_span_le_card (R := K) _).trans (by simp [Set.toFinset_insert]; exact Finset.card_insert_le _ _)
      rw [hW_eq]; omega
    obtain ⟨e, heW, f0, hf0W, hQe, _, hBef0⟩ := exists_hyperbolic_in_nondeg P₁.1 hW_nd hW_dim
    have hBue : B u e = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 heW) u (Submodule.subset_span (by simp))
    have hBuf0 : B u f0 = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hf0W) u (Submodule.subset_span (by simp))
    let P' : OmegaEpsF K m ε :=
      ⟨quadShift P₁.1 e, (quadShift_mem_OmegaEpsF_iff hf (by omega) hcard hε P₁ e).2 (by rw [hQe, trAS_zero])⟩
    have hP₂_eq : P₂.1 = quadShift P'.1 (c • u + e) := by
      rw [hy]; change quadShift P₁.1 (c • u) = quadShift (quadShift P₁.1 e) (c • u + e)
      rw [quadShift_add]; congr 1
      ext i; simp only [Pi.add_apply]; rw [add_comm ((c • u) i) (e i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hP'_w2 : P'.1.1 (c • u + e) = 0 := by
      change P₁.1.1 (c • u + e) + (B e (c • u + e)) ^ 2 = 0
      have hpol := congrArg (fun bb : LinearMap.BilinForm K V => bb (c • u) e) P₁.1.2
      rw [QuadraticMap.polarBilin_apply_apply] at hpol
      have hadd : P₁.1.1 (c • u + e) = P₁.1.1 (c • u) + P₁.1.1 e + B (c • u) e := by
        rw [QuadraticMap.map_add P₁.1.1, hpol]
      rw [hadd, QuadraticMap.map_smul, smul_eq_mul, hP₁u, mul_zero, hQe,
        LinearMap.BilinForm.smul_left, hBue, map_add, LinearMap.BilinForm.smul_right, hswap e u,
        hBue, hB_alt e]; ring
    have hind_e : ∀ a b : K, a • u + b • e = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have hf0 := congrArg (B f0) hab
      rw [map_zero, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
        hswap f0 u, hBuf0, hswap f0 e, hBef0, mul_zero, zero_add, mul_one] at hf0
      subst hf0; rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right hu0, rfl⟩
    have hind_w2 : ∀ a b : K, a • u + b • (c • u + e) = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have hf0 := congrArg (B f0) hab
      rw [map_zero, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, map_add,
        LinearMap.BilinForm.smul_right, hswap f0 u, hBuf0, hswap f0 e, hBef0] at hf0
      have hb0 : b = 0 := by linear_combination hf0
      subst hb0; rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right hu0, rfl⟩
    refine ⟨P', e, c • u + e, rfl, hP₂_eq, hQe, hBue, hind_e, hP'_w2,
      by rw [map_add, LinearMap.BilinForm.smul_right, hB_alt u, hBue, mul_zero, add_zero], hind_w2⟩
  · -- `y ∉ K ∙ u`: use `{u, u', y, z}^⊥` (`dim ≥ 6`), hyperbolic `(e, f0)`, `w₁ = t • z + e + P₁(t•z) • f0`.
    have hind_uy : ∀ a b : K, a • u + b • y = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      by_cases hb : b = 0
      · subst hb; rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.1 hab).resolve_right hu0, rfl⟩
      · exfalso; apply hy_span
        rw [Submodule.mem_span_singleton]
        refine ⟨b⁻¹ * a, ?_⟩
        have h1 : b • y = a • u := by
          have := congrArg (a • u + ·) hab
          rw [add_zero, ← add_assoc] at this
          have hz : a • u + a • u = 0 := by ext i; exact CharTwo.add_self_eq_zero _
          rw [hz, zero_add] at this; exact this
        rw [mul_smul, ← h1, inv_smul_smul₀ hb]
    obtain ⟨z, W, hBuz, hByz, hW_nd, hW_dim, hW_orth⟩ := exists_orth_complement_pair hm hBuy hind_uy
    obtain ⟨e, heW, f0, hf0W, hQe, hQf0, hBef0⟩ := exists_hyperbolic_in_nondeg P₁.1 hW_nd hW_dim
    obtain ⟨hBue, hBye, hBze⟩ := hW_orth e heW
    obtain ⟨hBuf0, hByf0, hBzf0⟩ := hW_orth f0 hf0W
    let a0 : K := P₁.1.1 (t • z)
    let w₁ : V := t • z + (e + a0 • f0)
    have hQw₁ : P₁.1.1 w₁ = 0 := by
      have hpol1 := congrArg (fun bb : LinearMap.BilinForm K V => bb (t • z) (e + a0 • f0)) P₁.1.2
      have hpol2 := congrArg (fun bb : LinearMap.BilinForm K V => bb e (a0 • f0)) P₁.1.2
      rw [QuadraticMap.polarBilin_apply_apply] at hpol1 hpol2
      have hadd1 : P₁.1.1 w₁ = P₁.1.1 (t • z) + P₁.1.1 (e + a0 • f0) + B (t • z) (e + a0 • f0) := by
        rw [QuadraticMap.map_add P₁.1.1, hpol1]
      have hadd2 : P₁.1.1 (e + a0 • f0) = P₁.1.1 e + P₁.1.1 (a0 • f0) + B e (a0 • f0) := by
        rw [QuadraticMap.map_add P₁.1.1, hpol2]
      have hB1 : B (t • z) (e + a0 • f0) = 0 := by
        rw [map_add, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right, hBze, hBzf0]; ring
      have hQf0' : P₁.1.1 (a0 • f0) = 0 := by rw [QuadraticMap.map_smul, smul_eq_mul, hQf0, mul_zero]
      rw [hadd1, hadd2, hB1, hQe, hQf0',
        LinearMap.BilinForm.smul_right, hBef0, mul_one, zero_add, zero_add, add_zero]
      exact CharTwo.add_self_eq_zero a0
    have hBu_w₁ : B u w₁ = 0 := by
      dsimp only [w₁]; rw [map_add, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
        hBuz, hBue, hBuf0]; ring
    have hBy_w₁ : B y w₁ = t := by
      dsimp only [w₁]; rw [map_add, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
        hByz, hBye, hByf0]; ring
    have hBf0_w₁ : B f0 w₁ = 1 := by
      dsimp only [w₁]; rw [map_add, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
        hswap f0 z, hBzf0, hswap f0 e, hBef0, hB_alt f0]; ring
    let P' : OmegaEpsF K m ε :=
      ⟨quadShift P₁.1 w₁, (quadShift_mem_OmegaEpsF_iff hf (by omega) hcard hε P₁ w₁).2 (by rw [hQw₁, trAS_zero])⟩
    let w₂ : V := y + w₁
    have hP₂_eq : P₂.1 = quadShift P'.1 w₂ := by
      rw [hy]; change quadShift P₁.1 y = quadShift (quadShift P₁.1 w₁) (y + w₁)
      rw [quadShift_add]; congr 1
      ext i; change y i = w₁ i + (y i + w₁ i); rw [add_comm (y i) (w₁ i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hP'_w2 : P'.1.1 w₂ = 0 := by
      change P₁.1.1 (y + w₁) + (B w₁ (y + w₁)) ^ 2 = 0
      have hpol := congrArg (fun bb : LinearMap.BilinForm K V => bb y w₁) P₁.1.2
      rw [QuadraticMap.polarBilin_apply_apply] at hpol
      have hadd : P₁.1.1 (y + w₁) = P₁.1.1 y + P₁.1.1 w₁ + B y w₁ := by
        rw [QuadraticMap.map_add P₁.1.1, hpol]
      have hBw : B w₁ (y + w₁) = B y w₁ := by
        rw [map_add, hB_alt w₁, add_zero, hswap w₁ y]
      rw [hadd, hBw]
      exact g5_two_step_connectivity (P₁.1.1 y) (P₁.1.1 w₁) (B y w₁) t hQw₁ hBy_w₁ ht
    have hind_w1 : ∀ a b : K, a • u + b • w₁ = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have hf0 := congrArg (B f0) hab
      rw [map_zero, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
        hswap f0 u, hBuf0, hBf0_w₁, mul_zero, zero_add, mul_one] at hf0
      subst hf0; rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right hu0, rfl⟩
    have hind_w2 : ∀ a b : K, a • u + b • w₂ = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      have hf0 := congrArg (B f0) hab
      rw [map_zero, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
        hswap f0 u, hBuf0, show B f0 w₂ = 1 by rw [map_add, hswap f0 y, hByf0, hBf0_w₁, zero_add],
        mul_zero, zero_add, mul_one] at hf0
      subst hf0; rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right hu0, rfl⟩
    refine ⟨P', w₁, w₂, rfl, hP₂_eq, hQw₁, hBu_w₁, hind_w1, hP'_w2,
      by rw [map_add, hBuy, hBu_w₁, add_zero], hind_w2⟩

/-- Distinct forms `Q₁ ≠ Q₂ ∈ OmegaEpsF K m ε` (`m ≥ 3`) have distinct singular sets. -/
theorem inc_injective_G5 {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    {m : ℕ} (hm : 3 ≤ m) {ε : ℤ} {Q₁ Q₂ : OmegaEpsF K m ε} (hne : Q₁ ≠ Q₂) :
    ∃ u : Fin (2 * m) → K, u ≠ 0 ∧ Q₁.1.1 u = 0 ∧ Q₂.1.1 u ≠ 0 := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hswap : ∀ x w : V, B x w = B w x := fun x w => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg]
  obtain ⟨v, hv, -⟩ := exists_unique_quadShift Q₁.1 Q₂.1
  have hv0 : v ≠ 0 := fun h0 => hne (Subtype.ext (by rw [hv, h0, quadShift_zero]))
  have hex_z : ∃ z : V, B v z = 1 := by
    by_contra hall; push Not at hall
    exact hv0 (hB_nd.1 v fun w => by
      by_contra hne'; exact hall ((B v w)⁻¹ • w) (by rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hne']))
  obtain ⟨z, hBvz⟩ := hex_z
  let H : Submodule K (Fin (2 * m) → K) := Submodule.span K {v, z}
  have hH_nd : H ⊓ B.orthogonal H = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxH, hxO⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hxH
    have h1 : B v (a • v + b • z) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hxO) v (Submodule.subset_span (by simp))
    have h2 : B z (a • v + b • z) = 0 :=
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hxO) z (Submodule.subset_span (by simp))
    simp only [map_add, LinearMap.BilinForm.smul_right, hB_alt v, hB_alt z, hBvz, hswap z v,
      mul_zero, mul_one, add_zero, zero_add] at h1 h2
    rw [h2, h1, zero_smul, zero_smul, add_zero]; rfl
  let W : Submodule K (Fin (2 * m) → K) := B.orthogonal H
  have hW_nd : W ⊓ B.orthogonal W = ⊥ := by
    rw [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl, inf_comm]; exact hH_nd
  have hW_dim : 4 ≤ Module.finrank K W := by
    have hW_eq : Module.finrank K W = 2 * m - Module.finrank K H := by
      dsimp only [W]; rw [LinearMap.BilinForm.finrank_orthogonal hB_nd, Module.finrank_fin_fun K]
    have hle : Module.finrank K H ≤ 2 :=
      (finrank_span_le_card (R := K) _).trans (by simp [Set.toFinset_insert]; exact Finset.card_insert_le _ _)
    rw [hW_eq]; omega
  obtain ⟨e, heW, f0, hf0W, hQe, hQf0, hBef0⟩ := exists_hyperbolic_in_nondeg Q₁.1 hW_nd hW_dim
  have hBve : B v e = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 heW) v (Submodule.subset_span (by simp))
  have hBze : B z e = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 heW) z (Submodule.subset_span (by simp))
  have hBvf0 : B v f0 = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hf0W) v (Submodule.subset_span (by simp))
  have hBzf0 : B z f0 = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hf0W) z (Submodule.subset_span (by simp))
  let a : K := Q₁.1.1 z
  let u : V := z + (e + a • f0)
  have hBvu : B v u = 1 := by
    dsimp only [u]; rw [map_add, map_add, LinearMap.BilinForm.smul_right, hBvz, hBve, hBvf0]; ring
  have hQ₁u : Q₁.1.1 u = 0 := by
    have hpol1 := congrArg (fun bb : LinearMap.BilinForm K V => bb z (e + a • f0)) Q₁.1.2
    have hpol2 := congrArg (fun bb : LinearMap.BilinForm K V => bb e (a • f0)) Q₁.1.2
    rw [QuadraticMap.polarBilin_apply_apply] at hpol1 hpol2
    have hadd1 : Q₁.1.1 u = Q₁.1.1 z + Q₁.1.1 (e + a • f0) + B z (e + a • f0) := by
      rw [QuadraticMap.map_add Q₁.1.1, hpol1]
    have hadd2 : Q₁.1.1 (e + a • f0) = Q₁.1.1 e + Q₁.1.1 (a • f0) + B e (a • f0) := by
      rw [QuadraticMap.map_add Q₁.1.1, hpol2]
    have hB1 : B z (e + a • f0) = 0 := by
      rw [map_add, LinearMap.BilinForm.smul_right, hBze, hBzf0]; ring
    rw [hadd1, hadd2, hB1, hQe, QuadraticMap.map_smul, smul_eq_mul, hQf0, mul_zero,
      LinearMap.BilinForm.smul_right, hBef0, mul_one, zero_add, zero_add, add_zero]
    exact CharTwo.add_self_eq_zero a
  refine ⟨u, fun h0 => one_ne_zero (by rw [← hBvu, h0, map_zero]), hQ₁u, ?_⟩
  rw [hv, quadShift_apply, hQ₁u, hBvu]; simp

/-- Nonemptiness of `OmegaEpsF K m ε` (`1 ≤ f`, `1 ≤ m`, `ε ∈ {1, -1}`). -/
theorem exists_mem_OmegaEpsF {f m : ℕ} (hf : 1 ≤ f) (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Nonempty (OmegaEpsF K m ε) := by
  have h2 := card_OmegaEpsF_mul_two hf hm hcard hε
  have hq2 : 2 ≤ Fintype.card K := by rw [hcard]; exact Nat.le_self_pow (by omega) 2
  have hpos : 0 < Fintype.card (OmegaEpsF K m ε) := by
    have hqm : 2 ≤ (Fintype.card K : ℤ) ^ m := by
      have : (2 : ℤ) ^ 1 ≤ (Fintype.card K : ℤ) ^ m := by
        calc (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by norm_num) hm
          _ ≤ (Fintype.card K : ℤ) ^ m := pow_le_pow_left₀ (by norm_num) (by omega) m
      simpa using this
    rcases hε with rfl | rfl <;> nlinarith
  exact Fintype.card_pos_iff.1 hpos

/-- For any nonzero `u`, there exists `P ∈ OmegaEpsF K m ε` with `P u = 0` (`m ≥ 3`), and for any
non-orthogonal pair `B u v ≠ 0`, there exists `P ∈ OmegaEpsF K m ε` with `P u = P v = 0`. -/
theorem exists_form_vanishing_pair {f m : ℕ} (hf : 1 ≤ f) (hm : 3 ≤ m)
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hWittSp : WittSymplectic)
    {u v : Fin (2 * m) → K} (hBuv : stdSympEven K m u v ≠ 0) :
    ∃ P : OmegaEpsF K m ε, P.1.1 u = 0 ∧ P.1.1 v = 0 := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  obtain ⟨P₀⟩ := exists_mem_OmegaEpsF hf (by omega) hcard hε (K := K) (m := m)
  have htop_nd : (⊤ : Submodule K V) ⊓ B.orthogonal ⊤ = ⊥ := by
    rw [top_inf_eq, eq_bot_iff]; intro x hx
    exact hB_nd.1 x fun y => by
      have := (LinearMap.BilinForm.mem_orthogonal_iff.1 hx) y trivial
      rwa [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, neg_eq_zero] at this
  have htop_dim : 4 ≤ Module.finrank K (⊤ : Submodule K V) := by
    rw [finrank_top, Module.finrank_fin_fun K]; omega
  obtain ⟨e₀, -, f₀, -, hPe₀, hPf₀, hBef₀⟩ := exists_hyperbolic_in_nondeg P₀.1 htop_nd htop_dim
  have hBef₀' : B e₀ f₀ = 1 := hBef₀
  let v' : V := (B u v)⁻¹ • v
  have hBuv' : B u v' = 1 := by rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hBuv]
  have hind1 : ∀ a b : K, a • e₀ + b • f₀ = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have h1 := congrArg (B f₀) hab
    have h2 := congrArg (B e₀) hab
    have hneg : ∀ x : K, -x = x := fun x => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)).symm
    have hswap : B f₀ e₀ = 1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg, hBef₀']
    simp only [map_zero, map_add, LinearMap.BilinForm.smul_right, hB_alt e₀, hB_alt f₀, hBef₀', hswap,
      mul_zero, mul_one, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  have hind2 : ∀ a b : K, a • u + b • v' = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have h1 := congrArg (B v') hab
    have h2 := congrArg (B u) hab
    have hneg : ∀ x : K, -x = x := fun x => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)).symm
    have hswap : B v' u = 1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg, hBuv']
    simp only [map_zero, map_add, LinearMap.BilinForm.smul_right, hB_alt u, hB_alt v', hBuv', hswap,
      mul_zero, mul_one, add_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  have hli1 : LinearIndependent K ![e₀, f₀] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := hind1 (c 0) (c 1) hc; intro i; fin_cases i <;> assumption
  have hli2 : LinearIndependent K ![u, v'] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := hind2 (c 0) (c 1) hc; intro i; fin_cases i <;> assumption
  let U : Submodule K V := Submodule.span K (Set.range ![e₀, f₀])
  let W : Submodule K V := Submodule.span K (Set.range ![u, v'])
  let eU : (Fin 2 → K) ≃ₗ[K] U :=
    (LinearEquiv.ofInjective (Fintype.linearCombination K ![e₀, f₀]) fun c₁ c₂ h => by
      have h0 : Fintype.linearCombination K ![e₀, f₀] (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
      exact sub_eq_zero.1 (funext ((Fintype.linearIndependent_iff.1 hli1) (c₁ - c₂)
        (by simpa [Fintype.linearCombination_apply] using h0)))).trans
      (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination _ _))
  let eW : (Fin 2 → K) ≃ₗ[K] W :=
    (LinearEquiv.ofInjective (Fintype.linearCombination K ![u, v']) fun c₁ c₂ h => by
      have h0 : Fintype.linearCombination K ![u, v'] (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
      exact sub_eq_zero.1 (funext ((Fintype.linearIndependent_iff.1 hli2) (c₁ - c₂)
        (by simpa [Fintype.linearCombination_apply] using h0)))).trans
      (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination _ _))
  let ψ : U ≃ₗ[K] W := eU.symm.trans eW
  have hψ_B : ∀ x y : U, B (ψ x) (ψ y) = B x y := by
    intro x y
    let cx := eU.symm x; let cy := eU.symm y
    have hx : (x : V) = cx 0 • e₀ + cx 1 • f₀ := by
      have := congrArg Subtype.val (eU.apply_symm_apply x)
      change Fintype.linearCombination K ![e₀, f₀] cx = (x : V) at this
      simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using this.symm
    have hy : (y : V) = cy 0 • e₀ + cy 1 • f₀ := by
      have := congrArg Subtype.val (eU.apply_symm_apply y)
      change Fintype.linearCombination K ![e₀, f₀] cy = (y : V) at this
      simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using this.symm
    have hψx : (ψ x : V) = cx 0 • u + cx 1 • v' := by
      change Fintype.linearCombination K ![u, v'] cx = _
      simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    have hψy : (ψ y : V) = cy 0 • u + cy 1 • v' := by
      change Fintype.linearCombination K ![u, v'] cy = _
      simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    rw [hx, hy, hψx, hψy]
    have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
    have hs1 : B f₀ e₀ = 1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg, hBef₀]
    have hs2 : B v' u = 1 := by rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg, hBuv']
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB_alt e₀, hB_alt f₀, hB_alt u, hB_alt v', hBef₀', hBuv', hs1, hs2]
  obtain ⟨g, hgB, hgU⟩ := hWittSp K (2 * m) B hB_alt hB_nd U W ψ hψ_B
  have hge₀ : g e₀ = u := by
    have h := hgU (eU ![1, 0])
    have h1 : (eU ![1, 0] : V) = e₀ := by
      change Fintype.linearCombination K ![e₀, f₀] ![1, 0] = e₀
      simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    have h2 : (ψ (eU ![1, 0]) : V) = u := by
      change (eW (eU.symm (eU ![1, 0])) : V) = u
      rw [eU.symm_apply_apply]
      change Fintype.linearCombination K ![u, v'] ![1, 0] = u
      simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    rw [h1, h2] at h; exact h
  have hgf₀ : g f₀ = v' := by
    have h := hgU (eU ![0, 1])
    have h1 : (eU ![0, 1] : V) = f₀ := by
      change Fintype.linearCombination K ![e₀, f₀] ![0, 1] = f₀
      simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    have h2 : (ψ (eU ![0, 1]) : V) = v' := by
      change (eW (eU.symm (eU ![0, 1])) : V) = v'
      rw [eU.symm_apply_apply]
      change Fintype.linearCombination K ![u, v'] ![0, 1] = v'
      simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    rw [h1, h2] at h; exact h
  let P1Q : QFormsOverF B :=
    gammaSpActOnQ m (g := g.toEquiv) (σ := RingEquiv.refl K) (c := 1) one_ne_zero
      (fun x y => g.map_add x y) (fun a x => g.map_smul a x)
      (fun x y => by simp only [RingEquiv.refl_apply, one_mul]; exact hgB x y) P₀.1
  have hP1_app : ∀ x, P1Q.1 x = P₀.1.1 (g.symm x) := fun x => by change 1 * P₀.1.1 (g.symm x) = _; rw [one_mul]
  have hP1_zc : zeroCountF P1Q.1 = zeroCountF P₀.1.1 := by
    have hfun : P1Q.1 = fun x => P₀.1.1 (g.symm.toEquiv x) := funext hP1_app
    change zeroCountF (fun x => P1Q.1 x) = _; rw [hfun]; exact zeroCountF_comp P₀.1.1 g.symm.toEquiv
  refine ⟨⟨P1Q, by rw [hP1_zc]; exact P₀.2⟩, ?_, ?_⟩
  · change P1Q.1 u = 0
    rw [hP1_app, ← hge₀, LinearEquiv.symm_apply_apply, hPe₀]
  · change P1Q.1 v = 0
    have hv_eq : v = B u v • v' := by dsimp [v']; rw [smul_smul, mul_inv_cancel₀ hBuv, one_smul]
    rw [hv_eq, QuadraticMap.map_smul, smul_eq_mul, hP1_app, ← hgf₀, LinearEquiv.symm_apply_apply, hPf₀, mul_zero]

/-- For distinct projective points `[u] ≠ [v]` (`m ≥ 5`), there exists `P ∈ OmegaEpsF K m ε`
with `P u = 0` and `P v ≠ 0`. -/
theorem exists_dom_witness_sep {f m : ℕ} (hf : 1 ≤ f) (hm : 5 ≤ m)
    {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hWittSp : WittSymplectic)
    {u v : Fin (2 * m) → K} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hneq : Projectivization.mk K u hu0 ≠ Projectivization.mk K v hv0) :
    ∃ P : OmegaEpsF K m ε, P.1.1 u = 0 ∧ P.1.1 v ≠ 0 := by
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hswap : ∀ x w : V, B x w = B w x := fun x w => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg]
  have hind : ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    by_cases hb : b = 0
    · subst hb; rw [zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.1 hab).resolve_right hu0, rfl⟩
    · exfalso; apply hneq
      have ha : a ≠ 0 := fun h0 => hv0 (by rw [h0, zero_smul, zero_add] at hab; exact (smul_eq_zero.1 hab).resolve_left hb)
      have hlin : b • v = a • u := by
        have := congrArg (a • u + ·) hab
        rw [add_zero, ← add_assoc] at this
        have hz : a • u + a • u = 0 := by ext i; exact CharTwo.add_self_eq_zero _
        rw [hz, zero_add] at this; exact this
      exact (Projectivization.mk_eq_mk_iff K u v hu0 hv0).2
        ⟨Units.mk0 (a⁻¹ * b) (mul_ne_zero (inv_ne_zero ha) hb), by
          simp only [Units.smul_def, Units.val_mk0, mul_smul, hlin, inv_smul_smul₀ ha]⟩
  -- First pick `P₁ ∈ OmegaEpsF K m ε` with `P₁ u = 0`.
  have hex_u' : ∃ u' : V, B u u' ≠ 0 := by
    by_contra hall; push Not at hall; exact hu0 (hB_nd.1 u hall)
  obtain ⟨u', hBuu'⟩ := hex_u'
  obtain ⟨P₁, hP₁u, -⟩ := exists_form_vanishing_pair hf (by omega) hcard hε hWittSp hBuu'
  by_cases hP₁v : P₁.1.1 v = 0
  · by_cases hBuv : B u v = 0
    · obtain ⟨z, W, hBuz, hBvz, hW_nd, hW_dim, hW_orth⟩ := exists_orth_complement_pair hm hBuv hind
      obtain ⟨e, heW, f0, hf0W, hQe, hQf0, hBef0⟩ := exists_hyperbolic_in_nondeg P₁.1 hW_nd hW_dim
      obtain ⟨hBue, hBve, hBze⟩ := hW_orth e heW
      obtain ⟨hBuf0, hBvf0, hBzf0⟩ := hW_orth f0 hf0W
      let a0 : K := P₁.1.1 z
      let w : V := z + (e + a0 • f0)
      have hQw : P₁.1.1 w = 0 := by
        have hpol1 := congrArg (fun bb : LinearMap.BilinForm K V => bb z (e + a0 • f0)) P₁.1.2
        have hpol2 := congrArg (fun bb : LinearMap.BilinForm K V => bb e (a0 • f0)) P₁.1.2
        rw [QuadraticMap.polarBilin_apply_apply] at hpol1 hpol2
        have hadd1 : P₁.1.1 w = P₁.1.1 z + P₁.1.1 (e + a0 • f0) + B z (e + a0 • f0) := by
          rw [QuadraticMap.map_add P₁.1.1, hpol1]
        have hadd2 : P₁.1.1 (e + a0 • f0) = P₁.1.1 e + P₁.1.1 (a0 • f0) + B e (a0 • f0) := by
          rw [QuadraticMap.map_add P₁.1.1, hpol2]
        have hB1 : B z (e + a0 • f0) = 0 := by
          rw [map_add, LinearMap.BilinForm.smul_right, hBze, hBzf0]; ring
        rw [hadd1, hadd2, hB1, hQe, QuadraticMap.map_smul, smul_eq_mul, hQf0, mul_zero,
          LinearMap.BilinForm.smul_right, hBef0, mul_one, zero_add, zero_add, add_zero]
        exact CharTwo.add_self_eq_zero a0
      let P₂ : OmegaEpsF K m ε :=
        ⟨quadShift P₁.1 w, (quadShift_mem_OmegaEpsF_iff hf (by omega) hcard hε P₁ w).2 (by rw [hQw, trAS_zero])⟩
      refine ⟨P₂, ?_, ?_⟩
      · change P₁.1.1 u + (B w u) ^ 2 = 0
        have hBwu : B w u = 0 := by
          rw [hswap w u]; dsimp only [w]; rw [map_add, map_add, LinearMap.BilinForm.smul_right, hBuz, hBue, hBuf0]; ring
        rw [hP₁u, hBwu]; ring
      · change P₁.1.1 v + (B w v) ^ 2 ≠ 0
        have hBwv : B w v = 1 := by
          rw [hswap w v]; dsimp only [w]; rw [map_add, map_add, LinearMap.BilinForm.smul_right, hBvz, hBve, hBvf0]; ring
        rw [hP₁v, hBwv]; simp
    · let P₂ : OmegaEpsF K m ε :=
        ⟨quadShift P₁.1 u, (quadShift_mem_OmegaEpsF_iff hf (by omega) hcard hε P₁ u).2 (by rw [hP₁u, trAS_zero])⟩
      refine ⟨P₂, ?_, ?_⟩
      · change P₁.1.1 u + (B u u) ^ 2 = 0; rw [hP₁u, hB_alt u]; simp
      · change P₁.1.1 v + (B u v) ^ 2 ≠ 0; rw [hP₁v, zero_add]; exact pow_ne_zero 2 hBuv
  · exact ⟨P₁, hP₁u, hP₁v⟩

/-! ## 3. Connectedness of nontrivial 2-orbital graphs of `H ≥ PSp` -/

/-- When `PSp K (Fin (2 * m) → K) (stdSympEven K m) ≤ tr φ H` (`3 ≤ m`, `CharP K 2`),
every nonempty `H`-orbit `O₂ : List (Fin 2 ↪ Fin M)` induces a connected `pairOrbGraph M O₂`. -/
theorem psp_pairOrb_connected {K : Type} [Field K] [Fintype K] [CharP K 2]
    {M m : ℕ} (hm : 3 ≤ m) (hWittSp : WittSymplectic)
    {H : Subgroup (Perm (Fin M))}
    (φ : Fin M ≃ ℙ K (Fin (2 * m) → K))
    (hPSp : PSp K (Fin (2 * m) → K) (stdSympEven K m) ≤ tr φ H)
    {O₂ : List (Fin 2 ↪ Fin M)} (hne : O₂ ≠ [])
    (hO₂_iff : ∀ ω : Fin 2 ↪ Fin M, ω ∈ O₂ ↔ ∃ ω₀ ∈ O₂, ∃ g ∈ H, ω₀.trans g.toEmbedding = ω) :
    (pairOrbGraph M O₂).toGraph.Connected := by
  classical
  let V := Fin (2 * m) → K
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hswap : ∀ x w : V, B x w = B w x := fun x w => by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB_alt, hneg]
  have hneM : Nonempty (Fin M) := ⟨φ.symm (Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) (by
    intro h0; have := congrFun h0 ⟨0, by omega⟩; simp at this))⟩
  letI : Nontrivial (Fin (2 * m) → K) := ⟨⟨0, Pi.single ⟨0, by omega⟩ 1, fun h => by
    have h0 := congrFun h ⟨0, by omega⟩; simp at h0⟩⟩
  obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil O₂ hne
  let u₀ : V := (φ (ω₀ 0)).rep
  let v₀ : V := (φ (ω₀ 1)).rep
  have hne01 : ω₀ 0 ≠ ω₀ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (ω₀.injective h)
  have hsp_pair : ∀ (x y : Fin M) (ux vy : V) (hux : ux ≠ 0) (hvy : vy ≠ 0),
      φ x = Projectivization.mk K ux hux → φ y = Projectivization.mk K vy hvy →
      (∀ a b : K, a • ux + b • vy = 0 → a = 0 ∧ b = 0) →
      (B ux vy = 0 ↔ B u₀ v₀ = 0) → (pairOrbGraph M O₂).toGraph.Adj x y := by
    intro x y ux vy hux hvy hφx hφy hind hBiff
    have hxy : x ≠ y := fun h => by
      subst h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K ux vy hux hvy).1 (hφx.symm.trans hφy)
      have h0 : (1 : K) • ux + (c : K) • vy = 0 := by
        rw [one_smul, ← Units.smul_def, hc]; ext i; exact CharTwo.add_self_eq_zero _
      exact one_ne_zero (hind 1 c h0).1
    -- Scale `vy` if `B u₀ v₀ ≠ 0` so `B ux vy' = B u₀ v₀`, then apply `WittSymplectic`.
    let vy' : V := if h0 : B u₀ v₀ = 0 then vy else (B u₀ v₀ / B ux vy) • vy
    have hB_eq : B ux vy' = B u₀ v₀ := by
      dsimp only [vy']; split_ifs with h0
      · rw [h0]; exact hBiff.2 h0
      · have hBxy : B ux vy ≠ 0 := fun h => h0 (hBiff.1 h)
        rw [LinearMap.BilinForm.smul_right, div_mul_cancel₀ _ hBxy]
    have hvy'_nz : vy' ≠ 0 := by
      dsimp only [vy']; split_ifs with h0
      · exact hvy
      · exact smul_ne_zero (div_ne_zero h0 (fun h => h0 (hBiff.1 h))) hvy
    have hφy' : φ y = Projectivization.mk K vy' hvy'_nz := by
      rw [hφy]; dsimp only [vy']; split_ifs with h0
      · rfl
      · exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2
          ⟨Units.mk0 (B ux vy / B u₀ v₀) (div_ne_zero (fun h => h0 (hBiff.1 h)) h0), by
            simp only [Units.smul_def, Units.val_mk0, smul_smul,
              div_mul_div_cancel₀ h0, div_self (fun h => h0 (hBiff.1 h)), one_smul]⟩
    have hind0 : ∀ a b : K, a • u₀ + b • v₀ = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      by_cases hb : b = 0
      · subst hb; rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.1 hab).resolve_right (φ (ω₀ 0)).rep_ne_zero, rfl⟩
      · exfalso; apply hne01; apply φ.injective
        have ha : a ≠ 0 := fun h0 => (φ (ω₀ 1)).rep_ne_zero
          (by rw [h0, zero_smul, zero_add] at hab; exact (smul_eq_zero.1 hab).resolve_left hb)
        have hlin : b • v₀ = a • u₀ := by
          have := congrArg (a • u₀ + ·) hab
          rw [add_zero, ← add_assoc] at this
          have hz : a • u₀ + a • u₀ = 0 := by ext i; exact CharTwo.add_self_eq_zero _
          rw [hz, zero_add] at this; exact this
        rw [← Projectivization.mk_rep (φ (ω₀ 0)), ← Projectivization.mk_rep (φ (ω₀ 1))]
        exact (Projectivization.mk_eq_mk_iff K u₀ v₀ _ _).2
          ⟨Units.mk0 (a⁻¹ * b) (mul_ne_zero (inv_ne_zero ha) hb), by
            simp only [Units.smul_def, Units.val_mk0, mul_smul, hlin, inv_smul_smul₀ ha]⟩
    have hind' : ∀ a b : K, a • ux + b • vy' = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      dsimp only [vy'] at hab; split_ifs at hab with h0
      · exact hind a b hab
      · rw [smul_smul] at hab
        obtain ⟨ha, hb⟩ := hind a (b * (B u₀ v₀ / B ux vy)) hab
        exact ⟨ha, (mul_eq_zero.1 hb).resolve_right (div_ne_zero h0 (fun h => h0 (hBiff.1 h)))⟩
    have hli0 : LinearIndependent K ![u₀, v₀] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      obtain ⟨h0, h1⟩ := hind0 (c 0) (c 1) hc; intro i; fin_cases i <;> assumption
    have hli' : LinearIndependent K ![ux, vy'] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      obtain ⟨h0, h1⟩ := hind' (c 0) (c 1) hc; intro i; fin_cases i <;> assumption
    let U : Submodule K V := Submodule.span K (Set.range ![u₀, v₀])
    let W : Submodule K V := Submodule.span K (Set.range ![ux, vy'])
    let eU : (Fin 2 → K) ≃ₗ[K] U :=
      (LinearEquiv.ofInjective (Fintype.linearCombination K ![u₀, v₀]) fun c₁ c₂ h => by
        have h0 : Fintype.linearCombination K ![u₀, v₀] (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
        exact sub_eq_zero.1 (funext ((Fintype.linearIndependent_iff.1 hli0) (c₁ - c₂)
          (by simpa [Fintype.linearCombination_apply] using h0)))).trans
        (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination _ _))
    let eW : (Fin 2 → K) ≃ₗ[K] W :=
      (LinearEquiv.ofInjective (Fintype.linearCombination K ![ux, vy']) fun c₁ c₂ h => by
        have h0 : Fintype.linearCombination K ![ux, vy'] (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
        exact sub_eq_zero.1 (funext ((Fintype.linearIndependent_iff.1 hli') (c₁ - c₂)
          (by simpa [Fintype.linearCombination_apply] using h0)))).trans
        (LinearEquiv.ofEq _ _ (Fintype.range_linearCombination _ _))
    let ψ : U ≃ₗ[K] W := eU.symm.trans eW
    have hψ_B : ∀ a b : U, B (ψ a) (ψ b) = B a b := fun a b => by
      let ca := eU.symm a; let cb := eU.symm b
      have ha : (a : V) = ca 0 • u₀ + ca 1 • v₀ := by
        have := congrArg Subtype.val (eU.apply_symm_apply a)
        change Fintype.linearCombination K ![u₀, v₀] ca = (a : V) at this
        simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using this.symm
      have hb : (b : V) = cb 0 • u₀ + cb 1 • v₀ := by
        have := congrArg Subtype.val (eU.apply_symm_apply b)
        change Fintype.linearCombination K ![u₀, v₀] cb = (b : V) at this
        simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using this.symm
      have hψa : (ψ a : V) = ca 0 • ux + ca 1 • vy' := by
        change Fintype.linearCombination K ![ux, vy'] ca = _; simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
      have hψb : (ψ b : V) = cb 0 • ux + cb 1 • vy' := by
        change Fintype.linearCombination K ![ux, vy'] cb = _; simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
      rw [ha, hb, hψa, hψb]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hB_alt u₀, hB_alt v₀, hB_alt ux, hB_alt vy',
        hswap vy' ux, hswap v₀ u₀, hB_eq]
    obtain ⟨g, hgB, hgU⟩ := hWittSp K (2 * m) B hB_alt hB_nd U W ψ hψ_B
    have hgu₀ : g u₀ = ux := by
      have h := hgU (eU ![1, 0])
      have h1 : (eU ![1, 0] : V) = u₀ := by
        change Fintype.linearCombination K ![u₀, v₀] ![1, 0] = u₀
        simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
      have h2 : (ψ (eU ![1, 0]) : V) = ux := by
        change (eW (eU.symm (eU ![1, 0])) : V) = ux
        rw [eU.symm_apply_apply]
        change Fintype.linearCombination K ![ux, vy'] ![1, 0] = ux
        simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
      rw [h1, h2] at h; exact h
    have hgv₀ : g v₀ = vy' := by
      have h := hgU (eU ![0, 1])
      have h1 : (eU ![0, 1] : V) = v₀ := by
        change Fintype.linearCombination K ![u₀, v₀] ![0, 1] = v₀
        simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
      have h2 : (ψ (eU ![0, 1]) : V) = vy' := by
        change (eW (eU.symm (eU ![0, 1])) : V) = vy'
        rw [eU.symm_apply_apply]
        change Fintype.linearCombination K ![ux, vy'] ![0, 1] = vy'
        simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
      rw [h1, h2] at h; exact h
    have hg_sp : g.toEquiv ∈ Sp K V B := ⟨g, hgB, rfl⟩
    let gG : GammaL K V := ⟨g.toEquiv, GLV_le_GammaL K V (Sp_le_GLV K V B hg_sp)⟩
    have hg_psp : projPerm gG ∈ PSp K V B :=
      ⟨g.toEquiv, hg_sp, fun v hv =>
        ⟨GammaL_apply_ne_zero gG hv, projPerm_mk gG v hv (GammaL_apply_ne_zero gG hv)⟩⟩
    have hg_mem : projPerm gG ∈ tr φ H := hPSp hg_psp
    let h : Perm (Fin M) := φ.symm.permCongr (projPerm gG)
    have hhH : h ∈ H := mem_tr.1 hg_mem
    have h_0 : h (ω₀ 0) = x := by
      apply φ.injective
      have h1 : φ (h (ω₀ 0)) = projPerm gG (φ (ω₀ 0)) := by simp [h, Equiv.permCongr_apply]
      rw [h1, ← Projectivization.mk_rep (φ (ω₀ 0)),
        projPerm_mk gG u₀ (φ (ω₀ 0)).rep_ne_zero (GammaL_apply_ne_zero gG (φ (ω₀ 0)).rep_ne_zero)]
      rw [hφx]; exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hgu₀.symm⟩
    have h_1 : h (ω₀ 1) = y := by
      apply φ.injective
      have h1 : φ (h (ω₀ 1)) = projPerm gG (φ (ω₀ 1)) := by simp [h, Equiv.permCongr_apply]
      rw [h1, ← Projectivization.mk_rep (φ (ω₀ 1)),
        projPerm_mk gG v₀ (φ (ω₀ 1)).rep_ne_zero (GammaL_apply_ne_zero gG (φ (ω₀ 1)).rep_ne_zero)]
      rw [hφy']; exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hgv₀.symm⟩
    let ω : Fin 2 ↪ Fin M := ω₀.trans h.toEmbedding
    have hω_mem : ω ∈ O₂ := (hO₂_iff ω).2 ⟨ω₀, hω₀, h, hhH, rfl⟩
    have hω0 : ω 0 = x := h_0
    have hω1 : ω 1 = y := h_1
    refine ⟨hxy, Or.inl ?_⟩
    simp only [pairOrbGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
      Bool.or_eq_true, beq_iff_eq]
    exact ⟨hxy, ω, hω_mem, Or.inl ⟨hω0, hω1⟩⟩
  have hneN : Nonempty (Fin (pairOrbGraph M O₂).N) := hneM
  refine @SimpleGraph.Connected.mk _ _ (fun x y => ?_) hneN
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl x
  let ux := (φ x).rep; let vy := (φ y).rep
  have hind_xy : ∀ a b : K, a • ux + b • vy = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    by_cases hb : b = 0
    · subst hb; rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right (φ x).rep_ne_zero, rfl⟩
    · exfalso; apply hxy; apply φ.injective
      have ha : a ≠ 0 := fun h0 => (φ y).rep_ne_zero
        (by rw [h0, zero_smul, zero_add] at hab; exact (smul_eq_zero.1 hab).resolve_left hb)
      have hlin : b • vy = a • ux := by
        have := congrArg (a • ux + ·) hab
        rw [add_zero, ← add_assoc] at this
        have hz : a • ux + a • ux = 0 := by ext i; exact CharTwo.add_self_eq_zero _
        rw [hz, zero_add] at this; exact this
      rw [← Projectivization.mk_rep (φ x), ← Projectivization.mk_rep (φ y)]
      exact (Projectivization.mk_eq_mk_iff K ux vy _ _).2
        ⟨Units.mk0 (a⁻¹ * b) (mul_ne_zero (inv_ne_zero ha) hb), by
          simp only [Units.smul_def, Units.val_mk0, mul_smul, hlin, inv_smul_smul₀ ha]⟩
  by_cases hB0 : B u₀ v₀ = 0
  · -- Orthogonal orbital: pick `z ∈ {ux, vy}^⊥ \ span {ux, vy}` (`dim ≥ 2m - 2 ≥ 4 > 2`).
    let Uxy : Submodule K (Fin (2 * m) → K) := Submodule.span K {ux, vy}
    have hUxy_le : Module.finrank K Uxy ≤ 2 :=
      (finrank_span_le_card (R := K) _).trans (by simp [Set.toFinset_insert]; exact Finset.card_insert_le _ _)
    have hOrth_ge : 4 ≤ Module.finrank K (B.orthogonal Uxy) := by
      have hEq : Module.finrank K (B.orthogonal Uxy) = 2 * m - Module.finrank K Uxy := by
        rw [LinearMap.BilinForm.finrank_orthogonal hB_nd, Module.finrank_fin_fun K]
      rw [hEq]; omega
    have hnot : ¬ B.orthogonal Uxy ≤ Uxy := fun hle => by
      have := Submodule.finrank_mono hle; omega
    obtain ⟨w, hwO, hwNot⟩ := IsConcreteLE.not_le_iff_exists.1 hnot
    have hw0 : w ≠ 0 := fun h0 => hwNot (h0 ▸ Submodule.zero_mem _)
    have hBxw : B ux w = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hwO) ux (Submodule.subset_span (by simp))
    have hByw : B vy w = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hwO) vy (Submodule.subset_span (by simp))
    let z : Fin M := φ.symm (Projectivization.mk K w hw0)
    have hφz : φ z = Projectivization.mk K w hw0 := φ.apply_symm_apply _
    have hind_xw : ∀ a b : K, a • ux + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      by_cases hb : b = 0
      · subst hb; rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.1 hab).resolve_right (φ x).rep_ne_zero, rfl⟩
      · exfalso; apply hwNot
        have h1 : w = (b⁻¹ * a) • ux := by
          have := congrArg (a • ux + ·) hab
          rw [add_zero, ← add_assoc] at this
          have hz : a • ux + a • ux = 0 := by ext i; exact CharTwo.add_self_eq_zero _
          rw [hz, zero_add] at this
          rw [mul_smul, ← this, inv_smul_smul₀ hb]
        rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hind_yw : ∀ a b : K, a • vy + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab => by
      by_cases hb : b = 0
      · subst hb; rw [zero_smul, add_zero] at hab
        exact ⟨(smul_eq_zero.1 hab).resolve_right (φ y).rep_ne_zero, rfl⟩
      · exfalso; apply hwNot
        have h1 : w = (b⁻¹ * a) • vy := by
          have := congrArg (a • vy + ·) hab
          rw [add_zero, ← add_assoc] at this
          have hz : a • vy + a • vy = 0 := by ext i; exact CharTwo.add_self_eq_zero _
          rw [hz, zero_add] at this
          rw [mul_smul, ← this, inv_smul_smul₀ hb]
        rw [h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hadj1 := hsp_pair x z ux w (φ x).rep_ne_zero hw0 (Projectivization.mk_rep _).symm hφz
      hind_xw (by simp [hBxw, hB0])
    have hadj2 := hsp_pair y z vy w (φ y).rep_ne_zero hw0 (Projectivization.mk_rep _).symm hφz
      hind_yw (by simp [hByw, hB0])
    exact hadj1.reachable.trans hadj2.symm.reachable
  · -- Non-orthogonal orbital: if `B ux vy ≠ 0` 1 step; else `w = a + b` with `B ux a = 1, B vy a = 0, B ux b = 0, B vy b = 1`.
    by_cases hBxy : B ux vy = 0
    · have hex_a : ∃ a : V, B vy a = 0 ∧ B ux a = 1 := by
        have hnot : ux ∉ B.orthogonal (B.orthogonal (Submodule.span K ({vy} : Set V))) := by
          rw [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl, Submodule.mem_span_singleton]
          rintro ⟨c, hc⟩
          have h0 : (1 : K) • ux + c • vy = 0 := by
            rw [hc, one_smul]; ext i; exact CharTwo.add_self_eq_zero _
          exact one_ne_zero (hind_xy 1 c h0).1
        rw [LinearMap.BilinForm.mem_orthogonal_iff] at hnot; push Not at hnot
        obtain ⟨a₀, ha₀O, hBau⟩ := hnot
        have hBva₀ : B vy a₀ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 ha₀O) vy (Submodule.subset_span rfl)
        have hBua₀ : B ux a₀ ≠ 0 := by rwa [hswap]
        exact ⟨(B ux a₀)⁻¹ • a₀, by rw [LinearMap.BilinForm.smul_right, hBva₀, mul_zero],
          by rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hBua₀]⟩
      have hex_b : ∃ b : V, B ux b = 0 ∧ B vy b = 1 := by
        have hnot : vy ∉ B.orthogonal (B.orthogonal (Submodule.span K ({ux} : Set V))) := by
          rw [LinearMap.BilinForm.orthogonal_orthogonal hB_nd hB_alt.isRefl, Submodule.mem_span_singleton]
          rintro ⟨c, hc⟩
          have h0 : c • ux + (1 : K) • vy = 0 := by
            rw [hc, one_smul]; ext i; exact CharTwo.add_self_eq_zero _
          exact one_ne_zero (hind_xy c 1 h0).2
        rw [LinearMap.BilinForm.mem_orthogonal_iff] at hnot; push Not at hnot
        obtain ⟨b₀, hb₀O, hBbv⟩ := hnot
        have hBub₀ : B ux b₀ = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.1 hb₀O) ux (Submodule.subset_span rfl)
        have hBvb₀ : B vy b₀ ≠ 0 := by rwa [hswap]
        exact ⟨(B vy b₀)⁻¹ • b₀, by rw [LinearMap.BilinForm.smul_right, hBub₀, mul_zero],
          by rw [LinearMap.BilinForm.smul_right, inv_mul_cancel₀ hBvb₀]⟩
      obtain ⟨a, hBva, hBua⟩ := hex_a
      obtain ⟨b, hBub, hBvb⟩ := hex_b
      let w : V := a + b
      have hBxw : B ux w = 1 := by dsimp [w]; rw [map_add, hBua, hBub, add_zero]
      have hByw : B vy w = 1 := by dsimp [w]; rw [map_add, hBva, hBvb, zero_add]
      have hw0 : w ≠ 0 := fun h0 => one_ne_zero (by rw [← hBxw, h0, map_zero])
      let z : Fin M := φ.symm (Projectivization.mk K w hw0)
      have hφz : φ z = Projectivization.mk K w hw0 := φ.apply_symm_apply _
      have hind_xw : ∀ c d : K, c • ux + d • w = 0 → c = 0 ∧ d = 0 := fun c d hcd => by
        have h1 := congrArg (B ux) hcd
        rw [map_zero, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
          hB_alt ux, hBxw, mul_zero, zero_add, mul_one] at h1
        subst h1; rw [zero_smul, add_zero] at hcd
        exact ⟨(smul_eq_zero.1 hcd).resolve_right (φ x).rep_ne_zero, rfl⟩
      have hind_yw : ∀ c d : K, c • vy + d • w = 0 → c = 0 ∧ d = 0 := fun c d hcd => by
        have h1 := congrArg (B vy) hcd
        rw [map_zero, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
          hB_alt vy, hByw, mul_zero, zero_add, mul_one] at h1
        subst h1; rw [zero_smul, add_zero] at hcd
        exact ⟨(smul_eq_zero.1 hcd).resolve_right (φ y).rep_ne_zero, rfl⟩
      have hadj1 := hsp_pair x z ux w (φ x).rep_ne_zero hw0 (Projectivization.mk_rep _).symm hφz
        hind_xw (by simp [hBxw, hB0])
      have hadj2 := hsp_pair y z vy w (φ y).rep_ne_zero hw0 (Projectivization.mk_rep _).symm hφz
        hind_yw (by simp [hByw, hB0])
      exact hadj1.reachable.trans hadj2.symm.reachable
    · exact (hsp_pair x y ux vy (φ x).rep_ne_zero (φ y).rep_ne_zero
        (Projectivization.mk_rep _).symm (Projectivization.mk_rep _).symm
        hind_xy (by simp [hBxy, hB0])).reachable


end GaloisGroups.E2E.Primitive
