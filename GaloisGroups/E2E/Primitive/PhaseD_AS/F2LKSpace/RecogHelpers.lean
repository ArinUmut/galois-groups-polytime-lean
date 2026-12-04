import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.KSubCert
import GaloisGroups.E2E.CameronGalois.Irreducible

/-!
# Family `F2.L`: Helper Lemmas for Grassmann Recognition (`RecogHelpers`)

Contains projective separation, `kSubActHom_injective`, `psl_twoTrans_PG`,
`isPreprimitive_PG_of_PSL_le`, `higman_preprimitive_iff`, `exists_grassAdj_pair`,
and generator-list length bounds for `Geometry.transvList` / `Geometry.gensA`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization Pointwise

noncomputable section F2LRecogHelpers

/-- Given two distinct projective points `p ≠ q` in `ℙ K (Fin d → K)` and `1 ≤ k < d`, there exists
a `k`-subspace containing `p.rep` and not containing `q.rep`. -/
theorem exists_kSubspace_mem_notMem {K : Type*} [Field K] {d k : ℕ}
    (hk1 : 1 ≤ k) (hkd : k < d) {p q : ℙ K (Fin d → K)} (hpq : p ≠ q) :
    ∃ W : KSubspace K d k, p.rep ∈ W.1 ∧ q.rep ∉ W.1 := by
  classical
  have hli2 : LinearIndependent K ![p.rep, q.rep] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • p.rep + c 1 • q.rep = 0 := by simpa [Fin.sum_univ_two] using hc
    have h0 : c 0 = 0 := by
      by_contra hc0
      have hc1 : c 1 ≠ 0 := fun h1 => by
        rw [h1, zero_smul, add_zero] at hc'
        exact p.rep_ne_zero ((smul_eq_zero.1 hc').resolve_left hc0)
      apply hpq
      rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (-(c 0)⁻¹ * c 1) (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hc0)) hc1), ?_⟩
      change (-(c 0)⁻¹ * c 1) • q.rep = p.rep
      have h1 : c 0 • p.rep = -(c 1 • q.rep) := eq_neg_of_add_eq_zero_left hc'
      have h2 := congrArg ((c 0)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
      simpa [neg_mul] using h2.symm
    have h1 : c 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hc'
      exact (smul_eq_zero.1 hc').resolve_right q.rep_ne_zero
    intro i; fin_cases i <;> assumption
  let U2 := Submodule.span K (Set.range ![p.rep, q.rep])
  obtain ⟨U2c, hcompl2⟩ := Submodule.exists_isCompl U2
  have hdimU2 : Module.finrank K U2 = 2 := by rw [finrank_span_eq_card hli2, Fintype.card_fin]
  have hdimC : Module.finrank K U2c = d - 2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl2
    rw [Module.finrank_fin_fun, hdimU2] at h1; omega
  let H : Submodule K (Fin d → K) := Submodule.span K {p.rep} ⊔ U2c
  have hpH : p.rep ∈ H := Submodule.mem_sup_left (Submodule.subset_span rfl)
  have hqH : q.rep ∉ H := by
    intro hq
    obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.1 hq
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    have hwU2 : w ∈ U2 := by
      have hqU : q.rep ∈ U2 := Submodule.subset_span ⟨1, rfl⟩
      have hpU : p.rep ∈ U2 := Submodule.subset_span ⟨0, rfl⟩
      have hw_eq : w = q.rep - c • p.rep := by rw [← hsum]; abel
      rw [hw_eq]
      exact U2.sub_mem hqU (U2.smul_mem c hpU)
    have hw0 : w = 0 := (Submodule.mem_bot K).1 (hcompl2.inf_eq_bot ▸ ⟨hwU2, hw⟩)
    rw [hw0, add_zero] at hsum
    have hzero := Fintype.linearIndependent_iff.1 hli2 ![c, -1] (by
      simp [Fin.sum_univ_two, hsum])
    exact one_ne_zero (neg_eq_zero.1 (hzero 1))
  have hH_dim : Module.finrank K H = d - 1 := by
    have hinf : Submodule.span K {p.rep} ⊓ U2c = ⊥ := by
      rw [eq_bot_iff]
      refine (inf_le_inf_right U2c ?_).trans hcompl2.inf_eq_bot.le
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨0, rfl⟩
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {p.rep}) U2c
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton p.rep_ne_zero, hdimC] at hmod
    change Module.finrank K ↥H = 1 + (d - 2) at hmod
    omega
  -- Inside `H` (dim `d - 1 ≥ k`), extend `K ∙ p.rep` (dim 1) to a `k`-subspace `W ≤ H`.
  have hext : ∀ m : ℕ, 1 + m ≤ d - 1 →
      ∃ W : Submodule K (Fin d → K), Submodule.span K {p.rep} ≤ W ∧ W ≤ H ∧ Module.finrank K W = 1 + m := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Submodule.span K {p.rep}, le_rfl, (Submodule.span_singleton_le_iff_mem _ _).2 hpH,
        finrank_span_singleton p.rep_ne_zero⟩
    | succ m ih =>
      intro hle
      obtain ⟨U, hpU, hUH, hU_dim⟩ := ih (by omega)
      have hnot_le : ¬ (H ≤ U) := fun hHU => by
        have := Submodule.finrank_mono hHU
        omega
      obtain ⟨w, hwH, hwU⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_le
      have hw0 : w ≠ 0 := fun h0 => hwU (h0 ▸ U.zero_mem)
      have hinf : U ⊓ Submodule.span K {w} = ⊥ := by
        rw [eq_bot_iff]; rintro x ⟨hxU, hxW⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxW
        by_cases hc : c = 0
        · rw [hc, zero_smul]; exact Submodule.zero_mem _
        · exfalso; apply hwU
          have := U.smul_mem c⁻¹ hxU
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      have hdim : Module.finrank K ↥(U ⊔ Submodule.span K {w}) = 1 + (m + 1) := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span K {w})
        rw [hinf, finrank_bot, add_zero, hU_dim, finrank_span_singleton hw0] at hmod
        omega
      exact ⟨U ⊔ Submodule.span K {w}, hpU.trans le_sup_left,
        sup_le hUH ((Submodule.span_singleton_le_iff_mem _ _).2 hwH), hdim⟩
  obtain ⟨W, hpW, hWH, hW_dim⟩ := hext (k - 1) (by omega)
  exact ⟨⟨W, by rw [hW_dim]; omega⟩, hpW (Submodule.subset_span rfl), fun h => hqH (hWH h)⟩

/-- For `1 ≤ k < d`, the action homomorphism `kSubActHom K d k : PΓL_d(K) →* Perm (KSubspace K d k)`
is injective. -/
theorem kSubActHom_injective {K : Type*} [Field K] {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    Function.Injective (kSubActHom K d k) := by
  intro π₁ π₂ h
  apply Subtype.ext; apply Equiv.ext; intro p
  by_contra hne
  obtain ⟨W, hpW, hnotW⟩ := exists_kSubspace_mem_notMem hk1 hkd (p := π₁.1 p) (q := π₂.1 p) hne
  have h1 : (π₁.1 p).rep ∈ (kSubActHom K d k π₁ (kSubActHom K d k π₁⁻¹ W)).1 := by
    rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; exact hpW
  have h2 : p.rep ∈ (kSubActHom K d k π₁⁻¹ W).1 := by
    rw [mem_kSubActHom_pt_iff (by omega)] at h1
    simpa using h1
  have h3 : (π₂.1 p).rep ∈ (kSubActHom K d k π₂ (kSubActHom K d k π₁⁻¹ W)).1 := by
    rw [mem_kSubActHom_pt_iff (by omega)]
    simpa using h2
  rw [← h, ← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h3
  exact hnotW h3

/-- For `d ≥ 3`, `PSL_d(K)` acts 2-transitively on `ℙ K (Fin d → K)`. -/
theorem psl_twoTrans_PG {K : Type*} [Field K] {d : ℕ} (hd : 3 ≤ d)
    {p₁ p₂ q₁ q₂ : ℙ K (Fin d → K)} (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂) :
    ∃ π ∈ PSL K (Fin d → K), π p₁ = q₁ ∧ π p₂ = q₂ := by
  classical
  have _ : Nontrivial (Fin d → K) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hmk_basis : ∀ {a b : ℙ K (Fin d → K)}, a ≠ b →
      ∃ ba : Module.Basis (Fin d) K (Fin d → K),
        ba ⟨0, by omega⟩ = a.rep ∧ ba ⟨1, by omega⟩ = b.rep := by
    intro a b hab
    have hli2 : LinearIndependent K ![a.rep, b.rep] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' : c 0 • a.rep + c 1 • b.rep = 0 := by simpa [Fin.sum_univ_two] using hc
      have h0 : c 0 = 0 := by
        by_contra hc0
        have hc1 : c 1 ≠ 0 := fun h1 => by
          rw [h1, zero_smul, add_zero] at hc'
          exact a.rep_ne_zero ((smul_eq_zero.1 hc').resolve_left hc0)
        apply hab
        rw [← Projectivization.mk_rep a, ← Projectivization.mk_rep b, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (-(c 0)⁻¹ * c 1) (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hc0)) hc1), ?_⟩
        change (-(c 0)⁻¹ * c 1) • b.rep = a.rep
        have h1 : c 0 • a.rep = -(c 1 • b.rep) := eq_neg_of_add_eq_zero_left hc'
        have h2 := congrArg ((c 0)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
        simpa [neg_mul] using h2.symm
      have h1 : c 1 = 0 := by
        rw [h0, zero_smul, zero_add] at hc'
        exact (smul_eq_zero.1 hc').resolve_right b.rep_ne_zero
      intro i; fin_cases i <;> assumption
    let U2 := Submodule.span K (Set.range ![a.rep, b.rep])
    obtain ⟨U2c, hcompl⟩ := Submodule.exists_isCompl U2
    have hdimU2 : Module.finrank K U2 = 2 := by rw [finrank_span_eq_card hli2, Fintype.card_fin]
    have hdimC : Module.finrank K U2c = d - 2 := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
      rw [Module.finrank_fin_fun, hdimU2] at h1; omega
    let bC := Module.finBasisOfFinrankEq K U2c hdimC
    let v : Fin d → Fin d → K := fun i =>
      if h : i.1 < 2 then (![a.rep, b.rep] : Fin 2 → Fin d → K) ⟨i.1, h⟩
      else (bC ⟨i.1 - 2, by omega⟩).1
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsplit : (∑ i : Fin 2, c ⟨i.1, by omega⟩ • ![a.rep, b.rep] i) +
          (∑ j : Fin (d - 2), c ⟨j.1 + 2, by omega⟩ • (bC j).1) = 0 := by
        rw [← hc]
        have hpart : (Finset.univ : Finset (Fin d)) =
            (Finset.univ.filter fun i : Fin d => i.1 < 2) ∪
            (Finset.univ.filter fun i : Fin d => ¬ (i.1 < 2)) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_of_true trivial (Classical.em _)
        rw [hpart, Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
        congr 1
        · refine (Finset.sum_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.filter fun i : Fin d => i.1 < 2) =>
            (⟨i.1, (Finset.mem_filter.1 hi).2⟩ : Fin 2)) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin 2 => x.1) h))
            (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
            (fun i hi => by
              have hlt : i.1 < 2 := (Finset.mem_filter.1 hi).2
              dsimp only [v]; rw [dite_eq_left hlt])).symm
        · refine (Finset.sum_bij (fun (i : Fin d) (hi : i ∈ Finset.univ.filter fun i : Fin d => ¬ (i.1 < 2)) =>
            (⟨i.1 - 2, by have := (Finset.mem_filter.1 hi).2; have := i.2; omega⟩ : Fin (d - 2)))
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ h1 i₂ h2 h => by
              have hi1 := (Finset.mem_filter.1 h1).2
              have hi2 := (Finset.mem_filter.1 h2).2
              have hv : i₁.1 - 2 = i₂.1 - 2 := congrArg (fun x : Fin (d - 2) => x.1) h
              exact Fin.ext (by omega))
            (fun j _ => ⟨⟨j.1 + 2, by have := j.2; omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩,
              Fin.ext (by dsimp only; omega)⟩)
            (fun i hi => by
              have hge : ¬ (i.1 < 2) := (Finset.mem_filter.1 hi).2
              have heq : (⟨i.1 - 2 + 2, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
              dsimp only [v]; rw [dite_eq_right hge, heq])).symm
      have hu : (∑ i : Fin 2, c ⟨i.1, by omega⟩ • ![a.rep, b.rep] i) ∈ U2 :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hw : (∑ j : Fin (d - 2), c ⟨j.1 + 2, by omega⟩ • (bC j).1) ∈ U2c :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bC j).2
      have hneg : (∑ i : Fin 2, c ⟨i.1, by omega⟩ • ![a.rep, b.rep] i) =
          -(∑ j : Fin (d - 2), c ⟨j.1 + 2, by omega⟩ • (bC j).1) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hbot : (∑ i : Fin 2, c ⟨i.1, by omega⟩ • ![a.rep, b.rep] i) = 0 := by
        have hmem : (∑ i : Fin 2, c ⟨i.1, by omega⟩ • ![a.rep, b.rep] i) ∈ U2 ⊓ U2c :=
          ⟨hu, hneg ▸ U2c.neg_mem hw⟩
        rw [hcompl.inf_eq_bot] at hmem; exact (Submodule.mem_bot K).1 hmem
      have hbot2 : (∑ j : Fin (d - 2), c ⟨j.1 + 2, by omega⟩ • (bC j).1) = 0 := by
        rw [hbot, zero_add] at hsplit; exact hsplit
      have hc01 : ∀ i : Fin 2, c ⟨i.1, by omega⟩ = 0 :=
        Fintype.linearIndependent_iff.1 hli2 _ hbot
      have hc2 : ∀ j : Fin (d - 2), c ⟨j.1 + 2, by omega⟩ = 0 := by
        have hsumC : (∑ j : Fin (d - 2), c ⟨j.1 + 2, by omega⟩ • bC j : U2c) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
          simpa only [SetLike.val_smul] using hbot2
        exact Fintype.linearIndependent_iff.1 bC.linearIndependent _ hsumC
      intro i
      by_cases hi : i.1 < 2
      · simpa using hc01 ⟨i.1, hi⟩
      · have heq : (⟨i.1 - 2 + 2, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
        simpa [heq] using hc2 ⟨i.1 - 2, by omega⟩
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    let ba : Module.Basis (Fin d) K (Fin d → K) :=
      basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    refine ⟨ba, ?_, ?_⟩
    · rw [coe_basisOfLinearIndependentOfCardEqFinrank]; simp [v]
    · rw [coe_basisOfLinearIndependentOfCardEqFinrank]; simp [v]
  obtain ⟨bp, hbp0, hbp1⟩ := hmk_basis hp
  obtain ⟨bq, hbq0, hbq1⟩ := hmk_basis hq
  let L0 : (Fin d → K) ≃ₗ[K] (Fin d → K) := bp.equiv bq (Equiv.refl (Fin d))
  let det0 : Kˣ := LinearEquiv.det L0
  let scale : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
    bq.equiv (bq.unitsSMul fun i => if i = ⟨2, by omega⟩ then det0⁻¹ else 1) (Equiv.refl (Fin d))
  let L : (Fin d → K) ≃ₗ[K] (Fin d → K) := L0.trans scale
  have hL_det : LinearEquiv.det L = 1 := by
    rw [LinearEquiv.det_trans]
    have hsc_det : LinearEquiv.det scale = det0⁻¹ := by
      apply Units.ext
      rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix bq]
      have hmat : LinearMap.toMatrix bq bq scale.toLinearMap =
          Matrix.diagonal (fun i : Fin d => ((if i = ⟨2, by omega⟩ then det0⁻¹ else 1 : Kˣ) : K)) := by
        ext i j
        rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
        have hscj : scale (bq j) = ((if j = ⟨2, by omega⟩ then det0⁻¹ else 1 : Kˣ) : K) • bq j := by
          by_cases hj : j = ⟨2, by omega⟩ <;>
            simp [scale, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, hj, Units.smul_def]
        change (bq.repr (scale (bq j))) i = _
        rw [hscj, map_smul, Finsupp.smul_apply, smul_eq_mul, bq.repr_self, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [hmat, Matrix.det_diagonal, Finset.prod_eq_single (⟨2, by omega⟩ : Fin d)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsc_det, inv_mul_cancel]
  have hL_mem : linearToPerm K (Fin d → K) L ∈ SLV K (Fin d → K) := ⟨L, hL_det, rfl⟩
  let g : GammaL K (Fin d → K) := ⟨linearToPerm K (Fin d → K) L, GLV_le_GammaL K _ (SLV_le_GLV K _ hL_mem)⟩
  refine ⟨projHom K (Fin d → K) g, ?_, ?_, ?_⟩
  · rw [PSL_eq_map]; exact ⟨g, hL_mem, rfl⟩
  · rw [← Projectivization.mk_rep p₁, ← Projectivization.mk_rep q₁]
    change GaloisGroups.E2E.projPerm g (Projectivization.mk K p₁.rep p₁.rep_ne_zero) = _
    have hLp1 : L p₁.rep = q₁.rep := by
      change scale (L0 p₁.rep) = q₁.rep
      rw [← hbp0]
      have h0 : L0 (bp ⟨0, by omega⟩) = bq ⟨0, by omega⟩ := by simp [L0]
      rw [h0]
      have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      have hs0 : scale (bq ⟨0, by omega⟩) = bq ⟨0, by omega⟩ := by
        simp [scale, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, hne]
      rw [hs0, hbq0]
    rw [GaloisGroups.E2E.projPerm_mk g p₁.rep p₁.rep_ne_zero (by change L p₁.rep ≠ 0; rw [hLp1]; exact q₁.rep_ne_zero)]
    exact mk_congr _ _ hLp1
  · rw [← Projectivization.mk_rep p₂, ← Projectivization.mk_rep q₂]
    change GaloisGroups.E2E.projPerm g (Projectivization.mk K p₂.rep p₂.rep_ne_zero) = _
    have hLp2 : L p₂.rep = q₂.rep := by
      change scale (L0 p₂.rep) = q₂.rep
      rw [← hbp1]
      have h1 : L0 (bp ⟨1, by omega⟩) = bq ⟨1, by omega⟩ := by simp [L0]
      rw [h1]
      have hne : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      have hs1 : scale (bq ⟨1, by omega⟩) = bq ⟨1, by omega⟩ := by
        simp [scale, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, hne]
      rw [hs1, hbq1]
    rw [GaloisGroups.E2E.projPerm_mk g p₂.rep p₂.rep_ne_zero (by change L p₂.rep ≠ 0; rw [hLp2]; exact q₂.rep_ne_zero)]
    exact mk_congr _ _ hLp2

/-- Every subgroup `H` containing `PSL_d(K)` (`d ≥ 3`) acts preprimitively on `ℙ K (Fin d → K)`. -/
theorem isPreprimitive_PG_of_PSL_le {K : Type*} [Field K] {d : ℕ} (hd : 3 ≤ d)
    {H : Subgroup (Perm (ℙ K (Fin d → K)))} (hPSL : PSL K (Fin d → K) ≤ H) :
    IsPreprimitive H (ℙ K (Fin d → K)) := by
  have htr : IsPretransitive H (ℙ K (Fin d → K)) := by
    refine ⟨fun p q => ?_⟩
    by_cases hpq : p = q
    · exact ⟨1, by simp [hpq]⟩
    · obtain ⟨π, hπ, h1, _⟩ := psl_twoTrans_PG hd hpq (Ne.symm hpq)
      exact ⟨⟨π, hPSL hπ⟩, h1⟩
  refine ⟨fun {B} hB => ?_⟩
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · right
    rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := hsub
    rw [Set.eq_univ_iff_forall]
    intro q
    by_cases hq1 : p₁ = q
    · exact hq1 ▸ hp₁
    · obtain ⟨π, hπ, h1, h2⟩ := psl_twoTrans_PG hd hne hq1
      have hmeet : ((⟨π, hPSL hπ⟩ : H) • B ∩ B).Nonempty :=
        ⟨p₁, ⟨p₁, hp₁, h1⟩, hp₁⟩
      have heq := (MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB) hmeet
      rw [← heq]
      exact ⟨p₂, hp₂, h2⟩

/-- **Higman's preprimitivity criterion** via `symOrbitalGraphsP` and `graphComponents`:
for an irreducible `GoodInput h b ℓ` (`deg h ≥ 2`), `GalLab h ℓ` is preprimitive on `Fin h.natDegree`
iff every symmetrized orbital graph `Γ ∈ (symOrbitalGraphsP h b).run O` has `(graphComponents Γ).length = 1`. -/
theorem higman_preprimitive_iff {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h b ℓ)
    (_h2 : 2 ≤ h.natDegree) :
    IsPreprimitive (GalLab h ℓ) (Fin h.natDegree) ↔
      ∀ Γ ∈ (symOrbitalGraphsP h b).run O, (graphComponents Γ).length = 1 := by
  have hspec := symOrbitalGraphsP_spec hO hg
  have htrans : IsPretransitive (GalLab h ℓ) (Fin h.natDegree) :=
    galPermGroup_isPretransitive_int hg.1.isPrimitive hg.2.1 ℓ
  constructor
  · intro hprim Γ hΓ
    obtain ⟨hN, _, _, hinv, x₀, hadj⟩ := hspec.1 Γ hΓ
    have hne : x₀ 0 ≠ x₀ 1 := fun heq => by have := x₀.injective heq; exact absurd this (by decide)
    let u₀ : Fin Γ.N := finCongr hN.symm (x₀ 0)
    let u₁ : Fin Γ.N := finCongr hN.symm (x₀ 1)
    obtain ⟨C, hC_mem, hu0C⟩ := graphComponents_cover Γ u₀
    have hadj01 : Γ.toGraph.Adj u₀ u₁ := (hadj (x₀ 0) (x₀ 1)).2 (Or.inl ⟨1, (GalLab h ℓ).one_mem, rfl, rfl⟩)
    have hu1C : u₁ ∈ C := by
      obtain ⟨C', hC', h0', h1'⟩ := (graphComponents_same_iff Γ u₀ u₁).2 hadj01.reachable
      rwa [graphComponents_disjoint Γ C hC_mem C' hC' u₀ hu0C h0']
    let B : Set (Fin h.natDegree) := { i | finCongr hN.symm i ∈ C }
    have hB_block : MulAction.IsBlock (GalLab h ℓ) B := by
      rw [MulAction.isBlock_iff_smul_eq_of_nonempty]
      rintro ⟨π, hπ⟩ ⟨y, ⟨z, hzB, rfl⟩, hyB⟩
      have hinvG : ∀ g ∈ (GalLab h ℓ).map (permCongrHom (finCongr hN.symm)).toMonoidHom,
          ∀ u v : Fin Γ.N, Γ.toGraph.Adj (g u) (g v) ↔ Γ.toGraph.Adj u v := by
        rintro _ ⟨g, hgG, rfl⟩ u v
        have hu : u = finCongr hN.symm (finCongr hN u) := by simp
        have hv : v = finCongr hN.symm (finCongr hN v) := by simp
        rw [hu, hv]
        simpa [permCongrHom] using hinv g hgG (finCongr hN u) (finCongr hN v)
      have hπ_img : permCongr (finCongr hN.symm) π ∈ (GalLab h ℓ).map (permCongrHom (finCongr hN.symm)).toMonoidHom :=
        ⟨π, hπ, rfl⟩
      obtain ⟨C', hC'_mem, hC'_iff⟩ := graphComponents_invariant hinvG _ hπ_img C hC_mem
      have hinv_act : ∀ x : Fin h.natDegree,
          (permCongr (finCongr hN.symm) π)⁻¹ (finCongr hN.symm (π x)) = finCongr hN.symm x := fun x => by
        rw [Perm.inv_eq_iff_eq]; simp [permCongr]
      have hinv_act' : ∀ x : Fin h.natDegree,
          (permCongr (finCongr hN.symm) π)⁻¹ (finCongr hN.symm x) = finCongr hN.symm (π⁻¹ x) := fun x => by
        rw [Perm.inv_eq_iff_eq]; simp [permCongr]
      have hyC' : finCongr hN.symm (π z) ∈ C' := (hC'_iff _).2 (by rw [hinv_act]; exact hzB)
      have hCC' : C' = C := graphComponents_disjoint Γ C' hC'_mem C hC_mem _ hyC' hyB
      subst hCC'
      ext w
      constructor
      · rintro ⟨v, hvB, rfl⟩
        refine (hC'_iff _).2 ?_
        change ((finCongr hN.symm).permCongr π)⁻¹ (finCongr hN.symm (π v)) ∈ C'
        rw [hinv_act]; exact hvB
      · intro hwB
        refine ⟨π⁻¹ w, ?_, by simp⟩
        have h1 := (hC'_iff (finCongr hN.symm w)).1 hwB
        rwa [hinv_act'] at h1
    have hB_univ : B = Set.univ := by
      rcases hprim.isTrivialBlock_of_isBlock hB_block with hsub | huniv
      · exact absurd (hsub hu0C hu1C) hne
      · exact huniv
    have hreach_all : ∀ a b : Fin Γ.N, Γ.toGraph.Reachable a b := fun a b => by
      have ha : a ∈ C := by
        have : finCongr hN a ∈ B := hB_univ ▸ Set.mem_univ _
        simpa [B] using this
      have hb : b ∈ C := by
        have : finCongr hN b ∈ B := hB_univ ▸ Set.mem_univ _
        simpa [B] using this
      exact (graphComponents_same_iff Γ a b).1 ⟨C, hC_mem, ha, hb⟩
    rw [graphComponents_eq, List.length_map]
    have hnd : (compReps Γ).Nodup := (List.nodup_finRange Γ.N).filter _
    have hne_reps : compReps Γ ≠ [] := by
      rw [graphComponents_eq] at hC_mem
      obtain ⟨r, hr, _⟩ := List.mem_map.1 hC_mem
      intro hnil; rw [hnil] at hr; cases hr
    cases hr : compReps Γ with
    | nil => exact absurd hr hne_reps
    | cons r0 rs =>
      cases rs with
      | nil => rfl
      | cons r1 rs' =>
        exfalso
        have hr0 : r0 ∈ compReps Γ := by rw [hr]; exact List.mem_cons_self
        have hr1 : r1 ∈ compReps Γ := by rw [hr]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hle1 : r0.1 ≤ r1.1 := (mem_compReps_iff Γ r0).1 hr0 r1 (hreach_all r0 r1)
        have hle2 : r1.1 ≤ r0.1 := (mem_compReps_iff Γ r1).1 hr1 r0 (hreach_all r1 r0)
        have heq : r0 = r1 := Fin.ext (by omega)
        rw [hr, List.nodup_cons] at hnd
        exact hnd.1 (heq ▸ List.mem_cons_self)
  · intro hall
    refine ⟨fun {B} hB => ?_⟩
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · right
      rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := hsub
      let x₀ : Fin 2 ↪ Fin h.natDegree :=
        ⟨![a₀, a₁], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
      obtain ⟨Γ, hΓ_mem, hN, _, _, hadj⟩ := hspec.2 x₀
      have hlen1 : (graphComponents Γ).length = 1 := hall Γ hΓ_mem
      have hreach_all : ∀ v : Fin h.natDegree,
          Γ.toGraph.Reachable (finCongr hN.symm a₀) (finCongr hN.symm v) := fun v => by
        obtain ⟨C1, hC1, h1⟩ := graphComponents_cover Γ (finCongr hN.symm a₀)
        obtain ⟨C2, hC2, h2⟩ := graphComponents_cover Γ (finCongr hN.symm v)
        rcases List.length_eq_one_iff.1 hlen1 with ⟨C0, hC0⟩
        rw [hC0, List.mem_singleton] at hC1 hC2
        subst hC1; subst hC2
        exact (graphComponents_same_iff Γ _ _).1 ⟨C2, by rw [hC0]; simp, h1, h2⟩
      have hstep_B : ∀ u v : Fin h.natDegree, u ∈ B →
          Γ.toGraph.Adj (finCongr hN.symm u) (finCongr hN.symm v) → v ∈ B := by
        intro u v hu huv
        have hstep := (hadj u v).1 huv
        rcases hstep with ⟨π, hπ, rfl, rfl⟩ | ⟨π, hπ, rfl, rfl⟩
        · have hmeet : ((⟨π, hπ⟩ : GalLab h ℓ) • B ∩ B).Nonempty := ⟨π (x₀ 0), ⟨a₀, ha₀, rfl⟩, hu⟩
          rw [← (MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB) hmeet]
          exact ⟨a₁, ha₁, rfl⟩
        · have hmeet : ((⟨π, hπ⟩ : GalLab h ℓ) • B ∩ B).Nonempty := ⟨π (x₀ 1), ⟨a₁, ha₁, rfl⟩, hu⟩
          rw [← (MulAction.isBlock_iff_smul_eq_of_nonempty.1 hB) hmeet]
          exact ⟨a₀, ha₀, rfl⟩
      rw [Set.eq_univ_iff_forall]
      intro v
      obtain ⟨w⟩ := hreach_all v
      have hwalk : ∀ {x y : Fin Γ.N}, Γ.toGraph.Walk x y → finCongr hN x ∈ B → finCongr hN y ∈ B := by
        intro x y wk
        induction wk with
        | nil => intro hx; exact hx
        | cons hadj_xy _ ih =>
          intro hx
          apply ih
          refine hstep_B _ _ hx ?_
          simpa using hadj_xy
      simpa using hwalk w (by simpa using ha₀)

theorem onLine_diag_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (a z : ℙ K V) : OnLine a a z ↔ z = a :=
  onLine_self_iff

theorem onLine_all_of_isLineIso {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {π : Perm (ℙ K V)} (h : IsLineIso OnLine OnLine π) :
    ∀ a b c : ℙ K V, OnLine a b c ↔ OnLine (π a) (π b) (π c) := by
  intro a b c
  by_cases hab : a = b
  · subst hab; rw [onLine_diag_iff, onLine_diag_iff, π.injective.eq_iff]
  · exact h a b c hab

/-- Existence of two Grassmann-adjacent `k`-subspaces in `Fin d → K` whenever `1 ≤ k < d`. -/
theorem exists_grassAdj_pair {K : Type*} [Field K] {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    ∃ W₀ W₁ : KSubspace K d k, grassAdj W₀ W₁ := by
  classical
  let e : Fin d → Fin d → K := Pi.basisFun K (Fin d)
  have hli_e : LinearIndependent K e := (Pi.basisFun K (Fin d)).linearIndependent
  have he_apply : ∀ (j i : Fin d), e j i = if i = j then 1 else 0 := fun j i => by
    simp [e, Pi.basisFun_apply, Pi.single_apply]
  let I₀ : Finset (Fin d) := Finset.univ.filter fun i : Fin d => i.1 < k
  let I₁ : Finset (Fin d) := Finset.univ.filter fun i : Fin d => i.1 < k - 1 ∨ i.1 = k
  have hcard₀ : I₀.card = k := by
    let f : Fin k ↪ Fin d :=
      ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (congrArg (fun x : Fin d => x.1) h)⟩
    have hEq : I₀ = Finset.univ.map f := by
      ext i; simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard₁ : I₁.card = k := by
    let f : Fin k ↪ Fin d :=
      ⟨fun j => if h : j.1 < k - 1 then ⟨j.1, by omega⟩ else ⟨k, by omega⟩,
       fun a b h => by
         dsimp only at h
         split_ifs at h with ha hb hb
         · exact Fin.ext (congrArg (fun x : Fin d => x.1) h)
         · exfalso; have := congrArg (fun x : Fin d => x.1) h; dsimp at this; omega
         · exfalso; have := congrArg (fun x : Fin d => x.1) h; dsimp at this; omega
         · exact Fin.ext (by omega)⟩
    have hEq : I₁ = Finset.univ.map f := by
      ext i; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
      constructor
      · rintro (hi | hi)
        · refine ⟨⟨i.1, by omega⟩, ?_⟩; simp [hi]
        · refine ⟨⟨k - 1, by omega⟩, ?_⟩
          simp; exact Fin.ext hi.symm
      · rintro ⟨j, rfl⟩
        by_cases hj : j.1 < k - 1
        · left; simp [hj]
        · right; simp [hj]
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_inter : (I₀ ∩ I₁).card = k - 1 := by
    let f : Fin (k - 1) ↪ Fin d :=
      ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (congrArg (fun x : Fin d => x.1) h)⟩
    have hEq : I₀ ∩ I₁ = Finset.univ.map f := by
      ext i
      simp only [Finset.mem_inter, I₀, I₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, f]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨⟨i.1, h2⟩, Fin.ext rfl⟩
        · omega
      · rintro ⟨j, rfl⟩; exact ⟨by change j.1 < k; have := j.2; omega, Or.inl j.2⟩
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdim_span : ∀ S : Finset (Fin d), Module.finrank K (Submodule.span K (e '' (S : Set (Fin d)))) = S.card := fun S => by
    have hrg : e '' (S : Set (Fin d)) = Set.range (e ∘ (Subtype.val : S → Fin d)) := by
      ext v; simp [Function.comp]
    rw [hrg, finrank_span_eq_card (hli_e.comp Subtype.val Subtype.val_injective), Fintype.card_coe]
  let W₀ : Submodule K (Fin d → K) := Submodule.span K (e '' (I₀ : Set (Fin d)))
  let W₁ : Submodule K (Fin d → K) := Submodule.span K (e '' (I₁ : Set (Fin d)))
  have hdim₀ : Module.finrank K W₀ = k := (hdim_span I₀).trans hcard₀
  have hdim₁ : Module.finrank K W₁ = k := (hdim_span I₁).trans hcard₁
  have hinter_eq : W₀ ⊓ W₁ = Submodule.span K (e '' ((I₀ ∩ I₁ : Finset (Fin d)) : Set (Fin d))) := by
    apply le_antisymm
    · intro v ⟨hv0, hv1⟩
      have hmem_span : ∀ (S : Finset (Fin d)), v ∈ Submodule.span K (e '' (S : Set (Fin d))) ↔
          ∀ i, i ∉ S → v i = 0 := fun S => by
        constructor
        · intro hv i hi
          refine Submodule.span_induction (p := fun w _ => w i = 0) ?_ (by simp)
            (fun x y _ _ hx hy => by simp [hx, hy]) (fun c x _ hx => by simp [hx]) hv
          rintro _ ⟨j, hj, rfl⟩
          have hne : i ≠ j := fun h => hi (h ▸ hj)
          simp only [he_apply, hne, ↓reduceIte]
        · intro hzero
          have hv_eq : v = ∑ j ∈ S, v j • e j := by
            ext i
            rw [Finset.sum_apply]
            by_cases hi : i ∈ S
            · rw [Finset.sum_eq_single i]
              · simp [he_apply]
              · intro j _ hji; simp [he_apply, Ne.symm hji]
              · intro h; exact absurd hi h
            · rw [hzero i hi]
              refine (Finset.sum_eq_zero fun j hj => ?_).symm
              have hne : i ≠ j := fun h => hi (h ▸ hj)
              simp [he_apply, hne]
          rw [hv_eq]
          exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      change v ∈ Submodule.span K (e '' (I₀ : Set (Fin d))) at hv0
      change v ∈ Submodule.span K (e '' (I₁ : Set (Fin d))) at hv1
      rw [hmem_span] at hv0 hv1 ⊢
      intro i hi
      by_cases h0 : i ∈ I₀
      · exact hv1 i (fun h1 => hi (Finset.mem_inter.2 ⟨h0, h1⟩))
      · exact hv0 i h0
    · exact le_inf
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 Finset.inter_subset_left)))
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 Finset.inter_subset_right)))
  have hdim_inter : Module.finrank K ↥(W₀ ⊓ W₁) = k - 1 := by
    rw [hinter_eq, hdim_span, hcard_inter]
  refine ⟨⟨W₀, hdim₀⟩, ⟨W₁, hdim₁⟩, ?_, hdim_inter⟩
  intro heq
  have hW : W₀ = W₁ := congrArg Subtype.val heq
  have h1 : Module.finrank K ↥(W₀ ⊓ W₁) = k := by rw [← hW, inf_idem, hdim₀]
  omega

/-- Length bounds for `Geometry.transvList` and `Geometry.gensA`. -/
theorem length_transvList_and_gensA_le {M k : ℕ} [NeZero M]
    (Lb : Fin M → Fin M → Fin M → Bool) (F : Geometry.FrameC M k) :
    (Geometry.transvList Lb F).length ≤ (k + 3) * (k + 3) * M ∧
    (Geometry.gensA Lb F).length ≤ (k + 3) * (k + 3) * M + M + 1 := by
  have hbase : (Geometry.baseList Lb F).length ≤ M := by
    unfold Geometry.baseList
    exact (List.length_filter_le _ _).trans (by simp)
  have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (B : ℕ),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α β l f B hB
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hB a List.mem_cons_self
      have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      nlinarith
  have htr : (Geometry.transvList Lb F).length ≤ (k + 3) * (k + 3) * M := by
    unfold Geometry.transvList
    have h1 := hflat (List.finRange (k + 3))
      (fun i : Fin (k + 3) => (List.finRange (k + 3)).flatMap fun j : Fin (k + 3) =>
        if i = j then [] else (Geometry.baseList Lb F).map fun a => Geometry.permV Lb F (Geometry.opElem Lb F i j a))
      ((k + 3) * M) (fun i _ => by
        have h2 := hflat (List.finRange (k + 3))
          (fun j : Fin (k + 3) => if i = j then [] else (Geometry.baseList Lb F).map fun a =>
            Geometry.permV Lb F (Geometry.opElem Lb F i j a))
          M (fun j _ => by
            split_ifs
            · simp
            · rw [List.length_map]; exact hbase)
        simpa [List.length_finRange] using h2)
    simpa [List.length_finRange, Nat.mul_assoc] using h1
  have hdiag : (Geometry.diagList Lb F).length ≤ M := by
    unfold Geometry.diagList
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hbase
  have hfrob : (Geometry.frobList Lb F).length = 1 := rfl
  refine ⟨htr, ?_⟩
  unfold Geometry.gensA
  rw [List.length_append, List.length_append, hfrob]
  omega

end F2LRecogHelpers

end GaloisGroups.E2E.Primitive
