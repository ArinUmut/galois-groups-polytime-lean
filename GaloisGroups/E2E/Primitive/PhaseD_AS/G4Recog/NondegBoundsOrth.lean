import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegBoundsSpU

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4NondegBoundsOrth

private lemma bilin_surj_dual_orth {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Finite W]
    (B : LinearMap.BilinForm K W) (hB : B.Nondegenerate) (ℓ : W →ₗ[K] K) :
    ∃ y : W, ∀ x : W, B y x = ℓ x := by
  classical
  let _ : Module.Finite K W := Module.Finite.of_finite
  let b := Module.finBasis K W
  let Φ : W →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun y i => B y (b i)
      map_add' := fun _ _ => funext fun _ => by simp
      map_smul' := fun _ _ => funext fun _ => by simp }
  have hΦ_inj : Function.Injective Φ := fun x y hxy => sub_eq_zero.1 (hB.1 (x - y) fun z => by
    have hz : z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    rw [hz, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    have hΦi : B x (b i) = B y (b i) := congrFun hxy i
    rw [map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply, sub_eq_zero.2 hΦi, mul_zero])
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_fin_fun])).1 hΦ_inj
  obtain ⟨y, hy⟩ := hΦ_surj (fun i => ℓ (b i))
  refine ⟨y, fun x => ?_⟩
  have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
  rw [hx, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  have hyi : B y (b i) = ℓ (b i) := congrFun hy i
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hyi]

private lemma orth_nondeg_arith {d k k₁ m₂ : ℕ} (hd5 : 5 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k < d)
    (hk1_ge : 2 ≤ k₁) (hk1_le : k₁ ≤ k) (hm2_5 : 5 ≤ m₂)
    (hm2_ge : (m₂ = d - k ∧ k₁ = k) ∨ (m₂ = d - k - 1 ∧ Even d ∧ 3 ≤ k ∧ k₁ = k - 1))
    (hrm : 8 * min k₁ ((m₂ - 1) / 2) * (2 * m₂ - min k₁ ((m₂ - 1) / 2) - 3) ≤ d * (d + 1) / 2 + 8) :
    24 ≤ d ∧ 4 * k + 10 ≤ d ∧ 2 * d ≤ min k₁ ((m₂ - 1) / 2) * (2 * m₂ - min k₁ ((m₂ - 1) / 2) - 3) := by
  set r := min k₁ ((m₂ - 1) / 2)
  have hr2 : 2 ≤ r := by simp only [r]; omega
  have hr_cases : r = k₁ ∨ r = (m₂ - 1) / 2 := min_choice k₁ ((m₂ - 1) / 2)
  have hd_m2 : d ≤ 2 * m₂ := by rcases hm2_ge with ⟨rfl, _⟩ | ⟨rfl, ⟨t, ht⟩, _, _⟩ <;> omega
  have hrm2 : 16 * r * (2 * m₂ - r - 3) ≤ d * (d + 1) + 16 := by
    have : 2 * (8 * r * (2 * m₂ - r - 3)) = 16 * r * (2 * m₂ - r - 3) := by ring
    omega
  have hr_eq_k1 : r = k₁ := by
    rcases hr_cases with h1 | h1
    · exact h1
    · exfalso
      by_cases hm5 : m₂ = 5
      · have hr_val : r = 2 := by omega
        rw [hr_val, hm5] at hrm2
        have hd10 : d ≤ 10 := by omega
        have : d * (d + 1) ≤ 110 := by nlinarith
        omega
      · have hm6 : 6 ≤ m₂ := by omega
        have h1' : m₂ - 2 ≤ 2 * r := by omega
        have h2' : 3 * m₂ - 5 ≤ 2 * (2 * m₂ - r - 3) := by omega
        have hmul : (m₂ - 2) * (3 * m₂ - 5) ≤ 4 * (r * (2 * m₂ - r - 3)) := by
          calc (m₂ - 2) * (3 * m₂ - 5) ≤ (2 * r) * (3 * m₂ - 5) := Nat.mul_le_mul_right _ h1'
            _ ≤ (2 * r) * (2 * (2 * m₂ - r - 3)) := Nat.mul_le_mul_left _ h2'
            _ = 4 * (r * (2 * m₂ - r - 3)) := by ring
        zify [show 2 ≤ m₂ by omega, show 5 ≤ 3 * m₂ by omega, show r ≤ 2 * m₂ by omega,
          show 3 ≤ 2 * m₂ - r by omega] at hmul hrm2 hd_m2
        have hsq : (0 : ℤ) ≤ (m₂ - 6) * (m₂ - 6) := mul_self_nonneg _
        nlinarith
  have h3m : 2 * k₁ + 1 ≤ m₂ := by have := min_le_right k₁ ((m₂ - 1) / 2); omega
  have hrm_k1 : 16 * k₁ * (2 * m₂ - k₁ - 3) ≤ d * (d + 1) + 16 := hr_eq_k1 ▸ hrm2
  have hd24 : 24 ≤ d := by
    by_contra hlt
    rcases hm2_ge with ⟨rfl, rfl⟩ | ⟨rfl, ⟨t, ht⟩, hk3, rfl⟩
    · have hlow : d - 2 ≤ 2 * (d - k₁) - k₁ - 3 := by omega
      have h2 : 32 * (d - 2) ≤ 16 * k₁ * (2 * (d - k₁) - k₁ - 3) := by
        have := Nat.mul_le_mul hk1_ge hlow; linarith
      zify [show 2 ≤ d by omega] at h2 hrm_k1
      have hp : (0 : ℤ) ≤ (d - 5) * (23 - d) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have hlow : d - 4 ≤ 2 * (d - k - 1) - (k - 1) - 3 := by omega
      have h2 : 32 * (d - 4) ≤ 16 * (k - 1) * (2 * (d - k - 1) - (k - 1) - 3) := by
        have := Nat.mul_le_mul hk1_ge hlow; linarith
      zify [show 4 ≤ d by omega] at h2 hrm_k1
      have hp : (0 : ℤ) ≤ (d - 8) * (23 - d) := mul_nonneg (by omega) (by omega)
      nlinarith
  have h4k10 : 4 * k + 10 ≤ d := by
    by_contra hlt
    have hk1_lo : d - 13 ≤ 4 * k₁ := by rcases hm2_ge with ⟨rfl, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> omega
    have hm_lo : d - 4 ≤ 2 * m₂ - k₁ - 3 := by rcases hm2_ge with ⟨rfl, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> omega
    have hmul : (d - 13) * (d - 4) ≤ 4 * (k₁ * (2 * m₂ - k₁ - 3)) := by
      calc (d - 13) * (d - 4) ≤ (4 * k₁) * (d - 4) := Nat.mul_le_mul_right _ hk1_lo
        _ ≤ (4 * k₁) * (2 * m₂ - k₁ - 3) := Nat.mul_le_mul_left _ hm_lo
        _ = 4 * (k₁ * (2 * m₂ - k₁ - 3)) := by ring
    zify [show 13 ≤ d by omega, show 4 ≤ d by omega] at hmul hrm_k1
    have hp : (0 : ℤ) ≤ (d - 24) * (d - 24) := mul_self_nonneg _
    nlinarith
  have h2d : 2 * d ≤ r * (2 * m₂ - r - 3) := by
    rw [hr_eq_k1]
    have h1 : d ≤ 2 * m₂ - k₁ - 3 := by rcases hm2_ge with ⟨rfl, rfl⟩ | ⟨rfl, _, _, rfl⟩ <;> omega
    nlinarith
  exact ⟨hd24, h4k10, h2d⟩

/-- Depth-0 polymorphic fiber lower bound for orthogonal singular vectors in `x^⊥`:
given `r'` pairwise-orthogonal singular vectors in a nondegenerate quadratic space `W` of
dimension `m ≥ 2 * r' + 3`, the fiber `{v : W // Q v = 0 ∧ ∀ a, polarBilin Q (x a) v = 0}` has
size `≥ q^{m - r' - 2}`. -/
private lemma card_quad_perp_sing_ge {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W]
    (Q : QuadraticForm K W) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {r' : ℕ} (hr : 2 * r' + 3 ≤ Module.finrank K W)
    (x : Fin r' → W) (hQs : ∀ a : Fin r', Q (x a) = 0)
    (hperp : ∀ a b : Fin r', QuadraticMap.polarBilin Q (x a) (x b) = 0) :
    Fintype.card K ^ (Module.finrank K W - r' - 2) ≤
      Nat.card {v : W // Q v = 0 ∧ ∀ a : Fin r', QuadraticMap.polarBilin Q (x a) v = 0} := by
  classical
  let _ : Module.Finite K W := Module.Finite.of_finite
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  let U : Submodule K W := Submodule.span K (Set.range x)
  have hUdim : Module.finrank K U ≤ r' := by
    let _ := Set.fintypeRange x
    calc Module.finrank K U ≤ (Set.range x).toFinset.card := finrank_span_le_card (Set.range x)
      _ = Fintype.card (Set.range x) := Set.toFinset_card (Set.range x)
      _ ≤ Fintype.card (Fin r') := Fintype.card_range_le x
      _ = r' := Fintype.card_fin r'
  have hU_ts : ∀ u ∈ U, Q u = 0 := fun u hu => by
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
    obtain ⟨coeffs, rfl⟩ := hu
    have hsumQ : ∀ (s : Finset (Fin r')) (c : Fin r' → K), Q (∑ a ∈ s, c a • x a) = 0 := by
      intro s c; induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQs a, smul_zero, zero_add, ih,
          zero_add, ← QuadraticMap.polarBilin_apply_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum]
        exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => by rw [map_smul, smul_eq_mul, hperp a b, mul_zero])
    simpa [Finsupp.sum] using hsumQ coeffs.support coeffs
  let Uperp : Submodule K W :=
    { carrier := {v | ∀ u ∈ U, QuadraticMap.polarBilin Q u v = 0}
      add_mem' := fun ha hb u hu => by change QuadraticMap.polarBilin Q u (_ + _) = 0; rw [map_add, ha u hu, hb u hu, add_zero]
      zero_mem' := fun _ _ => map_zero _
      smul_mem' := fun c _ ha u hu => by change QuadraticMap.polarBilin Q u (c • _) = 0; rw [map_smul, smul_eq_mul, ha u hu, mul_zero] }
  have hU_le : U ≤ Uperp := fun u hu w hw => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hU_ts u hu, hU_ts w hw, hU_ts (w + u) (U.add_mem hw hu)]; ring
  have hdimUp : Module.finrank K Uperp + Module.finrank K U = Module.finrank K W := by
    let bU := Module.finBasis K U
    let ev : W →ₗ[K] (Fin (Module.finrank K U) → K) :=
      { toFun := fun v i => QuadraticMap.polarBilin Q (bU i).1 v,
        map_add' := fun _ _ => funext fun _ => map_add _ _ _,
        map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
    have hev_surj : Function.Surjective ev := fun y => by
      obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
      let ℓ : W →ₗ[K] K := ((bU.constr K y).comp (LinearMap.fst K U Uc)).comp
        (Submodule.prodEquivOfIsCompl U Uc hUc).symm.toLinearMap
      obtain ⟨w, hw⟩ := bilin_surj_dual_orth (QuadraticMap.polarBilin Q) hQ ℓ
      refine ⟨w, funext fun i => ?_⟩
      have hpair : Submodule.prodEquivOfIsCompl U Uc hUc (bU i, 0) = (bU i).1 := by simp
      change QuadraticMap.polarBilin Q (bU i).1 w = y i
      rw [show QuadraticMap.polarBilin Q (bU i).1 w = QuadraticMap.polarBilin Q w (bU i).1 from by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm],
        hw (bU i).1]
      change (bU.constr K y) ((Submodule.prodEquivOfIsCompl U Uc hUc).symm (bU i).1).1 = y i
      rw [← hpair, LinearEquiv.symm_apply_apply]; simp
    have hker : LinearMap.ker ev = Uperp := by
      ext v; simp only [LinearMap.mem_ker, ev, Uperp, funext_iff]; constructor
      · intro hv u hu
        have hu_eq : u = ∑ i, (bU.repr ⟨u, hu⟩ i) • (bU i).1 := by
          calc u = (∑ i, (bU.repr ⟨u, hu⟩ i) • bU i).1 := congrArg Subtype.val (bU.sum_repr ⟨u, hu⟩).symm
            _ = _ := by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
        rw [hu_eq, map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun i _ => by
          have hvi : QuadraticMap.polarBilin Q (bU i).1 v = 0 := hv i
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hvi, mul_zero]
      · intro hv i; exact hv (bU i).1 (bU i).2
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.2 hev_surj, finrank_top, hker, Module.finrank_fin_fun] at hrk; omega
  let U_in : Submodule K Uperp := U.comap Uperp.subtype
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U_in
  let C_sub : Submodule K W := C.map Uperp.subtype
  have hUin_dim : Module.finrank K U_in = Module.finrank K U := by
    have hmap : U_in.map Uperp.subtype = U := Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hU_le)
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Uperp.subtype Subtype.val_injective U_in), hmap]
  have hCdim : Module.finrank K C = Module.finrank K W - 2 * Module.finrank K U := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U_in C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hUin_dim] at h1; omega
  have hCsub_dim : Module.finrank K C_sub = Module.finrank K W - 2 * Module.finrank K U := by
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Uperp.subtype Subtype.val_injective C), hCdim]
  have hC_sub_le : C_sub ≤ Uperp := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hU_Csub_disj : Disjoint U C_sub := by
    rw [Submodule.disjoint_def]; intro v hvU hvC
    obtain ⟨w, hw, rfl⟩ := hvC
    have hw0 : w = 0 := (Submodule.disjoint_def.1 hC.disjoint) w hvU hw
    rw [hw0]; rfl
  have hC_nd : (QuadraticMap.polarBilin (Q.comp C_sub.subtype)).Nondegenerate := by
    have hsep : ∀ a : C_sub, (∀ b : C_sub, QuadraticMap.polarBilin Q a.1 b.1 = 0) → a = 0 := fun a ha => by
      obtain ⟨aC, haC, haCeq⟩ := a.2
      have haUp : ∀ w ∈ Uperp, QuadraticMap.polarBilin Q a.1 w = 0 := fun w hw => by
        obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.1 (hC.sup_eq_top.symm ▸ Submodule.mem_top : (⟨w, hw⟩ : Uperp) ∈ U_in ⊔ C)
        have hw_eq : w = u.1 + c.1 := congrArg Subtype.val huc.symm
        have hau : QuadraticMap.polarBilin Q a.1 u.1 = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hC_sub_le a.2 u.1 hu
        rw [hw_eq, map_add, hau, zero_add]; exact ha ⟨c.1, c, hc, rfl⟩
      let UpP : Submodule K W :=
        { carrier := {v | ∀ w ∈ Uperp, QuadraticMap.polarBilin Q v w = 0}
          add_mem' := fun hx hy w hw => by change QuadraticMap.polarBilin Q (_ + _) w = 0; rw [map_add, LinearMap.add_apply, hx w hw, hy w hw, add_zero]
          zero_mem' := fun _ _ => by simp
          smul_mem' := fun c _ hx w hw => by change QuadraticMap.polarBilin Q (c • _) w = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx w hw, mul_zero] }
      have hU_le_UpP : U ≤ UpP := fun u hu w hw => hw u hu
      have hdimUpP : Module.finrank K UpP ≤ Module.finrank K U := by
        let bUp := Module.finBasis K Uperp
        let ev2 : W →ₗ[K] (Fin (Module.finrank K Uperp) → K) :=
          { toFun := fun v i => QuadraticMap.polarBilin Q v (bUp i).1,
            map_add' := fun _ _ => funext fun _ => by simp, map_smul' := fun _ _ => funext fun _ => by simp }
        have hev2_surj : Function.Surjective ev2 := fun y => by
          obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl Uperp
          let ℓ : W →ₗ[K] K := ((bUp.constr K y).comp (LinearMap.fst K Uperp Wc)).comp
            (Submodule.prodEquivOfIsCompl Uperp Wc hWc).symm.toLinearMap
          obtain ⟨v, hv⟩ := bilin_surj_dual_orth (QuadraticMap.polarBilin Q) hQ ℓ
          refine ⟨v, funext fun i => ?_⟩
          have hpair : Submodule.prodEquivOfIsCompl Uperp Wc hWc (bUp i, 0) = (bUp i).1 := by simp
          change QuadraticMap.polarBilin Q v (bUp i).1 = y i
          rw [hv (bUp i).1]
          change (bUp.constr K y) ((Submodule.prodEquivOfIsCompl Uperp Wc hWc).symm (bUp i).1).1 = y i
          rw [← hpair, LinearEquiv.symm_apply_apply]; simp
        have hrk := LinearMap.finrank_range_add_finrank_ker ev2
        rw [LinearMap.range_eq_top.2 hev2_surj, finrank_top, Module.finrank_fin_fun] at hrk
        have hle : UpP ≤ LinearMap.ker ev2 := fun v hv => funext fun i => hv _ (bUp i).2
        have hfm := Submodule.finrank_mono hle
        omega
      have hUpP_eq : U = UpP := Submodule.eq_of_le_of_finrank_eq hU_le_UpP
        (le_antisymm (Submodule.finrank_mono hU_le_UpP) hdimUpP)
      have haU : a.1 ∈ U := hUpP_eq.symm ▸ haUp
      exact Subtype.ext ((Submodule.disjoint_def.1 hU_Csub_disj) a.1 haU a.2)
    exact ⟨hsep, fun a ha => hsep a fun b => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact ha b⟩
  have hC_S := PhaseC_HA.card_quad_eq_c_ge (Q.comp C_sub.subtype) hC_nd (by omega) (0 : K)
  rw [hCsub_dim] at hC_S
  let ψ_lift : U × {c : C_sub // c ≠ 0 ∧ Q c.1 = 0} →
      {v : W // Q v = 0 ∧ ∀ a : Fin r', QuadraticMap.polarBilin Q (x a) v = 0} := fun ⟨u, c⟩ =>
    ⟨u.1 + c.1.1, by
      refine ⟨by
        rw [QuadraticMap.map_add Q, hU_ts u.1 u.2, c.2.2, zero_add, zero_add, ← QuadraticMap.polarBilin_apply_apply]
        exact hC_sub_le c.1.2 u.1 u.2,
        fun a => by
          rw [map_add, hU_le u.2 (x a) (Submodule.subset_span ⟨a, rfl⟩),
            hC_sub_le c.1.2 (x a) (Submodule.subset_span ⟨a, rfl⟩), add_zero]⟩⟩
  have hinj_lift : Function.Injective ψ_lift := by
    rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
    have hval : u₁.1 + c₁.1.1 = u₂.1 + c₂.1.1 := congrArg Subtype.val h
    have hdiff : c₁.1.1 - c₂.1.1 ∈ U := by
      rw [show c₁.1.1 - c₂.1.1 = u₂.1 - u₁.1 by
        have := congrArg (· - u₁.1 - c₂.1.1) hval; simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this]
      exact U.sub_mem u₂.2 u₁.2
    have hc_eq : c₁ = c₂ := Subtype.ext (Subtype.ext (sub_eq_zero.1 ((Submodule.disjoint_def.1 hU_Csub_disj) _ hdiff (C_sub.sub_mem c₁.1.2 c₂.1.2))))
    subst hc_eq
    have hu_eq : u₁ = u₂ := Subtype.ext (add_right_cancel hval)
    rw [hu_eq]
  have hle_lift := Nat.card_le_card_of_injective ψ_lift hinj_lift
  rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card] at hle_lift
  have hq1 : 1 ≤ Fintype.card K - 1 := by omega
  calc Fintype.card K ^ (Module.finrank K W - r' - 2)
      ≤ Fintype.card K ^ (Module.finrank K W - Module.finrank K U - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = Fintype.card K ^ Module.finrank K U * (1 * Fintype.card K ^ (Module.finrank K W - 2 * Module.finrank K U - 2)) := by
          rw [one_mul, ← pow_add]; congr 1; omega
    _ ≤ Fintype.card K ^ Module.finrank K U * ((Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K W - 2 * Module.finrank K U - 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq1)
    _ ≤ Fintype.card K ^ Module.finrank K U * Nat.card {c : C_sub // c ≠ 0 ∧ Q c.1 = 0} := Nat.mul_le_mul_left _ hC_S
    _ ≤ Nat.card {v : W // Q v = 0 ∧ ∀ a : Fin r', QuadraticMap.polarBilin Q (x a) v = 0} := hle_lift

/-- Split a nondegenerate `k`-subspace `W₀` of `(Fin d → GF(p^e), Q)` into a bilinear-nondegenerate
subspace `W₁ ≤ W₀` (`2 ≤ dim W₁ ≤ k`) and a disjoint bilinear-nondegenerate `W₂ ≤ W₀^⊥` of
dimension `m₂ ∈ {d - k, d - k - 1}` (with `Even d ∧ 3 ≤ k ∧ k₁ = k - 1` when `m₂ = d - k - 1`). -/
private lemma nondeg_orth_split {p e d k : ℕ} [Fact p.Prime]
    (hk2 : 2 ≤ k) (h2k : 2 * k < d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (W₀ : SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k)
    (hW₀_nd : W₀ ∈ NondegQuad Q k) :
    ∃ (W₁ W₂ : Submodule (GaloisField p e) (Fin d → GaloisField p e)) (k₁ m₂ : ℕ),
      W₁ ≤ W₀.1 ∧ Module.finrank (GaloisField p e) W₁ = k₁ ∧ 2 ≤ k₁ ∧ k₁ ≤ k ∧
      (QuadraticMap.polarBilin (Q.comp W₁.subtype)).Nondegenerate ∧
      (∀ u ∈ W₀.1, ∀ w ∈ W₂, QuadraticMap.polarBilin Q u w = 0) ∧
      Disjoint W₀.1 W₂ ∧ Module.finrank (GaloisField p e) W₂ = m₂ ∧
      (QuadraticMap.polarBilin (Q.comp W₂.subtype)).Nondegenerate ∧
      ((m₂ = d - k ∧ k₁ = k) ∨ (m₂ = d - k - 1 ∧ Even d ∧ 3 ≤ k ∧ k₁ = k - 1)) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let radW : Submodule K W₀.1 :=
    { carrier := {u | ∀ v : W₀.1, QuadraticMap.polarBilin Q u.1 v.1 = 0}
      add_mem' := fun hx hy v => by change QuadraticMap.polarBilin Q (_ + _) v.1 = 0; simp [hx v, hy v]
      zero_mem' := fun _ => by simp
      smul_mem' := fun c _ hx v => by change QuadraticMap.polarBilin Q (c • _) v.1 = 0; simp [hx v] }
  have hrad_le1 : Module.finrank K radW ≤ 1 := by
    by_contra h2r
    have : Module.Finite K radW := Module.Finite.of_finite
    have : Module.Free K radW := Module.Free.of_divisionRing K radW
    have : Nontrivial radW := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    let bR := Module.finBasis K radW
    let u₁ : W₀.1 := (bR ⟨0, by omega⟩).1
    let u₂ : W₀.1 := (bR ⟨1, by omega⟩).1
    have hu1_nz : u₁.1 ≠ 0 := fun h0 => bR.ne_zero ⟨0, by omega⟩ (Subtype.ext (Subtype.ext h0))
    have hu2_nz : u₂.1 ≠ 0 := fun h0 => bR.ne_zero ⟨1, by omega⟩ (Subtype.ext (Subtype.ext h0))
    have hQ1 : Q u₁.1 ≠ 0 := fun h0 => hu1_nz (hW₀_nd u₁.1 u₁.2 (fun v hv => (bR ⟨0, by omega⟩).2 ⟨v, hv⟩) h0)
    have hQ2 : Q u₂.1 ≠ 0 := fun h0 => hu2_nz (hW₀_nd u₂.1 u₂.2 (fun v hv => (bR ⟨1, by omega⟩).2 ⟨v, hv⟩) h0)
    have hp2 : p = 2 := by
      by_contra hne2
      have h2ne : (2 : K) ≠ 0 := by
        intro h20; have hdvd := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)
        rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
        · exact (Fact.out : p.Prime).ne_one h1
        · exact hne2 h2'
      have hB11 : QuadraticMap.polarBilin Q u₁.1 u₁.1 = 0 := (bR ⟨0, by omega⟩).2 u₁
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at hB11
      exact hQ1 ((mul_eq_zero.1 hB11).resolve_left h2ne)
    have : CharP K 2 := by rw [← hp2]; infer_instance
    have h20 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    have hsq_inj : Function.Injective (fun c : K => c ^ 2) := fun a b hab => by
      change a ^ 2 = b ^ 2 at hab
      have h0 : (a - b) ^ 2 = 0 := by
        calc (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring
          _ = b ^ 2 - 0 * a * b + b ^ 2 := by rw [hab, h20]
          _ = 2 * b ^ 2 := by ring
          _ = 0 := by rw [h20, zero_mul]
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 h0)
    obtain ⟨c, hc⟩ := Finite.surjective_of_injective hsq_inj (Q u₂.1 / Q u₁.1)
    change c ^ 2 = Q u₂.1 / Q u₁.1 at hc
    let u3 : W₀.1 := c • u₁ + u₂
    have hu3_rad : u3 ∈ radW := radW.add_mem (radW.smul_mem c (bR ⟨0, by omega⟩).2) (bR ⟨1, by omega⟩).2
    have hQu3 : Q u3.1 = 0 := by
      change Q (c • u₁.1 + u₂.1) = 0
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q, smul_eq_mul, ← sq, hc, div_mul_cancel₀ _ hQ1,
        ← QuadraticMap.polarBilin_apply_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        (bR ⟨0, by omega⟩).2 u₂, mul_zero, add_zero, ← two_mul, h20, zero_mul]
    have hu3_zero : u3.1 = 0 := hW₀_nd u3.1 u3.2 (fun v hv => hu3_rad ⟨v, hv⟩) hQu3
    have hcomb : c • bR ⟨0, by omega⟩ + bR ⟨1, by omega⟩ = 0 := Subtype.ext (Subtype.ext hu3_zero)
    have h1 := congrArg (fun z => bR.repr z ⟨1, by omega⟩) hcomb
    rw [bR.repr.map_add, bR.repr.map_smul, bR.repr.map_zero] at h1
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, bR.repr_self, Finsupp.single_apply] at h1
    simp at h1
  by_cases hrad0 : Module.finrank K radW = 0
  · have hW0_nd : (QuadraticMap.polarBilin (Q.comp W₀.1.subtype)).Nondegenerate := by
      have hsep : ∀ u : W₀.1, (∀ v : W₀.1, QuadraticMap.polarBilin Q u.1 v.1 = 0) → u = 0 := fun u hu => by
        have hbot : radW = ⊥ := Submodule.finrank_eq_zero.1 hrad0
        exact (Submodule.mem_bot K).1 (hbot ▸ hu)
      exact ⟨hsep, fun u hu => hsep u fun v => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hu v⟩
    let W0p : Submodule K V :=
      { carrier := {v | ∀ u ∈ W₀.1, QuadraticMap.polarBilin Q u v = 0}
        add_mem' := fun hx hy u hu => by change QuadraticMap.polarBilin Q u (_ + _) = 0; rw [map_add, hx u hu, hy u hu, add_zero]
        zero_mem' := fun _ _ => map_zero _
        smul_mem' := fun c _ hx u hu => by change QuadraticMap.polarBilin Q u (c • _) = 0; rw [map_smul, smul_eq_mul, hx u hu, mul_zero] }
    have hdisj0 : Disjoint W₀.1 W0p := by
      rw [Submodule.disjoint_def]; intro x hx1 hx2
      exact congrArg Subtype.val (hW0_nd.1 ⟨x, hx1⟩ fun v => by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx2 v.1 v.2)
    let b0 : Module.Basis (Fin k) K W₀.1 := (Module.finBasis K W₀.1).reindex (finCongr W₀.2)
    obtain ⟨e0, he0⟩ := exists_dual_basis_bilin (QuadraticMap.polarBilin (Q.comp W₀.1.subtype)) hW0_nd b0
    have hsup0 : W₀.1 ⊔ W0p = ⊤ := by
      rw [eq_top_iff]; intro v _
      let w : W₀.1 := ∑ j : Fin k, QuadraticMap.polarBilin Q (b0 j).1 v • e0 j
      have hv_p : v - w.1 ∈ W0p := fun u hu => by
        have hu_eq : u = ∑ i : Fin k, (b0.repr ⟨u, hu⟩ i) • (b0 i).1 := by
          calc u = (∑ i, (b0.repr ⟨u, hu⟩ i) • b0 i).1 := congrArg Subtype.val (b0.sum_repr ⟨u, hu⟩).symm
            _ = _ := by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
        rw [hu_eq, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub]
        have hw_val : w.1 = ∑ j : Fin k, QuadraticMap.polarBilin Q (b0 j).1 v • (e0 j).1 := by
          dsimp only [w]; rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
        have h1 : QuadraticMap.polarBilin Q (b0 i).1 w.1 = QuadraticMap.polarBilin Q (b0 i).1 v := by
          rw [hw_val, map_sum]
          have hterm : ∀ j : Fin k, QuadraticMap.polarBilin Q (b0 i).1 (QuadraticMap.polarBilin Q (b0 j).1 v • (e0 j).1) =
              if i = j then QuadraticMap.polarBilin Q (b0 i).1 v else 0 := fun j => by
            have hij : QuadraticMap.polarBilin Q (b0 i).1 (e0 j).1 = if i = j then 1 else 0 := he0 i j
            rw [map_smul, smul_eq_mul, hij]; split_ifs <;> simp [*]
          simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [h1, sub_self, mul_zero]
      rw [show v = w.1 + (v - w.1) by abel]; exact Submodule.add_mem_sup w.2 hv_p
    have hdimW0p : Module.finrank K W0p = d - k := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀.1 W0p
      rw [hsup0, hdisj0.eq_bot, finrank_top, finrank_bot, add_zero] at h1
      have h1' : Module.finrank K W₀.1 + Module.finrank K W0p = Module.finrank K V := h1.symm
      have hW0d : Module.finrank K W₀.1 = k := W₀.2
      have hVd : Module.finrank K V = d := Module.finrank_fin_fun K
      omega
    have hW0p_nd : (QuadraticMap.polarBilin (Q.comp W0p.subtype)).Nondegenerate := by
      have hsep : ∀ x : W0p, (∀ y : W0p, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
        apply Subtype.ext; apply hQ.1 x.1; intro v
        obtain ⟨w, hw, p', hp', rfl⟩ := Submodule.mem_sup.1 (hsup0.symm ▸ Submodule.mem_top : v ∈ W₀.1 ⊔ W0p)
        have hxw : QuadraticMap.polarBilin Q x.1 w = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact x.2 w hw
        rw [map_add, hxw, zero_add]; exact hx ⟨p', hp'⟩
      exact ⟨hsep, fun x hx => hsep x fun y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
    exact ⟨W₀.1, W0p, k, d - k, le_rfl, W₀.2, hk2, le_rfl, hW0_nd, fun u hu w hw => hw u hu, hdisj0,
      hdimW0p, hW0p_nd, Or.inl ⟨rfl, rfl⟩⟩
  · have hrad1 : Module.finrank K radW = 1 := by omega
    have : Nontrivial radW := Module.nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨r0, hr0_ne⟩ := exists_ne (0 : radW)
    have hr0_nz : r0.1.1 ≠ 0 := fun h0 => hr0_ne (Subtype.ext (Subtype.ext h0))
    have hQr0 : Q r0.1.1 ≠ 0 := fun h0 => hr0_nz (hW₀_nd r0.1.1 r0.1.2 (fun v hv => r0.2 ⟨v, hv⟩) h0)
    have hp2 : p = 2 := by
      by_contra hne2
      have h2ne : (2 : K) ≠ 0 := by
        intro h20; have hdvd := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h20)
        rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
        · exact (Fact.out : p.Prime).ne_one h1
        · exact hne2 h2'
      have hBr : QuadraticMap.polarBilin Q r0.1.1 r0.1.1 = 0 := r0.2 r0.1
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat] at hBr
      exact hQr0 ((mul_eq_zero.1 hBr).resolve_left h2ne)
    have : CharP K 2 := by rw [← hp2]; infer_instance
    have h20 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    have hB_alt : (QuadraticMap.polarBilin Q).IsAlt := fun x => by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, h20, zero_mul]
    have hd_even : Even d := even_finrank_of_alt_nondegenerate (Module.finrank_fin_fun K) (QuadraticMap.polarBilin Q) hB_alt hQ
    obtain ⟨W1_in, hW1_c⟩ := Submodule.exists_isCompl radW
    let W₁ : Submodule K V := W1_in.map W₀.1.subtype
    have hW1_le : W₁ ≤ W₀.1 := by rintro _ ⟨x, -, rfl⟩; exact x.2
    have hW1_dim : Module.finrank K W₁ = k - 1 := by
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W₀.1.subtype Subtype.val_injective W1_in).symm]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq radW W1_in
      rw [hW1_c.sup_eq_top, hW1_c.inf_eq_bot, finrank_top, finrank_bot, add_zero, hrad1] at h1
      have h1' : 1 + Module.finrank K W1_in = Module.finrank K W₀.1 := h1.symm
      have hW0d : Module.finrank K W₀.1 = k := W₀.2
      change Module.finrank K W1_in = k - 1; omega
    have hW1_nd : (QuadraticMap.polarBilin (Q.comp W₁.subtype)).Nondegenerate := by
      have hsep : ∀ x : W₁, (∀ y : W₁, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
        obtain ⟨x0, hx0, hx0_eq⟩ := x.2
        have hx_rad : x0 ∈ radW := fun v => by
          obtain ⟨r, hr, w, hw, hrw⟩ := Submodule.mem_sup.1 (hW1_c.sup_eq_top.symm ▸ Submodule.mem_top : v ∈ radW ⊔ W1_in)
          have hv_eq : v.1 = r.1 + w.1 := congrArg Subtype.val hrw.symm
          have hxr : QuadraticMap.polarBilin Q x0.1 r.1 = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hr x0
          rw [hv_eq, map_add, hxr, zero_add]
          change QuadraticMap.polarBilin Q (W₀.1.subtype x0) w.1 = 0
          rw [hx0_eq]; exact hx ⟨w.1, w, hw, rfl⟩
        have hx0_0 : x0 = 0 := (Submodule.disjoint_def.1 hW1_c.disjoint) x0 hx_rad hx0
        exact Subtype.ext (by rw [← hx0_eq, hx0_0]; rfl)
      exact ⟨hsep, fun x hx => hsep x fun y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
    have hk1_even : Even (k - 1) := even_finrank_of_alt_nondegenerate hW1_dim
      (QuadraticMap.polarBilin (Q.comp W₁.subtype)) (fun u => hB_alt u.1) hW1_nd
    have hk3 : 3 ≤ k := by obtain ⟨t, ht⟩ := hk1_even; omega
    let W1p : Submodule K V :=
      { carrier := {v | ∀ u ∈ W₁, QuadraticMap.polarBilin Q u v = 0}
        add_mem' := fun hx hy u hu => by change QuadraticMap.polarBilin Q u (_ + _) = 0; rw [map_add, hx u hu, hy u hu, add_zero]
        zero_mem' := fun _ _ => map_zero _
        smul_mem' := fun c _ hx u hu => by change QuadraticMap.polarBilin Q u (c • _) = 0; rw [map_smul, smul_eq_mul, hx u hu, mul_zero] }
    let b1 : Module.Basis (Fin (k - 1)) K W₁ := (Module.finBasis K W₁).reindex (finCongr hW1_dim)
    obtain ⟨e1, he1⟩ := exists_dual_basis_bilin (QuadraticMap.polarBilin (Q.comp W₁.subtype)) hW1_nd b1
    have hdisj1 : Disjoint W₁ W1p := by
      rw [Submodule.disjoint_def]; intro x hx1 hx2
      exact congrArg Subtype.val (hW1_nd.1 ⟨x, hx1⟩ fun v => by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx2 v.1 v.2)
    have hsup1 : W₁ ⊔ W1p = ⊤ := by
      rw [eq_top_iff]; intro v _
      let w : W₁ := ∑ j : Fin (k - 1), QuadraticMap.polarBilin Q (b1 j).1 v • e1 j
      have hv_p : v - w.1 ∈ W1p := fun u hu => by
        have hu_eq : u = ∑ i : Fin (k - 1), (b1.repr ⟨u, hu⟩ i) • (b1 i).1 := by
          calc u = (∑ i, (b1.repr ⟨u, hu⟩ i) • b1 i).1 := congrArg Subtype.val (b1.sum_repr ⟨u, hu⟩).symm
            _ = _ := by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
        rw [hu_eq, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub]
        have hw_val : w.1 = ∑ j : Fin (k - 1), QuadraticMap.polarBilin Q (b1 j).1 v • (e1 j).1 := by
          dsimp only [w]; rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
        have h1 : QuadraticMap.polarBilin Q (b1 i).1 w.1 = QuadraticMap.polarBilin Q (b1 i).1 v := by
          rw [hw_val, map_sum]
          have hterm : ∀ j : Fin (k - 1), QuadraticMap.polarBilin Q (b1 i).1 (QuadraticMap.polarBilin Q (b1 j).1 v • (e1 j).1) =
              if i = j then QuadraticMap.polarBilin Q (b1 i).1 v else 0 := fun j => by
            have hij : QuadraticMap.polarBilin Q (b1 i).1 (e1 j).1 = if i = j then 1 else 0 := he1 i j
            rw [map_smul, smul_eq_mul, hij]; split_ifs <;> simp [*]
          simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [h1, sub_self, mul_zero]
      rw [show v = w.1 + (v - w.1) by abel]; exact Submodule.add_mem_sup w.2 hv_p
    have hW1p_dim : Module.finrank K W1p = d - (k - 1) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W1p
      have hVd : Module.finrank K V = d := Module.finrank_fin_fun K
      rw [hsup1, hdisj1.eq_bot, finrank_top, finrank_bot, add_zero, hW1_dim, hVd] at h1; omega
    have hW1p_nd : (QuadraticMap.polarBilin (Q.comp W1p.subtype)).Nondegenerate := by
      have hsep : ∀ x : W1p, (∀ y : W1p, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
        apply Subtype.ext; apply hQ.1 x.1; intro v
        obtain ⟨w, hw, p', hp', rfl⟩ := Submodule.mem_sup.1 (hsup1.symm ▸ Submodule.mem_top : v ∈ W₁ ⊔ W1p)
        have hxw : QuadraticMap.polarBilin Q x.1 w = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact x.2 w hw
        rw [map_add, hxw, zero_add]; exact hx ⟨p', hp'⟩
      exact ⟨hsep, fun x hx => hsep x fun y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
    have hr0_in : r0.1.1 ∈ W1p := fun u hu => by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact r0.2 ⟨u, hW1_le hu⟩
    obtain ⟨z, hz⟩ : ∃ z : W1p, QuadraticMap.polarBilin Q r0.1.1 z.1 ≠ 0 := by
      by_contra h; push Not at h; exact hr0_nz (congrArg Subtype.val (hW1p_nd.1 ⟨r0.1.1, hr0_in⟩ h))
    let z₁ : W1p := (QuadraticMap.polarBilin Q r0.1.1 z.1)⁻¹ • z
    have hrz : QuadraticMap.polarBilin Q r0.1.1 z₁.1 = 1 := by
      change QuadraticMap.polarBilin Q r0.1.1 ((QuadraticMap.polarBilin Q r0.1.1 z.1)⁻¹ • z.1) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
    have hzr : QuadraticMap.polarBilin Q z₁.1 r0.1.1 = 1 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hrz
    let H2 : Submodule K W1p := K ∙ (⟨r0.1.1, hr0_in⟩ : W1p) ⊔ K ∙ z₁
    let W2_in : Submodule K W1p :=
      { carrier := {x | QuadraticMap.polarBilin Q r0.1.1 x.1 = 0 ∧ QuadraticMap.polarBilin Q z₁.1 x.1 = 0}
        add_mem' := fun hx hy => ⟨by change QuadraticMap.polarBilin Q r0.1.1 (_ + _) = 0; rw [map_add, hx.1, hy.1, add_zero],
          by change QuadraticMap.polarBilin Q z₁.1 (_ + _) = 0; rw [map_add, hx.2, hy.2, add_zero]⟩
        zero_mem' := ⟨map_zero _, map_zero _⟩
        smul_mem' := fun c _ hx => ⟨by change QuadraticMap.polarBilin Q r0.1.1 (c • _) = 0; rw [map_smul, smul_eq_mul, hx.1, mul_zero],
          by change QuadraticMap.polarBilin Q z₁.1 (c • _) = 0; rw [map_smul, smul_eq_mul, hx.2, mul_zero]⟩ }
    have hH2_disj : Disjoint H2 W2_in := by
      rw [Submodule.disjoint_def]; intro x hxH hx2
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have h1 : QuadraticMap.polarBilin Q r0.1.1 (c₁ • r0.1.1 + c₂ • z₁.1) = 0 := hx2.1
      have h2 : QuadraticMap.polarBilin Q z₁.1 (c₁ • r0.1.1 + c₂ • z₁.1) = 0 := hx2.2
      simp only [map_add, map_smul, smul_eq_mul, hB_alt r0.1.1, hB_alt z₁.1, hrz, hzr,
        mul_zero, mul_one, zero_add, add_zero] at h1 h2
      rw [h1, h2]; simp
    have hH2_sup : H2 ⊔ W2_in = ⊤ := by
      rw [eq_top_iff]; intro v _
      let c₁ := QuadraticMap.polarBilin Q z₁.1 v.1
      let c₂ := QuadraticMap.polarBilin Q r0.1.1 v.1
      have hv : v - (c₁ • (⟨r0.1.1, hr0_in⟩ : W1p) + c₂ • z₁) ∈ W2_in := by
        constructor <;> change QuadraticMap.polarBilin Q _ (_ - (c₁ • r0.1.1 + c₂ • z₁.1)) = 0 <;>
          simp only [c₁, c₂, map_sub, map_add, map_smul, smul_eq_mul, hB_alt r0.1.1, hB_alt z₁.1,
            hrz, hzr, mul_zero, mul_one, zero_add, add_zero, sub_self]
      rw [show v = (c₁ • (⟨r0.1.1, hr0_in⟩ : W1p) + c₂ • z₁) + (v - (c₁ • (⟨r0.1.1, hr0_in⟩ : W1p) + c₂ • z₁)) by abel]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup
        (Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self (⟨r0.1.1, hr0_in⟩ : W1p)))
        (Submodule.smul_mem _ c₂ (Submodule.mem_span_singleton_self z₁))) hv
    have hH2_dim : Module.finrank K H2 = 2 := by
      have hli : LinearIndependent K ![⟨r0.1.1, hr0_in⟩, z₁] := LinearIndependent.pair_iff.2 fun s t hst => by
        have hv := congrArg Subtype.val hst
        have h1 := congrArg (QuadraticMap.polarBilin Q r0.1.1) hv
        have h2 := congrArg (QuadraticMap.polarBilin Q z₁.1) hv
        simp only [Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero, map_add, map_smul, map_zero,
          smul_eq_mul, hB_alt r0.1.1, hB_alt z₁.1, hrz, hzr, mul_zero, mul_one, zero_add, add_zero] at h1 h2
        exact ⟨h2, h1⟩
      have hsp : Submodule.span K (Set.range ![⟨r0.1.1, hr0_in⟩, z₁]) = H2 := by
        have hr : Set.range ![⟨r0.1.1, hr0_in⟩, z₁] = {⟨r0.1.1, hr0_in⟩, z₁} := by
          ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
            Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
        rw [hr, Submodule.span_insert]
      rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
    let W₂ : Submodule K V := W2_in.map W1p.subtype
    have hW2_dim : Module.finrank K W₂ = d - k - 1 := by
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W1p.subtype Subtype.val_injective W2_in).symm]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq H2 W2_in
      rw [hH2_sup, hH2_disj.eq_bot, finrank_top, finrank_bot, add_zero, hH2_dim, hW1p_dim] at h1; omega
    have hrad_span : radW = K ∙ r0.1 := (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem r0.1 radW).2 r0.2)
      (by rw [finrank_span_singleton (fun h0 => hr0_ne (Subtype.ext h0)), hrad1])).symm
    have hW2_perp : ∀ u ∈ W₀.1, ∀ w ∈ W₂, QuadraticMap.polarBilin Q u w = 0 := by
      rintro u hu _ ⟨w, hw, rfl⟩
      obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.1 (hW1_c.sup_eq_top.symm ▸ Submodule.mem_top : (⟨u, hu⟩ : W₀.1) ∈ radW ⊔ W1_in)
      have hu_eq : u = r.1 + x.1 := congrArg Subtype.val hrx.symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hrad_span ▸ hr)
      have hr_eq : r.1 = c • r0.1.1 := congrArg Subtype.val hc.symm
      change QuadraticMap.polarBilin Q u w.1 = 0
      rw [hu_eq, hr_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hw.1, mul_zero, zero_add]
      exact w.2 x.1 ⟨x, hx, rfl⟩
    have hW2_disj : Disjoint W₀.1 W₂ := by
      rw [Submodule.disjoint_def]; rintro y hy0 ⟨w, hw, rfl⟩
      obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.1 (hW1_c.sup_eq_top.symm ▸ Submodule.mem_top : (⟨w.1, hy0⟩ : W₀.1) ∈ radW ⊔ W1_in)
      have hw_eq : w.1 = r.1 + x.1 := congrArg Subtype.val hrx.symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hrad_span ▸ hr)
      have hr_eq : r.1 = c • r0.1.1 := congrArg Subtype.val hc.symm
      have hx_in : x.1 ∈ W₁ := ⟨x, hx, rfl⟩
      have hx_perp : x.1 ∈ W1p := by
        have : x.1 = w.1 - c • r0.1.1 := by rw [hw_eq, hr_eq]; abel
        rw [this]; exact W1p.sub_mem w.2 (W1p.smul_mem c hr0_in)
      have hx0 : x.1 = 0 := (Submodule.disjoint_def.1 hdisj1) x.1 hx_in hx_perp
      have hw_c : w.1 = c • r0.1.1 := by rw [hw_eq, hr_eq, hx0, add_zero]
      have hc0 : c = 0 := by
        have := hw.2; rw [hw_c, map_smul, smul_eq_mul, hzr, mul_one] at this; exact this
      change w.1 = 0; rw [hw_c, hc0, zero_smul]
    have hW2_nd : (QuadraticMap.polarBilin (Q.comp W₂.subtype)).Nondegenerate := by
      have hsep : ∀ x : W₂, (∀ y : W₂, QuadraticMap.polarBilin Q x.1 y.1 = 0) → x = 0 := fun x hx => by
        obtain ⟨x0, hx0, hx0_eq⟩ := x.2
        have hx_z : ∀ v : W1p, QuadraticMap.polarBilin Q x0.1 v.1 = 0 := fun v => by
          obtain ⟨h, hh, w, hw, hhw⟩ := Submodule.mem_sup.1 (hH2_sup.symm ▸ Submodule.mem_top : v ∈ H2 ⊔ W2_in)
          have hv_eq : v.1 = h.1 + w.1 := congrArg (fun z : W1p => z.1) hhw.symm
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hh
          obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
          obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
          have hx_r : QuadraticMap.polarBilin Q x0.1 r0.1.1 = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx0.1
          have hx_z1 : QuadraticMap.polarBilin Q x0.1 z₁.1 = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx0.2
          rw [hv_eq, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, map_add, map_add, map_smul, map_smul,
            smul_eq_mul, smul_eq_mul, hx_r, hx_z1, mul_zero, mul_zero, add_zero, zero_add]
          change QuadraticMap.polarBilin Q (W1p.subtype x0) w.1 = 0
          rw [hx0_eq]; exact hx ⟨w.1, w, hw, rfl⟩
        have hx0_0 : x0 = 0 := hW1p_nd.1 x0 hx_z
        exact Subtype.ext (by rw [← hx0_eq, hx0_0]; rfl)
      exact ⟨hsep, fun x hx => hsep x fun y => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hx y⟩
    exact ⟨W₁, W₂, k - 1, d - k - 1, hW1_le, hW1_dim, by omega, by omega, hW1_nd, hW2_perp, hW2_disj,
      hW2_dim, hW2_nd, Or.inr ⟨rfl, hd_even, hk3, rfl⟩⟩

theorem nondeg_bounds_of_large_orth (hPrimLit : PrimitiveLiterature) {p e d k n : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)]
    (he : 1 ≤ e) (hd5 : 5 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k < d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hOm : POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H)
    (hH_le : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    (Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k))
    (hΩ_sub : Ω_sub ⊆ NondegQuad Q k) (hne : Ω_sub.Nonempty)
    {G : Subgroup (Perm (Fin n))}
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    (hM : MatchesSubspaceAction h2 H (hH_le.trans (PGammaO_le_PGammaL Q)) k Ω_sub G)
    (hbig : g4Cutoff n < Nat.card (PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)) :
    24 ≤ d ∧ 4 * k + 10 ≤ d ∧
      Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ≤ 6 * n := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have he_lt : e < p ^ e := by have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le he; omega
  obtain ⟨hinv, eΩ, _, _⟩ := hM
  have hn_eq : n = Nat.card {W : SubspaceK K V k // W ∈ Ω_sub} := by
    rw [← Nat.card_congr eΩ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨W₀, hW₀⟩ := hne
  obtain ⟨W₁, W₂, k₁, m₂, hW1_le, hW1_dim, hk1_ge, hk1_le, hW1_nd, hW2_perp, hW2_disj, hW2_dim, hW2_nd, hm2_ge⟩ :=
    nondeg_orth_split hk2 h2k Q hQ W₀ (hΩ_sub hW₀)
  -- Step 2: Inject pairwise-orthogonal singular `r`-tuples in `W₂` into `Ω_sub` via `∏ orthEichler`!
  let b1 : Module.Basis (Fin k₁) K W₁ := (Module.finBasis K W₁).reindex (finCongr hW1_dim)
  obtain ⟨e1, he1⟩ := exists_dual_basis_bilin (QuadraticMap.polarBilin (Q.comp W₁.subtype)) hW1_nd b1
  let W1_in_W0 : Submodule K W₀.1 := W₁.comap W₀.1.subtype
  let R0_orth : Submodule K W₀.1 :=
    { carrier := {u | ∀ w ∈ W₁, QuadraticMap.polarBilin Q w u.1 = 0}
      add_mem' := fun hx hy w hw => by change QuadraticMap.polarBilin Q w (_ + _) = 0; rw [map_add, hx w hw, hy w hw, add_zero]
      zero_mem' := fun _ _ => map_zero _
      smul_mem' := fun c _ hx w hw => by change QuadraticMap.polarBilin Q w (c • _) = 0; rw [map_smul, smul_eq_mul, hx w hw, mul_zero] }
  have hW0_split : W1_in_W0 ⊔ R0_orth = ⊤ := by
    rw [eq_top_iff]; intro u _
    let w : W₁ := ∑ j : Fin k₁, QuadraticMap.polarBilin Q (b1 j).1 u.1 • e1 j
    have hw_in : (⟨w.1, hW1_le w.2⟩ : W₀.1) ∈ W1_in_W0 := w.2
    have hu_r : u - ⟨w.1, hW1_le w.2⟩ ∈ R0_orth := fun v hv => by
      have hv_eq : v = ∑ i : Fin k₁, (b1.repr ⟨v, hv⟩ i) • (b1 i).1 := by
        calc v = (∑ i, (b1.repr ⟨v, hv⟩ i) • b1 i).1 := congrArg Subtype.val (b1.sum_repr ⟨v, hv⟩).symm
          _ = _ := by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
      change QuadraticMap.polarBilin Q v (u.1 - w.1) = 0
      rw [hv_eq, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub]
      have hw_val : w.1 = ∑ j : Fin k₁, QuadraticMap.polarBilin Q (b1 j).1 u.1 • (e1 j).1 := by
        dsimp only [w]; rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
      have h1 : QuadraticMap.polarBilin Q (b1 i).1 w.1 = QuadraticMap.polarBilin Q (b1 i).1 u.1 := by
        rw [hw_val, map_sum]
        have hterm : ∀ j : Fin k₁, QuadraticMap.polarBilin Q (b1 i).1 (QuadraticMap.polarBilin Q (b1 j).1 u.1 • (e1 j).1) =
            if i = j then QuadraticMap.polarBilin Q (b1 i).1 u.1 else 0 := fun j => by
          have hij : QuadraticMap.polarBilin Q (b1 i).1 (e1 j).1 = if i = j then 1 else 0 := he1 i j
          rw [map_smul, smul_eq_mul, hij]; split_ifs <;> simp [*]
        simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [h1, sub_self, mul_zero]
    rw [show u = ⟨w.1, hW1_le w.2⟩ + (u - ⟨w.1, hW1_le w.2⟩) by abel]
    exact Submodule.add_mem_sup hw_in hu_r
  let Tuples (r : ℕ) := {x : Fin r → W₂ // (∀ a : Fin r, Q (x a).1 = 0) ∧ ∀ a b : Fin r, QuadraticMap.polarBilin Q (x a).1 (x b).1 = 0}
  have hinj_tuples : ∀ r : ℕ, r ≤ k₁ → Nat.card (Tuples r) ≤ n := by
    intro r hr
    have hex_g : ∀ x : Tuples r, ∃ g ∈ OmegaV K V Q,
        (∀ u ∈ R0_orth, g u.1 = u.1) ∧
        (∀ i : Fin k₁, g (b1 i).1 = (b1 i).1 + if h : i.1 < r then (x.1 ⟨i.1, h⟩).1 else 0) := fun x => by
      have hfold : ∀ m : ℕ, (hm : m ≤ r) →
          ∃ g ∈ OmegaV K V Q, (∀ j : Fin r, g (x.1 j).1 = (x.1 j).1) ∧
            (∀ u ∈ R0_orth, g u.1 = u.1) ∧
            (∀ i : Fin k₁, g (b1 i).1 = (b1 i).1 + if h : i.1 < m then (x.1 ⟨i.1, by omega⟩).1 else 0) := by
        intro m hm; induction m with
        | zero => exact ⟨1, (OmegaV K V Q).one_mem, fun _ => rfl, fun _ _ => rfl, fun _ => by simp⟩
        | succ m' ih =>
          obtain ⟨g, hgOm, hgx, hgr, hgb⟩ := ih (by omega)
          let idxR : Fin r := ⟨m', by omega⟩
          let idxK : Fin k₁ := ⟨m', by omega⟩
          have hQs : Q (x.1 idxR).1 = 0 := x.2.1 idxR
          have hse : QuadraticMap.polarBilin Q (x.1 idxR).1 (e1 idxK).1 = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hW2_perp _ (hW1_le (e1 idxK).2) _ (x.1 idxR).2
          let E := orthEichler Q (x.1 idxR).1 (e1 idxK).1 hQs hse
          have hEOm : E.toEquiv ∈ OmegaV K V Q := orthEichler_mem_OmegaV hPrimLit he hd5 Q hQ _ _ hQs hse
          refine ⟨E.toEquiv * g, (OmegaV K V Q).mul_mem hEOm hgOm, fun j => ?_, fun u hu => ?_, fun i => ?_⟩
          · rw [Perm.mul_apply, hgx j]; change E (x.1 j).1 = (x.1 j).1
            have h1 : QuadraticMap.polarBilin Q (x.1 j).1 (x.1 idxR).1 = 0 := x.2.2 j idxR
            have h2 : QuadraticMap.polarBilin Q (x.1 j).1 (e1 idxK).1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hW2_perp _ (hW1_le (e1 idxK).2) _ (x.1 j).2
            rw [orthEichler_apply_perp Q _ _ hQs hse h1, h2, zero_smul, add_zero]
          · rw [Perm.mul_apply, hgr u hu]; change E u.1 = u.1
            have h1 : QuadraticMap.polarBilin Q u.1 (x.1 idxR).1 = 0 := hW2_perp u.1 u.2 _ (x.1 idxR).2
            have h2 : QuadraticMap.polarBilin Q u.1 (e1 idxK).1 = 0 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hu (e1 idxK).1 (e1 idxK).2
            rw [orthEichler_apply_perp Q _ _ hQs hse h1, h2, zero_smul, add_zero]
          · rw [Perm.mul_apply, hgb i]
            change E ((b1 i).1 + if h : i.1 < m' then (x.1 ⟨i.1, by omega⟩).1 else 0) = _
            rw [map_add]
            have hE1 : E (b1 i).1 = (b1 i).1 + (if i = idxK then (1 : K) else 0) • (x.1 idxR).1 := by
              have hws : QuadraticMap.polarBilin Q (b1 i).1 (x.1 idxR).1 = 0 := hW2_perp _ (hW1_le (b1 i).2) _ (x.1 idxR).2
              rw [orthEichler_apply_perp Q _ _ hQs hse hws]
              exact congrArg ((b1 i).1 + · • (x.1 idxR).1) (he1 i idxK)
            have hE2 : E (if h : i.1 < m' then (x.1 ⟨i.1, by omega⟩).1 else 0) =
                if h : i.1 < m' then (x.1 ⟨i.1, by omega⟩).1 else 0 := by
              split_ifs with hi
              · have h1 : QuadraticMap.polarBilin Q (x.1 ⟨i.1, by omega⟩).1 (x.1 idxR).1 = 0 := x.2.2 ⟨i.1, by omega⟩ idxR
                have h2 : QuadraticMap.polarBilin Q (x.1 ⟨i.1, by omega⟩).1 (e1 idxK).1 = 0 := by
                  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
                  exact hW2_perp _ (hW1_le (e1 idxK).2) _ (x.1 ⟨i.1, by omega⟩).2
                rw [orthEichler_apply_perp Q _ _ hQs hse h1, h2, zero_smul, add_zero]
              · exact E.map_zero
            rw [hE1, hE2]
            by_cases hlt : i.1 < m'
            · have hne' : i ≠ idxK := fun h => by have := congrArg Fin.val h; simp only [idxK] at this; omega
              simp [hlt, hne', show i.1 < m' + 1 by omega]
            · by_cases heq : i.1 = m'
              · have hi_eq : i = idxK := Fin.ext heq; subst hi_eq; simp [idxK, idxR]
              · have hne' : i ≠ idxK := fun h => heq (congrArg Fin.val h)
                simp [hlt, hne', show ¬ i.1 < m' + 1 by omega]
      obtain ⟨g, hgOm, -, hgr, hgb⟩ := hfold r le_rfl
      exact ⟨g, hgOm, hgr, hgb⟩
    let toΩ : Tuples r → {W : SubspaceK K V k // W ∈ Ω_sub} := fun x =>
      let g := Classical.choose (hex_g x)
      let hgOm := (Classical.choose_spec (hex_g x)).1
      let hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hgOm)
      let π := projHom K V ⟨g, hgGL⟩
      have hπH : π ∈ H := hOm ⟨g, hgOm, fun v hv => ⟨fun h0 => hv (g.injective (h0.trans (GammaL_map_zero K V hgGL).symm)), rfl⟩⟩
      ⟨subspaceActHom K V h2 k ⟨π, (hH_le.trans (PGammaO_le_PGammaL Q)) hπH⟩ W₀,
        (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hπH)) W₀).1 hW₀⟩
    have hinj : Function.Injective toΩ := fun x₁ x₂ h => by
      have hW : (toΩ x₁).1.1 = (toΩ x₂).1.1 := congrArg (fun W => W.1.1) h
      apply Subtype.ext; funext iR
      let i : Fin k₁ := ⟨iR.1, lt_of_lt_of_le iR.2 hr⟩
      let g₁ := Classical.choose (hex_g x₁)
      have hg1 : g₁ ∈ OmegaV K V Q ∧ (∀ u ∈ R0_orth, g₁ u.1 = u.1) ∧
          (∀ i : Fin k₁, g₁ (b1 i).1 = (b1 i).1 + if h : i.1 < r then (x₁.1 ⟨i.1, h⟩).1 else 0) :=
        Classical.choose_spec (hex_g x₁)
      let g₂ := Classical.choose (hex_g x₂)
      have hg2 : g₂ ∈ OmegaV K V Q ∧ (∀ u ∈ R0_orth, g₂ u.1 = u.1) ∧
          (∀ i : Fin k₁, g₂ (b1 i).1 = (b1 i).1 + if h : i.1 < r then (x₂.1 ⟨i.1, h⟩).1 else 0) :=
        Classical.choose_spec (hex_g x₂)
      have hGL1 : g₁ ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg1.1)
      have hGL2 : g₂ ∈ GammaL K V := GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg2.1)
      have hto1 : (toΩ x₁).1.1 = gammaMapSubspace ⟨g₁, hGL1⟩ W₀.1 :=
        subspaceActHom_apply h2 k ⟨g₁, hGL1⟩ W₀
      have hto2 : (toΩ x₂).1.1 = gammaMapSubspace ⟨g₂, hGL2⟩ W₀.1 :=
        subspaceActHom_apply h2 k ⟨g₂, hGL2⟩ W₀
      have hmem1 : (b1 i).1 + (x₁.1 iR).1 ∈ (toΩ x₁).1.1 := by
        rw [hto1, mem_gammaMapSubspace, ← show g₁ (b1 i).1 = (b1 i).1 + (x₁.1 iR).1 from by simpa [i, iR.2] using hg1.2.2 i]
        show g₁⁻¹ (g₁ (b1 i).1) ∈ W₀.1
        rw [perm_inv_apply_self]; exact hW1_le (b1 i).2
      rw [hW, hto2, mem_gammaMapSubspace] at hmem1
      obtain ⟨L₂, hL₂, -⟩ := PhaseC_HA.OmegaV_le_GOV Q hg2.1
      obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Submodule.mem_sup.1 (hW0_split.symm ▸ Submodule.mem_top :
        (⟨g₂⁻¹ ((b1 i).1 + (x₁.1 iR).1), hmem1⟩ : W₀.1) ∈ W1_in_W0 ⊔ R0_orth)
      set c := b1.repr ⟨u₁.1, hu₁⟩
      have hval : (b1 i).1 + (x₁.1 iR).1 =
          ((∑ j : Fin k₁, c j • (b1 j).1) + u₂.1) +
            ∑ j : Fin k₁, c j • (if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0) := by
        have hu : g₂⁻¹ ((b1 i).1 + (x₁.1 iR).1) = (∑ j : Fin k₁, c j • (b1 j).1) + u₂.1 := by
          have h1 : g₂⁻¹ ((b1 i).1 + (x₁.1 iR).1) = u₁.1 + u₂.1 := congrArg Subtype.val hu12.symm
          have h2 : u₁.1 = ∑ j : Fin k₁, c j • (b1 j).1 := by
            calc u₁.1 = (∑ j, c j • b1 j).1 := congrArg Subtype.val (b1.sum_repr ⟨u₁.1, hu₁⟩).symm
              _ = _ := by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
          rw [h1, h2]
        calc (b1 i).1 + (x₁.1 iR).1 = g₂ (g₂⁻¹ ((b1 i).1 + (x₁.1 iR).1)) := (g₂.apply_symm_apply _).symm
          _ = L₂ ((∑ j : Fin k₁, c j • (b1 j).1) + u₂.1) := by rw [hu, hL₂]; rfl
          _ = (∑ j : Fin k₁, c j • L₂ (b1 j).1) + L₂ u₂.1 := by
                rw [map_add, map_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => map_smul L₂ _ _
          _ = (∑ j : Fin k₁, c j • ((b1 j).1 + if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0)) + u₂.1 := by
                rw [show L₂ u₂.1 = g₂ u₂.1 from by rw [hL₂]; rfl, hg2.2.1 u₂ hu₂]
                congr 1; exact Finset.sum_congr rfl fun j _ => by
                  rw [show L₂ (b1 j).1 = g₂ (b1 j).1 from by rw [hL₂]; rfl, hg2.2.2 j]
          _ = _ := by
                have : ∑ j : Fin k₁, c j • ((b1 j).1 + if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0) =
                    (∑ j : Fin k₁, c j • (b1 j).1) + ∑ j : Fin k₁, c j • (if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0) := by
                  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => smul_add _ _ _
                rw [this]; abel
      have hW0_diff : (b1 i).1 - ((∑ j : Fin k₁, c j • (b1 j).1) + u₂.1) ∈ W₀.1 :=
        W₀.1.sub_mem (hW1_le (b1 i).2) (W₀.1.add_mem (Submodule.sum_mem _ fun j _ => W₀.1.smul_mem _ (hW1_le (b1 j).2)) u₂.2)
      have hW2_diff : (∑ j : Fin k₁, c j • (if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0)) - (x₁.1 iR).1 ∈ W₂ :=
        W₂.sub_mem (Submodule.sum_mem _ fun j _ => W₂.smul_mem _ (by split_ifs with hj; exact (x₂.1 ⟨j.1, hj⟩).2; exact W₂.zero_mem)) (x₁.1 iR).2
      have hEq_diff : (b1 i).1 - ((∑ j : Fin k₁, c j • (b1 j).1) + u₂.1) =
          (∑ j : Fin k₁, c j • (if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0)) - (x₁.1 iR).1 :=
        sub_eq_sub_iff_add_eq_add.2 (by rw [hval, add_comm])
      have hzero : (b1 i).1 - ((∑ j : Fin k₁, c j • (b1 j).1) + u₂.1) = 0 :=
        (Submodule.disjoint_def.1 hW2_disj) _ hW0_diff (hEq_diff.symm ▸ hW2_diff)
      have hu2_in_W1 : u₂.1 ∈ W₁ := by
        have h1 : u₂.1 = (b1 i).1 - ∑ j : Fin k₁, c j • (b1 j).1 := by
          have := sub_eq_zero.1 hzero; linear_combination -this
        rw [h1]; exact W₁.sub_mem (b1 i).2 (Submodule.sum_mem _ fun j _ => W₁.smul_mem _ (b1 j).2)
      have hu2_0 : u₂.1 = 0 := congrArg Subtype.val (hW1_nd.1 ⟨u₂.1, hu2_in_W1⟩ fun v => by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hu₂ v.1 v.2)
      have hc_eq : ∀ j : Fin k₁, c j = if j = i then 1 else 0 := by
        have hbi : b1 i = ∑ j : Fin k₁, c j • b1 j := Subtype.ext (by
          have := sub_eq_zero.1 hzero; rw [hu2_0, add_zero] at this
          rw [Submodule.coe_sum]
          simpa using this)
        intro j; have := congrArg (fun w => b1.repr w j) hbi; simpa [b1.repr_self, Finsupp.single_apply, eq_comm] using this.symm
      have hzero2 := hEq_diff ▸ hzero
      have hx_eq : (x₁.1 iR).1 = (x₂.1 iR).1 := by
        have h1 := (sub_eq_zero.1 hzero2).symm
        rw [Finset.sum_eq_single i] at h1
        · simpa [hc_eq, i, iR.2] using h1
        · intro j _ hj; simp [hc_eq j, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact Subtype.ext hx_eq
    rw [hn_eq]; exact Nat.card_le_card_of_injective toΩ hinj
  -- Step 3: Count pairwise-orthogonal singular `r`-tuples in `W₂` (`dim W₂ = m₂`) via depth-0 `card_quad_perp_sing_ge`!
  have hcard_tup : ∀ r : ℕ, 2 * r + 1 ≤ m₂ →
      (∏ j : Fin r, (p ^ e) ^ (m₂ - j.1 - 2)) ≤ Nat.card (Tuples r) := by
    intro r hr; induction r with
    | zero =>
      simp only [Fin.prod_univ_zero]
      exact Nat.card_pos_iff.2 ⟨⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩, inferInstance⟩
    | succ r' ih =>
      rw [Fin.prod_univ_castSucc]
      let _ : Fintype (Tuples r') := Fintype.ofFinite _
      let _ : Fintype (Tuples (r' + 1)) := Fintype.ofFinite _
      have hfib : ∀ x : Tuples r',
          (p ^ e) ^ (m₂ - r' - 2) ≤
            Nat.card {v : W₂ // Q v.1 = 0 ∧ ∀ a : Fin r', QuadraticMap.polarBilin Q (x.1 a).1 v.1 = 0} := fun x => by
        have h := card_quad_perp_sing_ge (Q.comp W₂.subtype) hW2_nd (by rw [hW2_dim]; omega) x.1 x.2.1 x.2.2
        rwa [hW2_dim, hK] at h
      let emb : (Σ x : Tuples r', {v : W₂ // Q v.1 = 0 ∧ ∀ a : Fin r', QuadraticMap.polarBilin Q (x.1 a).1 v.1 = 0}) →
          Tuples (r' + 1) := fun ⟨x, v⟩ =>
        ⟨Fin.snoc x.1 v.1, fun a => Fin.lastCases (by simp [v.2.1]) (fun a' => by simp [x.2.1 a']) a, fun a b => by
          refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, v.2.1]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact v.2.2 b'
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact v.2.2 a'
          · simp only [Fin.snoc_castSucc]; exact x.2.2 a' b'⟩
      have hinj : Function.Injective emb := by
        rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ h; have hval := congrArg Subtype.val h
        have hx : x₁ = x₂ := Subtype.ext (funext fun i => by have := congrFun hval i.castSucc; simpa [emb] using this)
        subst hx
        have hv : v₁ = v₂ := Subtype.ext (by have := congrFun hval (Fin.last r'); simpa [emb] using this)
        rw [hv]
      have hle := Nat.card_le_card_of_injective emb hinj
      rw [Nat.card_eq_fintype_card (α := Σ _ : Tuples r', _), Fintype.card_sigma] at hle
      calc (∏ j : Fin r', (p ^ e) ^ (m₂ - j.1 - 2)) * (p ^ e) ^ (m₂ - r' - 2)
          ≤ Nat.card (Tuples r') * (p ^ e) ^ (m₂ - r' - 2) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = ∑ _x : Tuples r', (p ^ e) ^ (m₂ - r' - 2) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ ∑ x : Tuples r', Fintype.card {v : W₂ // Q v.1 = 0 ∧ ∀ a : Fin r', QuadraticMap.polarBilin Q (x.1 a).1 v.1 = 0} :=
              Finset.sum_le_sum fun x _ => by
                rw [← Nat.card_eq_fintype_card (α := {v : W₂ // Q v.1 = 0 ∧ ∀ a : Fin r', QuadraticMap.polarBilin Q (x.1 a).1 v.1 = 0})]
                exact hfib x
        _ ≤ Nat.card (Tuples (r' + 1)) := hle
  -- Also handle `m₂ = 4` (`(x₀, c • x₀) ∈ Tuples 2`, giving `(q - 1) * q^3 ≤ n`)!
  have hm2_3 : 3 ≤ m₂ := by rcases hm2_ge with ⟨rfl, _⟩ | ⟨rfl, _, hk3, _⟩ <;> omega
  have hord := card_PGammaO_le he (by omega) Q hQ
  have hbound_exp : ∀ E : ℕ, (p ^ e) ^ E ≤ n → 16 * E < d * (d + 1) / 2 + 1 := fun E hE => by
    by_contra hge; push Not at hge
    have hlo : (p ^ e) ^ (16 * E) < g4Cutoff n := by
      unfold g4Cutoff; rw [mul_comm 16, pow_mul]
      have h1 : (p ^ e) ^ E < 6 * n := lt_of_le_of_lt hE (by have : 0 < n := Nat.lt_of_lt_of_le (pow_pos (by omega) E) hE; omega)
      exact Nat.pow_lt_pow_left h1 (by norm_num)
    have hup : Nat.card (PGammaO K V Q) < (p ^ e) ^ (d * (d + 1) / 2 + 1) :=
      calc Nat.card (PGammaO K V Q) ≤ e * (p ^ e) ^ (d * (d + 1) / 2) := hord
        _ < p ^ e * (p ^ e) ^ (d * (d + 1) / 2) := Nat.mul_lt_mul_of_pos_right he_lt (pow_pos (by omega) _)
        _ = (p ^ e) ^ (d * (d + 1) / 2 + 1) := (pow_succ' _ _).symm
    exact absurd (lt_trans (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hge) hlo) hbig) (not_lt_of_ge hup.le)
  -- First rule out `m₂ ≤ 4` (`m₂ = 3` only at `d = 5`; `m₂ = 4` only at `d ≤ 8`):
  have hm2_ge5 : 5 ≤ m₂ := by
    by_contra hlt4
    have hm2_cases : m₂ = 3 ∨ m₂ = 4 := by omega
    rcases hm2_cases with hm3 | hm4
    · -- `m₂ = 3` implies `d = 5` (since if `m₂ = d - k - 1`, `Even d ∧ 3 ≤ k ∧ 2k < d` forces `d ≥ 8`, so `m₂ ≥ 4`!).
      have hd5_eq : d = 5 := by rcases hm2_ge with ⟨h1, _⟩ | ⟨h1, ⟨t, ht⟩, hk3, _⟩ <;> omega
      have h1 := (hcard_tup 1 (by omega)).trans (hinj_tuples 1 (by omega))
      simp only [Fin.prod_univ_one, Fin.val_zero, Nat.sub_zero, hm3] at h1
      have := hbound_exp 1 h1; subst hd5_eq; omega
    · -- `m₂ = 4` implies `d ≤ 8`; `Tuples 2` has `≥ (q - 1) * q^3 ≥ q^3` elements via `(x₀, c • x₀)`!
      have hd8 : d ≤ 8 := by rcases hm2_ge with ⟨h1, _⟩ | ⟨h1, ⟨t, ht⟩, hk3, _⟩ <;> omega
      have hS_W2 := PhaseC_HA.card_quad_eq_c_ge (Q.comp W₂.subtype) hW2_nd (by omega) (0 : K)
      rw [hW2_dim, hm4, hK] at hS_W2
      let φ2 : {w : W₂ // w ≠ 0 ∧ Q w.1 = 0} × K → Tuples 2 := fun ⟨w, c⟩ =>
        ⟨![w.1, c • w.1], fun a => by fin_cases a; exact w.2.2; simp [QuadraticMap.map_smul, w.2.2],
         fun a b => by
           have hww : QuadraticMap.polarBilin Q w.1.1 w.1.1 = 0 := by
             rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, w.2.2, smul_zero]
           fin_cases a <;> fin_cases b <;> simp [hww]⟩
      have hinj2 : Function.Injective φ2 := by
        rintro ⟨w₁, c₁⟩ ⟨w₂, c₂⟩ h
        have h0 : w₁.1 = w₂.1 := by have := congrFun (congrArg Subtype.val h) 0; simpa [φ2] using this
        have hw : w₁ = w₂ := Subtype.ext h0; subst hw
        have h1 : c₁ • w₁.1 = c₂ • w₁.1 := by have := congrFun (congrArg Subtype.val h) 1; simpa [φ2] using this
        have hc : c₁ = c₂ := sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h1, sub_self])).resolve_right w₁.2.1)
        rw [hc]
      have hcard2 : (p ^ e) ^ 3 ≤ n := by
        have hle := (Nat.card_le_card_of_injective φ2 hinj2).trans (hinj_tuples 2 (by omega))
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := K), hK] at hle
        have hq1 : 1 ≤ p ^ e - 1 := by omega
        calc (p ^ e) ^ 3 = (1 * (p ^ e) ^ 2) * p ^ e := by ring
          _ ≤ ((p ^ e - 1) * (p ^ e) ^ 2) * p ^ e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq1)
          _ ≤ Nat.card {w : W₂ // w ≠ 0 ∧ Q w.1 = 0} * p ^ e := Nat.mul_le_mul_right _ hS_W2
          _ ≤ n := hle
      have h48 := hbound_exp 3 hcard2
      have h72 : d * (d + 1) ≤ 72 := by nlinarith
      omega
  -- Now `5 ≤ m₂`! Take `r := min k₁ ((m₂ - 1) / 2)` (`2 ≤ r`, `2 * r + 1 ≤ m₂`, `r ≤ k₁`)!
  let r : ℕ := min k₁ ((m₂ - 1) / 2)
  have hr2 : 2 ≤ r := by simp only [r]; omega
  have hr_k1 : r ≤ k₁ := min_le_left _ _
  have hr_m2 : 2 * r + 1 ≤ m₂ := by have := min_le_right k₁ ((m₂ - 1) / 2); omega
  have hsum_exp : ∑ j : Fin r, (m₂ - j.1 - 2) = r * (2 * m₂ - r - 3) / 2 := by
    have h2' : 2 * ∑ j : Fin r, (m₂ - j.1 - 2) = r * (2 * m₂ - r - 3) := by
      have hsum_id : 2 * ∑ j : Fin r, j.1 = r * (r - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x), mul_comm]; exact Finset.sum_range_id_mul_two r
      have hsub : ∑ j : Fin r, (m₂ - j.1 - 2) + ∑ j : Fin r, j.1 = r * (m₂ - 2) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin r, (m₂ - j.1 - 2 + j.1) = ∑ _j : Fin r, (m₂ - 2) := Finset.sum_congr rfl fun j _ => by omega
          _ = r * (m₂ - 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      zify [show 2 ≤ m₂ by omega, show r ≤ 2 * m₂ by omega, show 3 ≤ 2 * m₂ - r by omega, show 1 ≤ r by omega] at hsum_id hsub ⊢
      linarith
    omega
  have hn_ge : (p ^ e) ^ (r * (2 * m₂ - r - 3) / 2) ≤ n := by
    rw [← hsum_exp, ← Finset.prod_pow_eq_pow_sum]
    exact (hcard_tup r hr_m2).trans (hinj_tuples r hr_k1)
  have hexp_lt := hbound_exp (r * (2 * m₂ - r - 3) / 2) hn_ge
  have hrm : 8 * r * (2 * m₂ - r - 3) ≤ d * (d + 1) / 2 + 8 := by
    have h1 : 2 * (r * (2 * m₂ - r - 3) / 2) + 1 ≥ r * (2 * m₂ - r - 3) := by omega
    have h2 : 8 * (2 * (r * (2 * m₂ - r - 3) / 2)) = 16 * (r * (2 * m₂ - r - 3) / 2) := by ring
    have h3 : 8 * (r * (2 * m₂ - r - 3)) = 8 * r * (2 * m₂ - r - 3) := by ring
    omega
  obtain ⟨hd24, h4k10, h2d_nd⟩ := orth_nondeg_arith hd5 hk2 h2k hk1_ge hk1_le hm2_ge5 hm2_ge hrm
  have hS_le : Nat.card {P : ℙ K V // Q P.rep = 0} ≤ 6 * n := by
    have hS_PG : Nat.card {P : ℙ K V // Q P.rep = 0} ≤ Nat.card (ℙ K V) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hPG : Nat.card (ℙ K V) ≤ (p ^ e) ^ d := by rw [← hK]; exact card_PG_le_pow
    have h2d_r : 2 * d ≤ r * (2 * m₂ - r - 3) := h2d_nd
    have hexp : d ≤ r * (2 * m₂ - r - 3) / 2 := by omega
    exact hS_PG.trans (hPG.trans ((Nat.pow_le_pow_right (by omega) hexp).trans
      (hn_ge.trans (Nat.le_mul_of_pos_left n (by norm_num)))))
  exact ⟨hd24, h4k10, hS_le⟩

end G4NondegBoundsOrth

end GaloisGroups.E2E.Primitive

