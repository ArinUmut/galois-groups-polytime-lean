import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.GraphGeometry

set_option autoImplicit false

/-!
# Normalizer of A_c ? 1 in GL(A ? B) via J(c, 3) (PhaseC_HA/F3Alt/NormAlt.lean)
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open scoped TensorProduct
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section NormAlt

/-! ### Section 5: Normalizer of `A_c ⊗ 1` in `GL(A ⊗ B)` via `J(c, 3)` (`7 ≤ c`, no `AutAlternating`) -/

private lemma threeCycle_mk {c : ℕ} {x y z : Fin c} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (Equiv.swap x z * Equiv.swap x y).IsThreeCycle :=
  Equiv.Perm.isThreeCycle_swap_mul_swap_same hxz hxy hyz.symm

private lemma threeCycle_support {c : ℕ} {x y z : Fin c} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (Equiv.swap x z * Equiv.swap x y).support = {x, y, z} := by
  ext t; simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : t = x
  · subst h1; simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  · by_cases h2 : t = y
    · subst h2; simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
    · by_cases h3 : t = z
      · subst h3; simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      · simp [Equiv.swap_apply_def, h1, h2, h3]

private lemma threeCycle_elim {c : ℕ} {g : Perm (Fin c)} (hg : g.IsThreeCycle) :
    ∃ x y z : Fin c, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ g = Equiv.swap x z * Equiv.swap x y := by
  have hne : g.support.Nonempty := Finset.card_pos.1 (by rw [hg.card_support]; omega)
  obtain ⟨x, hx⟩ := hne
  have hnodup := hg.nodup_iff_mem_support.2 hx
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hnodup
  have hsupp := hg.support_eq_iff_mem_support.2 hx
  have hord : g ^ 3 = 1 := by rw [← hg.orderOf, pow_orderOf_eq_one]
  have hg3 : ∀ t, g (g (g t)) = t := fun t => by
    have := congrArg (fun f : Perm (Fin c) => f t) hord
    simpa [pow_succ, Equiv.Perm.mul_apply] using this
  have hxy : x ≠ g x := hnodup.1.1
  have hxz : x ≠ g (g x) := hnodup.1.2
  have hyz : g x ≠ g (g x) := hnodup.2.1
  refine ⟨x, g x, g (g x), hxy, hxz, hyz, ?_⟩
  ext t
  by_cases h1 : t = x
  · subst h1; simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  · by_cases h2 : t = g x
    · subst h2; simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
    · by_cases h3 : t = g (g x)
      · subst h3; rw [hg3]; simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      · have hfix : g t = t := Equiv.Perm.notMem_support.1 (by rw [hsupp]; simp [h1, h2, h3])
        rw [hfix]; simp [Equiv.swap_apply_def, h1, h2, h3]

private lemma threeCycle_conj {c : ℕ} {g : Perm (Fin c)} (π : Perm (Fin c)) (hg : g.IsThreeCycle) :
    (π * g * π⁻¹).IsThreeCycle := by
  rw [Equiv.Perm.IsThreeCycle, Equiv.Perm.cycleType_conj]; exact hg

private lemma finrank_rTensor_range {p b : ℕ} [Fact p.Prime]
    {A : Type*} [AddCommGroup A] [Module (ZMod p) A] [Module.Finite (ZMod p) A]
    (fA : A →ₗ[ZMod p] A) :
    Module.finrank (ZMod p) (LinearMap.range (fA.rTensor (Fin b → ZMod p))) =
      b * Module.finrank (ZMod p) (LinearMap.range fA) := by
  let B := Fin b → ZMod p
  let eAB : A ⊗[ZMod p] B ≃ₗ[ZMod p] (Fin b → A) :=
    TensorProduct.piScalarRight (ZMod p) (ZMod p) A (Fin b)
  have heAB_tmul : ∀ (a : A) (w : B) (k : Fin b), eAB (a ⊗ₜ[ZMod p] w) k = w k • a :=
    fun a w k => rfl
  have hmem : ∀ v : Fin b → A,
      v ∈ Submodule.map eAB.toLinearMap (LinearMap.range (fA.rTensor B)) ↔
        ∀ k : Fin b, v k ∈ LinearMap.range fA := by
    intro v; simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩ k
      induction t using TensorProduct.inductionOn with
      | tmul a w =>
        refine ⟨w k • a, ?_⟩
        rw [map_smul, LinearMap.rTensor_tmul]; exact (heAB_tmul (fA a) w k).symm
      | add t₁ t₂ ih1 ih2 =>
        rw [map_add, map_add, Pi.add_apply]
        obtain ⟨a₁, ha₁⟩ := ih1; obtain ⟨a₂, ha₂⟩ := ih2
        exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂]⟩
    · intro hv
      let pre : Fin b → A := fun k => (hv k).choose
      have hpre : ∀ k, fA (pre k) = v k := fun k => (hv k).choose_spec
      refine ⟨fA.rTensor B (∑ k : Fin b, pre k ⊗ₜ[ZMod p] Pi.single k 1), ⟨_, rfl⟩, ?_⟩
      ext k
      rw [map_sum, map_sum, Finset.sum_apply]
      have hterm : ∀ j : Fin b,
          eAB (fA (pre j) ⊗ₜ[ZMod p] Pi.single j 1) k = if k = j then v j else 0 := fun j => by
        rw [heAB_tmul, hpre j, Pi.single_apply]
        by_cases hkj : k = j <;> simp [hkj]
      simp [LinearMap.rTensor_tmul, hterm]
  let eRange : Submodule.map eAB.toLinearMap (LinearMap.range (fA.rTensor B)) ≃ₗ[ZMod p]
      (Fin b → LinearMap.range fA) :=
    { toFun := fun v k => ⟨v.1 k, (hmem v.1).1 v.2 k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun k => (w k).1, (hmem _).2 fun k => (w k).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← LinearEquiv.finrank_map_eq eAB, LinearEquiv.finrank_eq eRange, Module.finrank_pi_fintype]
  simp [Finset.sum_const]

private lemma deletedPermLinear_faithful {p c : ℕ} [Fact p.Prime] (hc : 5 ≤ c) :
    Function.Injective (fun σ : Perm (Fin c) => (deletedPermLinear (ZMod p) c σ).toLinearMap) := by
  intro σ τ h
  refine Equiv.ext fun i => ?_
  by_contra hne
  have hcard : ({i, σ⁻¹ (τ i), τ⁻¹ (σ i)}ᶜ : Finset (Fin c)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have := congrArg Finset.card he; rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin] at this
    have hle3 : ({i, σ⁻¹ (τ i), τ⁻¹ (σ i)} : Finset (Fin c)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := σ⁻¹ (τ i)) (b := τ⁻¹ (σ i)); omega)
    omega
  obtain ⟨j, hj⟩ := hcard
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  have hval := congrArg (fun f => f (delBasisElt p c i j)) h
  change deletedPermLinear (ZMod p) c σ (delBasisElt p c i j) =
    deletedPermLinear (ZMod p) c τ (delBasisElt p c i j) at hval
  rw [deletedPermLinear_delBasisElt, deletedPermLinear_delBasisElt] at hval
  have hsub : delBasisElt p c (σ i) (σ j) - delBasisElt p c (τ i) (τ j) = 0 := sub_eq_zero.2 hval
  change Submodule.Quotient.mk _ = (0 : DeletedPermModule (ZMod p) c) at hsub
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hsub
  obtain ⟨r, hr⟩ := hsub
  have h5 : ({σ i, σ j, τ i, τ j}ᶜ : Finset (Fin c)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he
    have := congrArg Finset.card he; rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin] at this
    have h1 := Finset.card_insert_le (σ i) {σ j, τ i, τ j}
    have h2 := Finset.card_insert_le (σ j) {τ i, τ j}
    have h3 := Finset.card_le_two (a := τ i) (b := τ j)
    omega
  obtain ⟨z, hz⟩ := h5; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hzr := congrFun hr z
  have hr0 : r = 0 := by simpa [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2] using hzr.symm
  have hsi_ne_sj : σ i ≠ σ j := σ.injective.ne (Ne.symm hj.1)
  have hsi_ne_tj : σ i ≠ τ j := fun he => hj.2.2 (τ.injective (by simpa using he.symm))
  have hir := congrFun hr (σ i)
  rw [hr0] at hir; simp [hsi_ne_sj, hne, hsi_ne_tj] at hir

/-- Rank of `((deletedPermLinear σ - id) ⊗ id_B)`: `= 2 * b` for a 3-cycle, and `≥ 3 * b` for any
non-identity order-3 permutation that is NOT a 3-cycle (`7 ≤ c`). -/
private lemma del_sub_id_rank_threeCycle {p b c : ℕ} [Fact p.Prime] (hc : 7 ≤ c)
    {σ : Perm (Fin c)} (h3 : σ.IsThreeCycle) :
    Module.finrank (ZMod p) (LinearMap.range
      (((deletedPermLinear (ZMod p) c σ).toLinearMap - LinearMap.id).rTensor (Fin b → ZMod p))) = 2 * b := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := threeCycle_elim h3
  set g : Perm (Fin c) := Equiv.swap x z * Equiv.swap x y
  have hgx : g x = y := by simp [g, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have hgy : g y = z := by simp [g, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have hgz : g z = x := by simp [g, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have hg_fix : ∀ k : Fin c, k ≠ x → k ≠ y → k ≠ z → g k = k := fun k h1 h2 h3 => by
    simp [g, Equiv.swap_apply_def, h1, h2, h3]
  let A := DeletedPermModule (ZMod p) c
  let B := Fin b → ZMod p
  let fA : A →ₗ[ZMod p] A := (deletedPermLinear (ZMod p) c g).toLinearMap - LinearMap.id
  let u₁ : A := delBasisElt p c y x
  let u₂ : A := delBasisElt p c z y
  -- Step 1: `range fA = span {u₁, u₂}` and `{u₁, u₂}` is linearly independent, so `finrank (range fA) = 2`!
  have hspan_le : LinearMap.range fA ≤ Submodule.span (ZMod p) ({u₁, u₂} : Set A) := by
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ Submodule.span (ZMod p) {delBasisElt p c i j | (i : Fin c) (j : Fin c)} := by
      rw [delBasisElt_span (by omega)]; trivial
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, j, rfl⟩ := hw
      have hpoint : ∀ k : Fin c,
          (Submodule.Quotient.mk ⟨fun t => (if t = g k then (1 : ZMod p) else 0) - if t = k then 1 else 0, by
            simp [sumZeroSubmodule, Finset.sum_sub_distrib]⟩ : A) ∈ Submodule.span (ZMod p) ({u₁, u₂} : Set A) := by
        intro k
        by_cases hkx : k = x
        · subst hkx; rw [hgx]; exact Submodule.subset_span (Or.inl rfl)
        · by_cases hky : k = y
          · subst hky; rw [hgy]; exact Submodule.subset_span (Or.inr rfl)
          · by_cases hkz : k = z
            · subst k; rw [hgz]
              have hsum : delBasisElt p c x z = -(u₁ + u₂) := by
                change Submodule.Quotient.mk _ = -(Submodule.Quotient.mk _ + Submodule.Quotient.mk _)
                rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq, Submodule.mem_comap]
                refine ⟨0, funext fun t => ?_⟩
                simp only [Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_add, Submodule.coe_subtype,
                  Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
              rw [show Submodule.Quotient.mk _ = delBasisElt p c x z from rfl, hsum]
              exact Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl)))
            · rw [hg_fix k hkx hky hkz]
              convert Submodule.zero_mem _; change Submodule.Quotient.mk _ = Submodule.Quotient.mk 0
              rw [Submodule.Quotient.eq, Submodule.mem_comap]; refine ⟨0, funext fun t => by simp⟩
      have hdecomp : fA (delBasisElt p c i j) = delBasisElt p c (g i) i - delBasisElt p c (g j) j := by
        change deletedPermLinear (ZMod p) c g (delBasisElt p c i j) - delBasisElt p c i j = _
        rw [deletedPermLinear_delBasisElt]
        change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = Submodule.Quotient.mk _ - Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq, Submodule.mem_comap]
        refine ⟨0, funext fun t => ?_⟩; simp; ring
      rw [hdecomp]; exact Submodule.sub_mem _ (hpoint i) (hpoint j)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  have hw₀_ex : ∃ w₀ : Fin c, w₀ ≠ x ∧ w₀ ≠ y ∧ w₀ ≠ z := by
    have : ({x, y, z}ᶜ : Finset (Fin c)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he
      have := congrArg Finset.card he; rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin] at this
      have h1 := Finset.card_insert_le x {y, z}; have h2 := Finset.card_le_two (a := y) (b := z); omega
    obtain ⟨w₀, hw₀⟩ := this; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₀
    exact ⟨w₀, hw₀.1, hw₀.2.1, hw₀.2.2⟩
  obtain ⟨w₀, hw₀x, hw₀y, hw₀z⟩ := hw₀_ex
  have hu₁_mem : u₁ ∈ LinearMap.range fA := ⟨delBasisElt p c x w₀, by
    change deletedPermLinear (ZMod p) c g (delBasisElt p c x w₀) - delBasisElt p c x w₀ = u₁
    rw [deletedPermLinear_delBasisElt, hgx, hg_fix w₀ hw₀x hw₀y hw₀z]
    change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq, Submodule.mem_comap]
    refine ⟨0, funext fun t => by simp⟩⟩
  have hu₂_mem : u₂ ∈ LinearMap.range fA := ⟨delBasisElt p c y w₀, by
    change deletedPermLinear (ZMod p) c g (delBasisElt p c y w₀) - delBasisElt p c y w₀ = u₂
    rw [deletedPermLinear_delBasisElt, hgy, hg_fix w₀ hw₀x hw₀y hw₀z]
    change Submodule.Quotient.mk _ - Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq, Submodule.mem_comap]
    refine ⟨0, funext fun t => by simp⟩⟩
  have hrange_eq : LinearMap.range fA = Submodule.span (ZMod p) ({u₁, u₂} : Set A) :=
    le_antisymm hspan_le (Submodule.span_le.2 (by rintro _ (rfl | rfl) <;> assumption))
  have hind2 : LinearIndependent (ZMod p) (fun k : Fin 2 => if k = 0 then u₁ else u₂) := by
    rw [Fintype.linearIndependent_iff]; intro coef hsum
    have h0 : coef 0 • u₁ + coef 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hsum
    change Submodule.Quotient.mk _ = (0 : A) at h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    obtain ⟨r, hr⟩ := h0
    have hr0 : r = 0 := by have := congrFun hr w₀; simpa [hw₀x, hw₀y, hw₀z] using this.symm
    have hcx : coef 0 = 0 := by have := congrFun hr x; rw [hr0] at this; simpa [hxy, hxz, hyz] using this
    have hcz : coef 1 = 0 := by have := congrFun hr z; rw [hr0] at this; simpa [hxy, hxz, hyz, hxz.symm, hyz.symm] using this
    intro k; fin_cases k <;> assumption
  have hrfA : Module.finrank (ZMod p) (LinearMap.range fA) = 2 := by
    rw [hrange_eq, show ({u₁, u₂} : Set A) = Set.range (fun k : Fin 2 => if k = 0 then u₁ else u₂) by
      ext a; simp [Fin.exists_fin_two, eq_comm]]
    rw [finrank_span_eq_card hind2, Fintype.card_fin]
  rw [finrank_rTensor_range fA, hrfA, mul_comm]

private lemma del_sub_id_rank_not_threeCycle {p b c : ℕ} [Fact p.Prime] (hc : 7 ≤ c)
    {σ : Perm (Fin c)} (hord : σ ^ 3 = 1) (hne1 : σ ≠ 1) (hnot : ¬ σ.IsThreeCycle) :
    3 * b ≤ Module.finrank (ZMod p) (LinearMap.range
      (((deletedPermLinear (ZMod p) c σ).toLinearMap - LinearMap.id).rTensor (Fin b → ZMod p))) := by
  classical
  -- `σ` has order 3 and is not a 3-cycle, so `σ` has at least two disjoint 3-cycles `{a₁, b₁, c₁}` and `{a₂, b₂, c₂}`!
  have hex1 : ∃ a₁ : Fin c, σ a₁ ≠ a₁ := by
    by_contra hall; push_neg at hall; exact hne1 (Equiv.ext hall)
  obtain ⟨a₁, ha₁⟩ := hex1
  have hσ3 : ∀ x, σ (σ (σ x)) = x := fun x => by
    have := congrArg (fun f : Perm (Fin c) => f x) hord
    simpa [pow_succ, Equiv.Perm.mul_apply] using this
  have hdist1 : a₁ ≠ σ a₁ ∧ a₁ ≠ σ (σ a₁) ∧ σ a₁ ≠ σ (σ a₁) := by
    refine ⟨ha₁.symm, fun h => ha₁ ?_, fun h => ha₁ (σ.injective h.symm)⟩
    have := congrArg σ h; rw [hσ3] at this; exact this
  have hex2 : ∃ a₂ : Fin c, σ a₂ ≠ a₂ ∧ a₂ ≠ a₁ ∧ a₂ ≠ σ a₁ ∧ a₂ ≠ σ (σ a₁) := by
    by_contra hall; push Not at hall
    apply hnot
    have hσ_eq : σ = Equiv.swap a₁ (σ (σ a₁)) * Equiv.swap a₁ (σ a₁) := by
      ext x
      by_cases h1 : x = a₁
      · subst h1; simp [Equiv.swap_apply_def, hdist1.1, hdist1.2.1, hdist1.2.2,
          hdist1.1.symm, hdist1.2.1.symm, hdist1.2.2.symm]
      · by_cases h2 : x = σ a₁
        · subst h2; simp [Equiv.swap_apply_def, hdist1.1, hdist1.2.1, hdist1.2.2,
            hdist1.1.symm, hdist1.2.1.symm, hdist1.2.2.symm]
        · by_cases h3 : x = σ (σ a₁)
          · subst h3; rw [hσ3]; simp [Equiv.swap_apply_def, hdist1.1, hdist1.2.1, hdist1.2.2,
              hdist1.1.symm, hdist1.2.1.symm, hdist1.2.2.symm]
          · have hfix : σ x = x := by
              by_contra hne; exact h3 (hall x hne h1 h2)
            rw [hfix]; simp [Equiv.swap_apply_def, h1, h2, h3]
    rw [hσ_eq]; exact threeCycle_mk hdist1.1 hdist1.2.1 hdist1.2.2
  obtain ⟨a₂, ha₂, ha₂1, ha₂2, ha₂3⟩ := hex2
  have hdist2 : a₂ ≠ σ a₂ ∧ a₂ ≠ σ (σ a₂) ∧ σ a₂ ≠ σ (σ a₂) := by
    refine ⟨ha₂.symm, fun h => ha₂ ?_, fun h => ha₂ (σ.injective h.symm)⟩
    have := congrArg σ h; rw [hσ3] at this; exact this
  have hdisj : ({a₁, σ a₁, σ (σ a₁)} : Finset (Fin c)) ∩ {a₂, σ a₂, σ (σ a₂)} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx.1 with rfl | rfl | rfl <;> rcases hx.2 with h | h | h
    · exact ha₂1 h.symm
    · exact ha₂3 (by rw [← hσ3 a₂, ← h])
    · exact ha₂2 (by rw [← hσ3 a₂, ← congrArg σ h])
    · exact ha₂2 h.symm
    · exact ha₂1 (σ.injective h.symm)
    · exact ha₂3 (by rw [← hσ3 a₂, ← congrArg σ h])
    · exact ha₂3 h.symm
    · exact ha₂2 (σ.injective h.symm)
    · exact ha₂1 (σ.injective (σ.injective h.symm))
  -- Pick a 7th index `w₀` outside the 6 elements of the two 3-cycles (`c ≥ 7`)!
  have hw₀_ex : ∃ w₀ : Fin c, w₀ ∉ ({a₁, σ a₁, σ (σ a₁), a₂, σ a₂, σ (σ a₂)} : Finset (Fin c)) := by
    have : ({a₁, σ a₁, σ (σ a₁), a₂, σ a₂, σ (σ a₂)}ᶜ : Finset (Fin c)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he
      have := congrArg Finset.card he; rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin] at this
      have h1 := Finset.card_insert_le a₁ {σ a₁, σ (σ a₁), a₂, σ a₂, σ (σ a₂)}
      have h2 := Finset.card_insert_le (σ a₁) {σ (σ a₁), a₂, σ a₂, σ (σ a₂)}
      have h3 := Finset.card_insert_le (σ (σ a₁)) {a₂, σ a₂, σ (σ a₂)}
      have h4 := Finset.card_insert_le a₂ {σ a₂, σ (σ a₂)}
      have h5 := Finset.card_le_two (a := σ a₂) (b := σ (σ a₂))
      omega
    obtain ⟨w₀, hw₀⟩ := this; exact ⟨w₀, Finset.mem_compl.1 hw₀⟩
  obtain ⟨w₀, hw₀⟩ := hw₀_ex
  -- Define 3 elements of `range fA`: `fA (delBasisElt a₁ a₂)`, `fA (delBasisElt (σ a₁) a₂)`, `fA (delBasisElt a₁ (σ a₂))`,
  -- Wait: even cleaner: `v_1 = fA (delBasisElt a₁ (σ a₁)) = (e_{σ a₁} - e_{a₁}) - (e_{σ^2 a₁} - e_{σ a₁})`,
  -- `v_2 = fA (delBasisElt (σ a₁) (σ^2 a₁))`, `v_3 = fA (delBasisElt a₂ (σ a₂))`!
  -- Wait: `fA (delBasisElt x y) = (e_{σ x} - e_x) - (e_{σ y} - e_y)`!
  -- Take `v₁ = fA (delBasisElt a₁ (σ a₁))` (supported on cycle 1: `a₁ ↦ -1, σ a₁ ↦ 2, σ² a₁ ↦ -1`),
  -- `v₂ = fA (delBasisElt a₂ (σ a₂))` (supported on cycle 2),
  -- `v₃ = fA (delBasisElt a₁ a₂)` (at `a₁ ↦ -1, σ a₁ ↦ 1, a₂ ↦ 1, σ a₂ ↦ -1`)!
  -- Check linear independence of `{v₁, v₂, v₃}` modulo constants (evaluating at `w₀` forces `r = 0`,
  -- then at `σ² a₁` gives `-c₁ = 0`, at `σ² a₂` gives `-c₂ = 0`, at `a₁` gives `-c₃ = 0` — WORKS FOR ALL PRIMES `p` INCLUDING `p = 2, 3`!!)!
  let A := DeletedPermModule (ZMod p) c
  let B := Fin b → ZMod p
  let fA : A →ₗ[ZMod p] A := (deletedPermLinear (ZMod p) c σ).toLinearMap - LinearMap.id
  let v : Fin 3 → A := ![fA (delBasisElt p c a₁ (σ a₁)), fA (delBasisElt p c a₂ (σ a₂)), fA (delBasisElt p c a₁ a₂)]
  have hv_mem : ∀ k : Fin 3, v k ∈ LinearMap.range fA := fun k => by fin_cases k <;> exact ⟨_, rfl⟩
  have hind3 : LinearIndependent (ZMod p) v := by
    rw [Fintype.linearIndependent_iff]; intro coef hsum
    have h0 : coef 0 • v 0 + coef 1 • v 1 + coef 2 • v 2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hf_mk : ∀ x y : Fin c, fA (delBasisElt p c x y) =
        Submodule.Quotient.mk ⟨fun t =>
          ((if t = σ x then (1 : ZMod p) else 0) - if t = σ y then 1 else 0) -
          ((if t = x then 1 else 0) - if t = y then 1 else 0), by
            simp [sumZeroSubmodule, Finset.sum_sub_distrib]⟩ := fun x y => by
      change deletedPermLinear (ZMod p) c σ (delBasisElt p c x y) - delBasisElt p c x y = _
      rw [deletedPermLinear_delBasisElt]; rfl
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, hf_mk] at h0
    change Submodule.Quotient.mk _ = (0 : A) at h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
    obtain ⟨r, hr⟩ := h0
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw₀
    have hnot : ∀ x ∈ ({a₁, σ a₁, σ (σ a₁)} : Finset (Fin c)), ∀ y ∈ ({a₂, σ a₂, σ (σ a₂)} : Finset (Fin c)), x ≠ y := by
      intro x hx y hy hxy; subst hxy
      have : x ∈ ({a₁, σ a₁, σ (σ a₁)} : Finset (Fin c)) ∩ {a₂, σ a₂, σ (σ a₂)} := Finset.mem_inter.2 ⟨hx, hy⟩
      rw [hdisj] at this; exact Finset.notMem_empty x this
    have hr0 : r = 0 := by
      have := congrFun hr w₀
      simpa [hw₀.1, hw₀.2.1, hw₀.2.2.1, hw₀.2.2.2.1, hw₀.2.2.2.2.1, hw₀.2.2.2.2.2] using this.symm
    have hc0 : coef 0 = 0 := by
      have := congrFun hr (σ (σ a₁)); rw [hr0] at this
      have hne2 : σ (σ a₁) ≠ a₂ ∧ σ (σ a₁) ≠ σ a₂ ∧ σ (σ a₁) ≠ σ (σ a₂) :=
        ⟨hnot _ (by simp) _ (by simp), hnot _ (by simp) _ (by simp), hnot _ (by simp) _ (by simp)⟩
      simpa [hdist1.1.symm, hdist1.2.1.symm, hdist1.2.2.symm, hne2.1, hne2.2.1, hne2.2.2] using this
    have hc1 : coef 1 = 0 := by
      have := congrFun hr (σ (σ a₂)); rw [hr0] at this
      have hne1 : σ (σ a₂) ≠ a₁ ∧ σ (σ a₂) ≠ σ a₁ ∧ σ (σ a₂) ≠ σ (σ a₁) :=
        ⟨(hnot _ (by simp) _ (by simp)).symm, (hnot _ (by simp) _ (by simp)).symm, (hnot _ (by simp) _ (by simp)).symm⟩
      simpa [hdist2.1.symm, hdist2.2.1.symm, hdist2.2.2.symm, hne1.1, hne1.2.1, hne1.2.2] using this
    have hc2 : coef 2 = 0 := by
      have := congrFun hr a₁; rw [hr0, hc0, hc1] at this
      have hne2 : a₁ ≠ a₂ ∧ a₁ ≠ σ a₂ := ⟨hnot _ (by simp) _ (by simp), hnot _ (by simp) _ (by simp)⟩
      simpa [hdist1.1, hne2.1, hne2.2] using this
    intro k; fin_cases k <;> assumption
  have hrfA : 3 ≤ Module.finrank (ZMod p) (LinearMap.range fA) := by
    have hsub : Submodule.span (ZMod p) (Set.range v) ≤ LinearMap.range fA :=
      Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hv_mem k)
    have h1 := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hind3, Fintype.card_fin] at h1; exact h1
  rw [finrank_rTensor_range fA, mul_comm 3 b]
  exact Nat.mul_le_mul_left b hrfA

/-- Every automorphism of `alternatingGroup (Fin c)` (`7 ≤ c`) preserving 3-cycles is conjugation
by a permutation `π : Perm (Fin c)` (proved directly via `GaloisGroups.johnson_aut_induced` on `J(c, 3)`). -/
private lemma perm_of_preserves_threeCycles {c : ℕ} (hc : 7 ≤ c)
    (ψ : alternatingGroup (Fin c) ≃* alternatingGroup (Fin c))
    (h3 : ∀ g : alternatingGroup (Fin c), g.1.IsThreeCycle → (ψ g).1.IsThreeCycle) :
    ∃ π : Perm (Fin c), ∀ g : alternatingGroup (Fin c), (ψ g).1 = π * g.1 * π⁻¹ := by
  classical
  -- Helper: two 3-cycles `x, y` with `y ∉ {x, x⁻¹}` have `|supp x ∩ supp y| = 2 ↔ (x * y)^2 = 1 ∨ (x * y⁻¹)^2 = 1`!
  have h3_supp_card : ∀ (g : Perm (Fin c)), g.IsThreeCycle → g.support.card = 3 := fun g hg => hg.card_support
  have h3_of_triple : ∀ (S : {T : Finset (Fin c) // T.card = 3}),
      ∃ g : alternatingGroup (Fin c), g.1.IsThreeCycle ∧ g.1.support = S.1 := by
    intro S
    obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.1 S.2
    let g : Perm (Fin c) := Equiv.swap x z * Equiv.swap x y
    have hg3 : g.IsThreeCycle := threeCycle_mk hxy hxz hyz
    exact ⟨⟨g, Equiv.Perm.mem_alternatingGroup.2 hg3.sign⟩, hg3,
      (threeCycle_support hxy hxz hyz).trans hS.symm⟩
  have hsame_supp : ∀ {g₁ g₂ : Perm (Fin c)}, g₁.IsThreeCycle → g₂.IsThreeCycle →
      g₁.support = g₂.support → g₂ = g₁ ∨ g₂ = g₁⁻¹ := by
    intro g₁ g₂ h1 h2 hsupp
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := threeCycle_elim h1
    have hsupp1 : (Equiv.swap x z * Equiv.swap x y).support = {x, y, z} :=
      threeCycle_support hxy hxz hyz
    have hx_mem : x ∈ g₂.support := by rw [← hsupp, hsupp1]; simp
    have hgx_mem : g₂ x ∈ g₂.support := Equiv.Perm.apply_mem_support.2 hx_mem
    rw [← hsupp, hsupp1] at hgx_mem
    have hgx_ne : g₂ x ≠ x := Equiv.Perm.mem_support.1 hx_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hgx_mem
    have hord2 : g₂ ^ 3 = 1 := by rw [← h2.orderOf, pow_orderOf_eq_one]
    have hg3_2 : ∀ t, g₂ (g₂ (g₂ t)) = t := fun t => by
      have := congrArg (fun f : Perm (Fin c) => f t) hord2; simpa [pow_succ, Equiv.Perm.mul_apply] using this
    have hfix_out : ∀ t, t ≠ x → t ≠ y → t ≠ z → g₂ t = t := fun t h1 h2 h3 => by
      by_contra hne; have : t ∈ g₂.support := Equiv.Perm.mem_support.2 hne
      rw [← hsupp, hsupp1] at this; simp [h1, h2, h3] at this
    rcases hgx_mem with h | h | h
    · exact absurd h hgx_ne
    · left
      have hgy : g₂ y = z := by
        have hm : g₂ y ∈ ({x, y, z} : Finset (Fin c)) := by
          rw [← hsupp1, hsupp]; exact Equiv.Perm.apply_mem_support.2 (by rw [← hsupp, hsupp1]; simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h' | h'
        · exfalso; have := hg3_2 x; rw [h, h', h] at this; exact hxy this.symm
        · exact absurd (g₂.injective (h'.trans h.symm)) hxy.symm
        · exact h'
      have hgz : g₂ z = x := by rw [← hgy, ← h, hg3_2]
      ext t
      by_cases h1 : t = x; · subst h1; simp [h, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      by_cases h2 : t = y; · subst h2; simp [hgy, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      by_cases h3 : t = z; · subst h3; simp [hgz, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      rw [hfix_out t h1 h2 h3]; simp [Equiv.swap_apply_def, h1, h2, h3]
    · right
      have hgz : g₂ z = y := by
        have hm : g₂ z ∈ ({x, y, z} : Finset (Fin c)) := by
          rw [← hsupp1, hsupp]; exact Equiv.Perm.apply_mem_support.2 (by rw [← hsupp, hsupp1]; simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h' | h' | h'
        · exfalso; have := hg3_2 x; rw [h, h', h] at this; exact hxz this.symm
        · exact h'
        · exact absurd (g₂.injective (h'.trans h.symm)) hxz.symm
      have hgy : g₂ y = x := by rw [← hgz, ← h, hg3_2]
      ext t; rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
      by_cases h1 : t = x; · subst h1; simp [h, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      by_cases h2 : t = y; · subst h2; simp [hgy, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      by_cases h3 : t = z; · subst h3; simp [hgz, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      rw [hfix_out t h1 h2 h3]; simp [Equiv.swap_apply_def, h1, h2, h3]
  -- Define `φJ : J(Fin c, 3) → J(Fin c, 3)` sending `S` to `supp(ψ(g_S))`.
  let φJFun : {T : Finset (Fin c) // T.card = 3} → {T : Finset (Fin c) // T.card = 3} := fun S =>
    let g := (h3_of_triple S).choose
    ⟨(ψ g).1.support, (h3 g (h3_of_triple S).choose_spec.1).card_support⟩
  have hφJ_eq : ∀ (g : alternatingGroup (Fin c)) (hg : g.1.IsThreeCycle)
      (S : {T : Finset (Fin c) // T.card = 3}), g.1.support = S.1 → (φJFun S).1 = (ψ g).1.support := by
    intro g hg S hS
    dsimp only [φJFun]
    set g₀ := (h3_of_triple S).choose
    have hg₀ : g₀.1.IsThreeCycle := (h3_of_triple S).choose_spec.1
    have hS₀ : g₀.1.support = S.1 := (h3_of_triple S).choose_spec.2
    rcases hsame_supp hg₀ hg (hS₀.trans hS.symm) with h | h
    · have : g = g₀ := Subtype.ext h; rw [this]
    · have : g = g₀⁻¹ := Subtype.ext h; rw [this, map_inv, Subgroup.coe_inv, Equiv.Perm.support_inv]
  have hφJ_inj : Function.Injective φJFun := by
    intro S₁ S₂ h12
    set g₁ := (h3_of_triple S₁).choose
    have hg₁ : g₁.1.IsThreeCycle := (h3_of_triple S₁).choose_spec.1
    have hS₁ : g₁.1.support = S₁.1 := (h3_of_triple S₁).choose_spec.2
    set g₂ := (h3_of_triple S₂).choose
    have hg₂ : g₂.1.IsThreeCycle := (h3_of_triple S₂).choose_spec.1
    have hS₂ : g₂.1.support = S₂.1 := (h3_of_triple S₂).choose_spec.2
    have hsupp : (ψ g₁).1.support = (ψ g₂).1.support := congrArg Subtype.val h12
    rcases hsame_supp (h3 g₁ hg₁) (h3 g₂ hg₂) hsupp with h | h
    · have heq : g₂ = g₁ := ψ.injective (Subtype.ext h)
      exact Subtype.ext (hS₁.symm.trans (by rw [← heq, hS₂]))
    · have heq : g₂ = g₁⁻¹ := ψ.injective (Subtype.ext (by rw [map_inv, Subgroup.coe_inv]; exact h))
      exact Subtype.ext (hS₁.symm.trans (by rw [← Equiv.Perm.support_inv g₁.1, ← Subgroup.coe_inv, ← heq, hS₂]))
  -- Adjacency in `J(Fin c, 3)` (`|S₁ ∩ S₂| = 2`) iff `g₁ ≠ g₂, g₁ ≠ g₂⁻¹` and `(g₁ * g₂)^2 = 1 ∨ (g₁ * g₂⁻¹)^2 = 1`!
  have hJ3_adj : ∀ {g₁ g₂ : Perm (Fin c)} (h1 : g₁.IsThreeCycle) (h2 : g₂.IsThreeCycle),
      (g₁.support ∩ g₂.support).card = 2 ↔
        (g₁ ≠ g₂ ∧ g₁ ≠ g₂⁻¹ ∧ ((g₁ * g₂) ^ 2 = 1 ∨ (g₁ * g₂⁻¹) ^ 2 = 1)) := by
    intro g₁ g₂ h1 h2
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := threeCycle_elim h1
    have hsupp1 : (Equiv.swap x z * Equiv.swap x y).support = {x, y, z} :=
      threeCycle_support hxy hxz hyz
    set g₁ := Equiv.swap x z * Equiv.swap x y
    have hne_of_card2 : (g₁.support ∩ g₂.support).card = 2 → g₁ ≠ g₂ ∧ g₁ ≠ g₂⁻¹ := by
      intro hc2; constructor <;> (intro h; rw [h] at hc2; simp [h2.card_support] at hc2)
    constructor
    · intro hc2
      refine ⟨(hne_of_card2 hc2).1, (hne_of_card2 hc2).2, ?_⟩
      obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.1 hc2
      have ha1 : a ∈ ({x, y, z} : Finset (Fin c)) := by rw [← hsupp1]; exact (Finset.mem_inter.1 (hab_eq ▸ Finset.mem_insert_self a {b})).1
      have hb1 : b ∈ ({x, y, z} : Finset (Fin c)) := by rw [← hsupp1]; exact (Finset.mem_inter.1 (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
      have ha2 : a ∈ g₂.support := (Finset.mem_inter.1 (hab_eq ▸ Finset.mem_insert_self a {b})).2
      have hb2 : b ∈ g₂.support := (Finset.mem_inter.1 (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
      have hcard_d1 : (g₁.support \ {a, b}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (by rw [← hab_eq]; exact Finset.inter_subset_left), hsupp1,
          Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz, Finset.card_pair hab]
      have hcard_d2 : (g₂.support \ {a, b}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 (by rw [← hab_eq]; exact Finset.inter_subset_right),
          h2.card_support, Finset.card_pair hab]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hcard_d1
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard_d2
      have hu1 : g₁.support = {a, b, u} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ht; by_cases ht2 : t = a ∨ t = b
          · rcases ht2 with rfl | rfl <;> simp
          · push Not at ht2; have : t ∈ g₁.support \ {a, b} := Finset.mem_sdiff.2 ⟨ht, by simp [ht2.1, ht2.2]⟩
            rw [hu, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
        · rintro (rfl | rfl | rfl)
          · exact hsupp1.symm ▸ ha1
          · exact hsupp1.symm ▸ hb1
          · exact (Finset.mem_sdiff.1 (hu ▸ Finset.mem_singleton_self t)).1
      have hw2 : g₂.support = {a, b, w} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ht; by_cases ht2 : t = a ∨ t = b
          · rcases ht2 with rfl | rfl <;> simp
          · push Not at ht2; have : t ∈ g₂.support \ {a, b} := Finset.mem_sdiff.2 ⟨ht, by simp [ht2.1, ht2.2]⟩
            rw [hw, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
        · rintro (rfl | rfl | rfl)
          · exact ha2
          · exact hb2
          · exact (Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self t)).1
      have hau : a ≠ u := fun h => by subst h; exact (Finset.mem_sdiff.1 (hu ▸ Finset.mem_singleton_self a)).2 (by simp)
      have hbu : b ≠ u := fun h => by subst h; exact (Finset.mem_sdiff.1 (hu ▸ Finset.mem_singleton_self b)).2 (by simp)
      have haw : a ≠ w := fun h => by subst h; exact (Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self a)).2 (by simp)
      have hbw : b ≠ w := fun h => by subst h; exact (Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self b)).2 (by simp)
      have huw : u ≠ w := fun h => by
        subst h
        have : u ∈ g₁.support ∩ g₂.support := Finset.mem_inter.2 ⟨by rw [hu1]; simp, by rw [hw2]; simp⟩
        rw [hab_eq] at this; simp [hau.symm, hbu.symm] at this
      have hg1_3 : g₁.IsThreeCycle := threeCycle_mk hxy hxz hyz
      have hc1_3 : (Equiv.swap a u * Equiv.swap a b).IsThreeCycle := threeCycle_mk hab hau hbu
      have hc2_3 : (Equiv.swap a w * Equiv.swap a b).IsThreeCycle := threeCycle_mk hab haw hbw
      have hs1_eq : (Equiv.swap a u * Equiv.swap a b).support = g₁.support :=
        (threeCycle_support hab hau hbu).trans hu1.symm
      have hs2_eq : (Equiv.swap a w * Equiv.swap a b).support = g₂.support :=
        (threeCycle_support hab haw hbw).trans hw2.symm
      have hsq_check : ((Equiv.swap a u * Equiv.swap a b) * (Equiv.swap a w * Equiv.swap a b)) ^ 2 = 1 := by
        rw [sq]; ext t
        by_cases h1 : t = a; · subst h1; simp [Equiv.swap_apply_def, hab, hau, hbu, haw, hbw, huw, hab.symm, hau.symm, hbu.symm, haw.symm, hbw.symm, huw.symm]
        by_cases h2 : t = b; · subst h2; simp [Equiv.swap_apply_def, hab, hau, hbu, haw, hbw, huw, hab.symm, hau.symm, hbu.symm, haw.symm, hbw.symm, huw.symm]
        by_cases h3 : t = u; · subst h3; simp [Equiv.swap_apply_def, hab, hau, hbu, haw, hbw, huw, hab.symm, hau.symm, hbu.symm, haw.symm, hbw.symm, huw.symm]
        by_cases h4 : t = w; · subst h4; simp [Equiv.swap_apply_def, hab, hau, hbu, haw, hbw, huw, hab.symm, hau.symm, hbu.symm, haw.symm, hbw.symm, huw.symm]
        simp [Equiv.swap_apply_def, h1, h2, h3, h4]
      have hsq_check2 : ((Equiv.swap a u * Equiv.swap a b)⁻¹ * (Equiv.swap a w * Equiv.swap a b)⁻¹) ^ 2 = 1 := by
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, sq]; ext t
        by_cases h1 : t = a; · subst h1; simp [Equiv.swap_apply_def, hab, hau, hbu, haw, hbw, huw, hab.symm, hau.symm, hbu.symm, haw.symm, hbw.symm, huw.symm]
        by_cases h2 : t = b; · subst h2; simp [Equiv.swap_apply_def, hab, hau, hbu, haw, hbw, huw, hab.symm, hau.symm, hbu.symm, haw.symm, hbw.symm, huw.symm]
        by_cases h3 : t = u; · subst h3; simp [Equiv.swap_apply_def, hab, hau, hbu, haw, hbw, huw, hab.symm, hau.symm, hbu.symm, haw.symm, hbw.symm, huw.symm]
        by_cases h4 : t = w; · subst h4; simp [Equiv.swap_apply_def, hab, hau, hbu, haw, hbw, huw, hab.symm, hau.symm, hbu.symm, haw.symm, hbw.symm, huw.symm]
        simp [Equiv.swap_apply_def, h1, h2, h3, h4]
      rcases hsame_supp hc1_3 hg1_3 hs1_eq with hg1_eq | hg1_eq <;> rcases hsame_supp hc2_3 h2 hs2_eq with hg2_eq | hg2_eq
      · rw [hg1_eq, hg2_eq]; exact Or.inl hsq_check
      · rw [hg1_eq, hg2_eq]; exact Or.inr (by simpa using hsq_check)
      · rw [hg1_eq, hg2_eq]; exact Or.inr hsq_check2
      · rw [hg1_eq, hg2_eq]; exact Or.inl (by simpa using hsq_check2)
    · rintro ⟨hne1, hne2, hsq⟩
      -- If `|supp g₁ ∩ supp g₂| ∈ {0, 1, 3}`, then neither `(g₁ * g₂)^2 = 1` nor `(g₁ * g₂⁻¹)^2 = 1`!
      have hle3 : (g₁.support ∩ g₂.support).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans h2.card_support.le
      by_contra hne2_c
      have hcases : (g₁.support ∩ g₂.support).card = 0 ∨ (g₁.support ∩ g₂.support).card = 1 ∨
          (g₁.support ∩ g₂.support).card = 3 := by omega
      have hnot_sq : ∀ (h : Perm (Fin c)), h.IsThreeCycle → (g₁.support ∩ h.support).card ≤ 1 → (g₁ * h) ^ 2 ≠ 1 := by
        intro h hh hle hsq1
        have hgh2 : ∀ t, g₁ (h (g₁ (h t))) = t := fun t => by
          have := congrArg (fun f : Perm (Fin c) => f t) hsq1; simpa [sq, Equiv.Perm.mul_apply] using this
        have h3_1 : g₁ ^ 3 = 1 := by rw [← (threeCycle_mk hxy hxz hyz).orderOf, pow_orderOf_eq_one]
        have hg1_3 : ∀ t, g₁ (g₁ (g₁ t)) = t := fun t => by
          have := congrArg (fun f : Perm (Fin c) => f t) h3_1; simpa [pow_succ, Equiv.Perm.mul_apply] using this
        have hex_a : ∃ a ∈ g₁.support, a ∉ h.support ∧ g₁ a ∉ h.support := by
          by_contra hno; push Not at hno
          have hcard2 : 2 ≤ (g₁.support \ h.support).card := by
            have := Finset.card_sdiff_add_card_inter g₁.support h.support
            have hcs : g₁.support.card = 3 := by
              rw [hsupp1, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
            omega
          obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < (g₁.support \ h.support).card)
          rw [Finset.mem_sdiff] at hp hq
          have hp_g : g₁ p ∈ h.support := hno p hp.1 hp.2
          have hq_g : g₁ q ∈ h.support := hno q hq.1 hq.2
          have hpg_mem : g₁ p ∈ g₁.support ∩ h.support := Finset.mem_inter.2 ⟨Equiv.Perm.apply_mem_support.2 hp.1, hp_g⟩
          have hqg_mem : g₁ q ∈ g₁.support ∩ h.support := Finset.mem_inter.2 ⟨Equiv.Perm.apply_mem_support.2 hq.1, hq_g⟩
          have : 2 ≤ (g₁.support ∩ h.support).card := by
            have hsub : ({g₁ p, g₁ q} : Finset (Fin c)) ⊆ g₁.support ∩ h.support := by
              intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub; rw [Finset.card_pair (g₁.injective.ne hpq)] at this; exact this
          omega
        obtain ⟨a, ha1, ha_nh, hga_nh⟩ := hex_a
        have hha : h a = a := Equiv.Perm.notMem_support.1 ha_nh
        have hhga : h (g₁ a) = g₁ a := Equiv.Perm.notMem_support.1 hga_nh
        have h2a := hgh2 a; rw [hha, hhga] at h2a
        have ha_eq : g₁ a = a := by have := congrArg g₁ h2a; rw [hg1_3] at this; exact this.symm
        exact Equiv.Perm.mem_support.1 ha1 ha_eq
      rcases hcases with hc0 | hc1 | hc3
      · rcases hsq with h | h
        · exact hnot_sq g₂ h2 (by omega) h
        · exact hnot_sq g₂⁻¹ h2.inv (by simpa using (by omega : (g₁.support ∩ g₂.support).card ≤ 1)) h
      · rcases hsq with h | h
        · exact hnot_sq g₂ h2 (by omega) h
        · exact hnot_sq g₂⁻¹ h2.inv (by simpa using (by omega : (g₁.support ∩ g₂.support).card ≤ 1)) h
      · have hsupp_eq : g₁.support = g₂.support := by
          have hsub1 : g₁.support ∩ g₂.support = g₁.support := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hc3, hsupp1, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz])
          have hsub2 : g₁.support ∩ g₂.support = g₂.support := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hc3, h2.card_support])
          exact hsub1.symm.trans hsub2
        rcases hsame_supp (threeCycle_mk hxy hxz hyz) h2 hsupp_eq with h | h
        · exact hne1 h.symm
        · exact hne2 (by rw [h, inv_inv])
  let φJ : johnsonGraph (Fin c) 3 ≃g johnsonGraph (Fin c) 3 :=
    { toEquiv := Equiv.ofBijective φJFun (Finite.injective_iff_bijective.1 hφJ_inj)
      map_rel_iff' := fun {S₁ S₂} => by
        set g₁ := (h3_of_triple S₁).choose
        have hg₁ : g₁.1.IsThreeCycle := (h3_of_triple S₁).choose_spec.1
        have hS₁ : g₁.1.support = S₁.1 := (h3_of_triple S₁).choose_spec.2
        set g₂ := (h3_of_triple S₂).choose
        have hg₂ : g₂.1.IsThreeCycle := (h3_of_triple S₂).choose_spec.1
        have hS₂ : g₂.1.support = S₂.1 := (h3_of_triple S₂).choose_spec.2
        have hiff : ∀ a b : ℕ, (a + 1 = 3 ↔ b + 1 = 3) ↔ (a = 2 ↔ b = 2) := fun a b => by omega
        simp only [johnsonGraph_adj_iff, Equiv.ofBijective_apply, JAdj, (φJFun S₁).2, (φJFun S₂).2,
          S₁.2, S₂.2, true_and]
        rw [hiff]
        rw [hφJ_eq g₁ hg₁ S₁ hS₁, hφJ_eq g₂ hg₂ S₂ hS₂, ← hS₁, ← hS₂,
          hJ3_adj (h3 g₁ hg₁) (h3 g₂ hg₂), hJ3_adj hg₁ hg₂]
        have hinj : ∀ a b : alternatingGroup (Fin c), (ψ a).1 = (ψ b).1 ↔ a.1 = b.1 := fun a b =>
          ⟨fun h => congrArg Subtype.val (ψ.injective (Subtype.ext h)), fun h => by rw [Subtype.ext h]⟩
        have hsq_iff : ∀ a b : alternatingGroup (Fin c),
            ((ψ a).1 * (ψ b).1) ^ 2 = 1 ↔ (a.1 * b.1) ^ 2 = 1 := fun a b => by
          have h1' : ((ψ a).1 * (ψ b).1) ^ 2 = (ψ ((a * b) ^ 2)).1 := by simp [map_pow, map_mul]
          have h2' : (ψ ((a * b) ^ 2)).1 = 1 ↔ ψ ((a * b) ^ 2) = ψ 1 := by simp [Subtype.ext_iff]
          have h3' : (a.1 * b.1) ^ 2 = 1 ↔ (a * b) ^ 2 = 1 := by simp [Subtype.ext_iff]
          rw [h1', h2', h3']; exact ψ.injective.eq_iff
        simp only [← Subgroup.coe_inv, ← map_inv, ne_eq, hinj, hsq_iff] }
  obtain ⟨π, hπ⟩ := GaloisGroups.johnson_aut_induced (by norm_num : 0 < 3)
    (by rw [Fintype.card_fin]; omega : 2 * 3 < Fintype.card (Fin c)) φJ
  let conjπ : alternatingGroup (Fin c) ≃* alternatingGroup (Fin c) :=
    { toFun := fun g => ⟨π⁻¹ * g.1 * π, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.1 g.2]
        simp⟩
      invFun := fun g => ⟨π * g.1 * π⁻¹, by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.1 g.2]
        simp⟩
      left_inv := fun g => Subtype.ext (by group)
      right_inv := fun g => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by change π⁻¹ * (a.1 * b.1) * π = (π⁻¹ * a.1 * π) * (π⁻¹ * b.1 * π); group) }
  let ψ' := ψ.trans conjπ
  have hψ'_supp : ∀ (g : alternatingGroup (Fin c)), g.1.IsThreeCycle → (ψ' g).1 = g.1 ∨ (ψ' g).1 = g.1⁻¹ := by
    intro g hg
    let S : {T : Finset (Fin c) // T.card = 3} := ⟨g.1.support, hg.card_support⟩
    have h1 := hπ S
    have h2 : (φJ S).1 = (ψ g).1.support := hφJ_eq g hg S rfl
    rw [h2] at h1
    have hsupp_eq : (ψ' g).1.support = g.1.support := by
      ext t; simp only [ψ', conjπ, MulEquiv.trans_apply, Equiv.Perm.mem_support]
      change (π⁻¹ * (ψ g).1 * π) t ≠ t ↔ g.1 t ≠ t
      have hmem : π t ∈ (ψ g).1.support ↔ t ∈ g.1.support := by
        rw [h1, Finset.mem_map]; simp [S]
      have h1' : (π⁻¹ * (ψ g).1 * π) t ≠ t ↔ (ψ g).1 (π t) ≠ π t := by
        simp [Equiv.Perm.mul_apply, Equiv.symm_apply_eq]
      rw [h1', ← Equiv.Perm.mem_support, ← Equiv.Perm.mem_support]; exact hmem
    have hg' : (ψ' g).1.IsThreeCycle := by
      simpa [ψ', conjπ] using threeCycle_conj π⁻¹ (h3 g hg)
    exact hsame_supp hg hg' hsupp_eq.symm
  have hψ'_id_3 : ∀ (g : alternatingGroup (Fin c)), g.1.IsThreeCycle → (ψ' g).1 = g.1 := by
    intro g hg
    rcases hψ'_supp g hg with h | h
    · exact h
    · exfalso
      obtain ⟨x, y, z, hxy, hxz, hyz, hg_eq⟩ := threeCycle_elim hg
      have hw_ex : ∃ w : Fin c, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
        have : ({x, y, z}ᶜ : Finset (Fin c)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he
          have := congrArg Finset.card he; rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin] at this
          have h1 := Finset.card_insert_le x {y, z}; have h2 := Finset.card_le_two (a := y) (b := z); omega
        obtain ⟨w, hw⟩ := this; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
      obtain ⟨w, hwx, hwy, hwz⟩ := hw_ex
      let kPerm : Perm (Fin c) := Equiv.swap x y * Equiv.swap x w
      have hk3 : kPerm.IsThreeCycle := threeCycle_mk hwx.symm hxy hwy
      let k : alternatingGroup (Fin c) := ⟨kPerm, Equiv.Perm.mem_alternatingGroup.2 hk3.sign⟩
      have hgk_eq : g.1 * k.1 = Equiv.swap x z * Equiv.swap x w := by
        rw [hg_eq]; ext t
        by_cases h1 : t = x; · subst h1; simp [k, kPerm, Equiv.swap_apply_def, hxy, hxz, hyz, hwx, hwy, hwz, hxy.symm, hxz.symm, hyz.symm, hwx.symm, hwy.symm, hwz.symm]
        by_cases h2 : t = y; · subst h2; simp [k, kPerm, Equiv.swap_apply_def, hxy, hxz, hyz, hwx, hwy, hwz, hxy.symm, hxz.symm, hyz.symm, hwx.symm, hwy.symm, hwz.symm]
        by_cases h3 : t = z; · subst h3; simp [k, kPerm, Equiv.swap_apply_def, hxy, hxz, hyz, hwx, hwy, hwz, hxy.symm, hxz.symm, hyz.symm, hwx.symm, hwy.symm, hwz.symm]
        by_cases h4 : t = w; · subst h4; simp [k, kPerm, Equiv.swap_apply_def, hxy, hxz, hyz, hwx, hwy, hwz, hxy.symm, hxz.symm, hyz.symm, hwx.symm, hwy.symm, hwz.symm]
        simp [k, kPerm, Equiv.swap_apply_def, h1, h2, h3, h4]
      have hgk3 : (g * k).1.IsThreeCycle := by
        change (g.1 * k.1).IsThreeCycle; rw [hgk_eq]; exact threeCycle_mk hwx.symm hxz hwz
      have hmul : (ψ' (g * k)).1 = (ψ' g).1 * (ψ' k).1 := by simp [map_mul]
      rw [h] at hmul
      rcases hψ'_supp k hk3 with hk_eq | hk_eq <;> rcases hψ'_supp (g * k) hgk3 with hgk_s | hgk_s
      · rw [hk_eq, hgk_s, Subgroup.coe_mul, hgk_eq] at hmul
        have hw_eval := congrArg (fun p : Perm (Fin c) => p w) hmul
        have h1 : (Equiv.swap x z * Equiv.swap x w) w = z := by
          simp [Equiv.swap_apply_def, hwx, hxz, hwz, hwx.symm, hxz.symm, hwz.symm]
        have h2 : (g.1⁻¹ * k.1) w = x := by
          rw [Equiv.Perm.mul_apply, show k.1 w = y from by simp [k, kPerm, Equiv.swap_apply_def, hwx, hxy, hwy, hwx.symm, hxy.symm, hwy.symm],
            Equiv.Perm.inv_eq_iff_eq, hg_eq]
          simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
        rw [h1, h2] at hw_eval; exact hxz hw_eval.symm
      · rw [hk_eq, hgk_s, Subgroup.coe_mul, hgk_eq] at hmul
        have hy_eval := congrArg (fun p : Perm (Fin c) => p y) hmul
        have h1 : (Equiv.swap x z * Equiv.swap x w)⁻¹ y = y := by
          rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
          simp [Equiv.swap_apply_def, hxy.symm, hwy.symm, hyz]
        have h2 : (g.1⁻¹ * k.1) y = z := by
          rw [Equiv.Perm.mul_apply, show k.1 y = x from by simp [k, kPerm, Equiv.swap_apply_def, hwx, hxy, hwy, hwx.symm, hxy.symm, hwy.symm],
            Equiv.Perm.inv_eq_iff_eq, hg_eq]
          simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
        rw [h1, h2] at hy_eval; exact hyz hy_eval
      · rw [hk_eq, hgk_s, Subgroup.coe_mul, hgk_eq] at hmul
        have hy_eval := congrArg (fun p : Perm (Fin c) => p y) hmul
        have h1 : (Equiv.swap x z * Equiv.swap x w) y = y := by
          simp [Equiv.swap_apply_def, hxy.symm, hwy.symm, hyz]
        have h2 : (g.1⁻¹ * k.1⁻¹) y = w := by
          rw [Equiv.Perm.mul_apply, show k.1⁻¹ y = w from by
            rw [Equiv.Perm.inv_eq_iff_eq]; simp [k, kPerm, Equiv.swap_apply_def, hwx, hxy, hwy, hwx.symm, hxy.symm, hwy.symm],
            Equiv.Perm.inv_eq_iff_eq, hg_eq]
          simp [Equiv.swap_apply_def, hwx, hwy, hwz]
        rw [h1, h2] at hy_eval; exact hwy hy_eval.symm
      · rw [hk_eq, hgk_s, Subgroup.coe_mul, ← mul_inv_rev] at hmul
        have hcomm := inv_injective hmul
        have hx_eval := congrArg (fun p : Perm (Fin c) => p x) hcomm
        have h1 : (g.1 * k.1) x = w := by rw [hgk_eq]; simp [Equiv.swap_apply_def, hwx, hxz, hwz, hwx.symm, hxz.symm, hwz.symm]
        have h2 : (k.1 * g.1) x = x := by
          rw [Equiv.Perm.mul_apply, hg_eq, show (Equiv.swap x z * Equiv.swap x y) x = y from by
            simp [Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]]
          simp [k, kPerm, Equiv.swap_apply_def, hwx, hxy, hwy, hwx.symm, hxy.symm, hwy.symm]
        rw [h1, h2] at hx_eval; exact hwx hx_eval
  have hψ'_id : ∀ g : alternatingGroup (Fin c), ψ' g = g := by
    let T3 : Subgroup (alternatingGroup (Fin c)) := Subgroup.closure {g | g.1.IsThreeCycle}
    have hT3_norm : T3.Normal := ⟨fun n hn g => by
      induction hn using Subgroup.closure_induction with
      | mem x hx =>
        refine Subgroup.subset_closure ?_
        change (g.1 * x.1 * g.1⁻¹).IsThreeCycle
        exact threeCycle_conj g.1 hx
      | one => simp
      | mul a b _ _ iha ihb =>
        have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
        rw [this]; exact T3.mul_mem iha ihb
      | inv a _ iha =>
        have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
        rw [this]; exact T3.inv_mem iha⟩
    have hT3_ne_bot : T3 ≠ ⊥ := by
      let i0 : Fin c := ⟨0, by omega⟩; let i1 : Fin c := ⟨1, by omega⟩; let i2 : Fin c := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
      have h02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
      have h12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
      have h3g : (Equiv.swap i0 i2 * Equiv.swap i0 i1).IsThreeCycle := threeCycle_mk h01 h02 h12
      let g0 : alternatingGroup (Fin c) := ⟨_, Equiv.Perm.mem_alternatingGroup.2 h3g.sign⟩
      intro hbot
      have hm : g0 ∈ (⊥ : Subgroup _) := hbot ▸ Subgroup.subset_closure h3g
      rw [Subgroup.mem_bot] at hm
      exact h3g.ne_one (congrArg Subtype.val hm)
    have hT3_top : T3 = ⊤ := (alternatingGroup_normal_eq_bot_or_top (by omega) T3).resolve_left hT3_ne_bot
    intro g
    have hg : g ∈ T3 := by rw [hT3_top]; trivial
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact Subtype.ext (hψ'_id_3 x hx)
    | one => simp
    | mul a b _ _ iha ihb => rw [map_mul, iha, ihb]
    | inv a _ iha => rw [map_inv, iha]
  refine ⟨π, fun g => ?_⟩
  have := congrArg Subtype.val (hψ'_id g)
  change π⁻¹ * (ψ g).1 * π = g.1 at this
  calc (ψ g).1 = π * (π⁻¹ * (ψ g).1 * π) * π⁻¹ := by group
    _ = π * g.1 * π⁻¹ := by rw [this]

/-- Every `ZMod p`-linear automorphism `L` of `DeletedPermModule (ZMod p) c ⊗ (Fin b → ZMod p)`
(`1 ≤ b`, `7 ≤ c`) normalizing `A_c ⊗ 1` has the tensor-product form `deletedPermLinear π ⊗ T`. -/
theorem aut_alternating_of_linear {p b c : ℕ} [Fact p.Prime] (hb : 1 ≤ b) (hc : 7 ≤ c)
    (L : (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)) ≃ₗ[ZMod p]
      (DeletedPermModule (ZMod p) c ⊗[ZMod p] (Fin b → ZMod p)))
    (hnorm : ∀ α : alternatingGroup (Fin c), ∃ β : alternatingGroup (Fin c),
      L.toLinearMap ∘ₗ ((deletedPermLinear (ZMod p) c (α : Perm (Fin c))).toLinearMap.rTensor (Fin b → ZMod p)) =
      ((deletedPermLinear (ZMod p) c (β : Perm (Fin c))).toLinearMap.rTensor (Fin b → ZMod p)) ∘ₗ L.toLinearMap) :
    ∃ (π : Perm (Fin c)) (T : (Fin b → ZMod p) ≃ₗ[ZMod p] (Fin b → ZMod p)),
      ∀ (u : DeletedPermModule (ZMod p) c) (w : Fin b → ZMod p),
        L (u ⊗ₜ[ZMod p] w) = deletedPermLinear (ZMod p) c π u ⊗ₜ[ZMod p] T w := by
  classical
  let A := DeletedPermModule (ZMod p) c
  let B := Fin b → ZMod p
  let rTen (α : Perm (Fin c)) : (A ⊗[ZMod p] B) →ₗ[ZMod p] (A ⊗[ZMod p] B) :=
    (deletedPermLinear (ZMod p) c α).toLinearMap.rTensor B
  have hrTen_inj : Function.Injective rTen := by
    intro α β h
    apply deletedPermLinear_faithful (p := p) (by omega)
    refine LinearMap.ext fun u => ?_
    let w₀ : B := fun _ => 1
    let proj0 : (A ⊗[ZMod p] B) →ₗ[ZMod p] A :=
      TensorProduct.lift (LinearMap.mk₂ (ZMod p) (fun a (w : B) => (w ⟨0, hb⟩) • a)
        (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _)
        (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => mul_smul _ _ _))
    simpa [rTen, proj0, w₀] using congrArg (fun f => proj0 (f (u ⊗ₜ[ZMod p] w₀))) h
  have hβ_uniq : ∀ α : alternatingGroup (Fin c), ∃! β : alternatingGroup (Fin c),
      L.toLinearMap ∘ₗ rTen α.1 = rTen β.1 ∘ₗ L.toLinearMap := by
    intro α; obtain ⟨β, hβ⟩ := hnorm α
    refine ⟨β, hβ, fun β' hβ' => Subtype.ext (hrTen_inj ?_)⟩
    refine LinearMap.ext fun x => ?_; obtain ⟨y, rfl⟩ := L.surjective x
    simpa [LinearMap.comp_apply] using congrArg (fun f => f y) (hβ'.symm.trans hβ)
  let ψFun (α : alternatingGroup (Fin c)) : alternatingGroup (Fin c) := (hβ_uniq α).choose
  have hψ_spec : ∀ α, L.toLinearMap ∘ₗ rTen α.1 = rTen (ψFun α).1 ∘ₗ L.toLinearMap :=
    fun α => (hβ_uniq α).choose_spec.1
  have hψ_mul : ∀ α₁ α₂, ψFun (α₁ * α₂) = ψFun α₁ * ψFun α₂ := fun α₁ α₂ => by
    refine ((hβ_uniq (α₁ * α₂)).choose_spec.2 _ ?_).symm
    have hm : ∀ x y : Perm (Fin c), rTen (x * y) = rTen x ∘ₗ rTen y := fun x y => by
      refine LinearMap.ext fun t => ?_; induction t using TensorProduct.inductionOn with
      | add _ _ ih1 ih2 => simp [ih1, ih2] | tmul u w => simp [rTen, map_mul]
    change L.toLinearMap ∘ₗ rTen (α₁.1 * α₂.1) = rTen ((ψFun α₁).1 * (ψFun α₂).1) ∘ₗ L.toLinearMap
    rw [hm, hm, ← LinearMap.comp_assoc, hψ_spec α₁, LinearMap.comp_assoc, hψ_spec α₂, ← LinearMap.comp_assoc]
  have hψ_inj : Function.Injective ψFun := fun α₁ α₂ he => by
    apply Subtype.ext; apply hrTen_inj
    have h3 : L.toLinearMap ∘ₗ rTen α₁.1 = L.toLinearMap ∘ₗ rTen α₂.1 :=
      (hψ_spec α₁).trans (by rw [he]; exact (hψ_spec α₂).symm)
    exact LinearMap.ext fun x => L.injective (congrArg (fun f => f x) h3)
  let ψ : alternatingGroup (Fin c) ≃* alternatingGroup (Fin c) :=
    MulEquiv.ofBijective
      ({ toFun := ψFun
         map_one' := ((hβ_uniq 1).choose_spec.2 1 (by
           have hr1 : rTen 1 = LinearMap.id := LinearMap.ext fun t => by
             induction t using TensorProduct.inductionOn with
             | add _ _ ih1 ih2 => simp [ih1, ih2] | tmul u w => simp [rTen]
           simp [hr1])).symm
         map_mul' := hψ_mul } : alternatingGroup (Fin c) →* alternatingGroup (Fin c))
      (Finite.injective_iff_bijective.1 hψ_inj)
  have h3_pres : ∀ g : alternatingGroup (Fin c), g.1.IsThreeCycle → (ψ g).1.IsThreeCycle := by
    intro g hg
    have hrk_eq : Module.finrank (ZMod p) (LinearMap.range
        (((deletedPermLinear (ZMod p) c (ψ g).1).toLinearMap - LinearMap.id).rTensor B)) =
        Module.finrank (ZMod p) (LinearMap.range
          (((deletedPermLinear (ZMod p) c g.1).toLinearMap - LinearMap.id).rTensor B)) := by
      have hconj : L.toLinearMap ∘ₗ ((deletedPermLinear (ZMod p) c g.1).toLinearMap - LinearMap.id).rTensor B =
          ((deletedPermLinear (ZMod p) c (ψ g).1).toLinearMap - LinearMap.id).rTensor B ∘ₗ L.toLinearMap := by
        refine LinearMap.ext fun t => ?_; induction t using TensorProduct.inductionOn with
        | add x y ih1 ih2 =>
          rw [map_add, map_add, ih1, ih2]
        | tmul u w =>
          have h1 : L (((deletedPermLinear (ZMod p) c g.1) u) ⊗ₜ[ZMod p] w) =
              rTen (ψ g).1 (L (u ⊗ₜ[ZMod p] w)) := by
            simpa [LinearMap.comp_apply, rTen, ψ] using congrArg (fun f => f (u ⊗ₜ[ZMod p] w)) (hψ_spec g)
          simp only [LinearMap.comp_apply, LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.sub_apply,
            LinearMap.id_apply, map_sub, LinearEquiv.coe_toLinearMap]
          change L (rTen g.1 (u ⊗ₜ[ZMod p] w)) - L (u ⊗ₜ[ZMod p] w) =
            rTen (ψ g).1 (L (u ⊗ₜ[ZMod p] w)) - L (u ⊗ₜ[ZMod p] w)
          rw [LinearMap.rTensor_tmul]; change L (((deletedPermLinear (ZMod p) c g.1) u) ⊗ₜ[ZMod p] w) - _ = _
          rw [h1]
      have hsub_eq : LinearMap.range (((deletedPermLinear (ZMod p) c (ψ g).1).toLinearMap - LinearMap.id).rTensor B) =
          Submodule.map L.toLinearMap (LinearMap.range (((deletedPermLinear (ZMod p) c g.1).toLinearMap - LinearMap.id).rTensor B)) := by
        ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
        constructor
        · rintro ⟨x, rfl⟩; obtain ⟨x', rfl⟩ := L.surjective x
          exact ⟨_, ⟨x', rfl⟩, congrArg (fun f => f x') hconj⟩
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨L x, (congrArg (fun f => f x) hconj).symm⟩
      rw [hsub_eq]; exact LinearEquiv.finrank_map_eq L _
    rw [del_sub_id_rank_threeCycle hc hg] at hrk_eq
    have hord3 : (ψ g).1 ^ 3 = 1 := by
      have h1 : g ^ 3 = 1 := Subtype.ext (by
        simp only [Subgroup.coe_pow, OneMemClass.coe_one, ← hg.orderOf, pow_orderOf_eq_one])
      exact congrArg Subtype.val (by simpa [map_pow] using congrArg ψ h1)
    have hne1 : (ψ g).1 ≠ 1 := fun h1 => by
      have h1' : ψ g = ψ 1 := Subtype.ext (by simpa using h1)
      exact hg.ne_one (congrArg Subtype.val (ψ.injective h1'))
    by_contra hnot
    have hge := del_sub_id_rank_not_threeCycle (p := p) (b := b) hc hord3 hne1 hnot
    dsimp only [B] at hrk_eq
    omega
  obtain ⟨π, hπ⟩ := perm_of_preserves_threeCycles hc ψ h3_pres
  let eAB : A ⊗[ZMod p] B ≃ₗ[ZMod p] (Fin b → A) := TensorProduct.piScalarRight (ZMod p) (ZMod p) A (Fin b)
  have heAB_tmul : ∀ (a : A) (w : B) (k : Fin b), eAB (a ⊗ₜ[ZMod p] w) k = w k • a := fun _ _ _ => rfl
  let rTenEquiv (α : Perm (Fin c)) : (A ⊗[ZMod p] B) ≃ₗ[ZMod p] (A ⊗[ZMod p] B) :=
    LinearEquiv.rTensor B (deletedPermLinear (ZMod p) c α)
  let M : (A ⊗[ZMod p] B) ≃ₗ[ZMod p] (A ⊗[ZMod p] B) := L.trans (rTenEquiv π⁻¹)
  have hM_comm : ∀ α : alternatingGroup (Fin c), M.toLinearMap ∘ₗ rTen α.1 = rTen α.1 ∘ₗ M.toLinearMap := by
    intro α; refine LinearMap.ext fun x => ?_
    have h1 := congrArg (fun f => f x) (hψ_spec α)
    have h2 : rTenEquiv π⁻¹ (rTen (ψ α).1 (L x)) = rTen α.1 (rTenEquiv π⁻¹ (L x)) := by
      set y := L x
      induction y using TensorProduct.inductionOn with
      | add _ _ ih1 ih2 => simp [ih1, ih2]
      | tmul u w =>
        simp only [rTenEquiv, rTen, LinearEquiv.rTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
        congr 1
        change deletedPermLinear (ZMod p) c π⁻¹ (deletedPermLinear (ZMod p) c (ψ α).1 u) =
          deletedPermLinear (ZMod p) c α.1 (deletedPermLinear (ZMod p) c π⁻¹ u)
        rw [← LinearEquiv.mul_apply, ← map_mul, ← LinearEquiv.mul_apply, ← map_mul, hπ α]
        congr 1; group
    simpa [M, LinearMap.comp_apply, ψ] using (congrArg (rTenEquiv π⁻¹) h1).trans h2
  let M' : (Fin b → A) ≃ₗ[ZMod p] (Fin b → A) := eAB.symm.trans (M.trans eAB)
  let toT (i j : Fin b) : A →ₗ[ZMod p] A :=
    (LinearMap.proj i).comp (M'.toLinearMap.comp (LinearMap.single (ZMod p) (fun _ => A) j))
  have htoT_comm : ∀ (i j : Fin b) (α : Perm (Fin c)), α ∈ alternatingGroup (Fin c) →
      ∀ u, toT i j (deletedPermLinear (ZMod p) c α u) = deletedPermLinear (ZMod p) c α (toT i j u) := by
    intro i j α hα u
    have h1 := congrArg (fun f => eAB (f (u ⊗ₜ[ZMod p] Pi.single j 1)) i) (hM_comm ⟨α, hα⟩)
    have he1 : eAB.symm (LinearMap.single (ZMod p) (fun _ => A) j u) = u ⊗ₜ[ZMod p] Pi.single j 1 := by
      apply eAB.injective; rw [eAB.apply_symm_apply]; ext k
      rw [heAB_tmul]; simp only [LinearMap.single_apply, Pi.single_apply]
      by_cases hkj : k = j <;> simp [hkj]
    have he2 : eAB.symm (LinearMap.single (ZMod p) (fun _ => A) j (deletedPermLinear (ZMod p) c α u)) =
        rTen α (u ⊗ₜ[ZMod p] Pi.single j 1) := by
      apply eAB.injective; rw [eAB.apply_symm_apply]; ext k
      rw [LinearMap.rTensor_tmul]; change (LinearMap.single (ZMod p) (fun _ => A) j _ k) =
        eAB ((deletedPermLinear (ZMod p) c α u) ⊗ₜ[ZMod p] Pi.single j 1) k
      rw [heAB_tmul]; simp only [LinearMap.single_apply, Pi.single_apply]
      by_cases hkj : k = j <;> simp [hkj]
    have he3 : ∀ t : A ⊗[ZMod p] B, eAB (rTen α t) i = deletedPermLinear (ZMod p) c α (eAB t i) := fun t => by
      induction t using TensorProduct.inductionOn with
      | add x y ih1 ih2 => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, ih1, ih2]
      | tmul a w =>
        change eAB ((deletedPermLinear (ZMod p) c α a) ⊗ₜ[ZMod p] w) i = _
        rw [heAB_tmul, heAB_tmul, map_smul]
    change eAB (M (eAB.symm (LinearMap.single (ZMod p) (fun _ => A) j (deletedPermLinear (ZMod p) c α u)))) i =
      deletedPermLinear (ZMod p) c α (eAB (M (eAB.symm (LinearMap.single (ZMod p) (fun _ => A) j u))) i)
    rw [he2, he1]; simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he3] using h1
  let cMat (i j : Fin b) : ZMod p :=
    (deletedPerm_end_eq_smul (by omega) (toT i j) (htoT_comm i j)).choose
  have hcMat : ∀ i j u, toT i j u = cMat i j • u :=
    fun i j u => (deletedPerm_end_eq_smul (by omega) (toT i j) (htoT_comm i j)).choose_spec u
  let Tlin : (Fin b → ZMod p) →ₗ[ZMod p] (Fin b → ZMod p) :=
    { toFun := fun w i => ∑ j : Fin b, cMat i j * w j
      map_add' := fun w₁ w₂ => by
        funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hM_eq : ∀ u w, M (u ⊗ₜ[ZMod p] w) = u ⊗ₜ[ZMod p] Tlin w := by
    intro u w
    apply eAB.injective; ext i
    have hsum : eAB (u ⊗ₜ[ZMod p] w) = ∑ j : Fin b, w j • LinearMap.single (ZMod p) (fun _ => A) j u := by
      ext k; rw [heAB_tmul, Finset.sum_apply]
      have ht : ∀ j : Fin b, (w j • LinearMap.single (ZMod p) (fun _ => A) j u) k =
          if k = j then w j • u else 0 := fun j => by
        simp only [Pi.smul_apply, LinearMap.single_apply, Pi.single_apply]
        by_cases hkj : k = j <;> simp [hkj]
      rw [Finset.sum_congr rfl fun j _ => ht j]; simp
    have h1 : eAB (M (u ⊗ₜ[ZMod p] w)) = M' (eAB (u ⊗ₜ[ZMod p] w)) := by simp [M']
    rw [h1, hsum, map_sum, Finset.sum_apply, heAB_tmul]
    simp only [map_smul, Pi.smul_apply]
    change ∑ j : Fin b, w j • toT i j u = (Tlin w i) • u
    simp only [hcMat, smul_smul, Tlin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hT_inj : Function.Injective Tlin := by
    intro w₁ w₂ h12
    have hneA : delBasisElt p c ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
      intro h0
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk 0 at h0
      rw [Submodule.Quotient.eq, Submodule.mem_comap] at h0
      obtain ⟨μ, hμ⟩ := h0
      have h2 := congrFun hμ ⟨2, by omega⟩
      have h0' := congrFun hμ ⟨0, by omega⟩
      simp only [Submodule.coe_sub, Submodule.coe_zero, Pi.sub_apply, Pi.zero_apply, sub_zero,
        Fin.mk.injEq] at h2 h0'
      have hμ0 : μ = 0 := by simpa using h2.symm
      rw [hμ0] at h0'; simp at h0'
    have heq := M.injective ((hM_eq (delBasisElt p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₁).trans
      (by rw [h12]; exact (hM_eq _ w₂).symm))
    funext k
    have hk := congrFun (congrArg eAB heq) k
    rw [heAB_tmul, heAB_tmul] at hk
    by_contra hne
    have h0 : (w₁ k - w₂ k) • delBasisElt p c ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      rw [sub_smul, hk, sub_self]
    have h1 := congrArg ((w₁ k - w₂ k)⁻¹ • ·) h0
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul, smul_zero] at h1
    exact hneA h1
  refine ⟨π, LinearEquiv.ofBijective Tlin (Finite.injective_iff_bijective.1 hT_inj), fun u w => ?_⟩
  have hinv : ∀ y : A ⊗[ZMod p] B, rTenEquiv π (rTenEquiv π⁻¹ y) = y := fun y => by
    induction y using TensorProduct.inductionOn with
    | add _ _ ih1 ih2 => rw [map_add, map_add, ih1, ih2]
    | tmul a v =>
      simp only [rTenEquiv, LinearEquiv.rTensor_tmul]; congr 1
      change deletedPermLinear (ZMod p) c π (deletedPermLinear (ZMod p) c π⁻¹ a) = a
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hL : L (u ⊗ₜ[ZMod p] w) = rTenEquiv π (M (u ⊗ₜ[ZMod p] w)) := (hinv (L (u ⊗ₜ[ZMod p] w))).symm
  rw [hL, hM_eq u w]; rfl

end NormAlt

end GaloisGroups.E2E.Primitive.PhaseC_HA
