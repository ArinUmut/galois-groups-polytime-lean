import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.Defs

/-!
# `F3.cl b ≥ 2` Affine Outer Solver Context, `A₀`/`S₀`, and `PGL(B)` (`F3ClBGe2Outer/Ctx.lean`)

Provides:
* `FFOps` transport (`c2FFOps_transport`), subfield filter (`c2SubElemsQ_spec`), list enumerations,
  and normalizer closures (`normal_GammaSp_Sp_pub`, `normal_GammaUV_SUV_pub`, `normal_GammaOV_OmegaV_pub`);
* tensor-permutation realization (`c2TensorPermTable?_spec`, `c2TensorPerm?_spec_full`);
* unpacked model context `C2Ctx` with `A₀`, `S₀`, `g0_le_a0`, `s0_le_g0`, `s0_normal_a0`;
* `PGL(B)` representative enumeration specification `c2BuildPGLB_spec`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction Finset BigOperators
open Polynomial hiding C
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section ProofsBase

private lemma c2FQPow_eq {p dQ : ℕ} [Fact p.Prime] {F : C2FQFieldData p dQ}
    {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he1 : eF F.oneVec = 1) (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (x : Fin dQ → ZMod p) (m : ℕ) : eF (c2FQPow F x m) = (eF x) ^ m := by
  have hloop : ∀ fuel k b a, k < fuel →
      eF (c2FQPow.loop F fuel k b a) = eF a * (eF b) ^ k := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ h; omega
    | succ fuel ih =>
      intro k b a hk
      cases k with
      | zero => simp [c2FQPow.loop]
      | succ k =>
        rw [c2FQPow.loop]
        · have hlt : (k + 1) / 2 < fuel := by omega
          have hdiv := ih ((k + 1) / 2) (c2FQMul F b b)
            (if (k + 1) % 2 == 1 then c2FQMul F a b else a) hlt
          rw [hdiv, heMul, ← pow_two, ← pow_mul]
          by_cases hm : (k + 1) % 2 = 1
          · simp only [hm, beq_self_eq_true, ↓reduceIte, heMul]
            rw [mul_assoc, ← pow_succ', show 2 * ((k + 1) / 2) + 1 = k + 1 by omega]
          · have hm0 : (k + 1) % 2 = 0 := by omega
            simp only [hm0, show ((0 : ℕ) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            rw [show 2 * ((k + 1) / 2) = k + 1 by omega]
        · exact Nat.succ_ne_zero k
  simpa [c2FQPow, he1, one_mul] using hloop (m + 1) m x F.oneVec (Nat.lt_succ_self m)

theorem c2FFOps_transport {p dQ : ℕ} [hp : Fact p.Prime] (hp2 : 2 ≤ p) (hdQ : 1 ≤ dQ)
    {F : C2FQFieldData p dQ} {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun t => x t + y t) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y) :
    let ops := c2FFOpsOfFieldData hp2 F
    let ρ : Fin (p ^ dQ) ≃ GaloisField p dQ := (zvecEquivFin p dQ hp2).symm.trans eF
    ρ ops.zero = 0 ∧ ρ ops.one = 1 ∧
    (∀ x y, ρ (ops.add x y) = ρ x + ρ y) ∧
    (∀ x, ρ (ops.neg x) = -ρ x) ∧
    (∀ x y, ρ (ops.mul x y) = ρ x * ρ y) ∧
    (∀ x, ρ x ≠ 0 → ρ (ops.inv x) = (ρ x)⁻¹) := by
  intro ops ρ
  have : Fintype (GaloisField p dQ) := Fintype.ofFinite _
  have hneg : ∀ u : Fin dQ → ZMod p, eF (fun k => -u k) = -eF u := fun u => by
    have h := heAdd (fun k => -u k) u
    have h0 : (fun k => -u k + u k) = fun _ => 0 := funext fun k => neg_add_cancel (u k)
    rw [h0, he0] at h; exact eq_neg_of_add_eq_zero_left h.symm
  have hinv : ∀ u : Fin dQ → ZMod p, eF u ≠ 0 → eF (c2FQInv F u) = (eF u)⁻¹ := fun u hu => by
    rw [c2FQInv, c2FQPow_eq he1 heMul]
    have hq2 : 2 ≤ p ^ dQ := le_trans hp2 (Nat.le_self_pow (by omega) p)
    have hcard : Nat.card (GaloisField p dQ) = p ^ dQ := GaloisField.card p dQ (by omega)
    have hpow := FiniteField.pow_card_sub_one_eq_one (eF u) hu
    rw [show Fintype.card (GaloisField p dQ) = p ^ dQ from
      by rw [← Nat.card_eq_fintype_card, hcard]] at hpow
    have hsplit : p ^ dQ - 1 = (p ^ dQ - 2) + 1 := by omega
    rw [hsplit, pow_succ] at hpow
    exact (inv_eq_of_mul_eq_one_left hpow).symm
  refine ⟨by simp [ρ, ops, c2FFOpsOfFieldData, he0], by simp [ρ, ops, c2FFOpsOfFieldData, he1],
    fun x y => by simp [ρ, ops, c2FFOpsOfFieldData, heAdd], fun x => by simp [ρ, ops, c2FFOpsOfFieldData, hneg],
    fun x y => by simp [ρ, ops, c2FFOpsOfFieldData, heMul],
    fun x hx => by simpa [ρ, ops, c2FFOpsOfFieldData] using hinv ((zvecEquivFin p dQ hp2).symm x) hx⟩

theorem c2SubElemsQ_spec {p dQ f₀ : ℕ} [Fact p.Prime] (hp2 : 2 ≤ p)
    {F : C2FQFieldData p dQ} {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    {alg : Algebra (GaloisField p f₀) (GaloisField p dQ)}
    (he1 : eF F.oneVec = 1) (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (halg : ∀ z : GaloisField p dQ,
      z ∈ Set.range (@algebraMap (GaloisField p f₀) (GaloisField p dQ) _ _ alg) ↔ z ^ (p ^ f₀) = z)
    (x : Fin (p ^ dQ)) :
    let ops := c2FFOpsOfFieldData hp2 F
    let ρ : Fin (p ^ dQ) ≃ GaloisField p dQ := (zvecEquivFin p dQ hp2).symm.trans eF
    x ∈ c2SubElemsQ p dQ f₀ ops ↔
      ρ x ∈ Set.range (@algebraMap (GaloisField p f₀) (GaloisField p dQ) _ _ alg) := by
  intro ops ρ
  have h1 : ρ ops.one = 1 := by simp [ρ, ops, c2FFOpsOfFieldData, he1]
  have hmul : ∀ u v, ρ (ops.mul u v) = ρ u * ρ v := fun u v => by
    simp [ρ, ops, c2FFOpsOfFieldData, heMul]
  rw [c2SubElemsQ, List.mem_filter, and_iff_right (List.mem_finRange x), beq_iff_eq, halg]
  constructor
  · intro h; simpa [ffPow_eq ρ h1 hmul] using congrArg ρ h
  · intro h; apply ρ.injective; rwa [ffPow_eq ρ h1 hmul]

lemma c2PackTensor_injective {p dQ a₀ b e : ℕ} (he : e = dQ * a₀ * b) :
    Function.Injective (c2PackTensor (p := p) he) := fun t₁ t₂ h => by
  ext i m k
  have h' := congrFun h ((c2TensorCoordEquiv dQ a₀ b e he).symm (i, m, k))
  simpa [c2PackTensor] using h'

theorem mem_allVecsListQ {q : ℕ} {elems : List (Fin q)} :
    ∀ {a : ℕ} (v : Fin a → Fin q), v ∈ allVecsListQ elems a ↔ ∀ i : Fin a, v i ∈ elems
  | 0, v => by simp only [allVecsListQ, List.mem_singleton]; exact ⟨fun _ i => Fin.elim0 i, fun _ => Subsingleton.elim v Fin.elim0⟩
  | a + 1, v => by
    simp only [allVecsListQ, List.mem_flatMap, List.mem_map]; constructor
    · rintro ⟨c, hc, u, hu, rfl⟩ i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa using hc
      · simpa using (mem_allVecsListQ u).1 hu j
    · intro hv; refine ⟨v 0, hv 0, Fin.tail v, (mem_allVecsListQ (Fin.tail v)).2 fun j => hv j.succ, ?_⟩
      ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl

theorem allVecsListQ_nodup {q : ℕ} {elems : List (Fin q)} (hnd : elems.Nodup) :
    ∀ a : ℕ, (allVecsListQ elems a).Nodup
  | 0 => List.nodup_singleton _
  | a + 1 => by
    rw [allVecsListQ]; refine List.nodup_flatMap.2 ⟨fun c _ => (allVecsListQ_nodup hnd a).map
      (Fin.cons_right_injective (α := fun _ : Fin (a + 1) => Fin q) c),
      hnd.pairwise_of_forall_ne fun c₁ _ c₂ _ hne x hx₁ hx₂ => by
        rw [List.mem_map] at hx₁ hx₂; obtain ⟨u₁, _, rfl⟩ := hx₁; obtain ⟨u₂, _, hcons⟩ := hx₂
        exact hne (congrFun hcons 0).symm⟩

theorem mem_allNormVecsListQ {q : ℕ} {ops : FFOps q} {elems : List (Fin q)}
    (h1 : ops.one ∈ elems) (h0 : ops.zero ∈ elems) (h01 : ops.zero ≠ ops.one) :
    ∀ {a : ℕ} (v : Fin a → Fin q),
      v ∈ allNormVecsListQ ops elems a ↔
        ∃ i₀ : Fin a, (∀ j : Fin a, j < i₀ → v j = ops.zero) ∧ v i₀ = ops.one ∧ ∀ j : Fin a, v j ∈ elems
  | 0, v => by simp [allNormVecsListQ]
  | a + 1, v => by
    simp only [allNormVecsListQ, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · refine ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), rfl, fun j => by
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
          · exact h1
          · exact (mem_allVecsListQ u).1 hu k⟩
      · obtain ⟨i₀, hi₀, hv1, hmem⟩ := (mem_allNormVecsListQ h1 h0 h01 u).1 hu
        refine ⟨i₀.succ, fun j hj => by rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩; exact rfl; exact hi₀ k (Fin.succ_lt_succ_iff.1 hj),
          by simpa using hv1, fun j => by rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩; exact h0; exact hmem k⟩
    · rintro ⟨i₀, hi₀, hv1, hmem⟩
      rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨k₀, rfl⟩
      · left; refine ⟨Fin.tail v, (mem_allVecsListQ _).2 fun j => hmem j.succ, ?_⟩
        ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simp [hv1]
        · rfl
      · right
        refine ⟨Fin.tail v, (mem_allNormVecsListQ h1 h0 h01 (Fin.tail v)).2 ⟨k₀, ?_, hv1, fun j => hmem j.succ⟩, ?_⟩
        · intro j hj; exact hi₀ j.succ (Fin.succ_lt_succ_iff.2 hj)
        · have hz0 : v 0 = ops.zero := hi₀ 0 (Nat.zero_lt_succ k₀)
          ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · simp [hz0]
          · rfl

theorem allNormVecsListQ_nodup {q : ℕ} {ops : FFOps q} {elems : List (Fin q)}
    (hnd : elems.Nodup) (h01 : ops.zero ≠ ops.one) :
    ∀ a : ℕ, (allNormVecsListQ ops elems a).Nodup
  | 0 => List.nodup_nil
  | a + 1 => by
    rw [allNormVecsListQ]
    refine List.nodup_append.2 ⟨(allVecsListQ_nodup hnd a).map
        (Fin.cons_right_injective (α := fun _ : Fin (a + 1) => Fin q) ops.one),
      (allNormVecsListQ_nodup hnd h01 a).map
        (Fin.cons_right_injective (α := fun _ : Fin (a + 1) => Fin q) ops.zero),
      fun v hv₁ w hv₂ hvw => ?_⟩
    subst hvw; rw [List.mem_map] at hv₁ hv₂
    obtain ⟨_, _, h1⟩ := hv₁; obtain ⟨_, _, h2⟩ := hv₂
    exact h01 ((congrFun h2 0).trans (congrFun h1 0).symm)

lemma normal_GammaSp_Sp_pub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : ((Sp K V B).subgroupOf (GammaSp K V B)).Normal := by
  refine ⟨fun ⟨x, hx⟩ hxSp ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ Sp K V B
  obtain ⟨L, hBL, rfl⟩ := hxSp
  obtain ⟨σ, c, hc, ha, hs, hb⟩ := hg
  have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
  have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
  have hg_inv_B : ∀ u v, B (g⁻¹ u) (g⁻¹ v) = σ.symm c⁻¹ * σ.symm (B u v) := fun u v => by
    have h := hb (g⁻¹ u) (g⁻¹ v); simp only [perm_apply_inv_self] at h
    rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  let L' : V ≃ₗ[K] V :=
    { toEquiv := g * L.toEquiv * g⁻¹
      map_add' := fun u v => by change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v)); rw [hg_inv_add, map_add, ha]
      map_smul' := fun a u => by change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u)); rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
  refine ⟨L', fun u v => ?_, rfl⟩
  change B (g (L (g⁻¹ u))) (g (L (g⁻¹ v))) = B u v
  rw [hb, hBL, hg_inv_B, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

lemma normal_GammaUV_SUV_pub {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (B : (Fin d → K) → (Fin d → K) → K) :
    ((SUV K (Fin d → K) B).subgroupOf (GammaUV K (Fin d → K) B)).Normal := by
  refine ⟨fun ⟨x, hx⟩ hxSU ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ SUV K (Fin d → K) B
  refine ⟨?_, ?_⟩
  · obtain ⟨L, rfl, hBL⟩ := hxSU.1
    obtain ⟨hg1, σ, c, hc, hs, hb⟩ := hg; obtain ⟨_, ha, _⟩ := hg1
    have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
    have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
    have hg_inv_B : ∀ u v, B (g⁻¹ u) (g⁻¹ v) = σ.symm c⁻¹ * σ.symm (B u v) := fun u v => by
      have h := hb (g⁻¹ u) (g⁻¹ v); simp only [perm_apply_inv_self] at h
      rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    let L' : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
      { toEquiv := g * L.toEquiv * g⁻¹
        map_add' := fun u v => by change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v)); rw [hg_inv_add, map_add, ha]
        map_smul' := fun a u => by change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u)); rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
    refine ⟨L', rfl, fun u v => ?_⟩
    change B (g (L (g⁻¹ u))) (g (L (g⁻¹ v))) = B u v
    rw [hb, hBL, hg_inv_B, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · exact (SLV_normal_GammaL (K := K) (d := d) hd).conj_mem ⟨x, GLV_le_GammaL K _ (SLV_le_GLV K _ hxSU.2)⟩ hxSU.2 ⟨g, hg.1⟩

lemma normal_GammaOV_OmegaV_pub {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (Q : QuadraticForm K (Fin d → K)) :
    ((OmegaV K (Fin d → K) Q).subgroupOf (GammaOV K (Fin d → K) Q)).Normal := by
  have hSOV_norm : ((SOV K (Fin d → K) Q).subgroupOf (GammaOV K (Fin d → K) Q)).Normal := by
    refine ⟨fun ⟨x, hx⟩ hxSO ⟨g, hg⟩ => ?_⟩
    change g * x * g⁻¹ ∈ SOV K (Fin d → K) Q
    refine ⟨?_, ?_⟩
    · obtain ⟨L, rfl, hQL⟩ := hxSO.1
      obtain ⟨hg1, σ, c, hc, hs, hq⟩ := hg; obtain ⟨_, ha, _⟩ := hg1
      have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
      have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
      have hg_inv_Q : ∀ u, Q (g⁻¹ u) = σ.symm c⁻¹ * σ.symm (Q u) := fun u => by
        have h := hq (g⁻¹ u); simp only [perm_apply_inv_self] at h
        rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      let L' : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
        { toEquiv := g * L.toEquiv * g⁻¹
          map_add' := fun u v => by change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v)); rw [hg_inv_add, map_add, ha]
          map_smul' := fun a u => by change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u)); rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
      refine ⟨L', rfl, fun u => ?_⟩
      change Q (g (L (g⁻¹ u))) = Q u
      rw [hq, hQL, hg_inv_Q, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · exact (SLV_normal_GammaL (K := K) (d := d) hd).conj_mem ⟨x, GLV_le_GammaL K _ (SLV_le_GLV K _ hxSO.2)⟩ hxSO.2 ⟨g, hg.1⟩
  refine ⟨fun ⟨x, hx⟩ hxOm ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆
  have hxOm' : x ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ := hxOm
  have h1 : ∀ y ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆,
      g * y * g⁻¹ ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ := fun y hy => by
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, hzab⟩ := hz
      rw [← hzab, commutatorElement_def,
        show g * (a * b * a⁻¹ * b⁻¹) * g⁻¹ =
          (g * a * g⁻¹) * (g * b * g⁻¹) * (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)⁻¹ by group]
      have hc : (g * a * g⁻¹) * (g * b * g⁻¹) * (g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)⁻¹ ∈
          ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ :=
        Subgroup.subset_closure
          ⟨_, hSOV_norm.conj_mem ⟨a, GOV_le_GammaOV Q ha.1⟩ ha ⟨g, hg⟩,
           _, hSOV_norm.conj_mem ⟨b, GOV_le_GammaOV Q hb.1⟩ hb ⟨g, hg⟩, (commutatorElement_def _ _).symm⟩
      exact hc
    | one => simp
    | mul a b _ _ ha hb => rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]; exact Subgroup.mul_mem _ ha hb
    | inv a _ ha => rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]; exact Subgroup.inv_mem _ ha
  exact h1 x hxOm'

lemma c2TensorPermTable?_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} (hV : F3ClBGe2Model.Valid f a ℓ M) :
    ∃ eT : Perm (Fin f.natDegree), c2TensorPermTable? M = some eT ∧
      (∀ x, c2FromTensorQ M eT (c2ToTensorQ M x) = x) ∧
      (∀ t, c2ToTensorQ M (c2FromTensorQ M eT t) = t) := by
  classical
  rcases hV with ⟨hf0, hk1, hbka, h6b, ha0_14, hG_big, hvi, hiv, h0, hV_le, hV_norm, hV_card, htg, hAGL,
    hchkF, hmon, hsep, hirr, hprim, hdeg, ⟨hpF⟩, eF, alg, he0, he1, heAdd, heMul, halg,
    A, B, instAG_A, instMod_qA, instMod_QA, instTower, instAG_B, instMod_qB,
    φ, ι, eA, eB, hφ, hφs, hι_mat, hArank, hBrank, -⟩
  have : Fact (Nat.Prime M.p) := ⟨hpF⟩
  let enc : Fin f.natDegree → Fin f.natDegree := fun x =>
    Fin.cast M.hn.symm (zvecEquivFin M.p M.e M.hp (c2PackTensor M.he (M.toTensor x)))
  have henc_inj : Function.Injective enc := fun x₁ x₂ h => by
    have hpack : c2PackTensor M.he (M.toTensor x₁) = c2PackTensor M.he (M.toTensor x₂) :=
      (zvecEquivFin M.p M.e M.hp).injective (Fin.cast_injective _ h)
    have hmat := c2PackTensor_injective M.he hpack
    have hι12 : ι (M.vecIdx x₁) = ι (M.vecIdx x₂) := by
      rw [hι_mat x₁, hι_mat x₂]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      rw [congrFun (congrFun hmat i) m]
    exact hvi x₁ ▸ hvi x₂ ▸ congrArg M.idxVec (ι.injective hι12)
  have henc_bij : Function.Bijective enc := Finite.injective_iff_bijective.1 henc_inj
  obtain ⟨eT, heT, heT_eq⟩ := c2PermOfFun_complete henc_bij
  refine ⟨eT, heT, fun x => ?_, fun t => ?_⟩
  · apply eT.injective; rw [c2FromTensorQ, eT.apply_symm_apply]
    change Fin.cast M.hn.symm (zvecEquivFin M.p M.e M.hp
      (c2PackTensor M.he fun i m => (zvecEquivFin M.p M.dQ M.hp).symm (c2ToTensorQ M x i m))) = eT x
    rw [heT_eq x]; congr 2; ext r; simp [c2PackTensor, c2ToTensorQ]
  · ext i m
    have hy : eT (c2FromTensorQ M eT t) =
        Fin.cast M.hn.symm (zvecEquivFin M.p M.e M.hp
          (c2PackTensor M.he fun i' m' => (zvecEquivFin M.p M.dQ M.hp).symm (t i' m'))) := by
      rw [c2FromTensorQ, eT.apply_symm_apply]
    rw [heT_eq] at hy
    have hpack := (zvecEquivFin M.p M.e M.hp).injective (Fin.cast_injective _ hy)
    have hmat := c2PackTensor_injective M.he hpack
    have him := congrFun (congrFun hmat i) m
    have h1 := congrArg (zvecEquivFin M.p M.dQ M.hp)
      ((zvecEquivFin M.p M.dQ M.hp).injective (by simpa [c2ToTensorQ] using him))
    simp only [Equiv.apply_symm_apply] at h1
    exact congrArg Fin.val h1

def c2MatTensorAdd {K_q K_Q A B : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    [AddCommGroup A] [Module K_q A] [Module K_Q A] [IsScalarTower K_q K_Q A]
    [AddCommGroup B] [Module K_q B] {a₀ b : ℕ}
    (eA : A ≃ₗ[K_Q] (Fin a₀ → K_Q)) (eB : B ≃ₗ[K_q] (Fin b → K_q))
    (t : Fin a₀ → Fin b → K_Q) : TensorProduct K_q A B :=
  ∑ i, ∑ m, eA.symm (Pi.single i (t i m)) ⊗ₜ[K_q] eB.symm (Pi.single m 1)

lemma c2MatTensorAdd_zero {K_q K_Q A B : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    [AddCommGroup A] [Module K_q A] [Module K_Q A] [IsScalarTower K_q K_Q A]
    [AddCommGroup B] [Module K_q B] {a₀ b : ℕ}
    (eA : A ≃ₗ[K_Q] (Fin a₀ → K_Q)) (eB : B ≃ₗ[K_q] (Fin b → K_q)) :
    c2MatTensorAdd eA eB 0 = 0 := by simp [c2MatTensorAdd]

lemma c2MatTensorAdd_add {K_q K_Q A B : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    [AddCommGroup A] [Module K_q A] [Module K_Q A] [IsScalarTower K_q K_Q A]
    [AddCommGroup B] [Module K_q B] {a₀ b : ℕ}
    (eA : A ≃ₗ[K_Q] (Fin a₀ → K_Q)) (eB : B ≃ₗ[K_q] (Fin b → K_q))
    (t₁ t₂ : Fin a₀ → Fin b → K_Q) :
    c2MatTensorAdd eA eB (t₁ + t₂) = c2MatTensorAdd eA eB t₁ + c2MatTensorAdd eA eB t₂ := by
  simp only [c2MatTensorAdd, Pi.add_apply, Pi.single_add, map_add, TensorProduct.add_tmul,
    Finset.sum_add_distrib]

lemma c2MatTensorAdd_tmul {K_q K_Q A B : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    [AddCommGroup A] [Module K_q A] [Module K_Q A] [IsScalarTower K_q K_Q A]
    [AddCommGroup B] [Module K_q B] {a₀ b : ℕ}
    (eA : A ≃ₗ[K_Q] (Fin a₀ → K_Q)) (eB : B ≃ₗ[K_q] (Fin b → K_q))
    (u : Fin a₀ → K_Q) (w : Fin b → K_q) :
    c2MatTensorAdd eA eB (fun i m => algebraMap K_q K_Q (w m) * u i) =
      eA.symm u ⊗ₜ[K_q] eB.symm w := by
  have hu : u = ∑ i, Pi.single i (u i) := funext fun j => by simp [Pi.single_apply]
  have hw : w = ∑ m, w m • Pi.single m (1 : K_q) := funext fun j => by simp [Pi.single_apply]
  conv_rhs => rw [hu, hw, map_sum, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, ← TensorProduct.smul_tmul, ← algebraMap_smul K_Q (w m), ← map_smul]
  congr 2; ext j; simp [Pi.single_apply, smul_eq_mul]

lemma c2MatTensorAdd_inj_of_valid {f : ℤ[X]} {M : F3ClBGe2Model f.natDegree}
    {eT : Perm (Fin f.natDegree)} (hToFrom : ∀ t, c2ToTensorQ M (c2FromTensorQ M eT t) = t)
    [Fact (Nat.Prime M.p)] {eF : (Fin M.dQ → ZMod M.p) ≃ GaloisField M.p M.dQ}
    {alg : Algebra (GaloisField M.p M.f₀) (GaloisField M.p M.dQ)}
    {A B : Type} [AddCommGroup A] [Module (GaloisField M.p M.f₀) A]
    [Module (GaloisField M.p M.dQ) A] [IsScalarTower (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) A]
    [AddCommGroup B] [Module (GaloisField M.p M.f₀) B]
    {eA : A ≃ₗ[GaloisField M.p M.dQ] (Fin M.a₀ → GaloisField M.p M.dQ)}
    {eB : B ≃ₗ[GaloisField M.p M.f₀] (Fin M.b → GaloisField M.p M.f₀)}
    {ι : (Fin M.e → ZMod M.p) ≃+ TensorProduct (GaloisField M.p M.f₀) A B}
    (hvi : ∀ x, M.idxVec (M.vecIdx x) = x)
    (hι_mat : ∀ x, ι (M.vecIdx x) = c2MatTensorAdd eA eB fun i m => eF (M.toTensor x i m)) :
    Function.Injective (c2MatTensorAdd eA eB) := by
  let ρ : Fin (M.p ^ M.dQ) ≃ GaloisField M.p M.dQ := (zvecEquivFin M.p M.dQ M.hp).symm.trans eF
  intro t₁ t₂ h
  let q₁ := fun i m => ρ.symm (t₁ i m); let q₂ := fun i m => ρ.symm (t₂ i m)
  let x₁ := c2FromTensorQ M eT q₁; let x₂ := c2FromTensorQ M eT q₂
  have hx : ∀ q, (fun i m => eF (M.toTensor (c2FromTensorQ M eT q) i m)) = fun i m => ρ (q i m) := fun q => by
    ext i m; have hm := congrFun (congrFun (hToFrom q) i) m
    rw [← Equiv.symm_apply_apply (zvecEquivFin M.p M.dQ M.hp) (M.toTensor (c2FromTensorQ M eT q) i m)]
    change eF ((zvecEquivFin M.p M.dQ M.hp).symm (c2ToTensorQ M (c2FromTensorQ M eT q) i m)) = ρ (q i m)
    rw [hm]; rfl
  have h1 : ι (M.vecIdx x₁) = c2MatTensorAdd eA eB t₁ := by
    rw [hι_mat, hx q₁]; congr 1; ext i m; exact ρ.apply_symm_apply _
  have h2 : ι (M.vecIdx x₂) = c2MatTensorAdd eA eB t₂ := by
    rw [hι_mat, hx q₂]; congr 1; ext i m; exact ρ.apply_symm_apply _
  have hx12 : x₁ = x₂ := hvi x₁ ▸ hvi x₂ ▸ congrArg M.idxVec (ι.injective (h1.trans (h.trans h2.symm)))
  ext i m
  exact ρ.symm.injective (congrFun (congrFun (hToFrom q₁ ▸ hToFrom q₂ ▸ congrArg (c2ToTensorQ M) hx12) i) m)

lemma c2TensorPerm?_spec_full {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} (hV : F3ClBGe2Model.Valid f a ℓ M)
    {eT : Perm (Fin f.natDegree)} (heT : c2TensorPermTable? M = some eT)
    {TA : (Fin M.a₀ → Fin (M.p ^ M.dQ)) → (Fin M.a₀ → Fin (M.p ^ M.dQ))}
    {LB : Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)}
    [Fact (Nat.Prime M.p)] (eF : (Fin M.dQ → ZMod M.p) ≃ GaloisField M.p M.dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF M.fqData.oneVec = 1)
    (heAdd : ∀ x y, eF (fun t => x t + y t) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul M.fqData x y) = eF x * eF y)
    (alg : Algebra (GaloisField M.p M.f₀) (GaloisField M.p M.dQ))
    {A B : Type} [AddCommGroup A] [Module (GaloisField M.p M.f₀) A]
    [Module (GaloisField M.p M.dQ) A] [IsScalarTower (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) A]
    [AddCommGroup B] [Module (GaloisField M.p M.f₀) B]
    (eA : A ≃ₗ[GaloisField M.p M.dQ] (Fin M.a₀ → GaloisField M.p M.dQ))
    (eB : B ≃ₗ[GaloisField M.p M.f₀] (Fin M.b → GaloisField M.p M.f₀))
    (φ : Fin f.natDegree ≃ (Fin M.e → ZMod M.p))
    (ι : (Fin M.e → ZMod M.p) ≃+ TensorProduct (GaloisField M.p M.f₀) A B)
    (hφ : ∀ x, φ x = M.vecIdx x)
    (hι_mat : ∀ x, ι (M.vecIdx x) = c2MatTensorAdd eA eB fun i m => eF (M.toTensor x i m))
    (σA : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ)
    (σB : GaloisField M.p M.f₀ ≃+* GaloisField M.p M.f₀)
    (hσAB : ∀ c, algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) (σB c) =
      σA (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) c))
    (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hfA_add : ∀ u v, fA (u + v) = fA u + fA v)
    (hfA_smul : ∀ (c : GaloisField M.p M.dQ) u, fA (c • u) = σA c • fA u)
    (hTA : ∀ u i, ((zvecEquivFin M.p M.dQ M.hp).symm.trans eF) (TA u i) =
      fA (fun j => ((zvecEquivFin M.p M.dQ M.hp).symm.trans eF) (u j)) i)
    (Bmat : Fin M.b → Fin M.b → GaloisField M.p M.f₀)
    (hLB : ∀ m' m, ((zvecEquivFin M.p M.dQ M.hp).symm.trans eF) (LB m' m) =
      algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) (Bmat m' m))
    (fB : Perm (Fin M.b → GaloisField M.p M.f₀))
    (hfB : ∀ w m', fB w m' = ∑ m, Bmat m' m * σB (w m)) :
    ∃ π : Perm (Fin f.natDegree),
      c2TensorPerm? eT M (c2FFOpsOfFieldData M.hp M.fqData) TA LB = some π ∧
      π ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ =
        ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ ∧
      (∀ t₁ t₂, (ι.toEquiv.permCongr (φ.permCongr π)) (t₁ + t₂) =
        (ι.toEquiv.permCongr (φ.permCongr π)) t₁ + (ι.toEquiv.permCongr (φ.permCongr π)) t₂) ∧
      ∀ x u w, ι (M.vecIdx x) = eA.symm u ⊗ₜ[GaloisField M.p M.f₀] eB.symm w →
        ι (M.vecIdx (π x)) = eA.symm (fA u) ⊗ₜ[GaloisField M.p M.f₀] eB.symm (fB w) := by
  classical
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  let ops := c2FFOpsOfFieldData M.hp M.fqData
  let ρ : Fin (M.p ^ M.dQ) ≃ K_Q := (zvecEquivFin M.p M.dQ M.hp).symm.trans eF
  have hdQ1 : 1 ≤ M.dQ := by rw [M.hdQ]; exact Nat.mul_pos hV.2.1 hV.1
  have hT := c2FFOps_transport M.hp hdQ1 he0 he1 heAdd heMul
  obtain ⟨eT', heT', hFromTo, hToFrom⟩ := c2TensorPermTable?_spec hV
  have hTeq : eT = eT' := Option.some.inj (heT.symm.trans heT'); subst hTeq
  have hvi := hV.2.2.2.2.2.2.1; have h0 := hV.2.2.2.2.2.2.2.2.1
  have hfold_sum : ∀ (l : List (Fin M.b)) (g : Fin M.b → Fin (M.p ^ M.dQ)),
      l.Nodup → ρ (l.foldl (fun acc m => ops.add acc (g m)) ops.zero) = ∑ m ∈ l.toFinset, ρ (g m) := by
    intro l g hnd
    have hacc : ∀ (xs : List (Fin M.b)) (init : Fin (M.p ^ M.dQ)), xs.Nodup →
        ρ (xs.foldl (fun acc m => ops.add acc (g m)) init) = ρ init + ∑ m ∈ xs.toFinset, ρ (g m) := by
      intro xs; induction xs with
      | nil => intro init _; simp
      | cons x xs ih =>
        intro init hnd'
        rw [List.foldl_cons, ih _ (List.nodup_cons.1 hnd').2, hT.2.2.1, List.toFinset_cons,
          Finset.sum_insert (List.mem_toFinset.not.2 (List.nodup_cons.1 hnd').1), add_assoc]
    rw [hacc l ops.zero hnd, hT.1, zero_add]
  have hApp_eq : ∀ t i m', ρ (c2ApplyTensorAB ops TA LB t i m') =
      ∑ m : Fin M.b, algebraMap K_q K_Q (Bmat m' m) * fA (fun j => ρ (t j m)) i := fun t i m' => by
    rw [c2ApplyTensorAB]; dsimp only
    rw [hfold_sum (List.finRange M.b) (fun m => ops.mul (LB m' m) (TA (fun i' => t i' m) i)) (List.nodup_finRange _)]
    simp only [List.toFinset_finRange]
    exact Finset.sum_congr rfl fun m _ => by rw [hT.2.2.2.2.1, hLB m' m, hTA]
  let fBij := c2ApplyTensorAB ops TA LB
  have hBij : Function.Bijective fBij := by
    refine Finite.injective_iff_bijective.1 fun t₁ t₂ h => ?_
    have hmat : ∀ t, c2MatTensorAdd eA eB (fun i m' => ρ (fBij t i m')) =
        ∑ m : Fin M.b, eA.symm (fA (fun j => ρ (t j m))) ⊗ₜ[K_q] eB.symm (fun m' => Bmat m' m) := fun t => by
      rw [c2MatTensorAdd]; dsimp only [fBij]; simp_rw [hApp_eq]
      have hsing : ∀ (m' : Fin M.b) (i : Fin M.a₀),
          Pi.single i (∑ m : Fin M.b, algebraMap K_q K_Q (Bmat m' m) * fA (fun j => ρ (t j m)) i) =
            ∑ m : Fin M.b, algebraMap K_q K_Q (Bmat m' m) • Pi.single i (fA (fun j => ρ (t j m)) i) := fun m' i => by
        ext j; by_cases hj : j = i
        · subst hj; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj, mul_zero,
            Finset.sum_const_zero]
      simp_rw [hsing, map_sum, map_smul, algebraMap_smul, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcol : eB.symm (fun m' => Bmat m' m) = ∑ m' : Fin M.b, Bmat m' m • eB.symm (Pi.single m' (1 : K_q)) :=
        eB.injective (by ext k; simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul])
      simp_rw [← TensorProduct.tmul_sum, ← hcol, ← TensorProduct.sum_tmul, ← map_sum]
      congr 2; ext i; simp [Finset.sum_apply, Pi.single_apply]
    have h_eq : ∑ m : Fin M.b, eA.symm (fA (fun j => ρ (t₁ j m))) ⊗ₜ[K_q] eB.symm (fun m' => Bmat m' m) =
        ∑ m : Fin M.b, eA.symm (fA (fun j => ρ (t₂ j m))) ⊗ₜ[K_q] eB.symm (fun m' => Bmat m' m) := by
      rw [← hmat t₁, ← hmat t₂]; congr 1; ext i m'; exact congrArg ρ (congrFun (congrFun h i) m')
    have hBmat_col : ∀ m : Fin M.b, (fun m' => Bmat m' m) = fB (Pi.single m 1) := fun m => by
      ext m'; simp [hfB, Pi.single_apply]
    ext i m₀
    let φm : (Fin M.b → K_q) →ₗ[K_q] K_q :=
      { toFun := fun w => σB (fB.symm w m₀)
        map_add' := fun w₁ w₂ => by
          have hfadd : ∀ u v, fB (u + v) = fB u + fB v := fun u v => funext fun j => by
            simp only [hfB, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
          have hinjB : fB.symm (w₁ + w₂) = fB.symm w₁ + fB.symm w₂ :=
            fB.injective (by rw [hfadd, fB.apply_symm_apply, fB.apply_symm_apply, fB.apply_symm_apply])
          rw [hinjB, Pi.add_apply, map_add]
        map_smul' := fun c w => by
          have hfsm : ∀ (d : K_q) u, fB (d • u) = σB d • fB u := fun d u => funext fun j => by
            simp only [hfB, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          have hinjB : fB.symm (c • w) = σB.symm c • fB.symm w :=
            fB.injective (by rw [hfsm, RingEquiv.apply_symm_apply, fB.apply_symm_apply, fB.apply_symm_apply])
          rw [hinjB, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]; rfl }
    have hφm : ∀ m : Fin M.b, φm (fun m' => Bmat m' m) = if m = m₀ then 1 else 0 := fun m => by
      change σB (fB.symm (fun m' => Bmat m' m) m₀) = _
      rw [hBmat_col m, fB.symm_apply_apply, Pi.single_apply]
      by_cases hm : m = m₀
      · subst hm; simp
      · simp [hm, Ne.symm hm]
    let ψ : TensorProduct K_q A B →ₗ[K_q] A := TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun y => φm (eB y) • x
            map_add' := fun y₁ y₂ => by rw [map_add, map_add, add_smul]
            map_smul' := fun c y => by simp [smul_eq_mul, smul_smul] }
        map_add' := fun x₁ x₂ => by ext y; simp [smul_add]
        map_smul' := fun c x => by ext y; change φm (eB y) • (c • x) = c • (φm (eB y) • x); rw [smul_comm] }
    have hψ : ∀ x y, ψ (x ⊗ₜ[K_q] y) = φm (eB y) • x := fun _ _ => rfl
    have hsum_apply := congrArg ψ h_eq
    rw [map_sum, map_sum] at hsum_apply
    have hsum_eval : ∀ u : Fin M.b → A,
        (∑ m : Fin M.b, ψ (u m ⊗ₜ[K_q] eB.symm (fun m' => Bmat m' m))) = u m₀ := fun u => by
      have ht : ∀ m, ψ (u m ⊗ₜ[K_q] eB.symm (fun m' => Bmat m' m)) = if m = m₀ then u m else 0 := fun m => by
        rw [hψ, eB.apply_symm_apply, hφm]; split_ifs <;> simp
      simp_rw [ht]; simp
    rw [hsum_eval, hsum_eval] at hsum_apply
    exact congrArg Fin.val (ρ.injective (congrFun (fA.injective (eA.symm.injective hsum_apply)) i))
  let F := fun x => c2FromTensorQ M eT (fBij (c2ToTensorQ M x))
  have hF_bij : Function.Bijective F :=
    (Function.bijective_iff_has_inverse.2 ⟨c2ToTensorQ M, hToFrom, hFromTo⟩).comp
      (hBij.comp (Function.bijective_iff_has_inverse.2 ⟨c2FromTensorQ M eT, hFromTo, hToFrom⟩))
  obtain ⟨π, hπ_some, hπ_eq⟩ := c2PermOfFun_complete hF_bij
  have hπ_to : ∀ x, c2ToTensorQ M (π x) = fBij (c2ToTensorQ M x) := fun x => by
    rw [hπ_eq x]; exact hToFrom _
  have hρ_to : ∀ x i m, ρ (c2ToTensorQ M x i m) = eF (M.toTensor x i m) := fun x i m => by
    simp [ρ, c2ToTensorQ]
  refine ⟨π, hπ_some, ?_, ?_, fun x u w hxw => ?_⟩
  · have hinj_add := c2MatTensorAdd_inj_of_valid hToFrom hvi hι_mat (eF := eF) (alg := alg)
    have hzero : ∀ i m, c2ToTensorQ M ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ i m = ops.zero := by
      have hz := hι_mat ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩
      rw [h0, map_zero] at hz
      have hzz := hinj_add (hz.symm.trans (c2MatTensorAdd_zero eA eB).symm)
      intro i m; apply ρ.injective; rw [hT.1, hρ_to]; exact congrFun (congrFun hzz i) m
    have hfa0 : fA 0 = 0 := by
      have h := hfA_add 0 0; rw [add_zero] at h; exact add_left_cancel (by rw [add_zero]; exact h.symm)
    have hπ0 : c2ToTensorQ M (π ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩) =
        c2ToTensorQ M ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ := by
      have hT0 : ρ ops.zero = 0 := hT.1
      have hzero_f : ∀ m, (fun j : Fin M.a₀ => ρ (c2ToTensorQ M
          ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ j m)) = 0 :=
        fun m => funext fun j => by rw [hzero, hT0]; rfl
      ext i m'; apply congrArg Fin.val (ρ.injective (by
        rw [hπ_to]; dsimp only [fBij]; rw [hApp_eq, hzero i m', hT0]
        simp_rw [hzero_f, hfa0, Pi.zero_apply, mul_zero, Finset.sum_const_zero]))
    exact (hFromTo _).symm.trans ((congrArg (c2FromTensorQ M eT) hπ0).trans (hFromTo _))
  · have hinj_add := c2MatTensorAdd_inj_of_valid hToFrom hvi hι_mat (eF := eF) (alg := alg)
    intro t₁ t₂
    have hmt : ∀ t, c2MatTensorAdd eA eB (fun i m => ρ (c2ToTensorQ M (φ.symm (ι.symm t)) i m)) = t := fun t => by
      simp_rw [hρ_to]
      have h1 := (hι_mat (φ.symm (ι.symm t))).symm
      rw [← hφ, φ.apply_symm_apply, ι.apply_symm_apply] at h1; exact h1
    have hadd_to : (fun i m => ρ (c2ToTensorQ M (φ.symm (ι.symm (t₁ + t₂))) i m)) =
        (fun i m => ρ (c2ToTensorQ M (φ.symm (ι.symm t₁)) i m)) +
        (fun i m => ρ (c2ToTensorQ M (φ.symm (ι.symm t₂)) i m)) :=
      hinj_add (by rw [hmt (t₁ + t₂), c2MatTensorAdd_add, hmt t₁, hmt t₂])
    have hadd_pi : (fun i m' => ρ (c2ToTensorQ M (π (φ.symm (ι.symm (t₁ + t₂)))) i m')) =
        (fun i m' => ρ (c2ToTensorQ M (π (φ.symm (ι.symm t₁))) i m')) +
        (fun i m' => ρ (c2ToTensorQ M (π (φ.symm (ι.symm t₂))) i m')) := by
      ext i m'; simp only [Pi.add_apply]; rw [hπ_to, hπ_to, hπ_to]
      dsimp only [fBij]; rw [hApp_eq, hApp_eq, hApp_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcol : (fun j => ρ (c2ToTensorQ M (φ.symm (ι.symm (t₁ + t₂))) j m)) =
          (fun j => ρ (c2ToTensorQ M (φ.symm (ι.symm t₁)) j m)) +
          (fun j => ρ (c2ToTensorQ M (φ.symm (ι.symm t₂)) j m)) := funext fun j =>
        congrFun (congrFun hadd_to j) m
      rw [hcol, hfA_add, Pi.add_apply, mul_add]
    have hfin := congrArg (c2MatTensorAdd eA eB) hadd_pi
    rw [c2MatTensorAdd_add] at hfin; simp_rw [hρ_to] at hfin
    have hL_eval : ∀ t, (ι.toEquiv.permCongr (φ.permCongr π)) t =
        c2MatTensorAdd eA eB (fun i m => eF (M.toTensor (π (φ.symm (ι.symm t))) i m)) := fun t => by
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, hφ, ← hι_mat]; rfl
    rw [← hL_eval, ← hL_eval, ← hL_eval] at hfin; exact hfin
  · have hinj_add := c2MatTensorAdd_inj_of_valid hToFrom hvi hι_mat (eF := eF) (alg := alg)
    have hx_t : (fun i m => ρ (c2ToTensorQ M x i m)) = fun i m => algebraMap K_q K_Q (w m) * u i := by
      apply hinj_add; rw [c2MatTensorAdd_tmul]; simp_rw [hρ_to]
      have hx1 := hι_mat x; rw [hxw] at hx1; exact hx1.symm
    rw [hι_mat (π x)]
    have hmat_π : (fun i m' => eF (M.toTensor (π x) i m')) =
        fun i m' => algebraMap K_q K_Q (fB w m') * fA u i := by
      ext i m'; rw [← hρ_to, hπ_to]; dsimp only [fBij]; rw [hApp_eq]
      have hu_col : ∀ m, (fun j => ρ (c2ToTensorQ M x j m)) = algebraMap K_q K_Q (w m) • u := fun m => by
        ext j; simpa [algebraMap_smul, smul_eq_mul] using congrFun (congrFun hx_t j) m
      conv_rhs => rw [hfB, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hu_col m, hfA_smul, Pi.smul_apply, smul_eq_mul, map_mul, hσAB]; ring
    rw [hmat_π, c2MatTensorAdd_tmul]

/-- Unpacked algebraic context for a valid `F3ClBGe2Model`. -/
structure C2Ctx (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (M : F3ClBGe2Model f.natDegree) where
  hV : F3ClBGe2Model.Valid f a ℓ M
  hpF : Fact (Nat.Prime M.p)
  eF : (Fin M.dQ → ZMod M.p) ≃ GaloisField M.p M.dQ
  alg : Algebra (GaloisField M.p M.f₀) (GaloisField M.p M.dQ)
  he0 : eF (fun _ => 0) = 0
  he1 : eF M.fqData.oneVec = 1
  heAdd : ∀ x y, eF (fun t => x t + y t) = eF x + eF y
  heMul : ∀ x y, eF (c2FQMul M.fqData x y) = eF x * eF y
  halg : ∀ x : GaloisField M.p M.dQ,
    x ∈ Set.range (@algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) _ _ alg) ↔
      x ^ (M.p ^ M.f₀) = x
  A : Type
  B : Type
  instAG_A : AddCommGroup A
  instMod_qA : Module (GaloisField M.p M.f₀) A
  instMod_QA : Module (GaloisField M.p M.dQ) A
  instTower : IsScalarTower (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) A
  instAG_B : AddCommGroup B
  instMod_qB : Module (GaloisField M.p M.f₀) B
  φ : Fin f.natDegree ≃ (Fin M.e → ZMod M.p)
  ι : (Fin M.e → ZMod M.p) ≃+ TensorProduct (GaloisField M.p M.f₀) A B
  eA : A ≃ₗ[GaloisField M.p M.dQ] (Fin M.a₀ → GaloisField M.p M.dQ)
  eB : B ≃ₗ[GaloisField M.p M.f₀] (Fin M.b → GaloisField M.p M.f₀)
  hφ : ∀ x, φ x = M.vecIdx x
  hφs : ∀ v, φ.symm v = M.idxVec v
  hι_mat : ∀ x, ι (M.vecIdx x) = c2MatTensorAdd eA eB fun i m => eF (M.toTensor x i m)
  hArank : Module.finrank (GaloisField M.p M.dQ) A = M.a₀
  hBrank : Module.finrank (GaloisField M.p M.f₀) B = M.b
  hG0_le_Gam : (((MulAction.stabilizer (GalLab f ℓ)
      (⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ : Fin f.natDegree)).map
      (GalLab f ℓ).subtype).map (permCongrHom φ).toMonoidHom).map (permCongrHom ι.toEquiv).toMonoidHom ≤
    GammaL (GaloisField M.p M.f₀) (TensorProduct (GaloisField M.p M.f₀) A B)
  hG0_split : ∀ g ∈ (((MulAction.stabilizer (GalLab f ℓ)
      (⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ : Fin f.natDegree)).map
      (GalLab f ℓ).subtype).map (permCongrHom φ).toMonoidHom).map (permCongrHom ι.toEquiv).toMonoidHom,
    ∃ (σ : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ)
      (σB : GaloisField M.p M.f₀ ≃+* GaloisField M.p M.f₀) (gA : Perm A) (gB : Perm B),
      (∀ c, algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) (σB c) =
        σ (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) c)) ∧
      (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
      (∀ (c : GaloisField M.p M.dQ) u, gA (c • u) = σ c • gA u) ∧
      (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
      (∀ (c : GaloisField M.p M.f₀) w, gB (c • w) = σB c • gB w) ∧
      ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w
  X : Subgroup (Perm A)
  hXcl : IsClassicalMatrixGroup M.p M.dQ M.a₀ (X.map (permCongrHom eA.toEquiv).toMonoidHom)
  hXpol : let G₀' := (((MulAction.stabilizer (GalLab f ℓ)
      (⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ : Fin f.natDegree)).map
      (GalLab f ℓ).subtype).map (permCongrHom φ).toMonoidHom).map (permCongrHom ι.toEquiv).toMonoidHom
    match M.polar.xType with
    | .sl => X.map (permCongrHom eA.toEquiv).toMonoidHom =
        SLV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)
    | .sp => ∃ Bmat, M.polar.spB = some Bmat ∧
        ∃ Bform : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ),
          Bform.IsAlt ∧ Bform.Nondegenerate ∧
          (∀ u v, Bform u v = ∑ i : Fin M.a₀, ∑ j : Fin M.a₀, u i * eF (Bmat i j) * v j) ∧
          X.map (permCongrHom eA.toEquiv).toMonoidHom =
            Sp (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Bform ∧
          (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B),
            (eA.toEquiv.permCongr gA) ∈ GammaSp (GaloisField M.p M.dQ) _ Bform ∧
            ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w)
    | .su => ∃ Hmat, M.polar.suH = some Hmat ∧
        ∃ (f_u : ℕ) (σ : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ),
          M.dQ = 2 * f_u ∧ σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧ (∀ x, σ x = x ^ (M.p ^ f_u)) ∧
          let H : (Fin M.a₀ → GaloisField M.p M.dQ) → (Fin M.a₀ → GaloisField M.p M.dQ) →
              GaloisField M.p M.dQ :=
            fun u v => ∑ i : Fin M.a₀, ∑ j : Fin M.a₀, σ (u i) * eF (Hmat i j) * v j
          IsHermitianForm σ H ∧
          X.map (permCongrHom eA.toEquiv).toMonoidHom =
            SUV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) H ∧
          (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B),
            (eA.toEquiv.permCongr gA) ∈ GammaUV (GaloisField M.p M.dQ) _ H ∧
            ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w)
    | .orth => ∃ Qmat, M.polar.omegaQ = some Qmat ∧
        ∃ Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ),
          (QuadraticMap.polarBilin Q).Nondegenerate ∧
          (∀ u, Q u = ∑ i : Fin M.a₀, ∑ j : Fin M.a₀,
            if i.1 ≤ j.1 then eF (Qmat i j) * u i * u j else 0) ∧
          X.map (permCongrHom eA.toEquiv).toMonoidHom =
            OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ∧
          (∀ g ∈ G₀', ∃ (gA : Perm A) (gB : Perm B),
            (eA.toEquiv.permCongr gA) ∈ GammaOV (GaloisField M.p M.dQ) _ Q ∧
            ∀ u w, (g : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w)
  Xtilde : Subgroup (Perm (TensorProduct (GaloisField M.p M.f₀) A B))
  hXt_le : Xtilde ≤ (((MulAction.stabilizer (GalLab f ℓ)
      (⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ : Fin f.natDegree)).map
      (GalLab f ℓ).subtype).map (permCongrHom φ).toMonoidHom).map (permCongrHom ι.toEquiv).toMonoidHom
  hXt_norm : (Xtilde.subgroupOf ((((MulAction.stabilizer (GalLab f ℓ)
      (⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩ : Fin f.natDegree)).map
      (GalLab f ℓ).subtype).map (permCongrHom φ).toMonoidHom).map (permCongrHom ι.toEquiv).toMonoidHom)).Normal
  ψ : X →* Xtilde
  hψ_bij : Function.Bijective ψ
  hψ_tmul : ∀ (x : X) (u : A) (w : B),
    (ψ x : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = ((x : Perm A) u) ⊗ₜ[GaloisField M.p M.f₀] w

lemma exists_c2Ctx {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} (hV : F3ClBGe2Model.Valid f a ℓ M) :
    Nonempty (C2Ctx f a ℓ M) := by
  have hV0 := hV
  rcases hV with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨hpF, eF, alg, he0, he1, heAdd, heMul, halg,
     A, B, i1, i2, i3, i4, i5, i6, φ, ι, eA, eB,
     hφ, hφs, hι_mat, hArank, hBrank, hG0_le_Gam, hG0s,
     X, hXcl, hXpol, Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tmul⟩⟩
  exact ⟨⟨hV0, hpF, eF, alg, he0, he1, heAdd, heMul, halg, A, B, i1, i2, i3, i4, i5, i6,
    φ, ι, eA, eB, hφ, hφs, fun x => by simpa [c2MatTensorAdd] using hι_mat x,
    hArank, hBrank, hG0_le_Gam, hG0s, X, hXcl, hXpol, Xtilde, hXt_le, hXt_norm, ψ, hψ_bij, hψ_tmul⟩⟩

namespace C2Ctx

set_option linter.style.haveILetI false

variable {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}

def ops (C : C2Ctx f a ℓ M) : FFOps (M.p ^ M.dQ) := let _ := C; c2FFOpsOfFieldData M.hp M.fqData
def ρ [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) : Fin (M.p ^ M.dQ) ≃ GaloisField M.p M.dQ :=
  (zvecEquivFin M.p M.dQ M.hp).symm.trans C.eF
def src0 (C : C2Ctx f a ℓ M) : Fin f.natDegree :=
  let _ := C; ⟨0, by rw [M.hn]; exact Nat.pow_pos (by have := M.hp; omega)⟩
lemma hdQ1 (C : C2Ctx f a ℓ M) : 1 ≤ M.dQ := by rw [M.hdQ]; exact Nat.mul_pos C.hV.2.1 C.hV.1
lemma hT [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) :
    C.ρ C.ops.zero = 0 ∧ C.ρ C.ops.one = 1 ∧
    (∀ x y, C.ρ (C.ops.add x y) = C.ρ x + C.ρ y) ∧ (∀ x, C.ρ (C.ops.neg x) = -C.ρ x) ∧
    (∀ x y, C.ρ (C.ops.mul x y) = C.ρ x * C.ρ y) ∧
    (∀ x, C.ρ x ≠ 0 → C.ρ (C.ops.inv x) = (C.ρ x)⁻¹) :=
  c2FFOps_transport M.hp C.hdQ1 C.he0 C.he1 C.heAdd C.heMul

lemma heInv [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) :
    ∀ x, C.eF x ≠ 0 → C.eF (c2FQInv M.fqData x) = (C.eF x)⁻¹ := fun x hx => by
  have h := C.hT.2.2.2.2.2 (zvecEquivFin M.p M.dQ M.hp x) (by simpa [C2Ctx.ρ] using hx)
  simpa [C2Ctx.ρ, C2Ctx.ops, c2FFOpsOfFieldData] using h

lemma h01 (C : C2Ctx f a ℓ M) : C.ops.zero ≠ C.ops.one := fun h => by
  letI := C.hpF
  have := congrArg C.ρ h; rw [C.hT.1, C.hT.2.1] at this; exact zero_ne_one this

def eT (C : C2Ctx f a ℓ M) : Perm (Fin f.natDegree) := Classical.choose (c2TensorPermTable?_spec C.hV)
lemma eT_spec (C : C2Ctx f a ℓ M) : c2TensorPermTable? M = some C.eT ∧
    (∀ x, c2FromTensorQ M C.eT (c2ToTensorQ M x) = x) ∧
    (∀ t, c2ToTensorQ M (c2FromTensorQ M C.eT t) = t) :=
  Classical.choose_spec (c2TensorPermTable?_spec C.hV)

def inGammaX [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (h : Perm (Fin M.a₀ → GaloisField M.p M.dQ)) : Prop :=
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  match M.polar.xType with
  | .sl => h ∈ GammaL K_Q V
  | .sp => ∃ Bmat, M.polar.spB = some Bmat ∧
      ∃ Bform : LinearMap.BilinForm K_Q V, Bform.IsAlt ∧ Bform.Nondegenerate ∧
        (∀ u v, Bform u v = ∑ i, ∑ j, u i * C.eF (Bmat i j) * v j) ∧ h ∈ GammaSp K_Q V Bform
  | .su => ∃ Hmat, M.polar.suH = some Hmat ∧
      ∃ (f_u : ℕ) (σ : K_Q ≃+* K_Q), M.dQ = 2 * f_u ∧ σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧
        (∀ x, σ x = x ^ (M.p ^ f_u)) ∧
        let H := fun u v : V => ∑ i, ∑ j, σ (u i) * C.eF (Hmat i j) * v j
        IsHermitianForm σ H ∧ h ∈ GammaUV K_Q V H
  | .orth => ∃ Qmat, M.polar.omegaQ = some Qmat ∧
      ∃ Q : QuadraticForm K_Q V, (QuadraticMap.polarBilin Q).Nondegenerate ∧
        (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) ∧
        h ∈ GammaOV K_Q V Q

lemma inGammaX_one [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) :
    C.inGammaX (1 : Perm (Fin M.a₀ → GaloisField M.p M.dQ)) := by
  have hpol := C.hXpol; cases hx : M.polar.xType <;> simp only [inGammaX, hx] at hpol ⊢
  · exact (GammaL _ _).one_mem
  · obtain ⟨Bmat, h1, Bf, h2, h3, h4, _, _⟩ := hpol; exact ⟨Bmat, h1, Bf, h2, h3, h4, (GammaSp _ _ Bf).one_mem⟩
  · obtain ⟨Hm, h1, fu, σ, h2, h3, h4, h5, h6, _, _⟩ := hpol
    exact ⟨Hm, h1, fu, σ, h2, h3, h4, h5, h6, (GammaUV _ _ _).one_mem⟩
  · obtain ⟨Qm, h1, Q, h2, h3, _, _⟩ := hpol; exact ⟨Qm, h1, Q, h2, h3, (GammaOV _ _ Q).one_mem⟩

lemma inGammaX_mul [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {h₁ h₂ : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (h1 : C.inGammaX h₁) (h2 : C.inGammaX h₂) : C.inGammaX (h₁ * h₂) := by
  cases hx : M.polar.xType <;> simp only [inGammaX, hx] at h1 h2 ⊢
  · exact (GammaL _ _).mul_mem h1 h2
  · obtain ⟨Bm1, hb1, Bf1, hA1, hN1, hE1, hm1⟩ := h1
    obtain ⟨Bm2, hb2, Bf2, hA2, hN2, hE2, hm2⟩ := h2
    obtain rfl : Bm1 = Bm2 := Option.some.inj (hb1.symm.trans hb2)
    have hBf : Bf1 = Bf2 := LinearMap.BilinForm.ext fun u v => (hE1 u v).trans (hE2 u v).symm
    subst hBf; exact ⟨Bm1, hb1, Bf1, hA1, hN1, hE1, (GammaSp _ _ Bf1).mul_mem hm1 hm2⟩
  · obtain ⟨Hm1, hs1, fu1, σ1, hq1, hs1', hn1, hp1, hH1, hm1⟩ := h1
    obtain ⟨Hm2, hs2, fu2, σ2, hq2, hs2', hn2, hp2, hH2, hm2⟩ := h2
    obtain rfl : Hm1 = Hm2 := Option.some.inj (hs1.symm.trans hs2)
    have hfu : fu1 = fu2 := by omega
    subst hfu
    have hσ : σ1 = σ2 := RingEquiv.ext fun x => (hp1 x).trans (hp2 x).symm
    subst hσ; exact ⟨Hm1, hs1, fu1, σ1, hq1, hs1', hn1, hp1, hH1, (GammaUV _ _ _).mul_mem hm1 hm2⟩
  · obtain ⟨Qm1, hq1, Q1, hN1, hE1, hm1⟩ := h1
    obtain ⟨Qm2, hq2, Q2, hN2, hE2, hm2⟩ := h2
    obtain rfl : Qm1 = Qm2 := Option.some.inj (hq1.symm.trans hq2)
    have hQ : Q1 = Q2 := QuadraticMap.ext fun u => (hE1 u).trans (hE2 u).symm
    subst hQ; exact ⟨Qm1, hq1, Q1, hN1, hE1, (GammaOV _ _ Q1).mul_mem hm1 hm2⟩

lemma inGammaX_inv [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {h : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hh : C.inGammaX h) : C.inGammaX h⁻¹ := by
  cases hx : M.polar.xType <;> simp only [inGammaX, hx] at hh ⊢
  · exact (GammaL _ _).inv_mem hh
  · obtain ⟨Bm, hb, Bf, hA, hN, hE, hm⟩ := hh; exact ⟨Bm, hb, Bf, hA, hN, hE, (GammaSp _ _ Bf).inv_mem hm⟩
  · obtain ⟨Hm, hs, fu, σ, hq, hs', hn, hp, hH, hm⟩ := hh
    exact ⟨Hm, hs, fu, σ, hq, hs', hn, hp, hH, (GammaUV _ _ _).inv_mem hm⟩
  · obtain ⟨Qm, hq, Q, hN, hE, hm⟩ := hh; exact ⟨Qm, hq, Q, hN, hE, (GammaOV _ _ Q).inv_mem hm⟩

def A₀ (C : C2Ctx f a ℓ M) : Subgroup (Perm (Fin f.natDegree)) where
  carrier := {g | g C.src0 = C.src0 ∧
    letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    let L := C.ι.toEquiv.permCongr (C.φ.permCongr g)
    (∀ t₁ t₂, (L : Perm _) (t₁ + t₂) = L t₁ + L t₂) ∧
    ∃ (σ : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ)
      (σB : GaloisField M.p M.f₀ ≃+* GaloisField M.p M.f₀) (gA : Perm C.A) (gB : Perm C.B),
      (∀ c, algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) (σB c) =
        σ (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) c)) ∧
      (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
      (∀ (c : GaloisField M.p M.dQ) u, gA (c • u) = σ c • gA u) ∧
      (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
      (∀ (c : GaloisField M.p M.f₀) w, gB (c • w) = σB c • gB w) ∧
      (∀ u w, (L : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA u ⊗ₜ[GaloisField M.p M.f₀] gB w) ∧
      C.inGammaX (C.eA.toEquiv.permCongr gA)}
  one_mem' := by
    letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    refine ⟨rfl, fun t₁ t₂ => by simp [Equiv.permCongr_apply, map_add],
      RingEquiv.refl _, RingEquiv.refl _, 1, 1, fun _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun u w => by
      simp [Equiv.permCongr_apply], ?_⟩
    rw [show C.eA.toEquiv.permCongr (1 : Perm C.A) = 1 from Equiv.ext fun _ => by simp [Equiv.permCongr_apply]]
    exact C.inGammaX_one
  mul_mem' := by
    letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    rintro g₁ g₂ ⟨hs1, hadd1, σ₁, σB₁, gA₁, gB₁, hc1, ha1, hsm1, hb1, hbs1, ht1, hx1⟩
      ⟨hs2, hadd2, σ₂, σB₂, gA₂, gB₂, hc2, ha2, hsm2, hb2, hbs2, ht2, hx2⟩
    refine ⟨by simp [hs1, hs2], fun t₁ t₂ => ?_,
      σ₁ * σ₂, σB₁ * σB₂, gA₁ * gA₂, gB₁ * gB₂,
      fun c => by change algebraMap _ _ (σB₁ (σB₂ c)) = σ₁ (σ₂ (algebraMap _ _ c)); rw [hc1, hc2],
      fun u₁ u₂ => by simp [ha1, ha2],
      fun c u => by simp [hsm1, hsm2],
      fun w₁ w₂ => by simp [hb1, hb2],
      fun c w => by simp [hbs1, hbs2],
      fun u w => ?_,
      ?_⟩
    · have hm : ∀ t, C.ι.toEquiv.permCongr (C.φ.permCongr (g₁ * g₂)) t =
          C.ι.toEquiv.permCongr (C.φ.permCongr g₁) (C.ι.toEquiv.permCongr (C.φ.permCongr g₂) t) := fun t => by
        simp [Equiv.permCongr_apply, Perm.mul_apply]
      rw [hm, hadd2, hadd1, ← hm, ← hm]
    · have hm : C.ι.toEquiv.permCongr (C.φ.permCongr (g₁ * g₂)) (u ⊗ₜ w) =
          C.ι.toEquiv.permCongr (C.φ.permCongr g₁) (C.ι.toEquiv.permCongr (C.φ.permCongr g₂) (u ⊗ₜ w)) := by
        simp [Equiv.permCongr_apply, Perm.mul_apply]
      rw [hm, ht2, ht1]; simp only [Perm.mul_apply]
    · rw [show C.eA.toEquiv.permCongr (gA₁ * gA₂) = C.eA.toEquiv.permCongr gA₁ * C.eA.toEquiv.permCongr gA₂ from
        Equiv.ext fun _ => by simp [Equiv.permCongr_apply, Perm.mul_apply]]
      exact C.inGammaX_mul hx1 hx2
  inv_mem' := by
    letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    rintro g ⟨hs, hadd, σ, σB, gA, gB, hc, ha, hsm, hb, hbs, ht, hx⟩
    have ha' : ∀ u₁ u₂, gA⁻¹ (u₁ + u₂) = gA⁻¹ u₁ + gA⁻¹ u₂ := fun u₁ u₂ => gA.injective (by simp [ha])
    have hsm' : ∀ (c : GaloisField M.p M.dQ) u, gA⁻¹ (c • u) = σ.symm c • gA⁻¹ u := fun c u =>
      gA.injective (by simp [hsm, σ.apply_symm_apply])
    have hb' : ∀ w₁ w₂, gB⁻¹ (w₁ + w₂) = gB⁻¹ w₁ + gB⁻¹ w₂ := fun w₁ w₂ => gB.injective (by simp [hb])
    have hbs' : ∀ (c : GaloisField M.p M.f₀) w, gB⁻¹ (c • w) = σB.symm c • gB⁻¹ w := fun c w =>
      gB.injective (by simp [hbs, σB.apply_symm_apply])
    have hinv_cancel : ∀ a t, C.ι.toEquiv.permCongr (C.φ.permCongr a)
        (C.ι.toEquiv.permCongr (C.φ.permCongr a⁻¹) t) = t := fun a t => by
      simp [Equiv.permCongr_apply, Perm.inv_def]
    have hadd' : ∀ t₁ t₂, (C.ι.toEquiv.permCongr (C.φ.permCongr g⁻¹)) (t₁ + t₂) =
        (C.ι.toEquiv.permCongr (C.φ.permCongr g⁻¹)) t₁ + (C.ι.toEquiv.permCongr (C.φ.permCongr g⁻¹)) t₂ := fun t₁ t₂ => by
      apply (C.ι.toEquiv.permCongr (C.φ.permCongr g)).injective
      rw [hinv_cancel, hadd, hinv_cancel, hinv_cancel]
    refine ⟨g.injective (by simp [hs]), hadd', σ.symm, σB.symm, gA⁻¹, gB⁻¹,
      fun c => σ.injective (by rw [RingEquiv.apply_symm_apply, ← hc, RingEquiv.apply_symm_apply]),
      ha', hsm', hb', hbs', fun u w => ?_, ?_⟩
    · apply (C.ι.toEquiv.permCongr (C.φ.permCongr g)).injective
      have h1 := ht (gA⁻¹ u) (gB⁻¹ w)
      rw [hinv_cancel, h1, show gA (gA⁻¹ u) = u from gA.apply_symm_apply u, show gB (gB⁻¹ w) = w from gB.apply_symm_apply w]
    · rw [show C.eA.toEquiv.permCongr gA⁻¹ = (C.eA.toEquiv.permCongr gA)⁻¹ from rfl]
      exact C.inGammaX_inv hx

def S₀ (C : C2Ctx f a ℓ M) : Subgroup (Perm (Fin f.natDegree)) :=
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  C.Xtilde.map (permCongrHom (C.φ.trans C.ι.toEquiv).symm).toMonoidHom

lemma g0_le_a0 (C : C2Ctx f a ℓ M) : GalLab f ℓ ⊓ MulAction.stabilizer (Perm (Fin f.natDegree)) C.src0 ≤ C.A₀ := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  intro g ⟨hgG, hgs⟩
  let G₀ := MulAction.stabilizer (GalLab f ℓ) C.src0
  let L := C.ι.toEquiv.permCongr (C.φ.permCongr g)
  have hL : L ∈ ((G₀.map (GalLab f ℓ).subtype).map (permCongrHom C.φ).toMonoidHom).map
      (permCongrHom C.ι.toEquiv).toMonoidHom :=
    ⟨C.φ.permCongr g, ⟨g, ⟨⟨g, hgG⟩, hgs, rfl⟩, rfl⟩, rfl⟩
  have hL_add : ∀ t₁ t₂, L (t₁ + t₂) = L t₁ + L t₂ := (C.hG0_le_Gam hL).choose_spec.1
  obtain ⟨σ, σB, gA, gB, hc, ha, hsm, hb, hbs, ht⟩ := C.hG0_split L hL
  refine ⟨hgs, hL_add, σ, σB, gA, gB, hc, ha, hsm, hb, hbs, ht, ?_⟩
  have hpol := C.hXpol
  have hscale_factor : ∀ (gA' : Perm C.A) (gB' : Perm C.B),
      (∀ u w, (L : Perm _) (u ⊗ₜ[GaloisField M.p M.f₀] w) = gA' u ⊗ₜ[GaloisField M.p M.f₀] gB' w) →
      ∃ c : GaloisField M.p M.f₀, c ≠ 0 ∧ ∀ u, gA u = algebraMap _ (GaloisField M.p M.dQ) c • gA' u := by
    intro gA' gB' ht'
    let w₀ : C.B := C.eB.symm (Pi.single ⟨0, by have := M.hb; omega⟩ 1)
    have hw₀ : w₀ ≠ 0 := fun h => by
      have h0 := congrFun (congrArg C.eB h) ⟨0, by have := M.hb; omega⟩
      simp [w₀] at h0
    have hgB0 : gB 0 = 0 := by have h := hb 0 0; rw [add_zero] at h; exact add_left_cancel (by rw [add_zero]; exact h.symm)
    have hgw : C.eB (gB w₀) ≠ 0 := fun h => hw₀ (gB.injective (C.eB.injective (by simpa [hgB0] using h)))
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hgw
    let ψB : C.B →ₗ[GaloisField M.p M.f₀] GaloisField M.p M.f₀ :=
      { toFun := fun w => C.eB w j₀ / C.eB (gB w₀) j₀
        map_add' := fun x y => by simp [add_div]
        map_smul' := fun d x => by simp [smul_eq_mul, mul_div_assoc] }
    have hψB1 : ψB (gB w₀) = 1 := div_self hj₀
    let ψ : TensorProduct (GaloisField M.p M.f₀) C.A C.B →ₗ[GaloisField M.p M.f₀] C.A :=
      TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun y => ψB y • x
              map_add' := fun _ _ => by rw [map_add, add_smul]
              map_smul' := fun d _ => by simp only [map_smul, smul_eq_mul, smul_smul, RingHom.id_apply] }
          map_add' := fun _ _ => by ext; simp [smul_add]
          map_smul' := fun d x => by ext y; change ψB y • (d • x) = d • (ψB y • x); rw [smul_comm] }
    have hc_eq : ∀ u, gA u = ψB (gB' w₀) • gA' u := fun u => by
      have h1 := congrArg ψ ((ht u w₀).symm.trans (ht' u w₀))
      change ψB (gB w₀) • gA u = ψB (gB' w₀) • gA' u at h1
      rwa [hψB1, one_smul] at h1
    have ha0_pos : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
    let u₀ : C.A := C.eA.symm (Pi.single ⟨0, ha0_pos⟩ 1)
    have hu₀ : u₀ ≠ 0 := fun h => by
      have h0 := congrFun (congrArg C.eA h) ⟨0, ha0_pos⟩
      simp [u₀] at h0
    have hgA0 : gA 0 = 0 := by have h := ha 0 0; rw [add_zero] at h; exact add_left_cancel (by rw [add_zero]; exact h.symm)
    have hgu : gA u₀ ≠ 0 := fun h => hu₀ (gA.injective (h.trans hgA0.symm))
    have hc0 : ψB (gB' w₀) ≠ 0 := fun h => hgu (by rw [hc_eq u₀, h, zero_smul])
    exact ⟨ψB (gB' w₀), hc0, fun u => by rw [hc_eq u, algebraMap_smul]⟩
  cases hx : M.polar.xType <;> simp only [inGammaX, hx] at hpol ⊢
  · exact ⟨σ, fun u v => by simp [ha], fun c u => by simp [hsm]⟩
  · obtain ⟨Bmat, hB1, Bf, hAlt, hNd, hBf, _, hGsp⟩ := hpol
    obtain ⟨gA', gB', hgA', ht'⟩ := hGsp L hL
    obtain ⟨c, hc0, hsc⟩ := hscale_factor gA' gB' ht'
    refine ⟨Bmat, hB1, Bf, hAlt, hNd, hBf, ?_⟩
    obtain ⟨σ', d', hd0', ha', hsm', hB'⟩ := hgA'
    let cK := algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) c
    have hcK : cK ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have hsc_eA : ∀ x, C.eA.toEquiv.permCongr gA x = cK • C.eA.toEquiv.permCongr gA' x := fun x => by
      change C.eA (gA (C.eA.symm x)) = cK • C.eA (gA' (C.eA.symm x)); rw [hsc, C.eA.map_smul]
    refine ⟨σ', cK * cK * d', mul_ne_zero (mul_ne_zero hcK hcK) hd0', fun u v => ?_, fun k u => ?_, fun u v => ?_⟩
    · rw [hsc_eA, hsc_eA, hsc_eA, ha', smul_add]
    · rw [hsc_eA, hsc_eA, hsm', smul_comm]
    · rw [hsc_eA, hsc_eA, map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, hB']; ring
  · obtain ⟨Hm, hH1, fu, σu, hdu, hs2, hne, hpow, hHm, _, hGuv⟩ := hpol
    obtain ⟨gA', gB', hgA', ht'⟩ := hGuv L hL
    obtain ⟨c, hc0, hsc⟩ := hscale_factor gA' gB' ht'
    refine ⟨Hm, hH1, fu, σu, hdu, hs2, hne, hpow, hHm, ?_⟩
    obtain ⟨⟨_, ha', _⟩, σ', d', hd0', hsm', hB'⟩ := hgA'
    let cK := algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) c
    have hcK : cK ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have hsc_eA : ∀ x, C.eA.toEquiv.permCongr gA x = cK • C.eA.toEquiv.permCongr gA' x := fun x => by
      change C.eA (gA (C.eA.symm x)) = cK • C.eA (gA' (C.eA.symm x)); rw [hsc, C.eA.map_smul]
    refine ⟨⟨σ', fun u v => ?_, fun k u => ?_⟩, σ', σu cK * cK * d',
      mul_ne_zero (mul_ne_zero (by simpa using (_root_.map_ne_zero σu).2 hcK) hcK) hd0',
      fun k u => ?_, fun u v => ?_⟩
    · rw [hsc_eA, hsc_eA, hsc_eA, ha', smul_add]
    · rw [hsc_eA, hsc_eA, hsm', smul_comm]
    · rw [hsc_eA, hsc_eA, hsm', smul_comm]
    · rw [hsc_eA u, hsc_eA v, hHm.2.1, hHm.2.2.1, hHm.2.1, map_mul, ← hHm.2.2.1, hB']; ring
  · obtain ⟨Qm, hQ1, Q, hNd, hQ, _, hGov⟩ := hpol
    obtain ⟨gA', gB', hgA', ht'⟩ := hGov L hL
    obtain ⟨c, hc0, hsc⟩ := hscale_factor gA' gB' ht'
    refine ⟨Qm, hQ1, Q, hNd, hQ, ?_⟩
    obtain ⟨⟨_, ha', _⟩, σ', d', hd0', hsm', hQ'⟩ := hgA'
    let cK := algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) c
    have hcK : cK ≠ 0 := (_root_.map_ne_zero _).2 hc0
    have hsc_eA : ∀ x, C.eA.toEquiv.permCongr gA x = cK • C.eA.toEquiv.permCongr gA' x := fun x => by
      change C.eA (gA (C.eA.symm x)) = cK • C.eA (gA' (C.eA.symm x)); rw [hsc, C.eA.map_smul]
    refine ⟨⟨σ', fun u v => ?_, fun k u => ?_⟩, σ', cK * cK * d',
      mul_ne_zero (mul_ne_zero hcK hcK) hd0', fun k u => ?_, fun u => ?_⟩
    · rw [hsc_eA, hsc_eA, hsc_eA, ha', smul_add]
    · rw [hsc_eA, hsc_eA, hsm', smul_comm]
    · rw [hsc_eA, hsc_eA, hsm', smul_comm]
    · rw [hsc_eA u, QuadraticMap.map_smul, smul_eq_mul, hQ']; ring

lemma s0_le_g0 (C : C2Ctx f a ℓ M) : C.S₀ ≤ GalLab f ℓ ⊓ MulAction.stabilizer (Perm (Fin f.natDegree)) C.src0 := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  rintro g ⟨L, hL, rfl⟩
  obtain ⟨_, ⟨g', ⟨⟨g0, hgG⟩, hgs, rfl⟩, rfl⟩, hLeq⟩ := C.hXt_le hL
  have h1 : (C.φ.trans C.ι.toEquiv).symm.permCongr L = g0 := by
    have hL' : L = C.ι.toEquiv.permCongr (C.φ.permCongr g0) := hLeq.symm
    rw [hL']; ext x; simp [Equiv.permCongr_apply]
  change ((C.φ.trans C.ι.toEquiv).symm.permCongr L) ∈ _
  rw [h1]; exact ⟨hgG, hgs⟩

lemma s0_le_a0 (C : C2Ctx f a ℓ M) : C.S₀ ≤ C.A₀ := C.s0_le_g0.trans C.g0_le_a0

lemma conj_mem_S_X [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {gA_K xs_K : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hgA : C.inGammaX gA_K)
    (hxs : letI := C.instAG_A; letI := C.instMod_QA;
      xs_K ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) :
    letI := C.instAG_A; letI := C.instMod_QA;
    gA_K * xs_K * gA_K⁻¹ ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  have hpol := C.hXpol
  have ha2 : 2 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
  cases hx : M.polar.xType <;> simp only [inGammaX, hx] at hgA hpol ⊢
  · rw [hpol] at hxs ⊢
    exact (SLV_normal_GammaL (K := GaloisField M.p M.dQ) (d := M.a₀) ha2).conj_mem ⟨xs_K, GLV_le_GammaL _ _ (SLV_le_GLV _ _ hxs)⟩ hxs ⟨gA_K, hgA⟩
  · obtain ⟨Bmat, h1, Bf, hA, hN, hE, hsp, -⟩ := hpol
    obtain ⟨Bmat', h1', Bf', _, _, hE', hg'⟩ := hgA
    obtain rfl : Bmat = Bmat' := Option.some.inj (h1.symm.trans h1')
    have hBf : Bf = Bf' := LinearMap.BilinForm.ext fun u v => (hE u v).trans (hE' u v).symm
    subst hBf; rw [hsp] at hxs ⊢
    exact (normal_GammaSp_Sp_pub Bf).conj_mem ⟨xs_K, Sp_le_GammaSp Bf hxs⟩ hxs ⟨gA_K, hg'⟩
  · obtain ⟨Hm, h1, fu, σu, hdu, hs2, hne, hpow, hHm, hsu, -⟩ := hpol
    obtain ⟨Hm', h1', fu', σu', _, _, _, hpow', _, hg'⟩ := hgA
    obtain rfl : Hm = Hm' := Option.some.inj (h1.symm.trans h1')
    obtain rfl : fu = fu' := by omega
    have hσ : σu = σu' := RingEquiv.ext fun x => (hpow x).trans (hpow' x).symm
    subst hσ; rw [hsu] at hxs ⊢
    have hg_gam : gA_K ∈ GammaUV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) _ := hg'
    have hxs_gam : xs_K ∈ GammaUV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)
        (fun u v => ∑ i, ∑ j, σu (u i) * C.eF (Hm i j) * v j) := by
      refine ⟨GLV_le_GammaL _ _ (SLV_le_GLV _ _ hxs.2), RingEquiv.refl _, 1, one_ne_zero,
        fun k u => by obtain ⟨L, rfl, -⟩ := hxs.1; exact L.map_smul k u,
        fun u v => by obtain ⟨L, rfl, hBL⟩ := hxs.1; simpa using hBL u v⟩
    exact (normal_GammaUV_SUV_pub ha2 _).conj_mem ⟨xs_K, hxs_gam⟩ hxs ⟨gA_K, hg_gam⟩
  · obtain ⟨Qm, h1, Q, hN, hE, hom, -⟩ := hpol
    obtain ⟨Qm', h1', Q', _, hE', hg'⟩ := hgA
    obtain rfl : Qm = Qm' := Option.some.inj (h1.symm.trans h1')
    have hQ : Q = Q' := QuadraticMap.ext fun u => (hE u).trans (hE' u).symm
    subst hQ; rw [hom] at hxs ⊢
    have hOm_le_SO : OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ≤
        SOV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q := by
      change Subgroup.closure _ ≤ _; rw [Subgroup.closure_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb)
    have hxs_gam : xs_K ∈ GammaOV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q := by
      have hsov := hOm_le_SO hxs
      refine ⟨GLV_le_GammaL _ _ (SLV_le_GLV _ _ hsov.2), RingEquiv.refl _, 1, one_ne_zero,
        fun k u => by obtain ⟨L, rfl, -⟩ := hsov.1; exact L.map_smul k u,
        fun u => by obtain ⟨L, rfl, hQL⟩ := hsov.1; simpa using hQL u⟩
    exact (normal_GammaOV_OmegaV_pub ha2 Q).conj_mem ⟨xs_K, hxs_gam⟩ hxs ⟨gA_K, hg'⟩

lemma s0_normal_a0 (C : C2Ctx f a ℓ M) : (C.S₀.subgroupOf C.A₀).Normal := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  refine ⟨fun ⟨s, hsA⟩ hsS ⟨g, hgA⟩ => ?_⟩
  rcases hsS with ⟨Ls, hLs, rfl⟩
  change g * ((C.φ.trans C.ι.toEquiv).symm.permCongr Ls) * g⁻¹ ∈ C.S₀
  obtain ⟨⟨xs, hxs⟩, hLs_eq⟩ := C.hψ_bij.2 ⟨Ls, hLs⟩
  have hLs_val : Ls = (C.ψ ⟨xs, hxs⟩ : Perm _) := (Subtype.ext_iff.1 hLs_eq).symm
  obtain ⟨_, hg_add, σ, σB, gA, gB, hc, ha, hsm, hb, hbs, ht, hxG⟩ := hgA
  have hxs_K : C.eA.toEquiv.permCongr xs ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom :=
    ⟨xs, hxs, rfl⟩
  have hy_K := C.conj_mem_S_X hxG hxs_K
  obtain ⟨y, hyX, hy_eq⟩ := hy_K
  have hy_act : y = gA * xs * gA⁻¹ := by
    apply (permCongrHom C.eA.toEquiv).injective
    dsimp [permCongrHom] at hy_eq
    rw [map_mul, map_mul, map_inv]
    exact hy_eq
  let Ly : Perm (TensorProduct (GaloisField M.p M.f₀) C.A C.B) := (C.ψ ⟨y, hyX⟩ : Perm _)
  have hLy_mem : Ly ∈ C.Xtilde := (C.ψ ⟨y, hyX⟩).2
  have hLs_add : ∀ t₁ t₂, Ls (t₁ + t₂) = Ls t₁ + Ls t₂ := (C.hG0_le_Gam (C.hXt_le hLs)).choose_spec.1
  have hLy_add : ∀ t₁ t₂, Ly (t₁ + t₂) = Ly t₁ + Ly t₂ := (C.hG0_le_Gam (C.hXt_le hLy_mem)).choose_spec.1
  have hconj_eq : C.ι.toEquiv.permCongr (C.φ.permCongr (g * ((C.φ.trans C.ι.toEquiv).symm.permCongr Ls) * g⁻¹)) = Ly := by
    let Lg := C.ι.toEquiv.permCongr (C.φ.permCongr g)
    have hL_eq : C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongr Ls)) = Ls := by
      ext x; simp [Equiv.permCongr_apply]
    have hmul_eq : C.ι.toEquiv.permCongr (C.φ.permCongr (g * ((C.φ.trans C.ι.toEquiv).symm.permCongr Ls) * g⁻¹)) =
        Lg * Ls * Lg⁻¹ := by
      change (permCongrHom C.ι.toEquiv) ((permCongrHom C.φ) (g * ((C.φ.trans C.ι.toEquiv).symm.permCongr Ls) * g⁻¹)) = _
      simp only [map_mul, map_inv]; rw [show (permCongrHom C.ι.toEquiv) ((permCongrHom C.φ) _) = Ls from hL_eq]; rfl
    rw [hmul_eq]; ext t
    induction t using TensorProduct.inductionOn with
    | tmul u w =>
      have hgi : Lg⁻¹ (u ⊗ₜ w) = gA⁻¹ u ⊗ₜ gB⁻¹ w := Lg.injective (by
        rw [ht, show gA (gA⁻¹ u) = u from gA.apply_symm_apply u, show gB (gB⁻¹ w) = w from gB.apply_symm_apply w]
        exact Lg.apply_symm_apply _)
      rw [Perm.mul_apply, Perm.mul_apply, hgi, hLs_val, C.hψ_tmul, ht]
      rw [show gA (xs (gA⁻¹ u)) = y u by simp [hy_act, Perm.mul_apply],
        show gB (gB⁻¹ w) = w from gB.apply_symm_apply w]
      exact (C.hψ_tmul ⟨y, hyX⟩ u w).symm
    | add x₁ x₂ hx₁ hx₂ =>
      have hgi_add : ∀ a b, Lg⁻¹ (a + b) = Lg⁻¹ a + Lg⁻¹ b := fun a b => Lg.injective (by
        rw [show Lg (Lg⁻¹ (a + b)) = a + b from Lg.apply_symm_apply _, hg_add,
          show Lg (Lg⁻¹ a) = a from Lg.apply_symm_apply _, show Lg (Lg⁻¹ b) = b from Lg.apply_symm_apply _])
      simp only [Perm.mul_apply] at hx₁ hx₂ ⊢
      rw [hgi_add, hLs_add, hg_add, hLy_add, hx₁, hx₂]
  refine ⟨Ly, hLy_mem, ?_⟩
  change (C.φ.trans C.ι.toEquiv).symm.permCongr Ly = _
  rw [← hconj_eq]; ext x; simp [Equiv.permCongr_apply]

lemma tensor_mem_a0 [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {TA : (Fin M.a₀ → Fin (M.p ^ M.dQ)) → (Fin M.a₀ → Fin (M.p ^ M.dQ))}
    {LB : Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)}
    (σA : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ)
    (σB : GaloisField M.p M.f₀ ≃+* GaloisField M.p M.f₀)
    (hσAB : ∀ c, @algebraMap _ _ _ _ C.alg (σB c) = σA (@algebraMap _ _ _ _ C.alg c))
    (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hfA_add : ∀ u v, fA (u + v) = fA u + fA v)
    (hfA_smul : ∀ (c : GaloisField M.p M.dQ) u, fA (c • u) = σA c • fA u)
    (hTA : ∀ u i, C.ρ (TA u i) = fA (fun j => C.ρ (u j)) i)
    (hfA_Gam : C.inGammaX fA)
    (Bmat : Fin M.b → Fin M.b → GaloisField M.p M.f₀)
    (hLB : ∀ m' m, C.ρ (LB m' m) = @algebraMap _ _ _ _ C.alg (Bmat m' m))
    (fB : Perm (Fin M.b → GaloisField M.p M.f₀))
    (hfB : ∀ w m', fB w m' = ∑ m, Bmat m' m * σB (w m)) :
    ∃ π ∈ C.A₀,
      c2TensorPerm? C.eT M C.ops TA LB = some π ∧
      (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
       letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
       ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
         C.ι (M.vecIdx (π x)) = C.eA.symm (fA u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (fB w)) := by
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  obtain ⟨π, hπ_some, hπ0, hL_add, hπ_tmul⟩ := c2TensorPerm?_spec_full C.hV C.eT_spec.1 C.eF C.he0 C.he1
    C.heAdd C.heMul C.alg C.eA C.eB C.φ C.ι C.hφ C.hι_mat σA σB hσAB fA hfA_add hfA_smul hTA Bmat hLB fB hfB
  let gA : Perm C.A := C.eA.toEquiv.symm.permCongr fA
  let gB : Perm C.B := C.eB.toEquiv.symm.permCongr fB
  have hgA_add : ∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂ := fun u₁ u₂ =>
    C.eA.injective (by simp [gA, Equiv.permCongr_apply, hfA_add])
  have hgA_smul : ∀ (c : GaloisField M.p M.dQ) u, gA (c • u) = σA c • gA u := fun c u => by
    simp [gA, Equiv.permCongr_apply, hfA_smul]
  have hfB_add : ∀ w₁ w₂, fB (w₁ + w₂) = fB w₁ + fB w₂ := fun w₁ w₂ => funext fun i => by
    simp only [hfB, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  have hfB_smul : ∀ (c : GaloisField M.p M.f₀) w, fB (c • w) = σB c • fB w := fun c w => funext fun i => by
    simp only [hfB, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hgB_add : ∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂ := fun w₁ w₂ =>
    C.eB.injective (by simp [gB, Equiv.permCongr_apply, hfB_add])
  have hgB_smul : ∀ (c : GaloisField M.p M.f₀) w, gB (c • w) = σB c • gB w := fun c w => by
    simp [gB, Equiv.permCongr_apply, hfB_smul]
  have ht_L : ∀ u w, (C.ι.toEquiv.permCongr (C.φ.permCongr π)) (u ⊗ₜ[GaloisField M.p M.f₀] w) =
      gA u ⊗ₜ[GaloisField M.p M.f₀] gB w := fun u w => by
    let x := C.φ.symm (C.ι.symm (u ⊗ₜ[GaloisField M.p M.f₀] w))
    have hx : C.ι (M.vecIdx x) = C.eA.symm (C.eA u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (C.eB w) := by
      rw [← C.hφ x, C.φ.apply_symm_apply, C.ι.apply_symm_apply, C.eA.symm_apply_apply, C.eB.symm_apply_apply]
    have h1 := hπ_tmul x (C.eA u) (C.eB w) hx
    rw [← C.hφ (π x)] at h1
    simpa [Equiv.permCongr_apply, x, gA, gB] using h1
  refine ⟨π, ⟨hπ0, hL_add, σA, σB, gA, gB, hσAB, hgA_add, hgA_smul, hgB_add, hgB_smul, ht_L, ?_⟩, hπ_some, hπ_tmul⟩
  rw [show C.eA.toEquiv.permCongr gA = fA from Equiv.ext fun _ => by simp [gA, Equiv.permCongr_apply]]
  exact hfA_Gam

lemma mem_S_X_iff_tensor (C : C2Ctx f a ℓ M) {xs : Perm C.A} :
    xs ∈ C.X ↔ ∃ s ∈ C.S₀,
      letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ u w, (C.ι.toEquiv.permCongr (C.φ.permCongr s)) (u ⊗ₜ[GaloisField M.p M.f₀] w) = xs u ⊗ₜ w := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  constructor
  · intro hxs
    let Ls : Perm (TensorProduct (GaloisField M.p M.f₀) C.A C.B) := (C.ψ ⟨xs, hxs⟩ : Perm _)
    refine ⟨(C.φ.trans C.ι.toEquiv).symm.permCongr Ls, ⟨Ls, (C.ψ ⟨xs, hxs⟩).2, rfl⟩, fun u w => ?_⟩
    have hL : C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongr Ls)) = Ls := by
      ext t; simp [Equiv.permCongr_apply]
    rw [hL]; exact C.hψ_tmul ⟨xs, hxs⟩ u w
  · rintro ⟨s, ⟨Ls, hLs, rfl⟩, htm⟩
    obtain ⟨⟨xs', hxs'⟩, hL_eq⟩ := C.hψ_bij.2 ⟨Ls, hLs⟩
    have hLs_val : Ls = (C.ψ ⟨xs', hxs'⟩ : Perm _) := (Subtype.ext_iff.1 hL_eq).symm
    have hL : C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongr Ls)) = Ls := by
      ext t; simp [Equiv.permCongr_apply]
    have heq : ∀ u w, xs u ⊗ₜ[GaloisField M.p M.f₀] w = xs' u ⊗ₜ[GaloisField M.p M.f₀] w := fun u w => by
      have h1 := htm u w
      change (C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongr Ls))) (u ⊗ₜ w) = xs u ⊗ₜ w at h1
      rw [hL, hLs_val, C.hψ_tmul] at h1; exact h1.symm
    let w₀ : C.B := C.eB.symm (Pi.single ⟨0, by have := M.hb; omega⟩ 1)
    let ψB : C.B →ₗ[GaloisField M.p M.f₀] GaloisField M.p M.f₀ :=
      { toFun := fun w => C.eB w ⟨0, by have := M.hb; omega⟩
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    let ψ : TensorProduct (GaloisField M.p M.f₀) C.A C.B →ₗ[GaloisField M.p M.f₀] C.A :=
      TensorProduct.lift
        { toFun := fun x =>
            { toFun := fun y => ψB y • x
              map_add' := fun _ _ => by simp [add_smul]
              map_smul' := fun _ _ => by simp [smul_smul] }
          map_add' := fun _ _ => by ext; simp [smul_add]
          map_smul' := fun c x => by ext y; change ψB y • (c • x) = c • (ψB y • x); rw [smul_comm] }
    have hxs_eq : xs = xs' := Equiv.ext fun u => by
      have h1 := congrArg ψ (heq u w₀)
      have hw1 : ψB w₀ = 1 := by simp [ψB, w₀]
      change ψB w₀ • xs u = ψB w₀ • xs' u at h1; rwa [hw1, one_smul, one_smul] at h1
    rwa [hxs_eq]

set_option maxHeartbeats 500000 in
/-- Complete specification of `c2BuildPGLB`: produces valid, row-0-normalized `PGL(B)` matrices
covering every `K_q`-linear automorphism of `Fin b → K_q`, with length `≤ q ^ (b ^ 2)`. -/
lemma c2BuildPGLB_spec [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) :
    let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops subElems
    (∀ lb ∈ pglB,
      letI := C.alg
      let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
      (∀ m' m, lb m' m ∈ subElems) ∧
      (∃ j₀ : Fin M.b, (∀ j < j₀, lb ⟨0, by have := M.hb; omega⟩ j = C.ops.zero) ∧
        lb ⟨0, by have := M.hb; omega⟩ j₀ = C.ops.one) ∧
      ∃ Bmat : Fin M.b → Fin M.b → K_q,
        (∀ m' m, C.ρ (lb m' m) = algebraMap K_q K_Q (Bmat m' m)) ∧
        ∃ fB : Perm (Fin M.b → K_q), ∀ w m', fB w m' = ∑ m, Bmat m' m * w m) ∧
    (∀ (Bmat : Fin M.b → Fin M.b → GaloisField M.p M.f₀)
       (fB : Perm (Fin M.b → GaloisField M.p M.f₀)),
      (∀ w m', fB w m' = ∑ m, Bmat m' m * w m) →
      letI := C.alg
      ∃ c : GaloisField M.p M.f₀, ∃ lb ∈ pglB, c ≠ 0 ∧
        ∀ m' m, C.ρ (lb m' m) = algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) (c * Bmat m' m)) ∧
    pglB.length ≤ (M.p ^ M.f₀) ^ (M.b ^ 2) := by
  classical
  letI := C.alg
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  let eZ := zvecEquivFin M.p M.dQ M.hp
  have hb0 : M.b ≠ 0 := by have := M.hb; omega
  have hsub_iff : ∀ x, x ∈ subElems ↔ C.ρ x ∈ Set.range (@algebraMap K_q K_Q _ _ C.alg) :=
    c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
  have h1_sub : C.ops.one ∈ subElems := (hsub_iff _).2 ⟨1, by simp [C.hT.2.1]⟩
  have h0_sub : C.ops.zero ∈ subElems := (hsub_iff _).2 ⟨0, by simp [C.hT.1]⟩
  let rowsKer (rows : List (Fin M.b → Fin (M.p ^ M.dQ))) : Submodule K_Q (Fin M.b → K_Q) :=
    { carrier := {v | ∀ r ∈ rows, ∑ j : Fin M.b, C.ρ (r j) * v j = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun ha hb r hr => by simp [mul_add, Finset.sum_add_distrib, ha r hr, hb r hr]
      smul_mem' := fun c v ha r hr => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin M.b, C.ρ (r j) * (c * v j) = c * ∑ j : Fin M.b, C.ρ (r j) * v j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [ha r hr, mul_zero] }
  have hnull_len : ∀ rows : List (Fin M.b → Fin (M.p ^ M.dQ)),
      (c2FQNullspace M.fqData M.b (rows.map fun r j => eZ.symm (r j))).length =
        Module.finrank K_Q (rowsKer rows) := fun rows => by
    have h1 := c2FQNullspace_length_eq_finrank_ker M.fqData C.eF C.he0 C.heAdd C.heMul C.heInv
      (rows.map fun r j => eZ.symm (r j))
    rw [h1]; apply congrArg (fun S : Submodule K_Q (Fin M.b → K_Q) => Module.finrank K_Q S)
    ext v; simp only [Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]; rfl
  let step (acc : List (List (Fin M.b → Fin (M.p ^ M.dQ)))) : List (List (Fin M.b → Fin (M.p ^ M.dQ))) :=
    acc.flatMap fun rows =>
      let k0 := (c2FQNullspace M.fqData M.b (rows.map fun r j => eZ.symm (r j))).length
      (allVecsListQ subElems M.b).filterMap fun v =>
        if (c2FQNullspace M.fqData M.b ((rows ++ [v]).map fun r j => eZ.symm (r j))).length < k0 then
          some (rows ++ [v]) else none
  let init : List (List (Fin M.b → Fin (M.p ^ M.dQ))) := (allNormVecsListQ C.ops subElems M.b).map fun r => [r]
  have hpgl_eq : c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops subElems =
      ((List.range (M.b - 1)).foldl (fun acc _ => step acc) init).map fun rows i =>
        rows.getD i.1 (fun _ => C.ops.zero) := by
    rw [c2BuildPGLB, dite_eq_right (fun h => hb0 h)]
  have hfold_it : ∀ (k : ℕ) acc, (List.range k).foldl (fun a _ => step a) acc = step^[k] acc := by
    intro k; induction k with | zero => intro _; rfl | succ k ih =>
      intro acc; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
  let Inv (k : ℕ) (rows : List (Fin M.b → Fin (M.p ^ M.dQ))) : Prop :=
    rows.length = k + 1 ∧ (∃ r₀ ∈ allNormVecsListQ C.ops subElems M.b, rows.head? = some r₀) ∧
    (∀ r ∈ rows, ∀ j, r j ∈ subElems) ∧ Module.finrank K_Q (rowsKer rows) = M.b - (k + 1)
  have hinit_inv : ∀ rows ∈ init, Inv 0 rows := by
    intro rows hr; rw [List.mem_map] at hr; rcases hr with ⟨r, hr, rfl⟩
    obtain ⟨j₀, hj₀, hr1, hsub⟩ := (mem_allNormVecsListQ h1_sub h0_sub C.h01 r).1 hr
    refine ⟨rfl, ⟨r, hr, rfl⟩, fun r' hr' => by rcases List.mem_singleton.1 hr' with rfl; exact hsub, ?_⟩
    let φr : (Fin M.b → K_Q) →ₗ[K_Q] K_Q :=
      { toFun := fun v => ∑ j, C.ρ (r j) * v j
        map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c _ => by simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
    have hker : LinearMap.ker φr = rowsKer [r] := by ext v; simp [φr, rowsKer]
    have hsurj : LinearMap.range φr = ⊤ := eq_top_iff.2 fun c _ => ⟨c • Pi.single j₀ 1, by
      simp [φr, hr1, C.hT.2.1, Pi.single_apply, smul_eq_mul]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker φr
    rw [hsurj, finrank_top, Module.finrank_fin_fun, hker, Module.finrank_self] at hrk; omega
  have hstep_inv : ∀ k acc, k + 1 ≤ M.b → (∀ rows ∈ acc, Inv k rows) →
      ∀ rows' ∈ step acc, Inv (k + 1) rows' := by
    intro k acc hk hacc rows' hr'
    rw [List.mem_flatMap] at hr'; obtain ⟨rows, hrows, hfm⟩ := hr'
    rw [List.mem_filterMap] at hfm; obtain ⟨v, hv, hif⟩ := hfm
    split_ifs at hif with hlt
    cases Option.some.inj hif
    obtain ⟨hlen, ⟨r₀, hr₀, hhd⟩, hsub, hfin⟩ := hacc rows hrows
    have hv_sub := (mem_allVecsListQ v).1 hv
    have hfin_lt : Module.finrank K_Q (rowsKer (rows ++ [v])) < Module.finrank K_Q (rowsKer rows) := by
      simpa only [hnull_len] using hlt
    let φv : rowsKer rows →ₗ[K_Q] K_Q :=
      { toFun := fun w => ∑ j, C.ρ (v j) * w.1 j
        map_add' := fun _ _ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c _ => by simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
    have hker_eq : (LinearMap.ker φv).map (rowsKer rows).subtype = rowsKer (rows ++ [v]) := by
      ext w; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right, φv, rowsKer, List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨hw, hwv⟩ r hr => hr.elim (hw r) fun h => h ▸ hwv,
        fun h => ⟨fun r hr => h r (Or.inl hr), h v (Or.inr rfl)⟩⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker φv
    have hker_fin : Module.finrank K_Q (LinearMap.ker φv) = Module.finrank K_Q (rowsKer (rows ++ [v])) := by
      rw [← hker_eq]; exact (Submodule.finrank_map_subtype_eq _ _).symm
    have hrng_le : Module.finrank K_Q (LinearMap.range φv) ≤ 1 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
    refine ⟨by simp [hlen], ⟨r₀, hr₀, by cases rows <;> simp at hhd ⊢ <;> exact hhd⟩,
      fun r hr => (List.mem_append.1 hr).elim (hsub r) fun h => by rcases List.mem_singleton.1 h with rfl; exact hv_sub,
      by omega⟩
  have hit_inv : ∀ k ≤ M.b - 1, ∀ rows ∈ step^[k] init, Inv k rows := by
    intro k; induction k with
    | zero => intro _ rows hr; exact hinit_inv rows hr
    | succ k ih =>
      intro hk rows hr; rw [Function.iterate_succ_apply'] at hr
      exact hstep_inv k (step^[k] init) (by omega) (ih (by omega)) rows hr
  refine ⟨?_, ?_, ?_⟩
  · intro lb hlb
    rw [hpgl_eq, hfold_it, List.mem_map] at hlb
    obtain ⟨rows, hrows, rfl⟩ := hlb
    obtain ⟨hlen, ⟨r₀, hr₀, hhd⟩, hsub, hfin⟩ := hit_inv (M.b - 1) le_rfl rows hrows
    have hlen_b : rows.length = M.b := by omega
    have hlb_eq : ∀ i : Fin M.b, (fun j : Fin M.b => rows.getD j.1 (fun _ => C.ops.zero)) i = rows[i.1]'(by omega) := fun i => by
      simp [List.getD, List.getElem?_eq_getElem (by omega : i.1 < rows.length)]
    have hsub_lb : ∀ m' m : Fin M.b, rows.getD m'.1 (fun _ => C.ops.zero) m ∈ subElems := fun m' m => by
      have h1 : rows.getD m'.1 (fun _ => C.ops.zero) m = (rows[m'.1]'(by omega)) m := congrFun (hlb_eq m') m
      rw [h1]; exact hsub _ (List.getElem_mem (by rw [hlen_b]; exact m'.2)) m
    have hr0_eq : rows.getD 0 (fun _ => C.ops.zero) = r₀ := by
      cases rows with
      | nil => simp at hlen_b; omega
      | cons a l => simp at hhd; subst hhd; rfl
    obtain ⟨j₀, hj₀, hr₀1, _⟩ := (mem_allNormVecsListQ h1_sub h0_sub C.h01 r₀).1 hr₀
    have hnorm0 : (∀ j < j₀, rows.getD (⟨0, by omega⟩ : Fin M.b).1 (fun _ => C.ops.zero) j = C.ops.zero) ∧
        rows.getD (⟨0, by omega⟩ : Fin M.b).1 (fun _ => C.ops.zero) j₀ = C.ops.one := by
      simpa only [Fin.val_zero, hr0_eq] using ⟨hj₀, hr₀1⟩
    obtain ⟨Bmat, hBmat⟩ : ∃ Bmat : Fin M.b → Fin M.b → K_q,
        ∀ m' m, C.ρ (rows.getD m'.1 (fun _ => C.ops.zero) m) = algebraMap K_q K_Q (Bmat m' m) :=
      ⟨fun m' m => Classical.choose ((hsub_iff _).1 (hsub_lb m' m)),
       fun m' m => (Classical.choose_spec ((hsub_iff _).1 (hsub_lb m' m))).symm⟩
    have hker_bot : rowsKer rows = ⊥ := Submodule.finrank_eq_zero.1 (by rw [hfin]; omega)
    let fLin : (Fin M.b → K_q) → (Fin M.b → K_q) := fun w m' => ∑ m, Bmat m' m * w m
    have hf_inj : Function.Injective fLin := fun w₁ w₂ hw => by
      let d : Fin M.b → K_Q := fun m => algebraMap K_q K_Q (w₁ m - w₂ m)
      have hd_ker : d ∈ rowsKer rows := fun r hr => by
        obtain ⟨m', hm', rfl⟩ := List.mem_iff_getElem.1 hr
        have h1 := congrFun hw ⟨m', by rw [← hlen_b]; exact hm'⟩
        have hw' : ∑ m : Fin M.b, Bmat ⟨m', by rw [← hlen_b]; exact hm'⟩ m * (w₁ m - w₂ m) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h1
        have h2 : ∑ m : Fin M.b, C.ρ ((rows[m']'hm') m) * d m =
            algebraMap K_q K_Q (∑ m : Fin M.b, Bmat ⟨m', by rw [← hlen_b]; exact hm'⟩ m * (w₁ m - w₂ m)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          have hm1 : rows.getD (⟨m', by rw [← hlen_b]; exact hm'⟩ : Fin M.b).1 (fun _ => C.ops.zero) m =
              (rows[m']'hm') m :=
            congrFun (hlb_eq ⟨m', by rw [← hlen_b]; exact hm'⟩) m
          rw [map_mul, ← hBmat ⟨m', by rw [← hlen_b]; exact hm'⟩ m, hm1]
        rw [h2, hw', map_zero]
      rw [hker_bot] at hd_ker
      ext m; exact sub_eq_zero.1 ((algebraMap K_q K_Q).injective (by simpa [d] using congrFun hd_ker m))
    exact ⟨hsub_lb, ⟨j₀, hnorm0⟩, Bmat, hBmat, Equiv.ofBijective fLin (Finite.injective_iff_bijective.1 hf_inj), fun _ _ => rfl⟩
  · intro Bmat fB hfB
    have hrow0 : ∃ m₀ : Fin M.b, Bmat ⟨0, by omega⟩ m₀ ≠ 0 := by
      by_contra hall; push Not at hall
      let w0 := fB.symm (Pi.single ⟨0, by omega⟩ 1)
      have h0 := congrFun (fB.apply_symm_apply (Pi.single ⟨0, by omega⟩ 1)) ⟨0, by omega⟩
      rw [hfB] at h0; simp [hall] at h0
    have hex0 : ∃ j₀ : Fin M.b, (∀ j < j₀, Bmat ⟨0, by omega⟩ j = 0) ∧ Bmat ⟨0, by omega⟩ j₀ ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := hrow0
      have hexN : ∃ j : ℕ, ∃ hj : j < M.b, Bmat ⟨0, by omega⟩ ⟨j, hj⟩ ≠ 0 := ⟨m₀.1, m₀.2, hm₀⟩
      let jN := Nat.find hexN
      obtain ⟨hjN, hnzN⟩ := Nat.find_spec hexN
      refine ⟨⟨jN, hjN⟩, fun j hj => ?_, hnzN⟩
      by_contra hnz; exact Nat.find_min hexN hj ⟨j.2, hnz⟩
    obtain ⟨j₀, hj₀, hnz0⟩ := hex0
    let c : K_q := (Bmat ⟨0, by omega⟩ j₀)⁻¹
    have hc0 : c ≠ 0 := inv_ne_zero hnz0
    let Bmat' : Fin M.b → Fin M.b → K_q := fun m' m => c * Bmat m' m
    let rows : List (Fin M.b → Fin (M.p ^ M.dQ)) := (List.finRange M.b).map fun m' m =>
      C.ρ.symm (algebraMap K_q K_Q (Bmat' m' m))
    have hrows_len : rows.length = M.b := by simp [rows]
    have hrows_sub : ∀ r ∈ rows, ∀ m, r m ∈ subElems := fun r hr m => by
      rcases List.mem_map.1 hr with ⟨m', _, rfl⟩; exact (hsub_iff _).2 ⟨Bmat' m' m, by simp⟩
    have hr0_norm : rows[0]'(by rw [hrows_len]; omega) ∈ allNormVecsListQ C.ops subElems M.b := by
      rw [mem_allNormVecsListQ h1_sub h0_sub C.h01]
      refine ⟨j₀, fun j hj => C.ρ.injective ?_, C.ρ.injective ?_, fun j => hrows_sub _ (List.getElem_mem _) j⟩
      · simp [rows, Bmat', hj₀ j hj, C.hT.1]
      · simp [rows, Bmat', c, inv_mul_cancel₀ hnz0, C.hT.2.1]
    have hker_take : ∀ k ≤ M.b - 1, Module.finrank K_Q (rowsKer (rows.take (k + 1))) = M.b - (k + 1) := by
      intro k hk
      let evalK : (Fin M.b → K_Q) →ₗ[K_Q] (Fin (k + 1) → K_Q) :=
        { toFun := fun v i => ∑ m, C.ρ ((rows[i.1]'(by rw [hrows_len]; omega)) m) * v m
          map_add' := fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun d _ => funext fun _ => by
            simp [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
      have hker : LinearMap.ker evalK = rowsKer (rows.take (k + 1)) := by
        ext v; simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, evalK, LinearMap.coe_mk,
          AddHom.coe_mk, rowsKer, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_setOf_eq]
        constructor
        · intro h r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
          have hi' : i < k + 1 := by simp [List.length_take] at hi; omega
          simpa [List.getElem_take] using h ⟨i, hi'⟩
        · intro h i; exact h _ (List.mem_take_iff_getElem.2 ⟨i.1, by simp [hrows_len]; omega, rfl⟩)
      have hsurj : LinearMap.range evalK = ⊤ := eq_top_iff.2 fun u _ => by
        let Cmat : Fin M.b → Fin M.b → K_q := fun m m' => fB.symm (c⁻¹ • (Pi.single m' (1 : K_q) : Fin M.b → K_q)) m
        have hBC : ∀ i m' : Fin M.b, ∑ m, Bmat' i m * Cmat m m' = if i = m' then 1 else 0 := fun i m' => by
          have h1 : ∑ m, Bmat i m * Cmat m m' = (c⁻¹ • (Pi.single m' (1 : K_q) : Fin M.b → K_q)) i := by
            simpa only [← hfB] using congrFun (fB.apply_symm_apply (c⁻¹ • (Pi.single m' (1 : K_q) : Fin M.b → K_q))) i
          calc ∑ m, Bmat' i m * Cmat m m' = c * ∑ m, Bmat i m * Cmat m m' := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by simp [Bmat', mul_assoc]
            _ = c * (c⁻¹ * (Pi.single m' (1 : K_q) : Fin M.b → K_q) i) := by rw [h1, Pi.smul_apply, smul_eq_mul]
            _ = (Pi.single m' (1 : K_q) : Fin M.b → K_q) i := by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
            _ = if i = m' then 1 else 0 := by simp [Pi.single_apply]
        let v : Fin M.b → K_Q := fun m => ∑ j : Fin (k + 1), algebraMap K_q K_Q (Cmat m ⟨j.1, by omega⟩) * u j
        refine ⟨v, funext fun i => ?_⟩
        change ∑ m, C.ρ ((rows[i.1]'(by rw [hrows_len]; omega)) m) * v m = u i
        have hrm : ∀ m, C.ρ ((rows[i.1]'(by rw [hrows_len]; omega)) m) =
            algebraMap K_q K_Q (Bmat' ⟨i.1, by omega⟩ m) := fun m => by
          simp [rows]
        simp_rw [hrm, v, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ j : Fin (k + 1),
            (∑ m : Fin M.b, algebraMap K_q K_Q (Bmat' ⟨i.1, by omega⟩ m) *
              (algebraMap K_q K_Q (Cmat m ⟨j.1, by omega⟩) * u j)) =
              if j = i then u i else 0 := fun j => by
          have h2 : (∑ m : Fin M.b, algebraMap K_q K_Q (Bmat' ⟨i.1, by omega⟩ m) *
              (algebraMap K_q K_Q (Cmat m ⟨j.1, by omega⟩) * u j)) =
              algebraMap K_q K_Q (∑ m : Fin M.b, Bmat' ⟨i.1, by omega⟩ m * Cmat m ⟨j.1, by omega⟩) * u j := by
            rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by
              simp only [Bmat', map_mul, mul_assoc]
          rw [h2, hBC ⟨i.1, by omega⟩ ⟨j.1, by omega⟩]
          by_cases hji : j = i
          · subst hji; simp
          · have hne : (⟨i.1, by omega⟩ : Fin M.b) ≠ ⟨j.1, by omega⟩ := fun h =>
              hji (Fin.ext (congrArg Fin.val h).symm)
            simp [hne, hji]
        simp_rw [hterm]; simp
      have hrk := LinearMap.finrank_range_add_finrank_ker evalK
      rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun, hker] at hrk; omega
    have htake_mem : ∀ k ≤ M.b - 1, rows.take (k + 1) ∈ step^[k] init := by
      intro k; induction k with
      | zero =>
        intro _
        rw [Function.iterate_zero_apply, List.take_one]
        have hhead : rows.head? = some (rows[0]'(by rw [hrows_len]; omega)) := by
          have hgen : ∀ (l : List (Fin M.b → Fin (M.p ^ M.dQ))) (hl : 0 < l.length),
              l.head? = some (l[0]'hl) :=
            fun | [], hl => False.elim (Nat.not_lt_zero _ hl) | _ :: _, _ => rfl
          exact hgen rows (by rw [hrows_len]; omega)
        rw [hhead]; exact List.mem_map.2 ⟨_, hr0_norm, rfl⟩
      | succ k ih =>
        intro hk
        have htake_succ : rows.take (k + 2) = rows.take (k + 1) ++ [rows[k + 1]'(by rw [hrows_len]; omega)] := by
          refine List.ext_getElem (by simp [hrows_len]) fun m hm1 hm2 => ?_
          simp only [List.getElem_take, List.getElem_append, List.length_take, List.getElem_singleton]
          split_ifs with h1
          · rfl
          · congr 1; simp [hrows_len] at hm1 h1; omega
        rw [Function.iterate_succ_apply', List.mem_flatMap]
        refine ⟨rows.take (k + 1), ih (by omega), List.mem_filterMap.2 ⟨rows[k + 1]'(by rw [hrows_len]; omega),
          (mem_allVecsListQ _).2 (hrows_sub _ (List.getElem_mem _)), ?_⟩⟩
        rw [← htake_succ, hnull_len, hnull_len, hker_take (k + 1) hk, hker_take k (by omega)]
        simp [show M.b - (k + 1 + 1) < M.b - (k + 1) by omega]
    have hmem_rows : rows ∈ step^[M.b - 1] init := by
      have h := htake_mem (M.b - 1) le_rfl
      rw [show M.b - 1 + 1 = M.b by omega, List.take_of_length_le (by rw [hrows_len])] at h
      exact h
    refine ⟨c, fun m' => rows.getD m'.1 (fun _ => C.ops.zero), ?_, hc0, fun m' m => ?_⟩
    · rw [hpgl_eq, hfold_it]; exact List.mem_map.2 ⟨rows, hmem_rows, rfl⟩
    · have hg : rows.getD m'.1 (fun _ => C.ops.zero) = rows[m'.1]'(by rw [hrows_len]; omega) :=
        List.getD_eq_getElem _ _ (by rw [hrows_len]; omega)
      dsimp only; rw [hg]; simp [rows, Bmat']; rfl
  · have : Fintype K_q := Fintype.ofFinite K_q
    have hsub_nd : subElems.Nodup := (List.nodup_finRange _).filter _
    have hsub_len : subElems.length ≤ M.p ^ M.f₀ := by
      let f_sub : subElems.toFinset → K_q := fun x => Classical.choose ((hsub_iff x.1).1 (List.mem_toFinset.1 x.2))
      have hf_inj : Function.Injective f_sub := fun x₁ x₂ h => Subtype.ext (C.ρ.injective (by
        have h1 := (Classical.choose_spec ((hsub_iff x₁.1).1 (List.mem_toFinset.1 x₁.2))).symm
        have h2 := (Classical.choose_spec ((hsub_iff x₂.1).1 (List.mem_toFinset.1 x₂.2))).symm
        exact h1.trans ((congrArg (algebraMap K_q K_Q) h).trans h2.symm)))
      calc subElems.length = subElems.toFinset.card := (List.toFinset_card_of_nodup hsub_nd).symm
        _ = Fintype.card subElems.toFinset := (Fintype.card_coe _).symm
        _ ≤ Fintype.card K_q := Fintype.card_le_of_injective f_sub hf_inj
        _ = M.p ^ M.f₀ := by rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.f₀ (Nat.ne_of_gt C.hV.1)]
    have h2sub : 2 ≤ subElems.length := by
      have hne : C.ops.zero ≠ C.ops.one := C.h01
      rw [← List.toFinset_card_of_nodup hsub_nd]
      exact Finset.one_lt_card.2 ⟨C.ops.zero, List.mem_toFinset.2 h0_sub, C.ops.one,
        List.mem_toFinset.2 h1_sub, hne⟩
    have hall_len : (allVecsListQ subElems M.b).length ≤ (M.p ^ M.f₀) ^ M.b := by
      have hl : ∀ a : ℕ, (allVecsListQ subElems a).length = subElems.length ^ a := by
        intro a; induction a with | zero => simp [allVecsListQ] | succ a ih =>
          simp [allVecsListQ, List.length_flatMap, ih, pow_succ']
      rw [hl M.b]; exact Nat.pow_le_pow_left hsub_len _
    have hnorm_len : (allNormVecsListQ C.ops subElems M.b).length ≤ (M.p ^ M.f₀) ^ M.b := by
      have hl : ∀ a : ℕ, (allNormVecsListQ C.ops subElems a).length ≤ subElems.length ^ a := by
        intro a; induction a with | zero => simp [allNormVecsListQ] | succ a ih =>
          have hall_a : (allVecsListQ subElems a).length = subElems.length ^ a := by
            clear ih; induction a with | zero => simp [allVecsListQ] | succ a iha =>
              simp [allVecsListQ, List.length_flatMap, iha, pow_succ']
          simp only [allNormVecsListQ, List.length_append, List.length_map, hall_a]
          calc subElems.length ^ a + (allNormVecsListQ C.ops subElems a).length
              ≤ 2 * subElems.length ^ a := by omega
            _ ≤ subElems.length * subElems.length ^ a := Nat.mul_le_mul_right _ h2sub
            _ = subElems.length ^ (a + 1) := by rw [pow_succ']
      exact (hl M.b).trans (Nat.pow_le_pow_left hsub_len _)
    have hstep_len : ∀ acc, (step acc).length ≤ acc.length * (M.p ^ M.f₀) ^ M.b := fun acc => by
      dsimp only [step]; rw [List.length_flatMap]
      calc (acc.map fun rows => ((allVecsListQ subElems M.b).filterMap _).length).sum
          ≤ (acc.map fun _ => (M.p ^ M.f₀) ^ M.b).sum := List.sum_le_sum fun rows _ =>
            (List.length_filterMap_le _ _).trans hall_len
        _ = acc.length * (M.p ^ M.f₀) ^ M.b := by simp [List.sum_replicate]
    have hit_len : ∀ k, (step^[k] init).length ≤ ((M.p ^ M.f₀) ^ M.b) ^ (k + 1) := by
      intro k; induction k with
      | zero => simpa [init, List.length_map] using hnorm_len
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        calc (step (step^[k] init)).length ≤ (step^[k] init).length * (M.p ^ M.f₀) ^ M.b := hstep_len _
          _ ≤ ((M.p ^ M.f₀) ^ M.b) ^ (k + 1) * (M.p ^ M.f₀) ^ M.b := Nat.mul_le_mul_right _ ih
          _ = ((M.p ^ M.f₀) ^ M.b) ^ (k + 2) := (pow_succ _ (k + 1)).symm
    rw [hpgl_eq, hfold_it, List.length_map]
    calc (step^[M.b - 1] init).length ≤ ((M.p ^ M.f₀) ^ M.b) ^ (M.b - 1 + 1) := hit_len _
      _ = ((M.p ^ M.f₀) ^ M.b) ^ M.b := by congr 2; omega
      _ = (M.p ^ M.f₀) ^ (M.b ^ 2) := by rw [← pow_mul, sq]

end C2Ctx

end ProofsBase

end GaloisGroups.E2E.Primitive.PhaseC_HA
