import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.S0Gens
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreB

/-!
# `F3.cl b ≥ 2` Affine Outer Coset Helpers (`PhaseC_HA/F3ClBGe2Outer/CosetsBase.lean`)

Shared `pglB` tensor-normalization / uniqueness / length-bound lemmas and the `.sl` and `.sp`
coset decompositions for `c2CosetsA0?`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section CosetsBase

/-! ### Shared Dual, `pglB`, Scalar-Similitude, and `combine` Helpers -/

lemma c2_map_zero_of_add {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A → B} (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  add_left_cancel (a := f 0) (by simpa [add_zero] using (hf 0 0).symm)

lemma c2Dual_exists_apply_eq_one {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {x : E} (hx : x ≠ 0) : ∃ φ : E →ₗ[F] F, φ x = 1 := by
  classical
  let S : Submodule F E := Submodule.span F {x}
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let proj : E →ₗ[F] S := Submodule.projectionOnto S T hST
  let φ0 : S ≃ₗ[F] F := (LinearEquiv.toSpanNonzeroSingleton F E x hx).symm
  refine ⟨φ0.toLinearMap.comp proj, ?_⟩
  have hxS : x ∈ S := Submodule.subset_span (Set.mem_singleton x)
  have hp : proj x = ⟨x, hxS⟩ := Submodule.projectionOnto_apply_left hST ⟨x, hxS⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hp]
  exact (LinearEquiv.symm_apply_eq _).2 (Subtype.ext (one_smul F x).symm)

lemma c2Tensor_tmul_eq_iff {K_q A B : Type*} [Field K_q]
    [AddCommGroup A] [Module K_q A] [AddCommGroup B] [Module K_q B]
    [Nontrivial A] [Nontrivial B]
    {fA₁ fA₂ : Perm A} {fB₁ fB₂ : Perm B}
    (hfA1 : ∀ x y, fA₁ (x + y) = fA₁ x + fA₁ y) (hfA2 : ∀ x y, fA₂ (x + y) = fA₂ x + fA₂ y)
    (hfB1 : ∀ x y, fB₁ (x + y) = fB₁ x + fB₁ y) (hfB2 : ∀ x y, fB₂ (x + y) = fB₂ x + fB₂ y)
    (heq : ∀ u w, fA₁ u ⊗ₜ[K_q] fB₁ w = fA₂ u ⊗ₜ[K_q] fB₂ w) :
    ∃ k : K_qˣ, (∀ u, fA₁ u = (k : K_q) • fA₂ u) ∧ (∀ w, fB₁ w = (k⁻¹ : K_qˣ) • fB₂ w) := by
  classical
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : A)
  have hne2 : fA₂ u₀ ≠ 0 := fun h => hu₀ (fA₂.injective (h.trans (c2_map_zero_of_add hfA2).symm))
  obtain ⟨φA, hφA⟩ := c2Dual_exists_apply_eq_one (F := K_q) hne2
  let ψA : TensorProduct K_q A B →ₗ[K_q] B :=
    (TensorProduct.lid K_q B).toLinearMap.comp (LinearMap.rTensor B φA)
  have hψA_tmul : ∀ a b, ψA (a ⊗ₜ[K_q] b) = (φA a) • b := fun a b => by simp [ψA]
  let k0 : K_q := φA (fA₁ u₀)
  have hk0_eq : ∀ w, k0 • fB₁ w = fB₂ w := fun w => by
    have h1 := congrArg ψA (heq u₀ w)
    rw [hψA_tmul, hψA_tmul, hφA, one_smul] at h1; exact h1
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : B)
  have hneB2 : fB₂ w₀ ≠ 0 := fun h => hw₀ (fB₂.injective (h.trans (c2_map_zero_of_add hfB2).symm))
  have hk0_ne : k0 ≠ 0 := fun h => by
    have h0 := hk0_eq w₀; rw [h, zero_smul] at h0; exact hneB2 h0.symm
  let k : K_qˣ := Units.mk0 k0 hk0_ne
  have hk_w : ∀ w, fB₁ w = (k⁻¹ : K_qˣ) • fB₂ w := fun w => by
    have h := congrArg (fun b => k0⁻¹ • b) (hk0_eq w)
    rw [smul_smul, inv_mul_cancel₀ hk0_ne, one_smul] at h
    simpa [k, Units.smul_def] using h
  obtain ⟨ψB, hψB⟩ := c2Dual_exists_apply_eq_one (F := K_q)
    (fun h => hw₀ (fB₁.injective (h.trans (c2_map_zero_of_add hfB1).symm)) : fB₁ w₀ ≠ 0)
  let ψB' : TensorProduct K_q A B →ₗ[K_q] A :=
    (TensorProduct.rid K_q A).toLinearMap.comp (LinearMap.lTensor A ψB)
  have hψB_tmul : ∀ a b, ψB' (a ⊗ₜ[K_q] b) = (ψB b) • a := fun a b => by
    simp [ψB', TensorProduct.rid_tmul]
  refine ⟨k, fun u => ?_, hk_w⟩
  have h1 := congrArg ψB' (heq u w₀)
  have hfB2_w0 : fB₂ w₀ = (k : K_q) • fB₁ w₀ := by
    rw [hk_w w₀, Units.smul_def, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  rw [hψB_tmul, hψB_tmul, hψB, one_smul, hfB2_w0, map_smul, smul_eq_mul, hψB, mul_one] at h1
  exact h1

lemma c2Tensor_pglB_eq {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (pglB : List (Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)))
    (hpgl : pglB = c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops))
    {lb₁ lb₂ : Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)} (hlb₁ : lb₁ ∈ pglB) (hlb₂ : lb₂ ∈ pglB)
    {σ₁ σ₂ : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ}
    {σB₁ σB₂ : GaloisField M.p M.f₀ ≃+* GaloisField M.p M.f₀}
    {fA₁ fA₂ : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hfA1_add : ∀ x y, fA₁ (x + y) = fA₁ x + fA₁ y)
    (_hfA1_smul : ∀ (c : GaloisField M.p M.dQ) x, fA₁ (c • x) = σ₁ c • fA₁ x)
    (hfA2_add : ∀ x y, fA₂ (x + y) = fA₂ x + fA₂ y)
    (_hfA2_smul : ∀ (c : GaloisField M.p M.dQ) x, fA₂ (c • x) = σ₂ c • fA₂ x)
    {fB₁ fB₂ : Perm (Fin M.b → GaloisField M.p M.f₀)}
    {Bmat₁ Bmat₂ : Fin M.b → Fin M.b → GaloisField M.p M.f₀}
    (hB₁ : ∀ m' m, C.ρ (lb₁ m' m) = @algebraMap _ _ _ _ C.alg (Bmat₁ m' m))
    (hB₂ : ∀ m' m, C.ρ (lb₂ m' m) = @algebraMap _ _ _ _ C.alg (Bmat₂ m' m))
    (hfB1 : ∀ w m', fB₁ w m' = ∑ m, Bmat₁ m' m * σB₁ (w m))
    (hfB2 : ∀ w m', fB₂ w m' = ∑ m, Bmat₂ m' m * σB₂ (w m))
    (heq : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ u w, C.eA.symm (fA₁ u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (fB₁ w) =
        C.eA.symm (fA₂ u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (fB₂ w)) :
    lb₁ = lb₂ ∧ fA₁ = fA₂ := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  let VA := Fin M.a₀ → K_Q; let VB := Fin M.b → K_q
  have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have hb0 : 0 < M.b := by have := M.hb; omega
  haveI : Nontrivial VA := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, ha0⟩)⟩⟩
  haveI : Nontrivial VB := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hb0⟩)⟩⟩
  let eT := TensorProduct.congr (C.eA.restrictScalars K_q) C.eB
  have heq' : ∀ u w, fA₁ u ⊗ₜ[K_q] fB₁ w = fA₂ u ⊗ₜ[K_q] fB₂ w := fun u w => by
    have h : eT (C.eA.symm (fA₁ u) ⊗ₜ[K_q] C.eB.symm (fB₁ w)) =
        eT (C.eA.symm (fA₂ u) ⊗ₜ[K_q] C.eB.symm (fB₂ w)) := congrArg eT (heq u w)
    dsimp only [eT] at h
    rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul] at h
    simpa only [LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply] using h
  have hfB1_add : ∀ w₁ w₂, fB₁ (w₁ + w₂) = fB₁ w₁ + fB₁ w₂ := fun w₁ w₂ => funext fun i => by
    simp [hfB1, map_add, mul_add, Finset.sum_add_distrib]
  have hfB2_add : ∀ w₁ w₂, fB₂ (w₁ + w₂) = fB₂ w₁ + fB₂ w₂ := fun w₁ w₂ => funext fun i => by
    simp [hfB2, map_add, mul_add, Finset.sum_add_distrib]
  obtain ⟨k, hkA, hkB⟩ := c2Tensor_tmul_eq_iff hfA1_add hfA2_add hfB1_add hfB2_add heq'
  have hBm : ∀ m' m, Bmat₁ m' m = (k⁻¹ : K_qˣ) * Bmat₂ m' m := fun m' m => by
    have hw := congrFun (hkB (Pi.single m 1)) m'
    have h1 : fB₁ (Pi.single m 1) m' = Bmat₁ m' m := by rw [hfB1]; simp [Pi.single_apply]
    have h2 : fB₂ (Pi.single m 1) m' = Bmat₂ m' m := by rw [hfB2]; simp [Pi.single_apply]
    simpa [h1, h2, Units.smul_def, smul_eq_mul] using hw
  have hp1 := C.c2BuildPGLB_spec.1 lb₁ (hpgl ▸ hlb₁)
  have hp2 := C.c2BuildPGLB_spec.1 lb₂ (hpgl ▸ hlb₂)
  obtain ⟨j₁, hj1_lt, hj1_eq⟩ := hp1.2.1
  obtain ⟨j₂, hj2_lt, hj2_eq⟩ := hp2.2.1
  have halg_inj : Function.Injective (@algebraMap K_q K_Q _ _ C.alg) := RingHom.injective _
  have hrow0₁ : ∀ j < j₁, Bmat₁ ⟨0, hb0⟩ j = 0 := fun j hj => halg_inj (by
    rw [← hB₁, hj1_lt j hj, C.hT.1, map_zero])
  have hrow0₂ : ∀ j < j₂, Bmat₂ ⟨0, hb0⟩ j = 0 := fun j hj => halg_inj (by
    rw [← hB₂, hj2_lt j hj, C.hT.1, map_zero])
  have h1_j1 : Bmat₁ ⟨0, hb0⟩ j₁ = 1 := halg_inj (by rw [← hB₁, hj1_eq, C.hT.2.1, map_one])
  have h1_j2 : Bmat₂ ⟨0, hb0⟩ j₂ = 1 := halg_inj (by rw [← hB₂, hj2_eq, C.hT.2.1, map_one])
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h0 := hBm ⟨0, hb0⟩ j₁; rw [h1_j1, hrow0₂ j₁ hlt, mul_zero] at h0; exact one_ne_zero h0
    · have h0 := hBm ⟨0, hb0⟩ j₂; rw [hrow0₁ j₂ hlt, h1_j2, mul_one] at h0
      exact Units.ne_zero k⁻¹ h0.symm
  subst hj_eq
  have hk1 : k = 1 := by
    have h0 := hBm ⟨0, hb0⟩ j₁; rw [h1_j1, h1_j2, mul_one] at h0
    exact inv_eq_one.1 (Units.ext h0.symm)
  have hlb_eq : lb₁ = lb₂ := funext fun m' => funext fun m => C.ρ.injective (by
    rw [hB₁, hB₂, hBm m' m, hk1, inv_one, Units.val_one, one_mul])
  refine ⟨hlb_eq, Equiv.ext fun u => ?_⟩
  rw [hkA u, hk1, Units.val_one, one_smul]

private lemma c2AllVecsListQ_nodup {q : ℕ} {elems : List (Fin q)} (he : elems.Nodup) :
    ∀ a : ℕ, (allVecsListQ elems a).Nodup
  | 0 => List.nodup_singleton _
  | a + 1 => by
    rw [allVecsListQ]
    refine List.nodup_flatMap.2 ⟨fun c _ => (c2AllVecsListQ_nodup he a).map fun u v h =>
        funext fun i => by simpa using congrFun h i.succ, ?_⟩
    exact he.imp fun {c₁ c₂} hne w hw1 hw2 => by
      rcases List.mem_map.1 hw1 with ⟨u₁, _, rfl⟩
      rcases List.mem_map.1 hw2 with ⟨u₂, _, heq⟩
      exact hne (by simpa using (congrFun heq 0).symm)

private lemma c2AllNormVecsListQ_nodup {q : ℕ} {ops : FFOps q} (h01 : ops.one ≠ ops.zero)
    {elems : List (Fin q)} (he : elems.Nodup) :
    ∀ a : ℕ, (allNormVecsListQ ops elems a).Nodup
  | 0 => List.nodup_nil
  | a + 1 => by
    rw [allNormVecsListQ, List.nodup_append]
    refine ⟨(c2AllVecsListQ_nodup he a).map (fun u v h => funext fun i => by
        simpa using congrFun h i.succ),
      (c2AllNormVecsListQ_nodup h01 he a).map (fun u v h => funext fun i => by
        simpa using congrFun h i.succ), ?_⟩
    intro x hx1 y hy2 hxy
    rcases List.mem_map.1 hx1 with ⟨u₁, _, rfl⟩
    rcases List.mem_map.1 hy2 with ⟨u₂, _, rfl⟩
    exact h01 (by simpa using congrFun hxy 0)

lemma c2BuildPGLB_nodup {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) :
    (c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)).Nodup := by
  classical
  letI := C.hpF
  have hb0 : M.b ≠ 0 := by have := M.hb; omega
  have hsub_nd : (c2SubElemsQ M.p M.dQ M.f₀ C.ops).Nodup := (List.nodup_finRange _).filter _
  have h01 : C.ops.one ≠ C.ops.zero := fun h => (one_ne_zero : (1 : GaloisField M.p M.dQ) ≠ 0) (by
    have := congrArg C.ρ h; simp [C.hT.1, C.hT.2.1] at this)
  have hall_nd := c2AllVecsListQ_nodup hsub_nd M.b
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let step (acc : List (List (Fin M.b → Fin (M.p ^ M.dQ)))) :=
    acc.flatMap fun rows =>
      let k0 := (c2FQNullspace M.fqData M.b (rows.map fun r j => eZ.symm (r j))).length
      (allVecsListQ (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b).filterMap fun v =>
        if (c2FQNullspace M.fqData M.b ((rows ++ [v]).map fun r j => eZ.symm (r j))).length < k0 then
          some (rows ++ [v]) else none
  have hstep_inv : ∀ k (acc : List (List (Fin M.b → Fin (M.p ^ M.dQ)))),
      acc.Nodup → (∀ r ∈ acc, r.length = k) →
      (step acc).Nodup ∧ ∀ r ∈ step acc, r.length = k + 1 := fun k acc hnd hlen => by
    have hfm : ∀ rows, ((allVecsListQ (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b).filterMap fun v =>
        if (c2FQNullspace M.fqData M.b ((rows ++ [v]).map fun r j => eZ.symm (r j))).length <
            (c2FQNullspace M.fqData M.b (rows.map fun r j => eZ.symm (r j))).length then
          some (rows ++ [v]) else none).Nodup := fun rows => by
      refine List.Nodup.filterMap (fun v₁ v₂ y hy₁ hy₂ => ?_) hall_nd
      split_ifs at hy₁ <;> split_ifs at hy₂
      · exact (List.cons.inj (List.append_inj_right
          ((Option.some.inj hy₁).trans (Option.some.inj hy₂).symm) rfl)).1
      · cases hy₂
      · cases hy₁
      · cases hy₁
    refine ⟨List.nodup_flatMap.2 ⟨fun rows _ => hfm rows, ?_⟩, fun r hr => ?_⟩
    · exact hnd.imp_of_mem fun {rows₁ rows₂} hr₁ hr₂ hne y hy₁ hy₂ => by
        rcases List.mem_filterMap.1 hy₁ with ⟨v₁, _, hy₁⟩
        rcases List.mem_filterMap.1 hy₂ with ⟨v₂, _, hy₂⟩
        split_ifs at hy₁ <;> split_ifs at hy₂
        · exact hne (List.append_inj_left ((Option.some.inj hy₁).trans (Option.some.inj hy₂).symm)
            (by rw [hlen _ hr₁, hlen _ hr₂]))
        all_goals contradiction
    · rcases List.mem_flatMap.1 hr with ⟨rows, hr0, hv⟩
      rcases List.mem_filterMap.1 hv with ⟨v, _, hv⟩
      split_ifs at hv
      · cases hv; simp [hlen _ hr0]
  let init := (allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b).map fun r => [r]
  have hinit_nd : init.Nodup := (c2AllNormVecsListQ_nodup h01 hsub_nd M.b).map fun _ _ h =>
    (List.cons.inj h).1
  have hinit_len : ∀ r ∈ init, r.length = 1 := fun r hr => by
    rcases List.mem_map.1 hr with ⟨_, _, rfl⟩; rfl
  have hfold_it : ∀ m acc,
      (List.range m).foldl (fun acc _ => step acc) acc = step^[m] acc := fun m acc => by
    induction m generalizing acc with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Function.iterate_succ_apply']
  have hit_inv : ∀ m, (step^[m] init).Nodup ∧ ∀ r ∈ step^[m] init, r.length = m + 1 := fun m => by
    induction m with
    | zero => exact ⟨hinit_nd, hinit_len⟩
    | succ m ih => rw [Function.iterate_succ_apply']; exact hstep_inv (m + 1) _ ih.1 ih.2
  rw [c2BuildPGLB, dif_neg hb0]
  change (((List.range (M.b - 1)).foldl (fun acc _ => step acc) init).map
    fun (rows : List (Fin M.b → Fin (M.p ^ M.dQ))) (i : Fin M.b) =>
      rows.getD i.1 (fun _ => C.ops.zero)).Nodup
  rw [hfold_it]
  refine (hit_inv (M.b - 1)).1.map_on fun r₁ hr₁ r₂ hr₂ heq => ?_
  have hl1 : r₁.length = M.b := by rw [(hit_inv (M.b - 1)).2 r₁ hr₁]; omega
  have hl2 : r₂.length = M.b := by rw [(hit_inv (M.b - 1)).2 r₂ hr₂]; omega
  refine List.ext_getElem (hl1.trans hl2.symm) fun i hi1 hi2 => ?_
  have h := congrFun heq ⟨i, by omega⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using h

lemma c2PglB_exists_one {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    ∃ lb ∈ pglB, ∀ m' m, C.ρ (lb m' m) =
      @algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ) _ _ C.alg (if m' = m then 1 else 0) := by
  classical
  letI := C.alg
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  have hb0 : 0 < M.b := by have := M.hb; omega
  let Bmat : Fin M.b → Fin M.b → K_q := fun m' m => if m' = m then 1 else 0
  obtain ⟨c, lb, hlb, _, hc_eq⟩ := C.c2BuildPGLB_spec.2.1 Bmat 1 fun w m' => by simp [Bmat]
  obtain ⟨j₀, _, hj0_eq⟩ := (C.c2BuildPGLB_spec.1 lb hlb).2.1
  have halg_inj : Function.Injective (@algebraMap K_q K_Q _ _ C.alg) := RingHom.injective _
  have hc_val : c * Bmat ⟨0, hb0⟩ j₀ = 1 := halg_inj (by
    rw [← hc_eq ⟨0, hb0⟩ j₀, hj0_eq, C.hT.2.1, map_one])
  have hj0_0 : j₀ = ⟨0, hb0⟩ := by
    by_contra hne
    have hb00 : Bmat ⟨0, hb0⟩ j₀ = 0 := by simp [Bmat, Ne.symm hne]
    rw [hb00, mul_zero] at hc_val; exact zero_ne_one hc_val
  have hc1 : c = 1 := by rw [hj0_0] at hc_val; simp [Bmat] at hc_val; exact hc_val
  refine ⟨lb, hlb, fun m' m => ?_⟩; rw [hc_eq m' m, hc1, one_mul]

lemma c2PglB_decompose {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (σB : GaloisField M.p M.f₀ ≃+* GaloisField M.p M.f₀)
    (gB : Perm C.B)
    (hgB_add : letI := C.instAG_B; ∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂)
    (hgB_smul : letI := C.instAG_B; letI := C.instMod_qB
      ∀ (c : GaloisField M.p M.f₀) w, gB (c • w) = σB c • gB w) :
    letI := C.alg; letI := C.instAG_B; letI := C.instMod_qB
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    ∃ (c : (GaloisField M.p M.f₀)ˣ) (lb : Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)),
      lb ∈ pglB ∧ ∃ (Bmat : Fin M.b → Fin M.b → GaloisField M.p M.f₀)
      (fB : Perm (Fin M.b → GaloisField M.p M.f₀)),
      (∀ m' m, C.ρ (lb m' m) = algebraMap _ _ (Bmat m' m)) ∧
      (∀ w m', fB w m' = ∑ m, Bmat m' m * σB (w m)) ∧
      ∀ w : Fin M.b → GaloisField M.p M.f₀, fB w = (c : GaloisField M.p M.f₀) • C.eB (gB (C.eB.symm w)) := by
  classical
  letI := C.alg; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀
  let σB_perm : Perm (Fin M.b → K_q) :=
    { toFun := fun w m => σB (w m), invFun := fun w m => σB.symm (w m),
      left_inv := fun w => funext fun m => σB.symm_apply_apply _,
      right_inv := fun w => funext fun m => σB.apply_symm_apply _ }
  let fB0 : Perm (Fin M.b → K_q) := C.eB.toEquiv.permCongr gB
  let fB_lin : Perm (Fin M.b → K_q) := σB_perm.symm.trans fB0
  have hfB_add : ∀ w₁ w₂, fB_lin (w₁ + w₂) = fB_lin w₁ + fB_lin w₂ := fun w₁ w₂ => by
    change C.eB (gB (C.eB.symm (fun m => σB.symm (w₁ m + w₂ m)))) = _
    have hsum : (fun m => σB.symm (w₁ m + w₂ m)) =
        (fun m => σB.symm (w₁ m)) + (fun m => σB.symm (w₂ m)) := funext fun m => map_add _ _ _
    rw [hsum, map_add, hgB_add, map_add]; rfl
  have hfB_smul : ∀ (a : K_q) w, fB_lin (a • w) = a • fB_lin w := fun a w => by
    change C.eB (gB (C.eB.symm (fun m => σB.symm (a * w m)))) = _
    have hsm : (fun m => σB.symm (a * w m)) = σB.symm a • (fun m => σB.symm (w m)) :=
      funext fun m => by simp [map_mul]
    rw [hsm, map_smul, hgB_smul, map_smul, σB.apply_symm_apply]; rfl
  let Bmat : Fin M.b → Fin M.b → K_q := fun m' m => fB_lin (Pi.single m 1) m'
  have hfB_mat : ∀ w m', fB_lin w m' = ∑ m, Bmat m' m * w m := fun w m' => by
    have hw : w = ∑ m : Fin M.b, w m • Pi.single m (1 : K_q) := funext fun j => by
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    have hlin : fB_lin (∑ m : Fin M.b, w m • Pi.single m 1) =
        ∑ m : Fin M.b, w m • fB_lin (Pi.single m 1) := by
      let L : (Fin M.b → K_q) →ₗ[K_q] (Fin M.b → K_q) :=
        { toFun := fB_lin, map_add' := hfB_add, map_smul' := hfB_smul }
      change L (∑ m, w m • Pi.single m 1) = ∑ m, w m • L (Pi.single m 1)
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ => L.map_smul _ _
    rw [hlin, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => by simp [Bmat, mul_comm]
  obtain ⟨c0, lb, hlb, hc0, hce⟩ := C.c2BuildPGLB_spec.2.1 Bmat fB_lin hfB_mat
  let c : K_qˣ := Units.mk0 c0 hc0
  let fB : Perm (Fin M.b → K_q) :=
    fB0.trans ⟨fun w => c0 • w, fun w => c0⁻¹ • w,
      fun w => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc0, one_smul],
      fun w => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
  refine ⟨c, lb, hlb, fun m' m => c0 * Bmat m' m, fB, hce, fun w m' => ?_, fun w => rfl⟩
  change c0 * fB0 w m' = _
  have h1 : fB0 w = fB_lin (σB_perm w) := by
    change fB0 w = fB0 (σB_perm.symm (σB_perm w)); rw [σB_perm.symm_apply_apply]
  rw [h1, hfB_mat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by simp only [σB_perm, Equiv.coe_fn_mk]; ring

lemma c2Scalar_mem_GammaX {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (μ : (GaloisField M.p M.dQ)ˣ) :
    C.inGammaX ((scalarHom (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) μ :
      GammaL (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ)) :
      Perm (Fin M.a₀ → GaloisField M.p M.dQ)) := by
  classical
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => (one_ne_zero : (1 : K) ≠ 0) (congrFun h ⟨0, ha0⟩)⟩⟩
  let s : Perm V := ((scalarHom K V μ : GammaL K V) : Perm V)
  have hs_add : ∀ x y : V, s (x + y) = s x + s y := fun x y => by
    dsimp only [s]; rw [scalarHom_apply, smul_add]; rfl
  have hs_smul : ∀ (a : K) (x : V), s (a • x) = a • s x := fun a x => by
    dsimp only [s]; rw [scalarHom_apply, smul_comm]; rfl
  have hs_gam : s ∈ GammaL K V := (scalarHom K V μ).2
  have hpol := C.hXpol
  cases hxt : M.polar.xType <;> simp only [C2Ctx.inGammaX, hxt] at hpol ⊢
  · exact hs_gam
  · obtain ⟨Bm, hB, Bf, hAlt, hNd, hBf, _, _⟩ := hpol
    refine ⟨Bm, hB, Bf, hAlt, hNd, hBf, RingEquiv.refl K, (μ : K) * (μ : K),
      mul_ne_zero μ.ne_zero μ.ne_zero, hs_add, hs_smul, fun x y => ?_⟩
    simp only [scalarHom_apply, Units.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
    change (μ : K) * ((μ : K) * Bf x y) = (μ : K) * (μ : K) * Bf x y; ring
  · obtain ⟨Hm, hH, fu, σ, hdu, hs2, hne, hpow, hHm, _, _⟩ := hpol
    refine ⟨Hm, hH, fu, σ, hdu, hs2, hne, hpow, hHm, hs_gam, RingEquiv.refl K,
      σ (μ : K) * (μ : K), mul_ne_zero (by simpa using μ.ne_zero) μ.ne_zero, hs_smul, fun x y => ?_⟩
    change ∑ i, ∑ j, σ ((μ : K) * x i) * C.eF (Hm i j) * ((μ : K) * y j) =
      σ (μ : K) * (μ : K) * ∑ i, ∑ j, σ (x i) * C.eF (Hm i j) * y j
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]; ring
  · obtain ⟨Qm, hQ, Q, hNd, hQE, _, _⟩ := hpol
    refine ⟨Qm, hQ, Q, hNd, hQE, hs_gam, RingEquiv.refl K, (μ : K) * (μ : K),
      mul_ne_zero μ.ne_zero μ.ne_zero, hs_smul, fun x => ?_⟩
    rw [scalarHom_apply, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul]; rfl

lemma c2XToS0Hom_mem_S0_tmul {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {sA : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hsA : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      sA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) :
    ∃ s ∈ C.S₀,
      letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (s x)) = C.eA.symm (sA u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let xs : C.X := ⟨C.eA.toEquiv.symm.permCongr sA, by
    rcases hsA with ⟨x, hx, hxe⟩
    have : C.eA.toEquiv.symm.permCongr sA = x := by
      rw [← hxe]; ext u; simp [Equiv.permCongr_apply]
    exact this ▸ hx⟩
  let s : Perm (Fin f.natDegree) := (C.φ.trans C.ι.toEquiv).symm.permCongr (C.ψ xs : Perm _)
  refine ⟨s, ⟨_, (C.ψ xs).2, rfl⟩, fun x u w hx => ?_⟩
  rw [← C.hφ (s x)]
  rw [← C.hφ x] at hx
  change C.ι (C.φ (C.φ.symm (C.ι.symm ((C.ψ xs : Perm _) (C.ι (C.φ x)))))) = _
  rw [C.φ.apply_symm_apply, C.ι.apply_symm_apply, hx, C.hψ_tmul]
  have hsA_eq : (xs : Perm C.A) (C.eA.symm u) = C.eA.symm (sA u) := by
    simp [xs, Equiv.permCongr_apply]
  rw [hsA_eq]

lemma c2XToS0Hom_linear {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (sA : {sA : Perm (Fin M.a₀ → GaloisField M.p M.dQ) //
      letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      sA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom}) :
    ∃ L : (Fin M.a₀ → GaloisField M.p M.dQ) ≃ₗ[GaloisField M.p M.dQ] (Fin M.a₀ → GaloisField M.p M.dQ),
      L.toEquiv = sA.1 := by
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  let gA : Perm (Fin M.a₀ → GaloisField M.p M.dQ) := sA.1
  have hpol := C.hXpol
  have hmem : gA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := sA.2
  cases hxt : M.polar.xType <;> simp only [hxt] at hpol
  · rw [hpol] at hmem; exact SLV_le_GLV _ _ hmem
  · rcases hpol with ⟨_, _, _, _, _, _, hSp, _⟩; rw [hSp] at hmem; rcases hmem with ⟨L, _, hL⟩; exact ⟨L, hL⟩
  · rcases hpol with ⟨_, _, _, _, _, _, _, _, _, hSU, _⟩; rw [hSU] at hmem; rcases hmem.1 with ⟨L, hL, _⟩; exact ⟨L, hL.symm⟩
  · rcases hpol with ⟨_, _, _, _, _, hOm, _⟩; rw [hOm] at hmem; exact OmegaV_le_GLV _ _ _ hmem

lemma c2Frob_eq_of_semilin {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {r₁ r₂ : ℕ} (hr1 : r₁ < M.dQ) (hr2 : r₂ < M.dQ)
    {f₁ f₂ : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hf1 : ∀ (c : GaloisField M.p M.dQ) u, f₁ (c • u) = (sigmaP ^ r₁) c • f₁ u)
    (hf2 : ∀ (c : GaloisField M.p M.dQ) u, f₂ (c • u) = (sigmaP ^ r₂) c • f₂ u)
    (hf0 : f₂ 0 = 0) (heq : f₁ = f₂) : r₁ = r₂ := by
  classical
  letI := C.hpF
  have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
  let e₀ : Fin M.a₀ → GaloisField M.p M.dQ := Pi.single ⟨0, ha0⟩ 1
  have he0 : e₀ ≠ 0 := fun h => (one_ne_zero : (1 : GaloisField M.p M.dQ) ≠ 0)
    (by simpa [e₀] using congrFun h ⟨0, ha0⟩)
  have hf2_ne : f₂ e₀ ≠ 0 := fun h => he0 (f₂.injective (h.trans hf0.symm))
  have hpow : ∀ c : GaloisField M.p M.dQ, c ^ (M.p ^ r₁) = c ^ (M.p ^ r₂) := fun c => by
    have h2 : f₁ (c • e₀) = f₂ (c • e₀) := congrArg (fun p : Perm _ => p (c • e₀)) heq
    rw [hf1, hf2, heq] at h2
    have h3 : ((sigmaP ^ r₁) c - (sigmaP ^ r₂) c) • f₂ e₀ = 0 := by rw [sub_smul, sub_eq_zero, h2]
    rcases smul_eq_zero.1 h3 with hc | hfe
    · simpa [sigmaP_pow_apply] using sub_eq_zero.1 hc
    · exact absurd hfe hf2_ne
  by_cases hq2 : M.p ^ M.dQ = 2
  · have hd1 : M.dQ = 1 := by
      have hp2 : 2 ≤ M.p := Nat.Prime.two_le Fact.out
      by_contra h
      have h22 : 2 ^ 2 ≤ M.p ^ M.dQ :=
        (Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right (by omega) (by have := C.hdQ1; omega))
      omega
    omega
  · have hq3 : 2 < M.p ^ M.dQ := by
      have hp2 : 2 ≤ M.p := Nat.Prime.two_le Fact.out
      have hq2' : 2 ≤ M.p ^ M.dQ := le_trans hp2 (Nat.le_self_pow (Nat.ne_of_gt C.hdQ1) _)
      omega
    obtain ⟨ζ, _, hζ⟩ := ffPrimGen?_exists C.hdQ1 rfl C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.2.2.1
    have hζ0 : C.ρ ζ ≠ 0 := fun h0 => by
      let _ : Fintype (GaloisField M.p M.dQ) := Fintype.ofFinite _
      let S := (Finset.univ.erase (0 : GaloisField M.p M.dQ)).erase 1
      have hsub : 0 < S.card := by
        have h1 : (Finset.univ.erase (0 : GaloisField M.p M.dQ)).card = M.p ^ M.dQ - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (Nat.ne_of_gt C.hdQ1)]
        have h2 : (Finset.univ.erase (0 : GaloisField M.p M.dQ)).card - 1 ≤ S.card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.1 hsub
      simp only [S, Finset.mem_erase, Finset.mem_univ] at hy
      obtain ⟨k, _, hk⟩ := hζ y hy.2.1
      rw [h0] at hk
      cases k with
      | zero => rw [pow_zero] at hk; exact hy.1 hk.symm
      | succ k => rw [zero_pow (Nat.succ_ne_zero k)] at hk; exact hy.2.1 hk.symm
    exact sigmaP_pow_inj C.hdQ1 rfl hζ0 hζ hr1 hr2 hpow

lemma c2Combine_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {α : Type*} (ts : List α)
    (taFn : α → (Fin M.a₀ → Fin (M.p ^ M.dQ)) → (Fin M.a₀ → Fin (M.p ^ M.dQ)))
    (fA_ta : α → Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hTa_add : ∀ t u v, fA_ta t (u + v) = fA_ta t u + fA_ta t v)
    (hTa_smul : ∀ t (c : GaloisField M.p M.dQ) u, fA_ta t (c • u) = c • fA_ta t u)
    (hTa_gam : ∀ t ∈ ts, C.inGammaX (fA_ta t))
    (hTa_eq : ∀ t ∈ ts, ∀ u i, C.ρ (taFn t u i) = fA_ta t (vecOf C.ρ u) i)
    (aFrob : ℕ → (Fin M.a₀ → Fin (M.p ^ M.dQ)) → (Fin M.a₀ → Fin (M.p ^ M.dQ)))
    (frobPerm : ℕ → Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hFrob_add : ∀ r u v, frobPerm r (u + v) = frobPerm r u + frobPerm r v)
    (hFrob_smul : ∀ r (c : GaloisField M.p M.dQ) u,
      frobPerm r (c • u) = (sigmaP ^ r) c • frobPerm r u)
    (hFrob_gam : ∀ r < M.dQ, C.inGammaX (frobPerm r))
    (hFrob_eq : ∀ r < M.dQ, ∀ u i, C.ρ (aFrob r u i) = frobPerm r (vecOf C.ρ u) i) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    let comb := ((List.range M.dQ).flatMap fun r =>
      (ts.map taFn).flatMap fun ta => pglB.map fun lb => (r, ta, lb)).mapM
      fun (r, ta, lb) => c2TensorPerm? C.eT M C.ops (fun v => aFrob r (ta v)) lb
    (∃ cs, comb = some cs) ∧
    (∀ cs, comb = some cs →
      cs.length = M.dQ * ts.length * pglB.length ∧
      (∀ c ∈ cs, c ∈ C.A₀) ∧
      (∀ (r : ℕ) (t : α) (lb : Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)),
        r < M.dQ → t ∈ ts → lb ∈ pglB →
        ∃ c ∈ cs, ∃ (Bmat : Fin M.b → Fin M.b → GaloisField M.p M.f₀)
          (fB : Perm (Fin M.b → GaloisField M.p M.f₀)),
          (∀ m' m, C.ρ (lb m' m) = @algebraMap _ _ _ _ C.alg (Bmat m' m)) ∧
          (∀ w m', fB w m' = ∑ m, Bmat m' m * (sigmaP ^ r) (w m)) ∧
          (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
           letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
           ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
             C.ι (M.vecIdx (c x)) =
               C.eA.symm ((frobPerm r * fA_ta t) u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (fB w))) ∧
      (ts.Nodup →
        (∀ r₁ < M.dQ, ∀ t₁ ∈ ts, ∀ r₂ < M.dQ, ∀ t₂ ∈ ts, ∀ sA : Perm (Fin M.a₀ → GaloisField M.p M.dQ),
          (letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
           sA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) →
          frobPerm r₁ * fA_ta t₁ = frobPerm r₂ * fA_ta t₂ * sA → r₁ = r₂ ∧ t₁ = t₂) →
        ∀ (i j : Fin cs.length) s, s ∈ C.S₀ → cs[i.1]'i.2 = cs[j.1]'j.2 * s → i = j)) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
  let σA : ℕ → GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ := fun r => sigmaP ^ r
  let σB : ℕ → GaloisField M.p M.f₀ ≃+* GaloisField M.p M.f₀ := fun r => sigmaP ^ r
  have hσAB : ∀ r c, algebraMap K_q K_Q (σB r c) = σA r (algebraMap K_q K_Q c) := fun r c => by
    change @algebraMap K_q K_Q _ _ C.alg ((sigmaP ^ r) c) =
      (sigmaP ^ r) (@algebraMap K_q K_Q _ _ C.alg c)
    rw [sigmaP_pow_apply, sigmaP_pow_apply, map_pow]
  let idx := (List.range M.dQ).flatMap fun r => ts.flatMap fun t => pglB.map fun lb => (r, t, lb)
  let mkP : ℕ × α × (Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)) → Option (Perm (Fin f.natDegree)) :=
    fun (r, t, lb) => c2TensorPerm? C.eT M C.ops (fun v => aFrob r (taFn t v)) lb
  have hcomb_map :
      ((List.range M.dQ).flatMap fun r =>
        (ts.map taFn).flatMap fun ta => pglB.map fun lb => (r, ta, lb)).mapM
        (fun (r, ta, lb) => c2TensorPerm? C.eT M C.ops (fun v => aFrob r (ta v)) lb) =
      idx.mapM mkP := by
    rw [show ((List.range M.dQ).flatMap fun r =>
        (ts.map taFn).flatMap fun ta => pglB.map fun lb => (r, ta, lb)) =
      idx.map fun (r, t, lb) => (r, taFn t, lb) by
      simp [idx, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]]
    rw [List.mapM_map]; rfl
  let P (p : ℕ × α × (Fin M.b → Fin M.b → Fin (M.p ^ M.dQ))) (c : Perm (Fin f.natDegree)) : Prop :=
    c ∈ C.A₀ ∧
    ∃ (Bmat : Fin M.b → Fin M.b → K_q) (fB : Perm (Fin M.b → K_q)),
      (∀ m' m, C.ρ (p.2.2 m' m) = algebraMap K_q K_Q (Bmat m' m)) ∧
      (∀ w m', fB w m' = ∑ m, Bmat m' m * σB p.1 (w m)) ∧
      (∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[K_q] C.eB.symm w →
        C.ι (M.vecIdx (c x)) = C.eA.symm ((frobPerm p.1 * fA_ta p.2.1) u) ⊗ₜ[K_q] C.eB.symm (fB w))
  have hmem_one : ∀ p ∈ idx, ∃ c, mkP p = some c ∧ P p c := by
    rintro ⟨r, t, lb⟩ hp
    rcases List.mem_flatMap.1 hp with ⟨r', hr', ht⟩
    rcases List.mem_flatMap.1 ht with ⟨t', ht', hlb⟩
    rcases List.mem_map.1 hlb with ⟨lb', hlb', heq⟩; cases heq
    have hr_lt : r < M.dQ := List.mem_range.1 hr'
    obtain ⟨_, _, Bmat, hLB, fB_lin, hfB_lin⟩ := C.c2BuildPGLB_spec.1 lb hlb'
    let σB_perm : Perm (Fin M.b → K_q) :=
      { toFun := fun w m => σB r (w m), invFun := fun w m => (σB r).symm (w m),
        left_inv := fun w => funext fun m => (σB r).symm_apply_apply _,
        right_inv := fun w => funext fun m => (σB r).apply_symm_apply _ }
    let fB : Perm (Fin M.b → K_q) := σB_perm.trans fB_lin
    have hfB : ∀ w m', fB w m' = ∑ m, Bmat m' m * σB r (w m) := fun w m' => by
      simp [fB, σB_perm, hfB_lin]
    let fA := frobPerm r * fA_ta t
    have hfA_add : ∀ u v, fA (u + v) = fA u + fA v := fun u v => by
      simp [fA, Perm.mul_apply, hTa_add, hFrob_add]
    have hfA_smul : ∀ (a : K_Q) u, fA (a • u) = σA r a • fA u := fun a u => by
      simp [fA, Perm.mul_apply, hTa_smul, hFrob_smul, σA]
    have hfA_gam : C.inGammaX fA := C.inGammaX_mul (hFrob_gam r hr_lt) (hTa_gam t ht')
    have hTA : ∀ u i, C.ρ (aFrob r (taFn t u) i) = fA (vecOf C.ρ u) i := fun u i => by
      rw [hFrob_eq r hr_lt]
      have hvec : vecOf C.ρ (taFn t u) = fA_ta t (vecOf C.ρ u) := funext fun j => hTa_eq t ht' u j
      rw [hvec]; rfl
    obtain ⟨c, hcA0, hc_some, hc_tmul⟩ := C.tensor_mem_a0 (σA r) (σB r) (hσAB r) fA
      hfA_add hfA_smul hTA hfA_gam Bmat hLB fB hfB
    exact ⟨c, hc_some, hcA0, Bmat, fB, hLB, hfB, hc_tmul⟩
  have hspec := list_mapM_prop mkP P idx hmem_one
  dsimp only
  rw [hcomb_map]
  refine ⟨hspec.1, fun cs hcs => ?_⟩
  obtain ⟨hmem, hcov⟩ := hspec.2 cs hcs
  have hlen_idx : idx.length = M.dQ * ts.length * pglB.length := by
    simp only [idx, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
      smul_eq_mul, List.length_range]; ring
  have hcs_len : cs.length = idx.length := list_mapM_length mkP idx cs hcs
  have hget : ∀ (k : Fin cs.length), ∃ c', mkP (idx[k.1]'(by omega)) = some c' ∧
      c' = cs[k.1]'k.2 ∧ P (idx[k.1]'(by omega)) (cs[k.1]'k.2) := fun k => by
    have hidx_get : ∀ (l : List (ℕ × α × (Fin M.b → Fin M.b → Fin (M.p ^ M.dQ))))
        (bs : List (Perm (Fin f.natDegree))) (hbs : l.mapM mkP = some bs)
        (k : ℕ) (hk : k < bs.length),
        ∃ hl : k < l.length, mkP (l[k]'hl) = some (bs[k]'hk) := fun l => by
      induction l with
      | nil => intro bs hbs k hk; simp at hbs; subst hbs; simp at hk
      | cons hd tl ih =>
        intro bs hbs k hk
        simp only [List.mapM_cons, bind, Option.bind] at hbs
        cases hhd : mkP hd with
        | none => rw [hhd] at hbs; simp at hbs
        | some b0 =>
          rw [hhd] at hbs
          cases htl : tl.mapM mkP with
          | none => rw [htl] at hbs; simp at hbs
          | some bs' =>
            rw [htl] at hbs; cases Option.some.inj hbs
            cases k with
            | zero => exact ⟨Nat.zero_lt_succ _, by simpa using hhd⟩
            | succ k' =>
              obtain ⟨hk', hmk'⟩ := ih bs' htl k' (by simpa using hk)
              exact ⟨Nat.succ_lt_succ hk', by simpa using hmk'⟩
    obtain ⟨hl, hmk⟩ := hidx_get idx cs hcs k.1 k.2
    obtain ⟨c0, hc0, hP0⟩ := hmem_one _ (List.getElem_mem hl)
    have heq0 : c0 = cs[k.1]'k.2 := Option.some.inj (hc0.symm.trans hmk)
    exact ⟨cs[k.1]'k.2, hmk, rfl, heq0 ▸ hP0⟩
  refine ⟨by rw [hcs_len, hlen_idx], fun c hc => by rcases hmem c hc with ⟨_, _, _, hcA0, _⟩; exact hcA0,
      fun r t lb hr ht hlb => ?_, fun hts_nd huniq i j s hs heq => ?_⟩
  · have hp : (r, t, lb) ∈ idx := List.mem_flatMap.2 ⟨r, List.mem_range.2 hr,
      List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨lb, hlb, rfl⟩⟩⟩
    rcases hcov (r, t, lb) hp with ⟨c, hc, _, _, Bmat, fB, hLB, hfB, htmul⟩
    exact ⟨c, hc, Bmat, fB, hLB, hfB, htmul⟩
  · have hi_idx : i.1 < idx.length := by omega
    have hj_idx : j.1 < idx.length := by omega
    obtain ⟨_, _, _, -, Bmat₁, fB₁, hLB₁, hfB₁, htmul₁⟩ := hget i
    obtain ⟨_, _, _, -, Bmat₂, fB₂, hLB₂, hfB₂, htmul₂⟩ := hget j
    let p₁ := idx[i.1]'hi_idx; let p₂ := idx[j.1]'hj_idx
    have hp1_mem : p₁ ∈ idx := List.getElem_mem hi_idx
    have hp2_mem : p₂ ∈ idx := List.getElem_mem hj_idx
    rcases List.mem_flatMap.1 hp1_mem with ⟨r₁, hr1, ht1⟩; rcases List.mem_flatMap.1 ht1 with ⟨t₁, ht1', hlb1⟩
    rcases List.mem_map.1 hlb1 with ⟨lb₁, hlb1', hp1_eq⟩
    rcases List.mem_flatMap.1 hp2_mem with ⟨r₂, hr2, ht2⟩; rcases List.mem_flatMap.1 ht2 with ⟨t₂, ht2', hlb2⟩
    rcases List.mem_map.1 hlb2 with ⟨lb₂, hlb2', hp2_eq⟩
    have hr1_lt : r₁ < M.dQ := List.mem_range.1 hr1; have hr2_lt : r₂ < M.dQ := List.mem_range.1 hr2
    have hpi_eq : p₁ = (r₁, t₁, lb₁) := hp1_eq.symm; have hpj_eq : p₂ = (r₂, t₂, lb₂) := hp2_eq.symm
    rcases hs with ⟨Ls, hLs, rfl⟩
    obtain ⟨xs, hxs⟩ := C.hψ_bij.2 ⟨Ls, hLs⟩
    let sA : Perm (Fin M.a₀ → K_Q) := C.eA.toEquiv.permCongr xs.1
    have hsA_X : sA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := ⟨xs.1, xs.2, rfl⟩
    have hs_tmul : ∀ y u w, C.ι (M.vecIdx y) = C.eA.symm u ⊗ₜ[K_q] C.eB.symm w →
        C.ι (M.vecIdx (((C.φ.trans C.ι.toEquiv).symm.permCongr Ls) y)) =
          C.eA.symm (sA u) ⊗ₜ[K_q] C.eB.symm w := fun y u w hy => by
      have hsub : (C.ψ xs : Perm _) = Ls := congrArg Subtype.val hxs
      have h1 : C.ι (M.vecIdx (((C.φ.trans C.ι.toEquiv).symm.permCongr Ls) y)) = Ls (C.ι (M.vecIdx y)) := by
        rw [← C.hφ, ← C.hφ y]
        change C.ι (C.φ (C.φ.symm (C.ι.symm (Ls (C.ι (C.φ y)))))) = Ls (C.ι (C.φ y))
        rw [C.φ.apply_symm_apply, C.ι.apply_symm_apply]
      rw [h1, hy, ← hsub, C.hψ_tmul]
      have hsA_eq : C.eA.symm (sA u) = (xs.1 : Perm C.A) (C.eA.symm u) := by
        simp [sA, Equiv.permCongr_apply]
      rw [hsA_eq]
    have htmul_prod : ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[K_q] C.eB.symm w →
        C.ι (M.vecIdx ((cs[j.1]'j.2 * (C.φ.trans C.ι.toEquiv).symm.permCongr Ls) x)) =
          C.eA.symm (((frobPerm p₂.1 * fA_ta p₂.2.1) * sA) u) ⊗ₜ[K_q] C.eB.symm (fB₂ w) := fun x u w hx => by
      rw [Perm.mul_apply]; exact htmul₂ _ _ _ (hs_tmul x u w hx)
    have heq_tmul : ∀ u w, C.eA.symm ((frobPerm p₁.1 * fA_ta p₁.2.1) u) ⊗ₜ[K_q] C.eB.symm (fB₁ w) =
        C.eA.symm (((frobPerm p₂.1 * fA_ta p₂.2.1) * sA) u) ⊗ₜ[K_q] C.eB.symm (fB₂ w) := fun u w => by
      let x := C.φ.symm (C.ι.symm (C.eA.symm u ⊗ₜ[K_q] C.eB.symm w))
      have hx : C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[K_q] C.eB.symm w := by
        rw [← C.hφ x, C.φ.apply_symm_apply, C.ι.apply_symm_apply]
      have hL1 := htmul₁ x u w hx; have hL2 := htmul_prod x u w hx
      change cs[i.1]'i.2 = cs[j.1]'j.2 * (C.φ.trans C.ι.toEquiv).symm.permCongr Ls at heq
      rw [← heq] at hL2; exact hL1.symm.trans hL2
    have hA1_add : ∀ x y, (frobPerm p₁.1 * fA_ta p₁.2.1) (x + y) =
        (frobPerm p₁.1 * fA_ta p₁.2.1) x + (frobPerm p₁.1 * fA_ta p₁.2.1) y := fun x y => by
      simp [Perm.mul_apply, hTa_add, hFrob_add]
    have hA1_smul : ∀ (c : K_Q) x, (frobPerm p₁.1 * fA_ta p₁.2.1) (c • x) =
        (sigmaP ^ p₁.1) c • (frobPerm p₁.1 * fA_ta p₁.2.1) x := fun c x => by
      simp [Perm.mul_apply, hTa_smul, hFrob_smul]
    obtain ⟨sAL, hsAL⟩ := c2XToS0Hom_linear C ⟨sA, hsA_X⟩
    change sAL.toEquiv = sA at hsAL
    have hA2_add : ∀ x y, ((frobPerm p₂.1 * fA_ta p₂.2.1) * sA) (x + y) =
        ((frobPerm p₂.1 * fA_ta p₂.2.1) * sA) x + ((frobPerm p₂.1 * fA_ta p₂.2.1) * sA) y := fun x y => by
      have hsadd : ∀ u v, sA (u + v) = sA u + sA v := by rw [← hsAL]; exact sAL.map_add
      simp [Perm.mul_apply, hsadd, hTa_add, hFrob_add]
    have hA2_smul : ∀ (c : K_Q) x, ((frobPerm p₂.1 * fA_ta p₂.2.1) * sA) (c • x) =
        (sigmaP ^ p₂.1) c • ((frobPerm p₂.1 * fA_ta p₂.2.1) * sA) x := fun c x => by
      have hssmul : ∀ (c : K_Q) u, sA (c • u) = c • sA u := by rw [← hsAL]; exact sAL.map_smul
      simp [Perm.mul_apply, hssmul, hTa_smul, hFrob_smul]
    have hLB1' : ∀ m' m, C.ρ (lb₁ m' m) = @algebraMap K_q K_Q _ _ C.alg (Bmat₁ m' m) := fun m' m => by
      simpa [p₁, hpi_eq] using hLB₁ m' m
    have hLB2' : ∀ m' m, C.ρ (lb₂ m' m) = @algebraMap K_q K_Q _ _ C.alg (Bmat₂ m' m) := fun m' m => by
      simpa [p₂, hpj_eq] using hLB₂ m' m
    have hfB1' : ∀ w m', fB₁ w m' = ∑ m, Bmat₁ m' m * (sigmaP ^ p₁.1) (w m) := fun w m' => by
      dsimp only [σB] at hfB₁; simpa [p₁, hpi_eq] using hfB₁ w m'
    have hfB2' : ∀ w m', fB₂ w m' = ∑ m, Bmat₂ m' m * (sigmaP ^ p₂.1) (w m) := fun w m' => by
      dsimp only [σB] at hfB₂; simpa [p₂, hpj_eq] using hfB₂ w m'
    obtain ⟨hlb_eq, hfA_eq⟩ := c2Tensor_pglB_eq C pglB rfl hlb1' hlb2'
      hA1_add hA1_smul hA2_add hA2_smul hLB1' hLB2' hfB1' hfB2' heq_tmul
    rw [hpi_eq, hpj_eq] at hfA_eq
    have hp_r : r₁ = r₂ ∧ t₁ = t₂ := huniq r₁ hr1_lt t₁ ht1' r₂ hr2_lt t₂ ht2' sA hsA_X hfA_eq
    have hp_eq : p₁ = p₂ := by rw [hpi_eq, hpj_eq, hp_r.1, hp_r.2, hlb_eq]
    have hidx_nd : idx.Nodup := by
      refine List.nodup_flatMap.2 ⟨fun r _ => List.nodup_flatMap.2 ⟨fun t _ =>
        (c2BuildPGLB_nodup C).map fun _ _ h => by cases h; rfl,
        hts_nd.imp fun {t₁ t₂} hne p hp1 hp2 => by
          rcases List.mem_map.1 hp1 with ⟨lb₁, _, rfl⟩
          rcases List.mem_map.1 hp2 with ⟨lb₂, _, h⟩; cases h; exact hne rfl⟩,
        List.nodup_range.imp fun {r₁ r₂} hne p hp1 hp2 => by
          rcases List.mem_flatMap.1 hp1 with ⟨t₁, _, hp1'⟩; rcases List.mem_map.1 hp1' with ⟨lb₁, _, rfl⟩
          rcases List.mem_flatMap.1 hp2 with ⟨t₂, _, hp2'⟩; rcases List.mem_map.1 hp2' with ⟨lb₂, _, h⟩
          cases h; exact hne rfl⟩
    have hfi : (⟨i.1, hi_idx⟩ : Fin idx.length) = ⟨j.1, hj_idx⟩ := (List.nodup_iff_injective_getElem.1 hidx_nd) hp_eq
    exact Fin.ext (congrArg (Fin.val : Fin idx.length → ℕ) hfi)

lemma c2Cosets_len_bound {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {k : ℕ} (hk : k ≤ 4 * (M.p ^ M.dQ)) :
    M.dQ * k * (c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops
      (c2SubElemsQ M.p M.dQ M.f₀ C.ops)).length ≤ f.natDegree := by
  have hpgl := C.c2BuildPGLB_spec.2.2
  have hV := C.hV
  have hq_le_Q : M.p ^ M.f₀ ≤ M.p ^ M.dQ := by
    apply Nat.pow_le_pow_right (Fact.out : M.p.Prime).pos
    rw [M.hdQ]; exact Nat.le_mul_of_pos_left M.f₀ hV.2.1
  have hlt := c2_n1_index_lt_n M.hp C.hdQ1 rfl hq_le_Q M.hb hV.2.2.2.1
  have hpos : 1 ≤ (M.p ^ M.dQ) ^ (M.b - 1) * (M.p ^ M.f₀) ^ M.b * Nat.factorial M.b := by
    have := M.hp; exact Nat.succ_le_of_lt (by positivity)
  have hle1 : 4 * M.dQ * (M.p ^ M.dQ) ^ 2 * (M.p ^ M.f₀) ^ (M.b ^ 2) < (M.p ^ M.dQ) ^ (M.a₀ * M.b) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hpos) hlt
  have hn_eq : f.natDegree = (M.p ^ M.dQ) ^ (M.a₀ * M.b) := by
    calc f.natDegree = M.p ^ M.e := M.hn
      _ = M.p ^ (M.dQ * (M.a₀ * M.b)) := by rw [M.he, M.hdQ]; ring_nf
      _ = (M.p ^ M.dQ) ^ (M.a₀ * M.b) := pow_mul _ _ _
  have hk_le : M.dQ * k ≤ 4 * M.dQ * (M.p ^ M.dQ) ^ 2 := by
    have hQ1 : M.p ^ M.dQ ≤ (M.p ^ M.dQ) ^ 2 := by nlinarith
    calc M.dQ * k ≤ M.dQ * (4 * M.p ^ M.dQ) := Nat.mul_le_mul_left _ hk
      _ = 4 * M.dQ * M.p ^ M.dQ := by ring
      _ ≤ 4 * M.dQ * (M.p ^ M.dQ) ^ 2 := Nat.mul_le_mul_left _ hQ1
  calc M.dQ * k * (c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops
          (c2SubElemsQ M.p M.dQ M.f₀ C.ops)).length
      ≤ 4 * M.dQ * (M.p ^ M.dQ) ^ 2 * (M.p ^ M.f₀) ^ (M.b ^ 2) := Nat.mul_le_mul hk_le hpgl
    _ ≤ (M.p ^ M.dQ) ^ (M.a₀ * M.b) := hle1.le
    _ = f.natDegree := hn_eq.symm

lemma c2Coset_split_of_A0 {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {g : Perm (Fin f.natDegree)} (hg : g ∈ C.A₀) :
    letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    ∃ (r : ℕ) (c : (GaloisField M.p M.f₀)ˣ)
      (lb : Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)),
      lb ∈ c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ∧
      ∃ (Bmat : Fin M.b → Fin M.b → GaloisField M.p M.f₀)
      (fB : Perm (Fin M.b → GaloisField M.p M.f₀))
      (fA' : Perm (Fin M.a₀ → GaloisField M.p M.dQ)),
      r < M.dQ ∧
      (∀ u v, fA' (u + v) = fA' u + fA' v) ∧
      (∀ (a : GaloisField M.p M.dQ) u, fA' (a • u) = (sigmaP ^ r) a • fA' u) ∧
      C.inGammaX fA' ∧
      (∀ m' m, C.ρ (lb m' m) = @algebraMap _ _ _ _ C.alg (Bmat m' m)) ∧
      (∀ w m', fB w m' = ∑ m, Bmat m' m * (sigmaP ^ r) (w m)) ∧
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (g x)) = C.eA.symm (fA' u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (fB w) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  rcases hg with ⟨_, _, σA, σB, gA, gB, hσAB, hgA_add, hgA_smul, hgB_add, hgB_smul, htmul, hgA_gam⟩
  obtain ⟨r, hr, hσA⟩ := ringAut_eq_sigmaP_pow C.hdQ1 σA
  have hσB : σB = sigmaP ^ r := RingEquiv.ext fun x => (RingHom.injective (@algebraMap K_q K_Q _ _ C.alg)) (by
    rw [hσAB, hσA, sigmaP_pow_apply, sigmaP_pow_apply, map_pow])
  obtain ⟨c, lb, hlb, Bmat, fB, hLB, hfB_mat, hfB_val⟩ :=
    c2PglB_decompose C σB gB hgB_add hgB_smul
  have hfB : ∀ w m', fB w m' = ∑ m, Bmat m' m * (sigmaP ^ r) (w m) := fun w m' => by
    rw [hfB_mat, hσB]
  let c_Q : K_Q := algebraMap K_q K_Q (c : K_q)
  have hcQ0 : c_Q ≠ 0 := by simpa [c_Q] using c.ne_zero
  let μ_Q : K_Qˣ := (Units.mk0 c_Q hcQ0)⁻¹
  have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
  haveI : Nontrivial (Fin M.a₀ → K_Q) := ⟨⟨fun _ => 1, 0, fun h => (one_ne_zero : (1 : K_Q) ≠ 0) (congrFun h ⟨0, ha0⟩)⟩⟩
  let sc : Perm (Fin M.a₀ → K_Q) := ((scalarHom K_Q (Fin M.a₀ → K_Q) μ_Q : GammaL K_Q _) : Perm _)
  let fA' : Perm (Fin M.a₀ → K_Q) := sc * C.eA.toEquiv.permCongr gA
  have hfA'_add : ∀ u v, fA' (u + v) = fA' u + fA' v := fun u v => by
    change μ_Q • C.eA (gA (C.eA.symm (u + v))) = μ_Q • C.eA (gA (C.eA.symm u)) + μ_Q • C.eA (gA (C.eA.symm v))
    rw [C.eA.symm.map_add, hgA_add, C.eA.map_add, smul_add]
  have hfA'_smul : ∀ (a : K_Q) u, fA' (a • u) = (sigmaP ^ r) a • fA' u := fun a u => by
    change μ_Q • C.eA (gA (C.eA.symm (a • u))) = (sigmaP ^ r) a • (μ_Q • C.eA (gA (C.eA.symm u)))
    rw [C.eA.symm.map_smul, hgA_smul, C.eA.map_smul, hσA, smul_comm]
  have hfA'_gam : C.inGammaX fA' := C.inGammaX_mul (c2Scalar_mem_GammaX C μ_Q) hgA_gam
  refine ⟨r, c, lb, hlb, Bmat, fB, fA', hr, hfA'_add, hfA'_smul, hfA'_gam, hLB, hfB, fun x u w hx => ?_⟩
  have h1 := congrArg (C.ι.toEquiv.permCongr (C.φ.permCongr g)) hx
  have hL : (C.ι.toEquiv.permCongr (C.φ.permCongr g)) (C.ι (M.vecIdx x)) = C.ι (M.vecIdx (g x)) := by
    rw [← C.hφ x, ← C.hφ (g x)]
    change C.ι (C.φ (g (C.φ.symm (C.ι.symm (C.ι (C.φ x)))))) = _
    rw [C.ι.symm_apply_apply, C.φ.symm_apply_apply]
  rw [hL, htmul] at h1; rw [h1]
  have hfA_eval : fA' u = μ_Q • C.eA (gA (C.eA.symm u)) := by
    simp [fA', sc, scalarHom_apply, Equiv.permCongr_apply]
  have hfB_eval : fB w = (c : K_q) • C.eB (gB (C.eB.symm w)) := hfB_val w
  rw [hfA_eval, hfB_eval]
  have hscA : C.eA.symm (μ_Q • C.eA (gA (C.eA.symm u))) =
      (c⁻¹ : K_qˣ) • gA (C.eA.symm u) := by
    rw [Units.smul_def, map_smul, C.eA.symm_apply_apply]
    have hμ_val : (μ_Q : K_Q) = @algebraMap K_q K_Q _ _ C.alg ((c⁻¹ : K_qˣ) : K_q) := by
      simp [μ_Q, c_Q]
    rw [hμ_val, algebraMap_smul]; exact (Units.smul_def _ _).symm
  have hscB : C.eB.symm ((c : K_q) • C.eB (gB (C.eB.symm w))) = (c : K_q) • gB (C.eB.symm w) := by
    rw [map_smul, C.eB.symm_apply_apply]
  rw [hscA, hscB, Units.smul_def, TensorProduct.smul_tmul, smul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

lemma c2S0_mem_A0 {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {s : Perm (Fin f.natDegree)} (hs : s ∈ C.S₀) : s ∈ C.A₀ := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  rcases hs with ⟨Ls, hLs, rfl⟩
  have hLs' := C.hXt_le hLs
  rcases Subgroup.mem_map.1 hLs' with ⟨Lp, hLp, hLe⟩
  rcases Subgroup.mem_map.1 hLp with ⟨g, hg_st, rfl⟩
  rcases Subgroup.mem_map.1 hg_st with ⟨⟨g0, hg0G⟩, hg0s, rfl⟩
  have heq : (permCongrHom (C.φ.trans C.ι.toEquiv).symm).toMonoidHom Ls = g0 := by
    ext1 x
    have h0 : C.ι (C.φ (g0 x)) = Ls (C.ι (C.φ x)) := by
      have h := congrArg (fun p : Perm _ => p (C.ι (C.φ x))) hLe
      change (C.ι.permCongr (C.φ.permCongr g0)) (C.ι (C.φ x)) = Ls (C.ι (C.φ x)) at h
      simpa [Equiv.permCongr_apply] using h
    change C.φ.symm (C.ι.symm (Ls (C.ι (C.φ x)))) = g0 x
    rw [← h0, C.ι.symm_apply_apply, C.φ.symm_apply_apply]
  rw [heq]; exact C.g0_le_a0 ⟨hg0G, hg0s⟩

lemma c2Coset_eq_of_tensor {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {g₁ g₂ : Perm (Fin f.natDegree)} (hg1A : g₁ ∈ C.A₀) (hg2A : g₂ ∈ C.A₀)
    (hg1 : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (g₁ x)) = C.ι (M.vecIdx (g₂ x))) :
    g₁ = g₂ := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀
  let L₁ := C.ι.toEquiv.permCongr (C.φ.permCongr g₁)
  let L₂ := C.ι.toEquiv.permCongr (C.φ.permCongr g₂)
  have hL_tmul : ∀ (a : C.A) (b : C.B), L₁ (a ⊗ₜ[K_q] b) = L₂ (a ⊗ₜ[K_q] b) := fun a b => by
    let x := C.φ.symm (C.ι.symm (a ⊗ₜ[K_q] b))
    have hx : C.ι (M.vecIdx x) = C.eA.symm (C.eA a) ⊗ₜ[K_q] C.eB.symm (C.eB b) := by
      rw [← C.hφ x, C.φ.apply_symm_apply, C.ι.apply_symm_apply, C.eA.symm_apply_apply, C.eB.symm_apply_apply]
    have h := hg1 x (C.eA a) (C.eB b) hx
    dsimp only [L₁, L₂]
    rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.permCongr_apply]
    change C.ι (C.φ (g₁ (C.φ.symm (C.ι.symm (a ⊗ₜ[K_q] b))))) =
      C.ι (C.φ (g₂ (C.φ.symm (C.ι.symm (a ⊗ₜ[K_q] b)))))
    change C.ι (M.vecIdx (g₁ x)) = C.ι (M.vecIdx (g₂ x)) at h
    rw [← C.hφ (g₁ x), ← C.hφ (g₂ x)] at h
    exact h
  have hadd1 : ∀ t₁ t₂, L₁ (t₁ + t₂) = L₁ t₁ + L₁ t₂ := hg1A.2.1
  have hadd2 : ∀ t₁ t₂, L₂ (t₁ + t₂) = L₂ t₁ + L₂ t₂ := hg2A.2.1
  have hall : ∀ t : TensorProduct K_q C.A C.B, L₁ t = L₂ t := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b => exact hL_tmul a b
    | add a b ha hb => rw [hadd1, hadd2, ha, hb]
  ext x
  have h := hall (C.ι (M.vecIdx x))
  dsimp only [L₁, L₂] at h
  rw [Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.permCongr_apply, Equiv.permCongr_apply] at h
  change C.ι (C.φ (g₁ (C.φ.symm (C.ι.symm (C.ι (M.vecIdx x)))))) =
    C.ι (C.φ (g₂ (C.φ.symm (C.ι.symm (C.ι (M.vecIdx x)))))) at h
  rw [← C.hφ x, C.ι.symm_apply_apply, C.φ.symm_apply_apply] at h
  exact congrArg Fin.val (C.φ.injective (C.ι.injective h))

lemma c2Coset_cover_of_decomp {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {g c0 : Perm (Fin f.natDegree)} (hgA : g ∈ C.A₀) (hc0A : c0 ∈ C.A₀) {r : ℕ}
    {lb : Fin M.b → Fin M.b → Fin (M.p ^ M.dQ)}
    {Bmat Bmat0 : Fin M.b → Fin M.b → GaloisField M.p M.f₀}
    {fB fB0 : Perm (Fin M.b → GaloisField M.p M.f₀)}
    {fA' fA_c sA : Perm (Fin M.a₀ → GaloisField M.p M.dQ)}
    (hsA : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      sA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom)
    (hLB : ∀ m' m, C.ρ (lb m' m) = @algebraMap _ _ _ _ C.alg (Bmat m' m))
    (hLB0 : ∀ m' m, C.ρ (lb m' m) = @algebraMap _ _ _ _ C.alg (Bmat0 m' m))
    (hfB : ∀ w m', fB w m' = ∑ m, Bmat m' m * (sigmaP ^ r) (w m))
    (hfB0 : ∀ w m', fB0 w m' = ∑ m, Bmat0 m' m * (sigmaP ^ r) (w m))
    (hfA_eq : fA_c * sA = fA')
    (htmul_g : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (g x)) = C.eA.symm (fA' u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (fB w))
    (htmul_c : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (c0 x)) = C.eA.symm (fA_c u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm (fB0 w)) :
    ∃ s ∈ C.S₀, g = c0 * s := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  obtain ⟨s, hsS, hs_tmul⟩ := c2XToS0Hom_mem_S0_tmul C hsA
  have hLB_eq : Bmat0 = Bmat := funext fun m' => funext fun m =>
    (RingHom.injective (@algebraMap K_q K_Q _ _ C.alg)) (by rw [← hLB0, ← hLB])
  have hfB_eq : fB0 = fB := Equiv.ext fun w' => funext fun m' => by rw [hfB0, hfB, hLB_eq]
  refine ⟨s, hsS, c2Coset_eq_of_tensor C hgA (C.A₀.mul_mem hc0A (c2S0_mem_A0 C hsS)) fun x u w hx => ?_⟩
  rw [htmul_g x u w hx, Perm.mul_apply, htmul_c (s x) (sA u) w (hs_tmul x u w hx), hfB_eq,
    ← Perm.mul_apply fA_c sA u, hfA_eq]

/-! ### Case 1: `.sl` (`X = SLV`) -/

private def c2SlDiagL {K : Type*} [Field K] {a₀ : ℕ} (ha₀ : 0 < a₀) (μ : Kˣ) :
    (Fin a₀ → K) ≃ₗ[K] (Fin a₀ → K) where
  toFun v i := if i.1 = 0 then (μ : K) * v i else v i
  invFun v i := if i.1 = 0 then (μ⁻¹ : Kˣ) * v i else v i
  map_add' x y := funext fun i => by by_cases hi : i.1 = 0 <;> simp [hi, mul_add]
  map_smul' a x := funext fun i => by by_cases hi : i.1 = 0 <;> simp [hi]; ring
  left_inv v := funext fun i => by by_cases hi : i.1 = 0 <;> simp [hi]
  right_inv v := funext fun i => by by_cases hi : i.1 = 0 <;> simp [hi]

private lemma c2SlDiagL_det {K : Type*} [Field K] {a₀ : ℕ} (ha₀ : 0 < a₀) (μ : Kˣ) :
    LinearMap.det (c2SlDiagL ha₀ μ).toLinearMap = (μ : K) := by
  let d : Fin a₀ → K := fun i => if i.1 = 0 then (μ : K) else 1
  have hm : (c2SlDiagL ha₀ μ).toLinearMap = Matrix.toLin' (Matrix.diagonal d) := by
    ext v i; simp [c2SlDiagL, Matrix.toLin'_apply, Matrix.mulVec_diagonal, d]
  rw [hm, LinearMap.det_toLin', Matrix.det_diagonal]
  rw [Finset.prod_eq_single ⟨0, ha₀⟩]
  · simp [d]
  · intro j _ hj; simp [d, Fin.ext_iff.not.1 hj]
  · intro h; exact absurd (Finset.mem_univ _) h

private def c2SlFrobPerm {p dQ a₀ : ℕ} [Fact p.Prime] (r : ℕ) :
    Perm (Fin a₀ → GaloisField p dQ) where
  toFun v i := (sigmaP ^ r) (v i)
  invFun v i := (sigmaP ^ r).symm (v i)
  left_inv v := funext fun i => (sigmaP ^ r).symm_apply_apply _
  right_inv v := funext fun i => (sigmaP ^ r).apply_symm_apply _

lemma c2CosetsA0?_sl {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hxt : M.polar.xType = .sl) (ζ : Fin (M.p ^ M.dQ)) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    (∃ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?)) ∧
    (∀ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?) →
      0 < cosetsA0.length ∧ cosetsA0.length ≤ f.natDegree ∧
      (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ c ∈ cosetsA0, c ∈ C.A₀) ∧
      (∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s) ∧
      ∀ (i j : Fin cosetsA0.length) s, s ∈ C.S₀ →
        cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  let q := M.p ^ M.dQ; let nzQ := (List.finRange q).filter fun c => c != C.ops.zero
  have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have hSL : C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom = SLV K_Q V := by
    have hpol := C.hXpol; rw [hxt] at hpol; exact hpol
  have hnz_nd : nzQ.Nodup := (List.nodup_finRange q).filter _
  have hnz_ne : ∀ μ ∈ nzQ, C.ρ μ ≠ 0 := fun μ hμ h0 =>
    bne_iff_ne.1 (List.mem_filter.1 hμ).2 (C.ρ.injective (h0.trans C.hT.1.symm))
  have h1_nz : C.ops.one ∈ nzQ := List.mem_filter.2 ⟨List.mem_finRange _,
    bne_iff_ne.2 fun h => (one_ne_zero : (1 : K_Q) ≠ 0) (by
      have h' := congrArg C.ρ h; simpa [C.hT.1, C.hT.2.1] using h')⟩
  let taFn (μ : Fin q) (v : Fin M.a₀ → Fin q) (i : Fin M.a₀) : Fin q :=
    if i.1 == 0 then C.ops.mul μ (v i) else v i
  let fA_ta (μ : Fin q) : Perm V :=
    if h0 : C.ρ μ = 0 then 1 else (c2SlDiagL ha0 (Units.mk0 (C.ρ μ) h0)).toEquiv
  have hTa_add : ∀ μ u v, fA_ta μ (u + v) = fA_ta μ u + fA_ta μ v := fun μ u v => by
    dsimp only [fA_ta]; split_ifs <;> simp [map_add]
  have hTa_smul : ∀ μ (c : K_Q) u, fA_ta μ (c • u) = c • fA_ta μ u := fun μ c u => by
    dsimp only [fA_ta]; split_ifs <;> simp [map_smul]
  have hTa_gam : ∀ μ ∈ nzQ, C.inGammaX (fA_ta μ) := fun μ hμ => by
    simp only [C2Ctx.inGammaX, hxt]
    dsimp only [fA_ta]; split_ifs with h0
    · exact (GammaL _ _).one_mem
    · exact GLV_le_GammaL _ _ ⟨c2SlDiagL ha0 (Units.mk0 (C.ρ μ) h0), rfl⟩
  have hTa_eq : ∀ μ ∈ nzQ, ∀ u i, C.ρ (taFn μ u i) = fA_ta μ (vecOf C.ρ u) i := fun μ hμ u i => by
    dsimp only [fA_ta]; rw [dif_neg (hnz_ne μ hμ)]
    dsimp only [taFn]
    by_cases hi : i.1 = 0 <;> simp [c2SlDiagL, hi, C.hT.2.2.2.2.1, vecOf]
  let aFrob (r : ℕ) (v : Fin M.a₀ → Fin q) (i : Fin M.a₀) : Fin q := C.ops.pow (v i) (M.p ^ r)
  have hFrob_add : ∀ r u v, c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) r (u + v) =
      c2SlFrobPerm r u + c2SlFrobPerm r v := fun r u v => funext fun i => by simp [c2SlFrobPerm, map_add]
  have hFrob_smul : ∀ r (c : K_Q) u, c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) r (c • u) =
      (sigmaP ^ r) c • c2SlFrobPerm r u := fun r c u => funext fun i => by simp [c2SlFrobPerm, map_mul]
  have hFrob_gam : ∀ r < M.dQ, C.inGammaX (c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) r) := by
    intro r _; simp only [C2Ctx.inGammaX, hxt]
    exact ⟨sigmaP ^ r, fun u v => hFrob_add r u v, fun c u => hFrob_smul r c u⟩
  have hFrob_eq : ∀ r < M.dQ, ∀ u i,
      C.ρ (aFrob r u i) = c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) r (vecOf C.ρ u) i := by
    intro r _ u i; simp [aFrob, c2SlFrobPerm, vecOf, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, sigmaP_pow_apply]
  have hcomb := c2Combine_spec C nzQ taFn fA_ta hTa_add hTa_smul hTa_gam hTa_eq
    aFrob c2SlFrobPerm hFrob_add hFrob_smul hFrob_gam hFrob_eq
  have hcos_eq : ∀ pglB, c2CosetsA0? C.eT M C.ops pglB ζ =
      (((List.range M.dQ).flatMap fun r =>
        (nzQ.map taFn).flatMap fun (ta : (Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) =>
          pglB.map fun lb => (r, ta, lb)).mapM
        fun (x : ℕ × ((Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) × (Fin M.b → Fin M.b → Fin q)) =>
          c2TensorPerm? C.eT M C.ops (fun v => aFrob x.1 (x.2.1 v)) x.2.2).map
        fun cs => (cs, C.ops.one, none) := fun pglB => by dsimp only [c2CosetsA0?]; rw [hxt]
  let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
  obtain ⟨cs0, hcs0⟩ := hcomb.1
  refine ⟨⟨cs0, C.ops.one, none, by rw [hcos_eq pglB]; exact congrArg (Option.map fun cs => (cs, C.ops.one, none)) hcs0⟩,
    fun cosetsA0 dOrth gSO? hc => ?_⟩
  rw [hcos_eq pglB] at hc
  cases hcomb_v : (((List.range M.dQ).flatMap fun r =>
      (nzQ.map taFn).flatMap fun (ta : (Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) =>
        pglB.map fun lb => (r, ta, lb)).mapM
      fun (x : ℕ × ((Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) × (Fin M.b → Fin M.b → Fin q)) =>
        c2TensorPerm? C.eT M C.ops (fun v => aFrob x.1 (x.2.1 v)) x.2.2) with
  | none => rw [hcomb_v] at hc; cases hc
  | some cs =>
    rw [hcomb_v] at hc; cases hc
    obtain ⟨hlen, hA0, hcov_sp, huniq_sp⟩ := hcomb.2 cosetsA0 hcomb_v
    obtain ⟨lb1, hlb1, hlb1_eq⟩ := c2PglB_exists_one C
    have h1_mem : (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 := by
      obtain ⟨c1, hc1_mem, Bmat, fB, hLB, hfB, htmul⟩ := hcov_sp 0 C.ops.one lb1 C.hdQ1 h1_nz hlb1
      have h1_eq : c1 = 1 := c2Coset_eq_of_tensor C (hA0 c1 hc1_mem) C.A₀.one_mem fun x u w hx => by
        rw [htmul x u w hx]
        have hfA1 : (c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) 0 * fA_ta C.ops.one) u = u := by
          have h0 : c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) 0 = 1 :=
            Equiv.ext fun v => funext fun i => by simp [c2SlFrobPerm]
          rw [h0, one_mul]; dsimp only [fA_ta]
          rw [dite_eq_right (fun h => absurd h (hnz_ne _ h1_nz))]
          ext i; by_cases hi : i.1 = 0 <;> simp [c2SlDiagL, hi, C.hT.2.1]
        have hfB1 : fB w = w := funext fun m' => by
          rw [hfB]
          have hBm : ∀ m, Bmat m' m = if m' = m then 1 else 0 := fun m =>
            (RingHom.injective (@algebraMap (GaloisField M.p M.f₀) K_Q _ _ C.alg))
              (by rw [← hLB m' m, hlb1_eq m' m])
          simp [hBm]
        rw [hfA1, hfB1, Perm.one_apply, ← hx, ← C.hφ]
      exact h1_eq ▸ hc1_mem
    have hpos : 0 < cosetsA0.length := List.length_pos_of_mem h1_mem
    have hlen_le : cosetsA0.length ≤ f.natDegree := by
      rw [hlen]
      exact c2Cosets_len_bound C ((List.length_filter_le _ _).trans (by rw [List.length_finRange]; omega))
    refine ⟨hpos, hlen_le, h1_mem, hA0, ?_, ?_⟩
    · intro g hg
      obtain ⟨r, _, lb, hlb, Bmat, fB, fA', hr, hfA'_add, hfA'_smul, _, hLB, hfB, htmul_g⟩ :=
        c2Coset_split_of_A0 C hg
      let f_lin : Perm V := (c2SlFrobPerm r)⁻¹ * fA'
      have hf_add : ∀ u v, f_lin (u + v) = f_lin u + f_lin v := fun u v => by
        apply (c2SlFrobPerm r).injective
        simp [f_lin, Perm.mul_apply, hfA'_add, hFrob_add]
      have hf_smul : ∀ (a : K_Q) u, f_lin (a • u) = a • f_lin u := fun a u => by
        apply (c2SlFrobPerm r).injective
        simp [f_lin, Perm.mul_apply, hfA'_smul, hFrob_smul]
      let L : V ≃ₗ[K_Q] V := { toEquiv := f_lin, map_add' := hf_add, map_smul' := hf_smul }
      have hdet0 : LinearMap.det L.toLinearMap ≠ 0 := by
        rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
      let μ := C.ρ.symm (LinearMap.det L.toLinearMap)
      have hμ_nz : μ ∈ nzQ := List.mem_filter.2 ⟨List.mem_finRange _,
        bne_iff_ne.2 fun h => hdet0 (by have h' := congrArg C.ρ h; rw [Equiv.apply_symm_apply, C.hT.1] at h'; exact h')⟩
      have hμ_eq : C.ρ μ = LinearMap.det L.toLinearMap := Equiv.apply_symm_apply _ _
      let dL := c2SlDiagL ha0 (Units.mk0 (C.ρ μ) (hnz_ne μ hμ_nz))
      have hfA_ta_eq : fA_ta μ = dL.toEquiv := by
        dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h (hnz_ne μ hμ_nz))
      let sAL : V ≃ₗ[K_Q] V := L.trans dL.symm
      have hsAL_det : LinearMap.det sAL.toLinearMap = 1 := by
        have hd : LinearMap.det dL.toLinearMap = C.ρ μ := c2SlDiagL_det ha0 _
        rw [LinearEquiv.coe_trans, LinearMap.det_comp, LinearEquiv.det_coe_symm]
        erw [hd, hμ_eq]; exact inv_mul_cancel₀ hdet0
      have hsA_X : sAL.toEquiv ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by
        rw [hSL]; exact (mem_SLV_iff_det sAL).2 hsAL_det
      obtain ⟨c0, hc0_mem, Bmat0, fB0, hLB0, hfB0, htmul_c⟩ := hcov_sp r μ lb hr hμ_nz hlb
      obtain ⟨s, hsS, hgc⟩ := c2Coset_cover_of_decomp C hg (hA0 c0 hc0_mem) hsA_X hLB hLB0 hfB hfB0 (by
        rw [hfA_ta_eq]; apply Equiv.ext; intro u
        change (c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) r) (dL (dL.symm (f_lin u))) = fA' u
        rw [dL.apply_symm_apply]; simp [f_lin]) htmul_g htmul_c
      exact ⟨c0, hc0_mem, s, hsS, hgc⟩
    · refine huniq_sp hnz_nd fun r₁ hr1 μ₁ hμ1 r₂ hr2 μ₂ hμ2 sA hsA_X heq => ?_
      obtain ⟨sAL, hsAL⟩ := c2XToS0Hom_linear C ⟨sA, hsA_X⟩
      change sAL.toEquiv = sA at hsAL
      have hsA_smul : ∀ (a : K_Q) u, sA (a • u) = a • sA u := by rw [← hsAL]; exact sAL.map_smul
      have hr_eq : r₁ = r₂ := c2Frob_eq_of_semilin C hr1 hr2
        (fun a u => by simp [Perm.mul_apply, hTa_smul, hFrob_smul])
        (fun a u => by simp [Perm.mul_apply, hsA_smul, hTa_smul, hFrob_smul])
        (by
          have hs0 : sA 0 = 0 := by rw [← hsAL]; simp
          have ht0 : fA_ta μ₂ 0 = 0 := c2_map_zero_of_add (hTa_add μ₂)
          have hf0 : c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) r₂ 0 = 0 := funext fun _ => by
            simp [c2SlFrobPerm]
          simp [Perm.mul_apply, hs0, ht0, hf0]) heq
      subst hr_eq
      have hta_eq : fA_ta μ₁ = fA_ta μ₂ * sA :=
        mul_left_cancel (a := c2SlFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) r₁) (by
          simpa [mul_assoc] using heq)
      have hμ1_eq : fA_ta μ₁ = (c2SlDiagL ha0 (Units.mk0 (C.ρ μ₁) (hnz_ne μ₁ hμ1))).toEquiv := by
        dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h (hnz_ne μ₁ hμ1))
      have hμ2_eq : fA_ta μ₂ = (c2SlDiagL ha0 (Units.mk0 (C.ρ μ₂) (hnz_ne μ₂ hμ2))).toEquiv := by
        dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h (hnz_ne μ₂ hμ2))
      have hs_det : LinearMap.det sAL.toLinearMap = 1 :=
        (mem_SLV_iff_det sAL).1 (by rw [← hSL]; change sAL.toEquiv ∈ _; rw [hsAL]; exact hsA_X)
      have hL_eq : (c2SlDiagL ha0 (Units.mk0 (C.ρ μ₁) (hnz_ne μ₁ hμ1))).toLinearMap =
          (c2SlDiagL ha0 (Units.mk0 (C.ρ μ₂) (hnz_ne μ₂ hμ2))).toLinearMap.comp sAL.toLinearMap :=
        LinearMap.ext fun u => by
          have h := congrArg (fun p : Perm V => p u) hta_eq
          rw [hμ1_eq, hμ2_eq] at h; simpa [← hsAL] using h
      have hdet := congrArg LinearMap.det hL_eq
      rw [c2SlDiagL_det, LinearMap.det_comp, c2SlDiagL_det, hs_det, mul_one] at hdet
      exact ⟨rfl, C.ρ.injective hdet⟩

/-! ### Case 2: `.sp` (`X = SpV`) -/

private lemma c2Sp_pair_eval {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hAlt : B.IsAlt) {ps : List (V × V)}
    (h1 : ∀ i : Fin ps.length, B ps[i.1].1 ps[i.1].2 = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j →
      B ps[i.1].1 ps[j.1].1 = 0 ∧ B ps[i.1].1 ps[j.1].2 = 0 ∧ B ps[i.1].2 ps[j.1].2 = 0)
    (c d : Fin ps.length → K) (j : Fin ps.length) :
    B (∑ i, (c i • ps[i.1].1 - d i • ps[i.1].2)) ps[j.1].2 = c j ∧
    B (∑ i, (c i • ps[i.1].1 - d i • ps[i.1].2)) ps[j.1].1 = d j := by
  have hskew : ∀ u v : V, B u v = -B v u := fun u v => by
    have h := hAlt (u + v); simp only [map_add, LinearMap.add_apply, hAlt u, hAlt v, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left (by linear_combination h)
  have h1p : ∀ u v : Fin ps.length, B (c u • ps[u.1].1 - d u • ps[u.1].2) ps[v.1].2 = if u = v then c v else 0 := fun u v => by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; rw [h1 u, hAlt, mul_one, mul_zero, sub_zero, if_pos rfl]
    · rw [(h0 u v huv).2.1, (h0 u v huv).2.2, mul_zero, mul_zero, sub_zero, if_neg huv]
  have h2p : ∀ u v : Fin ps.length, B (c u • ps[u.1].1 - d u • ps[u.1].2) ps[v.1].1 = if u = v then d v else 0 := fun u v => by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; rw [hAlt, hskew ps[u.1].2 ps[u.1].1, h1 u]; simp
    · rw [(h0 u v huv).1, hskew ps[u.1].2 ps[v.1].1, (h0 v u (Ne.symm huv)).2.1]; simp [huv]
  simp only [map_sum, LinearMap.sum_apply, h1p, h2p, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, and_self]

private lemma c2Sp_eval_pairs {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hAlt : B.IsAlt) {ps : List (V × V)}
    (h1 : ∀ i : Fin ps.length, B ps[i.1].1 ps[i.1].2 = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j →
      B ps[i.1].1 ps[j.1].1 = 0 ∧ B ps[i.1].1 ps[j.1].2 = 0 ∧ B ps[i.1].2 ps[j.1].2 = 0)
    (c d c' d' : Fin ps.length → K) :
    B (∑ i, (c i • ps[i.1].1 - d i • ps[i.1].2)) (∑ i, (c' i • ps[i.1].1 - d' i • ps[i.1].2)) =
      ∑ i, (c i * (-d' i) + d i * c' i) := by
  have hskew : ∀ u v : V, B u v = -B v u := fun u v => by
    have h := hAlt (u + v); simp only [map_add, LinearMap.add_apply, hAlt u, hAlt v, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left (by linear_combination h)
  conv_lhs => arg 1; rw [map_sum]
  rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single i]
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hAlt ps[i.1].1, hAlt ps[i.1].2, h1 i, hskew ps[i.1].2 ps[i.1].1]; ring
  · intro j _ hji; have hij := Ne.symm hji; have hp := h0 i j hij; have hp' := h0 j i hji
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hp.1, hp.2.1, hskew ps[i.1].2 ps[j.1].1, hp'.2.1, hp.2.2]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

private def c2SpSimilL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt)
    (ps : List (V × V)) (h1 : ∀ i : Fin ps.length, B ps[i.1].1 ps[i.1].2 = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j → B ps[i.1].1 ps[j.1].1 = 0 ∧ B ps[i.1].1 ps[j.1].2 = 0 ∧ B ps[i.1].2 ps[j.1].2 = 0)
    (hrecon : ∀ v, v = ∑ i : Fin ps.length, (B v ps[i.1].2 • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2))
    (μ : Kˣ) : V ≃ₗ[K] V where
  toFun v := ∑ i : Fin ps.length, (((μ : K) * B v ps[i.1].2) • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2)
  invFun v := ∑ i : Fin ps.length, ((((μ⁻¹ : Kˣ) : K) * B v ps[i.1].2) • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2)
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, mul_add, add_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; module
  map_smul' a x := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; module
  left_inv v := by
    dsimp only; have hp := c2Sp_pair_eval hAlt h1 h0 (fun i => (μ : K) * B v ps[i.1].2) (fun i => B v ps[i.1].1)
    conv_rhs => rw [hrecon v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hp i).1, (hp i).2, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv v := by
    dsimp only; have hp := c2Sp_pair_eval hAlt h1 h0 (fun i => ((μ⁻¹ : Kˣ) : K) * B v ps[i.1].2) (fun i => B v ps[i.1].1)
    conv_rhs => rw [hrecon v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hp i).1, (hp i).2, ← mul_assoc, Units.mul_inv, one_mul]

private lemma c2SpSimilL_B {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hAlt : B.IsAlt) (ps : List (V × V))
    (h1 : ∀ i : Fin ps.length, B ps[i.1].1 ps[i.1].2 = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j → B ps[i.1].1 ps[j.1].1 = 0 ∧ B ps[i.1].1 ps[j.1].2 = 0 ∧ B ps[i.1].2 ps[j.1].2 = 0)
    (hrecon : ∀ v, v = ∑ i : Fin ps.length, (B v ps[i.1].2 • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2)) (μ : Kˣ) (u v : V) :
    B (c2SpSimilL B hAlt ps h1 h0 hrecon μ u) (c2SpSimilL B hAlt ps h1 h0 hrecon μ v) = (μ : K) * B u v := by
  change B (∑ i : Fin ps.length, (((μ : K) * B u ps[i.1].2) • ps[i.1].1 - B u ps[i.1].1 • ps[i.1].2)) (∑ i : Fin ps.length, (((μ : K) * B v ps[i.1].2) • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2)) = (μ : K) * B u v
  rw [c2Sp_eval_pairs hAlt h1 h0]
  conv_rhs => rw [hrecon u, hrecon v, c2Sp_eval_pairs hAlt h1 h0]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring

private def c2SpFrobPerm {p dQ a₀ : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) (hAlt : B.IsAlt)
    (ps : List ((Fin a₀ → GaloisField p dQ) × (Fin a₀ → GaloisField p dQ))) (h1 : ∀ i : Fin ps.length, B ps[i.1].1 ps[i.1].2 = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j → B ps[i.1].1 ps[j.1].1 = 0 ∧ B ps[i.1].1 ps[j.1].2 = 0 ∧ B ps[i.1].2 ps[j.1].2 = 0)
    (hrecon : ∀ v, v = ∑ i : Fin ps.length, (B v ps[i.1].2 • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2)) (r : ℕ) :
    Perm (Fin a₀ → GaloisField p dQ) where
  toFun v := ∑ i : Fin ps.length, ((sigmaP ^ r) (B v ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r) (B v ps[i.1].1) • ps[i.1].2)
  invFun v := ∑ i : Fin ps.length, ((sigmaP ^ r).symm (B v ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r).symm (B v ps[i.1].1) • ps[i.1].2)
  left_inv v := by
    have hp := c2Sp_pair_eval hAlt h1 h0 (fun i => (sigmaP ^ r) (B v ps[i.1].2)) (fun i => (sigmaP ^ r) (B v ps[i.1].1))
    conv_rhs => rw [hrecon v]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [(hp i).1, (hp i).2, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv v := by
    have hp := c2Sp_pair_eval hAlt h1 h0 (fun i => (sigmaP ^ r).symm (B v ps[i.1].2)) (fun i => (sigmaP ^ r).symm (B v ps[i.1].1))
    conv_rhs => rw [hrecon v]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [(hp i).1, (hp i).2, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

private lemma c2SpFrobPerm_B {p dQ a₀ : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) (hAlt : B.IsAlt)
    (ps : List ((Fin a₀ → GaloisField p dQ) × (Fin a₀ → GaloisField p dQ))) (h1 : ∀ i : Fin ps.length, B ps[i.1].1 ps[i.1].2 = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j → B ps[i.1].1 ps[j.1].1 = 0 ∧ B ps[i.1].1 ps[j.1].2 = 0 ∧ B ps[i.1].2 ps[j.1].2 = 0)
    (hrecon : ∀ v, v = ∑ i : Fin ps.length, (B v ps[i.1].2 • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2)) (r : ℕ) (u v : Fin a₀ → GaloisField p dQ) :
    B (c2SpFrobPerm B hAlt ps h1 h0 hrecon r u) (c2SpFrobPerm B hAlt ps h1 h0 hrecon r v) = (sigmaP ^ r) (B u v) := by
  change B (∑ i : Fin ps.length, ((sigmaP ^ r) (B u ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r) (B u ps[i.1].1) • ps[i.1].2)) (∑ i : Fin ps.length, ((sigmaP ^ r) (B v ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r) (B v ps[i.1].1) • ps[i.1].2)) = _
  rw [c2Sp_eval_pairs hAlt h1 h0]; conv_rhs => rw [hrecon u, hrecon v, c2Sp_eval_pairs hAlt h1 h0, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; simp only [map_add, map_mul, map_neg]

private lemma c2SpFrobPerm_add {p dQ a₀ : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) (hAlt : B.IsAlt)
    (ps : List ((Fin a₀ → GaloisField p dQ) × (Fin a₀ → GaloisField p dQ))) (h1 : ∀ i : Fin ps.length, B ps[i.1].1 ps[i.1].2 = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j → B ps[i.1].1 ps[j.1].1 = 0 ∧ B ps[i.1].1 ps[j.1].2 = 0 ∧ B ps[i.1].2 ps[j.1].2 = 0)
    (hrecon : ∀ v, v = ∑ i : Fin ps.length, (B v ps[i.1].2 • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2)) (r : ℕ) (u v : Fin a₀ → GaloisField p dQ) :
    c2SpFrobPerm B hAlt ps h1 h0 hrecon r (u + v) = c2SpFrobPerm B hAlt ps h1 h0 hrecon r u + c2SpFrobPerm B hAlt ps h1 h0 hrecon r v := by
  change (∑ i : Fin ps.length, ((sigmaP ^ r) (B (u + v) ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r) (B (u + v) ps[i.1].1) • ps[i.1].2)) =
    (∑ i : Fin ps.length, ((sigmaP ^ r) (B u ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r) (B u ps[i.1].1) • ps[i.1].2)) +
    (∑ i : Fin ps.length, ((sigmaP ^ r) (B v ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r) (B v ps[i.1].1) • ps[i.1].2))
  simp only [map_add, LinearMap.add_apply, add_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; module

private lemma c2SpFrobPerm_smul {p dQ a₀ : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ)) (hAlt : B.IsAlt)
    (ps : List ((Fin a₀ → GaloisField p dQ) × (Fin a₀ → GaloisField p dQ))) (h1 : ∀ i : Fin ps.length, B ps[i.1].1 ps[i.1].2 = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j → B ps[i.1].1 ps[j.1].1 = 0 ∧ B ps[i.1].1 ps[j.1].2 = 0 ∧ B ps[i.1].2 ps[j.1].2 = 0)
    (hrecon : ∀ v, v = ∑ i : Fin ps.length, (B v ps[i.1].2 • ps[i.1].1 - B v ps[i.1].1 • ps[i.1].2)) (r : ℕ) (c : GaloisField p dQ) (u : Fin a₀ → GaloisField p dQ) :
    c2SpFrobPerm B hAlt ps h1 h0 hrecon r (c • u) = (sigmaP ^ r) c • c2SpFrobPerm B hAlt ps h1 h0 hrecon r u := by
  change (∑ i : Fin ps.length, ((sigmaP ^ r) (B (c • u) ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r) (B (c • u) ps[i.1].1) • ps[i.1].2)) =
    (sigmaP ^ r) c • ∑ i : Fin ps.length, ((sigmaP ^ r) (B u ps[i.1].2) • ps[i.1].1 - (sigmaP ^ r) (B u ps[i.1].1) • ps[i.1].2)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; module

private lemma c2_sum_append {α V : Type*} [AddCommMonoid V] (l : List α) (e : α) (f : α → V) :
    (∑ j : Fin (l ++ [e]).length, f ((l ++ [e])[j.1])) = (∑ j : Fin l.length, f l[j.1]) + f e := by
  have hl : (l ++ [e]).length = l.length + 1 := by simp
  have h : (∑ j : Fin (l ++ [e]).length, f ((l ++ [e])[j.1])) = ∑ i : Fin (l.length + 1), f ((l ++ [e])[i.1]'(by omega)) :=
    (finCongr hl).sum_comp (fun i : Fin (l.length + 1) => f ((l ++ [e])[i.1]'(by omega)))
  rw [h, Fin.sum_univ_castSucc]; refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
  · simp [List.getElem_append_left]
  · simp [Fin.val_last]

private lemma c2Sp_ta_fold_eq {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (B : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (bMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (hB_ff : ∀ u v, C.ρ (ffMatBilin C.ops bMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v))
    (μ : Fin (M.p ^ M.dQ)) (l : List ((Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ))))
    (u init : Fin M.a₀ → Fin (M.p ^ M.dQ)) :
    vecOf C.ρ (l.foldl (fun acc p =>
      vAdd C.ops acc (vAdd C.ops (vScale C.ops (C.ops.mul μ (ffMatBilin C.ops bMatQ u p.2)) p.1)
        (vScale C.ops (ffNeg C.ops (ffMatBilin C.ops bMatQ u p.1)) p.2))) init) =
      vecOf C.ρ init + ∑ j : Fin l.length,
        ((C.ρ μ * B (vecOf C.ρ u) (vecOf C.ρ l[j.1].2)) • vecOf C.ρ l[j.1].1 -
         B (vecOf C.ρ u) (vecOf C.ρ l[j.1].1) • vecOf C.ρ l[j.1].2) := by
  have hadd : ∀ x y : Fin M.a₀ → Fin (M.p ^ M.dQ),
      vecOf C.ρ (vAdd C.ops x y) = vecOf C.ρ x + vecOf C.ρ y := fun x y =>
    funext fun k => by simp [vAdd, vecOf, C.hT.2.2.1]
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l ef ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hadd, ih]
    ext k; simp only [vAdd, vScale, C.hT.2.2.1, C.hT.2.2.2.2.1, ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1,
      hB_ff, vecOf, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hs := congrFun (c2_sum_append l ef fun p =>
      (C.ρ μ * B (vecOf C.ρ u) (vecOf C.ρ p.2)) • vecOf C.ρ p.1 - B (vecOf C.ρ u) (vecOf C.ρ p.1) • vecOf C.ρ p.2) k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecOf] at hs; rw [hs]; ring

private lemma c2Sp_frob_fold_eq {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (B : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (bMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (hB_ff : ∀ u v, C.ρ (ffMatBilin C.ops bMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v))
    (r : ℕ) (l : List ((Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ))))
    (u init : Fin M.a₀ → Fin (M.p ^ M.dQ)) :
    vecOf C.ρ (l.foldl (fun acc p =>
      vAdd C.ops acc (vAdd C.ops (vScale C.ops (C.ops.pow (ffMatBilin C.ops bMatQ u p.2) (M.p ^ r)) p.1)
        (vScale C.ops (C.ops.pow (ffNeg C.ops (ffMatBilin C.ops bMatQ u p.1)) (M.p ^ r)) p.2))) init) =
      vecOf C.ρ init + ∑ j : Fin l.length,
        ((sigmaP ^ r) (B (vecOf C.ρ u) (vecOf C.ρ l[j.1].2)) • vecOf C.ρ l[j.1].1 -
         (sigmaP ^ r) (B (vecOf C.ρ u) (vecOf C.ρ l[j.1].1)) • vecOf C.ρ l[j.1].2) := by
  have hadd : ∀ x y : Fin M.a₀ → Fin (M.p ^ M.dQ),
      vecOf C.ρ (vAdd C.ops x y) = vecOf C.ρ x + vecOf C.ρ y := fun x y =>
    funext fun k => by simp [vAdd, vecOf, C.hT.2.2.1]
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l ef ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hadd, ih]
    ext k; simp only [vAdd, vScale, C.hT.2.2.1, C.hT.2.2.2.2.1, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1,
      ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1, hB_ff, vecOf, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hs := congrFun (c2_sum_append l ef fun p =>
      (sigmaP ^ r) (B (vecOf C.ρ u) (vecOf C.ρ p.2)) • vecOf C.ρ p.1 - (sigmaP ^ r) (B (vecOf C.ρ u) (vecOf C.ρ p.1)) • vecOf C.ρ p.2) k
    simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecOf] at hs
    have hp1 : B (vecOf C.ρ u) (vecOf C.ρ ef.2) ^ M.p ^ r = (sigmaP ^ r) (B (vecOf C.ρ u) (vecOf C.ρ ef.2)) := (sigmaP_pow_apply r _).symm
    have hp2 : (-B (vecOf C.ρ u) (vecOf C.ρ ef.1)) ^ M.p ^ r = -(sigmaP ^ r) (B (vecOf C.ρ u) (vecOf C.ρ ef.1)) := by rw [← sigmaP_pow_apply r, map_neg]
    rw [hs, hp1, hp2]; ring

set_option maxHeartbeats 600000 in
lemma c2CosetsA0?_sp {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hxt : M.polar.xType = .sp) (ζ : Fin (M.p ^ M.dQ)) :
    let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
    (∃ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?)) ∧
    (∀ cosetsA0 dOrth gSO?, c2CosetsA0? C.eT M C.ops pglB ζ = some (cosetsA0, dOrth, gSO?) →
      0 < cosetsA0.length ∧ cosetsA0.length ≤ f.natDegree ∧
      (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 ∧
      (∀ c ∈ cosetsA0, c ∈ C.A₀) ∧
      (∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s) ∧
      ∀ (i j : Fin cosetsA0.length) s, s ∈ C.S₀ →
        cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let V := Fin M.a₀ → K_Q
  let q := M.p ^ M.dQ; let nzQ := (List.finRange q).filter fun c => c != C.ops.zero
  have hnz_nd : nzQ.Nodup := (List.nodup_finRange q).filter _
  have hnz_ne : ∀ μ ∈ nzQ, C.ρ μ ≠ 0 := fun μ hμ h0 => bne_iff_ne.1 (List.mem_filter.1 hμ).2 (C.ρ.injective (h0.trans C.hT.1.symm))
  have h1_nz : C.ops.one ∈ nzQ := List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 fun h =>
    (one_ne_zero : (1 : K_Q) ≠ 0) (by have h' := congrArg C.ρ h; simpa [C.hT.1, C.hT.2.1] using h')⟩
  have hpol := C.hXpol; rw [hxt] at hpol; dsimp only at hpol
  rcases hpol with ⟨Bmat, hB_some, B, hAlt, hNd, hBeq, hSp, _⟩
  let eZ := zvecEquivFin M.p M.dQ M.hp; let bMatQ : Fin M.a₀ → Fin M.a₀ → Fin q := fun i j => eZ (Bmat i j)
  obtain ⟨⟨ps, hps_some⟩, hps_spec⟩ := c2SpSympBasis?_spec C B hAlt hNd hBeq
  obtain ⟨_, hps_len, hps1, hps0, hrecon⟩ := hps_spec ps hps_some
  let psV : List (V × V) := ps.map fun (e, f) => (vecOf C.ρ e, vecOf C.ρ f)
  have hps1' : ∀ i : Fin psV.length, B psV[i.1].1 psV[i.1].2 = 1 := fun i => by simpa [psV] using hps1 ⟨i.1, by simpa [psV] using i.2⟩
  have hps0' : ∀ i j : Fin psV.length, i ≠ j → B psV[i.1].1 psV[j.1].1 = 0 ∧ B psV[i.1].1 psV[j.1].2 = 0 ∧ B psV[i.1].2 psV[j.1].2 = 0 := fun i j hij => by
    simpa [psV] using hps0 ⟨i.1, by simpa [psV] using i.2⟩ ⟨j.1, by simpa [psV] using j.2⟩ (fun h => hij (Fin.ext (congrArg (Fin.val : Fin ps.length → ℕ) h)))
  have hsum_eq : ∀ (g : V × V → V), (∑ j : Fin ps.length, g (vecOf C.ρ ps[j.1].1, vecOf C.ρ ps[j.1].2)) = ∑ j : Fin psV.length, g psV[j.1] := fun g => by
    have h := (finCongr (by simp [psV] : ps.length = psV.length)).sum_comp (fun j : Fin psV.length => g psV[j.1]); simpa [psV] using h
  have hrecon' : ∀ v : V, v = ∑ i : Fin psV.length, (B v psV[i.1].2 • psV[i.1].1 - B v psV[i.1].1 • psV[i.1].2) := fun v => by
    conv_lhs => rw [hrecon v]; exact hsum_eq fun p => B v p.2 • p.1 - B v p.1 • p.2
  have hB_ff : ∀ u v, C.ρ (ffMatBilin C.ops bMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    have hfm := foldl_mat_sum C.ρ C.hT.1 C.hT.2.2.1 (fun _ _ => true)
      fun i j => C.ops.mul (u i) (C.ops.mul (bMatQ i j) (v j))
    dsimp only [ffMatBilin]; simp only [C.hT.2.2.2.2.1, ite_true] at hfm
    rw [hfm, hBeq]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hce : C.ρ (eZ (Bmat i j)) = C.eF (Bmat i j) := by simp [C2Ctx.ρ, eZ]
    simp [bMatQ, hce, vecOf]; ring
  let taFn := c2SpSimil C.ops bMatQ ps
  let fA_ta (μ : Fin q) : Perm V :=
    if h0 : C.ρ μ = 0 then 1 else (c2SpSimilL B hAlt psV hps1' hps0' hrecon' (Units.mk0 (C.ρ μ) h0)).toEquiv
  have hSim_B := c2SpSimilL_B B hAlt psV hps1' hps0' hrecon'
  have hTa_add : ∀ μ u v, fA_ta μ (u + v) = fA_ta μ u + fA_ta μ v := fun μ u v => by dsimp only [fA_ta]; split_ifs <;> simp [map_add]
  have hTa_smul : ∀ μ (c : K_Q) u, fA_ta μ (c • u) = c • fA_ta μ u := fun μ c u => by dsimp only [fA_ta]; split_ifs <;> simp [map_smul]
  have hTa_gam : ∀ μ ∈ nzQ, C.inGammaX (fA_ta μ) := fun μ hμ => by
    simp only [C2Ctx.inGammaX, hxt]; refine ⟨Bmat, hB_some, B, hAlt, hNd, hBeq, ?_⟩
    dsimp only [fA_ta]; split_ifs with h0
    · exact (GammaSp K_Q V B).one_mem
    · exact ⟨RingEquiv.refl K_Q, C.ρ μ, h0, fun x y => by simp [map_add],
        fun a x => by rw [RingEquiv.refl_apply]; exact (c2SpSimilL B hAlt psV hps1' hps0' hrecon' (Units.mk0 (C.ρ μ) h0)).map_smul a x,
        fun x y => by rw [RingEquiv.refl_apply]; exact hSim_B (Units.mk0 (C.ρ μ) h0) x y⟩
  have hTa_eq : ∀ μ ∈ nzQ, ∀ u i, C.ρ (taFn μ u i) = fA_ta μ (vecOf C.ρ u) i := fun μ hμ u i => by
    have hfold := c2Sp_ta_fold_eq C B bMatQ hB_ff μ ps u (vZero C.ops M.a₀)
    have hsum := congrFun hfold i
    have hz : vecOf C.ρ (vZero C.ops M.a₀) = 0 := funext fun _ => by simp [vZero, vecOf, C.hT.1]
    rw [hz, zero_add] at hsum
    have hfa : fA_ta μ (vecOf C.ρ u) = ∑ j : Fin psV.length,
        (((C.ρ μ * B (vecOf C.ρ u) psV[j.1].2) • psV[j.1].1) - B (vecOf C.ρ u) psV[j.1].1 • psV[j.1].2) := by
      dsimp only [fA_ta]; rw [dite_eq_right (fun h => absurd h (hnz_ne μ hμ))]; rfl
    rw [hfa]; change vecOf C.ρ (c2SpSimil C.ops bMatQ ps μ u) i = _
    dsimp only [c2SpSimil]; rw [hsum]
    exact congrFun (hsum_eq fun p => (C.ρ μ * B (vecOf C.ρ u) p.2) • p.1 - B (vecOf C.ρ u) p.1 • p.2) i
  let aFrob (r : ℕ) := c2SpFrobPerm (p := M.p) (dQ := M.dQ) (a₀ := M.a₀) B hAlt psV hps1' hps0' hrecon' r
  let aFrobQ (r : ℕ) := c2SpFrobPow C.ops bMatQ ps (M.p ^ r)
  have hFrob_B : ∀ r u v, B (aFrob r u) (aFrob r v) = (sigmaP ^ r) (B u v) :=
    c2SpFrobPerm_B B hAlt psV hps1' hps0' hrecon'
  have hFrob_add : ∀ r u v, aFrob r (u + v) = aFrob r u + aFrob r v :=
    c2SpFrobPerm_add B hAlt psV hps1' hps0' hrecon'
  have hFrob_smul : ∀ r (c : K_Q) u, aFrob r (c • u) = (sigmaP ^ r) c • aFrob r u :=
    c2SpFrobPerm_smul B hAlt psV hps1' hps0' hrecon'
  have hFrob_gam : ∀ r < M.dQ, C.inGammaX (aFrob r) := fun r _ => by
    simp only [C2Ctx.inGammaX, hxt]
    exact ⟨Bmat, hB_some, B, hAlt, hNd, hBeq, sigmaP ^ r, 1, one_ne_zero, hFrob_add r, hFrob_smul r,
      fun x y => by simpa using hFrob_B r x y⟩
  have hFrob_eq : ∀ r < M.dQ, ∀ u i, C.ρ (aFrobQ r u i) = aFrob r (vecOf C.ρ u) i := fun r _ u i => by
    have hfold := c2Sp_frob_fold_eq C B bMatQ hB_ff r ps u (vZero C.ops M.a₀)
    have hsum := congrFun hfold i
    have hz : vecOf C.ρ (vZero C.ops M.a₀) = 0 := funext fun _ => by simp [vZero, vecOf, C.hT.1]
    rw [hz, zero_add] at hsum; change vecOf C.ρ (c2SpFrobPow C.ops bMatQ ps (M.p ^ r) u) i = _
    dsimp only [c2SpFrobPow]; rw [hsum]
    dsimp only [aFrob, c2SpFrobPerm, Equiv.coe_fn_mk]
    exact congrFun (hsum_eq fun p => (sigmaP ^ r) (B (vecOf C.ρ u) p.2) • p.1 - (sigmaP ^ r) (B (vecOf C.ρ u) p.1) • p.2) i
  have hcomb := c2Combine_spec C nzQ taFn fA_ta hTa_add hTa_smul hTa_gam hTa_eq
    aFrobQ aFrob hFrob_add hFrob_smul hFrob_gam hFrob_eq
  have hcos_eq : ∀ pglB, c2CosetsA0? C.eT M C.ops pglB ζ = (((List.range M.dQ).flatMap fun r => (nzQ.map taFn).flatMap fun (ta : (Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) => pglB.map fun lb => (r, ta, lb)).mapM fun (x : ℕ × ((Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) × (Fin M.b → Fin M.b → Fin q)) => c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2).map fun cs => (cs, C.ops.one, none) := fun pglB => by
    dsimp only [c2CosetsA0?]; rw [hxt]; dsimp only; rw [hB_some, Option.bind_some, hps_some, Option.bind_some]
  let pglB := c2BuildPGLB M.p M.dQ M.b M.hp M.fqData C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops)
  obtain ⟨cs0, hcs0⟩ := hcomb.1
  refine ⟨⟨cs0, C.ops.one, none, by rw [hcos_eq pglB]; exact congrArg (Option.map fun cs => (cs, C.ops.one, none)) hcs0⟩,
    fun cosetsA0 dOrth gSO? hc => ?_⟩
  rw [hcos_eq pglB] at hc
  cases hcomb_v : (((List.range M.dQ).flatMap fun r =>
      (nzQ.map taFn).flatMap fun (ta : (Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) =>
        pglB.map fun lb => (r, ta, lb)).mapM
      fun (x : ℕ × ((Fin M.a₀ → Fin q) → Fin M.a₀ → Fin q) × (Fin M.b → Fin M.b → Fin q)) =>
        c2TensorPerm? C.eT M C.ops (fun v => aFrobQ x.1 (x.2.1 v)) x.2.2) with
  | none => rw [hcomb_v] at hc; cases hc
  | some cs =>
    rw [hcomb_v] at hc; cases hc
    obtain ⟨hlen, hA0, hcov_sp, huniq_sp⟩ := hcomb.2 cosetsA0 hcomb_v
    obtain ⟨lb1, hlb1, hlb1_eq⟩ := c2PglB_exists_one C
    have h1_mem : (1 : Perm (Fin f.natDegree)) ∈ cosetsA0 := by
      obtain ⟨c1, hc1_mem, Bmat0, fB0, hLB0, hfB0, htmul⟩ := hcov_sp 0 C.ops.one lb1 C.hdQ1 h1_nz hlb1
      have h1_eq : c1 = 1 := c2Coset_eq_of_tensor C (hA0 c1 hc1_mem) C.A₀.one_mem fun x u w hx => by
        rw [htmul x u w hx]
        have hfA1 : (aFrob 0 * fA_ta C.ops.one) u = u := by
          have h0 : aFrob 0 = 1 := Equiv.ext fun v => by
            dsimp only [aFrob, c2SpFrobPerm, Equiv.coe_fn_mk]
            simp only [pow_zero]; exact (hrecon' v).symm
          rw [h0, one_mul]; dsimp only [fA_ta]
          rw [dite_eq_right (fun h => absurd h (hnz_ne _ h1_nz))]
          change c2SpSimilL B hAlt psV hps1' hps0' hrecon' (Units.mk0 (C.ρ C.ops.one) _) u = u
          dsimp only [c2SpSimilL, LinearEquiv.coe_mk]
          change ∑ i : Fin psV.length, ((C.ρ C.ops.one * B u psV[i.1].2) • psV[i.1].1 - B u psV[i.1].1 • psV[i.1].2) = u
          simp only [C.hT.2.1, one_mul]; exact (hrecon' u).symm
        have hfB1 : fB0 w = w := funext fun m' => by
          rw [hfB0]
          have hBm : ∀ m, Bmat0 m' m = if m' = m then 1 else 0 := fun m =>
            (RingHom.injective (@algebraMap (GaloisField M.p M.f₀) K_Q _ _ C.alg)) (by
              rw [← hLB0 m' m, hlb1_eq m' m])
          simp [hBm]
        rw [hfA1, hfB1, Perm.one_apply, ← hx, ← C.hφ]
      exact h1_eq ▸ hc1_mem
    have hpos : 0 < cosetsA0.length := List.length_pos_of_mem h1_mem
    have hlen_le : cosetsA0.length ≤ f.natDegree := by
      rw [hlen]
      exact c2Cosets_len_bound C ((List.length_filter_le _ _).trans (by rw [List.length_finRange]; omega))
    refine ⟨hpos, hlen_le, h1_mem, hA0, ?_, ?_⟩
    · intro g hg
      obtain ⟨r, _, lb, hlb, BmatB, fB, fA', hr, hfA'_add, hfA'_smul, hfA'_gam, hLB, hfB, htmul_g⟩ :=
        c2Coset_split_of_A0 C hg
      simp only [C2Ctx.inGammaX, hxt] at hfA'_gam
      rcases hfA'_gam with ⟨Bmat', hB', B', _, _, hBeq', σg, cg, hcg0, _, hsg_smul, hBg⟩
      obtain rfl : Bmat' = Bmat := Option.some.inj (hB'.symm.trans hB_some)
      have hB_eq : B' = B := LinearMap.BilinForm.ext fun u v => (hBeq' u v).trans (hBeq u v).symm
      rw [hB_eq] at hBg
      have hσg_eq : σg = sigmaP ^ r := by
        have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
        let e₀ : V := Pi.single ⟨0, ha0⟩ 1
        have he0 : e₀ ≠ 0 := fun h => (one_ne_zero : (1 : GaloisField M.p M.dQ) ≠ 0) (by
          have h0 := congrFun h ⟨0, ha0⟩; simp only [e₀, Pi.single_eq_same, Pi.zero_apply] at h0; exact h0)
        have hfe : fA' e₀ ≠ 0 := fun h => he0 (fA'.injective (h.trans (c2_map_zero_of_add hfA'_add).symm))
        refine RingEquiv.ext fun c => ?_
        have h1 := hfA'_smul c e₀; rw [hsg_smul c e₀] at h1
        have h3 : (σg c - (sigmaP ^ r) c) • fA' e₀ = 0 := by rw [sub_smul, sub_eq_zero, h1]
        exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hfe)
      subst hσg_eq
      let f_lin : Perm V := (aFrob r)⁻¹ * fA'
      have hf_add : ∀ u v, f_lin (u + v) = f_lin u + f_lin v := fun u v => by
        apply (aFrob r).injective; simp [f_lin, Perm.mul_apply, hfA'_add, hFrob_add]
      have hf_smul : ∀ (a : K_Q) u, f_lin (a • u) = a • f_lin u := fun a u => by
        apply (aFrob r).injective; simp [f_lin, Perm.mul_apply, hfA'_smul, hFrob_smul]
      let L : V ≃ₗ[K_Q] V := { toEquiv := f_lin, map_add' := hf_add, map_smul' := hf_smul }
      let cg' : K_Q := (sigmaP ^ r).symm cg
      have hcg'0 : cg' ≠ 0 := by simpa [cg'] using hcg0
      have hBL : ∀ u v, B (L u) (L v) = cg' * B u v := fun u v => by
        have h1 : (sigmaP ^ r) (B (L u) (L v)) = cg * (sigmaP ^ r) (B u v) := by
          rw [← hFrob_B r]; change B (aFrob r ((aFrob r)⁻¹ (fA' u))) (aFrob r ((aFrob r)⁻¹ (fA' v))) = _
          simp [hBg]
        have h2 := congrArg (sigmaP ^ r).symm h1
        rw [RingEquiv.symm_apply_apply, map_mul, RingEquiv.symm_apply_apply] at h2; exact h2
      let μ := C.ρ.symm cg'
      have hμ_nz : μ ∈ nzQ := List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 fun h => hcg'0 (by have h' := congrArg C.ρ h; rw [Equiv.apply_symm_apply, C.hT.1] at h'; exact h')⟩
      have hμ_eq : C.ρ μ = cg' := Equiv.apply_symm_apply _ _
      let simL := c2SpSimilL B hAlt psV hps1' hps0' hrecon' (Units.mk0 (C.ρ μ) (hnz_ne μ hμ_nz))
      have hfA_ta_eq : fA_ta μ = simL.toEquiv := by dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h (hnz_ne μ hμ_nz))
      let sAL : V ≃ₗ[K_Q] V := L.trans simL.symm
      have hsAL_B : ∀ u v, B (sAL u) (sAL v) = B u v := fun u v => by
        have h1 := hSim_B (Units.mk0 (C.ρ μ) (hnz_ne μ hμ_nz)) (sAL u) (sAL v)
        have hs1 : simL (sAL u) = L u := simL.apply_symm_apply _
        have hs2 : simL (sAL v) = L v := simL.apply_symm_apply _
        rw [hs1, hs2, hBL, Units.val_mk0, hμ_eq] at h1; exact mul_left_cancel₀ hcg'0 h1.symm
      have hsA_X : sAL.toEquiv ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := by
        rw [hSp]; exact ⟨sAL, hsAL_B, rfl⟩
      obtain ⟨c0, hc0_mem, Bmat0, fB0, hLB0, hfB0, htmul_c⟩ := hcov_sp r μ lb hr hμ_nz hlb
      obtain ⟨s, hsS, hgc⟩ := c2Coset_cover_of_decomp C hg (hA0 c0 hc0_mem) hsA_X hLB hLB0 hfB hfB0 (by
        rw [hfA_ta_eq]; ext u; simp [Perm.mul_apply, LinearEquiv.coe_toEquiv, sAL, L, f_lin]) htmul_g htmul_c
      exact ⟨c0, hc0_mem, s, hsS, hgc⟩
    · refine huniq_sp hnz_nd fun r₁ hr1 μ₁ hμ1 r₂ hr2 μ₂ hμ2 sA hsA_X heq => ?_
      obtain ⟨sAL, hsAL⟩ := c2XToS0Hom_linear C ⟨sA, hsA_X⟩
      change sAL.toEquiv = sA at hsAL
      have hsA_smul : ∀ (a : K_Q) u, sA (a • u) = a • sA u := by rw [← hsAL]; exact sAL.map_smul
      have hr_eq : r₁ = r₂ := c2Frob_eq_of_semilin C hr1 hr2 (fun a u => by simp [Perm.mul_apply, hTa_smul, hFrob_smul])
        (fun a u => by simp [Perm.mul_apply, hsA_smul, hTa_smul, hFrob_smul]) (by
          have hs0 : sA 0 = 0 := by rw [← hsAL]; simp
          simp [Perm.mul_apply, hs0, c2_map_zero_of_add (hTa_add μ₂), c2_map_zero_of_add (hFrob_add r₂)]) heq
      subst hr_eq
      have hta_eq : fA_ta μ₁ = fA_ta μ₂ * sA := mul_left_cancel (a := aFrob r₁) (by simpa [mul_assoc] using heq)
      have hsA_Sp : ∀ u v, B (sA u) (sA v) = B u v := by
        have h := hsA_X; rw [hSp] at h; rcases h with ⟨L, hLB, hLe⟩; intro u v; rw [← hLe]; exact hLB u v
      have hμ1_eq : fA_ta μ₁ = (c2SpSimilL B hAlt psV hps1' hps0' hrecon' (Units.mk0 (C.ρ μ₁) (hnz_ne μ₁ hμ1))).toEquiv := by
        dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h (hnz_ne μ₁ hμ1))
      have hμ2_eq : fA_ta μ₂ = (c2SpSimilL B hAlt psV hps1' hps0' hrecon' (Units.mk0 (C.ρ μ₂) (hnz_ne μ₂ hμ2))).toEquiv := by
        dsimp only [fA_ta]; exact dite_eq_right (fun h => absurd h (hnz_ne μ₂ hμ2))
      have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, ∃ v₀ : V, B u₀ v₀ ≠ 0 := by
        let e₀ : V := Pi.single ⟨0, ha0⟩ 1
        have he0 : e₀ ≠ 0 := fun h => (one_ne_zero : (1 : K_Q) ≠ 0) (by
          have h0 := congrFun h ⟨0, ha0⟩; simp only [e₀, Pi.single_eq_same] at h0; exact h0)
        by_contra h; push Not at h; exact he0 (hNd.1 e₀ fun z => h e₀ z)
      rcases hu₀ with ⟨v₀, huv0⟩
      have h1 : B (fA_ta μ₁ u₀) (fA_ta μ₁ v₀) = C.ρ μ₁ * B u₀ v₀ := by rw [hμ1_eq]; exact hSim_B _ u₀ v₀
      have h2 : B (fA_ta μ₁ u₀) (fA_ta μ₁ v₀) = C.ρ μ₂ * B u₀ v₀ := by
        simp only [hta_eq, Perm.mul_apply, hμ2_eq, LinearEquiv.coe_toEquiv]; rw [hSim_B, hsA_Sp]; rfl
      exact ⟨rfl, C.ρ.injective (mul_right_cancel₀ huv0 (h1.symm.trans h2))⟩

end CosetsBase

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
