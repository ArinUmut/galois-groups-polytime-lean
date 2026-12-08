import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvLeaf

/-!
# Recursive Engine and Subcase Bridges for `NormalSubgroupInv` (`SubgroupInvRecBase`)

Provides the computable recursion and subcase lemmas for `Full_B_Algorithm.md` Theorem 3.1:
1. `cost_combineSLPsAddP`: polynomial cost bound for `combineSLPsAddP`.
2. `invAllMP`: computable short-circuiting universal quantifier over lists with spec and cost.
3. `isPtsBlockSystem_singleton` and `isPtsBlockSystem_lift`: block-system lifting from
   `Fin pts.length` to `pts : List (Fin n)`, including `block_system_of_transitive` block sizes.
4. `derivedSeries_eq_bot_of_surj_derived1_normal`, `case3_solvable_of_orbits`, and
   `subcase4a_solvable`: unified solvability certification for Case 3 and Subcase 4a.
5. `subcase4bMemW'P` and `subcase4b_W'_spec`: Subcase 4b `W' = Stab_{G'}(T_U)` certification,
   orbit separation, `normalSubgroupInv_subcase4b_index_drop` index drop, and `prodShiftSLP` separation.
6. `intransFoldP` and `normalSubgroupInvAuxP`: fueled `NormalSubgroupInv` algorithm and
   top-level wrapper `normalSubgroupInvSLPP`, with `#assert_computable` verification.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open scoped commutatorElement

/-! ## 1. Cost bound for `combineSLPsAddP` -/

section CostCombineAdd

theorem cost_combineSLPsAddP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (z₁ z₂ : SLP f.natDegree) (tsTail : List (Perm (Fin f.natDegree))),
      z₁.WellFormed → z₂.WellFormed →
      (combineSLPsAddP f a M z₁ z₂ tsTail).cost O ≤
        K * (M + z₁.size + z₂.size + z₁.deg + z₂.deg + tsTail.length + inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let C : ℕ := K₀ * 3 ^ K₀ + Ksp * 16 ^ Ksp + Ksp + 4
  refine ⟨C, fun f a M z₁ z₂ tsTail hW₁ hW₂ => ?_⟩
  set X : ℕ := M + z₁.size + z₂.size + z₁.deg + z₂.deg + tsTail.length + inSize f a + 2
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hX_sq : X ≤ X ^ 2 := le_self_pow₀ hX1 (by omega)
  simp only [combineSLPsAddP, Prog.cost_bind, Prog.cost_pure', add_zero]
  have hc1 : (stepsLinP (z₁.size + z₂.size + tsTail.length + 2)).cost O ≤
      (K₀ * 3 ^ K₀) * X ^ C := by
    refine (cost_stepsLinP_le O _).trans ?_
    have hmul : (z₁.size + z₂.size + tsTail.length + 2) * O.cost (.prim .step) ≤
        X * (K₀ * 3 ^ K₀) :=
      Nat.mul_le_mul (by omega) (hK₀ (.prim .step))
    calc (z₁.size + z₂.size + tsTail.length + 2) * O.cost (.prim .step)
        ≤ (K₀ * 3 ^ K₀) * X := hmul.trans_eq (mul_comm _ _)
      _ ≤ (K₀ * 3 ^ K₀) * X ^ C :=
        Nat.mul_le_mul_left _ (le_self_pow₀ hX1 (by dsimp only [C]; omega))
  have hc_test : ∀ k : ℕ, k ≤ tsTail.length →
      (sepFromOneP f a M (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)) tsTail).cost O ≤
        Ksp * (16 * X) ^ Ksp := fun k hk => by
    unfold sepFromOneP
    refine (hKsp f a M _ _).trans (Nat.mul_le_mul_left Ksp (Nat.pow_le_pow_left ?_ Ksp))
    have hsp := slpAddConstMul_spec.{0} hW₁ hW₂ ((1 + k : ℕ) : ℤ)
    have hk_le : 1 + k ≤ X := by omega
    have hbit : bitLen ((1 + k : ℕ) : ℤ) ≤ X + 1 := by
      refine (bitLen_le_natAbs_add_one _).trans ?_
      rw [Int.natAbs_natCast]; omega
    have hsz : (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).size ≤ 5 * X := by
      rw [hsp.2.2.2.2]; omega
    have hdeg : (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)).deg ≤ 2 * X := by
      refine hsp.2.2.2.1.trans ?_
      have : max z₁.deg z₂.deg ≤ X := max_le (by omega) (by omega)
      omega
    have hmeas : slpMeasure (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)) ≤ 7 * X := by
      unfold slpMeasure; omega
    have hplen : (tsTail.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length ≤ X := by
      rw [List.length_map]; omega
    omega
  have hc2 := cost_findSepIntP_le O 1 tsTail.length (Ksp * (16 * X) ^ Ksp)
    (fun t => sepFromOneP f a M (slpAddConstMul z₁ z₂ t) tsTail) hc_test
  have hc2' : (findSepIntP 1 tsTail.length fun t =>
      sepFromOneP f a M (slpAddConstMul z₁ z₂ t) tsTail).cost O ≤
      (Ksp * 16 ^ Ksp) * X ^ C := by
    refine hc2.trans ?_
    have hpowC : X ^ (Ksp + 1) ≤ X ^ C :=
      Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
    calc (tsTail.length + 1) * (Ksp * (16 * X) ^ Ksp)
        ≤ X * (Ksp * (16 ^ Ksp * X ^ Ksp)) := by
          rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ = (Ksp * 16 ^ Ksp) * X ^ (Ksp + 1) := by rw [pow_succ']; ring
      _ ≤ (Ksp * 16 ^ Ksp) * X ^ C := Nat.mul_le_mul_left _ hpowC
  calc _ ≤ (K₀ * 3 ^ K₀) * X ^ C + (Ksp * 16 ^ Ksp) * X ^ C := Nat.add_le_add hc1 hc2'
    _ = (K₀ * 3 ^ K₀ + Ksp * 16 ^ Ksp) * X ^ C := by rw [← add_mul]
    _ ≤ C * X ^ C := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)

end CostCombineAdd

/-! ## 2. Computable universal quantifier (`invAllMP`) -/

section AllM

/-- Computable universal quantifier over a list for Boolean `GProg` predicates. -/
def invAllMP {α : Type} (p : α → GProg Bool) : List α → GProg Bool
  | [] => pure true
  | x :: xs => do
    let b ← p x
    if b then invAllMP p xs else pure false

#assert_computable GaloisGroups.E2E.Primitive.invAllMP

theorem invAllMP_spec (O : GOracle) {α : Type} (p : α → GProg Bool) :
    ∀ l : List α, (invAllMP p l).run O = true ↔ ∀ x ∈ l, (p x).run O = true
  | [] => by simp [invAllMP]
  | x :: xs => by
    simp only [invAllMP, Prog.run_bind]
    cases hb : (p x).run O <;> simp [invAllMP_spec O p xs, hb]

theorem cost_invAllMP_le (O : GOracle) {α : Type} (p : α → GProg Bool) (B : ℕ)
    (hp : ∀ x, (p x).cost O ≤ B) :
    ∀ l : List α, (invAllMP p l).cost O ≤ l.length * B
  | [] => by simp [invAllMP]
  | x :: xs => by
    rw [invAllMP, Prog.cost_bind]
    have h1 := hp x
    have h2 : (if (p x).run O = true then invAllMP p xs else pure false).cost O ≤ xs.length * B := by
      split_ifs
      · exact cost_invAllMP_le O p B hp xs
      · simp
    simp only [List.length_cons, Nat.succ_mul]
    omega

end AllM

/-! ## 3. Singleton and lifted block systems on `pts : List (Fin n)` -/

section PtsBlockLifts

theorem isPtsBlockSystem_singleton {n : ℕ} {pts : List (Fin n)} (hnd : pts.Nodup)
    {G : Subgroup (Perm (Fin n))} (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) :
    let B := pts.map fun x => [x]
    IsPtsBlockSystem pts B G ∧
    (∀ b ∈ B, b.length ≤ n) ∧
    (∀ g ∈ G, ∀ i : Fin pts.length,
      (blockPermOf B g (Fin.cast (List.length_map _).symm i)).1 = (restrictPerm pts g i).1) := by
  intro B
  have hBlen : B.length = pts.length := List.length_map _
  have hBnd : ∀ b ∈ B, b ≠ [] ∧ b.Nodup ∧ ∀ x ∈ b, x ∈ pts := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact ⟨by simp, by simp, fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hx⟩
  have hpart : ∀ x ∈ pts, ∃! i : Fin B.length, x ∈ B[i] := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    refine ⟨⟨k, by omega⟩, ?_, fun j hj => ?_⟩
    · simp [B]
    · dsimp only [B] at hj
      rw [Fin.getElem_fin, List.getElem_map, List.mem_singleton] at hj
      exact Fin.ext (hnd.getElem_inj_iff.1 hj.symm)
  have hstab : ∀ g ∈ G, ∀ i : Fin B.length, ∃ j : Fin B.length, ∀ x ∈ B[i], g x ∈ B[j] := by
    intro g hg i
    have hi : i.1 < pts.length := by omega
    have hmem := hGpts g hg pts[i.1] (List.getElem_mem hi)
    obtain ⟨j, hj, _⟩ := hpart _ hmem
    refine ⟨j, fun x hx => ?_⟩
    simp only [B, Fin.getElem_fin, List.getElem_map, List.mem_singleton] at hx
    subst hx; exact hj
  have hB : IsPtsBlockSystem pts B G := ⟨hnd, hBnd, hpart, hstab⟩
  refine ⟨hB, fun b hb => ?_, fun g hg i => ?_⟩
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hb
    have hx := x.isLt; simp; omega
  · have hmem : g pts[i.1] ∈ B[blockPermOf B g (Fin.cast hBlen.symm i)] :=
      blockPermOf_pts_spec hB hGpts hg (Fin.cast hBlen.symm i) pts[i.1] (by
        simp [B])
    simp only [B, Fin.getElem_fin, List.getElem_map, List.mem_singleton] at hmem
    have hr := restrictPerm_apply hnd
      (fun y hy => ⟨hGpts g hg y hy, hGpts g⁻¹ (G.inv_mem hg) y hy⟩) i
    exact hnd.getElem_inj_iff.1 (hmem.symm.trans hr.symm)

theorem isPreprimitive_singleton_blocks {n : ℕ} {pts : List (Fin n)} (hnd : pts.Nodup)
    {G : Subgroup (Perm (Fin n))} (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    {gReds : List (Perm (Fin n))} (hgReds : genGroup gReds = G)
    (hPrim : MulAction.IsPreprimitive (genGroup (gReds.map (restrictPerm pts))) (Fin pts.length)) :
    let B := pts.map fun x => [x]
    MulAction.IsPreprimitive (genGroup (gReds.map (blockPermOf B))) (Fin B.length) := by
  intro B
  have hspec := isPtsBlockSystem_singleton hnd hGpts
  have hBlen : B.length = pts.length := List.length_map _
  let e : Fin B.length ≃ Fin pts.length := finCongr hBlen
  let eHom : Perm (Fin B.length) →* Perm (Fin pts.length) :=
    { toFun := e.permCongr
      map_one' := by ext i; simp
      map_mul' := fun x y => by ext i; simp }
  have he : ∀ g ∈ gReds, eHom (blockPermOf B g) = restrictPerm pts g := fun g hg => by
    ext i
    have hgG : g ∈ G := hgReds ▸ mem_genGroup_of_mem hg
    simpa [eHom, e, Equiv.permCongr_apply, Fin.ext_iff] using hspec.2.2 g hgG i
  have himg : (genGroup (gReds.map (blockPermOf B))).map eHom =
      genGroup (gReds.map (restrictPerm pts)) := by
    refine le_antisymm ?_ ?_
    · rw [genGroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      intro p hp
      change p ∈ gReds.map (blockPermOf B) at hp
      rcases List.mem_map.1 hp with ⟨g, hg, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_comap, he g hg]
      exact mem_genGroup_of_mem (List.mem_map.2 ⟨g, hg, rfl⟩)
    · rw [genGroup, Subgroup.closure_le]
      intro p hp
      change p ∈ gReds.map (restrictPerm pts) at hp
      rcases List.mem_map.1 hp with ⟨g, hg, rfl⟩
      exact ⟨blockPermOf B g, mem_genGroup_of_mem (List.mem_map.2 ⟨g, hg, rfl⟩), he g hg⟩
  let iso : genGroup (gReds.map (blockPermOf B)) ≃* genGroup (gReds.map (restrictPerm pts)) :=
    { toFun := fun x => ⟨eHom x.1, himg ▸ Subgroup.mem_map_of_mem eHom x.2⟩
      invFun := fun y =>
        ⟨e.symm.permCongr y.1, by
          have hy : y.1 ∈ (genGroup (gReds.map (blockPermOf B))).map eHom := himg.symm ▸ y.2
          rcases hy with ⟨x, hx, hxy⟩
          have heq : e.symm.permCongr y.1 = x := by
            apply Equiv.ext; intro i
            have h := congrFun (congrArg DFunLike.coe hxy) (e i)
            calc (e.symm.permCongr y.1) i = e.symm (y.1 (e i)) := rfl
              _ = e.symm (eHom x (e i)) := congrArg e.symm h.symm
              _ = x i := by simp [eHom, Equiv.permCongr_apply]
          rwa [heq]⟩
      left_inv := fun x => Subtype.ext (by ext i; simp [eHom, Equiv.permCongr_apply])
      right_inv := fun y => Subtype.ext (by ext i; simp [eHom, Equiv.permCongr_apply])
      map_mul' := fun x₁ x₂ => Subtype.ext (map_mul eHom x₁.1 x₂.1) }
  have : MulAction.IsPreprimitive (genGroup (gReds.map (restrictPerm pts))) (Fin pts.length) := hPrim
  let φ_iso : genGroup (gReds.map (restrictPerm pts)) → genGroup (gReds.map (blockPermOf B)) :=
    fun y => iso.symm y
  let f_iso : Fin pts.length →ₑ[φ_iso] Fin B.length :=
    { toFun := e.symm
      map_smul' := fun y p => by
        change e.symm (y.1 p) = (e.symm.permCongr y.1) (e.symm p)
        simp [Equiv.permCongr_apply] }
  exact MulAction.IsPreprimitive.of_surjective (f := f_iso) e.symm.surjective

theorem isPtsBlockSystem_lift {n : ℕ} {pts : List (Fin n)} (_hpts_ne : pts ≠ []) (hnd : pts.Nodup)
    {G : Subgroup (Perm (Fin n))} (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    {gReds : List (Perm (Fin n))} (hgReds : genGroup gReds = G)
    {B0 : List (List (Fin pts.length))}
    (h1q : 1 < B0.length) (hqd : B0.length < pts.length)
    (hB0 : IsBlockSystemOf B0 (gReds.map (restrictPerm pts)))
    (hnd0 : ∀ b ∈ B0, b.Nodup)
    (hPrim0 : MulAction.IsPreprimitive (genGroup ((gReds.map (restrictPerm pts)).map (induceOnBlocks B0))) (Fin B0.length))
    (htrans0 : ∀ x y : Fin pts.length, ∃ g ∈ genGroup (gReds.map (restrictPerm pts)), g x = y) :
    let B := B0.map fun b => b.map fun i => pts[i]
    IsPtsBlockSystem pts B G ∧
    2 ≤ B.length ∧ B.length < pts.length ∧
    (∃ b0 rest, B = b0 :: rest ∧ 2 ≤ b0.length ∧ b0.length * B.length = pts.length ∧
      ∀ i : Fin B.length, B[i].length = b0.length) ∧
    (∀ b ∈ B, b.length ≤ n) ∧
    MulAction.IsPreprimitive (genGroup (gReds.map (blockPermOf B))) (Fin B.length) ∧
    (∀ g ∈ G, ∀ i : Fin B.length,
      (blockPermOf B g i).1 = (induceOnBlocks B0 (restrictPerm pts g) (Fin.cast (List.length_map _) i)).1) := by
  intro B
  have hpts2 : 2 ≤ pts.length := by omega
  rcases B0 with _ | ⟨b0_idx, rest_idx⟩
  · simp at h1q
  have hblk := block_system_of_transitive hpts2 h1q hqd hB0 hnd0 htrans0
  have hB_len : B.length = (b0_idx :: rest_idx).length := List.length_map _
  let b0 := b0_idx.map fun i => pts[i]
  let rest := rest_idx.map fun b => b.map fun i => pts[i]
  have hB_eq : B = b0 :: rest := rfl
  have hBi_eq : ∀ i : Fin B.length, B[i] = (b0_idx :: rest_idx)[Fin.cast hB_len i].map fun j => pts[j] :=
    fun i => by dsimp only [B]; rw [Fin.getElem_fin, List.getElem_map]; rfl
  have hBnd : ∀ b ∈ B, b ≠ [] ∧ b.Nodup ∧ ∀ x ∈ b, x ∈ pts := by
    intro b hb
    obtain ⟨bi, hbi, rfl⟩ := List.mem_map.1 hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hbi
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [ne_eq, List.map_eq_nil_iff]; exact hB0.1 ⟨k, hk⟩
    · exact (hnd0 _ (List.getElem_mem hk)).map fun a b hab => by
        simpa [Fin.ext_iff] using hnd.getElem_inj_iff.1 hab
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
      exact List.getElem_mem j.isLt
  have hpart : ∀ x ∈ pts, ∃! i : Fin B.length, x ∈ B[i] := by
    intro x hx
    obtain ⟨kx, hkx, rfl⟩ := List.mem_iff_getElem.1 hx
    obtain ⟨i0, hi0, hi0_u⟩ := hB0.2.1 ⟨kx, hkx⟩
    refine ⟨Fin.cast hB_len.symm i0, ?_, fun j hj => ?_⟩
    · change pts[kx] ∈ B[Fin.cast hB_len.symm i0]
      rw [hBi_eq (Fin.cast hB_len.symm i0)]
      exact List.mem_map.2 ⟨⟨kx, hkx⟩, by simpa using hi0, rfl⟩
    · change pts[kx] ∈ B[j] at hj
      rw [hBi_eq j, List.mem_map] at hj
      obtain ⟨y, hy, hyx⟩ := hj
      have hy_eq : y = ⟨kx, hkx⟩ := Fin.ext (hnd.getElem_inj_iff.1 hyx)
      subst hy_eq
      have heq : Fin.cast hB_len j = i0 := hi0_u (Fin.cast hB_len j) hy
      have hval : (Fin.cast hB_len j).val = i0.val := congrArg Fin.val heq
      exact Fin.ext hval
  have hrest_gen : ∀ g ∈ G, restrictPerm pts g ∈ genGroup (gReds.map (restrictPerm pts)) := by
    intro g hg
    let φ := restrictPermHom pts hnd G hGpts
    let H : Subgroup (Perm (Fin n)) :=
      { carrier := { x | ∃ hx : x ∈ G, φ ⟨x, hx⟩ ∈ genGroup (gReds.map (restrictPerm pts)) }
        one_mem' := ⟨G.one_mem, by
          rw [show (⟨1, G.one_mem⟩ : G) = 1 from rfl, map_one]
          exact Subgroup.one_mem _⟩
        mul_mem' := fun ha hb => ⟨G.mul_mem ha.1 hb.1, by
          rw [show (⟨_ * _, G.mul_mem ha.1 hb.1⟩ : G) = ⟨_, ha.1⟩ * ⟨_, hb.1⟩ from rfl, map_mul]
          exact Subgroup.mul_mem _ ha.2 hb.2⟩
        inv_mem' := fun ha => ⟨G.inv_mem ha.1, by
          rw [show (⟨_⁻¹, G.inv_mem ha.1⟩ : G) = ⟨_, ha.1⟩⁻¹ from rfl, map_inv]
          exact Subgroup.inv_mem _ ha.2⟩ }
    have hGH : G ≤ H := by
      rw [← hgReds, genGroup, Subgroup.closure_le]
      intro x hx
      change x ∈ gReds at hx
      exact ⟨hgReds ▸ mem_genGroup_of_mem hx, mem_genGroup_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
    exact (hGH hg).2
  have hG_map_eq : ∀ g ∈ G,
      ∀ i : Fin B.length,
        ∀ x ∈ B[i], g x ∈ B[Fin.cast hB_len.symm (induceOnBlocks (b0_idx :: rest_idx) (restrictPerm pts g) (Fin.cast hB_len i))] := by
    intro g hg i x hx
    change x ∈ B[i] at hx
    rw [hBi_eq i, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hrest_mem := hrest_gen g hg
    have hB0_sub := isBlockSystemSubgroup_of_isBlockSystemOf hB0
    have hB0_s : IsBlockSystemOf (b0_idx :: rest_idx) [restrictPerm pts g] :=
      ⟨hB0_sub.1, hB0_sub.2.1, fun g' hg' => by rw [List.mem_singleton] at hg'; rw [hg']; exact hB0_sub.2.2 _ hrest_mem⟩
    have hind := induceOnBlocks_spec hB0_s List.mem_cons_self (Fin.cast hB_len i) y hy
    change g pts[y] ∈ B[Fin.cast hB_len.symm _]
    rw [hBi_eq _, List.mem_map]
    refine ⟨restrictPerm pts g y, ?_, ?_⟩
    · simpa using hind
    · exact restrictPerm_apply hnd (fun z hz => ⟨hGpts g hg z hz, hGpts g⁻¹ (G.inv_mem hg) z hz⟩) y
  have hstab : ∀ g ∈ G, ∀ i : Fin B.length, ∃ j : Fin B.length, ∀ x ∈ B[i], g x ∈ B[j] :=
    fun g hg i => ⟨_, hG_map_eq g hg i⟩
  have hIs : IsPtsBlockSystem pts B G := ⟨hnd, hBnd, hpart, hstab⟩
  have hbp_eq : ∀ g ∈ G, ∀ i : Fin B.length,
      (blockPermOf B g i).1 =
        (induceOnBlocks (b0_idx :: rest_idx) (restrictPerm pts g) (Fin.cast hB_len i)).1 := by
    intro g hg i
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B[i] (hBnd _ (List.getElem_mem i.isLt)).1
    have h1 := blockPermOf_pts_spec hIs hGpts hg i x hx
    have h2 := hG_map_eq g hg i x hx
    have hxpts : g x ∈ pts := hGpts g hg x ((hBnd _ (List.getElem_mem i.isLt)).2.2 x hx)
    have heq := (hpart (g x) hxpts).unique h1 h2
    exact congrArg Fin.val heq
  let e : Fin B.length ≃ Fin (b0_idx :: rest_idx).length := finCongr hB_len
  let eHom : Perm (Fin B.length) →* Perm (Fin (b0_idx :: rest_idx).length) :=
    { toFun := e.permCongr
      map_one' := by ext i; simp
      map_mul' := fun x y => by ext i; simp }
  have hPrim : MulAction.IsPreprimitive (genGroup (gReds.map (blockPermOf B))) (Fin B.length) := by
    have he : ∀ g ∈ gReds, eHom (blockPermOf B g) = induceOnBlocks (b0_idx :: rest_idx) (restrictPerm pts g) := fun g hg => by
      ext j
      have hgG : g ∈ G := hgReds ▸ mem_genGroup_of_mem hg
      simpa [eHom, e, Equiv.permCongr_apply, Fin.ext_iff] using hbp_eq g hgG (e.symm j)
    have himg : (genGroup (gReds.map (blockPermOf B))).map eHom =
        genGroup ((gReds.map (restrictPerm pts)).map (induceOnBlocks (b0_idx :: rest_idx))) := by
      refine le_antisymm ?_ ?_
      · rw [genGroup, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        intro p hp
        change p ∈ gReds.map (blockPermOf B) at hp
        rcases List.mem_map.1 hp with ⟨g, hg, rfl⟩
        simp only [SetLike.mem_coe, Subgroup.mem_comap, he g hg]
        exact mem_genGroup_of_mem (List.mem_map.2 ⟨restrictPerm pts g, List.mem_map.2 ⟨g, hg, rfl⟩, rfl⟩)
      · rw [genGroup, Subgroup.closure_le]
        intro p hp
        change p ∈ (gReds.map (restrictPerm pts)).map (induceOnBlocks (b0_idx :: rest_idx)) at hp
        rcases List.mem_map.1 hp with ⟨r, hr, rfl⟩
        rcases List.mem_map.1 hr with ⟨g, hg, rfl⟩
        exact ⟨blockPermOf B g, mem_genGroup_of_mem (List.mem_map.2 ⟨g, hg, rfl⟩), he g hg⟩
    let iso : genGroup (gReds.map (blockPermOf B)) ≃*
        genGroup ((gReds.map (restrictPerm pts)).map (induceOnBlocks (b0_idx :: rest_idx))) :=
      { toFun := fun x => ⟨eHom x.1, himg ▸ Subgroup.mem_map_of_mem eHom x.2⟩
        invFun := fun y =>
          ⟨e.symm.permCongr y.1, by
            have hy : y.1 ∈ (genGroup (gReds.map (blockPermOf B))).map eHom := himg.symm ▸ y.2
            rcases hy with ⟨x, hx, hxy⟩
            have heq : e.symm.permCongr y.1 = x := by
              apply Equiv.ext; intro i
              have h := congrFun (congrArg DFunLike.coe hxy) (e i)
              calc (e.symm.permCongr y.1) i = e.symm (y.1 (e i)) := rfl
                _ = e.symm (eHom x (e i)) := congrArg e.symm h.symm
                _ = x i := by simp [eHom, Equiv.permCongr_apply]
            rwa [heq]⟩
        left_inv := fun x => Subtype.ext (by ext i; simp [eHom, Equiv.permCongr_apply])
        right_inv := fun y => Subtype.ext (by ext i; simp [eHom, Equiv.permCongr_apply])
        map_mul' := fun x₁ x₂ => Subtype.ext (map_mul eHom x₁.1 x₂.1) }
    have : MulAction.IsPreprimitive
        (genGroup ((gReds.map (restrictPerm pts)).map (induceOnBlocks (b0_idx :: rest_idx))))
        (Fin (b0_idx :: rest_idx).length) := hPrim0
    let φ_iso : genGroup ((gReds.map (restrictPerm pts)).map (induceOnBlocks (b0_idx :: rest_idx))) →
        genGroup (gReds.map (blockPermOf B)) := fun y => iso.symm y
    let f_iso : Fin (b0_idx :: rest_idx).length →ₑ[φ_iso] Fin B.length :=
      { toFun := e.symm
        map_smul' := fun y p => by
          change e.symm (y.1 p) = (e.symm.permCongr y.1) (e.symm p)
          simp [Equiv.permCongr_apply] }
    exact MulAction.IsPreprimitive.of_surjective (f := f_iso) e.symm.surjective
  refine ⟨hIs, hB_len ▸ hblk.1, hB_len ▸ hblk.2.1,
    ⟨b0, rest, hB_eq, ?_, ?_, fun i => ?_⟩,
    fun b hb => ?_, hPrim, hbp_eq⟩
  · simpa [b0] using hblk.2.2.1
  · simpa [b0, hB_len, mul_comm] using hblk.2.2.2.2.1
  · rw [hBi_eq, List.length_map]
    simpa [b0] using hblk.2.2.2.2.2 (Fin.cast hB_len i)
  · exact (hBnd b hb).2.1.length_le_card.trans (by simp)

end PtsBlockLifts

/-! ## 4. Unified solvability theorem for Case 3 and Subcase 4a -/

section SolvabilityBridges

private def recPrefixInf {G : Type*} [Group G] {n : ℕ} (K : Fin (n + 1) → Subgroup G) :
    ∀ m : ℕ, m ≤ n → Subgroup G
  | 0, _ => K ⟨0, Nat.zero_lt_succ n⟩
  | m + 1, hm => recPrefixInf K m (Nat.le_of_succ_le hm) ⊓ K ⟨m + 1, Nat.lt_succ_of_le hm⟩

private lemma recPrefixInf_normal {G : Type*} [Group G] {n : ℕ}
    (K : Fin (n + 1) → Subgroup G) (hnorm : ∀ a, (K a).Normal) :
    ∀ m (hm : m ≤ n), (recPrefixInf K m hm).Normal
  | 0, _ => hnorm _
  | m + 1, hm =>
    ⟨fun n hn g =>
      ⟨(recPrefixInf_normal K hnorm m (Nat.le_of_succ_le hm)).conj_mem n hn.1 g,
        (hnorm ⟨m + 1, Nat.lt_succ_of_le hm⟩).conj_mem n hn.2 g⟩⟩

private lemma recPrefixInf_last_le {G : Type*} [Group G] {n : ℕ} (K : Fin (n + 1) → Subgroup G) :
    recPrefixInf K n (le_refl n) ≤ ⨅ a : Fin (n + 1), K a := by
  rw [le_iInf_iff]
  intro a
  have haux : ∀ (m : ℕ) (hm : m ≤ n) (i : ℕ) (hi : i ≤ m),
      recPrefixInf K m hm ≤ K ⟨i, Nat.lt_succ_of_le (hi.trans hm)⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm i hi
      obtain rfl : i = 0 := by omega
      exact le_rfl
    | succ m ih =>
      intro hm i hi
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · exact inf_le_left.trans (ih (Nat.le_of_succ_le hm) i (Nat.lt_succ_iff.1 hlt))
      · exact inf_le_right
  exact haux n (le_refl n) a.1 (Nat.lt_succ_iff.1 a.2)

private lemma derivedSeries_antitone_step {Q : Type*} [Group Q] :
    ∀ a b : ℕ, a ≤ b → Subgroup.derivedSeries Q b ≤ Subgroup.derivedSeries Q a
  | a, b, hab => by
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact (by
        rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
        intro x hx y hy
        simpa [commutatorElement_def] using
          (Subgroup.derivedSeries Q k).mul_mem
            ((Subgroup.derivedSeries Q k).mul_mem
              ((Subgroup.derivedSeries Q k).mul_mem hx hy)
              ((Subgroup.derivedSeries Q k).inv_mem hx))
            ((Subgroup.derivedSeries Q k).inv_mem hy) :
        Subgroup.derivedSeries Q (k + 1) ≤ Subgroup.derivedSeries Q k).trans ih

private lemma commutator_map_le_inf_map' {G Q : Type*} [Group G] [Group Q] (φ : G →* Q)
    (A B : Subgroup G) (hA : A.Normal) (hB : B.Normal) :
    ⁅A.map φ, B.map φ⁆ ≤ (A ⊓ B).map φ := by
  rw [Subgroup.commutator_le]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine ⟨a * b * a⁻¹ * b⁻¹, ⟨?_, ?_⟩, by simp [commutatorElement_def]⟩
  · have h1 : a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) := by group
    change a * b * a⁻¹ * b⁻¹ ∈ A
    rw [h1]
    exact A.mul_mem ha (hA.conj_mem a⁻¹ (A.inv_mem ha) b)
  · exact B.mul_mem (hB.conj_mem b hb a) (B.inv_mem hb)

theorem derivedSeries_eq_bot_of_surj_derived1_normal {G Q : Type*} [Group G] [Group Q]
    (n : ℕ) (K : Fin (n + 1) → Subgroup G) (hnorm : ∀ a, (K a).Normal)
    (φ : G →* Q) (hinf : ⨅ a : Fin (n + 1), K a ≤ φ.ker)
    (hsurj : ∀ a : Fin (n + 1), Subgroup.derivedSeries Q 1 ≤ (K a).map φ) :
    Subgroup.derivedSeries Q (n + 1) = ⊥ := by
  have hstep : ∀ m (hm : m ≤ n), Subgroup.derivedSeries Q (m + 1) ≤ (recPrefixInf K m hm).map φ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact hsurj ⟨0, Nat.zero_lt_succ n⟩
    | succ m ih =>
      intro hm
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      have hI := ih hm'
      have hKm := hsurj ⟨m + 1, Nat.lt_succ_of_le hm⟩
      have hder1 : Subgroup.derivedSeries Q (m + 1) ≤ Subgroup.derivedSeries Q 1 :=
        derivedSeries_antitone_step 1 (m + 1) (by omega)
      calc Subgroup.derivedSeries Q (m + 2)
          = ⁅Subgroup.derivedSeries Q (m + 1), Subgroup.derivedSeries Q (m + 1)⁆ :=
            Subgroup.derivedSeries_succ Q (m + 1)
        _ ≤ ⁅Subgroup.derivedSeries Q (m + 1), Subgroup.derivedSeries Q 1⁆ :=
            Subgroup.commutator_mono le_rfl hder1
        _ ≤ ⁅(recPrefixInf K m hm').map φ, (K ⟨m + 1, Nat.lt_succ_of_le hm⟩).map φ⁆ :=
            Subgroup.commutator_mono hI hKm
        _ ≤ (recPrefixInf K m hm' ⊓ K ⟨m + 1, Nat.lt_succ_of_le hm⟩).map φ :=
            commutator_map_le_inf_map' φ _ _ (recPrefixInf_normal K hnorm m hm')
              (hnorm ⟨m + 1, Nat.lt_succ_of_le hm⟩)
        _ = (recPrefixInf K (m + 1) hm).map φ := rfl
  have hlast : Subgroup.derivedSeries Q (n + 1) ≤ (⨅ a : Fin (n + 1), K a).map φ :=
    (hstep n (le_refl n)).trans (Subgroup.map_mono (recPrefixInf_last_le K))
  have hbot : (⨅ a : Fin (n + 1), K a).map φ = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]; exact hinf
  rw [hbot] at hlast
  exact le_bot_iff.mp hlast

theorem case3_solvable_of_orbits {n : ℕ} {G M_k U : Subgroup (Perm (Fin n))}
    {pts : List (Fin n)} (_hpts_ne : pts ≠ []) (hnd : pts.Nodup)
    (hUM : U ≤ M_k) (hMG : M_k ≤ G) (hUNorm : ∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (hfixKer : G ⊓ fixKer (.star pts) ≤ U)
    {orbs : List (List (Fin pts.length))} (horbs_ne : orbs ≠ [])
    (horbs_nd : ∀ o ∈ orbs, o ≠ [] ∧ o.Nodup ∧ (∀ g ∈ G, ∀ i ∈ o, restrictPerm pts g i ∈ o))
    (hcov : ∀ x : Fin pts.length, ∃ o ∈ orbs, x ∈ o)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    (heqOn : ∀ o ∈ orbs, 2 ≤ o.length → ∀ m ∈ M_k, ∃ u ∈ U, ∀ x ∈ (o.map fun i => pts[i]), m x = u x) :
    let _hNorm : (U.subgroupOf M_k).Normal :=
      ⟨fun u hu m => by change m.1 * u.1 * m.1⁻¹ ∈ U; exact hUNorm m.1 (hMG m.2) u.1 hu⟩
    ∃ k : ℕ, Subgroup.derivedSeries (M_k ⧸ U.subgroupOf M_k) k = ⊥ := by
  intro _hNorm
  rcases orbs with _ | ⟨o0, os⟩
  · exact absurd rfl horbs_ne
  let oList := o0 :: os
  have hlen_pos : 0 < oList.length := Nat.zero_lt_succ os.length
  let K : Fin (os.length + 1) → Subgroup M_k := fun idx =>
    (M_k ⊓ fixKer (.star (oList[idx].map fun i => pts[i]))).subgroupOf M_k
  let φ : M_k →* (M_k ⧸ U.subgroupOf M_k) := QuotientGroup.mk' (U.subgroupOf M_k)
  have hK_norm : ∀ a : Fin (os.length + 1), (K a).Normal := fun a => by
    refine ⟨fun x hx m => ?_⟩
    have ho_mem : oList[a] ∈ oList := List.getElem_mem a.isLt
    have hstab_inv : ∀ y ∈ oList[a].map fun i => pts[i], m.1⁻¹ y ∈ oList[a].map fun i => pts[i] := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      have h1 := (horbs_nd _ ho_mem).2.2 m.1⁻¹ (G.inv_mem (hMG m.2)) j hj
      have h2 := restrictPerm_apply hnd
        (fun z hz => ⟨hGpts _ (G.inv_mem (hMG m.2)) z hz,
          by simpa using hGpts _ (hMG m.2) z hz⟩) j
      exact List.mem_map.2 ⟨restrictPerm pts m.1⁻¹ j, h1, h2⟩
    refine ⟨M_k.mul_mem (M_k.mul_mem m.2 hx.1) (M_k.inv_mem m.2), ?_⟩
    intro t ht
    rw [RootTree.leaves_star] at ht
    have hfix_inv : x.1 (m.1⁻¹ t) = m.1⁻¹ t := by
      have hhx := hx.2 (m.1⁻¹ t)
      rw [RootTree.leaves_star] at hhx
      exact hhx (hstab_inv t ht)
    change m.1 (x.1 (m.1⁻¹ t)) = t
    rw [hfix_inv, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hinf : ⨅ a : Fin (os.length + 1), K a ≤ φ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk x = 1
    rw [QuotientGroup.eq_one_iff]
    change x.1 ∈ U
    refine hfixKer ⟨hMG x.2, ?_⟩
    intro z hz
    rw [RootTree.leaves_star] at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hz
    obtain ⟨o, ho, hko⟩ := hcov ⟨k, hk⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 ho
    have hxa := Subgroup.mem_iInf.1 hx ⟨a, ha⟩
    have hmem : pts[k] ∈ oList[a].map fun i => pts[i] := List.mem_map.2 ⟨⟨k, hk⟩, hko, rfl⟩
    have hfix := hxa.2 pts[k]
    rw [RootTree.leaves_star] at hfix
    exact hfix hmem
  have hsurj : ∀ a : Fin (os.length + 1),
      Subgroup.derivedSeries (M_k ⧸ U.subgroupOf M_k) 1 ≤ (K a).map φ := by
    intro a q _
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf M_k) q
    have ho_mem : oList[a] ∈ oList := List.getElem_mem a.isLt
    by_cases h2 : 2 ≤ oList[a].length
    · obtain ⟨u, hu, heq⟩ := heqOn oList[a] ho_mem h2 m.1 m.2
      have hfix_um : u⁻¹ * m.1 ∈ M_k ⊓ fixKer (.star (oList[a].map fun i => pts[i])) := by
        refine ⟨M_k.mul_mem (M_k.inv_mem (hUM hu)) m.2, fun z hz => ?_⟩
        rw [RootTree.leaves_star] at hz
        simp only [Perm.mul_apply, heq z hz]
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      refine ⟨⟨u⁻¹ * m.1, hfix_um.1⟩, hfix_um, ?_⟩
      change φ (⟨u, hUM hu⟩⁻¹ * m) = φ m
      rw [map_mul, map_inv]
      have hu_ker : φ ⟨u, hUM hu⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hu
      rw [hu_ker, inv_one, one_mul]
    · have h1len : oList[a].length = 1 :=
        Nat.le_antisymm (by omega) (List.length_pos_iff.2 (horbs_nd _ ho_mem).1)
      have hfix_m : m.1 ∈ M_k ⊓ fixKer (.star (oList[a].map fun i => pts[i])) := by
        refine ⟨m.2, fun z hz => ?_⟩
        rw [RootTree.leaves_star] at hz
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
        have hj' := (horbs_nd _ ho_mem).2.2 m.1 (hMG m.2) j hj
        obtain ⟨x0, hx0⟩ := List.length_eq_one_iff.1 h1len
        rw [hx0, List.mem_singleton] at hj hj'
        subst hj
        calc m.1 pts[j]
            = pts[restrictPerm pts m.1 j] :=
              (restrictPerm_apply hnd
                (fun y hy => ⟨hGpts m.1 (hMG m.2) y hy, hGpts m.1⁻¹ (G.inv_mem (hMG m.2)) y hy⟩) j).symm
          _ = pts[j] := congrArg (fun k : Fin pts.length => pts[k]) hj'
      exact ⟨m, hfix_m, rfl⟩
  exact ⟨os.length + 1, derivedSeries_eq_bot_of_surj_derived1_normal os.length K hK_norm φ hinf hsurj⟩

theorem subcase4a_solvable {n : ℕ} {G' U : Subgroup (Perm (Fin n))}
    {pts : List (Fin n)} {b0 : List (Fin n)} {rest : List (List (Fin n))}
    (_hnd : pts.Nodup)
    (hB : IsPtsBlockSystem pts (b0 :: rest) G')
    (hGpts : ∀ g ∈ G', ∀ x ∈ pts, g x ∈ pts)
    (hUG : U ≤ G') (hUNorm : ∀ g ∈ G', ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (hfixKer : G' ⊓ fixKer (.star pts) ≤ U)
    (hUK_blk : ∀ g ∈ G', ∃ u ∈ U, blockPermOf (b0 :: rest) u = blockPermOf (b0 :: rest) g)
    (hU_trans : ∀ i : Fin (b0 :: rest).length,
      ∃ u ∈ U, blockPermOf (b0 :: rest) u ⟨0, Nat.zero_lt_succ _⟩ = i)
    (heqB0 : ∀ g ∈ G', blockPermOf (b0 :: rest) g ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ →
      ∃ u ∈ U, blockPermOf (b0 :: rest) u ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ ∧
        ∀ x ∈ b0, g x = u x) :
    let _hNorm : (U.subgroupOf G').Normal :=
      ⟨fun u hu g => by change g.1 * u.1 * g.1⁻¹ ∈ U; exact hUNorm g.1 g.2 u.1 hu⟩
    ∃ k : ℕ, Subgroup.derivedSeries (G' ⧸ U.subgroupOf G') k = ⊥ := by
  intro _hNorm
  let B := b0 :: rest
  let φ_blk : G' →* Perm (Fin B.length) := induceOnPtsBlocksHom pts B G' hB hGpts
  let K_blk : Subgroup G' := φ_blk.ker
  let φ : K_blk →* (G' ⧸ U.subgroupOf G') :=
    (QuotientGroup.mk' (U.subgroupOf G')).comp K_blk.subtype
  have hKblk_norm : ∀ (g : G') (k : K_blk), (g * k.1 * g⁻¹ : G') ∈ K_blk := by
    intro g k
    change φ_blk (g * k.1 * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show φ_blk k.1 = 1 from k.2, mul_one, mul_inv_cancel]
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf G') q
    obtain ⟨u, hu, hub⟩ := hUK_blk g.1 g.2
    let uG' : G' := ⟨u, hUG hu⟩
    have hk_mem : uG'⁻¹ * g ∈ K_blk := by
      change φ_blk (uG'⁻¹ * g) = 1
      rw [map_mul, map_inv]
      have hbp : φ_blk uG' = φ_blk g := hub
      rw [hbp, inv_mul_cancel]
    refine ⟨⟨uG'⁻¹ * g, hk_mem⟩, ?_⟩
    change QuotientGroup.mk' (U.subgroupOf G') (uG'⁻¹ * g) = QuotientGroup.mk' (U.subgroupOf G') g
    have hu_ker : QuotientGroup.mk' (U.subgroupOf G') uG' = 1 := (QuotientGroup.eq_one_iff uG').2 hu
    rw [map_mul, map_inv, hu_ker, inv_one, one_mul]
  let K : Fin (rest.length + 1) → Subgroup K_blk := fun idx =>
    { carrier := {k | ∀ x ∈ B[idx], k.1.1 x = x}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun h1 h2 x hx => by simp [Perm.mul_apply, h2 x hx, h1 x hx]
      inv_mem' := fun h x hx => Equiv.Perm.inv_eq_iff_eq.2 (h x hx).symm }
  have hK_norm : ∀ a : Fin (rest.length + 1), (K a).Normal := fun a => by
    refine ⟨fun x hx m => ?_⟩
    intro t ht
    have hm_blk : blockPermOf B m.1.1 = 1 := m.2
    have hm_inv_B : m.1.1⁻¹ t ∈ B[a] := by
      have hm_inv_blk : blockPermOf B m.1.1⁻¹ = 1 := by
        change φ_blk (m.1⁻¹) = 1
        rw [map_inv, show φ_blk m.1 = 1 from hm_blk, inv_one]
      have hmem := blockPermOf_pts_spec hB hGpts (G'.inv_mem m.1.2) a t ht
      have heq_idx : blockPermOf B m.1.1⁻¹ a = a := by rw [hm_inv_blk, Perm.one_apply]
      have hB_eq_idx : (b0 :: rest)[blockPermOf (b0 :: rest) m.1.1⁻¹ a] = (b0 :: rest)[a] := by
        dsimp only [B] at heq_idx; simp [heq_idx]
      exact hB_eq_idx ▸ hmem
    change m.1.1 (x.1.1 (m.1.1⁻¹ t)) = t
    rw [hx _ hm_inv_B, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hinf : ⨅ a : Fin (rest.length + 1), K a ≤ φ.ker := by
    intro k hk
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk k.1 = 1
    rw [QuotientGroup.eq_one_iff]
    change k.1.1 ∈ U
    refine hfixKer ⟨k.1.2, fun z hz => ?_⟩
    rw [RootTree.leaves_star] at hz
    obtain ⟨a, ha, _⟩ := hB.2.2.1 z hz
    exact (Subgroup.mem_iInf.1 hk a) z ha
  have hK0_der1 : Subgroup.derivedSeries (G' ⧸ U.subgroupOf G') 1 ≤ (K ⟨0, Nat.zero_lt_succ _⟩).map φ := by
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_zero, Subgroup.commutator_le]
    rintro a - b -
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf G') a
    obtain ⟨k, rfl⟩ := hφ_surj b
    obtain ⟨u₁, hu₁, hub₁⟩ := hUK_blk g.1 g.2
    let u₁G' : G' := ⟨u₁, hUG hu₁⟩
    have hk_g : u₁G'⁻¹ * g ∈ K_blk := by
      change φ_blk (u₁G'⁻¹ * g) = 1
      rw [map_mul, map_inv]
      have hbp : φ_blk u₁G' = φ_blk g := hub₁
      rw [hbp, inv_mul_cancel]
    have hk_0 : blockPermOf B (u₁⁻¹ * g.1) ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ := by
      have : blockPermOf B (u₁⁻¹ * g.1) = 1 := hk_g
      rw [this, Perm.one_apply]
    obtain ⟨u₂, hu₂, _, heq_u2⟩ := heqB0 (u₁⁻¹ * g.1) (G'.mul_mem (G'.inv_mem (hUG hu₁)) g.2) hk_0
    let u₂G' : G' := ⟨u₂, hUG hu₂⟩
    let j : G' := u₂G'⁻¹ * (u₁G'⁻¹ * g)
    have hj_fix : ∀ x ∈ b0, j.1 x = x := fun x hx => by
      change (u₂⁻¹ * (u₁⁻¹ * g.1)) x = x
      simp only [Perm.mul_apply, heq_u2 x hx]
      rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    have hj_eq : QuotientGroup.mk' (U.subgroupOf G') j = QuotientGroup.mk' (U.subgroupOf G') g := by
      dsimp only [j]
      have h1 : QuotientGroup.mk' (U.subgroupOf G') u₁G' = 1 := (QuotientGroup.eq_one_iff u₁G').2 hu₁
      have h2 : QuotientGroup.mk' (U.subgroupOf G') u₂G' = 1 := (QuotientGroup.eq_one_iff u₂G').2 hu₂
      rw [map_mul, map_mul, map_inv, map_inv, h2, h1]
      simp
    have hcomm_mem : j * k.1 * j⁻¹ * k.1⁻¹ ∈ K_blk := by
      have h1 : j * k.1 * j⁻¹ * k.1⁻¹ = (j * k.1 * j⁻¹) * k.1⁻¹ := by group
      rw [h1]
      exact K_blk.mul_mem (hKblk_norm j k) (K_blk.inv_mem k.2)
    have hcomm_fix : (⟨j * k.1 * j⁻¹ * k.1⁻¹, hcomm_mem⟩ : K_blk) ∈ K ⟨0, Nat.zero_lt_succ _⟩ := by
      intro x hx
      have hx0 : x ∈ b0 := hx
      have hk_blk1 : blockPermOf B k.1.1 = 1 := k.2
      have hk_inv_blk1 : blockPermOf B k.1.1⁻¹ = 1 := by
        change φ_blk (k.1⁻¹) = 1
        rw [map_inv, show φ_blk k.1 = 1 from hk_blk1, inv_one]
      have hk_inv_x : k.1.1⁻¹ x ∈ b0 := by
        have hmem := blockPermOf_pts_spec hB hGpts (G'.inv_mem k.1.2) ⟨0, Nat.zero_lt_succ _⟩ x hx0
        have heq_idx : blockPermOf (b0 :: rest) k.1.1⁻¹ ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ := by
          dsimp only [B] at hk_inv_blk1; rw [hk_inv_blk1, Perm.one_apply]
        have hB_eq_idx : (b0 :: rest)[blockPermOf (b0 :: rest) k.1.1⁻¹ ⟨0, Nat.zero_lt_succ _⟩] = b0 :=
          congrArg (fun idx : Fin (b0 :: rest).length => (b0 :: rest)[idx]) heq_idx
        exact hB_eq_idx ▸ hmem
      have hj_inv_fix : j.1⁻¹ (k.1.1⁻¹ x) = k.1.1⁻¹ x :=
        Equiv.Perm.inv_eq_iff_eq.2 (hj_fix _ hk_inv_x).symm
      calc (j.1 * k.1.1 * j.1⁻¹ * k.1.1⁻¹) x
          = (j.1 * k.1.1) (j.1⁻¹ (k.1.1⁻¹ x)) := rfl
        _ = (j.1 * k.1.1) (k.1.1⁻¹ x) := by rw [hj_inv_fix]
        _ = j.1 ((k.1.1 * k.1.1⁻¹) x) := rfl
        _ = j.1 x := by rw [mul_inv_cancel, Perm.one_apply]
        _ = x := hj_fix x hx0
    refine ⟨⟨j * k.1 * j⁻¹ * k.1⁻¹, hcomm_mem⟩, hcomm_fix, ?_⟩
    change QuotientGroup.mk' (U.subgroupOf G') (j * k.1 * j⁻¹ * k.1⁻¹) =
      ⁅QuotientGroup.mk' (U.subgroupOf G') g, φ k⁆
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hj_eq]
    rfl
  have hsurj : ∀ i : Fin (rest.length + 1),
      Subgroup.derivedSeries (G' ⧸ U.subgroupOf G') 1 ≤ (K i).map φ := by
    intro i q hq
    obtain ⟨k, hk_mem, hk_eq⟩ := hK0_der1 hq
    obtain ⟨u, hu, hui⟩ := hU_trans i
    let uG' : G' := ⟨u, hUG hu⟩
    have hconj_blk : uG' * k.1 * uG'⁻¹ ∈ K_blk := hKblk_norm uG' k
    have hconj_fix : (⟨uG' * k.1 * uG'⁻¹, hconj_blk⟩ : K_blk) ∈ K i := by
      intro y hy
      have hu_inv_blk : blockPermOf B u⁻¹ i = ⟨0, Nat.zero_lt_succ _⟩ := by
        have hm : φ_blk uG'⁻¹ * φ_blk uG' = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        have h0 : (φ_blk uG'⁻¹) ((φ_blk uG') ⟨0, Nat.zero_lt_succ _⟩) = ⟨0, Nat.zero_lt_succ _⟩ := by
          rw [← Perm.mul_apply]
          exact congrFun (congrArg DFunLike.coe hm) ⟨0, Nat.zero_lt_succ _⟩
        have h1 : (φ_blk uG'⁻¹) = blockPermOf B u⁻¹ := rfl
        have h2 : φ_blk uG' = blockPermOf B u := rfl
        rw [h1, h2, hui] at h0
        exact h0
      have hy0 : u⁻¹ y ∈ b0 := by
        have hmem := blockPermOf_pts_spec hB hGpts (G'.inv_mem (hUG hu)) i y hy
        have hB_eq_idx : (b0 :: rest)[blockPermOf (b0 :: rest) u⁻¹ i] = b0 := by
          dsimp only [B] at hu_inv_blk; simp [hu_inv_blk]
        exact hB_eq_idx ▸ hmem
      have hkx := hk_mem (u⁻¹ y) hy0
      change (u * k.1.1 * u⁻¹) y = y
      simp only [Perm.mul_apply, hkx]
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    refine ⟨_, hconj_fix, ?_⟩
    change QuotientGroup.mk' (U.subgroupOf G') (uG' * k.1 * uG'⁻¹) = q
    have hu_ker : QuotientGroup.mk' (U.subgroupOf G') uG' = 1 := (QuotientGroup.eq_one_iff uG').2 hu
    rw [map_mul, map_mul, map_inv, hu_ker, one_mul, inv_one, mul_one]
    exact hk_eq
  exact ⟨rest.length + 1, derivedSeries_eq_bot_of_surj_derived1_normal rest.length K hK_norm φ hinf hsurj⟩

end SolvabilityBridges

/-! ## 5. Subcase 4b `W' = Stab_{G'}(T_U)` membership, index drop, and `prodShiftSLP` separation -/

section Subcase4bBridge

/-- Computable membership test for `W' = Stab_{G'}(T_U)` in Subcase 4b (`Full_B_Algorithm.md` §3.2 Thm 3.1):
tests `∀ p ∈ orbU, slpVal ℓ (w'₁.relabel (g * p.2)) = slpVal ℓ (w'₁.relabel q.2)` where `q ∈ orbU`
corresponds to `j = blockPermOf B (g * p.2) 0`. -/
def subcase4bMemW'P (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : List (List (Fin f.natDegree))) (orbU : List (Fin B.length × Perm (Fin f.natDegree)))
    (w'₁ : SLP f.natDegree) (g : Perm (Fin f.natDegree)) : GProg Bool :=
  if hB : 0 < B.length then
    let idx0 : Fin B.length := ⟨0, hB⟩
    invAllMP (fun p => do
      let j := blockPermOf B (g * p.2) idx0
      match orbU.find? (fun q => q.1 == j) with
      | none => pure false
      | some q => do
        let diff ← sepPairsRelabelP f a (B.length * M) w'₁ [(g * p.2, q.2)]
        pure (!diff)) orbU
  else pure false

#assert_computable GaloisGroups.E2E.Primitive.subcase4bMemW'P

theorem cost_subcase4bMemW'P_le {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (B : List (List (Fin f.natDegree))) (orbU : List (Fin B.length × Perm (Fin f.natDegree)))
      (w'₁ : SLP f.natDegree) (g : Perm (Fin f.natDegree)),
      (subcase4bMemW'P f a M B orbU w'₁ g).cost O ≤
        K * (B.length * M + w'₁.size + w'₁.deg + orbU.length + inSize f a + 2) ^ K := by
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let C : ℕ := Ksp * 4 ^ Ksp + Ksp + 4
  refine ⟨C, fun f a M B orbU w'₁ g => ?_⟩
  set X := B.length * M + w'₁.size + w'₁.deg + orbU.length + inSize f a + 2
  have hX1 : 1 ≤ X := by omega
  dsimp only [subcase4bMemW'P]
  split_ifs with hB
  · let idx0 : Fin B.length := ⟨0, hB⟩
    have hper : ∀ p : Fin B.length × Perm (Fin f.natDegree),
        Prog.cost O (do
          let j := blockPermOf B (g * p.2) idx0
          match orbU.find? (fun q => q.1 == j) with
          | none => pure false
          | some q => do
            let diff ← sepPairsRelabelP f a (B.length * M) w'₁ [(g * p.2, q.2)]
            pure (!diff)) ≤ Ksp * 4 ^ Ksp * X ^ Ksp := by
      intro p
      dsimp only
      cases orbU.find? (fun q => q.1 == blockPermOf B (g * p.2) idx0) with
      | none => rw [Prog.cost_pure']; exact Nat.zero_le _
      | some q =>
        rw [Prog.cost_bind, Prog.cost_pure', add_zero]
        have harg : B.length * M + slpMeasure w'₁ +
            ([(g * p.2, q.2)] : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))).length +
            inSize f a + 2 ≤ 4 * X := by
          unfold slpMeasure
          simp only [List.length_singleton]
          omega
        calc (sepPairsRelabelP f a (B.length * M) w'₁ [(g * p.2, q.2)]).cost O
            ≤ Ksp * (B.length * M + slpMeasure w'₁ + 1 + inSize f a + 2) ^ Ksp :=
              hKsp f a (B.length * M) w'₁ [(g * p.2, q.2)]
          _ ≤ Ksp * (4 * X) ^ Ksp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ksp)
          _ = Ksp * 4 ^ Ksp * X ^ Ksp := by rw [mul_pow]; ring
    have hinv := cost_invAllMP_le O _ (Ksp * 4 ^ Ksp * X ^ Ksp) hper orbU
    have hpow : X ^ (Ksp + 1) ≤ X ^ C := Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega)
    calc _ ≤ orbU.length * (Ksp * 4 ^ Ksp * X ^ Ksp) := hinv
      _ ≤ X * (Ksp * 4 ^ Ksp * X ^ Ksp) := Nat.mul_le_mul_right _ (by omega)
      _ = (Ksp * 4 ^ Ksp) * X ^ (Ksp + 1) := by rw [pow_succ']; ring
      _ ≤ (Ksp * 4 ^ Ksp) * X ^ C := Nat.mul_le_mul_left _ hpow
      _ ≤ C * X ^ C := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  · rw [Prog.cost_pure']; exact Nat.zero_le _

theorem relIndex_le_length_of_isLeftTransversal {n : ℕ} {A K : Subgroup (Perm (Fin n))}
    (_hKA : K ≤ A) {ts : List (Perm (Fin n))} (htr : IsLeftTransversal A K ts) :
    K.relIndex A ≤ ts.length := by
  let f : Fin ts.length → A ⧸ K.subgroupOf A := fun i =>
    QuotientGroup.mk ⟨ts[i], htr.1 _ (List.getElem_mem _)⟩
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk_surjective (s := K.subgroupOf A) q
    obtain ⟨t, ht, hta⟩ := htr.2.2.2 a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    refine ⟨⟨i, hi⟩, ?_⟩
    rw [QuotientGroup.eq]
    exact hta
  change (K.subgroupOf A).index ≤ ts.length
  rw [Subgroup.index_eq_card]
  simpa [Fintype.card_fin] using Nat.card_le_card_of_surjective f hsurj

theorem orbU_length_eq_and_pairs {n : ℕ} {B : List (List (Fin n))}
    {orbU : List (Fin B.length × Perm (Fin n))}
    (horbU_nd : (orbU.map Prod.fst).Nodup)
    (horbU_cov : ∀ i : Fin B.length, ∃ p ∈ orbU, p.1 = i) :
    orbU.length = B.length ∧ ∀ (p : Fin B.length × Perm (Fin n)), p ∈ orbU →
      orbU.find? (fun q => q.1 == p.1) = some p := by
  have hlen : orbU.length = B.length := by
    have hperm : (orbU.map Prod.fst).Perm (List.finRange B.length) :=
      List.perm_of_nodup_nodup_toFinset_eq horbU_nd (List.nodup_finRange B.length) (by
        ext i; simp only [List.mem_toFinset, List.mem_finRange, iff_true, List.mem_map]
        obtain ⟨p, hp, rfl⟩ := horbU_cov i
        exact ⟨p, hp, rfl⟩)
    simpa [List.length_map, List.length_finRange] using hperm.length_eq
  refine ⟨hlen, fun p hp => ?_⟩
  cases hf : orbU.find? (fun q => q.1 == p.1) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.1 hf p hp
    simp at hnone
  | some q =>
    have hq_mem := List.mem_of_find?_eq_some hf
    have hq_eq : q.1 = p.1 := by simpa using List.find?_some hf
    obtain ⟨iq, hiq, hqi⟩ := List.mem_iff_getElem.1 hq_mem
    obtain ⟨ip, hip, hpi⟩ := List.mem_iff_getElem.1 hp
    have heq_idx : iq = ip := by
      have hfst : (orbU.map Prod.fst)[iq]'(by simp [hiq]) = (orbU.map Prod.fst)[ip]'(by simp [hip]) := by
        simp [hqi, hpi, hq_eq]
      exact horbU_nd.getElem_inj_iff.1 hfst
    subst heq_idx
    rw [hqi] at hpi
    rw [hpi]

end Subcase4bBridge

end GaloisGroups.E2E.Primitive
