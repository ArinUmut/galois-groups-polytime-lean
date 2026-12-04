import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCaseIIIVdm

/-!
# Case III Subcase Proofs for `GiantCoreTree` (`O2_GiantCoreTree.md` Theorem 2.4)

This module proves the modular Case III helper lemmas and subcase specifications:
1. `treePotentialList_eq_fin_prod`, `list_map_prod_eq_fin_prod`, `child_pot_eq_of_rep`:
   tree-potential product and conjugacy helpers.
2. `caseIII_transport_tree_spec`: validity, leaf-set preservation, and induced top permutation
   for the transported tree `T' = .node (List.ofFn fun j => out0.tree.map (blockReps j))`.
3. `caseIII_subcase1_spec`: Subcase III.1 (`m = 1`, `out0.zSLP = none`).
4. `caseIII_subcase2_W_spec` & `caseIII_subcase2_zW_spec`: Subcase III.2 (`m ≥ 2`) construction
   and bounds for `W` and the shifted product SLP `zW`.
5. `caseIII_subcase2_combine_spec`: Subcase III.2 combination of `zW` with the second recursive
   call `outW`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section CaseIIISub

variable {O : GOracle}

/-- Helper: `treePotentialList B l` equals the `Fintype` product over `Fin l.length`. -/
theorem treePotentialList_eq_fin_prod {n : ℕ} (B : Subgroup (Perm (Fin n)))
    (l : List (RootTree n)) :
    treePotentialList B l = ∏ i : Fin l.length, treePotential (B ⊓ autTree l[i]) l[i] := by
  induction l with
  | nil => simp [treePotentialList]
  | cons c tl ih =>
    change treePotentialList B (c :: tl) =
      ∏ i : Fin (tl.length + 1), treePotential (B ⊓ autTree (c :: tl)[i]) (c :: tl)[i]
    rw [Fin.prod_univ_succ]
    simp only [treePotentialList, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, ih]

/-- Helper: `(l.map fn).prod` equals the `Fintype` product over `Fin l.length`. -/
theorem list_map_prod_eq_fin_prod {α R : Type*} [CommMonoid R] (l : List α) (fn : α → R) :
    (l.map fn).prod = ∏ i : Fin l.length, fn l[i] := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    change (List.map fn (x :: tl)).prod = ∏ i : Fin (tl.length + 1), fn (x :: tl)[i]
    rw [Fin.prod_univ_succ]
    simp only [List.map_cons, List.prod_cons, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, ih]

/-- Helper: if `g ∈ G` maps `T₁` to `T₂`, then
`treePotential (G ⊓ autTree T₂) T₂ = treePotential (G ⊓ autTree T₁) T₁`. -/
theorem child_pot_eq_of_rep {n : ℕ} {G : Subgroup (Perm (Fin n))} {g : Perm (Fin n)}
    {T₁ T₂ : RootTree n} (hV₁ : T₁.Valid) (hV₂ : T₂.Valid) (hg : g ∈ G) (hmt : TreeMapsTo g T₁ T₂) :
    treePotential (G ⊓ autTree T₂) T₂ = treePotential (G ⊓ autTree T₁) T₁ := by
  have hconj : G ⊓ autTree T₂ = (G ⊓ autTree T₁).map (MulAut.conj g).toMonoidHom := by
    ext x; constructor
    · rintro ⟨hxG, hxmt⟩
      refine ⟨g⁻¹ * x * g, ⟨G.mul_mem (G.mul_mem (G.inv_mem hg) hxG) hg, ?_⟩,
        by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
      have hcomp := treeMapsTo_comp (treeMapsTo_comp hmt hxmt) (treeMapsTo_symm hmt)
      have hp : g⁻¹ * (x * g) = g⁻¹ * x * g := by group
      rw [hp] at hcomp; exact hcomp
    · rintro ⟨a, ⟨haG, hamt⟩, rfl⟩
      refine ⟨G.mul_mem (G.mul_mem hg haG) (G.inv_mem hg), ?_⟩
      have hcomp := treeMapsTo_comp (treeMapsTo_comp (treeMapsTo_symm hmt) hamt) hmt
      have hp : g * (a * g⁻¹) = g * a * g⁻¹ := by group
      rw [hp] at hcomp; exact hcomp
  rw [hconj]
  exact treePotential_eq_of_treeMapsTo hV₁ hV₂ hmt inf_le_right

/-- Transported tree `T' = .node (List.ofFn fun j => out0.tree.map (blockReps j))` preserves
validity, leaf sets on every child and on the root, and the induced top permutation on `E`. -/
theorem caseIII_transport_tree_spec {n : ℕ} {cs : List (RootTree n)}
    (hVnode : (RootTree.node cs).Valid) (hch : ∀ c ∈ cs, c.Valid)
    (hnd : (RootTree.node cs).leaves.Nodup) (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {E : Subgroup (Perm (Fin n))} (hEaut : InAutTree E (.node cs))
    (blockReps : Fin cs.length → Perm (Fin n))
    (hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j])
    {T0 : RootTree n} (hT0_valid : T0.Valid)
    (hT0_leaves : ∀ x, x ∈ T0.leaves ↔ x ∈ cs[0].leaves) :
    let T' : RootTree n := .node (List.ofFn fun j : Fin cs.length => T0.map (blockReps j))
    (∀ (j : Fin cs.length) (x : Fin n), x ∈ (T0.map (blockReps j)).leaves ↔ x ∈ cs[j].leaves) ∧
    T'.Valid ∧
    (∀ x, x ∈ T'.leaves ↔ x ∈ (RootTree.node cs).leaves) ∧
    (∀ g ∈ E, g ∈ autTree T' →
      topPermOfTree (List.ofFn fun j : Fin cs.length => T0.map (blockReps j)) g =
        (finCongr List.length_ofFn).symm.permCongr (topPermOfTree cs g)) := by
  intro T'
  have hTj_leaves : ∀ (j : Fin cs.length) (x : Fin n),
      x ∈ (T0.map (blockReps j)).leaves ↔ x ∈ cs[j].leaves := fun j x => by
    rw [RootTree.leaves_map, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (treeMapsTo_leaves_iff (hReps_mt j) y).1 ((hT0_leaves y).1 hy)
    · intro hx
      refine ⟨(blockReps j)⁻¹ x, (hT0_leaves _).2
        ((treeMapsTo_leaves_iff (hReps_mt j) _).2 (by simpa using hx)), by simp⟩
  have hT'_valid : T'.Valid := by
    refine RootTree.Valid.node (by simp; omega) (fun c hc => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hc; exact RootTree.valid_map _ hT0_valid) ?_
    have aux : ∀ l : List (Fin cs.length), l.Nodup →
        (RootTree.leavesList (l.map fun j => T0.map (blockReps j))).Nodup := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.leavesList]
      | cons j tl ih =>
        intro hl; obtain ⟨hj, htl⟩ := List.nodup_cons.1 hl
        simp only [List.map_cons, RootTree.leavesList, List.nodup_append]
        refine ⟨RootTree.leaves_nodup_of_valid (RootTree.valid_map _ hT0_valid), ih htl,
          fun x hx y hy hxy => ?_⟩
        subst hxy
        have hxj : x ∈ cs[j].leaves := (hTj_leaves j x).1 hx
        rw [RootTree.leavesList_eq_flatMap, List.mem_flatMap] at hy
        obtain ⟨_, hc', hxc'⟩ := hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc'
        exact RootTree.leaves_disjoint_of_valid hnd (fun (h : j = k) => hj (h ▸ hk)) hxj ((hTj_leaves k x).1 hxc')
    have hofFn : (List.ofFn fun j : Fin cs.length => T0.map (blockReps j)) =
        (List.finRange cs.length).map fun j => T0.map (blockReps j) := by
      apply List.ext_getElem (by simp); intro j hj1 hj2; simp
    change (RootTree.leavesList (List.ofFn fun j : Fin cs.length => T0.map (blockReps j))).Nodup
    rw [hofFn]; exact aux _ (List.nodup_finRange cs.length)
  have hT'_leaves : ∀ x, x ∈ T'.leaves ↔ x ∈ (RootTree.node cs).leaves := fun x => by
    simp only [T', RootTree.leaves, RootTree.leavesList_eq_flatMap, List.mem_flatMap, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, hxj⟩; exact ⟨cs[j], List.getElem_mem _, (hTj_leaves j x).1 hxj⟩
    · rintro ⟨c, hc, hxc⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
      exact ⟨T0.map (blockReps ⟨j, hj⟩), ⟨⟨j, hj⟩, rfl⟩, (hTj_leaves ⟨j, hj⟩ x).2 hxc⟩
  have htop_T'_eq : ∀ g ∈ E, g ∈ autTree T' →
      topPermOfTree (List.ofFn fun j : Fin cs.length => T0.map (blockReps j)) g =
        (finCongr List.length_ofFn).symm.permCongr (topPermOfTree cs g) := by
    intro g hgE hgT'
    have hsp := topPermOfTree_spec hT'_valid hgT'
    ext j
    by_contra hne
    have hne' : (topPermOfTree (List.ofFn fun j : Fin cs.length => T0.map (blockReps j)) g j).1 ≠
        ((finCongr List.length_ofFn).symm.permCongr (topPermOfTree cs g) j).1 := hne
    let j0 : Fin cs.length := finCongr List.length_ofFn j
    let k1 : Fin cs.length :=
      finCongr List.length_ofFn (topPermOfTree (List.ofFn fun j : Fin cs.length => T0.map (blockReps j)) g j)
    let k2 : Fin cs.length := topPermOfTree cs g j0
    have hk_ne : k1 ≠ k2 := fun h => hne' (by
      simpa [k1, k2, j0, Equiv.permCongr_apply] using congrArg (Fin.val : Fin cs.length → ℕ) h)
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cs[j0].leaves
      (RootTree.leaves_ne_nil_of_valid (hch cs[j0] (List.getElem_mem _)))
    have hx' : x ∈ (List.ofFn fun j : Fin cs.length => T0.map (blockReps j))[j].leaves := by
      simp only [Fin.getElem_fin, List.getElem_ofFn,
        show ∀ h, (⟨j.1, h⟩ : Fin cs.length) = j0 from fun _ => Fin.ext rfl]
      exact (hTj_leaves j0 x).2 hx
    have hgx1 : g x ∈ cs[k1].leaves := by
      have h1 := (treeMapsTo_leaves_iff (hsp j) x).1 hx'
      simp only [Fin.getElem_fin, List.getElem_ofFn,
        show ∀ h, (⟨(topPermOfTree (List.ofFn fun j : Fin cs.length => T0.map (blockReps j)) g j).1, h⟩ :
          Fin cs.length) = k1 from fun _ => Fin.ext rfl] at h1
      exact (hTj_leaves k1 (g x)).1 h1
    have hgx2 : g x ∈ cs[k2].leaves := (treeMapsTo_leaves_iff (topPermOfTree_spec hVnode (hEaut hgE) j0) x).1 hx
    exact RootTree.leaves_disjoint_of_valid hnd hk_ne hgx1 hgx2
  exact ⟨hTj_leaves, hT'_valid, hT'_leaves, htop_T'_eq⟩

/-- Subcase III.1 (`m = 1`, `out0.zSLP = none`): `E` preserves `T'`, satisfies
`InPStar (E ⧸ (E ⊓ fixKer (.node cs)).subgroupOf E)` via `inPStar_subcaseIII1`, and conserves
potential. -/
theorem caseIII_subcase1_spec
    {f : ℤ[X]} {ℓ : Labelling f} {cs : List (RootTree f.natDegree)}
    (hVnode : (RootTree.node cs).Valid) (hch : ∀ c ∈ cs, c.Valid)
    (hnd : (RootTree.node cs).leaves.Nodup) (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {A E H₁ : Subgroup (Perm (Fin f.natDegree))}
    {eGens : List (Perm (Fin f.natDegree))}
    (heGens_eq : genGroup eGens = E) (heGens_len : eGens.length ≤ f.natDegree * f.natDegree)
    (hEaut : InAutTree E (.node cs))
    (hE_iff : ∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1)
    (hE_top : ∀ σ : Perm (Fin cs.length), (∃ e ∈ E, topPermOfTree cs e = σ) ↔ σ ∈ alternatingGroup (Fin cs.length))
    (hH1_eq : H₁ = E ⊓ autTree cs[0])
    (blockReps : Fin cs.length → Perm (Fin f.natDegree))
    (hReps_spec : ∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    (hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j])
    (hpot_E_node : treePotential E (.node cs) = 2 ^ (3 * cs.length - 5) * (treePotential H₁ cs[0]) ^ cs.length)
    {out0 : GiantCoreOut f.natDegree} (hout0 : GiantCoreRecSpec f ℓ H₁ cs[0] out0)
    (hout0Z : out0.zSLP = none)
    (hTj_leaves : ∀ (j : Fin cs.length) (x : Fin f.natDegree),
      x ∈ (out0.tree.map (blockReps j)).leaves ↔ x ∈ cs[j].leaves)
    (hT'_valid : (RootTree.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))).Valid)
    (hT'_leaves : ∀ x, x ∈ (RootTree.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))).leaves ↔
      x ∈ (RootTree.node cs).leaves)
    (htop_T'_eq : ∀ g ∈ E, g ∈ autTree (.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))) →
      topPermOfTree (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j)) g =
        (finCongr List.length_ofFn).symm.permCongr (topPermOfTree cs g)) :
    let T' : RootTree f.natDegree := .node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))
    GiantCoreRecSpec f ℓ E (.node cs) ⟨eGens, [1], none, T'⟩ := by
  intro T'
  set U₀ := genGroup out0.uGens
  have hU0_eq : U₀ = H₁ := hout0.zSLP_none_iff.1 hout0Z
  have hE_aut_T' : InAutTree E T' := by
    refine subcaseIII2_tree_transport out0.tree blockReps E (topPermOfTree cs) fun e he j => ?_
    have hconj : (blockReps (topPermOfTree cs e j))⁻¹ * e * blockReps j ∈ H₁ := by
      rw [hH1_eq]
      have hmemE := E.mul_mem (E.mul_mem (E.inv_mem (hReps_spec (topPermOfTree cs e j)).1) he) (hReps_spec j).1
      refine ⟨hmemE, ?_⟩
      have h1 := topPermOfTree_spec hVnode (hEaut he) j
      have h2 := treeMapsTo_comp (hReps_mt j) h1
      have h3 := treeMapsTo_comp h2 (treeMapsTo_symm (hReps_mt (topPermOfTree cs e j)))
      have hp : (blockReps (topPermOfTree cs e j))⁻¹ * (e * blockReps j) =
          (blockReps (topPermOfTree cs e j))⁻¹ * e * blockReps j := by group
      rw [hp] at h3; exact h3
    have hconj' : (blockReps (topPermOfTree cs e j))⁻¹ * e * blockReps j ∈ U₀ := hU0_eq.symm ▸ hconj
    exact hout0.inAutTree hconj'
  have hpot_T' : treePotential E T' ≤ treePotential E (.node cs) := by
    have hphi_T' : phi (nodeActionOf E (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))) cs.length ≤
        2 ^ (3 * cs.length - 5) := by
      unfold nodeActionOf
      split_ifs with h1 h2
      · exact Nat.one_le_pow _ _ (by norm_num)
      · exfalso
        obtain ⟨e, he, heswap⟩ := h2 ((finCongr List.length_ofFn).symm.permCongr
          (Equiv.swap ⟨0, h0⟩ ⟨1, by omega⟩))
        rw [htop_T'_eq e he (hE_aut_T' he)] at heswap
        have hsw := (finCongr List.length_ofFn).symm.permCongr.injective heswap
        have hs1 := ((hE_iff e).1 he).2
        rw [hsw, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])] at hs1
        exact absurd hs1 (by decide)
      · exact le_rfl
    have hch_T' : ∀ j : Fin cs.length,
        treePotential (E ⊓ autTree (out0.tree.map (blockReps j))) (out0.tree.map (blockReps j)) ≤
          treePotential H₁ cs[0] := fun j => by
      have hsub : E ⊓ autTree (out0.tree.map (blockReps j)) ≤
          H₁.map (MulAut.conj (blockReps j)).toMonoidHom := by
        rintro x ⟨hxE, hxmt⟩
        refine ⟨(blockReps j)⁻¹ * x * blockReps j, ?_, by
          change blockReps j * ((blockReps j)⁻¹ * x * blockReps j) * (blockReps j)⁻¹ = x; group⟩
        rw [hH1_eq]
        refine ⟨E.mul_mem (E.mul_mem (E.inv_mem (hReps_spec j).1) hxE) (hReps_spec j).1, ?_⟩
        have htop_j : topPermOfTree cs x j = j := by
          by_contra hne
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil cs[j].leaves
            (RootTree.leaves_ne_nil_of_valid (hch cs[j] (List.getElem_mem _)))
          have hxy1 : x y ∈ cs[j].leaves :=
            (hTj_leaves j (x y)).1 ((treeMapsTo_leaves_iff hxmt y).1 ((hTj_leaves j y).2 hy))
          have hxy2 : x y ∈ cs[topPermOfTree cs x j].leaves :=
            (treeMapsTo_leaves_iff (topPermOfTree_spec hVnode (hEaut hxE) j) y).1 hy
          exact RootTree.leaves_disjoint_of_valid hnd hne hxy2 hxy1
        have hsp := topPermOfTree_spec hVnode (hEaut hxE) j
        have hcs : cs[topPermOfTree cs x j] = cs[j] := congrArg (fun idx => cs[idx]) htop_j
        have hcomp := treeMapsTo_comp (treeMapsTo_comp (hReps_mt j) (hcs ▸ hsp)) (treeMapsTo_symm (hReps_mt j))
        have hp : (blockReps j)⁻¹ * (x * blockReps j) = (blockReps j)⁻¹ * x * blockReps j := by group
        rw [hp] at hcomp; exact hcomp
      have h1 := treePotential_mono hsub (out0.tree.map (blockReps j))
      rw [treePotential_conj H₁ (blockReps j) hout0.tree_valid (hU0_eq ▸ hout0.inAutTree)] at h1
      have h2 : treePotential H₁ out0.tree ≤ treePotential H₁ cs[0] := by
        have hpc := hout0.pot_conserve
        rw [show genGroup out0.uGens = H₁ from hU0_eq, Subgroup.relIndex_self, one_mul] at hpc
        exact hpc
      exact h1.trans h2
    rw [hpot_E_node, treePotential, List.length_ofFn, treePotentialList_eq_fin_prod]
    refine Nat.mul_le_mul hphi_T' ?_
    calc ∏ i : Fin (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j)).length,
          treePotential (E ⊓ autTree (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))[i])
            (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))[i]
        = ∏ j : Fin cs.length, treePotential (E ⊓ autTree (out0.tree.map (blockReps j)))
            (out0.tree.map (blockReps j)) := by
          refine Fintype.prod_equiv (finCongr List.length_ofFn) _ _ fun i => ?_
          simp only [Fin.getElem_fin, List.getElem_ofFn, finCongr_apply]; rfl
      _ ≤ ∏ _ : Fin cs.length, treePotential H₁ cs[0] := Finset.prod_le_prod fun j _ => hch_T' j
      _ = (treePotential H₁ cs[0]) ^ cs.length := by simp
  have hH1_pstar :
      letI : (((E ⊓ autTree cs[0]) ⊓ fixKer cs[0]).subgroupOf (E ⊓ autTree cs[0])).Normal :=
        fixKer_subgroupOf_normal inf_le_right
      InPStar (↥(E ⊓ autTree cs[0]) ⧸ ((E ⊓ autTree cs[0]) ⊓ fixKer cs[0]).subgroupOf (E ⊓ autTree cs[0])) := by
    have hP := hout0.inPStar_quot
    dsimp only at hP
    have : ((U₀ ⊓ fixKer cs[0]).subgroupOf U₀).Normal := by
      rw [← fixKer_eq_of_leaves_iff hout0.tree_leaves_iff]
      exact fixKer_subgroupOf_normal hout0.inAutTree
    have : (((E ⊓ autTree cs[0]) ⊓ fixKer cs[0]).subgroupOf (E ⊓ autTree cs[0])).Normal :=
      fixKer_subgroupOf_normal inf_le_right
    exact inPStar_quot_group_congr (hU0_eq.trans hH1_eq)
      (congrArg (· ⊓ fixKer cs[0]) (hU0_eq.trans hH1_eq)) hP
  have hE_pstar := inPStar_subcaseIII1 hVnode hd5 h0 hEaut hE_top blockReps
    (fun j => (hReps_spec j).1) (fun j => (hReps_spec j).2) hH1_pstar
  refine ⟨heGens_eq.le, heGens_eq.symm ▸ inf_le_left, heGens_len, hT'_valid, hT'_leaves,
    heGens_eq.symm ▸ hE_aut_T', ?_, heGens_eq.symm ▸ isLeftTransversal_self E, rfl,
    by rw [heGens_eq, Subgroup.relIndex_self, one_mul]; exact hpot_T',
    ⟨fun _ => heGens_eq, fun _ => rfl⟩, fun _ h => by cases h⟩
  dsimp only
  have : ((genGroup eGens ⊓ fixKer (.node cs)).subgroupOf (genGroup eGens)).Normal :=
    fixKer_subgroupOf_normal (heGens_eq.symm ▸ hEaut)
  have : ((E ⊓ fixKer (.node cs)).subgroupOf E).Normal := fixKer_subgroupOf_normal hEaut
  exact inPStar_quot_group_congr heGens_eq.symm (congrArg (· ⊓ fixKer (.node cs)) heGens_eq.symm) hE_pstar

/-- Subcase III.2 Stage 1a: transversal stabilizer `W`, coset transversal `wC`, and potential/fuel bounds. -/
theorem caseIII_subcase2_W_spec (O : GOracle)
    {f : ℤ[X]} {ℓ : Labelling f} {M : ℕ} {cs : List (RootTree f.natDegree)}
    (hVnode : (RootTree.node cs).Valid) (hch : ∀ c ∈ cs, c.Valid)
    (hnd : (RootTree.node cs).leaves.Nodup) (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {A E H₁ : Subgroup (Perm (Fin f.natDegree))}
    {eGens : List (Perm (Fin f.natDegree))}
    (heGens_eq : genGroup eGens = E) (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hE_le_A : E ≤ A) (hE_idx_pos : 1 ≤ E.relIndex A)
    (hE_iff : ∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1)
    (hH1_eq : H₁ = E ⊓ autTree cs[0])
    (blockReps : Fin cs.length → Perm (Fin f.natDegree))
    (hReps_spec : ∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    (hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j])
    (hbr0 : blockReps ⟨0, h0⟩ = 1)
    (hpot_E_node : treePotential E (.node cs) = 2 ^ (3 * cs.length - 5) * (treePotential H₁ cs[0]) ^ cs.length)
    (hpot_E_le_A : E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs))
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    {out0 : GiantCoreOut f.natDegree} (hout0 : GiantCoreRecSpec f ℓ H₁ cs[0] out0)
    {z0 : SLP f.natDegree} (hout0Z : out0.zSLP = some z0)
    (hTj_leaves : ∀ (j : Fin cs.length) (x : Fin f.natDegree),
      x ∈ (out0.tree.map (blockReps j)).leaves ↔ x ∈ cs[j].leaves)
    (hT'_valid : (RootTree.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))).Valid)
    (hT'_leaves : ∀ x, x ∈ (RootTree.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))).leaves ↔
      x ∈ (RootTree.node cs).leaves)
    (htop_T'_eq : ∀ g ∈ E, g ∈ autTree (.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))) →
      topPermOfTree (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j)) g =
        (finCongr List.length_ofFn).symm.permCongr (topPermOfTree cs g)) :
    let n := f.natDegree
    let d := cs.length
    let T' : RootTree n := .node (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))
    let u0Chain := (stabChainP n out0.uGens).run O
    let wRes := (transversalStabP n cs blockReps u0Chain out0.cosets eGens).run O
    let wG := wRes.1
    let wC := wRes.2.map Prod.snd
    let W := genGroup wG
    W ≤ E ∧ wG.length ≤ n * n ∧
    IsLeftTransversal E W wC ∧ wC.head? = some 1 ∧
    (∀ g, g ∈ W ↔ g ∈ E ∧ ∀ j : Fin d, (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∈ genGroup out0.uGens) ∧
    (∀ g ∈ E, ∀ j : Fin d, (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∈ H₁) ∧
    InAutTree W T' ∧ W.relIndex E * treePotential W T' ≤ treePotential E (.node cs) ∧
    d * (potLog H₁ cs[0] - potLog (genGroup out0.uGens) out0.tree) ≤ potLog E (.node cs) - potLog W T' ∧
    5 ≤ potLog E (.node cs) - potLog W T' ∧
    fuelMeasure W T' < fuelMeasure A (.node cs) ∧
    W.relIndex (GalLab f ℓ) * treePotential W T' ≤ M ∧
    W ≠ E ∧ (E ⊓ fixKer (.node cs) ≤ W) := by
  intro n d T' u0Chain wRes wG wC W
  have hEaut : InAutTree E (.node cs) := hE_le_A.trans hAaut
  have hH1_le_E : H₁ ≤ E := hH1_eq.le.trans inf_le_left
  have hH1_aut0 : InAutTree H₁ cs[0] := hH1_eq.le.trans inf_le_right
  set U₀ := genGroup out0.uGens
  have hU0_le_H1 : U₀ ≤ H₁ := hout0.u_le
  have hU0_ne_H1 : U₀ ≠ H₁ := fun h => by
    have h0' : out0.zSLP = none := hout0.zSLP_none_iff.2 h; rw [hout0Z] at h0'; cases h0'
  let m := out0.cosets.length
  have hm_eq : m = U₀.relIndex H₁ := isLeftTransversal_length_eq_relIndex hU0_le_H1 hout0.cosets_trans
  have hm2 : 2 ≤ m := by
    rw [hm_eq]; by_contra hlt; push Not at hlt
    have hpos : 0 < U₀.relIndex H₁ := relIndex_pos' U₀ H₁
    exact hU0_ne_H1 (eq_of_le_of_relIndex_eq_one hU0_le_H1 (by omega))
  have hm_pos : 0 < out0.cosets.length := by omega
  have hD0_pos : 1 ≤ potLog H₁ cs[0] - potLog U₀ out0.tree := by
    have h0' : 1 + potLog U₀ out0.tree ≤ potLog H₁ cs[0] :=
      potLog_sub_pos_of_ne hU0_le_H1 hU0_ne_H1 hout0.pot_conserve
    omega
  have hch_iff : ∀ g, memChain u0Chain g = true ↔ g ∈ U₀ := fun g => by
    rw [show u0Chain = stabChain n out0.uGens from run_stabChainP O n out0.uGens]
    exact memChain_iff (stabChain_spec n out0.uGens) g
  have htrAct := isLeftAction_transSelectAct hVnode hEaut h0 blockReps
    (fun j => (hReps_spec j).1) (fun j => (hReps_spec j).2) hch_iff
    (hH1_eq ▸ hout0.cosets_trans) (hH1_eq ▸ hU0_le_H1)
  have htrAct_e : IsLeftActionOn (genGroup eGens) (transSelectAct cs blockReps u0Chain out0.cosets) :=
    heGens_eq.symm ▸ htrAct.2
  have hfin_tr : ∃ S : Finset (List (Fin m)), S.card ≤ m ^ d ∧
      ∀ g ∈ genGroup eGens, transSelectAct cs blockReps u0Chain out0.cosets g (List.replicate d ⟨0, hm_pos⟩) ∈ S := by
    classical
    refine ⟨Finset.univ.image (fun fn : Fin d → Fin m => List.ofFn fn), ?_, fun g _ => ?_⟩
    · calc (Finset.univ.image (fun fn : Fin d → Fin m => List.ofFn fn)).card
          ≤ (Finset.univ : Finset (Fin d → Fin m)).card := Finset.card_image_le
        _ = m ^ d := by simp
    · simp only [transSelectAct, hm_pos, List.length_replicate, d, ↓reduceDIte, ↓reduceIte]
      refine Finset.mem_image.2 ⟨fun j' : Fin d =>
        cosetActionIdx u0Chain out0.cosets
          (normPerm ((blockReps j')⁻¹ * g * blockReps ((topPermOfTree cs g)⁻¹ j')))
          ((List.replicate d ⟨0, hm_pos⟩).getD ((topPermOfTree cs g)⁻¹ j').1 ⟨0, hm_pos⟩),
        Finset.mem_univ _, ?_⟩
      apply List.ext_getElem (by simp [d]); intro k hk1 hk2; simp [d]
  have hW_spec := actionStabP_spec O (Nat.one_le_pow d m hm_pos) htrAct_e hfin_tr
  have hW_head := actionStabP_cosets_head? O (transSelectAct cs blockReps u0Chain out0.cosets)
    eGens (List.replicate d ⟨0, hm_pos⟩) (m ^ d)
  have hwRes_eq : wRes = (actionStabP (transSelectAct cs blockReps u0Chain out0.cosets) eGens
      (List.replicate d ⟨0, hm_pos⟩) (m ^ d)).run O := by
    change (transversalStabP n cs blockReps u0Chain out0.cosets eGens).run O = _
    unfold transversalStabP
    rw [dite_eq_left hm_pos]
  have hW_eq : W = stabOfAct htrAct_e (List.replicate d ⟨0, hm_pos⟩) := by
    change genGroup wRes.1 = _; rw [hwRes_eq]; exact hW_spec.1
  have hW_le_E : W ≤ E := by rw [hW_eq, ← heGens_eq]; exact fun _ h => h.1
  have hW_le_A : W ≤ A := hW_le_E.trans hE_le_A
  have hW_len : wG.length ≤ n * n := by change wRes.1.length ≤ _; rw [hwRes_eq]; exact hW_spec.2.1
  have hW_tr : IsLeftTransversal E W wC := by
    have ht := hW_spec.2.2.2.2.2.2
    rw [← hW_spec.1, heGens_eq] at ht
    change IsLeftTransversal E (genGroup wRes.1) (wRes.2.map Prod.snd)
    rw [hwRes_eq]; exact ht
  have hW_head' : wC.head? = some 1 := by
    change (wRes.2.map Prod.snd).head? = some 1; rw [hwRes_eq]; exact hW_head
  have hW_idx_le : W.relIndex E ≤ m ^ d := by
    rw [← isLeftTransversal_length_eq_relIndex hW_le_E hW_tr]
    change (wRes.2.map Prod.snd).length ≤ m ^ d
    rw [List.length_map, hwRes_eq]; exact hW_spec.2.2.2.1
  have hu0_zero : out0.cosets[0]'hm_pos = 1 := by
    have hhd := hout0.cosets_head
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hm_pos] at hhd
    exact Option.some.inj hhd
  have hW_iff : ∀ g, g ∈ W ↔
      g ∈ E ∧ ∀ j : Fin d, (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∈ U₀ := by
    intro g
    rw [hW_eq]
    change (g ∈ genGroup eGens ∧ transSelectAct cs blockReps u0Chain out0.cosets g (List.replicate d ⟨0, hm_pos⟩) =
      List.replicate d ⟨0, hm_pos⟩) ↔ _
    rw [heGens_eq]
    refine and_congr_right fun hgE => ?_
    simp only [transSelectAct, hm_pos, List.length_replicate, d, ↓reduceDIte, ↓reduceIte]
    have hget_rep : ∀ k : Fin cs.length,
        (List.replicate cs.length (⟨0, hm_pos⟩ : Fin m)).getD k.1 ⟨0, hm_pos⟩ = ⟨0, hm_pos⟩ := by
      intro k; rw [List.getD_eq_getElem _ _ (by simp [k.isLt])]; simp
    constructor
    · intro hlist j
      let j' : Fin cs.length := topPermOfTree cs g j
      have hget := congrArg (fun l : List (Fin m) => l[j'.1]?) hlist
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [j'.isLt]), List.getElem_finRange] at hget
      simp only [Option.map_some, List.getElem?_replicate, j'.isLt, ↓reduceIte, Option.some.injEq,
        Fin.cast_mk, Fin.eta] at hget
      have hj_back : (topPermOfTree cs g)⁻¹ j' = j := by
        show (topPermOfTree cs g)⁻¹ (topPermOfTree cs g j) = j
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      rw [hj_back, hget_rep j, normPerm_eq] at hget
      have hmemH1 : (blockReps j')⁻¹ * g * blockReps j ∈ H₁ := hH1_eq.symm ▸ htrAct.1 g hgE j
      have hsp := cosetActionIdx_spec hch_iff hout0.cosets_trans hmemH1 ⟨0, hm_pos⟩
      simp only [hget] at hsp
      simpa [hu0_zero] using hsp
    · intro hall
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate, Fin.cast_mk]
      let j' : Fin cs.length := ⟨k, by simpa using hk1⟩
      let j : Fin cs.length := (topPermOfTree cs g)⁻¹ j'
      have hj' : topPermOfTree cs g j = j' := Equiv.apply_symm_apply _ j'
      have hU0 : (blockReps j')⁻¹ * g * blockReps j ∈ U₀ := hj' ▸ hall j
      have hmemH1 : (blockReps j')⁻¹ * g * blockReps j ∈ H₁ := hU0_le_H1 hU0
      change cosetActionIdx u0Chain out0.cosets
        (normPerm ((blockReps j')⁻¹ * g * blockReps j))
        ((List.replicate cs.length (⟨0, hm_pos⟩ : Fin m)).getD j.1 ⟨0, hm_pos⟩) = ⟨0, hm_pos⟩
      rw [hget_rep j, normPerm_eq]
      have hsp := cosetActionIdx_spec hch_iff hout0.cosets_trans hmemH1 ⟨0, hm_pos⟩
      have hdisj := hout0.cosets_trans.2.2.1
        out0.cosets[cosetActionIdx u0Chain out0.cosets ((blockReps j')⁻¹ * g * blockReps j) ⟨0, hm_pos⟩]
        (List.getElem_mem _) out0.cosets[0] (List.getElem_mem _) (by
          have h1 : (out0.cosets[cosetActionIdx u0Chain out0.cosets ((blockReps j')⁻¹ * g * blockReps j) ⟨0, hm_pos⟩])⁻¹ *
              out0.cosets[0] =
              ((out0.cosets[cosetActionIdx u0Chain out0.cosets ((blockReps j')⁻¹ * g * blockReps j) ⟨0, hm_pos⟩])⁻¹ *
                (((blockReps j')⁻¹ * g * blockReps j) * out0.cosets[0])) *
              (((blockReps j')⁻¹ * g * blockReps j))⁻¹ := by rw [hu0_zero]; group
          rw [h1]; exact U₀.mul_mem hsp (U₀.inv_mem hU0))
      exact (List.nodup_iff_injective_getElem.1 hout0.cosets_trans.2.1) hdisj
  have hW_aut_T' : InAutTree W T' :=
    subcaseIII2_tree_transport out0.tree blockReps W (topPermOfTree cs) fun w hw j =>
      hout0.inAutTree (((hW_iff w).1 hw).2 j)
  have hpot_W_T' : treePotential W T' ≤ 2 ^ (3 * d - 5) * (treePotential U₀ out0.tree) ^ d := by
    have hphi_W : phi (nodeActionOf W (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))) d ≤
        2 ^ (3 * d - 5) := by
      unfold nodeActionOf; split_ifs with h1 h2
      · exact Nat.one_le_pow _ _ (by norm_num)
      · exfalso
        obtain ⟨w, hw, hwswap⟩ := h2 ((finCongr List.length_ofFn).symm.permCongr
          (Equiv.swap ⟨0, h0⟩ ⟨1, by omega⟩))
        rw [htop_T'_eq w (hW_le_E hw) (hW_aut_T' hw)] at hwswap
        have hsw := (finCongr List.length_ofFn).symm.permCongr.injective hwswap
        have hs1 := ((hE_iff w).1 (hW_le_E hw)).2
        rw [hsw, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])] at hs1
        exact absurd hs1 (by decide)
      · exact le_rfl
    have hch_W : ∀ j : Fin d,
        treePotential (W ⊓ autTree (out0.tree.map (blockReps j))) (out0.tree.map (blockReps j)) ≤
          treePotential U₀ out0.tree := fun j => by
      have hsub : W ⊓ autTree (out0.tree.map (blockReps j)) ≤
          U₀.map (MulAut.conj (blockReps j)).toMonoidHom := by
        rintro x ⟨hxW, hxmt⟩
        have htop_j : topPermOfTree cs x j = j := by
          by_contra hne
          obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil cs[j].leaves
            (RootTree.leaves_ne_nil_of_valid (hch cs[j] (List.getElem_mem _)))
          have hxy1 : x y ∈ cs[j].leaves :=
            (hTj_leaves j (x y)).1 ((treeMapsTo_leaves_iff hxmt y).1 ((hTj_leaves j y).2 hy))
          have hxy2 : x y ∈ cs[topPermOfTree cs x j].leaves :=
            (treeMapsTo_leaves_iff (topPermOfTree_spec hVnode (hEaut (hW_le_E hxW)) j) y).1 hy
          exact RootTree.leaves_disjoint_of_valid hnd hne hxy2 hxy1
        refine ⟨(blockReps j)⁻¹ * x * blockReps j, ?_, by
          change blockReps j * ((blockReps j)⁻¹ * x * blockReps j) * (blockReps j)⁻¹ = x; group⟩
        simpa [htop_j] using ((hW_iff x).1 hxW).2 j
      have h1 := treePotential_mono hsub (out0.tree.map (blockReps j))
      rwa [treePotential_conj U₀ (blockReps j) hout0.tree_valid hout0.inAutTree] at h1
    rw [treePotential, List.length_ofFn, treePotentialList_eq_fin_prod]
    refine Nat.mul_le_mul hphi_W ?_
    calc ∏ i : Fin (List.ofFn fun j : Fin d => out0.tree.map (blockReps j)).length,
          treePotential (W ⊓ autTree (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))[i])
            (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))[i]
        = ∏ j : Fin d, treePotential (W ⊓ autTree (out0.tree.map (blockReps j)))
            (out0.tree.map (blockReps j)) := by
          refine Fintype.prod_equiv (finCongr List.length_ofFn) _ _ fun i => ?_
          simp only [Fin.getElem_fin, List.getElem_ofFn, finCongr_apply]; rfl
      _ ≤ ∏ _ : Fin d, treePotential U₀ out0.tree := Finset.prod_le_prod fun j _ => hch_W j
      _ = (treePotential U₀ out0.tree) ^ d := by simp
  have hpot_W_conserve : W.relIndex E * treePotential W T' ≤ treePotential E (.node cs) := by
    rw [hpot_E_node]
    calc W.relIndex E * treePotential W T'
        ≤ m ^ d * (2 ^ (3 * d - 5) * treePotential U₀ out0.tree ^ d) :=
          Nat.mul_le_mul hW_idx_le hpot_W_T'
      _ = 2 ^ (3 * d - 5) * (m * treePotential U₀ out0.tree) ^ d := by rw [mul_pow]; ring
      _ ≤ 2 ^ (3 * d - 5) * treePotential H₁ cs[0] ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm_eq ▸ hout0.pot_conserve) d)
  have hDW_ge : d * (potLog H₁ cs[0] - potLog U₀ out0.tree) ≤ potLog E (.node cs) - potLog W T' := by
    have h1 : 2 ^ (d * (potLog H₁ cs[0] - potLog U₀ out0.tree)) * treePotential W T' ≤
        treePotential E (.node cs) := by
      rw [hpot_E_node]
      have hpow : 2 ^ (d * (potLog H₁ cs[0] - potLog U₀ out0.tree)) * (treePotential U₀ out0.tree) ^ d =
          (treePotential H₁ cs[0]) ^ d := by
        rw [← two_pow_potLog U₀ out0.tree, ← two_pow_potLog H₁ cs[0], ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; zify [show potLog U₀ out0.tree ≤ potLog H₁ cs[0] by omega]; ring
      calc 2 ^ (d * (potLog H₁ cs[0] - potLog U₀ out0.tree)) * treePotential W T'
          ≤ 2 ^ (d * (potLog H₁ cs[0] - potLog U₀ out0.tree)) *
              (2 ^ (3 * d - 5) * treePotential U₀ out0.tree ^ d) := Nat.mul_le_mul_left _ hpot_W_T'
        _ = 2 ^ (3 * d - 5) * (2 ^ (d * (potLog H₁ cs[0] - potLog U₀ out0.tree)) *
              treePotential U₀ out0.tree ^ d) := by ring
        _ = 2 ^ (3 * d - 5) * treePotential H₁ cs[0] ^ d := by rw [hpow]
    have hadd := potLog_add_le_of_mul_le h1
    omega
  have hDW_pos : 5 ≤ potLog E (.node cs) - potLog W T' := by
    have h5 : 5 ≤ d * (potLog H₁ cs[0] - potLog U₀ out0.tree) := by nlinarith only [hd5, hD0_pos]
    omega
  have hW_fuel : fuelMeasure W T' < fuelMeasure A (.node cs) := by
    have hEA_log : potLog E (.node cs) ≤ potLog A (.node cs) :=
      potLog_le_iff.2 ((Nat.le_mul_of_pos_left _ hE_idx_pos).trans hpot_E_le_A)
    have hT'len : T'.leaves.length = (RootTree.node cs).leaves.length :=
      leaves_length_eq_of_valid_iff hT'_valid hVnode hT'_leaves
    unfold fuelMeasure; omega
  have hW_M : W.relIndex (GalLab f ℓ) * treePotential W T' ≤ M := by
    have h1 : W.relIndex A * treePotential W T' ≤ treePotential A (.node cs) := by
      have hmul := Subgroup.relIndex_mul_relIndex W E A hW_le_E hE_le_A
      calc W.relIndex A * treePotential W T'
          = E.relIndex A * (W.relIndex E * treePotential W T') := by rw [← hmul]; ring
        _ ≤ E.relIndex A * treePotential E (.node cs) := Nat.mul_le_mul_left _ hpot_W_conserve
        _ ≤ treePotential A (.node cs) := hpot_E_le_A
    have hmul := Subgroup.relIndex_mul_relIndex W A (GalLab f ℓ) hW_le_A hAG
    calc W.relIndex (GalLab f ℓ) * treePotential W T'
        = A.relIndex (GalLab f ℓ) * (W.relIndex A * treePotential W T') := by rw [← hmul]; ring
      _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ h1
      _ ≤ M := hM
  have hW_ne_E : W ≠ E := by
    intro hWE
    obtain ⟨c, hc_mem, hc_notU0⟩ : ∃ c ∈ out0.cosets, c ∉ U₀ := by
      have htail0 := isLeftTransversal_tail_spec hout0.cosets_trans hout0.cosets_head
      cases hco : out0.cosets with
      | nil => simp [m, hco] at hm2
      | cons t0 tl =>
        cases tl with
        | nil => simp [m, hco] at hm2
        | cons t1 tl' => exact ⟨t1, by simp, (htail0.1 t1 (by simp [hco])).2⟩
    have hcW : c ∈ W := hWE.symm ▸ hH1_le_E (hout0.cosets_trans.1 c hc_mem)
    have hfix0 : topPermOfTree cs c ⟨0, h0⟩ = ⟨0, h0⟩ := by
      have hcH1 : c ∈ H₁ := hout0.cosets_trans.1 c hc_mem
      have hsp := topPermOfTree_spec hVnode (hEaut (hH1_le_E hcH1)) ⟨0, h0⟩
      by_contra hne
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cs[0].leaves
        (RootTree.leaves_ne_nil_of_valid (hch cs[0] (List.getElem_mem _)))
      exact RootTree.leaves_disjoint_of_valid hnd hne
        ((treeMapsTo_leaves_iff hsp x).1 hx) ((treeMapsTo_leaves_iff (hH1_aut0 hcH1) x).1 hx)
    have hU0_conj := ((hW_iff c).1 hcW).2 ⟨0, h0⟩
    rw [hfix0, hbr0, inv_one, one_mul, mul_one] at hU0_conj
    exact hc_notU0 hU0_conj
  have hfixKer_W : E ⊓ fixKer (.node cs) ≤ W := by
    intro g ⟨hgE, hgfix⟩
    refine (hW_iff g).2 ⟨hgE, fun j => ?_⟩
    have htop1 : topPermOfTree cs g = 1 := topPermOfTree_unique hVnode fun i =>
      fixKer_le_autTree cs[i] fun x hx => hgfix x (by
        rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
        exact List.mem_flatMap.2 ⟨cs[i], List.getElem_mem _, hx⟩)
    rw [htop1, Perm.one_apply]
    have hmemH1 : (blockReps j)⁻¹ * g * blockReps j ∈ H₁ := by
      have := htrAct.1 g hgE j; rw [htop1, Perm.one_apply, ← hH1_eq] at this; exact this
    refine hout0.fixKer_le_u ⟨hmemH1, fun x hx => ?_⟩
    have hgx : blockReps j x ∈ (RootTree.node cs).leaves := by
      rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
      exact List.mem_flatMap.2 ⟨cs[j], List.getElem_mem _, (treeMapsTo_leaves_iff (hReps_mt j) x).1 hx⟩
    simp only [Perm.mul_apply, hgfix _ hgx]
    rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  exact ⟨hW_le_E, hW_len, hW_tr, hW_head', hW_iff, fun g hg j => hH1_eq.symm ▸ htrAct.1 g hg j,
    hW_aut_T', hpot_W_conserve, hDW_ge, hDW_pos, hW_fuel, hW_M, hW_ne_E, hfixKer_W⟩

/-- Subcase III.2 Stage 1b-i: cross-bucket shift `μ₀` and shifted child SLP `z0' = slpAddConstMul z0 s0 μ₀`. -/
private theorem caseIII_subcase2_z0'_spec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} {cs : List (RootTree f.natDegree)}
    (hVnode : (RootTree.node cs).Valid) (hch : ∀ c ∈ cs, c.Valid)
    (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {A E H₁ : Subgroup (Perm (Fin f.natDegree))}
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hE_le_A : E ≤ A) (hA_trans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hH1_eq : H₁ = E ⊓ autTree cs[0]) (hH1_idx_E : H₁.relIndex E = cs.length)
    (blockReps : Fin cs.length → Perm (Fin f.natDegree))
    (hReps_spec : ∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    (hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j])
    (hbd_eq_r : cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length)
    (hr_le_n : (RootTree.node cs).leaves.length ≤ f.natDegree)
    (hphi_A_eq : phi (nodeActionOf A cs) cs.length = E.relIndex A * 2 ^ (3 * cs.length - 5))
    (hpot_A_list : treePotentialList A cs = (treePotential (A ⊓ autTree cs[0]) cs[0]) ^ cs.length)
    (hpot_H1_le_ch : treePotential H₁ cs[0] ≤ treePotential (A ⊓ autTree cs[0]) cs[0])
    (hAd_M : A.relIndex (GalLab f ℓ) * cs.length ≤ M)
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    {out0 : GiantCoreOut f.natDegree} (hout0 : GiantCoreRecSpec f ℓ H₁ cs[0] out0)
    {z0 : SLP f.natDegree} (hout0Z : out0.zSLP = some z0) :
    let n := f.natDegree
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    let tsVal := ((findBlockProdsP f a M (cs.map RootTree.leaves) r).run O).2.2
    let s0 := blockProdAtSLP n tsVal cs[0].leaves
    let cbPairs := crossBucketPairs blockReps out0.cosets
    let μ0 := (findSepIntP 1 cbPairs.length fun μ =>
      sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs).run O
    let z0' := slpAddConstMul z0 s0 μ0
    z0'.WellFormed ∧ z0'.VarsIn cs[0].leaves ∧ z0'.ConstBitsLe (8 * n + 6) ∧
    z0'.gates.length = z0.gates.length + (2 + 3 * cs[0].leaves.length) + 3 ∧
    z0'.deg ≤ max z0.deg (1 + 2 * cs[0].leaves.length) + 2 ∧
    (∀ h ∈ H₁, slpVal ℓ (z0'.relabel h) = slpVal ℓ z0' ↔ h ∈ genGroup out0.uGens) ∧
    (∀ (j k : Fin d), j ≠ k → ∀ c₁ ∈ out0.cosets, ∀ c₂ ∈ out0.cosets,
      slpVal ℓ (z0'.relabel ⇑(blockReps j * c₁)) ≠ slpVal ℓ (z0'.relabel ⇑(blockReps k * c₂))) := by
  intro n d r tsVal s0 cbPairs μ0 z0'
  have hE_le_G : E ≤ GalLab f ℓ := hE_le_A.trans hAG
  have hH1_le_E : H₁ ≤ E := hH1_eq.le.trans inf_le_left
  have hH1_le_A : H₁ ≤ A := hH1_le_E.trans hE_le_A
  have hH1_aut0 : InAutTree H₁ cs[0] := hH1_eq.le.trans inf_le_right
  set U₀ := genGroup out0.uGens
  set b := cs[0].leaves.length
  have hb_pos : 1 ≤ b := RootTree.leaves_length_pos_of_valid (hch cs[0] (List.getElem_mem _))
  have hU0_le_H1 : U₀ ≤ H₁ := hout0.u_le
  obtain ⟨hWz0, hVz0, hCBz0, _, _, hStabz0⟩ := hout0.zSLP_some z0 hout0Z
  let m := out0.cosets.length
  have hm_eq : m = U₀.relIndex H₁ := isLeftTransversal_length_eq_relIndex hU0_le_H1 hout0.cosets_trans
  have hbp := findBlockProdsP_spec.{0} hO hg hn hVnode hAG hAaut hA_trans hAd_M
  have hs0_spec := blockProdAtSLP_spec.{0} n tsVal cs[0].leaves
  have hs0_vars : s0.VarsIn cs[0].leaves := blockProdAtSLP_varsIn tsVal cs[0].leaves
  have hs0_cb : s0.ConstBitsLe (8 * n + 6) := blockProdAtSLP_constBitsLe hbp.2.2.1 (by omega) _
  have hs0_relabel : ∀ (j : Fin d) (h : Perm (Fin n)), h ∈ H₁ →
      slpVal ℓ (s0.relabel ⇑(blockReps j * h)) =
        (cs[j].leaves.map fun k => (tsVal : ℂ) - (ℓ k : ℂ)).prod := fun j h hh => by
    change (s0.relabel ⇑(blockReps j * h)).eval (fun k => (ℓ k : ℂ)) = _
    rw [SLP.eval_relabel, hs0_spec.2.1]
    have hmt : TreeMapsTo (blockReps j * h) cs[0] cs[j] := treeMapsTo_comp (hH1_aut0 hh) (hReps_mt j)
    have hperm : (cs[0].leaves.map (blockReps j * h)).Perm cs[j].leaves :=
      (List.perm_ext_iff_of_nodup
        ((RootTree.leaves_nodup_of_valid (hch cs[0] (List.getElem_mem _))).map (blockReps j * h).injective)
        (RootTree.leaves_nodup_of_valid (hch cs[j] (List.getElem_mem _)))).2 fun y => by
          simp only [List.mem_map]
          exact ⟨by rintro ⟨x, hx, rfl⟩; exact (treeMapsTo_leaves_iff hmt x).1 hx,
                 fun hy => ⟨(blockReps j * h)⁻¹ y, (treeMapsTo_leaves_iff hmt _).2 (by simpa using hy), by simp⟩⟩
    have hmap : (cs[0].leaves.map fun k => (tsVal : ℂ) - (ℓ ((blockReps j * h) k) : ℂ)) =
        (cs[0].leaves.map (blockReps j * h)).map (fun k => (tsVal : ℂ) - (ℓ k : ℂ)) := by
      rw [List.map_map]; rfl
    dsimp only [Function.comp_apply]; rw [hmap]; exact (hperm.map _).prod_eq
  have hs0_fix_H1 : ∀ h ∈ H₁, slpVal ℓ (s0.relabel h) = slpVal ℓ s0 := fun h hh => by
    have h1 := hs0_relabel ⟨0, h0⟩ h hh
    have h2 := hs0_relabel ⟨0, h0⟩ 1 H₁.one_mem
    have hEq := slpVal_relabel_eq_of_mem_galLab (hE_le_G (E.inv_mem (hReps_spec ⟨0, h0⟩).1)) (h1.trans h2.symm)
    rw [slp_relabel_comp, slp_relabel_comp, mul_one, ← mul_assoc, inv_mul_cancel, one_mul,
      slp_relabel_one] at hEq
    exact hEq
  have hU0_idx_M : U₀.relIndex (GalLab f ℓ) ≤ M := by
    have hU0_E : U₀.relIndex E = d * m := by
      have := Subgroup.relIndex_mul_relIndex U₀ H₁ E hU0_le_H1 hH1_le_E
      rw [← hm_eq, hH1_idx_E, mul_comm] at this; exact this.symm
    have hU0_A : U₀.relIndex A ≤ treePotential A (.node cs) := by
      have hmul := Subgroup.relIndex_mul_relIndex U₀ E A (hU0_le_H1.trans hH1_le_E) hE_le_A
      have hm_le : m ≤ treePotential H₁ cs[0] :=
        hm_eq ▸ (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le U₀ hout0.tree_valid).1).trans hout0.pot_conserve
      have hpos0 : 1 ≤ treePotential H₁ cs[0] := (treePotential_pos_and_le H₁ (hch cs[0] (List.getElem_mem _))).1
      rw [treePotential, hphi_A_eq, hpot_A_list, ← hmul, hU0_E]
      calc d * m * E.relIndex A = (E.relIndex A * d) * m := by ring
        _ ≤ (E.relIndex A * 2 ^ (3 * d - 5)) * treePotential H₁ cs[0] ^ d :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (subcaseIII2_ambient_bound hd5).le)
              (hm_le.trans (le_self_pow₀ hpos0 (by omega)))
        _ ≤ (E.relIndex A * 2 ^ (3 * d - 5)) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpot_H1_le_ch d)
    have hmul := Subgroup.relIndex_mul_relIndex U₀ A (GalLab f ℓ) (hU0_le_H1.trans hH1_le_A) hAG
    calc U₀.relIndex (GalLab f ℓ) = A.relIndex (GalLab f ℓ) * U₀.relIndex A := by rw [← hmul, mul_comm]
      _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ hU0_A
      _ ≤ M := hM
  have hcb_mem : ∀ p ∈ cbPairs, ∃ j k : Fin d, j.1 < k.1 ∧ ∃ c₁ ∈ out0.cosets, ∃ c₂ ∈ out0.cosets,
      p = (blockReps j * c₁, blockReps k * c₂) := by
    intro p hp
    simp only [cbPairs, crossBucketPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq, normPerm_eq] at hp
    obtain ⟨j, k, hjk, c₁, hc₁, c₂, hc₂, rfl⟩ := hp
    exact ⟨j, k, hjk, c₁, hc₁, c₂, hc₂, rfl⟩
  have hcb_G : ∀ p ∈ cbPairs, p.1 ∈ GalLab f ℓ ∧ p.2 ∈ GalLab f ℓ := fun p hp => by
    obtain ⟨j, k, _, c₁, hc₁, c₂, hc₂, rfl⟩ := hcb_mem p hp
    exact ⟨hE_le_G (E.mul_mem (hReps_spec j).1 (hH1_le_E (hout0.cosets_trans.1 c₁ hc₁))),
           hE_le_G (E.mul_mem (hReps_spec k).1 (hH1_le_E (hout0.cosets_trans.1 c₂ hc₂)))⟩
  have hz0'_fix_U0 : ∀ (μ : ℤ) (u : Perm (Fin n)), u ∈ U₀ →
      slpVal ℓ ((slpAddConstMul z0 s0 μ).relabel u) = slpVal ℓ (slpAddConstMul z0 s0 μ) := by
    intro μ u hu
    change ((slpAddConstMul z0 s0 μ).relabel u).eval (fun k => (ℓ k : ℂ)) =
      (slpAddConstMul z0 s0 μ).eval (fun k => (ℓ k : ℂ))
    rw [SLP.eval_relabel, (slpAddConstMul_spec.{0} hWz0 hs0_spec.1 μ).2.1,
      (slpAddConstMul_spec.{0} hWz0 hs0_spec.1 μ).2.1]
    have h1 : slpVal ℓ (z0.relabel u) = slpVal ℓ z0 := (hStabz0 u (hU0_le_H1 hu)).2 hu
    have h2 : slpVal ℓ (s0.relabel u) = slpVal ℓ s0 := hs0_fix_H1 u (hU0_le_H1 hu)
    simp only [slpVal, SLP.eval_relabel] at h1 h2; rw [h1, h2]
  have hsep_μ_iff : ∀ μ : ℤ,
      (sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs).run O = true ↔
      ∀ p ∈ cbPairs, slpVal ℓ ((slpAddConstMul z0 s0 μ).relabel p.1) ≠
        slpVal ℓ ((slpAddConstMul z0 s0 μ).relabel p.2) := fun μ =>
    sepPairsRelabelP_spec hO hg (galOrbit_finset_of_stab (hU0_le_H1.trans (hH1_le_E.trans hE_le_G))
      hU0_idx_M (hz0'_fix_U0 μ) hcb_G)
  let ucb : Fin cbPairs.length → ℂ := fun i =>
    slpVal ℓ (z0.relabel cbPairs[i].1) - slpVal ℓ (z0.relabel cbPairs[i].2)
  let vcb : Fin cbPairs.length → ℂ := fun i =>
    slpVal ℓ (s0.relabel cbPairs[i].1) - slpVal ℓ (s0.relabel cbPairs[i].2)
  have hvcb_ne : ∀ i : Fin cbPairs.length, ucb i ≠ 0 ∨ vcb i ≠ 0 := fun i => Or.inr (by
    obtain ⟨j, k, hjk, c₁, hc₁, c₂, hc₂, heq⟩ := hcb_mem cbPairs[i] (List.getElem_mem _)
    simp only [vcb, heq]
    rw [hs0_relabel j c₁ (hout0.cosets_trans.1 c₁ hc₁), hs0_relabel k c₂ (hout0.cosets_trans.1 c₂ hc₂)]
    exact sub_ne_zero.2 (hbp.2.2.2.2.2.2.2.2.2.2.1 j k (fun h => by subst h; omega)))
  obtain ⟨μ_ex, hμ_ex_le, hμ_ex_ne⟩ := exists_sep_linear_comb ucb vcb hvcb_ne
  have hex_μ : ∃ k : ℕ, k ≤ cbPairs.length ∧
      (sepPairsRelabelP f a M (slpAddConstMul z0 s0 ((1 + k : ℕ) : ℤ)) cbPairs).run O = true := by
    refine ⟨μ_ex, hμ_ex_le, (hsep_μ_iff _).2 fun p hp heq => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hval : slpVal ℓ ((slpAddConstMul z0 s0 ((1 + μ_ex : ℕ) : ℤ)).relabel cbPairs[i].1) -
        slpVal ℓ ((slpAddConstMul z0 s0 ((1 + μ_ex : ℕ) : ℤ)).relabel cbPairs[i].2) =
        ucb ⟨i, hi⟩ + ((1 + μ_ex : ℕ) : ℂ) * vcb ⟨i, hi⟩ := by
      have hev := (slpAddConstMul_spec.{0} hWz0 hs0_spec.1 ((1 + μ_ex : ℕ) : ℤ)).2.1 (R := ℂ)
      change ((slpAddConstMul z0 s0 ((1 + μ_ex : ℕ) : ℤ)).relabel cbPairs[i].1).eval (fun k => (ℓ k : ℂ)) -
        ((slpAddConstMul z0 s0 ((1 + μ_ex : ℕ) : ℤ)).relabel cbPairs[i].2).eval (fun k => (ℓ k : ℂ)) = _
      rw [SLP.eval_relabel, SLP.eval_relabel, hev, hev]
      simp only [ucb, vcb, slpVal, SLP.eval_relabel, Fin.getElem_fin]
      push_cast; ring
    exact hμ_ex_ne ⟨i, hi⟩ (by rw [← hval, sub_eq_zero]; exact heq)
  have hfind_μ := findSepIntP_spec O 1 cbPairs.length
    (fun μ => sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs) hex_μ
  have hdn : d ≤ n := by
    have h1 : 1 * d ≤ b * d := Nat.mul_le_mul_right d hb_pos
    have h2 : b * d ≤ n := hbd_eq_r.le.trans hr_le_n
    omega
  have hcb_len : cbPairs.length ≤ n ^ 2 * 64 ^ n := by
    have h1 : cbPairs.length ≤ d * d * m * m := by
      unfold cbPairs crossBucketPairs
      have hl1 : ∀ l : List (Fin d),
          (l.flatMap fun j => ((List.finRange d).filter fun k => decide (j.1 < k.1)).flatMap fun k =>
            out0.cosets.flatMap fun c₁ => out0.cosets.map fun c₂ =>
              (normPerm (blockReps j * c₁), normPerm (blockReps k * c₂))).length ≤
          l.length * (d * (m * m)) := by
        intro l; induction l with
        | nil => simp
        | cons j tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have hf : ∀ l₂ : List (Fin d),
              (l₂.flatMap fun k => out0.cosets.flatMap fun c₁ => out0.cosets.map fun c₂ =>
                (normPerm (blockReps j * c₁), normPerm (blockReps k * c₂))).length ≤
              l₂.length * (m * m) := by
            intro l₂; induction l₂ with
            | nil => simp
            | cons k tl₂ ih₂ =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
              have hf₂ : ∀ l₃ : List (Perm (Fin n)),
                  (l₃.flatMap fun c₁ => out0.cosets.map fun c₂ =>
                    (normPerm (blockReps j * c₁), normPerm (blockReps k * c₂))).length = l₃.length * m := by
                intro l₃; induction l₃ with
                | nil => simp
                | cons c₁ tl₃ ih₃ => simp [List.flatMap_cons, m]; ring
              have hm_len : out0.cosets.length = m := rfl
              rw [hf₂ out0.cosets, hm_len]; omega
          have hfl := (hf ((List.finRange d).filter fun k => decide (j.1 < k.1))).trans
            (Nat.mul_le_mul_right (m * m) ((List.length_filter_le _ _).trans (by rw [List.length_finRange])))
          omega
      have := hl1 (List.finRange d); simp only [List.length_finRange] at this
      calc cbPairs.length ≤ d * (d * (m * m)) := this
        _ = d * d * m * m := by ring
    have hm_8n : m ≤ 8 ^ n := by
      rw [hm_eq]
      have h1 : U₀.relIndex H₁ ≤ treePotential H₁ cs[0] :=
        (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le U₀ hout0.tree_valid).1).trans hout0.pot_conserve
      have hb_le_n : b ≤ n := by
        have h1 : b * 1 ≤ b * d := Nat.mul_le_mul_left b (by omega)
        have h2 : b * d ≤ n := hbd_eq_r.le.trans hr_le_n
        omega
      exact h1.trans ((treePotential_pos_and_le H₁ (hch cs[0] (List.getElem_mem _))).2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    calc cbPairs.length ≤ d * d * m * m := h1
      _ ≤ n * n * 8 ^ n * 8 ^ n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdn hdn) hm_8n) hm_8n
      _ = n ^ 2 * 64 ^ n := by rw [show (64 : ℕ) = 8 * 8 by norm_num, mul_pow]; ring
  have hμ0_bits : bitLen μ0 ≤ 8 * n + 6 := by
    have hμ0_ge : (1 : ℤ) ≤ μ0 := hfind_μ.1
    have hcb_len' : cbPairs.length ≤ f.natDegree ^ 2 * 64 ^ f.natDegree := hcb_len
    exact (giantCore_const_bitLen_le hn).2.2.2.1 μ0 (by omega)
      (hfind_μ.2.1.trans (Int.ofNat_le.2 (by omega)))
  have hz0'_spec := slpAddConstMul_spec.{0} hWz0 hs0_spec.1 μ0
  have hz0'_cb : z0'.ConstBitsLe (8 * n + 6) := slpAddConstMul_constBitsLe hCBz0 hs0_cb hμ0_bits
  have hz0'_vars : z0'.VarsIn cs[0].leaves := slpAddConstMul_varsIn μ0 hVz0 hs0_vars
  have hz0'_gates : z0'.gates.length = z0.gates.length + (2 + 3 * b) + 3 := by
    change (slpAddConstMul z0 (blockProdAtSLP n tsVal cs[0].leaves) μ0).gates.length = _
    rw [hz0'_spec.2.2.1, hs0_spec.2.2.1]
  have hz0'_deg : z0'.deg ≤ max z0.deg (1 + 2 * b) + 2 :=
    hz0'_spec.2.2.2.1.trans (Nat.add_le_add_right (max_le_max_left _ hs0_spec.2.2.2.1) 2)
  have hz0'_stab_H1 : ∀ h ∈ H₁, slpVal ℓ (z0'.relabel h) = slpVal ℓ z0' ↔ h ∈ U₀ := fun h hh => by
    have hval : slpVal ℓ (z0'.relabel h) = slpVal ℓ (z0.relabel h) + (μ0 : ℂ) * slpVal ℓ (s0.relabel h) := by
      change ((slpAddConstMul z0 s0 μ0).relabel h).eval (fun k => (ℓ k : ℂ)) = _
      rw [SLP.eval_relabel, hz0'_spec.2.1]; simp only [slpVal, SLP.eval_relabel]; rfl
    have hval1 : slpVal ℓ z0' = slpVal ℓ z0 + (μ0 : ℂ) * slpVal ℓ s0 := hz0'_spec.2.1 _
    rw [hval, hval1, hs0_fix_H1 h hh, add_left_inj]
    exact hStabz0 h hh
  have hcb_sep : ∀ (j k : Fin d), j ≠ k → ∀ c₁ ∈ out0.cosets, ∀ c₂ ∈ out0.cosets,
      slpVal ℓ (z0'.relabel ⇑(blockReps j * c₁)) ≠ slpVal ℓ (z0'.relabel ⇑(blockReps k * c₂)) := by
    intro j k hjk c₁ hc₁ c₂ hc₂
    have hok := (hsep_μ_iff μ0).1 hfind_μ.2.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · exact hok (blockReps j * c₁, blockReps k * c₂) (by
        simp only [cbPairs, crossBucketPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, normPerm_eq]
        exact ⟨j, k, hlt, c₁, hc₁, c₂, hc₂, rfl⟩)
    · exact (hok (blockReps k * c₂, blockReps j * c₁) (by
        simp only [cbPairs, crossBucketPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq, normPerm_eq]
        exact ⟨k, j, hgt, c₂, hc₂, c₁, hc₁, rfl⟩)).symm
  exact ⟨hz0'_spec.1, hz0'_vars, hz0'_cb, hz0'_gates, hz0'_deg, hz0'_stab_H1, hcb_sep⟩

/-- Subcase III.2 Stage 1b-ii: given an opaque separated child SLP `z0'`, build `zW = prodShiftSLP n tW zs'`
and prove its stabilizer, variables, constant bit-length, gate, and degree bounds. -/
private theorem caseIII_subcase2_prod_spec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} {cs : List (RootTree f.natDegree)}
    (hVnode : (RootTree.node cs).Valid) (hch : ∀ c ∈ cs, c.Valid)
    (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {E H₁ W : Subgroup (Perm (Fin f.natDegree))} {T' : RootTree f.natDegree}
    (hE_le_G : E ≤ GalLab f ℓ) (hW_le_E : W ≤ E) (hH1_le_E : H₁ ≤ E)
    (hH1_aut0 : InAutTree H₁ cs[0]) (hT'_valid : T'.Valid)
    (blockReps : Fin cs.length → Perm (Fin f.natDegree))
    (hReps_spec : ∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    (hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j])
    (hbd_eq_r : cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length)
    (hr_le_n : (RootTree.node cs).leaves.length ≤ f.natDegree)
    {out0 : GiantCoreOut f.natDegree} (hout0 : GiantCoreRecSpec f ℓ H₁ cs[0] out0)
    {z0 : SLP f.natDegree} (hout0Z : out0.zSLP = some z0)
    {wC : List (Perm (Fin f.natDegree))}
    (hW_tr : IsLeftTransversal E W wC) (hW_head' : wC.head? = some 1)
    (hW_iff : ∀ g, g ∈ W ↔ g ∈ E ∧ ∀ j : Fin cs.length, (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∈ genGroup out0.uGens)
    (htrAct1 : ∀ g ∈ E, ∀ j : Fin cs.length, (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∈ H₁)
    (hpot_W_conserve : W.relIndex E * treePotential W T' ≤ treePotential E (.node cs))
    (hDW_ge : cs.length * (potLog H₁ cs[0] - potLog (genGroup out0.uGens) out0.tree) ≤ potLog E (.node cs) - potLog W T')
    (hW_M : W.relIndex (GalLab f ℓ) * treePotential W T' ≤ M)
    (z0' : SLP f.natDegree)
    (hz0'_W : z0'.WellFormed) (hz0'_vars : z0'.VarsIn cs[0].leaves) (hz0'_cb : z0'.ConstBitsLe (8 * f.natDegree + 6))
    (hz0'_gates : z0'.gates.length = z0.gates.length + (2 + 3 * cs[0].leaves.length) + 3)
    (hz0'_deg : z0'.deg ≤ max z0.deg (1 + 2 * cs[0].leaves.length) + 2)
    (hz0'_stab_H1 : ∀ h ∈ H₁, slpVal ℓ (z0'.relabel h) = slpVal ℓ z0' ↔ h ∈ genGroup out0.uGens)
    (hcb_sep : ∀ (j k : Fin cs.length), j ≠ k → ∀ c₁ ∈ out0.cosets, ∀ c₂ ∈ out0.cosets,
      slpVal ℓ (z0'.relabel ⇑(blockReps j * c₁)) ≠ slpVal ℓ (z0'.relabel ⇑(blockReps k * c₂))) :
    let n := f.natDegree
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    let zs' := List.ofFn fun j : Fin d => z0'.relabel (blockReps j)
    let tW := (findSepIntP 0 (d * wC.length) fun t => sepFromOneP f a M (prodShiftSLP n t zs') wC.tail).run O
    let zW := prodShiftSLP n tW zs'
    zW.WellFormed ∧ zW.VarsIn (RootTree.node cs).leaves ∧ zW.ConstBitsLe (8 * n + 6) ∧
    zW.gates.length + 3 ≤ 10 * r ^ 2 * (potLog E (.node cs) - potLog W T') ∧
    zW.deg ≤ 2 * r ^ 2 + 4 * r * (potLog E (.node cs) - potLog W T') ∧
    (∀ g ∈ E, slpVal ℓ (zW.relabel g) = slpVal ℓ zW ↔ g ∈ W) := by
  intro n d r zs' tW zW
  set U₀ := genGroup out0.uGens
  set b := cs[0].leaves.length
  have hb_pos : 1 ≤ b := RootTree.leaves_length_pos_of_valid (hch cs[0] (List.getElem_mem _))
  have hdn : d ≤ n := by
    have h1 : 1 * d ≤ b * d := Nat.mul_le_mul_right d hb_pos
    have h2 : b * d ≤ n := hbd_eq_r.le.trans hr_le_n
    omega
  have hU0_le_H1 : U₀ ≤ H₁ := hout0.u_le
  have hU0_ne_H1 : U₀ ≠ H₁ := fun h => by
    have h0' : out0.zSLP = none := hout0.zSLP_none_iff.2 h; rw [hout0Z] at h0'; cases h0'
  have hb2 : 2 ≤ b := by
    by_contra hlt; push Not at hlt
    have hfix := le_fixKer_of_leaves_length_le_one (hch cs[0] (List.getElem_mem _)) hH1_aut0 (by omega)
    exact hU0_ne_H1 (le_antisymm hU0_le_H1 fun g hg => hout0.fixKer_le_u ⟨hg, hfix hg⟩)
  obtain ⟨_, _, _, hGz0, hDegz0, _⟩ := hout0.zSLP_some z0 hout0Z
  have hGz0' : z0.gates.length + 3 ≤ 10 * b ^ 2 * (potLog H₁ cs[0] - potLog U₀ out0.tree) := hGz0
  have hDegz0' : z0.deg ≤ 2 * b ^ 2 + 4 * b * (potLog H₁ cs[0] - potLog U₀ out0.tree) := hDegz0
  have hm_pos : 0 < out0.cosets.length := by
    rw [isLeftTransversal_length_eq_relIndex hU0_le_H1 hout0.cosets_trans]; exact relIndex_pos' U₀ H₁
  have hD0_pos : 1 ≤ potLog H₁ cs[0] - potLog U₀ out0.tree := by
    have h0' : 1 + potLog U₀ out0.tree ≤ potLog H₁ cs[0] :=
      potLog_sub_pos_of_ne hU0_le_H1 hU0_ne_H1 hout0.pot_conserve
    omega
  have hu0_zero : out0.cosets[0]'hm_pos = 1 := by
    have hhd := hout0.cosets_head
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hm_pos] at hhd
    exact Option.some.inj hhd
  have hz0'_fix_U0 : ∀ u ∈ U₀, slpVal ℓ (z0'.relabel u) = slpVal ℓ z0' := fun u hu =>
    (hz0'_stab_H1 u (hU0_le_H1 hu)).2 hu
  have hzs'_W : ∀ z ∈ zs', z.WellFormed := fun z hz => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz; exact slp_wellFormed_relabel hz0'_W _
  have hzs'_eval : ∀ (t : ℤ) (g : Perm (Fin n)),
      slpVal ℓ ((prodShiftSLP n t zs').relabel g) =
        ∏ j : Fin d, ((t : ℂ) - slpVal ℓ (z0'.relabel ⇑(g * blockReps j))) := fun t g => by
    change ((prodShiftSLP n t zs').relabel g).eval (fun k => (ℓ k : ℂ)) = _
    rw [SLP.eval_relabel, (prodShiftSLP_spec.{0} n t zs' hzs'_W).2.1, list_map_prod_eq_fin_prod]
    refine Fintype.prod_equiv (finCongr List.length_ofFn) _ _ fun i => ?_
    simp only [zs', Fin.getElem_fin, List.getElem_ofFn, finCongr_apply]
    congr 1
    change (z0'.relabel (blockReps ⟨i.1, _⟩)).eval ((fun k => (ℓ k : ℂ)) ∘ g) =
      (z0'.relabel ⇑(g * blockReps ⟨i.1, _⟩)).eval (fun k => (ℓ k : ℂ))
    rw [← SLP.eval_relabel, slp_relabel_comp]
  have hzW_fix_W : ∀ (t : ℤ) (w : Perm (Fin n)), w ∈ W →
      slpVal ℓ ((prodShiftSLP n t zs').relabel w) = slpVal ℓ (prodShiftSLP n t zs') := by
    intro t w hw
    rw [hzs'_eval t w, show slpVal ℓ (prodShiftSLP n t zs') =
        slpVal ℓ ((prodShiftSLP n t zs').relabel (1 : Perm (Fin n))) by rw [slp_relabel_one],
      hzs'_eval t 1]
    refine Fintype.prod_equiv (topPermOfTree cs w) _ _ fun j => ?_
    simp only [one_mul]; congr 1
    have hu : (blockReps (topPermOfTree cs w j))⁻¹ * w * blockReps j ∈ U₀ := ((hW_iff w).1 hw).2 j
    have h1 := hz0'_fix_U0 _ hu
    have h2 := slpVal_relabel_eq_of_mem_galLab (hE_le_G (hReps_spec (topPermOfTree cs w j)).1) h1
    rw [slp_relabel_comp, show blockReps (topPermOfTree cs w j) *
      ((blockReps (topPermOfTree cs w j))⁻¹ * w * blockReps j) = w * blockReps j by group] at h2
    exact h2
  have hW_idx_M : W.relIndex (GalLab f ℓ) ≤ M :=
    (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le W hT'_valid).1).trans hW_M
  have hwtail := isLeftTransversal_tail_spec hW_tr hW_head'
  have hsep_tW_iff : ∀ t : ℤ,
      (sepFromOneP f a M (prodShiftSLP n t zs') wC.tail).run O = true ↔
      ∀ g ∈ wC.tail, slpVal ℓ ((prodShiftSLP n t zs').relabel g) ≠ slpVal ℓ (prodShiftSLP n t zs') := by
    intro t; unfold sepFromOneP
    have horb := galOrbit_finset_of_stab (hW_le_E.trans hE_le_G) hW_idx_M (hzW_fix_W t)
      (pairs := wC.tail.map fun g => (1, g)) (fun p hp => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
        exact ⟨(GalLab f ℓ).one_mem, hE_le_G (hwtail.1 g hg).1⟩)
    rw [sepPairsRelabelP_spec hO hg horb]
    constructor
    · intro h g hg heq
      have h1 := h (1, g) (List.mem_map.2 ⟨g, hg, rfl⟩); rw [slp_relabel_one] at h1; exact h1 heq.symm
    · intro h p hp; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp; rw [slp_relabel_one]; exact (h g hg).symm
  let zBase : Fin d → ℂ := fun j => slpVal ℓ (z0'.relabel (blockReps j))
  let wVecs : List (Fin d → ℂ) := wC.tail.map fun g j => slpVal ℓ (z0'.relabel ⇑(g * blockReps j))
  have hwVecs_miss : ∀ w ∈ wVecs, ∃ j : Fin d, ∀ k : Fin d, w j ≠ zBase k := by
    intro w hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hw
    have hgE := (hwtail.1 g hg).1
    have hgNotW := (hwtail.1 g hg).2
    have hex_j : ∃ j : Fin d, (blockReps (topPermOfTree cs g j))⁻¹ * g * blockReps j ∉ U₀ := by
      by_contra hall; push Not at hall; exact hgNotW ((hW_iff g).2 ⟨hgE, hall⟩)
    obtain ⟨j, hj⟩ := hex_j
    let j' := topPermOfTree cs g j
    have hH1_mem : (blockReps j')⁻¹ * g * blockReps j ∈ H₁ := htrAct1 g hgE j
    obtain ⟨c, hc_mem, hc_u⟩ := hout0.cosets_trans.2.2.2 _ hH1_mem
    have hc_notU0 : c ∉ U₀ := fun hcU => hj (by
      have heq : (blockReps j')⁻¹ * g * blockReps j = c * (c⁻¹ * ((blockReps j')⁻¹ * g * blockReps j)) := by group
      rw [heq]; exact U₀.mul_mem hcU hc_u)
    have hval_c : slpVal ℓ (z0'.relabel ⇑(g * blockReps j)) =
        slpVal ℓ (z0'.relabel ⇑(blockReps j' * c)) := by
      have h1 := hz0'_fix_U0 _ hc_u
      have h2 := slpVal_relabel_eq_of_mem_galLab
        (hE_le_G (E.mul_mem (hReps_spec j').1 (hH1_le_E (hout0.cosets_trans.1 c hc_mem)))) h1
      rw [slp_relabel_comp, show blockReps j' * c * (c⁻¹ * ((blockReps j')⁻¹ * g * blockReps j)) =
        g * blockReps j by group] at h2
      exact h2
    refine ⟨j, fun k heq => ?_⟩
    dsimp only at heq
    rw [hval_c] at heq
    by_cases hkj : j' = k
    · subst hkj
      have hback := slpVal_relabel_eq_of_mem_galLab (hE_le_G (E.inv_mem (hReps_spec j').1)) heq
      rw [slp_relabel_comp, slp_relabel_comp, ← mul_assoc, inv_mul_cancel, one_mul,
        slp_relabel_one] at hback
      exact hc_notU0 ((hz0'_stab_H1 c (hout0.cosets_trans.1 c hc_mem)).1 hback)
    · have h1_in : (1 : Perm (Fin n)) ∈ out0.cosets := hu0_zero ▸ List.getElem_mem hm_pos
      have hne := hcb_sep j' k hkj c hc_mem 1 h1_in
      rw [mul_one] at hne
      exact hne heq
  obtain ⟨tW₀, htW₀_le, htW₀_ne⟩ := exists_prodShift_sep zBase wVecs hwVecs_miss
  have htW₀_bnd : tW₀ ≤ d * wC.length := by
    have htl : wC.tail.length ≤ wC.length := by rw [List.length_tail]; omega
    rw [show wVecs.length = wC.tail.length by simp [wVecs]] at htW₀_le
    exact htW₀_le.trans (Nat.mul_le_mul_left d htl)
  have hex_tW : ∃ k : ℕ, k ≤ d * wC.length ∧
      (sepFromOneP f a M (prodShiftSLP n ((0 + k : ℕ) : ℤ) zs') wC.tail).run O = true := by
    refine ⟨tW₀, htW₀_bnd, ?_⟩
    simpa only [Nat.zero_add] using (hsep_tW_iff (tW₀ : ℤ)).2 fun g hg => by
      rw [hzs'_eval _ g, show slpVal ℓ (prodShiftSLP n _ zs') =
          slpVal ℓ ((prodShiftSLP n _ zs').relabel (1 : Perm (Fin n))) by rw [slp_relabel_one],
        hzs'_eval _ 1]
      have h1 := htW₀_ne (fun j => slpVal ℓ (z0'.relabel ⇑(g * blockReps j)))
        (List.mem_map.2 ⟨g, hg, rfl⟩)
      simpa [zBase] using h1
  have hfind_tW := findSepIntP_spec O 0 (d * wC.length)
    (fun t => sepFromOneP f a M (prodShiftSLP n t zs') wC.tail) hex_tW
  have htW_bits : bitLen tW ≤ 8 * n + 6 := by
    have htW_ge : (0 : ℤ) ≤ tW := hfind_tW.1
    have hwC_8n : wC.length ≤ 8 ^ n := by
      rw [isLeftTransversal_length_eq_relIndex hW_le_E hW_tr]
      have h1 : W.relIndex E ≤ treePotential E (.node cs) :=
        (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le W hT'_valid).1).trans hpot_W_conserve
      exact h1.trans ((treePotential_pos_and_le E hVnode).2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact (giantCore_const_bitLen_le hn).2.2.2.2 tW htW_ge
      (hfind_tW.2.1.trans (Int.ofNat_le.2 (by rw [Nat.zero_add]; exact Nat.mul_le_mul hdn hwC_8n)))
  have hzW_spec := prodShiftSLP_spec.{0} n tW zs' hzs'_W
  have hzW_stab : ∀ g ∈ E, slpVal ℓ (zW.relabel g) = slpVal ℓ zW ↔ g ∈ W :=
    stab_eq_of_tail_ne hE_le_G hW_le_E hW_tr hW_head' (hzW_fix_W tW) ((hsep_tW_iff tW).1 hfind_tW.2.2)
  have hzW_vars : zW.VarsIn (RootTree.node cs).leaves := by
    refine prodShiftSLP_varsIn tW zs' _ fun z hz => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz
    refine SLP.varsIn_mono (fun x hx => ?_) (SLP.varsIn_relabel (blockReps j) hz0'_vars)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
    exact List.mem_flatMap.2 ⟨cs[j], List.getElem_mem _, (treeMapsTo_leaves_iff (hReps_mt j) y).1 hy⟩
  have hzW_cb : zW.ConstBitsLe (8 * n + 6) :=
    prodShiftSLP_constBitsLe htW_bits (by omega) zs' fun z hz => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hz; exact (SLP.constBitsLe_relabel _ _).2 hz0'_cb
  have hzW_bnds := subcaseIII2_zW_bounds hd5 hb2 hD0_pos hDW_ge hGz0' hDegz0'
  have hzW_gates : zW.gates.length + 3 ≤ 10 * r ^ 2 * (potLog E (.node cs) - potLog W T') := by
    have hsum : (zs'.map fun z => z.gates.length + 2).sum = d * (z0'.gates.length + 2) := by
      have : zs'.map (fun z => z.gates.length + 2) = List.replicate d (z0'.gates.length + 2) := by
        apply List.ext_getElem (by simp [zs']); intro j hj1 hj2
        simp [zs', SLP.relabel]
      rw [this, List.sum_replicate, smul_eq_mul]
    have h1 := hzW_spec.2.2.1
    rw [hsum, hz0'_gates] at h1
    rw [h1]
    change 2 + d * (z0.gates.length + (2 + 3 * b) + 3 + 2) + 3 ≤
      10 * (RootTree.node cs).leaves.length ^ 2 * (potLog E (.node cs) - potLog W T')
    rw [← hbd_eq_r]; exact hzW_bnds.1
  have hzW_deg : zW.deg ≤ 2 * r ^ 2 + 4 * r * (potLog E (.node cs) - potLog W T') := by
    have hsum : (zs'.map fun z => max z.deg 1 + 1).sum = d * (max z0'.deg 1 + 1) := by
      have : zs'.map (fun z => max z.deg 1 + 1) = List.replicate d (max z0'.deg 1 + 1) := by
        apply List.ext_getElem (by simp [zs']); intro j hj1 hj2
        simp [zs', slp_deg_relabel]
      rw [this, List.sum_replicate, smul_eq_mul]
    have h1 := hzW_spec.2.2.2.1; rw [hsum] at h1
    have h2 : zW.deg ≤ 1 + d * (max (max z0.deg (1 + 2 * b) + 2) 1 + 1) :=
      h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega)) 1)
    have h3 : zW.deg ≤ 2 * r ^ 2 + 4 * r * (potLog H₁ cs[0] - potLog U₀ out0.tree) :=
      h2.trans (by
        change _ ≤ 2 * (RootTree.node cs).leaves.length ^ 2 +
          4 * (RootTree.node cs).leaves.length * (potLog H₁ cs[0] - potLog U₀ out0.tree)
        rw [← hbd_eq_r]; exact hzW_bnds.2)
    have hD0_le : potLog H₁ cs[0] - potLog U₀ out0.tree ≤ potLog E (.node cs) - potLog W T' :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega)) hDW_ge
    exact h3.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hD0_le) _)
  exact ⟨hzW_spec.1, hzW_vars, hzW_cb, hzW_gates, hzW_deg, hzW_stab⟩

/-- Subcase III.2 (`m ≥ 2`, `out0.zSLP = some z0`) Stage 1: transversal stabilizer `W`, cross-bucket
shift `μ₀`, and shifted product SLP `zW`. -/
theorem caseIII_subcase2_zW_spec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} {cs : List (RootTree f.natDegree)}
    (hVnode : (RootTree.node cs).Valid) (hch : ∀ c ∈ cs, c.Valid)
    (hnd : (RootTree.node cs).leaves.Nodup) (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {A E H₁ : Subgroup (Perm (Fin f.natDegree))}
    {eGens : List (Perm (Fin f.natDegree))}
    (heGens_eq : genGroup eGens = E) (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hE_le_A : E ≤ A) (hE_idx_pos : 1 ≤ E.relIndex A)
    (hE_iff : ∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1)
    (hA_trans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hH1_eq : H₁ = E ⊓ autTree cs[0]) (hH1_idx_E : H₁.relIndex E = cs.length)
    (blockReps : Fin cs.length → Perm (Fin f.natDegree))
    (hReps_spec : ∀ j : Fin cs.length, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    (hReps_mt : ∀ j : Fin cs.length, TreeMapsTo (blockReps j) cs[0] cs[j])
    (hbr0 : blockReps ⟨0, h0⟩ = 1)
    (hbd_eq_r : cs[0].leaves.length * cs.length = (RootTree.node cs).leaves.length)
    (hr_le_n : (RootTree.node cs).leaves.length ≤ f.natDegree)
    (hphi_A_eq : phi (nodeActionOf A cs) cs.length = E.relIndex A * 2 ^ (3 * cs.length - 5))
    (hpot_A_list : treePotentialList A cs = (treePotential (A ⊓ autTree cs[0]) cs[0]) ^ cs.length)
    (hpot_H1_le_ch : treePotential H₁ cs[0] ≤ treePotential (A ⊓ autTree cs[0]) cs[0])
    (hpot_E_node : treePotential E (.node cs) = 2 ^ (3 * cs.length - 5) * (treePotential H₁ cs[0]) ^ cs.length)
    (hpot_E_le_A : E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs))
    (hAd_M : A.relIndex (GalLab f ℓ) * cs.length ≤ M)
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    {out0 : GiantCoreOut f.natDegree} (hout0 : GiantCoreRecSpec f ℓ H₁ cs[0] out0)
    {z0 : SLP f.natDegree} (hout0Z : out0.zSLP = some z0)
    (hTj_leaves : ∀ (j : Fin cs.length) (x : Fin f.natDegree),
      x ∈ (out0.tree.map (blockReps j)).leaves ↔ x ∈ cs[j].leaves)
    (hT'_valid : (RootTree.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))).Valid)
    (hT'_leaves : ∀ x, x ∈ (RootTree.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))).leaves ↔
      x ∈ (RootTree.node cs).leaves)
    (htop_T'_eq : ∀ g ∈ E, g ∈ autTree (.node (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j))) →
      topPermOfTree (List.ofFn fun j : Fin cs.length => out0.tree.map (blockReps j)) g =
        (finCongr List.length_ofFn).symm.permCongr (topPermOfTree cs g)) :
    let n := f.natDegree
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    let T' : RootTree n := .node (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))
    let u0Chain := (stabChainP n out0.uGens).run O
    let wRes := (transversalStabP n cs blockReps u0Chain out0.cosets eGens).run O
    let wG := wRes.1
    let wC := wRes.2.map Prod.snd
    let W := genGroup wG
    let tsVal := ((findBlockProdsP f a M (cs.map RootTree.leaves) r).run O).2.2
    let s0 := blockProdAtSLP n tsVal cs[0].leaves
    let cbPairs := crossBucketPairs blockReps out0.cosets
    let μ0 := (findSepIntP 1 cbPairs.length fun μ =>
      sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs).run O
    let z0' := slpAddConstMul z0 s0 μ0
    let zs' := List.ofFn fun j : Fin d => z0'.relabel (blockReps j)
    let tW := (findSepIntP 0 (d * wC.length) fun t => sepFromOneP f a M (prodShiftSLP n t zs') wC.tail).run O
    let zW := prodShiftSLP n tW zs'
    W ≤ E ∧ wG.length ≤ n * n ∧
    IsLeftTransversal E W wC ∧ wC.head? = some 1 ∧
    InAutTree W T' ∧ W.relIndex E * treePotential W T' ≤ treePotential E (.node cs) ∧
    5 ≤ potLog E (.node cs) - potLog W T' ∧
    fuelMeasure W T' < fuelMeasure A (.node cs) ∧
    W.relIndex (GalLab f ℓ) * treePotential W T' ≤ M ∧
    W ≠ E ∧ (E ⊓ fixKer (.node cs) ≤ W) ∧
    zW.WellFormed ∧ zW.VarsIn (RootTree.node cs).leaves ∧ zW.ConstBitsLe (8 * n + 6) ∧
    zW.gates.length + 3 ≤ 10 * r ^ 2 * (potLog E (.node cs) - potLog W T') ∧
    zW.deg ≤ 2 * r ^ 2 + 4 * r * (potLog E (.node cs) - potLog W T') ∧
    (∀ g ∈ E, slpVal ℓ (zW.relabel g) = slpVal ℓ zW ↔ g ∈ W) := by
  intro n d r T' u0Chain wRes wG wC W tsVal s0 cbPairs μ0 z0' zs' tW zW
  obtain ⟨hW_le_E, hW_len, hW_tr, hW_head', hW_iff, htrAct1, hW_aut_T', hpot_W_conserve,
    hDW_ge, hDW_pos, hW_fuel, hW_M, hW_ne_E, hfixKer_W⟩ :=
    caseIII_subcase2_W_spec O hVnode hch hnd hd5 h0 heGens_eq hAG hAaut hE_le_A hE_idx_pos hE_iff
      hH1_eq blockReps hReps_spec hReps_mt hbr0 hpot_E_node hpot_E_le_A hM hout0 hout0Z
      hTj_leaves hT'_valid hT'_leaves htop_T'_eq
  obtain ⟨hz0'_W, hz0'_vars, hz0'_cb, hz0'_gates, hz0'_deg, hz0'_stab_H1, hcb_sep⟩ :=
    caseIII_subcase2_z0'_spec hO hg hn hVnode hch hd5 h0 hAG hAaut hE_le_A hA_trans hH1_eq hH1_idx_E
      blockReps hReps_spec hReps_mt hbd_eq_r hr_le_n hphi_A_eq hpot_A_list hpot_H1_le_ch hAd_M hM
      hout0 hout0Z
  obtain ⟨hzW_W, hzW_vars, hzW_cb, hzW_gates, hzW_deg, hzW_stab⟩ :=
    caseIII_subcase2_prod_spec hO hg hn hVnode hch hd5 h0 (hE_le_A.trans hAG) hW_le_E
      (hH1_eq.le.trans inf_le_left) (hH1_eq.le.trans inf_le_right) hT'_valid blockReps hReps_spec
      hReps_mt hbd_eq_r hr_le_n hout0 hout0Z hW_tr hW_head' hW_iff htrAct1 hpot_W_conserve hDW_ge
      hW_M z0' hz0'_W hz0'_vars hz0'_cb hz0'_gates hz0'_deg hz0'_stab_H1 hcb_sep
  exact ⟨hW_le_E, hW_len, hW_tr, hW_head', hW_aut_T', hpot_W_conserve, hDW_pos, hW_fuel,
    hW_M, hW_ne_E, hfixKer_W, hzW_W, hzW_vars, hzW_cb, hzW_gates, hzW_deg, hzW_stab⟩

/-- Subcase III.2 Stage 2: combine `zW` with the second recursive call output `outW` on `(W, T')`
to obtain `GiantCoreRecSpec f ℓ E (.node cs)`. -/
theorem caseIII_subcase2_combine_spec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} {cs : List (RootTree f.natDegree)}
    (hVnode : (RootTree.node cs).Valid) (hr_ge1 : 1 ≤ (RootTree.node cs).leaves.length)
    (hr_le_n : (RootTree.node cs).leaves.length ≤ f.natDegree)
    {A E W : Subgroup (Perm (Fin f.natDegree))} {T' : RootTree f.natDegree}
    (hAG : A ≤ GalLab f ℓ) (hE_le_A : E ≤ A) (hW_le_E : W ≤ E)
    (hT'_valid : T'.Valid) (hT'_leaves : ∀ x, x ∈ T'.leaves ↔ x ∈ (RootTree.node cs).leaves)
    (hpot_E_le_A : E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs))
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    {wC : List (Perm (Fin f.natDegree))}
    (hW_tr : IsLeftTransversal E W wC) (hW_head' : wC.head? = some 1)
    (hpot_W_conserve : W.relIndex E * treePotential W T' ≤ treePotential E (.node cs))
    (hDW_pos : 5 ≤ potLog E (.node cs) - potLog W T')
    (hW_ne_E : W ≠ E) (hfixKer_W : E ⊓ fixKer (.node cs) ≤ W)
    {zW : SLP f.natDegree}
    (hzW_W : zW.WellFormed) (hzW_vars : zW.VarsIn (RootTree.node cs).leaves)
    (hzW_cb : zW.ConstBitsLe (8 * f.natDegree + 6))
    (hzW_gates : zW.gates.length + 3 ≤ 10 * (RootTree.node cs).leaves.length ^ 2 * (potLog E (.node cs) - potLog W T'))
    (hzW_deg : zW.deg ≤ 2 * (RootTree.node cs).leaves.length ^ 2 +
      4 * (RootTree.node cs).leaves.length * (potLog E (.node cs) - potLog W T'))
    (hzW_stab : ∀ g ∈ E, slpVal ℓ (zW.relabel g) = slpVal ℓ zW ↔ g ∈ W)
    {outW : GiantCoreOut f.natDegree} (houtW : GiantCoreRecSpec f ℓ W T' outW) :
    let ewCosets := composeTransversals wC outW.cosets
    let zEW := (outW.zSLP.elim (pure zW) (fun zSub => combineSLPsP f a M zW zSub ewCosets.tail)).run O
    GiantCoreRecSpec f ℓ E (.node cs) ⟨outW.uGens, ewCosets, some zEW, outW.tree⟩ := by
  intro ewCosets zEW
  set r := (RootTree.node cs).leaves.length
  set UW := genGroup outW.uGens
  have hE_le_G : E ≤ GalLab f ℓ := hE_le_A.trans hAG
  have hUW_le_W : UW ≤ W := houtW.u_le
  have hUW_le_E : UW ≤ E := hUW_le_W.trans hW_le_E
  have hew_tr : IsLeftTransversal E UW ewCosets :=
    isLeftTransversal_compose hUW_le_W hW_le_E hW_tr houtW.cosets_trans
  have hew_head : ewCosets.head? = some 1 := composeTransversals_head? hW_head' houtW.cosets_head
  have hUW_pot_E : UW.relIndex E * treePotential UW outW.tree ≤ treePotential E (.node cs) := by
    have hmul := Subgroup.relIndex_mul_relIndex UW W E hUW_le_W hW_le_E
    calc UW.relIndex E * treePotential UW outW.tree
        = W.relIndex E * (UW.relIndex W * treePotential UW outW.tree) := by rw [← hmul]; ring
      _ ≤ W.relIndex E * treePotential W T' := Nat.mul_le_mul_left _ houtW.pot_conserve
      _ ≤ treePotential E (.node cs) := hpot_W_conserve
  have hUW_ne_E : UW ≠ E := fun hEq => hW_ne_E (le_antisymm hW_le_E (hEq ▸ hUW_le_W))
  have hfixKer_E : E ⊓ fixKer (.node cs) ≤ UW := fun g ⟨hgE, hgfix⟩ =>
    houtW.fixKer_le_u ⟨hfixKer_W ⟨hgE, hgfix⟩, (fixKer_eq_of_leaves_iff hT'_leaves).symm ▸ hgfix⟩
  refine ⟨hUW_le_E, hfixKer_E, houtW.uGens_len, houtW.tree_valid,
    fun x => (houtW.tree_leaves_iff x).trans (hT'_leaves x), houtW.inAutTree, ?_,
    hew_tr, hew_head, hUW_pot_E,
    Iff.intro (fun h => False.elim (Option.some_ne_none _ h)) (fun h => False.elim (hUW_ne_E h)), ?_⟩
  · dsimp only
    have : ((UW ⊓ fixKer T').subgroupOf UW).Normal := by
      rw [← fixKer_eq_of_leaves_iff houtW.tree_leaves_iff]
      exact fixKer_subgroupOf_normal houtW.inAutTree
    have : ((UW ⊓ fixKer (.node cs)).subgroupOf UW).Normal := by
      rw [← fixKer_eq_of_leaves_iff hT'_leaves]; exact inferInstance
    exact inPStar_quot_congr (congrArg (UW ⊓ ·) (fixKer_eq_of_leaves_iff hT'_leaves)) houtW.inPStar_quot
  · intro z hz; injection hz with hz; subst hz
    have hD_split : (potLog E (.node cs) - potLog W T') +
        (potLog W T' - potLog UW outW.tree) ≤
        potLog E (.node cs) - potLog UW outW.tree := by
      have h1 : potLog UW outW.tree ≤ potLog W T' :=
        potLog_le_iff.2 ((Nat.le_mul_of_pos_left _ (relIndex_pos' UW W)).trans houtW.pot_conserve)
      omega
    cases houtWZ : outW.zSLP with
    | none =>
      have hUW_eq_W : UW = W := houtW.zSLP_none_iff.1 houtWZ
      simp only [zEW, houtWZ, Option.elim, Prog.run_pure']
      have hDle : potLog E (.node cs) - potLog W T' ≤ potLog E (.node cs) - potLog UW outW.tree := by omega
      refine ⟨hzW_W, hzW_vars, hzW_cb,
        hzW_gates.trans (Nat.mul_le_mul_left _ hDle),
        hzW_deg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDle) _),
        fun g hg => by change slpVal ℓ (zW.relabel g) = slpVal ℓ zW ↔ g ∈ UW; rw [hUW_eq_W]; exact hzW_stab g hg⟩
    | some zSub =>
      simp only [zEW, houtWZ, Option.elim]
      obtain ⟨hWS, hVS, hCBS, hGS, hDegS, hStabS⟩ := houtW.zSLP_some zSub houtWZ
      have hT'len : T'.leaves.length = r := leaves_length_eq_of_valid_iff hT'_valid hVnode hT'_leaves
      have hGS' : zSub.gates.length + 3 ≤ 10 * r ^ 2 * (potLog W T' - potLog UW outW.tree) := by
        rw [← hT'len]; exact hGS
      have hDegS' : zSub.deg ≤ 2 * r ^ 2 + 4 * r * (potLog W T' - potLog UW outW.tree) := by
        rw [← hT'len]; exact hDegS
      have hUW_ne_W : UW ≠ W := fun h => by
        have h0' : outW.zSLP = none := houtW.zSLP_none_iff.2 h; rw [houtWZ] at h0'; cases h0'
      have hDS_pos : 1 ≤ potLog W T' - potLog UW outW.tree := by
        have h0' : 1 + potLog UW outW.tree ≤ potLog W T' :=
          potLog_sub_pos_of_ne hUW_le_W hUW_ne_W houtW.pot_conserve
        omega
      have hUW_idx_M : UW.relIndex (GalLab f ℓ) ≤ M := by
        have h1 : UW.relIndex A ≤ treePotential A (.node cs) := by
          have hmul := Subgroup.relIndex_mul_relIndex UW E A hUW_le_E hE_le_A
          have h2 : UW.relIndex E ≤ treePotential E (.node cs) :=
            (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le UW houtW.tree_valid).1).trans hUW_pot_E
          calc UW.relIndex A = E.relIndex A * UW.relIndex E := by rw [← hmul, mul_comm]
            _ ≤ E.relIndex A * treePotential E (.node cs) := Nat.mul_le_mul_left _ h2
            _ ≤ treePotential A (.node cs) := hpot_E_le_A
        have hmul := Subgroup.relIndex_mul_relIndex UW A (GalLab f ℓ) (hUW_le_E.trans hE_le_A) hAG
        calc UW.relIndex (GalLab f ℓ) = A.relIndex (GalLab f ℓ) * UW.relIndex A := by rw [← hmul, mul_comm]
          _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ h1
          _ ≤ M := hM
      have hew_len : ewCosets.length ≤ 8 ^ f.natDegree := by
        rw [isLeftTransversal_length_eq_relIndex hUW_le_E hew_tr]
        have h1 : UW.relIndex E ≤ treePotential E (.node cs) :=
          (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le UW houtW.tree_valid).1).trans hUW_pot_E
        exact h1.trans ((treePotential_pos_and_le E hVnode).2.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hComb := combineSLPsP_spec hO hg hn hE_le_G hUW_le_E hUW_idx_M hew_tr hew_head hew_len
        hzW_W hWS hzW_vars (SLP.varsIn_mono (fun x hx => (hT'_leaves x).1 hx) hVS) hzW_cb hCBS
        (fun u hu => ⟨(hzW_stab u (hUW_le_E hu)).2 (hUW_le_W hu), (hStabS u (hUW_le_W hu)).2 hu⟩)
        (fun g hg hgUW => by
          by_cases hgW : g ∈ W
          · exact Or.inr fun heq => hgUW ((hStabS g hgW).1 heq)
          · exact Or.inl fun heq => hgW ((hzW_stab g hg).1 heq))
      refine ⟨hComb.1, hComb.2.1, hComb.2.2.1, ?_, ?_, hComb.2.2.2.2.2⟩
      · change (combineSLPsP f a M zW zSub ewCosets.tail |>.run O).gates.length + 3 ≤
          10 * r ^ 2 * (potLog E (.node cs) - potLog UW outW.tree)
        rw [hComb.2.2.2.1]; exact gates_combine_bound hzW_gates hGS' hD_split
      · change (combineSLPsP f a M zW zSub ewCosets.tail |>.run O).deg ≤
          2 * r ^ 2 + 4 * r * (potLog E (.node cs) - potLog UW outW.tree)
        exact hComb.2.2.2.2.1.trans (deg_combine_bound hr_ge1 (by omega) hDS_pos hD_split hzW_deg hDegS')

end CaseIIISub

end GaloisGroups.E2E.Primitive
