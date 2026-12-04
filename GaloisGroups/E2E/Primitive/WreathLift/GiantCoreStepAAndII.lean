import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSpecBranches

/-!
# Branch Correctness Proofs for `GiantCoreTree` (`O2_GiantCoreTree.md` Theorem 2.4): Step A & Case II

This module proves correctness of Step A (intransitive and imprimitive root refinements with
factor-`4` potential drop) and Case II (small-degree and Praeger–Saxl primitive non-giant branch):
1. `stepA1_invariants` (intransitive top action).
2. `stepA2_invariants` (imprimitive top action via `findBlockSystemP`).
3. `caseII_spec` (using `PraegerSaxl1980` when `d ≥ 5`, CFSG-free).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Step A root-refinement invariants (`stepA1_invariants`, `stepA2_invariants`) -/

section StepASpec

/-- Helper for Step A.1: invariants of a single orbit/complement sub-node `mkSub idxs`. -/
private theorem stepA1_mkSub_invariants {n : ℕ} {cs : List (RootTree n)}
    (hd2 : 2 ≤ cs.length) (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup)
    {A : Subgroup (Perm (Fin n))} (hAaut : InAutTree A (.node cs))
    (mkSub : List (Fin cs.length) → RootTree n)
    (hmk1 : ∀ i, mkSub [i] = cs[i])
    (hmk2 : ∀ i0 i1 tl, mkSub (i0 :: i1 :: tl) = .node ((i0 :: i1 :: tl).map fun i => cs[i]))
    (idxs : List (Fin cs.length)) (hpos : 1 ≤ idxs.length) (hnd_i : idxs.Nodup)
    (hinv_i : ∀ g ∈ A, ∀ i : Fin cs.length, topPermOfTree cs g i ∈ idxs ↔ i ∈ idxs) :
    (mkSub idxs).Valid ∧
    (∀ x, x ∈ (mkSub idxs).leaves ↔ ∃ i ∈ idxs, x ∈ cs[i].leaves) ∧
    InAutTree A (mkSub idxs) ∧
    treePotential A (mkSub idxs) ≤
      (if 2 ≤ idxs.length then 2 ^ (3 * idxs.length - 4) else 1) *
        (idxs.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod := by
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  cases idxs with
  | nil => simp at hpos
  | cons i0 tl =>
    cases tl with
    | nil =>
      rw [hmk1 i0]
      have hfix0 : ∀ g ∈ A, topPermOfTree cs g i0 = i0 := fun g hg => by
        simpa using (hinv_i g hg i0).2 (by simp)
      have hA_i0 : A ≤ autTree cs[i0] := fun g hg => by
        have hsp := topPermOfTree_spec hVnode (hAaut hg) i0
        exact (congrArg (fun idx => cs[idx]) (hfix0 g hg)) ▸ hsp
      refine ⟨hch cs[i0] (List.getElem_mem _), fun x => by simp, hA_i0, ?_⟩
      simp only [List.length_singleton, show ¬(2 ≤ 1) by omega, ↓reduceIte,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_mul, mul_one,
        inf_eq_left.2 hA_i0, le_refl]
    | cons i1 tl' =>
      rw [hmk2 i0 i1 tl']
      let L : List (Fin cs.length) := i0 :: i1 :: tl'
      have hL2 : 2 ≤ L.length := by simp [L]
      have hVsub : (RootTree.node (L.map fun i => cs[i])).Valid := by
        refine RootTree.Valid.node (by simp [hL2]) (fun c hc => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc; exact hch cs[i] (List.getElem_mem _)) ?_
        have aux : ∀ l : List (Fin cs.length), l.Nodup →
            (RootTree.leavesList (l.map fun i => cs[i])).Nodup := by
          intro l; induction l with
          | nil => intro _; simp [RootTree.leavesList]
          | cons a rest ihL =>
            intro hl
            obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.1 hl
            simp only [List.map_cons, RootTree.leavesList, List.nodup_append]
            refine ⟨RootTree.leaves_nodup_of_valid (hch cs[a] (List.getElem_mem _)),
              ihL hrest_nd, fun x hx y hy hxy => ?_⟩
            subst hxy
            rw [RootTree.leavesList_eq_flatMap, List.mem_flatMap] at hy
            obtain ⟨c', hc', hxc'⟩ := hy
            obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc'
            exact RootTree.leaves_disjoint_of_valid hnd (fun h => by subst h; exact ha_not hb) hx hxc'
        exact aux L hnd_i
      have hleaves_sub : ∀ x, x ∈ (RootTree.node (L.map fun i => cs[i])).leaves ↔ ∃ i ∈ L, x ∈ cs[i].leaves := by
        intro x
        simp only [RootTree.leaves, RootTree.leavesList_eq_flatMap, List.mem_flatMap, List.mem_map]
        exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, hxi⟩ => ⟨i, hi, hxi⟩,
               fun ⟨i, hi, hxi⟩ => ⟨cs[i], ⟨i, hi, rfl⟩, hxi⟩⟩
      have hAut_sub : InAutTree A (.node (L.map fun i => cs[i])) := by
        intro g hg
        have hbij : ∀ j : Fin L.length, ∃ k : Fin L.length, topPermOfTree cs g L[j] = L[k] := by
          intro j
          have hmem : topPermOfTree cs g L[j] ∈ L := (hinv_i g hg L[j]).2 (List.getElem_mem j.isLt)
          obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 hmem
          exact ⟨⟨k, hk⟩, hkeq.symm⟩
        obtain ⟨fL, hfL_spec⟩ : ∃ fL : Fin L.length → Fin L.length,
            ∀ j : Fin L.length, topPermOfTree cs g L[j] = L[fL j] :=
          ⟨fun j => (hbij j).choose, fun j => (hbij j).choose_spec⟩
        have hfL_inj : Function.Injective fL := fun j₁ j₂ heq => by
          have h12 : L[fL j₁] = L[fL j₂] := congrArg (fun k : Fin L.length => L[k]) heq
          exact (List.nodup_iff_injective_getElem.1 hnd_i)
            ((topPermOfTree cs g).injective (((hfL_spec j₁).trans h12).trans (hfL_spec j₂).symm))
        let eL : Perm (Fin L.length) := Equiv.ofBijective fL (Finite.injective_iff_bijective.1 hfL_inj)
        let τ : Perm (Fin (L.map fun i => cs[i]).length) := (finCongr (List.length_map _)).symm.permCongr eL
        refine TreeMapsTo.node rfl τ fun j => ?_
        let j0 : Fin L.length := finCongr (List.length_map _) j
        have htau : (τ j).1 = (fL j0).1 := by
          simp [τ, eL, j0, Equiv.permCongr_apply, Equiv.ofBijective_apply, finCongr_apply]
        simp only [Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast]
        have hsp := topPermOfTree_spec hVnode (hAaut hg) L[j0]
        have hL_eq : L[(τ j).1]'(by simpa using (τ j).isLt) = L[fL j0] :=
          congrArg (fun k : Fin L.length => L[k]) (Fin.ext htau : (⟨(τ j).1, by simpa using (τ j).isLt⟩ : Fin L.length) = fL j0)
        have hcs_eq : cs[topPermOfTree cs g L[j0]] = cs[L[(τ j).1]'(by simpa using (τ j).isLt)] :=
          congrArg (fun idx => cs[idx]) ((hfL_spec j0).trans hL_eq.symm)
        exact hcs_eq ▸ hsp
      have hlist_prod_aux : ∀ l : List (Fin cs.length),
          treePotentialList A (l.map fun i => cs[i]) =
            (l.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod := fun l => by
        induction l with
        | nil => simp [treePotentialList]
        | cons a rest ihL => simp only [List.map_cons, treePotentialList, List.prod_cons, ihL]
      refine ⟨hVsub, hleaves_sub, hAut_sub, ?_⟩
      change treePotential A (.node (L.map fun i => cs[i])) ≤ _
      simp only [treePotential, List.length_map, hL2, ↓reduceIte, hlist_prod_aux L]
      exact Nat.mul_le_mul_right _ (phi_le_half_eight_pow _ hL2)

/-- Helper: product over `List.finRange l.length` of child potentials equals `treePotentialList`. -/
private theorem prod_finRange_eq_treePotentialList {n : ℕ} (A : Subgroup (Perm (Fin n)))
    (l : List (RootTree n)) :
    ((List.finRange l.length).map fun i => treePotential (A ⊓ autTree l[i]) l[i]).prod =
      treePotentialList A l := by
  have hmap : ((List.finRange l.length).map fun i => treePotential (A ⊓ autTree l[i]) l[i]) =
      l.map (fun c => treePotential (A ⊓ autTree c) c) := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp
  rw [hmap]; clear hmap
  induction l with
  | nil => simp [treePotentialList]
  | cons c tl ih => simp only [List.map_cons, List.prod_cons, treePotentialList, ih]

/-- Helper for Step A.2: inner `TreeMapsTo` between two equal-size blocks `B₁`, `B₂`. -/
private theorem stepA2_block_mapsTo {n : ℕ} {cs : List (RootTree n)}
    (hVnode : (RootTree.node cs).Valid) {g : Perm (Fin n)} (hg : TreeMapsTo g (.node cs) (.node cs))
    {B₁ B₂ : List (Fin cs.length)} (hnd₁ : B₁.Nodup) (hlen : B₁.length = B₂.length)
    (hmap : ∀ i ∈ B₁, topPermOfTree cs g i ∈ B₂) :
    TreeMapsTo g (.node (B₁.map fun i => cs[i])) (.node (B₂.map fun i => cs[i])) := by
  have hlen_eq : (B₁.map fun i => cs[i]).length = (B₂.map fun i => cs[i]).length := by
    simp only [List.length_map]; exact hlen
  have hbij : ∀ idx : Fin B₁.length, ∃ idx' : Fin B₂.length, topPermOfTree cs g B₁[idx] = B₂[idx'] := by
    intro idx
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 (hmap B₁[idx] (List.getElem_mem idx.isLt))
    exact ⟨⟨k, hk⟩, hkeq.symm⟩
  obtain ⟨fIn, hfIn_spec⟩ : ∃ fIn : Fin B₁.length → Fin B₁.length,
      ∀ idx : Fin B₁.length, topPermOfTree cs g B₁[idx] = B₂[finCongr hlen (fIn idx)] :=
    ⟨fun idx => finCongr hlen.symm (hbij idx).choose,
     fun idx => (hbij idx).choose_spec.trans
       (congrArg (fun k : Fin B₂.length => B₂[k])
         (Equiv.apply_symm_apply (finCongr hlen) (hbij idx).choose).symm)⟩
  have hfIn_inj : Function.Injective fIn := fun a₁ a₂ heq => by
    have h12 : B₂[finCongr hlen (fIn a₁)] = B₂[finCongr hlen (fIn a₂)] :=
      congrArg (fun k : Fin B₁.length => B₂[finCongr hlen k]) heq
    exact (List.nodup_iff_injective_getElem.1 hnd₁)
      ((topPermOfTree cs g).injective (((hfIn_spec a₁).trans h12).trans (hfIn_spec a₂).symm))
  let eIn : Perm (Fin B₁.length) := Equiv.ofBijective fIn (Finite.injective_iff_bijective.1 hfIn_inj)
  let τIn : Perm (Fin (B₁.map fun i => cs[i]).length) :=
    (finCongr (List.length_map _)).symm.permCongr eIn
  refine TreeMapsTo.node hlen_eq τIn fun idx => ?_
  let idx0 : Fin B₁.length := finCongr (List.length_map _) idx
  have hidx_tau : (τIn idx).1 = (fIn idx0).1 := by
    simp [τIn, eIn, idx0, Equiv.permCongr_apply, Equiv.ofBijective_apply, finCongr_apply]
  simp only [Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast]
  have hsp := topPermOfTree_spec hVnode hg B₁[idx0]
  have hτ_lt : (τIn idx).1 < B₂.length := by rw [← hlen]; simpa using (τIn idx).isLt
  have hB_eq : B₂[(τIn idx).1]'hτ_lt = B₂[finCongr hlen (fIn idx0)] :=
    congrArg (fun k : Fin B₂.length => B₂[k])
      (Fin.ext hidx_tau : (⟨(τIn idx).1, hτ_lt⟩ : Fin B₂.length) =
        finCongr hlen (fIn idx0))
  have hcs_eq : cs[topPermOfTree cs g B₁[idx0]] = cs[B₂[(τIn idx).1]'hτ_lt] :=
    congrArg (fun k => cs[k]) ((hfIn_spec idx0).trans hB_eq.symm)
  exact hcs_eq ▸ hsp

/-- Helper for Step A.2: block refinement tree `T_ref` is invariant under `A`. -/
private theorem stepA2_inAutTree {n : ℕ} {cs : List (RootTree n)}
    (hVnode : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin n))} {reds : List (Perm (Fin n))}
    (hAaut : InAutTree A (.node cs))
    (htop_gen : ∀ σ : Perm (Fin cs.length), σ ∈ genGroup (reds.map (topPermOfTree cs)) ↔ ∃ g ∈ A, topPermOfTree cs g = σ)
    {blocks : List (List (Fin cs.length))}
    (hBsys : IsBlockSystemOf blocks (reds.map (topPermOfTree cs)))
    (hBnd : ∀ B ∈ blocks, B.Nodup)
    (hBlen_eq : ∀ j₁ j₂ : Fin blocks.length, blocks[j₁].length = blocks[j₂].length) :
    InAutTree A (.node (blocks.map fun B => .node (B.map fun i => cs[i]))) := by
  have hBne := hBsys.1
  have hBpart := hBsys.2.1
  intro g hg
  have hσ_mem := (htop_gen (topPermOfTree cs g)).2 ⟨g, hg, rfl⟩
  have hblk_map : ∀ j : Fin blocks.length,
      ∃ j' : Fin blocks.length, ∀ i ∈ blocks[j], topPermOfTree cs g i ∈ blocks[j'] :=
    fun j => isBlockSystemOf_genGroup' hBsys (topPermOfTree cs g) hσ_mem j
  obtain ⟨fB, hfB_spec⟩ : ∃ fB : Fin blocks.length → Fin blocks.length,
      ∀ j, ∀ i ∈ blocks[j], topPermOfTree cs g i ∈ blocks[fB j] :=
    ⟨fun j => (hblk_map j).choose, fun j => (hblk_map j).choose_spec⟩
  have hfB_inj : Function.Injective fB := fun j₁ j₂ heq => by
    obtain ⟨x₁, hx₁⟩ := List.exists_mem_of_ne_nil blocks[j₁] (hBne j₁)
    obtain ⟨j'inv, hj'inv⟩ := isBlockSystemOf_genGroup' hBsys (topPermOfTree cs g)⁻¹
      ((genGroup _).inv_mem hσ_mem) (fB j₁)
    have h1 : topPermOfTree cs g x₁ ∈ blocks[fB j₁] := hfB_spec j₁ x₁ hx₁
    have h1back : x₁ ∈ blocks[j'inv] := by simpa using hj'inv _ h1
    have hj1_eq : j'inv = j₁ := (hBpart x₁).unique h1back hx₁
    obtain ⟨x₂, hx₂⟩ := List.exists_mem_of_ne_nil blocks[j₂] (hBne j₂)
    have h2 : topPermOfTree cs g x₂ ∈ blocks[fB j₁] :=
      (congrArg (fun k : Fin blocks.length => blocks[k]) heq.symm) ▸ hfB_spec j₂ x₂ hx₂
    have h2back : x₂ ∈ blocks[j'inv] := by simpa using hj'inv _ h2
    have hj2_eq : j'inv = j₂ := (hBpart x₂).unique h2back hx₂
    exact hj1_eq.symm.trans hj2_eq
  let eB : Perm (Fin blocks.length) := Equiv.ofBijective fB (Finite.injective_iff_bijective.1 hfB_inj)
  let τB : Perm (Fin (blocks.map fun B => RootTree.node (B.map fun i => cs[i])).length) :=
    (finCongr (List.length_map _)).symm.permCongr eB
  refine TreeMapsTo.node rfl τB fun j => ?_
  let j0 : Fin blocks.length := finCongr (List.length_map _) j
  have hj_tau : (τB j).1 = (fB j0).1 := by
    simp [τB, eB, j0, Equiv.permCongr_apply, Equiv.ofBijective_apply, finCongr_apply]
  simp only [Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast]
  have hblk_eq : blocks[(τB j).1]'(by simpa using (τB j).isLt) = blocks[fB j0] :=
    congrArg (fun k : Fin blocks.length => blocks[k])
      (Fin.ext hj_tau : (⟨(τB j).1, by simpa using (τB j).isLt⟩ : Fin blocks.length) = fB j0)
  rw [hblk_eq]
  change TreeMapsTo g (.node (blocks[j0].map fun i => cs[i])) (.node (blocks[fB j0].map fun i => cs[i]))
  exact stepA2_block_mapsTo hVnode (hAaut hg) (hBnd blocks[j0] (List.getElem_mem j0.isLt))
    (hBlen_eq j0 (fB j0)) (hfB_spec j0)

/-- Helper for Step A.2: an imprimitive transitive top action has `nodeActionOf A cs = .other`. -/
private theorem stepA2_nodeAction_other {n : ℕ} {cs : List (RootTree n)}
    (hd2 : 2 ≤ cs.length) {A : Subgroup (Perm (Fin n))} {reds : List (Perm (Fin n))}
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (htop_gen : ∀ σ : Perm (Fin cs.length), σ ∈ genGroup (reds.map (topPermOfTree cs)) ↔ ∃ g ∈ A, topPermOfTree cs g = σ)
    {blocks : List (List (Fin cs.length))} {b : ℕ}
    (hk_gt1 : 1 < blocks.length) (hb2 : 2 ≤ b)
    (hB_eq_b : ∀ B ∈ blocks, B.length = b)
    (hBsys : IsBlockSystemOf blocks (reds.map (topPermOfTree cs)))
    (hBnd : ∀ B ∈ blocks, B.Nodup) :
    nodeActionOf A cs = .other := by
  have hBne := hBsys.1
  have hBpart := hBsys.2.1
  have hNotTriv : ¬ ∀ g ∈ A, topPermOfTree cs g = 1 := by
    intro htriv
    obtain ⟨g, hg, h01⟩ := htrans ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [htriv g hg] at h01
    exact absurd (congrArg (Fin.val : Fin cs.length → ℕ) h01) (by simp)
  have hNotFull : ¬ ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ := by
    intro hfull
    set B0 := blocks[0]'(by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ B0, ∃ y ∈ B0, x ≠ y := by
      have hlen0 : 2 ≤ B0.length := by rw [hB_eq_b B0 (List.getElem_mem _)]; exact hb2
      have hnd0 := hBnd B0 (List.getElem_mem (by omega : 0 < blocks.length))
      refine ⟨B0[0], List.getElem_mem _, B0[1], List.getElem_mem _, fun h => ?_⟩
      have h01 := (List.nodup_iff_injective_getElem.1 hnd0)
        (show B0[(⟨0, by omega⟩ : Fin B0.length)] = B0[(⟨1, by omega⟩ : Fin B0.length)] from h)
      exact absurd (congrArg (Fin.val : Fin B0.length → ℕ) h01) (by simp)
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (blocks[1]'(by omega)) (hBne ⟨1, by omega⟩)
    have hxz : x ≠ z := fun h => by
      have h01 : (⟨0, by omega⟩ : Fin blocks.length) = ⟨1, by omega⟩ := (hBpart x).unique hx (h ▸ hz)
      exact absurd (congrArg (Fin.val : Fin blocks.length → ℕ) h01) (by simp)
    have hyz : y ≠ z := fun h => by
      have h01 : (⟨0, by omega⟩ : Fin blocks.length) = ⟨1, by omega⟩ := (hBpart y).unique hy (h ▸ hz)
      exact absurd (congrArg (Fin.val : Fin blocks.length → ℕ) h01) (by simp)
    obtain ⟨g, hg, hgswap⟩ := hfull (Equiv.swap y z)
    obtain ⟨j', hj'⟩ := isBlockSystemOf_genGroup' hBsys (topPermOfTree cs g)
      ((htop_gen _).2 ⟨g, hg, rfl⟩) ⟨0, by omega⟩
    have hx' : x ∈ blocks[j'] := by
      have := hj' x hx; rw [hgswap, Equiv.swap_apply_of_ne_of_ne hxy hxz] at this; exact this
    have hz' : z ∈ blocks[j'] := by
      have := hj' y hy; rw [hgswap, Equiv.swap_apply_left] at this; exact this
    have hj'0 : j' = ⟨0, by omega⟩ := (hBpart x).unique hx' hx
    have hj'1 : j' = ⟨1, by omega⟩ := (hBpart z).unique hz' hz
    exact absurd (congrArg (Fin.val : Fin blocks.length → ℕ) (hj'0.symm.trans hj'1)) (by simp)
  unfold nodeActionOf
  rw [ite_eq_right (fun h => absurd h hNotTriv), ite_eq_right (fun h => absurd h hNotFull)]

/-- Helper for Step A.2: product over blocks of child weights equals product over `finRange`. -/
private theorem stepA2_blocks_prod {d : ℕ} {blocks : List (List (Fin d))}
    (hBpart : ∀ x : Fin d, ∃! j : Fin blocks.length, x ∈ blocks[j])
    (hBnd : ∀ B ∈ blocks, B.Nodup) (w : Fin d → ℕ) :
    (blocks.map fun B => (B.map w).prod).prod = ((List.finRange d).map w).prod := by
  have hflat_perm : blocks.flatten.Perm (List.finRange d) := by
    have hnd_flat : blocks.flatten.Nodup := by
      have haux : ∀ (l : List (Fin blocks.length)), l.Nodup → (l.map fun j => blocks[j]).flatten.Nodup := by
        intro l; induction l with
        | nil => intro _; simp
        | cons j tl ih =>
          intro hl; obtain ⟨hj, htl⟩ := List.nodup_cons.1 hl
          simp only [List.map_cons, List.flatten_cons, List.nodup_append]
          refine ⟨hBnd _ (List.getElem_mem _), ih htl, fun x hx y hy hxy => ?_⟩
          subst hxy
          rw [List.mem_flatten] at hy
          obtain ⟨B', hB', hxB'⟩ := hy; obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hB'
          have heq := (hBpart x).unique hx hxB'
          subst heq; exact hj hj'
      have hmap_eq : blocks = (List.finRange blocks.length).map fun j => blocks[j] := by
        apply List.ext_getElem (by simp); intro j _ _; simp
      rw [hmap_eq]; exact haux _ (List.nodup_finRange _)
    refine (List.perm_ext_iff_of_nodup hnd_flat (List.nodup_finRange _)).2 fun i => ?_
    simp only [List.mem_flatten, List.mem_finRange, iff_true]
    obtain ⟨j, hj, -⟩ := hBpart i
    exact ⟨blocks[j], List.getElem_mem _, hj⟩
  have hmap_prod : ∀ l : List (List (Fin d)),
      (l.map fun B => (B.map w).prod).prod = (l.flatten.map w).prod := fun l => by
    induction l with
    | nil => simp
    | cons B tl ih => simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.map_append, List.prod_append, ih]
  rw [hmap_prod blocks, (hflat_perm.map w).prod_eq]

/-- Helper: `treePotentialList A (l.map g)` equals the product of child potentials along `g`. -/
private theorem treePotentialList_map_eq {n : ℕ} {α : Type*} (A : Subgroup (Perm (Fin n)))
    (g : α → RootTree n) (l : List α) :
    treePotentialList A (l.map g) = (l.map fun x => treePotential (A ⊓ autTree (g x)) (g x)).prod := by
  induction l with
  | nil => simp [treePotentialList]
  | cons x tl ih => simp only [List.map_cons, treePotentialList, List.prod_cons, ih]

/-- Helper: polymorphic block-product upper bound. -/
private theorem mul_prod_blocks_le {α : Type*} (F : List α → ℕ) (G : α → ℕ) (C : ℕ)
    (l : List (List α)) (h : ∀ B ∈ l, F B ≤ C * (B.map G).prod) :
    (l.map F).prod ≤ C ^ l.length * (l.map fun B => (B.map G).prod).prod := by
  induction l with
  | nil => simp
  | cons B tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    calc F B * (tl.map F).prod
        ≤ (C * (B.map G).prod) * (C ^ tl.length * (tl.map fun B => (B.map G).prod).prod) :=
          Nat.mul_le_mul (h B (by simp)) (ih fun B' hB' => h B' (by simp [hB']))
      _ = (C * C ^ tl.length) * ((B.map G).prod * (tl.map fun B => (B.map G).prod).prod) :=
          mul_mul_mul_comm _ _ _ _

/-- Helper: `phi a d ≤ phi .fullSym d` for all `a` and `d`. -/
private theorem phi_le_fullSym (a : NodeAction) (d : ℕ) : phi a d ≤ phi .fullSym d := by
  cases a with
  | triv => simp only [phi]; split_ifs <;> exact Nat.one_le_pow _ _ (by norm_num)
  | fullSym => exact le_rfl
  | other => simp only [phi]; split_ifs with h5; exact Nat.pow_le_pow_right (by norm_num) (by omega); exact le_rfl

/-- Helper for Step A.2: factor-`4` potential drop for a nontrivial block refinement. -/
private theorem stepA2_pot_drop {n : ℕ} {cs : List (RootTree n)}
    (hd2 : 2 ≤ cs.length) (_hch : ∀ c ∈ cs, c.Valid) (_hnd : (RootTree.node cs).leaves.Nodup)
    {A : Subgroup (Perm (Fin n))} {reds : List (Perm (Fin n))}
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (htop_gen : ∀ σ : Perm (Fin cs.length), σ ∈ genGroup (reds.map (topPermOfTree cs)) ↔ ∃ g ∈ A, topPermOfTree cs g = σ)
    {blocks : List (List (Fin cs.length))} {b : ℕ}
    (hk_gt1 : 1 < blocks.length) (hb2 : 2 ≤ b) (hbd : b * blocks.length = cs.length)
    (hB_eq_b : ∀ B ∈ blocks, B.length = b)
    (hBsys : IsBlockSystemOf blocks (reds.map (topPermOfTree cs)))
    (hBnd : ∀ B ∈ blocks, B.Nodup) :
    4 * treePotential A (.node (blocks.map fun B => .node (B.map fun i => cs[i]))) ≤
      treePotential A (.node cs) := by
  have hact_cs : nodeActionOf A cs = .other :=
    stepA2_nodeAction_other hd2 htrans htop_gen hk_gt1 hb2 hB_eq_b hBsys hBnd
  set T_blocks : List (RootTree n) := blocks.map fun B => .node (B.map fun i => cs[i])
  have hT_len : T_blocks.length = blocks.length := List.length_map _
  have hphi_top : phi (nodeActionOf A T_blocks) blocks.length ≤ phi .fullSym blocks.length :=
    phi_le_fullSym _ _
  have hchild_pot : ∀ B ∈ blocks,
      treePotential (A ⊓ autTree (.node (B.map fun i => cs[i]))) (.node (B.map fun i => cs[i])) ≤
        2 ^ (3 * b - 4) * (B.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod := by
    intro B hB
    have hBb : B.length = b := hB_eq_b B hB
    have hlist_le : treePotentialList (A ⊓ autTree (.node (B.map fun i => cs[i]))) (B.map fun i => cs[i]) ≤
        (B.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod :=
      (treePotentialList_mono (W := A ⊓ autTree (.node (B.map fun i => cs[i])))
        (A := A) inf_le_left (B.map fun i => cs[i])).trans_eq
        (treePotentialList_map_eq A (fun i => cs[i]) B)
    rw [treePotential, List.length_map, hBb]
    exact Nat.mul_le_mul (phi_le_half_eight_pow _ hb2) hlist_le
  have hlist_blocks : treePotentialList A T_blocks ≤
      (2 ^ (3 * b - 4)) ^ blocks.length *
        (blocks.map fun B => (B.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod).prod := by
    rw [show T_blocks = blocks.map fun B => .node (B.map fun i => cs[i]) from rfl, treePotentialList_map_eq]
    exact mul_prod_blocks_le
      (fun B => treePotential (A ⊓ autTree (.node (B.map fun i => cs[i]))) (.node (B.map fun i => cs[i])))
      (fun i => treePotential (A ⊓ autTree cs[i]) cs[i]) (2 ^ (3 * b - 4)) blocks hchild_pot
  have hflat_prod : (blocks.map fun B => (B.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod).prod =
      treePotentialList A cs :=
    (stepA2_blocks_prod hBsys.2.1 hBnd (fun i => treePotential (A ⊓ autTree cs[i]) cs[i])).trans
      (prod_finRange_eq_treePotentialList A cs)
  rw [hflat_prod] at hlist_blocks
  have hdrop := root_refinement_imprimitive_drop hb2 (by omega : 2 ≤ blocks.length)
  rw [hbd] at hdrop
  rw [treePotential, hT_len, treePotential, hact_cs, phi]
  exact ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul hphi_top hlist_blocks)).trans_eq
    (by simp only [Nat.mul_assoc])).trans (Nat.mul_le_mul_right _ hdrop)

/-- Step A.1 (intransitive root refinement): `T_ref = .node [mkSub idx1, mkSub idx2]` is valid,
preserves leaves, satisfies `InAutTree A T_ref` with trivial top action, and drops potential by
at least a factor of `4`. -/
theorem stepA1_invariants {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin n))} {reds : List (Perm (Fin n))}
    (hreds : genGroup reds = A) (hAaut : InAutTree A (.node cs))
    (h0 : 0 < cs.length)
    (hNotTriv : ¬ ∀ g ∈ A, topPermOfTree cs g = 1)
    (hOrbLt : ((orbit (reds.map (topPermOfTree cs)) ⟨0, h0⟩).map Prod.fst).length < cs.length) :
    let topGens := reds.map (topPermOfTree cs)
    let orb0 := (orbit topGens ⟨0, h0⟩).map Prod.fst
    let idx1 := (List.finRange cs.length).filter fun i => orb0.elem i
    let idx2 := (List.finRange cs.length).filter fun i => !(orb0.elem i)
    let mkSub : List (Fin cs.length) → RootTree n := fun idxs =>
      match idxs with
      | [i] => cs[i]
      | _ => .node (idxs.map fun i => cs[i])
    let T_ref : RootTree n := .node [mkSub idx1, mkSub idx2]
    T_ref.Valid ∧
    (∀ x, x ∈ T_ref.leaves ↔ x ∈ (RootTree.node cs).leaves) ∧
    InAutTree A T_ref ∧
    (∀ g ∈ A, topPermOfTree [mkSub idx1, mkSub idx2] g = 1) ∧
    4 * treePotential A T_ref ≤ treePotential A (.node cs) := by
  intro topGens orb0 idx1 idx2 mkSub T_ref
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have htop_gen := genGroup_topGens_eq hVnode hreds hAaut
  have horb_iff : ∀ i : Fin cs.length, i ∈ orb0 ↔ ∃ g ∈ A, topPermOfTree cs g ⟨0, h0⟩ = i := by
    intro i
    change i ∈ orbKeys (orbit topGens ⟨0, h0⟩) ↔ _
    rw [mem_orbKeys_iff (oValid_orbit topGens ⟨0, h0⟩) (orbit_closed topGens ⟨0, h0⟩)
      (prefix_orbit topGens ⟨0, h0⟩)]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; obtain ⟨g, hg, rfl⟩ := (htop_gen σ).1 hσ; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨topPermOfTree cs g, (htop_gen _).2 ⟨g, hg, rfl⟩, rfl⟩
  have horb_inv : ∀ g ∈ A, ∀ i : Fin cs.length, topPermOfTree cs g i ∈ orb0 ↔ i ∈ orb0 := by
    intro g hg i
    rw [horb_iff, horb_iff]
    constructor
    · rintro ⟨h, hh, htop⟩
      refine ⟨g⁻¹ * h, A.mul_mem (A.inv_mem hg) hh, ?_⟩
      have hm := (topHom hVnode).map_mul ⟨g⁻¹, hAaut (A.inv_mem hg)⟩ ⟨h, hAaut hh⟩
      have hi := (topHom hVnode).map_inv ⟨g, hAaut hg⟩
      change topPermOfTree cs (g⁻¹ * h) = topPermOfTree cs g⁻¹ * topPermOfTree cs h at hm
      change topPermOfTree cs g⁻¹ = (topPermOfTree cs g)⁻¹ at hi
      rw [hm, hi, Perm.mul_apply, htop, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    · rintro ⟨h, hh, htop⟩
      refine ⟨g * h, A.mul_mem hg hh, ?_⟩
      have hm := (topHom hVnode).map_mul ⟨g, hAaut hg⟩ ⟨h, hAaut hh⟩
      change topPermOfTree cs (g * h) = topPermOfTree cs g * topPermOfTree cs h at hm
      rw [hm, Perm.mul_apply, htop]
  have hidx1_iff : ∀ i : Fin cs.length, i ∈ idx1 ↔ i ∈ orb0 := by intro i; simp [idx1]
  have hidx2_iff : ∀ i : Fin cs.length, i ∈ idx2 ↔ i ∉ orb0 := by intro i; simp [idx2]
  have hidx1_nd : idx1.Nodup := (List.nodup_finRange _).filter _
  have hidx2_nd : idx2.Nodup := (List.nodup_finRange _).filter _
  have h0_in_idx1 : ⟨0, h0⟩ ∈ idx1 := (hidx1_iff _).2 ((horb_iff _).2 ⟨1, A.one_mem, by
    have h1 : topPermOfTree cs 1 = 1 := (topHom hVnode).map_one
    rw [h1]; rfl⟩)
  have hlen1_pos : 1 ≤ idx1.length := List.length_pos_of_mem h0_in_idx1
  have hlen1_eq : idx1.length = orb0.length := by
    have hperm : idx1.Perm orb0 :=
      (List.perm_ext_iff_of_nodup hidx1_nd (nodup_orbit topGens ⟨0, h0⟩)).2 hidx1_iff
    exact hperm.length_eq
  have hlen_sum : idx1.length + idx2.length = cs.length := by
    have hpart := length_filter_add_length_filter_not (fun i : Fin cs.length => orb0.elem i) (List.finRange cs.length)
    simpa [idx1, idx2] using hpart
  have hOrbLt' : orb0.length < cs.length := hOrbLt
  have hlen2_pos : 1 ≤ idx2.length := by omega
  have hd3 : 3 ≤ cs.length := by
    by_contra hlt; push Not at hlt
    have hd_eq2 : cs.length = 2 := by omega
    have hlen1_1 : idx1.length = 1 := by omega
    obtain ⟨g, hg, hgne⟩ : ∃ g ∈ A, topPermOfTree cs g ≠ 1 := by
      by_contra hall; push Not at hall; exact hNotTriv hall
    have hg0 : topPermOfTree cs g ⟨0, h0⟩ = ⟨0, h0⟩ := by
      have hmem : topPermOfTree cs g ⟨0, h0⟩ ∈ idx1 := (hidx1_iff _).2 ((horb_iff _).2 ⟨g, hg, rfl⟩)
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen1_1
      rw [ha] at hmem h0_in_idx1
      simp only [List.mem_singleton] at hmem h0_in_idx1
      exact hmem.trans h0_in_idx1.symm
    have hg1 : topPermOfTree cs g ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
      have hne : topPermOfTree cs g ⟨1, by omega⟩ ≠ ⟨0, h0⟩ := by
        rw [← hg0]; exact (topPermOfTree cs g).injective.ne (by simp [Fin.ext_iff])
      have hlt2 := (topPermOfTree cs g ⟨1, by omega⟩).2
      apply Fin.ext
      simp only [Fin.val_mk]
      have : (topPermOfTree cs g ⟨1, by omega⟩).1 ≠ 0 := fun h => hne (Fin.ext h)
      omega
    apply hgne; ext i
    have hi2 := i.2
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h
    · have : i = ⟨0, h0⟩ := Fin.ext h; rw [this, hg0]; rfl
    · have : i = ⟨1, by omega⟩ := Fin.ext h; rw [this, hg1]; rfl
  have hsub1 := stepA1_mkSub_invariants hd2 hch hnd hAaut mkSub (fun _ => rfl) (fun _ _ _ => rfl)
    idx1 hlen1_pos hidx1_nd fun g hg i => by rw [hidx1_iff, hidx1_iff]; exact horb_inv g hg i
  have hsub2 := stepA1_mkSub_invariants hd2 hch hnd hAaut mkSub (fun _ => rfl) (fun _ _ _ => rfl)
    idx2 hlen2_pos hidx2_nd fun g hg i => by rw [hidx2_iff, hidx2_iff]; exact not_congr (horb_inv g hg i)
  have hVref : T_ref.Valid := by
    refine RootTree.Valid.node (by simp) (fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl; exact hsub1.1; exact hsub2.1) ?_
    simp only [RootTree.leaves, RootTree.leavesList, List.append_nil, List.nodup_append]
    refine ⟨RootTree.leaves_nodup_of_valid hsub1.1, RootTree.leaves_nodup_of_valid hsub2.1,
      fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨i, hi, hxi⟩ := (hsub1.2.1 x).1 hx
    obtain ⟨j, hj, hxj⟩ := (hsub2.2.1 x).1 hy
    have hij : i ≠ j := fun h => by
      subst h; exact ((hidx2_iff i).1 hj) ((hidx1_iff i).1 hi)
    exact RootTree.leaves_disjoint_of_valid hnd hij hxi hxj
  have hleaves_ref : ∀ x, x ∈ T_ref.leaves ↔ x ∈ (RootTree.node cs).leaves := by
    intro x
    simp only [T_ref, RootTree.leaves, RootTree.leavesList, List.append_nil, List.mem_append,
      hsub1.2.1, hsub2.2.1, RootTree.leavesList_eq_flatMap, List.mem_flatMap]
    constructor
    · rintro (⟨i, _, hxi⟩ | ⟨i, _, hxi⟩)
      · exact ⟨cs[i], List.getElem_mem _, hxi⟩
      · exact ⟨cs[i], List.getElem_mem _, hxi⟩
    · rintro ⟨c, hc, hxc⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      by_cases hmem : ⟨i, hi⟩ ∈ orb0
      · exact Or.inl ⟨⟨i, hi⟩, (hidx1_iff _).2 hmem, hxc⟩
      · exact Or.inr ⟨⟨i, hi⟩, (hidx2_iff _).2 hmem, hxc⟩
  have hAut_ref : InAutTree A T_ref := fun g hg =>
    TreeMapsTo.node rfl 1 fun i =>
      match i with
      | ⟨0, _⟩ => hsub1.2.2.1 hg
      | ⟨1, _⟩ => hsub2.2.2.1 hg
  have hTopTriv_ref : ∀ g ∈ A, topPermOfTree [mkSub idx1, mkSub idx2] g = 1 := fun g hg =>
    topPermOfTree_unique hVref fun i =>
      match i with
      | ⟨0, _⟩ => hsub1.2.2.1 hg
      | ⟨1, _⟩ => hsub2.2.2.1 hg
  have hpot_drop : 4 * treePotential A T_ref ≤ treePotential A (.node cs) := by
    have hact_ref : nodeActionOf A [mkSub idx1, mkSub idx2] = .triv := by
      unfold nodeActionOf; exact if_pos hTopTriv_ref
    have hnotFull : ¬ ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ := by
      intro hfull
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil idx2 (List.ne_nil_of_length_pos (by omega))
      obtain ⟨g, hg, hgj⟩ := hfull (Equiv.swap ⟨0, h0⟩ j)
      have hj_in : j ∈ orb0 := (horb_iff j).2 ⟨g, hg, by rw [hgj]; simp⟩
      exact ((hidx2_iff j).1 hj) hj_in
    have hact_cs : nodeActionOf A cs = .other := by
      unfold nodeActionOf; rw [if_neg hNotTriv, if_neg hnotFull]
    have hprod_eq : (idx1.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod *
        (idx2.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod =
        treePotentialList A cs := by
      have hgen : ∀ (l₁ l₂ : List (Fin cs.length)), l₁.Nodup → l₂.Nodup →
          (∀ a, a ∈ l₁ → a ∉ l₂) → (∀ i, i ∈ l₁ ∨ i ∈ l₂) →
          (l₁.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod *
            (l₂.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod =
          treePotentialList A cs := by
        intro l₁ l₂ h1 h2 hdisj hcov
        have hperm : (l₁ ++ l₂).Perm (List.finRange cs.length) :=
          (List.perm_ext_iff_of_nodup
            (List.nodup_append.2 ⟨h1, h2, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩)
            (List.nodup_finRange _)).2 fun i => by
              simp only [List.mem_append, List.mem_finRange, iff_true]; exact hcov i
        rw [← List.prod_append, ← List.map_append, (hperm.map _).prod_eq]
        exact prod_finRange_eq_treePotentialList A cs
      exact hgen idx1 idx2 hidx1_nd hidx2_nd
        (fun a ha hb => ((hidx2_iff a).1 hb) ((hidx1_iff a).1 ha))
        (fun i => by rw [hidx1_iff, hidx2_iff]; exact em _)
    have hTref_eq : treePotential A T_ref =
        treePotential A (mkSub idx1) * treePotential A (mkSub idx2) := by
      simp only [T_ref, treePotential, hact_ref, phi, one_mul, treePotentialList, mul_one,
        inf_eq_left.2 hsub1.2.2.1, inf_eq_left.2 hsub2.2.2.1]
    set c1 := if 2 ≤ idx1.length then 2 ^ (3 * idx1.length - 4) else 1
    set c2 := if 2 ≤ idx2.length then 2 ^ (3 * idx2.length - 4) else 1
    set p1 := (idx1.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod
    set p2 := (idx2.map fun i => treePotential (A ⊓ autTree cs[i]) cs[i]).prod
    have hdrop : 4 * (c1 * c2) ≤ 2 ^ (3 * cs.length - 5) :=
      root_refinement_intransitive_drop hd3 hlen1_pos hlen2_pos hlen_sum
    rw [hTref_eq, treePotential, hact_cs, phi]
    calc 4 * (treePotential A (mkSub idx1) * treePotential A (mkSub idx2))
        ≤ 4 * ((c1 * p1) * (c2 * p2)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul hsub1.2.2.2 hsub2.2.2.2)
      _ = (4 * (c1 * c2)) * (p1 * p2) := by ring
      _ ≤ 2 ^ (3 * cs.length - 5) * treePotentialList A cs := by
          rw [hprod_eq]; exact Nat.mul_le_mul_right _ hdrop
  exact ⟨hVref, hleaves_ref, hAut_ref, hTopTriv_ref, hpot_drop⟩

/-- Step A.2 (imprimitive root refinement): given a nontrivial block system `blocks` returned by
`findBlockSystemP`, `T_ref = .node (blocks.map fun B => .node (B.map fun i => cs[i]))` is valid,
preserves leaves, satisfies `InAutTree A T_ref`, and drops potential by at least a factor of `4`. -/
theorem stepA2_invariants {O : GOracle} {n : ℕ} {cs : List (RootTree n)}
    (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin n))} {reds : List (Perm (Fin n))}
    (hreds : genGroup reds = A) (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    {blocks : List (List (Fin cs.length))}
    (hBS : (findBlockSystemP cs.length (reds.map (topPermOfTree cs))).run O = some blocks) :
    let T_ref : RootTree n := .node (blocks.map fun B => .node (B.map fun i => cs[i]))
    T_ref.Valid ∧
    (∀ x, x ∈ T_ref.leaves ↔ x ∈ (RootTree.node cs).leaves) ∧
    InAutTree A T_ref ∧
    4 * treePotential A T_ref ≤ treePotential A (.node cs) := by
  intro T_ref
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have htop_gen := genGroup_topGens_eq hVnode hreds hAaut
  obtain ⟨hk_gt1, hk_lt, hBne, hBpart, hBinv⟩ := findBlockSystemP_sound O hBS
  have hBnd : ∀ B ∈ blocks, B.Nodup := findBlockSystemP_nodup O hBS
  have hBsys : IsBlockSystemOf blocks (reds.map (topPermOfTree cs)) := ⟨hBne, hBpart, hBinv⟩
  have hBlen_eq : ∀ (j₁ j₂ : Fin blocks.length), blocks[j₁].length = blocks[j₂].length := by
    have hle : ∀ (j₁ j₂ : Fin blocks.length), blocks[j₁].length ≤ blocks[j₂].length := by
      intro j₁ j₂
      obtain ⟨x₁, hx₁⟩ := List.exists_mem_of_ne_nil blocks[j₁] (hBne j₁)
      obtain ⟨x₂, hx₂⟩ := List.exists_mem_of_ne_nil blocks[j₂] (hBne j₂)
      obtain ⟨g, hg, hgx⟩ := htrans x₁ x₂
      obtain ⟨j', hj'⟩ := isBlockSystemOf_genGroup' hBsys (topPermOfTree cs g) ((htop_gen _).2 ⟨g, hg, rfl⟩) j₁
      have hj'_eq : j' = j₂ := (hBpart x₂).unique (hgx ▸ hj' x₁ hx₁) hx₂
      subst hj'_eq
      rw [← List.toFinset_card_of_nodup (hBnd blocks[j₁] (List.getElem_mem j₁.isLt)),
        ← List.toFinset_card_of_nodup (hBnd blocks[j'] (List.getElem_mem j'.isLt))]
      calc blocks[j₁].toFinset.card
          = (blocks[j₁].toFinset.image (topPermOfTree cs g)).card :=
            (Finset.card_image_of_injective _ (topPermOfTree cs g).injective).symm
        _ ≤ blocks[j'].toFinset.card := Finset.card_le_card fun y hy => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
            exact List.mem_toFinset.2 (hj' x (List.mem_toFinset.1 hx))
    exact fun j₁ j₂ => le_antisymm (hle j₁ j₂) (hle j₂ j₁)
  have hsum := sum_length_eq_of_isBlockSystemOf hBsys hBnd
  set b := (blocks[0]'(by omega)).length
  have hbd : b * blocks.length = cs.length := by
    have hmap : (blocks.map List.length).sum = blocks.length * b := by
      have aux : ∀ l : List (List (Fin cs.length)), (∀ B ∈ l, B.length = b) →
          (l.map List.length).sum = l.length * b := by
        intro l; induction l with
        | nil => intro _; simp
        | cons B tl ih =>
          intro hl
          have h1 := hl B (by simp); have h2 := ih fun B' hB' => hl B' (by simp [hB'])
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
      exact aux blocks fun B hB => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hB
        exact hBlen_eq ⟨j, hj⟩ ⟨0, by omega⟩
    calc b * blocks.length = blocks.length * b := mul_comm _ _
      _ = (blocks.map List.length).sum := hmap.symm
      _ = cs.length := hsum
  have hb2 : 2 ≤ b := by
    by_contra hlt; push Not at hlt
    have hb_le1 : b ≤ 1 := by omega
    have hmul : b * blocks.length ≤ 1 * blocks.length := Nat.mul_le_mul_right _ hb_le1
    omega
  have hB_eq_b : ∀ B ∈ blocks, B.length = b := fun B hB => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hB
    exact hBlen_eq ⟨j, hj⟩ ⟨0, by omega⟩
  have hVchild : ∀ B ∈ blocks, (RootTree.node (B.map fun i => cs[i])).Valid := by
    intro B hB
    refine RootTree.Valid.node (by simp [hB_eq_b B hB, hb2]) (fun c hc => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc; exact hch cs[i] (List.getElem_mem _)) ?_
    have aux : ∀ l : List (Fin cs.length), l.Nodup →
        (RootTree.leavesList (l.map fun i => cs[i])).Nodup := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.leavesList]
      | cons a rest ihL =>
        intro hl
        obtain ⟨ha, hr⟩ := List.nodup_cons.1 hl
        simp only [List.map_cons, RootTree.leavesList, List.nodup_append]
        refine ⟨RootTree.leaves_nodup_of_valid (hch cs[a] (List.getElem_mem _)), ihL hr,
          fun x hx y hy hxy => ?_⟩
        subst hxy
        rw [RootTree.leavesList_eq_flatMap, List.mem_flatMap] at hy
        obtain ⟨_, hc', hxc'⟩ := hy; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc'
        exact RootTree.leaves_disjoint_of_valid hnd (fun h => by subst h; exact ha hj) hx hxc'
    exact aux B (hBnd B hB)
  have hleaves_B : ∀ (B : List (Fin cs.length)) (x : Fin n),
      x ∈ (RootTree.node (B.map fun i => cs[i])).leaves ↔ ∃ i ∈ B, x ∈ cs[i].leaves := by
    intro B x
    simp only [RootTree.leaves, RootTree.leavesList_eq_flatMap, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hxi⟩; exact ⟨i, hi, hxi⟩
    · rintro ⟨i, hi, hxi⟩; exact ⟨cs[i], ⟨i, hi, rfl⟩, hxi⟩
  have hVref : T_ref.Valid := by
    refine RootTree.Valid.node (by simp; omega) (fun c hc => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hc; exact hVchild B hB) ?_
    have hdisj_B : ∀ (j₁ j₂ : Fin blocks.length), j₁ ≠ j₂ →
        ∀ i, i ∈ blocks[j₁] → i ∉ blocks[j₂] := fun j₁ j₂ hne i h1 h2 =>
      hne ((hBpart i).unique h1 h2)
    have aux : ∀ (l : List (Fin blocks.length)), l.Nodup →
        (RootTree.leavesList (l.map fun j => RootTree.node (blocks[j].map fun i => cs[i]))).Nodup := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.leavesList]
      | cons j rest ihL =>
        intro hl
        obtain ⟨hj_not, hrest_nd⟩ := List.nodup_cons.1 hl
        simp only [List.map_cons, RootTree.leavesList, List.nodup_append]
        refine ⟨RootTree.leaves_nodup_of_valid (hVchild _ (List.getElem_mem _)), ihL hrest_nd,
          fun x hx y hy hxy => ?_⟩
        subst hxy
        obtain ⟨i₁, hi₁, hxi₁⟩ := (hleaves_B _ x).1 hx
        rw [RootTree.leavesList_eq_flatMap, List.mem_flatMap] at hy
        obtain ⟨_, hc', hxc'⟩ := hy; obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.1 hc'
        obtain ⟨i₂, hi₂, hxi₂⟩ := (hleaves_B _ x).1 hxc'
        have hi_ne : i₁ ≠ i₂ := fun h => hdisj_B j j₂ (fun hEq => hj_not (hEq ▸ hj₂)) i₁ hi₁ (h ▸ hi₂)
        exact RootTree.leaves_disjoint_of_valid hnd hi_ne hxi₁ hxi₂
    have hmap_fin : blocks.map (fun B => RootTree.node (B.map fun i => cs[i])) =
        (List.finRange blocks.length).map (fun j => RootTree.node (blocks[j].map fun i => cs[i])) := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2; simp
    change (RootTree.leavesList (blocks.map fun B => RootTree.node (B.map fun i => cs[i]))).Nodup
    rw [hmap_fin]
    exact aux (List.finRange blocks.length) (List.nodup_finRange _)
  have hleaves_ref : ∀ x, x ∈ T_ref.leaves ↔ x ∈ (RootTree.node cs).leaves := by
    intro x
    simp only [T_ref, RootTree.leaves, RootTree.leavesList_eq_flatMap, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨_, ⟨B, _, rfl⟩, hxt⟩
      obtain ⟨i, _, hxi⟩ := (hleaves_B B x).1 hxt
      exact ⟨cs[i], List.getElem_mem _, hxi⟩
    · rintro ⟨c, hc, hxc⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      obtain ⟨j, hj, -⟩ := hBpart ⟨i, hi⟩
      exact ⟨_, ⟨blocks[j], List.getElem_mem _, rfl⟩, (hleaves_B _ x).2 ⟨⟨i, hi⟩, hj, hxc⟩⟩
  have hAut_ref : InAutTree A T_ref :=
    stepA2_inAutTree hVnode hAaut htop_gen hBsys hBnd hBlen_eq
  have hpot_drop : 4 * treePotential A T_ref ≤ treePotential A (.node cs) :=
    stepA2_pot_drop hd2 hch hnd htrans htop_gen hk_gt1 hb2 hbd hB_eq_b hBsys hBnd
  exact ⟨hVref, hleaves_ref, hAut_ref, hpot_drop⟩

end StepASpec

/-! ## 2. Case II specification (`caseII_spec`) -/

section CaseIISpec

variable {O : GOracle}

/-- Helper for Case II: properties of the top-action Horner SLP `zTop`. -/
private theorem caseII_zTop_spec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} {cs : List (RootTree f.natDegree)}
    (hd2 : 2 ≤ cs.length) (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup)
    {A K_A : Subgroup (Perm (Fin f.natDegree))} {kCosets : List (Perm (Fin f.natDegree))}
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hKA_iff : ∀ g, g ∈ K_A ↔ g ∈ A ∧ topPermOfTree cs g = 1)
    (hKA_tr : IsLeftTransversal A K_A kCosets) (hKA_head : kCosets.head? = some 1)
    (hkle : kCosets.length ≤ 4 ^ f.natDegree)
    (hDtop_pos : 1 + potLog K_A (.node cs) ≤ potLog A (.node cs))
    (hKA_idx_M : K_A.relIndex (GalLab f ℓ) ≤ M)
    (hAd_M : A.relIndex (GalLab f ℓ) * cs.length ≤ M)
    (hr_ge_d : cs.length ≤ (RootTree.node cs).leaves.length)
    (hr_le_n : (RootTree.node cs).leaves.length ≤ f.natDegree) :
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    let bpRes := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
    let cVal := (findSepIntP 0 (d * kCosets.length)
      (fun c => sepFromOneP f a M (hornerFromIdxs f.natDegree c bpRes.1 bpRes.2.1) kCosets.tail)).run O
    let zTop := hornerFromIdxs f.natDegree cVal bpRes.1 bpRes.2.1
    zTop.WellFormed ∧
    zTop.VarsIn (RootTree.node cs).leaves ∧
    zTop.ConstBitsLe (8 * f.natDegree + 6) ∧
    zTop.gates.length + 3 ≤ 10 * r ^ 2 * (potLog A (.node cs) - potLog K_A (.node cs)) ∧
    zTop.deg ≤ 2 * r ^ 2 + 4 * r * (potLog A (.node cs) - potLog K_A (.node cs)) ∧
    (∀ g ∈ A, slpVal ℓ (zTop.relabel g) = slpVal ℓ zTop ↔ g ∈ K_A) := by
  intro d r bpRes cVal zTop
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have hKA_le_A : K_A ≤ A := fun g hg => (hKA_iff g).1 hg |>.1
  have hKA_triv : ∀ g ∈ K_A, topPermOfTree cs g = 1 := fun g hg => (hKA_iff g).1 hg |>.2
  have hbp := findBlockProdsP_spec hO hg hn hVnode hAG hAaut htrans hAd_M
  set gs := bpRes.1; set idxs := bpRes.2.1; set t := bpRes.2.2
  let sVal : Fin d → ℂ := fun j => (cs[j].leaves.map fun k => (t : ℂ) - (ℓ k : ℂ)).prod
  have hsVal_inj : Function.Injective sVal := fun i j hij => by
    by_contra hne; exact hbp.2.2.2.2.2.2.2.2.2.2.1 i j hne hij
  have hhorner_eval : ∀ (c : ℤ) (g : Perm (Fin f.natDegree)), g ∈ A →
      slpVal ℓ ((hornerFromIdxs f.natDegree c gs idxs).relabel g) =
        ∑ j : Fin d, (c : ℂ) ^ j.1 * sVal (topPermOfTree cs g j) := by
    intro c g hgA
    change ((hornerFromIdxs f.natDegree c gs idxs).relabel g).eval (fun k => (ℓ k : ℂ)) = _
    rw [SLP.eval_relabel, hornerFromIdxs_eval _ c gs idxs hbp.2.2.2.2.2.2.2.2.1]
    have hidxlen : idxs.length = d := hbp.2.2.2.2.2.2.2.1
    rw [← Equiv.sum_comp (finCongr hidxlen.symm)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin]
    congr 1
    rw [← List.getD_eq_getElem idxs 0 (by omega)]
    refine (hbp.2.2.2.2.2.2.2.2.2.1 (fun k => (ℓ (g k) : ℂ)) j).trans ?_
    have hsp := topPermOfTree_spec hVnode (hAaut hgA) j
    have hperm : (cs[j].leaves.map g).Perm cs[topPermOfTree cs g j].leaves := by
      refine (List.perm_ext_iff_of_nodup
        ((RootTree.leaves_nodup_of_valid (hch cs[j] (List.getElem_mem _))).map g.injective)
        (RootTree.leaves_nodup_of_valid (hch cs[topPermOfTree cs g j] (List.getElem_mem _)))).2 fun y => ?_
      simp only [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (treeMapsTo_leaves_iff hsp x).1 hx
      · intro hy; exact ⟨g⁻¹ y, (treeMapsTo_leaves_iff hsp (g⁻¹ y)).2 (by simpa using hy), by simp⟩
    have hmap : (cs[j].leaves.map fun k => (t : ℂ) - (ℓ (g k) : ℂ)) =
        (cs[j].leaves.map g).map (fun k => (t : ℂ) - (ℓ k : ℂ)) := by rw [List.map_map]; rfl
    rw [hmap]; exact (hperm.map _).prod_eq
  have hhorner_one : ∀ c : ℤ,
      slpVal ℓ (hornerFromIdxs f.natDegree c gs idxs) = ∑ j : Fin d, (c : ℂ) ^ j.1 * sVal j := by
    intro c
    have h := hhorner_eval c 1 A.one_mem
    have h1 : topPermOfTree cs 1 = 1 := (topHom hVnode).map_one
    rw [slp_relabel_one, h1] at h
    simpa using h
  have hKA_fix_horner : ∀ (c : ℤ) (u : Perm (Fin f.natDegree)), u ∈ K_A →
      slpVal ℓ ((hornerFromIdxs f.natDegree c gs idxs).relabel u) =
        slpVal ℓ (hornerFromIdxs f.natDegree c gs idxs) := by
    intro c u hu
    rw [hhorner_eval c u (hKA_le_A hu), hKA_triv u hu, hhorner_one c]; simp
  have hktail := isLeftTransversal_tail_spec hKA_tr hKA_head
  have hsep_c_iff : ∀ c : ℤ,
      (sepFromOneP f a M (hornerFromIdxs f.natDegree c gs idxs) kCosets.tail).run O = true ↔
      ∀ k ∈ kCosets.tail,
        slpVal ℓ ((hornerFromIdxs f.natDegree c gs idxs).relabel k) ≠
          slpVal ℓ (hornerFromIdxs f.natDegree c gs idxs) := by
    intro c
    unfold sepFromOneP
    have horb := galOrbit_finset_of_stab (hKA_le_A.trans hAG) hKA_idx_M (hKA_fix_horner c)
      (pairs := kCosets.tail.map fun g => (1, g)) (fun p hp => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
        exact ⟨(GalLab f ℓ).one_mem, hAG (hktail.1 k hk).1⟩)
    rw [sepPairsRelabelP_spec hO hg horb]
    constructor
    · intro h k hk heq
      have h1 := h (1, k) (List.mem_map.2 ⟨k, hk, rfl⟩); rw [slp_relabel_one] at h1; exact h1 heq.symm
    · intro h p hp; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp; rw [slp_relabel_one]; exact (h k hk).symm
  obtain ⟨c₀, hc₀_le, hc₀_ne⟩ := exists_horner_sep sVal hsVal_inj (kCosets.tail.map (topPermOfTree cs))
    (fun τ hτ => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hτ
      intro h1; exact (hktail.1 k hk).2 ((hKA_iff k).2 ⟨(hktail.1 k hk).1, h1⟩))
  have hc₀_bnd : c₀ ≤ d * kCosets.length := by
    have htl : kCosets.tail.length ≤ kCosets.length := by cases kCosets <;> simp
    rw [List.length_map] at hc₀_le
    exact hc₀_le.trans (Nat.mul_le_mul_left d htl)
  have hex_c : ∃ k : ℕ, k ≤ d * kCosets.length ∧
      (sepFromOneP f a M (hornerFromIdxs f.natDegree ((0 + k : ℕ) : ℤ) gs idxs) kCosets.tail).run O = true := by
    refine ⟨c₀, hc₀_bnd, ?_⟩
    simpa only [Nat.zero_add] using (hsep_c_iff (c₀ : ℤ)).2 fun k hk => by
      rw [hhorner_eval _ k (hktail.1 k hk).1, hhorner_one]
      simpa using hc₀_ne (topPermOfTree cs k) (List.mem_map.2 ⟨k, hk, rfl⟩)
  have hfind_c := findSepIntP_spec O 0 (d * kCosets.length)
    (fun c => sepFromOneP f a M (hornerFromIdxs f.natDegree c gs idxs) kCosets.tail) hex_c
  have hcVal_bits : bitLen cVal ≤ 8 * f.natDegree + 6 := by
    have hcVal_ge : (0 : ℤ) ≤ cVal := hfind_c.1
    have hle : cVal ≤ ((f.natDegree * 4 ^ f.natDegree : ℕ) : ℤ) :=
      hfind_c.2.1.trans (Int.ofNat_le.2 (by
        have := Nat.mul_le_mul (by omega : d ≤ f.natDegree) hkle; omega))
    exact (giantCore_const_bitLen_le hn).2.2.1 cVal hcVal_ge hle
  have hzTop_bnds := hornerFromIdxs_bounds f.natDegree cVal gs idxs hbp.2.2.2.2.1 hbp.2.2.2.2.2.2.2.2.1
  have hzTop_stab : ∀ g ∈ A, slpVal ℓ (zTop.relabel g) = slpVal ℓ zTop ↔ g ∈ K_A :=
    stab_eq_of_tail_ne hAG hKA_le_A hKA_tr hKA_head (hKA_fix_horner cVal) ((hsep_c_iff cVal).1 hfind_c.2.2)
  have hzTop_gates : zTop.gates.length + 3 ≤ 10 * r ^ 2 * (potLog A (.node cs) - potLog K_A (.node cs)) := by
    rw [hzTop_bnds.2.1, hbp.2.2.2.1, hbp.2.2.2.2.2.2.2.1]
    have h1 : 1 ≤ potLog A (.node cs) - potLog K_A (.node cs) := by omega
    have hr2 : 2 ≤ r := hd2.trans hr_ge_d
    have hlin : (2 * d + 3 * r + 2 + 2 * d) + 3 ≤ 10 * r ^ 2 := by nlinarith only [hr2, hr_ge_d]
    exact hlin.trans (Nat.le_mul_of_pos_right _ h1)
  have hzTop_deg : zTop.deg ≤ 2 * r ^ 2 + 4 * r * (potLog A (.node cs) - potLog K_A (.node cs)) := by
    have hdeg_gs : List.foldr max 0 (slpScan (fun es g => SLPGate.deg es g) gs []) ≤ 1 + 2 * r :=
      hbp.2.2.2.2.2.2.2.2.2.2.2 (1 + 2 * r) fun c hc => by
        have hsub : ∀ x ∈ c.leaves, x ∈ (RootTree.node cs).leaves := fun x hx => by
          rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]; exact List.mem_flatMap.2 ⟨c, hc, hx⟩
        have hcle : c.leaves.length ≤ r := by
          have h1 := Finset.card_le_card (fun x hx => List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx)))
          rw [List.toFinset_card_of_nodup (RootTree.leaves_nodup_of_valid (hch c hc)),
            List.toFinset_card_of_nodup hnd] at h1
          exact h1
        omega
    have h1 : 1 ≤ potLog A (.node cs) - potLog K_A (.node cs) := by omega
    have hr2 : 2 ≤ r := hd2.trans hr_ge_d
    have hdz : zTop.deg ≤ (1 + 2 * r) + 2 * d := by
      have h : zTop.deg ≤ max (List.foldr max 0 (slpScan (fun es g => SLPGate.deg es g) gs [])) 1 + 2 * idxs.length :=
        hzTop_bnds.2.2.1
      have hidxs_len : idxs.length = d := hbp.2.2.2.2.2.2.2.1
      rw [hidxs_len] at h; omega
    have hquad : (1 + 2 * r) + 2 * d ≤ 2 * r ^ 2 + 4 * r * 1 := by nlinarith only [hr2, hr_ge_d]
    exact hdz.trans (hquad.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _))
  exact ⟨hzTop_bnds.1, hornerFromIdxs_varsIn cVal gs idxs _ hbp.2.2.2.2.2.1,
    hornerFromIdxs_constBitsLe hcVal_bits (by omega) gs idxs hbp.2.2.2.2.2.2.1,
    hzTop_gates, hzTop_deg, hzTop_stab⟩

/-- **Exact specification of Case II** (`d ≤ 4` or `G_top` primitive non-giant, using `PraegerSaxl1980`
when `d ≥ 5`). -/
theorem caseII_spec (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} {recCall : List (Perm (Fin f.natDegree)) → RootTree f.natDegree → GProg (GiantCoreOut f.natDegree)}
    {cs : List (RootTree f.natDegree)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin f.natDegree))} {reds : List (Perm (Fin f.natDegree))}
    (hreds : genGroup reds = A) (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hPrim : MulAction.IsPreprimitive (genGroup (reds.map (topPermOfTree cs))) (Fin cs.length))
    (hCaseII : cs.length ≤ 4 ∨ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))) < cs.length.factorial)
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    (hRec : ∀ (gens : List (Perm (Fin f.natDegree))) (c : RootTree f.natDegree),
      c ∈ cs → genGroup gens ≤ A → InAutTree (genGroup gens) c →
      gens.length ≤ f.natDegree * f.natDegree →
      (genGroup gens).relIndex (GalLab f ℓ) * treePotential (genGroup gens) c ≤ M →
      GiantCoreRecSpec f ℓ (genGroup gens) c ((recCall gens c).run O)) :
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    let prog : GProg (GiantCoreOut f.natDegree) := do
      let (kGens, kOrb) ← kernelTopP f.natDegree cs reds (4 ^ d)
      let kCosets := kOrb.map Prod.snd
      let outK ← runCaseIChildrenP f a M recCall cs kGens
      let allCosets := composeTransversals kCosets outK.cosets
      let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
      let cVal ← findSepIntP 0 (d * kCosets.length) fun c =>
        sepFromOneP f a M (hornerFromIdxs f.natDegree c gs idxs) kCosets.tail
      let zTop := hornerFromIdxs f.natDegree cVal gs idxs
      let zFinal ←
        match outK.zSLP with
        | none => pure zTop
        | some zK => combineSLPsP f a M zK zTop allCosets.tail
      pure ⟨outK.uGens, allCosets, some zFinal, outK.tree⟩
    GiantCoreRecSpec f ℓ A (.node cs) (prog.run O) := by
  intro d r prog
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have htop_gen := genGroup_topGens_eq hVnode hreds hAaut
  set Gtop := genGroup (reds.map (topPermOfTree cs))
  have hr_ge_d : d ≤ r := by
    have aux : ∀ l : List (RootTree f.natDegree), (∀ c ∈ l, 1 ≤ c.leaves.length) →
        l.length ≤ (RootTree.leavesList l).length := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.leavesList]
      | cons c tl ih =>
        intro h; have h1 := h c (by simp); have h2 := ih fun x hx => h x (by simp [hx])
        simp only [RootTree.leavesList, List.length_append, List.length_cons]; omega
    exact aux cs fun c hc => RootTree.leaves_length_pos_of_valid (hch c hc)
  have hr_le_n : r ≤ f.natDegree := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have hcard_le_fac : Nat.card Gtop ≤ d.factorial := by
    calc Nat.card Gtop ≤ Nat.card (Perm (Fin d)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = d.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hGtop_bounds : Nat.card Gtop ≤ 4 ^ d ∧ Nat.card Gtop ≤ 2 ^ (3 * d - 5) := by
    rcases hCaseII with hd4 | hlt_fac
    · have hfac4 : d.factorial ≤ 4 ^ d := by
        rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with h | h | h <;> rw [h] <;> decide
      exact ⟨hcard_le_fac.trans hfac4, hcard_le_fac.trans (caseII_small_deg_bound hd2 hd4)⟩
    · by_cases hd4 : d ≤ 4
      · have hfac4 : d.factorial ≤ 4 ^ d := by
          rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with h | h | h <;> rw [h] <;> decide
        exact ⟨hcard_le_fac.trans hfac4, hcard_le_fac.trans (caseII_small_deg_bound hd2 hd4)⟩
      · have hd5 : 5 ≤ d := by omega
        have hnotG : ¬ IsGiant Gtop := by
          rw [isGiant_iff_card_ge hd2]; omega
        have hps := hPS (Fin d) Gtop (by rw [Fintype.card_fin]; omega) hPrim hnotG
        rw [Fintype.card_fin] at hps
        exact ⟨hps.le, hps.le.trans (caseII_praeger_saxl_bound hd5)⟩
  have hact := isLeftAction_topList hVnode hAaut
  have hact_reds : IsLeftActionOn (genGroup reds) (fun g (l : List (Fin d)) => l.map (topPermOfTree cs g)) := hreds.symm ▸ hact
  have hfin_orb : ∃ S : Finset (List (Fin d)), S.card ≤ 4 ^ d ∧
      ∀ g ∈ genGroup reds, (List.finRange d).map (topPermOfTree cs g) ∈ S := by
    classical
    refine ⟨Finset.univ.image (fun σ : Gtop => (List.finRange d).map σ.1), ?_, fun g hg => ?_⟩
    · calc (Finset.univ.image (fun σ : Gtop => (List.finRange d).map σ.1)).card
          ≤ (Finset.univ : Finset Gtop).card := Finset.card_image_le
        _ = Nat.card Gtop := (Nat.card_eq_fintype_card).symm
        _ ≤ 4 ^ d := hGtop_bounds.1
    · exact Finset.mem_image.2 ⟨⟨topPermOfTree cs g, (htop_gen _).2 ⟨g, hreds ▸ hg, rfl⟩⟩,
        Finset.mem_univ _, rfl⟩
  have hcap1 : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hker_spec := actionStabP_spec O hcap1 hact_reds hfin_orb
  have hker_head := actionStabP_cosets_head? O (fun g (l : List (Fin d)) => l.map (topPermOfTree cs g)) reds (List.finRange d) (4 ^ d)
  set kRes := (kernelTopP f.natDegree cs reds (4 ^ d)).run O
  set kGens := kRes.1
  set kCosets := kRes.2.map Prod.snd
  set K_A := genGroup kGens
  have hKA_eq : K_A = stabOfAct hact_reds (List.finRange d) := hker_spec.1
  have hKA_iff : ∀ g, g ∈ K_A ↔ g ∈ A ∧ topPermOfTree cs g = 1 := by
    intro g
    rw [hKA_eq]
    change (g ∈ genGroup reds ∧ (List.finRange d).map (topPermOfTree cs g) = List.finRange d) ↔ _
    rw [hreds]
    refine and_congr_right fun _ => ⟨fun hm => ?_, fun h1 => by rw [h1]; exact List.map_id' _⟩
    ext i
    have hget := congrArg (fun l : List (Fin d) => l[i.1]?) hm
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [d]), List.getElem_finRange] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    exact congrArg (Fin.val : Fin d → ℕ) hget
  have hKA_le_A : K_A ≤ A := fun g hg => (hKA_iff g).1 hg |>.1
  have hKA_triv : ∀ g ∈ K_A, topPermOfTree cs g = 1 := fun g hg => (hKA_iff g).1 hg |>.2
  have hKA_tr : IsLeftTransversal A K_A kCosets := by
    have := hker_spec.2.2.2.2.2.2
    rw [← hker_spec.1, hreds] at this
    exact this
  have hKA_head : kCosets.head? = some 1 := hker_head
  have hKA_idx_eq : K_A.relIndex A = Nat.card Gtop := by
    let φ : (A ⧸ K_A.subgroupOf A) → Gtop :=
      Quotient.lift (fun g : A => ⟨topPermOfTree cs g.1, (htop_gen _).2 ⟨g.1, g.2, rfl⟩⟩)
        (fun g₁ g₂ hrel => by
          have hu : g₁.1⁻¹ * g₂.1 ∈ K_A := (QuotientGroup.leftRel_apply (s := K_A.subgroupOf A)).1 hrel
          have h1 := hKA_triv _ hu
          have hm := (topHom hVnode).map_mul ⟨g₁.1⁻¹, hAaut (A.inv_mem g₁.2)⟩ ⟨g₂.1, hAaut g₂.2⟩
          have hi := (topHom hVnode).map_inv ⟨g₁.1, hAaut g₁.2⟩
          change topPermOfTree cs (g₁.1⁻¹ * g₂.1) = topPermOfTree cs g₁.1⁻¹ * topPermOfTree cs g₂.1 at hm
          change topPermOfTree cs g₁.1⁻¹ = (topPermOfTree cs g₁.1)⁻¹ at hi
          rw [hm, hi, inv_mul_eq_one] at h1
          exact Subtype.ext h1)
    have hbij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ heq
        induction q₁ using QuotientGroup.induction_on with | H g₁ =>
        induction q₂ using QuotientGroup.induction_on with | H g₂ =>
        apply QuotientGroup.eq.2
        change g₁.1⁻¹ * g₂.1 ∈ K_A
        rw [hKA_iff]
        refine ⟨A.mul_mem (A.inv_mem g₁.2) g₂.2, ?_⟩
        have hm := (topHom hVnode).map_mul ⟨g₁.1⁻¹, hAaut (A.inv_mem g₁.2)⟩ ⟨g₂.1, hAaut g₂.2⟩
        have hi := (topHom hVnode).map_inv ⟨g₁.1, hAaut g₁.2⟩
        change topPermOfTree cs (g₁.1⁻¹ * g₂.1) = topPermOfTree cs g₁.1⁻¹ * topPermOfTree cs g₂.1 at hm
        change topPermOfTree cs g₁.1⁻¹ = (topPermOfTree cs g₁.1)⁻¹ at hi
        rw [hm, hi, inv_mul_eq_one]
        exact congrArg Subtype.val heq
      · intro σ
        obtain ⟨g, hg, htop⟩ := (htop_gen σ.1).1 σ.2
        exact ⟨QuotientGroup.mk ⟨g, hg⟩, Subtype.ext htop⟩
    have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
    simpa [Subgroup.relIndex, Subgroup.index] using hcard
  have hNotTriv : ¬ ∀ g ∈ A, topPermOfTree cs g = 1 := by
    intro htriv
    obtain ⟨g, hg, h01⟩ := htrans ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [htriv g hg] at h01
    exact absurd (congrArg (Fin.val : Fin d → ℕ) h01) (by simp)
  have hphi_ge : 2 ^ (3 * d - 5) ≤ phi (nodeActionOf A cs) d := by
    unfold nodeActionOf; rw [if_neg hNotTriv]
    split_ifs
    · simp only [phi]; split_ifs with h5
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact le_rfl
    · exact le_rfl
  have hpot_KA_eq : treePotential K_A (.node cs) = treePotentialList K_A cs := by
    have hact_k : nodeActionOf K_A cs = .triv := by unfold nodeActionOf; exact if_pos hKA_triv
    simp [treePotential, hact_k, phi]
  have hpot_KA_le : K_A.relIndex A * treePotential K_A (.node cs) ≤ treePotential A (.node cs) := by
    rw [hKA_idx_eq, hpot_KA_eq, treePotential]
    exact Nat.mul_le_mul (hGtop_bounds.2.trans hphi_ge) (treePotentialList_mono hKA_le_A cs)
  have hDtop_pos : 1 + potLog K_A (.node cs) ≤ potLog A (.node cs) := by
    have h2le : 2 ^ 1 ≤ phi (nodeActionOf A cs) d :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 3 * d - 5)).trans hphi_ge
    refine potLog_add_le_of_mul_le ?_
    rw [hpot_KA_eq, treePotential]
    exact Nat.mul_le_mul h2le (treePotentialList_mono hKA_le_A cs)
  have hKA_M : K_A.relIndex (GalLab f ℓ) * treePotential K_A (.node cs) ≤ M := by
    have hmul := Subgroup.relIndex_mul_relIndex K_A A (GalLab f ℓ) hKA_le_A hAG
    calc K_A.relIndex (GalLab f ℓ) * treePotential K_A (.node cs)
        = A.relIndex (GalLab f ℓ) * (K_A.relIndex A * treePotential K_A (.node cs)) := by rw [← hmul]; ring
      _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ hpot_KA_le
      _ ≤ M := hM
  have houtK := runCaseIChildrenP_spec hO hg hn hVnode rfl hker_spec.2.1 (hKA_le_A.trans hAG)
    (hKA_le_A.trans hAaut) hKA_triv hKA_M
    (fun gens c hc hle hlen hMc => hRec gens c hc (hle.trans hKA_le_A) (hle.trans fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      have hsp := topPermOfTree_spec hVnode (hAaut (hKA_le_A hg)) ⟨i, hi⟩
      have h1 : topPermOfTree cs g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hKA_triv g hg]; rfl
      exact (congrArg (fun idx => cs[idx]) h1) ▸ hsp) hlen hMc)
  set outK := (runCaseIChildrenP f a M recCall cs kGens).run O
  have houtK' : GiantCoreRecSpec f ℓ K_A (.node cs) outK := houtK
  set U := genGroup outK.uGens
  have hU_le_KA : U ≤ K_A := houtK'.u_le
  have hU_le_A : U ≤ A := hU_le_KA.trans hKA_le_A
  set allCosets := composeTransversals kCosets outK.cosets
  have hallTr : IsLeftTransversal A U allCosets :=
    isLeftTransversal_compose hU_le_KA hKA_le_A hKA_tr houtK'.cosets_trans
  have hallHead : allCosets.head? = some 1 := composeTransversals_head? hKA_head houtK'.cosets_head
  have hUpot : U.relIndex A * treePotential U outK.tree ≤ treePotential A (.node cs) := by
    have hmul := Subgroup.relIndex_mul_relIndex U K_A A hU_le_KA hKA_le_A
    calc U.relIndex A * treePotential U outK.tree
        = K_A.relIndex A * (U.relIndex K_A * treePotential U outK.tree) := by rw [← hmul]; ring
      _ ≤ K_A.relIndex A * treePotential K_A (.node cs) := Nat.mul_le_mul_left _ houtK'.pot_conserve
      _ ≤ treePotential A (.node cs) := hpot_KA_le
  have hAd_M : A.relIndex (GalLab f ℓ) * d ≤ M := by
    have hd_le_phi : d ≤ 2 ^ (3 * d - 5) := by
      by_cases hd5 : 5 ≤ d
      · exact (subcaseIII2_ambient_bound hd5).le
      · rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4) with h | h | h <;> rw [h] <;> decide
    have hd_le_pot : d ≤ treePotential A (.node cs) := by
      rw [treePotential]
      have hpos := treePotentialList_pos A cs hch
      calc d ≤ phi (nodeActionOf A cs) d := hd_le_phi.trans hphi_ge
        _ ≤ phi (nodeActionOf A cs) d * treePotentialList A cs := Nat.le_mul_of_pos_right _ hpos
    exact (Nat.mul_le_mul_left _ hd_le_pot).trans hM
  have hKA_idx_M : K_A.relIndex (GalLab f ℓ) ≤ M :=
    (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le K_A hVnode).1).trans hKA_M
  have hkle : kCosets.length ≤ 4 ^ f.natDegree := by
    rw [isLeftTransversal_length_eq_relIndex hKA_le_A hKA_tr, hKA_idx_eq]
    exact hGtop_bounds.1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  set bpRes := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
  set gs := bpRes.1; set idxs := bpRes.2.1
  set cVal := (findSepIntP 0 (d * kCosets.length)
    (fun c => sepFromOneP f a M (hornerFromIdxs f.natDegree c gs idxs) kCosets.tail)).run O
  set zTop := hornerFromIdxs f.natDegree cVal gs idxs
  obtain ⟨hzTop_W, hzTop_vars, hzTop_cb, hzTop_gates, hzTop_deg, hzTop_stab⟩ :=
    caseII_zTop_spec hO hg hn hd2 hch hnd hAG hAaut htrans hKA_iff hKA_tr hKA_head hkle hDtop_pos hKA_idx_M hAd_M hr_ge_d hr_le_n
  set zFinal := (outK.zSLP.elim (pure zTop) (fun zK => combineSLPsP f a M zK zTop allCosets.tail)).run O
  have hprog_eq : prog.run O = ⟨outK.uGens, allCosets, some zFinal, outK.tree⟩ := by
    unfold prog
    simp only [Prog.run_bind]
    have hkz_eq : (runCaseIChildrenP f a M recCall cs (kernelTopP f.natDegree cs reds (4 ^ d) |>.run O).1).run O = outK := rfl
    rw [hkz_eq]
    cases hkz : outK.zSLP <;> (simp only [zFinal, hkz, Option.elim, Prog.run_bind, Prog.run_pure']; rfl)
  rw [hprog_eq]
  have hUneA : U ≠ A := by
    intro hEq
    have hKA_eq : K_A = A := le_antisymm hKA_le_A (hEq ▸ hU_le_KA)
    exact hNotTriv fun g hg => hKA_triv g (hKA_eq.symm ▸ hg)
  have hfixKer_le : A ⊓ fixKer (.node cs) ≤ U := by
    intro g ⟨hgA, hgfix⟩
    have hmt : ∀ i : Fin cs.length, TreeMapsTo g cs[i] cs[i] := fun i =>
      fixKer_le_autTree cs[i] fun x hx => hgfix x (by
        rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
        exact List.mem_flatMap.2 ⟨cs[i], List.getElem_mem i.isLt, hx⟩)
    have hgK : g ∈ K_A := (hKA_iff g).2 ⟨hgA, topPermOfTree_unique hVnode hmt⟩
    exact houtK'.fixKer_le_u ⟨hgK, hgfix⟩
  refine ⟨hU_le_A, hfixKer_le, houtK'.uGens_len, houtK'.tree_valid, houtK'.tree_leaves_iff,
    houtK'.inAutTree, houtK'.inPStar_quot, hallTr, hallHead, hUpot,
    Iff.intro (fun h => False.elim (Option.some_ne_none _ h)) (fun h => False.elim (hUneA h)), ?_⟩
  intro z hz
  injection hz with hz; subst hz
  have hD_split : (potLog A (.node cs) - potLog K_A (.node cs)) +
      (potLog K_A (.node cs) - potLog U outK.tree) ≤
      potLog A (.node cs) - potLog U outK.tree := by
    have h1 : potLog U outK.tree ≤ potLog K_A (.node cs) :=
      potLog_le_iff.2 ((Nat.le_mul_of_pos_left _ (relIndex_pos' U K_A)).trans houtK'.pot_conserve)
    omega
  have hD_split' : (potLog K_A (.node cs) - potLog U outK.tree) +
      (potLog A (.node cs) - potLog K_A (.node cs)) ≤
      potLog A (.node cs) - potLog U outK.tree := by
    rw [add_comm]; exact hD_split
  cases houtZ : outK.zSLP with
  | none =>
    have hUK : U = K_A := houtK'.zSLP_none_iff.1 houtZ
    simp only [zFinal, houtZ, Option.elim, Prog.run_pure']
    have hDle : potLog A (.node cs) - potLog K_A (.node cs) ≤
        potLog A (.node cs) - potLog U outK.tree := by omega
    refine ⟨hzTop_W, hzTop_vars, hzTop_cb,
      hzTop_gates.trans (Nat.mul_le_mul_left _ hDle),
      hzTop_deg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDle) _),
      fun g hg => by change slpVal ℓ (zTop.relabel g) = slpVal ℓ zTop ↔ g ∈ U; rw [hUK]; exact hzTop_stab g hg⟩
  | some zK =>
    simp only [zFinal, houtZ, Option.elim]
    obtain ⟨hWK, hVK, hCBK, hGK, hDegK, hStabK⟩ := houtK'.zSLP_some zK houtZ
    have hGK' : zK.gates.length + 3 ≤ 10 * r ^ 2 * (potLog K_A (.node cs) - potLog U outK.tree) := hGK
    have hDegK' : zK.deg ≤ 2 * r ^ 2 + 4 * r * (potLog K_A (.node cs) - potLog U outK.tree) := hDegK
    have hUneK : U ≠ K_A := fun h => by
      have h0 : outK.zSLP = none := houtK'.zSLP_none_iff.2 h
      rw [houtZ] at h0; cases h0
    have hDK_pos : 1 ≤ potLog K_A (.node cs) - potLog U outK.tree := by
      have h0 : 1 + potLog U outK.tree ≤ potLog K_A (.node cs) :=
        potLog_sub_pos_of_ne hU_le_KA hUneK houtK'.pot_conserve
      omega
    have hU_idx_M : U.relIndex (GalLab f ℓ) ≤ M := by
      have hmul := Subgroup.relIndex_mul_relIndex U A (GalLab f ℓ) hU_le_A hAG
      have h1 : U.relIndex A ≤ treePotential A (.node cs) :=
        (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le U houtK'.tree_valid).1).trans hUpot
      calc U.relIndex (GalLab f ℓ) = A.relIndex (GalLab f ℓ) * U.relIndex A := by rw [← hmul, mul_comm]
        _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ h1
        _ ≤ M := hM
    have hall_len : allCosets.length ≤ 8 ^ f.natDegree := by
      rw [isLeftTransversal_length_eq_relIndex hU_le_A hallTr]
      have h1 : U.relIndex A ≤ treePotential A (.node cs) :=
        (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le U houtK'.tree_valid).1).trans hUpot
      exact h1.trans ((treePotential_pos_and_le A hVnode).2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hComb := combineSLPsP_spec hO hg hn hAG hU_le_A hU_idx_M hallTr hallHead hall_len
      hWK hzTop_W hVK hzTop_vars hCBK hzTop_cb
      (fun u hu => ⟨(hStabK u (hU_le_KA hu)).2 hu, (hzTop_stab u (hU_le_A hu)).2 (hU_le_KA hu)⟩)
      (fun g hg hgU => by
        by_cases hgK : g ∈ K_A
        · exact Or.inl fun heq => hgU ((hStabK g hgK).1 heq)
        · exact Or.inr fun heq => hgK ((hzTop_stab g hg).1 heq))
    refine ⟨hComb.1, hComb.2.1, hComb.2.2.1, ?_, ?_, hComb.2.2.2.2.2⟩
    · change (combineSLPsP f a M zK zTop allCosets.tail |>.run O).gates.length + 3 ≤
        10 * r ^ 2 * (potLog A (.node cs) - potLog U outK.tree)
      rw [hComb.2.2.2.1]
      exact gates_combine_bound hGK' hzTop_gates hD_split'
    · change (combineSLPsP f a M zK zTop allCosets.tail |>.run O).deg ≤
        2 * r ^ 2 + 4 * r * (potLog A (.node cs) - potLog U outK.tree)
      exact hComb.2.2.2.2.1.trans (deg_combine_bound (by omega) hDK_pos
        (by omega : 1 ≤ potLog A (.node cs) - potLog K_A (.node cs)) hD_split' hDegK' hzTop_deg)

end CaseIISpec

end GaloisGroups.E2E.Primitive
