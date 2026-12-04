import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCaseIIISub

/-!
# Case III Top-Level Correctness Proof for `GiantCoreTree` (`O2_GiantCoreTree.md` Theorem 2.4)

This module proves `caseIII_spec` (Case III: `A_d ≤ G_top ≤ S_d`, `d ≥ 5`), split into:
1. `caseIII_setup_spec`: Steps 1–2 (`evenTopSubgroupP`, `stabChildP`, block representatives,
   child sizes, potential equations, and fuel/orbit-bound transfer to `(H₁, cs[0])`).
2. `caseIII_spec`: Step 3 (`out0 ← recCall h1Gens cs[0]` and transported tree `T'`), Step 4
   dispatch (`caseIII_subcase1_spec` / `caseIII_subcase2_zW_spec` + `caseIII_subcase2_combine_spec`),
   and Step 5 assembly (`caseIII_vdm_assemble_spec`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section CaseIIISpec

variable {O : GOracle}

/-- Case III Steps 1–2 setup: even-sign subgroup `E`, child stabilizer `H₁ = E ⊓ autTree cs[0]`,
block representatives `blockReps`, child leaf counts, potential identities, and orbit/fuel bounds. -/
private theorem caseIII_setup_spec (O : GOracle)
    {f : ℤ[X]} {ℓ : Labelling f} {M : ℕ} {cs : List (RootTree f.natDegree)}
    (hVnode : (RootTree.node cs).Valid) (hch : ∀ c ∈ cs, c.Valid)
    (hnd : (RootTree.node cs).leaves.Nodup) (hd2 : 2 ≤ cs.length) (hd5 : 5 ≤ cs.length)
    (h0 : 0 < cs.length)
    {A : Subgroup (Perm (Fin f.natDegree))} {reds : List (Perm (Fin f.natDegree))}
    (hreds : genGroup reds = A) (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hGiant : cs.length.factorial ≤ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))))
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M) :
    let n := f.natDegree
    let d := cs.length
    let r := (RootTree.node cs).leaves.length
    let eRes := (evenTopSubgroupP n cs reds).run O
    let eGens := eRes.1
    let eCosets := eRes.2.map Prod.snd
    let E := genGroup eGens
    let chRes := (stabChildP n cs eGens ⟨0, h0⟩).run O
    let h1Gens := chRes.1
    let childOrb := chRes.2
    let H₁ := genGroup h1Gens
    let blockReps := blockRepsFromOrb childOrb
    r ≤ n ∧
    eGens.length ≤ n * n ∧
    (∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1) ∧
    E ≤ A ∧ InAutTree E (.node cs) ∧
    IsLeftTransversal A E eCosets ∧ eCosets.head? = some 1 ∧
    (∀ σ : Perm (Fin d), (∃ e ∈ E, topPermOfTree cs e = σ) ↔ σ ∈ alternatingGroup (Fin d)) ∧
    (∀ i j : Fin d, ∃ g ∈ A, topPermOfTree cs g i = j) ∧
    E.relIndex A ≤ 2 ∧ 1 ≤ E.relIndex A ∧
    phi (nodeActionOf A cs) d = E.relIndex A * 2 ^ (3 * d - 5) ∧
    h1Gens.length ≤ n * n ∧
    H₁ = E ⊓ autTree cs[0] ∧ H₁ ≤ A ∧ InAutTree H₁ cs[0] ∧
    (∀ j : Fin d, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j) ∧
    blockReps ⟨0, h0⟩ = 1 ∧
    (∀ j : Fin d, TreeMapsTo (blockReps j) cs[0] cs[j]) ∧
    H₁.relIndex E = d ∧
    1 ≤ cs[0].leaves.length ∧
    (∀ j : Fin d, cs[j].leaves.length = cs[0].leaves.length) ∧
    cs[0].leaves.length * d = r ∧ 1 ≤ r ∧
    treePotentialList A cs = (treePotential (A ⊓ autTree cs[0]) cs[0]) ^ d ∧
    treePotential H₁ cs[0] ≤ treePotential (A ⊓ autTree cs[0]) cs[0] ∧
    treePotential E (.node cs) = 2 ^ (3 * d - 5) * (treePotential H₁ cs[0]) ^ d ∧
    E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs) ∧
    A.relIndex (GalLab f ℓ) * d ≤ M ∧
    H₁.relIndex (GalLab f ℓ) * treePotential H₁ cs[0] ≤ M ∧
    fuelMeasure H₁ cs[0] < fuelMeasure A (.node cs) := by
  intro n d r eRes eGens eCosets E chRes h1Gens childOrb H₁ blockReps
  have htop_gen := genGroup_topGens_eq hVnode hreds hAaut
  let Gtop := genGroup (reds.map (topPermOfTree cs))
  have hAlt_le : alternatingGroup (Fin d) ≤ Gtop := (isGiant_iff_card_ge hd2 Gtop).2 hGiant
  have hr_le_n : r ≤ n := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  -- Step 1: `evenTopSubgroupP` gives `E = {g ∈ A | sign (topPermOfTree cs g) = 1}`
  have hact_sign := isLeftAction_topSign hVnode hAaut
  have hact_sign_r : IsLeftActionOn (genGroup reds) _ := hreds.symm ▸ hact_sign
  have hfin_bool : ∃ S : Finset Bool, S.card ≤ 2 ∧
      ∀ g ∈ genGroup reds, (if Equiv.Perm.sign (topPermOfTree cs g) = -1 then !false else false) ∈ S :=
    ⟨Finset.univ, by decide, fun _ _ => Finset.mem_univ _⟩
  have heven_spec := actionStabP_spec O (by omega : 1 ≤ 2) hact_sign_r hfin_bool
  have heven_head := actionStabP_cosets_head? O
    (fun g (b : Bool) => if Equiv.Perm.sign (topPermOfTree cs g) = -1 then !b else b) reds false 2
  have hE_eq : E = stabOfAct hact_sign_r false := heven_spec.1
  have hE_iff : ∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1 := by
    intro g; rw [hE_eq]
    change (g ∈ genGroup reds ∧ (if Equiv.Perm.sign (topPermOfTree cs g) = -1 then !false else false) = false) ↔ _
    rw [hreds]
    refine and_congr_right fun _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign (topPermOfTree cs g)) with hs | hs <;> simp [hs]
  have hE_le_A : E ≤ A := fun g hg => ((hE_iff g).1 hg).1
  have hEaut : InAutTree E (.node cs) := hE_le_A.trans hAaut
  have hE_tr : IsLeftTransversal A E eCosets := by
    have := heven_spec.2.2.2.2.2.2; rw [← heven_spec.1, hreds] at this; exact this
  have hE_head : eCosets.head? = some 1 := heven_head
  have hE_top : ∀ σ : Perm (Fin d), (∃ e ∈ E, topPermOfTree cs e = σ) ↔ σ ∈ alternatingGroup (Fin d) := by
    intro σ; constructor
    · rintro ⟨e, he, rfl⟩; exact Equiv.Perm.mem_alternatingGroup.2 ((hE_iff e).1 he).2
    · intro hσ
      obtain ⟨g, hg, htop⟩ := (htop_gen σ).1 (hAlt_le hσ)
      exact ⟨g, (hE_iff g).2 ⟨hg, htop.symm ▸ Equiv.Perm.mem_alternatingGroup.1 hσ⟩, htop⟩
  have hE_trans : ∀ i j : Fin d, ∃ e ∈ E, topPermOfTree cs e i = j := fun i j => by
    obtain ⟨σ, hσ, hσij⟩ := alternatingGroup_transitive (by omega) i j
    obtain ⟨e, he, htop⟩ := (hE_top σ).2 hσ
    exact ⟨e, he, htop.symm ▸ hσij⟩
  have hA_trans : ∀ i j : Fin d, ∃ g ∈ A, topPermOfTree cs g i = j := fun i j => by
    obtain ⟨e, he, hij⟩ := hE_trans i j; exact ⟨e, hE_le_A he, hij⟩
  have hE_idx_le2 : E.relIndex A ≤ 2 := by
    rw [← isLeftTransversal_length_eq_relIndex hE_le_A hE_tr]
    change (eRes.2.map Prod.snd).length ≤ 2
    rw [List.length_map]; exact heven_spec.2.2.2.1
  have hE_idx_pos : 1 ≤ E.relIndex A := relIndex_pos' E A
  have hE_eq_A_iff : E = A ↔ ¬ ∀ σ : Perm (Fin d), ∃ g ∈ A, topPermOfTree cs g = σ := by
    constructor
    · intro hEA hfull
      obtain ⟨g, hg, hgswap⟩ := hfull (Equiv.swap ⟨0, h0⟩ ⟨1, by omega⟩)
      have hs1 := ((hE_iff g).1 (hEA.symm ▸ hg)).2
      rw [hgswap, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])] at hs1
      exact absurd hs1 (by decide)
    · intro hnotFull
      apply le_antisymm hE_le_A
      intro g hg
      rw [hE_iff]; refine ⟨hg, ?_⟩
      by_contra hne1
      rcases Int.units_eq_one_or (Equiv.Perm.sign (topPermOfTree cs g)) with hs | hs
      · exact hne1 hs
      · apply hnotFull; intro σ
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
        · obtain ⟨e, he, htop⟩ := (hE_top σ).2 (Equiv.Perm.mem_alternatingGroup.2 hσ)
          exact ⟨e, hE_le_A he, htop⟩
        · have heven : (topPermOfTree cs g)⁻¹ * σ ∈ alternatingGroup (Fin d) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hs, hσ]; rfl
          obtain ⟨e, he, htop⟩ := (hE_top _).2 heven
          refine ⟨g * e, A.mul_mem hg (hE_le_A he), ?_⟩
          have hm := (topHom hVnode).map_mul ⟨g, hAaut hg⟩ ⟨e, hAaut (hE_le_A he)⟩
          change topPermOfTree cs (g * e) = topPermOfTree cs g * topPermOfTree cs e at hm
          rw [hm, htop, mul_inv_cancel_left]
  have hNotTriv_A : ¬ ∀ g ∈ A, topPermOfTree cs g = 1 := by
    intro htriv; obtain ⟨g, hg, h01⟩ := hA_trans ⟨0, h0⟩ ⟨1, by omega⟩
    rw [htriv g hg] at h01; exact absurd (congrArg (Fin.val : Fin d → ℕ) h01) (by simp)
  have hNotTriv_E : ¬ ∀ g ∈ E, topPermOfTree cs g = 1 := by
    intro htriv; obtain ⟨e, he, h01⟩ := hE_trans ⟨0, h0⟩ ⟨1, by omega⟩
    rw [htriv e he] at h01; exact absurd (congrArg (Fin.val : Fin d → ℕ) h01) (by simp)
  have hphi_A_eq : phi (nodeActionOf A cs) cs.length = E.relIndex A * 2 ^ (3 * cs.length - 5) := by
    classical
    have hna : nodeActionOf A cs = if ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ then
        NodeAction.fullSym else NodeAction.other := by
      unfold nodeActionOf
      exact ite_eq_right_iff.2 fun h => absurd h hNotTriv_A
    rw [hna]
    by_cases hfull : ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ
    · rw [ite_eq_left_iff.2 fun h => absurd hfull h]
      have hEneA : E ≠ A := fun h => (hE_eq_A_iff.1 h) hfull
      have hidx2 : E.relIndex A = 2 := by
        by_contra hne2; exact hEneA (eq_of_le_of_relIndex_eq_one hE_le_A (by omega))
      rw [hidx2, phi, ite_eq_left_iff.2 fun h => absurd hd5 h, ← pow_succ']; congr 1; omega
    · rw [ite_eq_right_iff.2 fun h => absurd h hfull]
      have hEA : E = A := hE_eq_A_iff.2 hfull
      rw [hEA, Subgroup.relIndex_self, one_mul]; rfl
  have hphi_E_eq : phi (nodeActionOf E cs) cs.length = 2 ^ (3 * cs.length - 5) := by
    classical
    have hnotFull : ¬ ∀ σ : Perm (Fin cs.length), ∃ e ∈ E, topPermOfTree cs e = σ := by
      intro hfull
      obtain ⟨e, he, heswap⟩ := hfull (Equiv.swap ⟨0, h0⟩ ⟨1, by omega⟩)
      have hs1 := ((hE_iff e).1 he).2
      rw [heswap, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])] at hs1
      exact absurd hs1 (by decide)
    have hna : nodeActionOf E cs = NodeAction.other := by
      unfold nodeActionOf
      rw [ite_eq_right_iff.2 fun h => absurd h hNotTriv_E]
      exact ite_eq_right_iff.2 fun h => absurd h hnotFull
    rw [hna]; rfl
  -- Step 2: `stabChildP n cs eGens ⟨0, h0⟩` gives `H₁ = E ⊓ autTree cs[0]` and `blockReps`
  have hact_ch := isLeftAction_topPerm hVnode hEaut
  have hfin_ch : ∃ S : Finset (Fin d), S.card ≤ d ∧ ∀ g ∈ E, topPermOfTree cs g ⟨0, h0⟩ ∈ S :=
    ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
  have hch_spec := actionStabP_spec O (by omega : 1 ≤ d) hact_ch hfin_ch
  have hch_head := actionOrbitBFSP_head? O (fun g (i : Fin d) => topPermOfTree cs g i)
    (tableGens (sims [] eGens)) ⟨0, h0⟩ d
  have hH1_eq : H₁ = E ⊓ autTree cs[0] := by
    have h1 : H₁ = stabOfAct hact_ch ⟨0, h0⟩ := hch_spec.1
    rw [h1]; ext g; constructor
    · rintro ⟨hgE, hfix⟩
      refine ⟨hgE, ?_⟩
      have hsp := topPermOfTree_spec hVnode (hEaut hgE) ⟨0, h0⟩
      exact (congrArg (fun idx : Fin d => cs[idx]) hfix) ▸ hsp
    · rintro ⟨hgE, hmt0⟩
      refine ⟨hgE, ?_⟩
      by_contra hne
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cs[0].leaves
        (RootTree.leaves_ne_nil_of_valid (hch cs[0] (List.getElem_mem _)))
      have h1 := (treeMapsTo_leaves_iff hmt0 x).1 hx
      have h2 := (treeMapsTo_leaves_iff (topPermOfTree_spec hVnode (hEaut hgE) ⟨0, h0⟩) x).1 hx
      exact RootTree.leaves_disjoint_of_valid hnd hne h2 h1
  have hH1_le_E : H₁ ≤ E := hH1_eq.le.trans inf_le_left
  have hH1_le_A : H₁ ≤ A := hH1_le_E.trans hE_le_A
  have hH1_aut0 : InAutTree H₁ cs[0] := hH1_eq.le.trans inf_le_right
  have hReps_spec : ∀ j : Fin d, blockReps j ∈ E ∧ topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j := fun j => by
    obtain ⟨e, he, hej⟩ := hE_trans ⟨0, h0⟩ j
    obtain ⟨p, hp, hp1⟩ := hch_spec.2.2.2.2.2.1 e he
    have hfind_ne : childOrb.find? (fun p => decide (p.1 = j)) ≠ none := fun hnone =>
      absurd (decide_eq_true (hp1.trans hej)) (by simpa using List.find?_eq_none.1 hnone p hp)
    cases hfind : childOrb.find? (fun p => decide (p.1 = j)) with
    | none => exact absurd hfind hfind_ne
    | some q =>
      have hq_mem : q ∈ childOrb := List.mem_of_find?_eq_some hfind
      have hq1 : q.1 = j := of_decide_eq_true
        (List.find?_some (p := fun p : Fin d × Perm (Fin n) => decide (p.1 = j)) hfind)
      have hq_spec := hch_spec.2.2.2.2.1 q hq_mem
      have hbr : blockReps j = q.2 := by simp [blockReps, blockRepsFromOrb, hfind]
      rw [hbr]; exact ⟨hq_spec.1, hq_spec.2.trans hq1⟩
  have hbr0 : blockReps ⟨0, h0⟩ = 1 := by
    have hhd : childOrb.head? = some (⟨0, h0⟩, 1) := by
      simpa [childOrb, chRes, stabChildP, actionStabP, run_simsReduceP] using hch_head
    cases hco' : childOrb with
    | nil => simp [hco'] at hhd
    | cons p0 tl' =>
      simp only [hco', List.head?_cons, Option.some.injEq] at hhd
      subst hhd; simp [blockReps, blockRepsFromOrb, hco']
  have hReps_mt : ∀ j : Fin d, TreeMapsTo (blockReps j) cs[0] cs[j] := fun j => by
    have hsp := topPermOfTree_spec hVnode (hEaut (hReps_spec j).1) ⟨0, h0⟩
    exact (congrArg (fun idx : Fin d => cs[idx]) (hReps_spec j).2) ▸ hsp
  have hH1_idx_E : H₁.relIndex E = d := by
    have htr : IsLeftTransversal E H₁ (childOrb.map Prod.snd) := by
      have := hch_spec.2.2.2.2.2.2; rw [← hch_spec.1] at this; exact this
    rw [← isLeftTransversal_length_eq_relIndex hH1_le_E htr, List.length_map]
    have hperm : (childOrb.map Prod.fst).Perm (List.finRange d) :=
      (List.perm_ext_iff_of_nodup hch_spec.2.2.1 (List.nodup_finRange d)).2 fun j => by
        simp only [List.mem_map, List.mem_finRange, iff_true]
        obtain ⟨e, he, hej⟩ := hE_trans ⟨0, h0⟩ j
        obtain ⟨p, hp, hp1⟩ := hch_spec.2.2.2.2.2.1 e he
        exact ⟨p, hp, hp1.trans hej⟩
    have hlen : childOrb.length = d := by simpa using hperm.length_eq
    exact hlen
  let b := cs[0].leaves.length
  have hb_pos : 1 ≤ b := RootTree.leaves_length_pos_of_valid (hch cs[0] (List.getElem_mem _))
  have hcs_len_b : ∀ j : Fin d, cs[j].leaves.length = b := fun j => by
    have hperm : (cs[0].leaves.map (blockReps j)).Perm cs[j].leaves :=
      (List.perm_ext_iff_of_nodup
        ((RootTree.leaves_nodup_of_valid (hch cs[0] (List.getElem_mem _))).map (blockReps j).injective)
        (RootTree.leaves_nodup_of_valid (hch cs[j] (List.getElem_mem _)))).2 fun y => by
          simp only [List.mem_map]
          exact ⟨by rintro ⟨x, hx, rfl⟩; exact (treeMapsTo_leaves_iff (hReps_mt j) x).1 hx,
                 fun hy => ⟨(blockReps j)⁻¹ y, (treeMapsTo_leaves_iff (hReps_mt j) _).2 (by simpa using hy), by simp⟩⟩
    simpa [b] using hperm.length_eq.symm
  have hbd_eq_r : b * d = r := by
    have hsum : ∀ l : List (RootTree n), (∀ c ∈ l, c.leaves.length = b) →
        (RootTree.leavesList l).length = b * l.length := by
      intro l; induction l with
      | nil => intro _; simp [RootTree.leavesList]
      | cons c tl ih =>
        intro hl; have h1 := hl c (by simp); have h2 := ih fun x hx => hl x (by simp [hx])
        simp only [RootTree.leavesList, List.length_append, List.length_cons, Nat.mul_succ]; omega
    exact (hsum cs fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc; exact hcs_len_b ⟨j, hj⟩).symm
  have hr_ge1 : 1 ≤ r := by have h1 : 1 * 5 ≤ b * d := Nat.mul_le_mul hb_pos hd5; omega
  have hpot_A_ch : ∀ j : Fin d,
      treePotential (A ⊓ autTree cs[j]) cs[j] = treePotential (A ⊓ autTree cs[0]) cs[0] := fun j =>
    child_pot_eq_of_rep (hch cs[0] (List.getElem_mem _)) (hch cs[j] (List.getElem_mem _))
      (hE_le_A (hReps_spec j).1) (hReps_mt j)
  have hpot_A_list : treePotentialList A cs = (treePotential (A ⊓ autTree cs[0]) cs[0]) ^ d := by
    rw [treePotentialList_eq_fin_prod]
    calc ∏ i : Fin d, treePotential (A ⊓ autTree cs[i]) cs[i]
        = ∏ _ : Fin d, treePotential (A ⊓ autTree cs[0]) cs[0] :=
          Finset.prod_congr rfl fun i _ => hpot_A_ch i
      _ = (treePotential (A ⊓ autTree cs[0]) cs[0]) ^ d := by simp
  have hpot_H1_le_ch : treePotential H₁ cs[0] ≤ treePotential (A ⊓ autTree cs[0]) cs[0] := by
    rw [hH1_eq]; exact treePotential_mono (inf_le_inf_right _ hE_le_A) cs[0]
  have hpot_E_ch : ∀ j : Fin d, treePotential (E ⊓ autTree cs[j]) cs[j] = treePotential H₁ cs[0] := fun j => by
    rw [hH1_eq]
    exact child_pot_eq_of_rep (hch cs[0] (List.getElem_mem _)) (hch cs[j] (List.getElem_mem _))
      (hReps_spec j).1 (hReps_mt j)
  have hpot_E_node : treePotential E (.node cs) = 2 ^ (3 * d - 5) * (treePotential H₁ cs[0]) ^ d := by
    have hE_list : treePotentialList E cs = (treePotential H₁ cs[0]) ^ d := by
      rw [treePotentialList_eq_fin_prod]
      exact (Finset.prod_congr rfl fun i _ => hpot_E_ch i).trans (by simp)
    rw [treePotential, hphi_E_eq, hE_list]
  have hpot_E_le_A : E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs) := by
    rw [hpot_E_node, treePotential, hphi_A_eq, hpot_A_list, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpot_H1_le_ch d)
  have hAd_M : A.relIndex (GalLab f ℓ) * d ≤ M := by
    have h1 : d ≤ treePotential A (.node cs) := by
      rw [treePotential, hphi_A_eq, hpot_A_list]
      have hpos := (treePotential_pos_and_le (A ⊓ autTree cs[0]) (hch cs[0] (List.getElem_mem _))).1
      calc d ≤ 2 ^ (3 * d - 5) := (subcaseIII2_ambient_bound hd5).le
        _ ≤ E.relIndex A * 2 ^ (3 * d - 5) := Nat.le_mul_of_pos_left _ hE_idx_pos
        _ ≤ (E.relIndex A * 2 ^ (3 * d - 5)) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ d :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos)
    exact (Nat.mul_le_mul_left _ h1).trans hM
  have hH1_M : H₁.relIndex (GalLab f ℓ) * treePotential H₁ cs[0] ≤ M := by
    have hH1_A : H₁.relIndex A = E.relIndex A * d := by
      have := Subgroup.relIndex_mul_relIndex H₁ E A hH1_le_E hE_le_A
      rw [hH1_idx_E, mul_comm] at this; exact this.symm
    have hpot_pos0 : 1 ≤ treePotential H₁ cs[0] :=
      (treePotential_pos_and_le H₁ (hch cs[0] (List.getElem_mem _))).1
    have hpow_ge : treePotential H₁ cs[0] ≤ (treePotential H₁ cs[0]) ^ d :=
      le_self_pow₀ hpot_pos0 (by omega)
    have h1 : H₁.relIndex A * treePotential H₁ cs[0] ≤ treePotential A (.node cs) := by
      rw [hH1_A, treePotential, hphi_A_eq, hpot_A_list]
      calc E.relIndex A * d * treePotential H₁ cs[0]
          ≤ E.relIndex A * 2 ^ (3 * d - 5) * treePotential H₁ cs[0] ^ d :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (subcaseIII2_ambient_bound hd5).le) hpow_ge
        _ ≤ E.relIndex A * 2 ^ (3 * d - 5) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpot_H1_le_ch d)
    have hmul := Subgroup.relIndex_mul_relIndex H₁ A (GalLab f ℓ) hH1_le_A hAG
    calc H₁.relIndex (GalLab f ℓ) * treePotential H₁ cs[0]
        = A.relIndex (GalLab f ℓ) * (H₁.relIndex A * treePotential H₁ cs[0]) := by rw [← hmul]; ring
      _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ h1
      _ ≤ M := hM
  have hH1_fuel : fuelMeasure H₁ cs[0] < fuelMeasure A (.node cs) := by
    have hpot_le : treePotential H₁ cs[0] ≤ treePotential A (.node cs) := by
      have hpot_pos0 : 1 ≤ treePotential H₁ cs[0] :=
        (treePotential_pos_and_le H₁ (hch cs[0] (List.getElem_mem _))).1
      rw [treePotential, hphi_A_eq, hpot_A_list]
      calc treePotential H₁ cs[0]
          ≤ treePotential H₁ cs[0] ^ d := le_self_pow₀ hpot_pos0 (by omega)
        _ ≤ treePotential (A ⊓ autTree cs[0]) cs[0] ^ d := Nat.pow_le_pow_left hpot_H1_le_ch d
        _ ≤ (E.relIndex A * 2 ^ (3 * d - 5)) * treePotential (A ⊓ autTree cs[0]) cs[0] ^ d :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hE_idx_pos (by positivity))
    have hlog := potLog_le_iff.2 hpot_le
    have hblt : b < r := by nlinarith only [hb_pos, hd5, hbd_eq_r]
    unfold fuelMeasure; omega
  exact ⟨hr_le_n, heven_spec.2.1, hE_iff, hE_le_A, hEaut, hE_tr, hE_head, hE_top, hA_trans,
    hE_idx_le2, hE_idx_pos, hphi_A_eq, hch_spec.2.1, hH1_eq, hH1_le_A, hH1_aut0, hReps_spec,
    hbr0, hReps_mt, hH1_idx_E, hb_pos, hcs_len_b, hbd_eq_r, hr_ge1, hpot_A_list, hpot_H1_le_ch,
    hpot_E_node, hpot_E_le_A, hAd_M, hH1_M, hH1_fuel⟩

/-- **Exact specification of Case III** (`d ≥ 5`, `A_d ≤ G_top ≤ S_d`, covering Subcases III.0,
III.1, and III.2 including the second recursive call `(W, T')` and final Vandermonde assembly). -/
theorem caseIII_spec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} {recCall : List (Perm (Fin f.natDegree)) → RootTree f.natDegree → GProg (GiantCoreOut f.natDegree)}
    {cs : List (RootTree f.natDegree)} (hV : (RootTree.node cs).Valid)
    (hd5 : 5 ≤ cs.length)
    {A : Subgroup (Perm (Fin f.natDegree))} {reds : List (Perm (Fin f.natDegree))}
    (hreds : genGroup reds = A) (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hGiant : cs.length.factorial ≤ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))))
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    (hRec : ∀ (gens : List (Perm (Fin f.natDegree))) (Tsub : RootTree f.natDegree),
      genGroup gens ≤ A → gens.length ≤ f.natDegree * f.natDegree →
      Tsub.Valid → InAutTree (genGroup gens) Tsub →
      (genGroup gens).relIndex (GalLab f ℓ) * treePotential (genGroup gens) Tsub ≤ M →
      fuelMeasure (genGroup gens) Tsub < fuelMeasure A (.node cs) →
      GiantCoreRecSpec f ℓ (genGroup gens) Tsub ((recCall gens Tsub).run O)) :
    let n := f.natDegree
    let d := cs.length
    let h0 : 0 < d := by omega
    let r := (RootTree.node cs).leaves.length
    let prog : GProg (GiantCoreOut n) := do
      let (eGens, eOrb) ← evenTopSubgroupP n cs reds
      let eCosets := eOrb.map Prod.snd
      let (h1Gens, childOrb) ← stabChildP n cs eGens ⟨0, h0⟩
      let blockReps := blockRepsFromOrb childOrb
      let out0 ← recCall h1Gens cs[0]
      let T' : RootTree n := .node (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))
      let (uGensE, cosetsE, zEOpt, treeE) ←
        match out0.zSLP with
        | none => pure (eGens, ([1] : List (Perm (Fin n))), none, T')
        | some z0 => do
          let u0Chain ← stabChainP n out0.uGens
          let (wG, wOrb) ← transversalStabP n cs blockReps u0Chain out0.cosets eGens
          let wC := wOrb.map Prod.snd
          let (_, _, tsVal) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
          let s0 := blockProdAtSLP n tsVal cs[0].leaves
          let cbPairs := crossBucketPairs blockReps out0.cosets
          let μ0 ← findSepIntP 1 cbPairs.length fun μ =>
            sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs
          let z0' := slpAddConstMul z0 s0 μ0
          let zs' := List.ofFn fun j : Fin d => z0'.relabel (blockReps j)
          let tW ← findSepIntP 0 (d * wC.length) fun t =>
            sepFromOneP f a M (prodShiftSLP n t zs') wC.tail
          let zW := prodShiftSLP n tW zs'
          let outW ← recCall wG T'
          let ewCosets := composeTransversals wC outW.cosets
          let zEW ←
            match outW.zSLP with
            | none => pure zW
            | some zSub => combineSLPsP f a M zW zSub ewCosets.tail
          pure (outW.uGens, ewCosets, some zEW, outW.tree)
      if eCosets.length ≤ 1 then
        pure ⟨uGensE, cosetsE, zEOpt, treeE⟩
      else
        let allCosets := composeTransversals eCosets cosetsE
        let (gs, idxs, _) ← findBlockProdsP f a M (cs.map RootTree.leaves) r
        let vdm := vdmFromIdxs n gs idxs
        let zFinal ←
          match zEOpt with
          | none => pure vdm
          | some zE => combineSLPsP f a M zE vdm allCosets.tail
        pure ⟨uGensE, allCosets, some zFinal, treeE⟩
    GiantCoreRecSpec f ℓ A (.node cs) (prog.run O) := by
  intro n d h0 r prog
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  let eRes := (evenTopSubgroupP n cs reds).run O
  let eGens := eRes.1; let eCosets := eRes.2.map Prod.snd; let E := genGroup eGens
  let chRes := (stabChildP n cs eGens ⟨0, h0⟩).run O
  let h1Gens := chRes.1; let childOrb := chRes.2; let H₁ := genGroup h1Gens
  let blockReps := blockRepsFromOrb childOrb
  obtain ⟨hr_le_n, heGens_len, hE_iff, hE_le_A, hEaut, hE_tr, hE_head, hE_top, hA_trans,
    hE_idx_le2, hE_idx_pos, hphi_A_eq, hh1Gens_len, hH1_eq, hH1_le_A, hH1_aut0, hReps_spec,
    hbr0, hReps_mt, hH1_idx_E, hb_pos, hcs_len_b, hbd_eq_r, hr_ge1, hpot_A_list, hpot_H1_le_ch,
    hpot_E_node, hpot_E_le_A, hAd_M, hH1_M, hH1_fuel⟩ :=
    caseIII_setup_spec O hVnode hch hnd hd2 hd5 h0 hreds hAG hAaut hGiant hM
  -- Step 3: First recursive call `out0 ← recCall h1Gens cs[0]` and transported tree `T'`
  have hout0 := hRec h1Gens cs[0] hH1_le_A hh1Gens_len (hch cs[0] (List.getElem_mem _))
    hH1_aut0 hH1_M hH1_fuel
  let out0 := (recCall h1Gens cs[0]).run O
  have hout0' : GiantCoreRecSpec f ℓ H₁ cs[0] out0 := hout0
  let T' : RootTree n := .node (List.ofFn fun j : Fin d => out0.tree.map (blockReps j))
  obtain ⟨hTj_leaves, hT'_valid, hT'_leaves, htop_T'_eq⟩ :=
    caseIII_transport_tree_spec hVnode hch hnd hd5 h0 hEaut blockReps hReps_mt
      hout0'.tree_valid hout0'.tree_leaves_iff
  -- Step 4 & 5: Dispatch to Subcase III.1 / III.2, then assemble via `caseIII_vdm_assemble_spec`
  cases hout0Z : out0.zSLP with
  | none =>
    have hmid := caseIII_subcase1_spec hVnode hch hnd hd5 h0 rfl heGens_len hEaut hE_iff hE_top
      hH1_eq blockReps hReps_spec hReps_mt hpot_E_node hout0' hout0Z hTj_leaves hT'_valid hT'_leaves htop_T'_eq
    have hprog_eq : prog.run O =
        (if eCosets.length ≤ 1 then
          ⟨eGens, [1], none, T'⟩
        else
          let allCosets := composeTransversals eCosets [1]
          let bp := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
          let vdm := vdmFromIdxs n bp.1 bp.2.1
          let zFinal := ((none : Option (SLP n)).elim (pure vdm) (fun zE => combineSLPsP f a M zE vdm allCosets.tail)).run O
          ⟨eGens, allCosets, some zFinal, T'⟩) := by
      unfold prog
      simp only [Prog.run_bind]
      have ho0 : (recCall (stabChildP n cs (evenTopSubgroupP n cs reds |>.run O).1 ⟨0, h0⟩ |>.run O).1 cs[0]).run O = out0 := rfl
      rw [ho0, hout0Z]
      simp only [Prog.run_bind, Prog.run_pure']
      split_ifs <;> (simp only [Prog.run_bind, Prog.run_pure', Option.elim]; rfl)
    rw [hprog_eq]
    exact caseIII_vdm_assemble_spec hO hg hn hVnode hd5 hb_pos hcs_len_b hbd_eq_r
      hAG hAaut hA_trans hE_iff hE_le_A hE_idx_le2 hE_tr hE_head hpot_E_le_A hAd_M hM hmid
  | some z0 =>
    let u0Chain := (stabChainP n out0.uGens).run O
    let wRes := (transversalStabP n cs blockReps u0Chain out0.cosets eGens).run O
    let wG := wRes.1; let wC := wRes.2.map Prod.snd; let W := genGroup wG
    let tsVal := ((findBlockProdsP f a M (cs.map RootTree.leaves) r).run O).2.2
    let s0 := blockProdAtSLP n tsVal cs[0].leaves
    let cbPairs := crossBucketPairs blockReps out0.cosets
    let μ0 := (findSepIntP 1 cbPairs.length fun μ =>
      sepPairsRelabelP f a M (slpAddConstMul z0 s0 μ) cbPairs).run O
    let z0' := slpAddConstMul z0 s0 μ0
    let zs' := List.ofFn fun j : Fin d => z0'.relabel (blockReps j)
    let tW := (findSepIntP 0 (d * wC.length) fun t => sepFromOneP f a M (prodShiftSLP n t zs') wC.tail).run O
    let zW := prodShiftSLP n tW zs'
    obtain ⟨hW_le_E, hW_len, hW_tr, hW_head', hW_aut_T', hpot_W_conserve, hDW_pos, hW_fuel,
      hW_M, hW_ne_E, hfixKer_W, hzW_W, hzW_vars, hzW_cb, hzW_gates, hzW_deg, hzW_stab⟩ :=
      caseIII_subcase2_zW_spec hO hg hn hVnode hch hnd hd5 h0 rfl hAG hAaut hE_le_A hE_idx_pos
        hE_iff hA_trans hH1_eq hH1_idx_E blockReps hReps_spec hReps_mt hbr0 hbd_eq_r hr_le_n
        hphi_A_eq hpot_A_list hpot_H1_le_ch hpot_E_node hpot_E_le_A hAd_M hM
        hout0' hout0Z hTj_leaves hT'_valid hT'_leaves htop_T'_eq
    have houtW := hRec wG T' (hW_le_E.trans hE_le_A) hW_len hT'_valid hW_aut_T' hW_M hW_fuel
    let outW := (recCall wG T').run O
    have houtW' : GiantCoreRecSpec f ℓ W T' outW := houtW
    have hmid := caseIII_subcase2_combine_spec hO hg hn hVnode hr_ge1 hr_le_n hAG hE_le_A hW_le_E
      hT'_valid hT'_leaves hpot_E_le_A hM hW_tr hW_head' hpot_W_conserve hDW_pos hW_ne_E hfixKer_W
      hzW_W hzW_vars hzW_cb hzW_gates hzW_deg hzW_stab houtW'
    let ewCosets := composeTransversals wC outW.cosets
    let zEW := (outW.zSLP.elim (pure zW) (fun zSub => combineSLPsP f a M zW zSub ewCosets.tail)).run O
    let midOut : GiantCoreOut n := ⟨outW.uGens, ewCosets, some zEW, outW.tree⟩
    have hprog_eq : prog.run O =
        (if eCosets.length ≤ 1 then
          midOut
        else
          let allCosets := composeTransversals eCosets midOut.cosets
          let bp := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
          let vdm := vdmFromIdxs n bp.1 bp.2.1
          let zFinal := (midOut.zSLP.elim (pure vdm) (fun zE => combineSLPsP f a M zE vdm allCosets.tail)).run O
          ⟨midOut.uGens, allCosets, some zFinal, midOut.tree⟩) := by
      unfold prog
      simp only [Prog.run_bind]
      have ho0 : (recCall (stabChildP n cs (evenTopSubgroupP n cs reds |>.run O).1 ⟨0, h0⟩ |>.run O).1 cs[0]).run O = out0 := rfl
      rw [ho0, hout0Z]
      simp only [Prog.run_bind]
      have hoW : (recCall
          (transversalStabP n cs
            (blockRepsFromOrb (stabChildP n cs (evenTopSubgroupP n cs reds |>.run O).1 ⟨0, h0⟩ |>.run O).2)
            (stabChainP n out0.uGens |>.run O) out0.cosets (evenTopSubgroupP n cs reds |>.run O).1 |>.run O).1
          (.node (List.ofFn fun j : Fin d =>
            out0.tree.map (blockRepsFromOrb (stabChildP n cs (evenTopSubgroupP n cs reds |>.run O).1 ⟨0, h0⟩ |>.run O).2 j)))).run O =
          outW := rfl
      rw [hoW]
      cases hwz : outW.zSLP <;>
        (simp only [Prog.run_bind, Prog.run_pure', midOut, zEW, hwz, Option.elim];
         split_ifs <;> (simp only [Prog.run_bind, Prog.run_pure']; rfl))
    rw [hprog_eq]
    exact caseIII_vdm_assemble_spec hO hg hn hVnode hd5 hb_pos hcs_len_b hbd_eq_r
      hAG hAaut hA_trans hE_iff hE_le_A hE_idx_le2 hE_tr hE_head hpot_E_le_A hAd_M hM hmid

end CaseIIISpec

end GaloisGroups.E2E.Primitive
