import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCaseIII

/-!
# Inductive Specification of `giantCoreRecP` (`O2_GiantCoreTree.md` Theorem 2.4)

This module connects all branch specifications (`giantCoreRecSpec_base`, `runCaseIChildrenP_spec`,
`stepA1_invariants`, `stepA2_invariants`, `caseII_spec`, `caseIII_spec`) into the full fueled
inductive theorem `giantCoreRecP_spec`: by induction on `fuel`, every valid call `(aGens, T)` with
`fuelMeasure (genGroup aGens) T ≤ fuel` satisfies `GiantCoreRecSpec f ℓ (genGroup aGens) T`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## Main inductive correctness theorem (`giantCoreRecP_spec`) -/

section RecSpecMain

variable {O : GOracle}

/-- Helper: in any valid node `.node cs`, every child `c ∈ cs` has strictly fewer leaves than
`.node cs`. -/
theorem child_leaves_lt_node_leaves {n : ℕ} {cs : List (RootTree n)}
    (hV : (RootTree.node cs).Valid) {c : RootTree n} (hc : c ∈ cs) :
    c.leaves.length < (RootTree.node cs).leaves.length := by
  cases hV with
  | node hd2 hch hnd =>
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hsum : ∀ l : List (RootTree n), (∀ t ∈ l, 1 ≤ t.leaves.length) →
      ∀ (j : ℕ) (hj : j < l.length), 2 ≤ l.length →
        (l[j]'hj).leaves.length < (RootTree.leavesList l).length := by
    intro l; induction l with
    | nil => intro _ _ hj _; simp at hj
    | cons a tl ih =>
      intro hpos j hj h2
      have ha1 := hpos a (by simp)
      cases j with
      | zero =>
        cases tl with
        | nil => simp at h2
        | cons b tl' =>
          have hb1 := hpos b (by simp)
          simp only [List.getElem_cons_zero, RootTree.leavesList, List.length_append]
          omega
      | succ j' =>
        simp only [List.getElem_cons_succ, RootTree.leavesList, List.length_append]
        have hle : (tl[j']'(by simpa using hj)).leaves.length ≤ (RootTree.leavesList tl).length := by
          have aux : ∀ (ls : List (RootTree n)) (k : ℕ) (hk : k < ls.length),
              (ls[k]'hk).leaves.length ≤ (RootTree.leavesList ls).length := by
            intro ls; induction ls with
            | nil => intro _ hk; simp at hk
            | cons x rest ihr =>
              intro k hk
              cases k with
              | zero => simp [RootTree.leavesList]
              | succ k' =>
                have := ihr k' (by simpa using hk)
                simp only [List.getElem_cons_succ, RootTree.leavesList, List.length_append]
                omega
          exact aux tl j' (by simpa using hj)
        omega
  exact hsum cs (fun t ht => RootTree.leaves_length_pos_of_valid (hch t ht)) i hi hd2

/-- Helper: if `c ∈ cs` and `B ≤ A`, `B ≤ autTree c`, then `treePotential B c ≤ treePotential A (.node cs)`. -/
theorem treePotential_child_le_node {n : ℕ} {cs : List (RootTree n)}
    (hV : (RootTree.node cs).Valid) {A B : Subgroup (Perm (Fin n))}
    (hBA : B ≤ A) {c : RootTree n} (hc : c ∈ cs) (hBc : B ≤ autTree c) :
    treePotential B c ≤ treePotential A (.node cs) := by
  cases hV with
  | node hd2 hch hnd =>
  have h1 : treePotential B c ≤ treePotential (A ⊓ autTree c) c :=
    treePotential_mono (le_inf hBA hBc) c
  have h2 : treePotential (A ⊓ autTree c) c ≤ treePotentialList A cs := by
    have aux : ∀ l : List (RootTree n), (∀ t ∈ l, t.Valid) → c ∈ l →
        treePotential (A ⊓ autTree c) c ≤ treePotentialList A l := by
      intro l; induction l with
      | nil => intro _ hc'; simp at hc'
      | cons a tl ih =>
        intro hl hc'
        have ha_pos := (treePotential_pos_and_le (A ⊓ autTree a) (hl a (by simp))).1
        have htl_pos := treePotentialList_pos A tl fun t ht => hl t (by simp [ht])
        simp only [treePotentialList]
        rcases List.mem_cons.1 hc' with rfl | hmem
        · exact Nat.le_mul_of_pos_right _ htl_pos
        · exact (ih (fun t ht => hl t (by simp [ht])) hmem).trans (Nat.le_mul_of_pos_left _ ha_pos)
    exact aux cs hch hc
  have hphi_pos : 1 ≤ phi (nodeActionOf A cs) cs.length := by
    cases nodeActionOf A cs <;> simp only [phi]
    · exact le_rfl
    · split_ifs <;> exact Nat.one_le_pow _ _ (by norm_num)
    · exact Nat.one_le_pow _ _ (by norm_num)
  rw [treePotential]
  exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ hphi_pos)

/-- Helper: if `orbit (reds.map (topPermOfTree cs)) ⟨0, h0⟩` has length `≥ cs.length`, then
`A = genGroup reds` acts transitively on `Fin cs.length` via `topPermOfTree cs`. -/
theorem topAction_transitive_of_orbit_ge {n : ℕ} {cs : List (RootTree n)}
    (hV : (RootTree.node cs).Valid) (h0 : 0 < cs.length)
    {A : Subgroup (Perm (Fin n))} {reds : List (Perm (Fin n))}
    (hreds : genGroup reds = A) (hAaut : InAutTree A (.node cs))
    (horb_ge : cs.length ≤ ((orbit (reds.map (topPermOfTree cs)) ⟨0, h0⟩).map Prod.fst).length) :
    ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j := by
  set topGens := reds.map (topPermOfTree cs)
  set orb0 := (orbit topGens ⟨0, h0⟩).map Prod.fst
  have hnd : orb0.Nodup := nodup_orbit topGens ⟨0, h0⟩
  have hcard : orb0.toFinset.card = cs.length := by
    have h1 : orb0.toFinset.card ≤ cs.length := by
      simpa [Fintype.card_fin] using Finset.card_le_univ orb0.toFinset
    rw [List.toFinset_card_of_nodup hnd] at h1 ⊢
    omega
  have huniv : orb0.toFinset = Finset.univ :=
    Finset.eq_univ_of_card orb0.toFinset (by simpa [Fintype.card_fin] using hcard)
  have htop_gen := genGroup_topGens_eq hV hreds hAaut
  have hfrom0 : ∀ i : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g ⟨0, h0⟩ = i := by
    intro i
    have hi : i ∈ orb0 := List.mem_toFinset.1 (huniv ▸ Finset.mem_univ i)
    change i ∈ orbKeys (orbit topGens ⟨0, h0⟩) at hi
    rw [mem_orbKeys_iff (oValid_orbit topGens ⟨0, h0⟩) (orbit_closed topGens ⟨0, h0⟩)
      (prefix_orbit topGens ⟨0, h0⟩)] at hi
    obtain ⟨σ, hσ, rfl⟩ := hi
    obtain ⟨g, hg, rfl⟩ := (htop_gen σ).1 hσ
    exact ⟨g, hg, rfl⟩
  intro i j
  obtain ⟨g₁, hg₁, h1⟩ := hfrom0 i
  obtain ⟨g₂, hg₂, h2⟩ := hfrom0 j
  refine ⟨g₂ * g₁⁻¹, A.mul_mem hg₂ (A.inv_mem hg₁), ?_⟩
  have hm := (topHom hV).map_mul ⟨g₂, hAaut hg₂⟩ ⟨g₁⁻¹, hAaut (A.inv_mem hg₁)⟩
  have hi := (topHom hV).map_inv ⟨g₁, hAaut hg₁⟩
  change topPermOfTree cs (g₂ * g₁⁻¹) = topPermOfTree cs g₂ * topPermOfTree cs g₁⁻¹ at hm
  change topPermOfTree cs g₁⁻¹ = (topPermOfTree cs g₁)⁻¹ at hi
  rw [hm, hi, ← h1]; simp [h2]

/-- **Main fueled inductive specification of `giantCoreRecP`** (`O2_GiantCoreTree.md` Theorem 2.4).
Requires ONLY `Level0Spec O` and `PraegerSaxl1980` (CFSG-free, QRH-free). -/
theorem giantCoreRecP_spec (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} (fuel : ℕ) :
    ∀ (aGens : List (Perm (Fin f.natDegree))) (T : RootTree f.natDegree),
      genGroup aGens ≤ GalLab f ℓ →
      T.Valid →
      InAutTree (genGroup aGens) T →
      (genGroup aGens).relIndex (GalLab f ℓ) * treePotential (genGroup aGens) T ≤ M →
      fuelMeasure (genGroup aGens) T ≤ fuel →
      GiantCoreRecSpec f ℓ (genGroup aGens) T ((giantCoreRecP fuel f a M aGens T).run O) := by
  induction fuel with
  | zero =>
    intro aGens T _ hV _ _ hfuel
    have h1 : 1 ≤ T.leaves.length := RootTree.leaves_length_pos_of_valid hV
    unfold fuelMeasure at hfuel
    omega
  | succ fuel ih =>
    intro aGens T hAG hV hAaut hM hfuel
    set A := genGroup aGens
    set reds := tableGens (sims [] aGens)
    have hsr : (simsReduceP aGens).run O = reds := run_simsReduceP O aGens
    have hreds : genGroup reds = A := by rw [← hsr]; exact (simsReduceP_spec O aGens).1
    have hreds_len : reds.length ≤ f.natDegree * f.natDegree := by rw [← hsr]; exact (simsReduceP_spec O aGens).2
    cases T with
    | leaf x =>
      have hfix : A ≤ fixKer (.leaf x) := le_fixKer_of_leaves_length_le_one hV hAaut (by simp [RootTree.leaves])
      have hrun : (giantCoreRecP (fuel + 1) f a M aGens (.leaf x)).run O = ⟨reds, [1], none, .leaf x⟩ := by
        simp [giantCoreRecP, reds, run_simsReduceP]
      rw [hrun]
      exact giantCoreRecSpec_base hreds hreds_len hV hAaut hfix
    | node cs =>
      cases hV with
      | node hd2 hch hnd =>
      have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
      simp only [giantCoreRecP, Prog.run_bind, dite_eq_left hd2]
      rw [hsr]
      by_cases hfix : (reds.all fun g => (RootTree.node cs).leaves.all fun x => decide (g x = x)) = true
      · rw [ite_eq_left hfix, Prog.run_pure']
        -- Base: `fixesLeaves = true`
        have hAfix : A ≤ fixKer (.node cs) := by
          rw [← hreds]
          intro g hg
          unfold genGroup at hg
          induction hg using Subgroup.closure_induction with
          | mem r hr =>
            intro x hx
            have h1 := List.all_eq_true.1 hfix r hr
            have h2 := List.all_eq_true.1 h1 x hx
            simpa using h2
          | one => exact (fixKer _).one_mem
          | mul _ _ _ _ ih1 ih2 => exact (fixKer _).mul_mem ih1 ih2
          | inv _ _ ih1 => exact (fixKer _).inv_mem ih1
        exact giantCoreRecSpec_base hreds hreds_len hVnode hAaut hAfix
      · rw [ite_eq_right hfix]
        by_cases htriv : ((reds.map (topPermOfTree cs)).all fun σ => decide (σ = 1)) = true
        · rw [ite_eq_left htriv]
          -- Case I: trivial top action
          have hTopTriv : ∀ g ∈ A, topPermOfTree cs g = 1 := by
            have htg := genGroup_topGens_eq hVnode hreds hAaut
            have hcl : ∀ σ ∈ genGroup (reds.map (topPermOfTree cs)), σ = 1 := by
              intro σ hσ
              unfold genGroup at hσ
              induction hσ using Subgroup.closure_induction with
              | mem τ hτ => simpa using List.all_eq_true.1 htriv τ hτ
              | one => rfl
              | mul _ _ _ _ ih1 ih2 => rw [ih1, ih2, mul_one]
              | inv _ _ ih1 => rw [ih1, inv_one]
            intro g hg
            exact hcl _ ((htg _).2 ⟨g, hg, rfl⟩)
          refine runCaseIChildrenP_spec hO hg hn hVnode hreds hreds_len hAG hAaut hTopTriv hM ?_
          intro gens c hc hle hlen hMc
          have hAc : A ≤ autTree c := fun g hg => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
            have hsp := topPermOfTree_spec hVnode (hAaut hg) ⟨i, hi⟩
            have h1 : topPermOfTree cs g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hTopTriv g hg]; rfl
            exact (congrArg (fun idx => cs[idx]) h1) ▸ hsp
          have hBc : InAutTree (genGroup gens) c := hle.trans hAc
          have hpot_le : treePotential (genGroup gens) c ≤ treePotential A (.node cs) :=
            treePotential_child_le_node hVnode hle hc hBc
          have hlt_r := child_leaves_lt_node_leaves hVnode hc
          have hlog_le := potLog_le_iff.2 hpot_le
          have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by unfold fuelMeasure at hfuel ⊢; omega
          exact ih gens c (hle.trans hAG) (hch c hc) hBc hMc hfuel_c
        · rw [ite_eq_right htriv]
          by_cases horb : ((orbit (reds.map (topPermOfTree cs)) ⟨0, by omega⟩).map Prod.fst).length < cs.length
          · rw [ite_eq_left horb]
            -- Step A.1: intransitive top action
            have hNotTriv : ¬ ∀ g ∈ A, topPermOfTree cs g = 1 := by
              intro hall
              have htrue : (reds.map (topPermOfTree cs)).all (fun σ => decide (σ = 1)) = true := by
                rw [List.all_eq_true]; intro σ hσ
                obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hσ
                simp [hall r (hreds ▸ mem_genGroup_of_mem hr)]
              exact htriv htrue
            have hA1 := stepA1_invariants hVnode hreds hAaut (by omega : 0 < cs.length) hNotTriv horb
            obtain ⟨hVref, hLref, hAutRef, hTopRef, hPotRef⟩ := hA1
            dsimp only at hVref hLref hAutRef hTopRef hPotRef
            have hPotLe : treePotential A _ ≤ treePotential A (.node cs) :=
              (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)).trans hPotRef
            have hMref : A.relIndex (GalLab f ℓ) * treePotential A _ ≤ M :=
              (Nat.mul_le_mul_left _ hPotLe).trans hM
            refine GiantCoreRecSpec.of_refinement hVnode hVref hLref hPotLe ?_
            have hSub := runCaseIChildrenP_spec (recCall := giantCoreRecP fuel f a M)
              hO hg hn hVref hreds hreds_len hAG hAutRef hTopRef hMref (by
                intro gens c hc hle hlen hMc
                have hAc : A ≤ autTree c := fun g hg => by
                  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
                  have hsp := topPermOfTree_spec hVref (hAutRef hg) ⟨i, hi⟩
                  have h1 : topPermOfTree _ g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hTopRef g hg]; rfl
                  simp only [h1] at hsp; exact hsp
                have hBc : InAutTree (genGroup gens) c := hle.trans hAc
                have hpot_le : treePotential (genGroup gens) c ≤ treePotential A (.node cs) :=
                  (treePotential_child_le_node hVref hle hc hBc).trans hPotLe
                have hlt_r : c.leaves.length < (RootTree.node cs).leaves.length := by
                  have h1 := child_leaves_lt_node_leaves hVref hc
                  have h2 := leaves_length_eq_of_valid_iff hVref hVnode hLref
                  omega
                have hlog_le := potLog_le_iff.2 hpot_le
                have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by unfold fuelMeasure at hfuel ⊢; omega
                have hcV : c.Valid := by cases hVref with | node _ hch' _ => exact hch' c hc
                exact ih gens c (hle.trans hAG) hcV hBc hMc hfuel_c)
            convert hSub using 1
            congr 2
            congr 1
            · generalize List.filter (fun i => List.elem i (List.map Prod.fst (orbit (List.map (topPermOfTree cs) reds) ⟨0, by omega⟩))) (List.finRange cs.length) = l
              cases l with | nil => rfl | cons x tl => cases tl <;> rfl
            · congr 1
              generalize List.filter (fun i => !List.elem i (List.map Prod.fst (orbit (List.map (topPermOfTree cs) reds) ⟨0, by omega⟩))) (List.finRange cs.length) = l
              cases l with | nil => rfl | cons x tl => cases tl <;> rfl
          · rw [ite_eq_right horb, Prog.run_bind]
            -- Transitive top action: dispatch on `findBlockSystemP`
            have htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j :=
              topAction_transitive_of_orbit_ge hVnode (by omega) hreds hAaut (by omega)
            cases hBS : (findBlockSystemP cs.length (reds.map (topPermOfTree cs))).run O with
            | some blocks =>
              -- Step A.2: imprimitive top action
              let T_ref : RootTree f.natDegree := .node (blocks.map fun B => .node (B.map fun i => cs[i]))
              obtain ⟨hVref, hLref, hAutRef, hPotRef⟩ := stepA2_invariants hVnode hreds hAaut htrans hBS
              have hPotLe : treePotential A T_ref ≤ treePotential A (.node cs) :=
                (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)).trans hPotRef
              have hLogDrop : 2 + potLog A T_ref ≤ potLog A (.node cs) :=
                potLog_add_le_of_mul_le (show 2 ^ 2 * treePotential A T_ref ≤ treePotential A (.node cs) from hPotRef)
              have hLenEq : T_ref.leaves.length = (RootTree.node cs).leaves.length :=
                leaves_length_eq_of_valid_iff hVref hVnode hLref
              have hfuel_ref : fuelMeasure A T_ref ≤ fuel := by unfold fuelMeasure at hfuel ⊢; omega
              have hMref : A.relIndex (GalLab f ℓ) * treePotential A T_ref ≤ M :=
                (Nat.mul_le_mul_left _ hPotLe).trans hM
              refine GiantCoreRecSpec.of_refinement hVnode hVref hLref hPotLe ?_
              have := ih reds T_ref (hreds.symm ▸ hAG) hVref (hreds.symm ▸ hAutRef) (hreds.symm ▸ hMref) (hreds.symm ▸ hfuel_ref)
              rwa [hreds] at this
            | none =>
              rw [Prog.run_bind]
              -- Primitive top action: Case II vs. Case III
              have htop_gen := genGroup_topGens_eq hVnode hreds hAaut
              have htrans_top : ∀ i j : Fin cs.length, ∃ σ ∈ genGroup (reds.map (topPermOfTree cs)), σ i = j := by
                intro i j; obtain ⟨g, hg, hij⟩ := htrans i j
                exact ⟨topPermOfTree cs g, (htop_gen _).2 ⟨g, hg, rfl⟩, hij⟩
              have hPrim := isPreprimitive_of_findBlockSystemP_none hd2 htrans_top hBS
              have hord_eq : (groupOrderP cs.length (reds.map (topPermOfTree cs))).run O =
                  Nat.card (genGroup (reds.map (topPermOfTree cs))) := run_groupOrderP O _ _
              by_cases hcaseII : (decide (cs.length ≤ 4) ||
                  decide (2 * (groupOrderP cs.length (reds.map (topPermOfTree cs))).run O < cs.length.factorial)) = true
              · rw [ite_eq_left hcaseII]
                -- Case II: `d ≤ 4 ∨ 2 * |G_top| < d!`
                have hCII : cs.length ≤ 4 ∨ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))) < cs.length.factorial := by
                  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hord_eq] at hcaseII
                  exact hcaseII
                have hII := caseII_spec (recCall := giantCoreRecP fuel f a M)
                  hO hPS hg hn hVnode hreds hAG hAaut htrans hPrim hCII hM (by
                    intro gens c hc hle hBc hlen hMc
                    have hpot_le : treePotential (genGroup gens) c ≤ treePotential A (.node cs) :=
                      treePotential_child_le_node hVnode hle hc hBc
                    have hlt_r := child_leaves_lt_node_leaves hVnode hc
                    have hlog_le := potLog_le_iff.2 hpot_le
                    have hfuel_c : fuelMeasure (genGroup gens) c ≤ fuel := by unfold fuelMeasure at hfuel ⊢; omega
                    exact ih gens c (hle.trans hAG) (hch c hc) hBc hMc hfuel_c)
                exact hII
              · rw [ite_eq_right hcaseII]
                -- Case III: `d ≥ 5 ∧ d! ≤ 2 * |G_top|`
                have hnotCII : ¬ (cs.length ≤ 4 ∨ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))) < cs.length.factorial) := by
                  intro h; apply hcaseII
                  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hord_eq]
                  exact h
                have hd5 : 5 ≤ cs.length := by omega
                have hGiant : cs.length.factorial ≤ 2 * Nat.card (genGroup (reds.map (topPermOfTree cs))) := by omega
                exact caseIII_spec (recCall := giantCoreRecP fuel f a M)
                  hO hg hn hVnode hd5 hreds hAG hAaut hGiant hM (by
                    intro gens Tsub hle hlen hVT hAutT hMT hfuelT
                    exact ih gens Tsub (hle.trans hAG) hVT hAutT hMT (by omega))

end RecSpecMain

end GaloisGroups.E2E.Primitive
