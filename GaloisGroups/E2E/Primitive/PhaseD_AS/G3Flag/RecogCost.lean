import Mathlib
import GaloisGroups.E2E.Primitive.FrontEnd
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Branch
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs

/-!
# Family `G3` Recognition Cost Bounds (`PhaseD_AS.G3Flag.RecogCost`)

Proves polynomial `PolyB` oracle cost bounds for `flagKReduceP` and `g3RecogP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core

noncomputable section RecogCost

private theorem natDegree_le_inSize' (f : ℤ[X]) (a : List (ℚ × ℚ)) : f.natDegree ≤ inSize f a := by
  have h1 : f.natDegree + 1 ≤ polySize f := by
    unfold polySize
    calc f.natDegree + 1 = ∑ _ ∈ Finset.range (f.natDegree + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
          Finset.sum_le_sum fun _ _ => Nat.succ_le_succ (Nat.zero_le _)
  have h2 : polySize f ≤ inSize f a := Nat.le_add_right _ _
  omega

private theorem nodup_eraseDups_cost {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ n : ℕ, ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup
  | 0, [], _ => by simp
  | _ + 1, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, nodup_eraseDups_cost n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩
    rw [List.mem_eraseDups, List.mem_filter] at ha
    simp at ha

private theorem extractFibersPure_le {n : ℕ} {Γ : GraphData} {NK : ℕ} {F1 F2 G1 G2}
    (h : extractFibersPure n Γ = some ⟨NK, F1, F2, G1, G2⟩) :
    NK ≤ 2 * n ∧ ∀ i j, (F1 i).length ≤ n ∧ (F2 j).length ≤ n := by
  unfold extractFibersPure at h
  split_ifs at h with hN hn
  dsimp only at h
  split_ifs at h with hnone
  rcases hbip : isConnectedBipartiteB _ with _ | ⟨s1, s2⟩
  · rw [hbip] at h; cases h
  · rw [hbip] at h; dsimp only at h
    split_ifs at h with hsEq hNK
    cases h
    have hlen_le : ∀ {m : ℕ} {G : CompGraph m} {s1 s2 : List (Fin m)},
        isConnectedBipartiteB G = some (s1, s2) → s1.length ≤ m := by
      intro m G s1 s2 hb
      unfold isConnectedBipartiteB at hb
      split_ifs at hb with hm
      dsimp only at hb
      rcases hlp : isConnectedBipartiteB.loop G m [⟨0, hm⟩] [] with ⟨c0, c1⟩
      rw [hlp] at hb; dsimp only at hb
      split_ifs at hb with hok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have hnd : ∀ (r : ℕ) (a b : List (Fin m)), a.length ≤ m →
          (isConnectedBipartiteB.loop G r a b).1.length ≤ m := by
        intro r; induction r with
        | zero => intro a b ha; exact ha
        | succ r ih =>
          intro a b _
          exact ih _ _ (by simpa using List.length_filter_le _ (List.finRange m))
      have h1 := hnd m [⟨0, hm⟩] [] (by simp; omega)
      rw [hlp] at h1; exact h1
    have hNF_le : ∀ (G : GraphData) (f : List (Fin G.N) → List (Fin n)),
        ((graphComponents G).map f).eraseDups.length ≤ G.N := fun G f => by
      classical
      set L := (graphComponents G).map f
      have h1 : L.eraseDups.length ≤ L.length := by
        calc L.eraseDups.length = L.eraseDups.toFinset.card :=
              (List.toFinset_card_of_nodup (nodup_eraseDups_cost _ L le_rfl)).symm
          _ ≤ L.toFinset.card := Finset.card_le_card fun x hx =>
              List.mem_toFinset.2 (List.mem_eraseDups.1 (List.mem_toFinset.1 hx))
          _ ≤ L.length := List.toFinset_card_le L
      calc L.eraseDups.length ≤ L.length := h1
        _ = (graphComponents G).length := List.length_map _
        _ ≤ G.N := by
            rw [graphComponents_eq, List.length_map]
            unfold compReps compRepsWith
            simpa using List.length_filter_le _ (List.finRange G.N)
    have hlen_canon : ∀ l : List (Fin n), (canonFinList l).length ≤ n := fun l => by
      unfold canonFinList
      simpa using List.length_filter_le _ (List.finRange n)
    have hlen_mem : ∀ (L : List (List (Fin n))) (idx : Fin L.length),
        (∀ s ∈ L, s.length ≤ n) → (L[idx.1]'idx.2).length ≤ n := fun L idx h => h _ (List.getElem_mem idx.2)
    refine ⟨(hlen_le hbip).trans (hNF_le ⟨2 * n, _⟩ _), fun i j => ?_⟩
    dsimp only
    refine ⟨hlen_mem _ _ fun s hs => ?_, hlen_mem _ _ fun s hs => ?_⟩
    · rw [List.mem_eraseDups, List.mem_map] at hs; obtain ⟨K, _, rfl⟩ := hs; exact hlen_canon _
    · rw [List.mem_eraseDups, List.mem_map] at hs; obtain ⟨K, _, rfl⟩ := hs; exact hlen_canon _

private theorem flagKExtractPure_bounds {n : ℕ} {Γ : GraphData} {D : FlagKData n}
    (hD : flagKExtractPure n Γ = some D) :
    D.M ≤ n ∧ ∀ P Q, (D.B_PG P).length ≤ n ∧ (D.B_PGstar Q).length ≤ n := by
  unfold flagKExtractPure at hD
  cases hef : extractFibersPure n Γ with
  | none => rw [hef] at hD; cases hD
  | some v =>
    rcases v with ⟨NK, F1, F2, G1, G2⟩
    rw [hef] at hD; dsimp only at hD
    split at hD
    · cases hD
    · rename_i M k B_PG B_PGstar hpts
      split_ifs at hD with hM h3M
      split at hD
      · split at hD
        · have hsome : ∀ {α : Type} {P : Prop} {inst : Decidable P} {x y : α},
              @ite (Option α) P inst (some x) none = some y → x = y := fun {_ _ inst _ _} h => by
            cases inst with
            | isTrue _ => exact Option.some.inj h
            | isFalse _ => cases h
          have hDeq := hsome hD
          subst hDeq
          dsimp only
          refine ⟨by omega, fun P Q => ?_⟩
          have hlen_canon : ∀ l : List (Fin n), (canonFinList l).length ≤ n := fun l => by
            unfold canonFinList; simpa using List.length_filter_le _ (List.finRange n)
          split_ifs at hpts with hc hs
          · cases hpts
            exact (extractFibersPure_le hef).2 P Q
          · rcases hg1 : grassDescent G1 with _ | ⟨q1, M1, l1, p1⟩
            · rw [hg1] at hpts; cases hpts
            · rcases hg2 : grassDescent G2 with _ | ⟨q2, M2, l2, p2⟩
              · rw [hg1, hg2] at hpts; cases hpts
              · rw [hg1, hg2] at hpts; dsimp only at hpts
                rcases hv1 : verifyGrassB G1 q1 M1 l1 p1 with _ | ⟨d1, k1⟩
                · rw [hv1] at hpts; cases hpts
                · rcases hv2 : verifyGrassB G2 q2 M2 l2 p2 with _ | ⟨d2, k2⟩
                  · rw [hv1, hv2] at hpts; cases hpts
                  · rw [hv1, hv2] at hpts; dsimp only at hpts
                    split_ifs at hpts with heq
                    cases hpts; exact ⟨hlen_canon _, hlen_canon _⟩
        · cases hD
      · cases hD

/-- Polynomial cost bound for `flagKReduceP`. -/
theorem flagKReduceP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (Γ : GraphData), (flagKReduceP n Γ).cost O ≤ K * (n + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := algorithmGP_cost hO
  let B : ℕ → ℕ := fun X =>
    (X ^ 4 + 1) * (K₀ * 3 ^ K₀) + 2 * (KA * (2 * X + 2) ^ KA) +
    (X * X) * ((X * (X + 1) + 1) * (K₀ * 3 ^ K₀))
  have hB : PolyB B :=
    polyB_add
      (polyB_add
        (polyB_mul (polyB_add (polyB_pow polyB_id 4) (polyB_const 1)) (polyB_const _))
        (polyB_mul (polyB_const 2) (polyB_mul (polyB_const KA)
          (polyB_pow (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 2)) KA))))
      (polyB_mul (polyB_mul polyB_id polyB_id)
        (polyB_mul (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) (polyB_const 1))
          (polyB_const _)))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun n Γ => (?_ : (flagKReduceP n Γ).cost O ≤ B n).trans (hK n)⟩
  unfold flagKReduceP
  rw [Prog.cost_bind]
  have hstep1 : (stepsP (n ^ 4 + 1)).cost O ≤ (n ^ 4 + 1) * (K₀ * 3 ^ K₀) :=
    cost_stepsP hK₀ (n ^ 4 + 1)
  cases hef : extractFibersPure n Γ with
  | none =>
    simp only [Prog.cost_pure', add_zero]
    exact hstep1.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  | some fib =>
    rcases fib with ⟨NK, F1, F2, G1, G2⟩
    have hNK := (extractFibersPure_le hef).1
    dsimp only
    have htail : (match flagKExtractPure n Γ with
        | none => pure none
        | some D =>
          let pairs := (List.finRange D.M).flatMap fun P => (List.finRange D.M).map fun Q => (P, Q)
          do let _ ← pairs.mapM fun (p : Fin D.M × Fin D.M) =>
               Omega2fSLP.flagKCommonNbrP ((D.B_PG p.1).map Fin.val) ((D.B_PGstar p.2).map Fin.val) D.cMin
             pure (some D)).cost O ≤ (n * n) * ((n * (n + 1) + 1) * (K₀ * 3 ^ K₀)) := by
      cases hD : flagKExtractPure n Γ with
      | none => simp
      | some D =>
        obtain ⟨hDM, hBlen⟩ := flagKExtractPure_bounds hD
        rw [Prog.cost_bind, Prog.cost_pure', add_zero]
        have hmapM : ∀ (l : List (Fin D.M × Fin D.M)),
            (l.mapM fun p => Omega2fSLP.flagKCommonNbrP ((D.B_PG p.1).map Fin.val) ((D.B_PGstar p.2).map Fin.val) D.cMin).cost O ≤
              l.length * ((n * (n + 1) + 1) * (K₀ * 3 ^ K₀)) := by
          intro l; induction l with
          | nil => simp
          | cons p rest ih =>
            simp only [List.mapM_cons, Prog.cost_bind, Prog.cost_pure', add_zero, List.length_cons]
            have hp_cost : (Omega2fSLP.flagKCommonNbrP ((D.B_PG p.1).map Fin.val) ((D.B_PGstar p.2).map Fin.val) D.cMin).cost O ≤
                (n * (n + 1) + 1) * (K₀ * 3 ^ K₀) := by
              have h1 := (Omega2fSLP.flagKCommonNbrP_cost O hK₀ ((D.B_PG p.1).map Fin.val) ((D.B_PGstar p.2).map Fin.val) D.cMin).2
              have h2 := (hBlen p.1 p.2).1; have h3 := (hBlen p.1 p.2).2
              simp only [List.length_map] at h1
              exact h1.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul h2 (Nat.add_le_add_right h3 1)) 1))
            calc _ ≤ (n * (n + 1) + 1) * (K₀ * 3 ^ K₀) + rest.length * ((n * (n + 1) + 1) * (K₀ * 3 ^ K₀)) :=
                  Nat.add_le_add hp_cost ih
              _ = (rest.length + 1) * ((n * (n + 1) + 1) * (K₀ * 3 ^ K₀)) := by ring
        refine (hmapM _).trans (Nat.mul_le_mul_right _ ?_)
        have hplen : ((List.finRange D.M).flatMap fun P => (List.finRange D.M).map fun Q => (P, Q)).length = D.M * D.M := by
          simp [List.length_flatMap, List.sum_replicate]
        rw [hplen]; exact Nat.mul_le_mul hDM hDM
    have htail_eq : (match flagKExtractPure n Γ with
        | none => pure none
        | some D => do
          let _ ← ((List.finRange D.M).flatMap fun P => (List.finRange D.M).map fun Q => (P, Q)).mapM fun (p : Fin D.M × Fin D.M) =>
            Omega2fSLP.flagKCommonNbrP ((D.B_PG p.1).map Fin.val) ((D.B_PGstar p.2).map Fin.val) D.cMin
          pure (some D)).cost O ≤ (n * n) * ((n * (n + 1) + 1) * (K₀ * 3 ^ K₀)) := htail
    split_ifs
    · rw [Prog.cost_bind, Prog.cost_bind]
      have h1 := (hKA ⟨NK, G1.adj⟩).trans (Nat.mul_le_mul_left KA (Nat.pow_le_pow_left (show NK + 2 ≤ 2 * n + 2 by omega) KA))
      have h2 := (hKA ⟨NK, G2.adj⟩).trans (Nat.mul_le_mul_left KA (Nat.pow_le_pow_left (show NK + 2 ≤ 2 * n + 2 by omega) KA))
      exact (Nat.add_le_add hstep1 (Nat.add_le_add h1 (Nat.add_le_add h2 htail_eq))).trans (by dsimp only [B]; omega)
    · exact (Nat.add_le_add hstep1 htail_eq).trans (by dsimp only [B]; omega)

/-- **Polynomial oracle cost bound for `tryG3GraphP`**. -/
theorem tryG3GraphP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a Γ, (tryG3GraphP f a Γ).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kred, hKred⟩ := flagKReduceP_cost hO
  obtain ⟨Kres, hKres⟩ := subsetFamilyResolventP_cost hO hA
  obtain ⟨Kt2, hKt2⟩ := tupleOrbFastP_size_and_cost hO hA 2
  obtain ⟨Kgc, hKgc⟩ := graphComponentsP_cost hO
  have hdeg_le : ∀ f a, f.natDegree ≤ inSize f a := natDegree_le_inSize'
  let P_res : ℕ → ℕ := fun X => Kres * (X + X + 2 * X + 2) ^ Kres
  let P_try : ℕ → ℕ := fun X =>
    Kred * (X + 2) ^ Kred + P_res X +
    K₀ * (P_res X + 2) ^ K₀ +
    Kt2 * ((2 * X) ^ 2 + P_res X + 2) ^ Kt2 +
    (Kt2 * ((2 * X) ^ 2 + P_res X + 2) ^ Kt2) * (Kgc * (X + 2) ^ Kgc)
  have hP_res : PolyB P_res :=
    polyB_mul (polyB_const Kres) (polyB_pow
      (polyB_add (polyB_add (polyB_add polyB_id polyB_id) (polyB_mul (polyB_const 2) polyB_id)) (polyB_const 2)) Kres)
  have hP_t2 : PolyB (fun X => Kt2 * ((2 * X) ^ 2 + P_res X + 2) ^ Kt2) :=
    polyB_mul (polyB_const Kt2) (polyB_pow
      (polyB_add (polyB_add (polyB_pow (polyB_mul (polyB_const 2) polyB_id) 2) hP_res) (polyB_const 2)) Kt2)
  have hP_try : PolyB P_try :=
    polyB_add
      (polyB_add
        (polyB_add
          (polyB_add
            (polyB_mul (polyB_const Kred) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kred))
            hP_res)
          (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hP_res (polyB_const 2)) K₀)))
        hP_t2)
      (polyB_mul hP_t2 (polyB_mul (polyB_const Kgc) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kgc)))
  obtain ⟨K, hK⟩ := hP_try
  refine ⟨K, fun f a Γ => (?_ : (tryG3GraphP f a Γ).cost O ≤ P_try (inSize f a)).trans (hK (inSize f a))⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := hdeg_le f a
  unfold tryG3GraphP
  rw [Prog.cost_bind]
  have hc1 : (flagKReduceP f.natDegree Γ).cost O ≤ Kred * (X + 2) ^ Kred :=
    (hKred f.natDegree Γ).trans (Nat.mul_le_mul_left Kred (Nat.pow_le_pow_left (by omega) Kred))
  cases hD : (flagKReduceP f.natDegree Γ).run O with
  | none => simp only [Prog.cost_pure', add_zero]; exact hc1.trans (by dsimp only [P_try]; omega)
  | some D =>
    have hDM : D.M ≤ f.natDegree := by
      have hD' : flagKExtractPure f.natDegree Γ = some D := by
        unfold flagKReduceP at hD; simp only [Prog.run_bind] at hD
        cases hef : extractFibersPure f.natDegree Γ with
        | none => rw [hef] at hD; simp at hD
        | some fib =>
          rcases fib with ⟨NK, F1, F2, G1, G2⟩
          rw [hef] at hD; dsimp only at hD
          split_ifs at hD
          · simp only [Prog.run_bind] at hD
            cases hx : flagKExtractPure f.natDegree Γ with
            | none => rw [hx] at hD; simp at hD
            | some D' =>
              rw [hx] at hD; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hD
              exact hD ▸ rfl
          · cases hx : flagKExtractPure f.natDegree Γ with
            | none => rw [hx] at hD; simp at hD
            | some D' =>
              rw [hx] at hD; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hD
              exact hD ▸ rfl
      exact (flagKExtractPure_bounds hD').1
    dsimp only
    split
    · simp only [Prog.cost_pure', add_zero]; exact hc1.trans (by dsimp only [P_try]; omega)
    · split_ifs
      · simp only [Prog.cost_pure', add_zero]; exact hc1.trans (by dsimp only [P_try]; omega)
      · split
        · split_ifs
          · simp only [Prog.cost_pure', add_zero]; exact hc1.trans (by dsimp only [P_try]; omega)
          · rw [Prog.cost_bind]
            have hc2 : (subsetFamilyResolventP f a (2 * D.M) D.B_all).cost O ≤ P_res X :=
              (hKres f a (2 * D.M) D.B_all).2.trans
                (Nat.mul_le_mul_left Kres (Nat.pow_le_pow_left (by omega) Kres))
            cases hres : (subsetFamilyResolventP f a (2 * D.M) D.B_all).run O with
            | none => simp only [Prog.cost_pure', add_zero]; exact (Nat.add_le_add hc1 hc2).trans (by dsimp only [P_try]; omega)
            | some Hb =>
              rcases Hb with ⟨H2M, b2M⟩
              have hsz : inSize H2M b2M ≤ P_res X := by
                have h1 := (hKres f a (2 * D.M) D.B_all).1 H2M b2M hres
                have h2 : inSize H2M b2M ≤ polySize H2M + approxListSize b2M := le_rfl
                exact h2.trans (h1.trans (Nat.mul_le_mul_left Kres (Nat.pow_le_pow_left (by omega) Kres)))
              dsimp only
              split_ifs with hdeg2
              · rw [Prog.cost_bind]
                have hc3 : (Core.factorQP H2M).cost O ≤ K₀ * (P_res X + 2) ^ K₀ := by
                  have h1 := hK₀ (.factorQ H2M)
                  have h2 : (Query.factorQ H2M).size ≤ P_res X :=
                    (Nat.le_add_right (polySize H2M) (approxListSize b2M)).trans hsz
                  exact h1.trans (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (by omega) K₀))
                split_ifs
                · simp only [Prog.cost_pure', add_zero]
                  exact (Nat.add_le_add hc1 (Nat.add_le_add hc2 hc3)).trans (by dsimp only [P_try]; omega)
                · rw [Prog.cost_bind]
                  have hHdeg : H2M.natDegree ≤ 2 * X := by omega
                  have hc4 : (tupleOrbFastP H2M b2M 2).cost O ≤ Kt2 * ((2 * X) ^ 2 + P_res X + 2) ^ Kt2 :=
                    (hKt2 H2M b2M).2.trans (Nat.mul_le_mul_left Kt2 (Nat.pow_le_pow_left
                      (by have := Nat.pow_le_pow_left hHdeg 2; omega) Kt2))
                  have hsz4 : (((tupleOrbFastP H2M b2M 2).run O).map List.length).sum ≤
                      Kt2 * ((2 * X) ^ 2 + P_res X + 2) ^ Kt2 :=
                    (hKt2 H2M b2M).1.trans (Nat.mul_le_mul_left Kt2 (Nat.pow_le_pow_left
                      (by have := Nat.pow_le_pow_left hHdeg 2; omega) Kt2))
                  rw [Prog.cost_bind]
                  have htail_cost : ∀ (c : Bool) (x y : Option (G3Model f.natDegree)),
                      (if c = true then (pure x : GProg _) else pure y).cost O = 0 := fun c x y => by
                    split_ifs <;> exact Prog.cost_pure' _ _
                  rw [htail_cost, add_zero]
                  have hmap_cost : ∀ (ls : List (List (Fin 2 ↪ Fin H2M.natDegree))),
                      (ls.mapM fun (B : List (Fin 2 ↪ Fin H2M.natDegree)) => do
                        let G_O : GraphData := ⟨D.M, fun u v =>
                          B.any fun t => ((t 0).1 == u.1 && (t 1).1 == v.1) || ((t 0).1 == v.1 && (t 1).1 == u.1)⟩
                        let cs ← graphComponentsP G_O
                        pure (cs.length == 1)).cost O ≤ ls.length * (Kgc * (X + 2) ^ Kgc) := by
                    intro ls; induction ls with
                    | nil => simp
                    | cons B rest ih =>
                      simp only [List.mapM_cons, Prog.cost_bind, Prog.cost_pure', add_zero, List.length_cons]
                      have h1 := (hKgc ⟨D.M, fun u v =>
                        B.any fun t => ((t 0).1 == u.1 && (t 1).1 == v.1) || ((t 0).1 == v.1 && (t 1).1 == u.1)⟩).trans
                        (Nat.mul_le_mul_left Kgc (Nat.pow_le_pow_left (show D.M + 2 ≤ X + 2 by omega) Kgc))
                      calc _ ≤ Kgc * (X + 2) ^ Kgc + rest.length * (Kgc * (X + 2) ^ Kgc) := Nat.add_le_add h1 ih
                        _ = (rest.length + 1) * (Kgc * (X + 2) ^ Kgc) := by ring
                  have hpg_len : (((tupleOrbFastP H2M b2M 2).run O).filter fun B =>
                      B.any fun t => (t 0).1 < D.M && (t 1).1 < D.M).length ≤
                      Kt2 * ((2 * X) ^ 2 + P_res X + 2) ^ Kt2 := by
                    have hne : ∀ (l : List (List (Fin 2 ↪ Fin H2M.natDegree))),
                        (l.filter fun B => B.any fun t => (t 0).1 < D.M && (t 1).1 < D.M).length ≤
                          (l.map List.length).sum := by
                      intro l; induction l with
                      | nil => simp
                      | cons B rest ih =>
                        simp only [List.filter_cons, List.map_cons, List.sum_cons]
                        split_ifs with h
                        · have hpos : 0 < B.length := List.length_pos_of_ne_nil (by
                            intro hnil; rw [hnil] at h; simp at h)
                          simp only [List.length_cons]; omega
                        · omega
                    exact (hne _).trans hsz4
                  have hc5 := (hmap_cost _).trans (Nat.mul_le_mul_right _ hpg_len)
                  calc _ ≤ Kred * (X + 2) ^ Kred + (P_res X + (K₀ * (P_res X + 2) ^ K₀ +
                        (Kt2 * ((2 * X) ^ 2 + P_res X + 2) ^ Kt2 +
                          Kt2 * ((2 * X) ^ 2 + P_res X + 2) ^ Kt2 * (Kgc * (X + 2) ^ Kgc)))) :=
                        Nat.add_le_add hc1 (Nat.add_le_add hc2 (Nat.add_le_add hc3 (Nat.add_le_add hc4 hc5)))
                    _ = P_try X := by dsimp only [P_try]; ring
              · simp only [Prog.cost_pure', add_zero]
                exact (Nat.add_le_add hc1 hc2).trans (by dsimp only [P_try]; omega)
        · simp only [Prog.cost_pure', add_zero]; exact hc1.trans (by dsimp only [P_try]; omega)

/-- **Polynomial oracle cost bound for `g3RecogP`**. -/
theorem g3RecogP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (g3RecogP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfe, hKfe⟩ := frontEndP_cost hO hA
  obtain ⟨Korb, hKorb⟩ := symOrbitalGraphsP_cost hO hA
  obtain ⟨Ksz, hKsz⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨Ktry, hKtry⟩ := tryG3GraphP_cost hO hA
  have hdeg_le : ∀ f a, f.natDegree ≤ inSize f a := natDegree_le_inSize'
  let B : ℕ → ℕ := fun X =>
    Kfe * (X + 2) ^ Kfe +
    Korb * (X ^ 2 + X + 2) ^ Korb +
    (Ksz * (X ^ 2 + X + 2) ^ Ksz) * (Ktry * (X + 2) ^ Ktry)
  have hB : PolyB B :=
    polyB_add
      (polyB_add
        (polyB_mul (polyB_const Kfe) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kfe))
        (polyB_mul (polyB_const Korb) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Korb)))
      (polyB_mul
        (polyB_mul (polyB_const Ksz) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Ksz))
        (polyB_mul (polyB_const Ktry) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ktry)))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a => (?_ : (g3RecogP f a).cost O ≤ B (inSize f a)).trans (hK (inSize f a))⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := hdeg_le f a
  unfold g3RecogP
  rw [Prog.cost_bind]
  have hc_fe : (frontEndP f a).cost O ≤ Kfe * (X + 2) ^ Kfe := hKfe f a
  cases hfe : (frontEndP f a).run O with
  | some gens => simp only [Prog.cost_pure', add_zero]; exact hc_fe.trans (by dsimp only [B]; omega)
  | none =>
    dsimp only; rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
    have hc_orb : (symOrbitalGraphsP f a).cost O ≤ Korb * (X ^ 2 + X + 2) ^ Korb :=
      (hKorb f a).trans (Nat.mul_le_mul_left Korb (Nat.pow_le_pow_left
        (by have := Nat.pow_le_pow_left hdeg 2; omega) Korb))
    have hloop_cost : ∀ gs : List GraphData, (g3RecogP.loop f a gs).cost O ≤ gs.length * (Ktry * (X + 2) ^ Ktry) := by
      intro gs; induction gs with
      | nil => simp [g3RecogP.loop]
      | cons Γ rest ih =>
        simp only [g3RecogP.loop, Prog.cost_bind, List.length_cons]
        cases h1 : (tryG3GraphP f a Γ).run O with
        | some m =>
          simp only [Prog.cost_pure', add_zero]
          calc (tryG3GraphP f a Γ).cost O ≤ Ktry * (X + 2) ^ Ktry := hKtry f a Γ
            _ ≤ (rest.length + 1) * (Ktry * (X + 2) ^ Ktry) := Nat.le_mul_of_pos_left _ (by omega)
        | none =>
          calc (tryG3GraphP f a Γ).cost O + (g3RecogP.loop f a rest).cost O
              ≤ Ktry * (X + 2) ^ Ktry + rest.length * (Ktry * (X + 2) ^ Ktry) := Nat.add_le_add (hKtry f a Γ) ih
            _ = (rest.length + 1) * (Ktry * (X + 2) ^ Ktry) := by ring
    have hgs_len : ((symOrbitalGraphsP f a).run O).length ≤ Ksz * (X ^ 2 + X + 2) ^ Ksz := by
      simp only [symOrbitalGraphsP, Prog.run_bind, Prog.run_pure', List.length_map]
      exact (length_filterMap_head_le_sum _).trans ((hKsz f a).trans (Nat.mul_le_mul_left Ksz
        (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hdeg 2; omega) Ksz)))
    have hc_loop := (hloop_cost _).trans (Nat.mul_le_mul_right _ hgs_len)
    exact (Nat.add_le_add hc_fe (Nat.add_le_add hc_orb hc_loop)).trans (by dsimp only [B]; omega)

end RecogCost

end GaloisGroups.E2E.Primitive
