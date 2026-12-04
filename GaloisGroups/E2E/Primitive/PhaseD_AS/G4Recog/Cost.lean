import Mathlib
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Prog

/-!
# Unconditional Polynomial Cost & Output-Size Bounds for Family `G4`
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Cost`)

Proves unconditional polynomial cost bounds under `Level0Spec O` and `AnsSizeBound O`:
- `verifySingSpaceP_cost_and_size`
- `trySingCandP_cost_and_size`
- `g4RecogCandsP_cost` & `g4RecogCandsP_size`
- `g4RecogP_cost` & `g4RecogP_size`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

private theorem filter_nonempty_length_le_sum_g4 {α : Type*} (L : List (List α)) :
    (L.filter fun B => !B.isEmpty).length ≤ (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases B with
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, zero_add]
      exact ih
    | cons _ _ =>
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.length_cons]
      omega

private theorem option_ite_list_len_le {α β : Type*} (o : Option α) (p : α → Bool) (f : α → β) :
    (match o with | none => ([] : List β) | some a => if p a then [f a] else []).length ≤ 1 := by
  cases o with
  | none => simp
  | some a => dsimp only; split_ifs <;> simp

private theorem buildProjPolarData?_length_le (n M : ℕ) (perpS : Fin M → Fin M → Bool) :
    (buildProjPolarData? n M perpS).length ≤ 4 := by
  unfold buildProjPolarData?
  split_ifs
  · simp
  · dsimp only
    have h1 : ∀ (c1 c2 c3 : List (ProjPolarData M)), c1.length ≤ 1 → c2.length ≤ 1 → c3.length ≤ 2 →
        (c1 ++ c2 ++ c3).length ≤ 4 := fun c1 c2 c3 h1 h2 h3 => by
      simp only [List.length_append]; omega
    apply h1
    · cases buildSympSpaceData? perpS (buildLineRelM perpS) with
      | none => simp
      | some S =>
        dsimp only; split_ifs
        · cases PhaseC_HA.factorPrimePow? S.q with
          | none => simp
          | some pe => dsimp only; split_ifs <;> simp
        · simp
    · cases PhaseC_HA.factorPrimePow? (((List.finRange M).filter (buildLineRelM perpS ⟨0, by omega⟩ ⟨1, by omega⟩)).length - 1) with
      | none => simp
      | some pe =>
        cases findDimFromPG? (((List.finRange M).filter (buildLineRelM perpS ⟨0, by omega⟩ ⟨1, by omega⟩)).length - 1) M with
        | none => simp
        | some d =>
          dsimp only; split_ifs
          · simp
          · cases coordinatizePG? (((List.finRange M).filter (buildLineRelM perpS ⟨0, by omega⟩ ⟨1, by omega⟩)).length - 1) d (buildLineRelM perpS) with
            | none => simp
            | some oc =>
              dsimp only
              cases solveAltForm? oc.1 oc.2 perpS with
              | none => simp
              | some a => dsimp only; split_ifs <;> simp
    · cases buildAmbientPG_OU? M perpS with
      | none => simp
      | some pg =>
        rcases pg with ⟨N_pg, allPerps, linePG⟩
        dsimp only; split_ifs with hMle
        · cases PhaseC_HA.factorPrimePow? (((List.finRange N_pg).filter (linePG ⟨0, by omega⟩ ⟨1, by omega⟩)).length - 1) with
          | none => simp
          | some pe =>
            cases findDimFromPG? (((List.finRange N_pg).filter (linePG ⟨0, by omega⟩ ⟨1, by omega⟩)).length - 1) N_pg with
            | none => simp
            | some d =>
              rcases pe with ⟨p, e⟩
              dsimp only
              split
              · simp
              · rename_i ops coord
                rw [List.length_append]
                change _ ≤ 1 + 1
                refine Nat.add_le_add ?_ ?_
                · split
                  · simp
                  · split_ifs <;> simp
                · split_ifs
                  · split
                    · simp
                    · split_ifs <;> simp
                  · simp
                  · simp
        · simp

private theorem length_eraseDups_emb2_le {n : ℕ} (O_raw : List (Fin 2 ↪ Fin n)) :
    O_raw.eraseDups.length ≤ n ^ 2 := by
  have hnd : O_raw.eraseDups.Nodup := nodup_eraseDups_g5 O_raw
  have h1 : O_raw.eraseDups.length ≤ Fintype.card (Fin 2 ↪ Fin n) := by
    rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
  have h2 : Fintype.card (Fin 2 ↪ Fin n) ≤ Fintype.card (Fin 2 → Fin n) :=
    Fintype.card_le_of_injective (fun ω : Fin 2 ↪ Fin n => (ω : Fin 2 → Fin n))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
  exact h1.trans h2

private theorem length_nKBlockCands_le {n : ℕ}
    (o0 : List (List (Fin 0 ↪ Fin n))) (o1 : List (List (Fin 1 ↪ Fin n)))
    (o2 : List (List (Fin 2 ↪ Fin n))) (o3 : List (List (Fin 3 ↪ Fin n)))
    (o4 : List (List (Fin 4 ↪ Fin n))) :
    (nKBlockCands o0 o1 o2 o3 o4).length ≤ (o2.map List.length).sum * n ^ 14 := by
  let orbs : (k : ℕ) → List (List (Fin k ↪ Fin n)) := fun k =>
    match k with
    | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | 4 => o4 | _ => []
  have hgen : ∀ (l : List (List (Fin 2 ↪ Fin n))),
      (l.flatMap fun O_raw =>
        let O_orb := O_raw.eraseDups
        match O_orb with
        | [] => []
        | x₀ :: _ =>
          (chooseTuples nKJoinDepth O_orb).filterMap fun ys =>
            nKBlockOfTuple O_orb orbs x₀ ys).length ≤ (l.map List.length).sum * n ^ 14 := by
    intro l
    rw [List.length_flatMap]
    induction l with
    | nil => simp
    | cons O_raw rest ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      apply Nat.add_le_add _ ih
      cases hEq : O_raw.eraseDups with
      | nil => simp
      | cons x₀ xs =>
        have hpos : 1 ≤ O_raw.length := by
          have hmem : x₀ ∈ O_raw := List.mem_eraseDups.1 (hEq ▸ List.mem_cons_self)
          exact List.length_pos_of_mem hmem
        have hlen_orb : (x₀ :: xs).length ≤ n ^ 2 := hEq ▸ length_eraseDups_emb2_le O_raw
        have hfm : ((chooseTuples nKJoinDepth (x₀ :: xs)).filterMap fun ys =>
            nKBlockOfTuple (x₀ :: xs) orbs x₀ ys).length ≤ n ^ 14 := by
          refine (List.length_filterMap_le _ _).trans ?_
          rw [length_chooseTuples, nKJoinDepth]
          exact (Nat.pow_le_pow_left hlen_orb 7).trans (by rw [← pow_mul])
        calc _ ≤ 1 * n ^ 14 := by simpa [hEq] using hfm
          _ ≤ O_raw.length * n ^ 14 := Nat.mul_le_mul_right _ hpos
  exact hgen o2

private theorem length_flatten_le_of_forall {α : Type*} (L : List (List α)) (B : ℕ)
    (hB : ∀ x ∈ L, x.length ≤ B) : L.flatten.length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [add_comm (xs.length * B) B]
    exact Nat.add_le_add (hB x List.mem_cons_self)
      (ih fun y hy => hB y (List.mem_cons_of_mem _ hy))

/-- Unconditional polynomial cost and output-size bound for `verifySingSpaceP`. -/
theorem verifySingSpaceP_cost_and_size {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (M : ℕ) (B_pts : Fin M → List (Fin f.natDegree))
      (h_pts : ℤ[X]) (b_pts : List (ℚ × ℚ)),
      (verifySingSpaceP f M B_pts h_pts b_pts).cost O ≤
        K * (f.natDegree + inSize h_pts b_pts + 2) ^ K ∧
      ((verifySingSpaceP f M B_pts h_pts b_pts).run O).length ≤
        K * (f.natDegree + inSize h_pts b_pts + 2) ^ K ∧
      ∀ mdl ∈ (verifySingSpaceP f M B_pts h_pts b_pts).run O,
        mdl.h_pts = h_pts ∧ mdl.b_pts = b_pts := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kgc, hKgc⟩ := graphComponentsP_cost hO
  obtain ⟨K2c, hK2c⟩ := tupleOrbFastP_cost hO hA 2
  obtain ⟨K2s, hK2s⟩ := tupleOrbFastP_size hO hA 2
  let Y2 : ℕ → ℕ := fun X => 36 * X * X + X
  let Btot : ℕ → ℕ := fun X =>
    K₀ * (X + 2) ^ K₀ +
    K2c * (Y2 X + 2) ^ K2c +
    (K2s * (Y2 X + 2) ^ K2s) * (Kgc * (6 * X + 2) ^ Kgc) +
    4 * (K2s * (Y2 X + 2) ^ K2s)
  have hY2 : PolyB Y2 := polyB_add (polyB_mul (polyB_mul (polyB_const 36) polyB_id) polyB_id) polyB_id
  have hBtot : PolyB Btot :=
    polyB_add
      (polyB_add
        (polyB_add
          (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₀))
          (polyB_mul (polyB_const K2c) (polyB_pow (polyB_add hY2 (polyB_const 2)) K2c)))
        (polyB_mul
          (polyB_mul (polyB_const K2s) (polyB_pow (polyB_add hY2 (polyB_const 2)) K2s))
          (polyB_mul (polyB_const Kgc) (polyB_pow (polyB_add (polyB_mul (polyB_const 6) polyB_id) (polyB_const 2)) Kgc))))
      (polyB_mul (polyB_const 4)
        (polyB_mul (polyB_const K2s) (polyB_pow (polyB_add hY2 (polyB_const 2)) K2s)))
  obtain ⟨K, hK⟩ := hBtot
  refine ⟨K, fun f M B_pts h_pts b_pts => ?_⟩
  set X := f.natDegree + inSize h_pts b_pts
  have hpoly_h : polySize h_pts ≤ X :=
    (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  unfold verifySingSpaceP
  dsimp only
  by_cases hguard : (!(decide (4 ≤ M) && decide (M ≤ 6 * f.natDegree) && isIncInjectiveB B_pts)) = true
  · rw [if_pos hguard]
    exact ⟨by simp [Prog.cost_pure'], by simp, by simp⟩
  · rw [if_neg hguard]
    have hM6n : M ≤ 6 * f.natDegree := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hguard
      exact hguard.1.2
    have hM6X : M ≤ 6 * X := hM6n.trans (Nat.mul_le_mul_left 6 (Nat.le_add_right _ _))
    by_cases hdeg : h_pts.natDegree = M
    · rw [dif_pos hdeg]
      have hfac_cost : (Core.factorQP h_pts).cost O ≤ K₀ * (X + 2) ^ K₀ := by
        change O.cost (.factorQ h_pts) + 0 ≤ _
        rw [add_zero]
        exact (hK₀ (.factorQ h_pts)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change polySize h_pts + 2 ≤ X + 2; omega) _))
      rw [Prog.cost_bind, Prog.run_bind]
      by_cases hlen1 : (((Core.factorQP h_pts).run O).length != 1) = true
      · rw [if_pos hlen1]
        exact ⟨by simp only [Prog.cost_pure', add_zero]; exact (hfac_cost.trans (by dsimp [Btot]; omega)).trans (hK X),
          by simp, by simp⟩
      · rw [if_neg hlen1, Prog.cost_bind, Prog.run_bind]
        have hM2_le : h_pts.natDegree ^ 2 ≤ 36 * X * X := by
          rw [hdeg, sq]
          calc M * M ≤ (6 * X) * (6 * X) := Nat.mul_le_mul hM6X hM6X
            _ = 36 * X * X := by ring
        have h2c : (tupleOrbFastP h_pts b_pts 2).cost O ≤ K2c * (Y2 X + 2) ^ K2c := by
          refine (hK2c h_pts b_pts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
          have hin : inSize h_pts b_pts ≤ X := Nat.le_add_left _ _
          dsimp [Y2]; omega
        set orbs2_pts := (((tupleOrbFastP h_pts b_pts 2).run O).filter fun B => !B.isEmpty).map
          (fun B => B.map fun ω =>
            (⟨fun i => ⟨(ω i).1, hdeg ▸ (ω i).2⟩, fun _ _ h =>
              ω.injective (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))⟩ : Fin 2 ↪ Fin M))
        have h2len : orbs2_pts.length ≤ K2s * (Y2 X + 2) ^ K2s := by
          dsimp only [orbs2_pts]; rw [List.length_map]
          refine (filter_nonempty_length_le_sum_g4 _).trans ((hK2s h_pts b_pts).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
          have hin : inSize h_pts b_pts ≤ X := Nat.le_add_left _ _
          dsimp [Y2]; omega
        by_cases hempty : orbs2_pts.isEmpty = true
        · rw [if_pos hempty]
          exact ⟨by simp only [Prog.cost_pure', add_zero]
                    exact ((Nat.add_le_add hfac_cost h2c).trans (by dsimp [Btot]; omega)).trans (hK X),
            by simp, by simp⟩
        · rw [if_neg hempty, Prog.cost_bind, Prog.run_bind]
          let gcFn : List (Fin 2 ↪ Fin M) → GProg (List (List (Fin M))) := fun O₂ =>
            graphComponentsP (pairOrbGraph M O₂)
          have hgc_cost : (List.mapM (m := GProg) gcFn orbs2_pts).cost O ≤
              (K2s * (Y2 X + 2) ^ K2s) * (Kgc * (6 * X + 2) ^ Kgc) := by
            refine (Prog.cost_mapM_le (O := O) (c := Kgc * (6 * X + 2) ^ Kgc)
              gcFn orbs2_pts fun O₂ _ => ?_).trans (Nat.mul_le_mul_right _ h2len)
            exact (hKgc (pairOrbGraph M O₂)).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change M + 2 ≤ 6 * X + 2; omega) _))
          by_cases hall : (!((List.mapM (m := GProg) gcFn orbs2_pts).run O).all
              (fun cs => cs.length == 1)) = true
          · rw [if_pos hall]
            exact ⟨by simp only [Prog.cost_pure', add_zero]
                      exact ((Nat.add_le_add hfac_cost (Nat.add_le_add h2c hgc_cost)).trans
                        (by dsimp [Btot]; omega)).trans (hK X),
              by simp, by simp⟩
          · rw [if_neg hall]
            refine ⟨?_, ?_, ?_⟩
            · simp only [Prog.cost_pure', add_zero]
              exact ((Nat.add_le_add hfac_cost (Nat.add_le_add h2c hgc_cost)).trans
                (by dsimp [Btot]; omega)).trans (hK X)
            · simp only [Prog.run_pure', List.length_flatMap]
              let inc : Fin f.natDegree → List (Fin M) := fun r =>
                (List.finRange M).filter fun y => decide (r ∈ B_pts y)
              have hsum := List.sum_le_length_nsmul
                (orbs2_pts.map fun O₂ =>
                  let perpS : Fin M → Fin M → Bool := fun x y => (x == y) || (pairOrbGraph M O₂).adj x y
                  ((buildProjPolarData? f.natDegree M perpS).filterMap fun D =>
                    if verifyProjPolarB f.natDegree M perpS D then
                      some (⟨M, perpS, D, h_pts, b_pts, B_pts, inc⟩ : G4Model f.natDegree)
                    else none).length) 4 (fun k hk => by
                  obtain ⟨O₂, _, rfl⟩ := List.mem_map.1 hk
                  exact (List.length_filterMap_le _ _).trans (buildProjPolarData?_length_le _ _ _))
              rw [List.length_map, smul_eq_mul, mul_comm] at hsum
              exact ((hsum.trans (Nat.mul_le_mul_left 4 h2len)).trans (by dsimp [Btot]; omega)).trans (hK X)
            · intro mdl hmdl
              simp only [Prog.run_pure', List.mem_flatMap, List.mem_filterMap] at hmdl
              obtain ⟨_, _, _, _, hsome⟩ := hmdl
              split_ifs at hsome
              cases hsome; exact ⟨rfl, rfl⟩
    · rw [dif_neg hdeg]
      exact ⟨by simp [Prog.cost_pure'], by simp, by simp⟩

/-- Unconditional polynomial cost, output-length, and model-resolvent-size bound for `trySingCandP`. -/
theorem trySingCandP_cost_and_size {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B_pts : Fin M → List (Fin f.natDegree)),
      (trySingCandP f a M B_pts).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ((trySingCandP f a M B_pts).run O).length ≤ K * (inSize f a + 2) ^ K ∧
      ∀ mdl ∈ (trySingCandP f a M B_pts).run O,
        inSize mdl.h_pts mdl.b_pts ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kres, hKres⟩ := subsetFamilyResolventP_cost hO hA
  obtain ⟨Kv, hKv⟩ := verifySingSpaceP_cost_and_size hO hA
  let Xres : ℕ → ℕ := fun X => Kres * (8 * X + 2) ^ Kres
  let Btot : ℕ → ℕ := fun X =>
    Xres X + Kv * (X + Xres X + 2) ^ Kv
  have hXres : PolyB Xres :=
    polyB_mul (polyB_const Kres) (polyB_pow (polyB_add (polyB_mul (polyB_const 8) polyB_id) (polyB_const 2)) Kres)
  have hBtot : PolyB Btot :=
    polyB_add hXres (polyB_mul (polyB_const Kv) (polyB_pow (polyB_add (polyB_add polyB_id hXres) (polyB_const 2)) Kv))
  obtain ⟨K, hK⟩ := hBtot
  refine ⟨K, fun f a M B_pts => ?_⟩
  set X := inSize f a
  have hnX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (Nat.le_add_right _ _)
  unfold trySingCandP
  by_cases hguard : (!(decide (4 ≤ M) && decide (M ≤ 6 * f.natDegree) && isIncInjectiveB B_pts)) = true
  · rw [if_pos hguard]
    exact ⟨by simp [Prog.cost_pure'], by simp, by simp⟩
  · rw [if_neg hguard, Prog.cost_bind, Prog.run_bind]
    have hM6n : M ≤ 6 * f.natDegree := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hguard
      exact hguard.1.2
    have hres_bnd := hKres f a M B_pts
    have harg : f.natDegree + inSize f a + M ≤ 8 * X := by omega
    have hres_cost : (subsetFamilyResolventP f a M B_pts).cost O ≤ Xres X :=
      hres_bnd.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    cases hres : (subsetFamilyResolventP f a M B_pts).run O with
    | none =>
      exact ⟨by simp only [Prog.cost_pure', add_zero]; exact (hres_cost.trans (by dsimp [Btot]; omega)).trans (hK X),
        by simp, by simp⟩
    | some hb =>
      rcases hb with ⟨h_pts, b_pts⟩
      have hsize_hb : inSize h_pts b_pts ≤ Xres X := by
        unfold inSize
        exact (hres_bnd.1 h_pts b_pts hres).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hv := hKv f M B_pts h_pts b_pts
      have hv_arg : f.natDegree + inSize h_pts b_pts + 2 ≤ X + Xres X + 2 := by omega
      have hv_bnd : Kv * (f.natDegree + inSize h_pts b_pts + 2) ^ Kv ≤ Kv * (X + Xres X + 2) ^ Kv :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv_arg _)
      refine ⟨((Nat.add_le_add hres_cost (hv.1.trans hv_bnd)).trans (by dsimp [Btot]; omega)).trans (hK X),
        ((hv.2.1.trans hv_bnd).trans (by dsimp [Btot]; omega)).trans (hK X), fun mdl hmdl => ?_⟩
      obtain ⟨hh, hb'⟩ := hv.2.2 mdl hmdl
      rw [hh, hb']
      exact (hsize_hb.trans (by dsimp [Btot]; omega)).trans (hK X)

/-- Unconditional polynomial cost, output-length, and model-resolvent-size bound for `g4RecogCandsP`. -/
theorem g4RecogCandsP_cost_and_size {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (g4RecogCandsP f a).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ((g4RecogCandsP f a).run O).length ≤ K * (inSize f a + 2) ^ K ∧
      ∀ mdl ∈ (g4RecogCandsP f a).run O,
        inSize mdl.h_pts mdl.b_pts ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := Core.landauLab_cost hO hA
  obtain ⟨Kv, hKv⟩ := verifySingSpaceP_cost_and_size hO hA
  obtain ⟨Kt, hKt⟩ := trySingCandP_cost_and_size hO hA
  obtain ⟨K0c, hK0c⟩ := tupleOrbFastP_cost hO hA 0
  obtain ⟨K1c, hK1c⟩ := tupleOrbFastP_cost hO hA 1
  obtain ⟨K2c, hK2c⟩ := tupleOrbFastP_cost hO hA 2
  obtain ⟨K3c, hK3c⟩ := tupleOrbFastP_cost hO hA 3
  obtain ⟨K4c, hK4c⟩ := tupleOrbFastP_cost hO hA 4
  obtain ⟨K2s, hK2s⟩ := tupleOrbFastP_size hO hA 2
  let S2 : ℕ → ℕ := fun X => K2s * (X ^ 2 + X + 2) ^ K2s
  let Btot : ℕ → ℕ := fun X =>
    Kl * ((6 * X) ^ 16 + X + 2) ^ Kl +
    Kv * (2 * X + 2) ^ Kv +
    K0c * (1 + X + 2) ^ K0c +
    K1c * (X + X + 2) ^ K1c +
    K2c * (X ^ 2 + X + 2) ^ K2c +
    K3c * (X ^ 3 + X + 2) ^ K3c +
    K4c * (X ^ 4 + X + 2) ^ K4c +
    (S2 X + S2 X * X ^ 14 + 1) * (Kt * (X + 2) ^ Kt) + X
  have hS2 : PolyB S2 :=
    polyB_mul (polyB_const K2s) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) K2s)
  have hBtot : PolyB Btot :=
    polyB_add
      (polyB_add
        (polyB_add
          (polyB_add
            (polyB_add
              (polyB_add
                (polyB_add
                  (polyB_add
                    (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add (polyB_add (polyB_pow (polyB_mul (polyB_const 6) polyB_id) 16) polyB_id) (polyB_const 2)) Kl))
                    (polyB_mul (polyB_const Kv) (polyB_pow (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 2)) Kv)))
                  (polyB_mul (polyB_const K0c) (polyB_pow (polyB_add (polyB_add (polyB_const 1) polyB_id) (polyB_const 2)) K0c)))
                (polyB_mul (polyB_const K1c) (polyB_pow (polyB_add (polyB_add polyB_id polyB_id) (polyB_const 2)) K1c)))
              (polyB_mul (polyB_const K2c) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) K2c)))
            (polyB_mul (polyB_const K3c) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 3) polyB_id) (polyB_const 2)) K3c)))
          (polyB_mul (polyB_const K4c) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 4) polyB_id) (polyB_const 2)) K4c)))
        (polyB_mul (polyB_add (polyB_add hS2 (polyB_mul hS2 (polyB_pow polyB_id 14))) (polyB_const 1))
          (polyB_mul (polyB_const Kt) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kt))))
      polyB_id
  obtain ⟨K, hK⟩ := hBtot
  refine ⟨K, fun f a => ?_⟩
  set X := inSize f a
  have hnX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (Nat.le_add_right _ _)
  unfold g4RecogCandsP
  dsimp only
  by_cases hn4 : f.natDegree < 4
  · rw [if_pos hn4]
    exact ⟨by simp [Prog.cost_pure'], by simp, by simp⟩
  · rw [if_neg hn4, Prog.cost_bind, Prog.run_bind]
    have hlc : (Core.landauLabP f a (g4Cutoff f.natDegree)).cost O ≤
        Kl * ((6 * X) ^ 16 + X + 2) ^ Kl :=
      (hKl f a (g4Cutoff f.natDegree)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by unfold g4Cutoff; have := Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 hnX) 16; omega) _))
    cases hl : (Core.landauLabP f a (g4Cutoff f.natDegree)).run O with
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte, Prog.cost_pure', Prog.run_pure', add_zero]
      exact ⟨(hlc.trans (by dsimp [Btot]; omega)).trans (hK X), by simp, by simp⟩
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Prog.cost_bind, Prog.cost_pure', Prog.run_bind, Prog.run_pure', Prog.run_mapM, add_zero]
      have hvc := hKv f f.natDegree (fun i => [i]) f a
      have hv_bnd : Kv * (f.natDegree + inSize f a + 2) ^ Kv ≤ Kv * (2 * X + 2) ^ Kv :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have h0c : (tupleOrbFastP f a 0).cost O ≤ K0c * (1 + X + 2) ^ K0c :=
        (hK0c f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp; omega) _))
      have h1c : (tupleOrbFastP f a 1).cost O ≤ K1c * (X + X + 2) ^ K1c :=
        (hK1c f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp; omega) _))
      have h2c : (tupleOrbFastP f a 2).cost O ≤ K2c * (X ^ 2 + X + 2) ^ K2c :=
        (hK2c f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := Nat.pow_le_pow_left hnX 2; omega) _))
      have h3c : (tupleOrbFastP f a 3).cost O ≤ K3c * (X ^ 3 + X + 2) ^ K3c :=
        (hK3c f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := Nat.pow_le_pow_left hnX 3; omega) _))
      have h4c : (tupleOrbFastP f a 4).cost O ≤ K4c * (X ^ 4 + X + 2) ^ K4c :=
        (hK4c f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := Nat.pow_le_pow_left hnX 4; omega) _))
      have h2sum : (((tupleOrbFastP f a 2).run O).map List.length).sum ≤ S2 X :=
        (hK2s f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := Nat.pow_le_pow_left hnX 2; omega) _))
      set tsCands := (((tupleOrbFastP f a 2).run O).filter fun B => !B.isEmpty).map fun O₂ =>
        (⟨(polarGrassDescent (pairOrbGraph f.natDegree O₂).adj).1,
          (polarGrassDescent (pairOrbGraph f.natDegree O₂).adj).2.2⟩ : Σ M : ℕ, Fin M → List (Fin f.natDegree))
      set nkCands := nKBlockCands ((tupleOrbFastP f a 0).run O) ((tupleOrbFastP f a 1).run O)
        ((tupleOrbFastP f a 2).run O) ((tupleOrbFastP f a 3).run O) ((tupleOrbFastP f a 4).run O)
      have hts_len : tsCands.length ≤ S2 X := by
        dsimp only [tsCands]; rw [List.length_map]
        exact (filter_nonempty_length_le_sum_g4 _).trans h2sum
      have hnk_len : nkCands.length ≤ S2 X * X ^ 14 :=
        (length_nKBlockCands_le _ _ _ _ _).trans (Nat.mul_le_mul h2sum (Nat.pow_le_pow_left hnX 14))
      have hts_cost : (tsCands.mapM fun c => trySingCandP f a c.1 c.2).cost O ≤
          S2 X * (Kt * (X + 2) ^ Kt) :=
        (Prog.cost_mapM_le (O := O) (c := Kt * (X + 2) ^ Kt) _ tsCands
          (fun c _ => (hKt f a c.1 c.2).1)).trans (Nat.mul_le_mul_right _ hts_len)
      have hnk_cost : (nkCands.mapM fun c => trySingCandP f a c.1 c.2).cost O ≤
          (S2 X * X ^ 14) * (Kt * (X + 2) ^ Kt) :=
        (Prog.cost_mapM_le (O := O) (c := Kt * (X + 2) ^ Kt) _ nkCands
          (fun c _ => (hKt f a c.1 c.2).1)).trans (Nat.mul_le_mul_right _ hnk_len)
      have hmul_sum : S2 X * (Kt * (X + 2) ^ Kt) + (S2 X * X ^ 14) * (Kt * (X + 2) ^ Kt) ≤
          (S2 X + S2 X * X ^ 14 + 1) * (Kt * (X + 2) ^ Kt) := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      refine ⟨?_, ?_, ?_⟩
      · have htot : (Core.landauLabP f a (g4Cutoff f.natDegree)).cost O +
            ((verifySingSpaceP f f.natDegree (fun i => [i]) f a).cost O +
              ((tupleOrbFastP f a 0).cost O + ((tupleOrbFastP f a 1).cost O +
                ((tupleOrbFastP f a 2).cost O + ((tupleOrbFastP f a 3).cost O +
                  ((tupleOrbFastP f a 4).cost O +
                    ((tsCands.mapM fun c => trySingCandP f a c.1 c.2).cost O +
                      (nkCands.mapM fun c => trySingCandP f a c.1 c.2).cost O))))))) ≤ Btot X := by
          have h1 := hvc.1.trans hv_bnd
          dsimp only [Btot]; omega
        exact htot.trans (hK X)
      · rw [List.length_append, List.length_append]
        have hts_out : (tsCands.map fun c => (trySingCandP f a c.1 c.2).run O).flatten.length ≤
            S2 X * (Kt * (X + 2) ^ Kt) := by
          refine (length_flatten_le_of_forall _ (Kt * (X + 2) ^ Kt) fun L hL => ?_).trans ?_
          · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hL; exact (hKt f a c.1 c.2).2.1
          · rw [List.length_map]; exact Nat.mul_le_mul_right _ hts_len
        have hnk_out : (nkCands.map fun c => (trySingCandP f a c.1 c.2).run O).flatten.length ≤
            (S2 X * X ^ 14) * (Kt * (X + 2) ^ Kt) := by
          refine (length_flatten_le_of_forall _ (Kt * (X + 2) ^ Kt) fun L hL => ?_).trans ?_
          · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hL; exact (hKt f a c.1 c.2).2.1
          · rw [List.length_map]; exact Nat.mul_le_mul_right _ hnk_len
        have h1 := hvc.2.1.trans hv_bnd
        exact (by dsimp only [Btot]; omega : _ ≤ Btot X).trans (hK X)
      · intro mdl hmdl
        simp only [List.mem_append, List.mem_flatten, List.mem_map] at hmdl
        rcases hmdl with (hS | ⟨_, ⟨c, _, rfl⟩, hM⟩) | ⟨_, ⟨c, _, rfl⟩, hM⟩
        · obtain ⟨hh, hb⟩ := hvc.2.2 mdl hS
          rw [hh, hb]; exact (by dsimp only [Btot]; omega : X ≤ Btot X).trans (hK X)
        · have h1 := (hKt f a c.1 c.2).2.2 mdl hM
          have hle : Kt * (X + 2) ^ Kt ≤ (S2 X + S2 X * X ^ 14 + 1) * (Kt * (X + 2) ^ Kt) :=
            Nat.le_mul_of_pos_left _ (by omega)
          exact (h1.trans (hle.trans (by dsimp only [Btot]; omega))).trans (hK X)
        · have h1 := (hKt f a c.1 c.2).2.2 mdl hM
          have hle : Kt * (X + 2) ^ Kt ≤ (S2 X + S2 X * X ^ 14 + 1) * (Kt * (X + 2) ^ Kt) :=
            Nat.le_mul_of_pos_left _ (by omega)
          exact (h1.trans (hle.trans (by dsimp only [Btot]; omega))).trans (hK X)

/-- Unconditional polynomial cost bound for `g4RecogCandsP`. -/
theorem g4RecogCandsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (g4RecogCandsP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := g4RecogCandsP_cost_and_size hO hA
  exact ⟨K, fun f a => (hK f a).1⟩

/-- Unconditional polynomial cost bound for `g4RecogP`. -/
theorem g4RecogP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (g4RecogP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := g4RecogCandsP_cost hO hA
  refine ⟨K, fun f a => ?_⟩
  unfold g4RecogP
  rw [Prog.cost_bind, Prog.cost_pure', add_zero]
  exact hK f a

/-- Unconditional polynomial model-resolvent-size bound for `g4RecogP`. -/
theorem g4RecogP_size {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (mdl : G4Model f.natDegree),
      (g4RecogP f a).run O = some mdl →
        inSize mdl.h_pts mdl.b_pts ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := g4RecogCandsP_cost_and_size hO hA
  refine ⟨K, fun f a mdl hrun => ?_⟩
  unfold g4RecogP at hrun
  simp only [Prog.run_bind, Prog.run_pure'] at hrun
  exact (hK f a).2.2 mdl (List.mem_of_head? hrun)

end GaloisGroups.E2E.Primitive
