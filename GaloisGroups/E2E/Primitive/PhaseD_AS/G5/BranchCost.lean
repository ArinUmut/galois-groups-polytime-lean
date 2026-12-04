import Mathlib
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs

/-!
# Family `G5` Polynomial Cost Bound (`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.BranchCost`)

Proves the unconditional polynomial cost bound `f2Q_G5BranchP_cost` for `f2Q_G5BranchP`
under `Level0Spec O` and `AnsSizeBound O`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

private theorem filter_nonempty_length_le_sum {α : Type*} (L : List (List α)) :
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
    | cons x xs =>
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.length_cons]
      omega

private theorem findFieldAuts_length_le {M : ℕ} (S : SympSpaceData M) :
    (findFieldAuts S).2.length ≤ S.q := by
  simp only [findFieldAuts]
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- Polynomial cost bound for `tryG5SpaceP` when `M ≤ f.natDegree` and `S.q ≤ M`. -/
theorem tryG5SpaceP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B_dom : Fin M → List (Fin f.natDegree))
      (S : SympSpaceData M), M ≤ f.natDegree → S.q ≤ M →
      (tryG5SpaceP f a M B_dom S).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kres, hKres⟩ := subsetFamilyResolventP_cost hO hA
  obtain ⟨Kgc, hKgc⟩ := graphComponentsP_cost hO
  obtain ⟨K2c, hK2c⟩ := tupleOrbFastP_cost hO hA 2
  obtain ⟨K2s, hK2s⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨K4c, hK4c⟩ := tupleOrbFastP_cost hO hA 4
  let Cstep : ℕ := K₀ * 3 ^ K₀
  let Xres : ℕ → ℕ := fun X => Kres * (3 * X + 2) ^ Kres
  let Y2 : ℕ → ℕ := fun X => X * X + Xres X
  let Y4 : ℕ → ℕ := fun X => X ^ 4 + Xres X
  let Btot : ℕ → ℕ := fun X =>
    Xres X +
    K₀ * (Xres X + 2) ^ K₀ +
    K2c * (Y2 X + 2) ^ K2c +
    (K2s * (Y2 X + 2) ^ K2s) * (Kgc * (X + 2) ^ Kgc) +
    K4c * (Y4 X + 2) ^ K4c +
    ((X * X + X) * (X * X * X + 1) + X ^ 4 + 1) * Cstep
  have hXres : PolyB Xres :=
    polyB_mul (polyB_const Kres) (polyB_pow (polyB_add (polyB_mul (polyB_const 3) polyB_id) (polyB_const 2)) Kres)
  have hY2 : PolyB Y2 := polyB_add (polyB_mul polyB_id polyB_id) hXres
  have hY4 : PolyB Y4 := polyB_add (polyB_pow polyB_id 4) hXres
  have hBtot : PolyB Btot :=
    polyB_add
      (polyB_add
        (polyB_add
          (polyB_add
            (polyB_add hXres
              (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hXres (polyB_const 2)) K₀)))
            (polyB_mul (polyB_const K2c) (polyB_pow (polyB_add hY2 (polyB_const 2)) K2c)))
          (polyB_mul
            (polyB_mul (polyB_const K2s) (polyB_pow (polyB_add hY2 (polyB_const 2)) K2s))
            (polyB_mul (polyB_const Kgc) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kgc))))
        (polyB_mul (polyB_const K4c) (polyB_pow (polyB_add hY4 (polyB_const 2)) K4c)))
      (polyB_mul
        (polyB_add
          (polyB_add
            (polyB_mul (polyB_add (polyB_mul polyB_id polyB_id) polyB_id)
              (polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) (polyB_const 1)))
            (polyB_pow polyB_id 4))
          (polyB_const 1))
        (polyB_const Cstep))
  obtain ⟨K, hK⟩ := hBtot
  refine ⟨K, fun f a M B_dom S hMn hqM => ?_⟩
  set X := inSize f a
  have hnX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (Nat.le_add_right _ _)
  have hMX : M ≤ X := hMn.trans hnX
  have hres_bnd := hKres f a M B_dom
  have hres_arg : f.natDegree + inSize f a + M ≤ 3 * X := by omega
  have hres_cost : (subsetFamilyResolventP f a M B_dom).cost O ≤ Xres X :=
    hres_bnd.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  unfold tryG5SpaceP
  dsimp only
  split_ifs with hnd
  · simp only [Prog.cost_pure']; exact Nat.zero_le _
  · rw [Prog.cost_bind]
    cases hres : (subsetFamilyResolventP f a M B_dom).run O with
    | none =>
      simp only [Prog.cost_pure', add_zero]
      exact le_trans (hres_cost.trans (by dsimp [Btot]; omega)) (hK X)
    | some hb =>
      rcases hb with ⟨h_pts, b_pts⟩
      have hsize_hb : inSize h_pts b_pts ≤ Xres X := by
        unfold inSize
        exact (hres_bnd.1 h_pts b_pts hres).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hpoly_h : polySize h_pts ≤ Xres X :=
        (Nat.le_add_right _ _).trans hsize_hb
      dsimp only
      rw [Prog.cost_bind]
      have hfac_cost : (Core.factorQP h_pts).cost O ≤ K₀ * (Xres X + 2) ^ K₀ := by
        change O.cost (.factorQ h_pts) + 0 ≤ _
        rw [add_zero]
        exact (hK₀ (.factorQ h_pts)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change polySize h_pts + 2 ≤ Xres X + 2; omega) _))
      by_cases hlen : ((Core.factorQP h_pts).run O).length != 1
      · rw [if_pos hlen, Prog.cost_pure', add_zero]
        exact le_trans ((Nat.add_le_add hres_cost hfac_cost).trans (by dsimp [Btot]; omega)) (hK X)
      · rw [if_neg hlen]
        by_cases hdeg : h_pts.natDegree = M
        · rw [dif_pos hdeg, Prog.cost_bind]
          have h2c : (tupleOrbFastP h_pts b_pts 2).cost O ≤ K2c * (Y2 X + 2) ^ K2c := by
            refine (hK2c h_pts b_pts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
            have hM2 : h_pts.natDegree ^ 2 ≤ X * X := by
              rw [hdeg, sq]; exact Nat.mul_le_mul hMX hMX
            dsimp [Y2]; omega
          set orbs2_pts := (((tupleOrbFastP h_pts b_pts 2).run O).filter fun B => !B.isEmpty).map
            (fun B => B.map fun ω =>
              (⟨fun i => ⟨(ω i).1, hdeg ▸ (ω i).2⟩,
                fun _ _ h => ω.injective (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))⟩ : Fin 2 ↪ Fin M))
          have h2len : orbs2_pts.length ≤ K2s * (Y2 X + 2) ^ K2s := by
            dsimp only [orbs2_pts]; rw [List.length_map]
            refine (filter_nonempty_length_le_sum _).trans ((hK2s h_pts b_pts).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
            have hM2 : h_pts.natDegree ^ 2 ≤ X * X := by
              rw [hdeg, sq]; exact Nat.mul_le_mul hMX hMX
            dsimp [Y2]; omega
          by_cases hempty : orbs2_pts.isEmpty = true
          · rw [if_pos hempty, Prog.cost_pure', add_zero]
            exact le_trans ((Nat.add_le_add hres_cost (Nat.add_le_add hfac_cost h2c)).trans (by dsimp [Btot]; omega)) (hK X)
          · rw [if_neg hempty, Prog.cost_bind]
            let gcFn : List (Fin 2 ↪ Fin M) → GProg (List (List (Fin M))) := fun O₂ =>
              graphComponentsP (pairOrbGraph M O₂)
            have hgc_cost : (List.mapM (m := GProg) gcFn orbs2_pts).cost O ≤
                (K2s * (Y2 X + 2) ^ K2s) * (Kgc * (X + 2) ^ Kgc) := by
              refine (Prog.cost_mapM_le (O := O) (c := Kgc * (X + 2) ^ Kgc)
                gcFn orbs2_pts fun O₂ _ => ?_).trans (Nat.mul_le_mul_right _ h2len)
              exact (hKgc (pairOrbGraph M O₂)).trans
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change M + 2 ≤ X + 2; omega) _))
            by_cases hall : (!((List.mapM (m := GProg) gcFn orbs2_pts).run O).all
                (fun cs => cs.length == 1)) = true
            · rw [if_pos hall, Prog.cost_pure', add_zero]
              exact le_trans ((Nat.add_le_add hres_cost (Nat.add_le_add hfac_cost (Nat.add_le_add h2c hgc_cost))).trans
                (by dsimp [Btot]; omega)) (hK X)
            · rw [if_neg hall, Prog.cost_bind]
              have h4c : (tupleOrbFastP h_pts b_pts 4).cost O ≤ K4c * (Y4 X + 2) ^ K4c := by
                refine (hK4c h_pts b_pts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
                have hM4 : h_pts.natDegree ^ 4 ≤ X ^ 4 := by
                  rw [hdeg]; exact Nat.pow_le_pow_left hMX 4
                dsimp [Y4]; omega
              cases hfind4 : (((tupleOrbFastP h_pts b_pts 4).run O).map _).find? _ with
              | none =>
                simp only [Prog.cost_pure', add_zero]
                exact le_trans ((Nat.add_le_add hres_cost (Nat.add_le_add hfac_cost
                  (Nat.add_le_add h2c (Nat.add_le_add hgc_cost h4c)))).trans (by dsimp [Btot]; omega)) (hK X)
              | some O₄ =>
                dsimp only
                rw [Prog.cost_bind]
                let g0 := (findFieldAuts S).1
                let auts := (findFieldAuts S).2
                let wOf : Fin S.q → Fin M := fun c =>
                  findPointOfVec S fun k =>
                    if k.1 = 0 then S.oneQ else if k.1 = 1 then c else S.zeroQ
                let activeAuts := auts.filter fun σ =>
                  O₄.any fun ω => ω 0 == S.p0 && ω 1 == S.q0 && ω 2 == wOf S.oneQ && ω 3 == wOf (σ g0)
                let transvM := (List.finRange M).flatMap fun y =>
                  ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c =>
                    sympTransvOnM S y c
                let frobM := activeAuts.map fun σ => frobOnM S σ
                let gensM := transvM ++ frobM
                have hstep_cost : (stepsP (gensM.length * (f.natDegree ^ 2 * M + 1) + M ^ 4 + 1)).cost O ≤
                    ((X * X + X) * (X * X * X + 1) + X ^ 4 + 1) * Cstep := by
                  refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right Cstep ?_)
                  have htr_len : transvM.length ≤ X * X := by
                    dsimp only [transvM]; rw [List.length_flatMap]
                    have hle : ∀ y ∈ List.finRange M,
                        (((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c =>
                          sympTransvOnM S y c).length ≤ X := fun y _ => by
                      rw [List.length_map]
                      exact (List.length_filter_le _ _).trans (by simp; omega)
                    have hsum := List.sum_le_length_nsmul
                      ((List.finRange M).map fun y =>
                        (((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c =>
                          sympTransvOnM S y c).length) X (fun k hk => by
                            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk; exact hle y hy)
                    rw [List.length_map, List.length_finRange, smul_eq_mul] at hsum
                    exact hsum.trans (Nat.mul_le_mul_right X hMX)
                  have hfr_len : frobM.length ≤ X := by
                    dsimp only [frobM, activeAuts, auts]; rw [List.length_map]
                    exact (List.length_filter_le _ _).trans
                      ((List.length_filterMap_le _ _).trans (by simp; omega))
                  have hgens_len : gensM.length ≤ X * X + X := by
                    dsimp only [gensM]; rw [List.length_append]; exact Nat.add_le_add htr_len hfr_len
                  have hdeg3 : f.natDegree ^ 2 * M ≤ X * X * X := by
                    rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul hnX hnX) hMX
                  have hM4 : M ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hMX 4
                  exact Nat.add_le_add_right
                    (Nat.add_le_add (Nat.mul_le_mul hgens_len (by omega)) hM4) 1
                have htail_zero : ∀ (b : Bool) (r : Option (List (Perm (Fin f.natDegree)))),
                    (if b then (pure none : GProg (Option (List (Perm (Fin f.natDegree)))))
                      else pure r).cost O = 0 := fun b r => by cases b <;> rfl
                rw [htail_zero, add_zero]
                exact le_trans ((Nat.add_le_add hres_cost (Nat.add_le_add hfac_cost
                  (Nat.add_le_add h2c (Nat.add_le_add hgc_cost
                    (Nat.add_le_add h4c hstep_cost))))).trans (by dsimp [Btot]; omega)) (hK X)
        · rw [dif_neg hdeg, Prog.cost_pure', add_zero]
          exact le_trans ((Nat.add_le_add hres_cost hfac_cost).trans (by dsimp [Btot]; omega)) (hK X)

/-- Polynomial cost bound for `tryG5PairP`. -/
theorem tryG5PairP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (O₂ : List (Fin 2 ↪ Fin f.natDegree))
      (O₄ : List (Fin 4 ↪ Fin f.natDegree)),
      (tryG5PairP f a O₂ O₄).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kgc, hKgc⟩ := graphComponentsP_cost hO
  obtain ⟨Ksp, hKsp⟩ := tryG5SpaceP_cost hO hA
  let Cstep : ℕ := K₀ * 3 ^ K₀
  let Btot : ℕ → ℕ := fun X =>
    Kgc * (X * X + 2) ^ Kgc + (X ^ 4 * X + 1) * Cstep + Ksp * (X + 2) ^ Ksp
  have hBtot : PolyB Btot :=
    polyB_add
      (polyB_add
        (polyB_mul (polyB_const Kgc) (polyB_pow (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 2)) Kgc))
        (polyB_mul (polyB_add (polyB_mul (polyB_pow polyB_id 4) polyB_id) (polyB_const 1)) (polyB_const Cstep)))
      (polyB_mul (polyB_const Ksp) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ksp))
  obtain ⟨K, hK⟩ := hBtot
  refine ⟨K, fun f a O₂ O₄ => ?_⟩
  set X := inSize f a
  have hnX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (Nat.le_add_right _ _)
  unfold tryG5PairP
  set E₀ := (O₂.map fun ω => (ω 0, ω 1)).eraseDups
  dsimp only
  split_ifs with hchk
  · simp only [Prog.cost_pure']; exact Nat.zero_le _
  · rw [Prog.cost_bind]
    have hE0_len : E₀.length ≤ X * X := by
      have hnd := nodup_eraseDups_g5 (O₂.map fun ω => (ω 0, ω 1))
      have hcard : E₀.length ≤ Fintype.card (Fin f.natDegree × Fin f.natDegree) := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fin] at hcard
      exact hcard.trans (Nat.mul_le_mul hnX hnX)
    have hgc : (graphComponentsP (edgeParaGraph E₀ O₄)).cost O ≤ Kgc * (X * X + 2) ^ Kgc :=
      (hKgc _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by change E₀.length + 2 ≤ X * X + 2; omega) _))
    set comps := (graphComponentsP (edgeParaGraph E₀ O₄)).run O
    cases hdom : buildDomClasses E₀ comps with
    | none =>
      simp only [Prog.cost_pure', add_zero]
      exact le_trans (hgc.trans (by dsimp [Btot]; omega)) (hK X)
    | some dom =>
      rcases dom with ⟨M, B_dom, rep⟩
      dsimp only
      by_cases hM_ok : (!(decide (4 ≤ M) && decide (M ≤ f.natDegree))) = true
      · rw [if_pos hM_ok, Prog.cost_pure', add_zero]
        exact le_trans (hgc.trans (by dsimp [Btot]; omega)) (hK X)
      · rw [if_neg hM_ok]
        have hMn : M ≤ f.natDegree := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
            not_not] at hM_ok
          exact hM_ok.2
        have hMX : M ≤ X := hMn.trans hnX
        rw [Prog.cost_bind]
        have hst : (stepsP (M ^ 4 * f.natDegree + 1)).cost O ≤ (X ^ 4 * X + 1) * Cstep :=
          (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right Cstep
            (Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_left hMX 4) hnX) 1))
        cases hS : buildSympSpaceData? (buildPerpRel B_dom rep) (buildLineRel (buildPerpRel B_dom rep)) with
        | none =>
          simp only [Prog.cost_pure', add_zero]
          exact le_trans ((Nat.add_le_add hgc hst).trans (by dsimp [Btot]; omega)) (hK X)
        | some S =>
          have hqM : S.q ≤ M := buildSympSpaceData?_q_le hS
          dsimp only
          by_cases hv : (!verifySympSpaceB f.natDegree M (buildPerpRel B_dom rep)
              (buildLineRel (buildPerpRel B_dom rep)) S) = true
          · rw [if_pos hv, Prog.cost_pure', add_zero]
            exact le_trans ((Nat.add_le_add hgc hst).trans (by dsimp [Btot]; omega)) (hK X)
          · rw [if_neg hv]
            have hsp : (tryG5SpaceP f a M B_dom S).cost O ≤ Ksp * (X + 2) ^ Ksp :=
              hKsp f a M B_dom S hMn hqM
            exact le_trans ((Nat.add_le_add hgc (Nat.add_le_add hst hsp)).trans
              (by dsimp [Btot]; omega)) (hK X)

/-- Unconditional polynomial cost bound for `f2Q_G5BranchP`. -/
theorem f2Q_G5BranchP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (f2Q_G5BranchP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := Core.landauLab_cost hO hA
  obtain ⟨K2c, hK2c⟩ := tupleOrbFastP_cost hO hA 2
  obtain ⟨K2s, hK2s⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨K4c, hK4c⟩ := tupleOrbFastP_cost hO hA 4
  obtain ⟨K4s, hK4s⟩ := tupleOrbFastP_size hO hA 4
  obtain ⟨Kp, hKp⟩ := tryG5PairP_cost hO hA
  let Btot : ℕ → ℕ := fun X =>
    Kl * (X ^ 8 + X + 2) ^ Kl +
    K2c * (X ^ 2 + X + 2) ^ K2c +
    K4c * (X ^ 4 + X + 2) ^ K4c +
    (K2s * (X ^ 2 + X + 2) ^ K2s) * (K4s * (X ^ 4 + X + 2) ^ K4s) * (Kp * (X + 2) ^ Kp)
  have hBtot : PolyB Btot :=
    polyB_add
      (polyB_add
        (polyB_add
          (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 8) polyB_id) (polyB_const 2)) Kl))
          (polyB_mul (polyB_const K2c) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) K2c)))
        (polyB_mul (polyB_const K4c) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 4) polyB_id) (polyB_const 2)) K4c)))
      (polyB_mul
        (polyB_mul
          (polyB_mul (polyB_const K2s) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) K2s))
          (polyB_mul (polyB_const K4s) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 4) polyB_id) (polyB_const 2)) K4s)))
        (polyB_mul (polyB_const Kp) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kp)))
  obtain ⟨K, hK⟩ := hBtot
  refine ⟨K, fun f a => ?_⟩
  set X := inSize f a
  have hnX : f.natDegree ≤ X := (natDegree_le_polySize f).trans (Nat.le_add_right _ _)
  unfold f2Q_G5BranchP
  rw [Prog.cost_bind]
  have hlc : (Core.landauLabP f a (f.natDegree ^ 8)).cost O ≤ Kl * (X ^ 8 + X + 2) ^ Kl :=
    (hKl f a (f.natDegree ^ 8)).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hnX 8; omega) _))
  cases (Core.landauLabP f a (f.natDegree ^ 8)).run O with
  | some gens =>
    simp only [Prog.cost_pure', add_zero]
    exact le_trans (hlc.trans (by dsimp [Btot]; omega)) (hK X)
  | none =>
    rw [Prog.cost_bind, Prog.cost_bind]
    have h2c : (tupleOrbFastP f a 2).cost O ≤ K2c * (X ^ 2 + X + 2) ^ K2c :=
      (hK2c f a).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hnX 2; omega) _))
    have h4c : (tupleOrbFastP f a 4).cost O ≤ K4c * (X ^ 4 + X + 2) ^ K4c :=
      (hK4c f a).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hnX 4; omega) _))
    have h2len : (((tupleOrbFastP f a 2).run O).filter fun O₂ => !O₂.isEmpty).length ≤
        K2s * (X ^ 2 + X + 2) ^ K2s :=
      (filter_nonempty_length_le_sum _).trans ((hK2s f a).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hnX 2; omega) _)))
    have h4len : (((tupleOrbFastP f a 4).run O).filter fun O₄ => !O₄.isEmpty).length ≤
        K4s * (X ^ 4 + X + 2) ^ K4s :=
      (filter_nonempty_length_le_sum _).trans ((hK4s f a).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hnX 4; omega) _)))
    let L2 := ((tupleOrbFastP f a 2).run O).filter fun O₂ => !O₂.isEmpty
    let L4 := ((tupleOrbFastP f a 4).run O).filter fun O₄ => !O₄.isEmpty
    have hpairs_len : (L2.flatMap fun O₂ => L4.map fun O₄ => (O₂, O₄)).length ≤
        (K2s * (X ^ 2 + X + 2) ^ K2s) * (K4s * (X ^ 4 + X + 2) ^ K4s) := by
      rw [List.length_flatMap]
      have hconst : (L2.map fun O₂ => (L4.map fun O₄ => (O₂, O₄)).length).sum =
          L2.length * L4.length := by
        simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
      rw [hconst]
      exact Nat.mul_le_mul h2len h4len
    change (Core.landauLabP f a (f.natDegree ^ 8)).cost O +
      ((tupleOrbFastP f a 2).cost O + ((tupleOrbFastP f a 4).cost O +
        (firstSomeM (fun p : List (Fin 2 ↪ Fin f.natDegree) × List (Fin 4 ↪ Fin f.natDegree) =>
          tryG5PairP f a p.1 p.2) (L2.flatMap fun O₂ => L4.map fun O₄ => (O₂, O₄))).cost O)) ≤ _
    generalize hpeq : (L2.flatMap fun O₂ => L4.map fun O₄ => (O₂, O₄)) = pairs
    rw [hpeq] at hpairs_len
    have hloop : (firstSomeM
        (fun p : List (Fin 2 ↪ Fin f.natDegree) × List (Fin 4 ↪ Fin f.natDegree) =>
          tryG5PairP f a p.1 p.2) pairs).cost O ≤
        (K2s * (X ^ 2 + X + 2) ^ K2s) * (K4s * (X ^ 4 + X + 2) ^ K4s) * (Kp * (X + 2) ^ Kp) := by
      have h1 : (firstSomeM
          (fun p : List (Fin 2 ↪ Fin f.natDegree) × List (Fin 4 ↪ Fin f.natDegree) =>
            tryG5PairP f a p.1 p.2) pairs).cost O ≤ pairs.length * (Kp * (X + 2) ^ Kp) :=
        cost_firstSomeM_le O
          (fun p : List (Fin 2 ↪ Fin f.natDegree) × List (Fin 4 ↪ Fin f.natDegree) =>
            tryG5PairP f a p.1 p.2)
          pairs (c := Kp * (X + 2) ^ Kp) fun p _ => hKp f a p.1 p.2
      exact h1.trans (Nat.mul_le_mul_right _ hpairs_len)
    have hgoal : (Core.landauLabP f a (f.natDegree ^ 8)).cost O +
        ((tupleOrbFastP f a 2).cost O + ((tupleOrbFastP f a 4).cost O +
          (firstSomeM (fun p : List (Fin 2 ↪ Fin f.natDegree) × List (Fin 4 ↪ Fin f.natDegree) =>
            tryG5PairP f a p.1 p.2) pairs).cost O)) ≤ Btot X := by
      have hsum := Nat.add_le_add hlc (Nat.add_le_add h2c (Nat.add_le_add h4c hloop))
      exact hsum.trans (by dsimp [Btot]; omega)
    exact le_trans hgoal (hK X)

end GaloisGroups.E2E.Primitive
