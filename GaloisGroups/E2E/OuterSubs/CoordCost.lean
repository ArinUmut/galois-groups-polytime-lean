import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.Coord
import GaloisGroups.E2E.Core.TransCost

/-!
# Cost of the coordinatization program

`coordMain f a M p m R` asks the oracle only in the two orbit programs `tupleOrbP f a 3`,
`tupleOrbP f a 4`, the two searches `candsP f a 3`, `candsP f a 4` for a separating constant and,
when both searches succeed, in the two resolvent stages `symPolySLPP`/`factorQP` for tuple lengths
`3` and `4`. The remaining work (the residue evaluations, the separability test and the
polynomial branch searches of `coordAnswer`) is local and uncharged.

Each stage costs at most a polynomial in `n = f.natDegree` and `inSize f a`; since
`n ≤ polySize f ≤ inSize f a`, the total cost is at most `K (X + 2)^K` with
`X = inSize f a + p + polySize m + Σ polySize R`, whence `coordMain_cost`.
-/

open Polynomial

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg

variable {O : GOracle}

/-- A pair returned by `candsP` has its constant in the search range. -/
theorem cands_find_le {f : ℤ[X]} {a : List (ℚ × ℚ)} {t : ℕ} {q : ℕ × Bool}
    (hq : ((candsP f a t).run O).find? (fun q => q.2) = some q) :
    q.1 ≤ t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1 := by
  have hmem : q ∈ (candsP f a t).run O := List.mem_of_find?_eq_some hq
  have hcands : (candsP f a t).run O =
      (List.range (t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1)).map
        (fun k => (k + 1, (injCheckP f a t (k + 1)).run O)) := by
    simp only [candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]
  rw [hcands, List.mem_map] at hmem
  obtain ⟨k, hk, rfl⟩ := hmem
  have hklt : k < t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1 :=
    List.mem_range.1 hk
  simp only
  omega

/-- **Cost of the search for a separating constant**, for each fixed `t`. -/
theorem candsP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (candsP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := injCheck_cost hO hA
  let Cm : ℕ → ℕ := fun X => t * X ^ 2 + 1
  let G : ℕ → ℕ := fun X => Cm X * (K₁ * (X + X + Cm X + t + 2) ^ K₁)
  have hCm : PolyB Cm :=
    polyB_add (polyB_mul (polyB_const t) (polyB_pow polyB_id 2)) (polyB_const 1)
  have hA2 : PolyB fun X => X + X + Cm X + t + 2 :=
    polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hCm) (polyB_const t))
      (polyB_const 2)
  have hG : PolyB G := polyB_mul hCm (polyB_mul (polyB_const K₁) (polyB_pow hA2 K₁))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree ^ t + inSize f a))⟩
  set X := f.natDegree ^ t + inSize f a
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  have hN : N ≤ X := (card_tuples_le t f.natDegree).trans (by omega)
  have hinX : inSize f a ≤ X := by omega
  have hCmX : t * N ^ 2 + 1 ≤ Cm X := by
    simp only [Cm]
    have h1 := Nat.pow_le_pow_left hN 2
    have h2 := Nat.mul_le_mul_left t h1
    omega
  rw [candsP]
  refine (Prog.cost_mapM_le O _ _ (c := K₁ * (X + X + Cm X + t + 2) ^ K₁) fun k hk => ?_).trans ?_
  · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    refine (hK₁ f a t (k + 1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hk' : k < t * N ^ 2 + 1 := by
      have h := List.mem_range.1 hk
      rwa [length_tupleList] at h
    omega
  · rw [List.length_range, length_tupleList]
    exact Nat.mul_le_mul_right _ hCmX

/-- Cost of the uncharged branch tail: an `if` whose two branches are `pure`. -/
theorem cost_ite_pure {α : Type} (b : Bool) (x y : α) :
    ((if b then (pure x : GProg α) else pure y)).cost O = 0 := by
  cases b <;> rfl


/-- **Cost of `coordMain`.** -/
theorem coordMain_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : OuterModel f.natDegree)
      (p : ℕ) (m : ℤ[X]) (R : List ℤ[X]),
      (coordMain f a M p m R).cost O ≤
        K * (inSize f a + p + polySize m + (R.map polySize).sum + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := tupleOrb_cost hO hA 3
  obtain ⟨K₂, hK₂⟩ := tupleOrb_cost hO hA 4
  obtain ⟨K₃, hK₃⟩ := candsP_cost hO hA 3
  obtain ⟨K₄, hK₄⟩ := candsP_cost hO hA 4
  obtain ⟨K₅, hK₅⟩ := resolventTest_cost hO hA
  let B3 : ℕ → ℕ := fun X => X ^ 3 + X + 2
  let B4 : ℕ → ℕ := fun X => X ^ 4 + X + 2
  let R3 : ℕ → ℕ := fun X => X ^ 3 + 3 * X ^ 6 + 2 * X + 7
  let R4 : ℕ → ℕ := fun X => X ^ 4 + 4 * X ^ 8 + 2 * X + 7
  let G : ℕ → ℕ := fun X => K₁ * B3 X ^ K₁ + K₃ * B3 X ^ K₃ + K₂ * B4 X ^ K₂ +
    K₄ * B4 X ^ K₄ + (K₅ * R3 X ^ K₅ + K₅ * R4 X ^ K₅)
  have hB3 : PolyB B3 := by
    show PolyB fun X => X ^ 3 + X + 2
    exact polyB_add (polyB_add (polyB_pow polyB_id 3) polyB_id) (polyB_const 2)
  have hB4 : PolyB B4 := by
    show PolyB fun X => X ^ 4 + X + 2
    exact polyB_add (polyB_add (polyB_pow polyB_id 4) polyB_id) (polyB_const 2)
  have hR3 : PolyB R3 := by
    show PolyB fun X => X ^ 3 + 3 * X ^ 6 + 2 * X + 7
    exact polyB_add (polyB_add (polyB_add (polyB_pow polyB_id 3)
      (polyB_mul (polyB_const 3) (polyB_pow polyB_id 6)))
      (polyB_mul (polyB_const 2) polyB_id)) (polyB_const 7)
  have hR4 : PolyB R4 := by
    show PolyB fun X => X ^ 4 + 4 * X ^ 8 + 2 * X + 7
    exact polyB_add (polyB_add (polyB_add (polyB_pow polyB_id 4)
      (polyB_mul (polyB_const 4) (polyB_pow polyB_id 8)))
      (polyB_mul (polyB_const 2) polyB_id)) (polyB_const 7)
  have hG : PolyB G := by
    show PolyB fun X => K₁ * B3 X ^ K₁ + K₃ * B3 X ^ K₃ + K₂ * B4 X ^ K₂ +
      K₄ * B4 X ^ K₄ + (K₅ * R3 X ^ K₅ + K₅ * R4 X ^ K₅)
    exact polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_const K₁) (polyB_pow hB3 K₁))
      (polyB_mul (polyB_const K₃) (polyB_pow hB3 K₃)))
      (polyB_mul (polyB_const K₂) (polyB_pow hB4 K₂)))
      (polyB_mul (polyB_const K₄) (polyB_pow hB4 K₄)))
      (polyB_add (polyB_mul (polyB_const K₅) (polyB_pow hR3 K₅))
        (polyB_mul (polyB_const K₅) (polyB_pow hR4 K₅)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a M p m R =>
    le_trans ?_ (hK (inSize f a + p + polySize m + (R.map polySize).sum))⟩
  set X := inSize f a + p + polySize m + (R.map polySize).sum
  have hinX : inSize f a ≤ X := by omega
  have hpsX : polySize f ≤ X := by
    have h : polySize f ≤ inSize f a := by simp only [inSize]; omega
    omega
  have hnX : f.natDegree ≤ X := (natDegree_le_polySize f).trans hpsX
  have horb3 : (tupleOrbP f a 3).cost O ≤ K₁ * B3 X ^ K₁ := by
    refine (hK₁ f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [B3]
    have h := Nat.pow_le_pow_left hnX 3
    omega
  have hcands3 : (candsP f a 3).cost O ≤ K₃ * B3 X ^ K₃ := by
    refine (hK₃ f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [B3]
    have h := Nat.pow_le_pow_left hnX 3
    omega
  have horb4 : (tupleOrbP f a 4).cost O ≤ K₂ * B4 X ^ K₂ := by
    refine (hK₂ f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [B4]
    have h := Nat.pow_le_pow_left hnX 4
    omega
  have hcands4 : (candsP f a 4).cost O ≤ K₄ * B4 X ^ K₄ := by
    refine (hK₄ f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    simp only [B4]
    have h := Nat.pow_le_pow_left hnX 4
    omega
  have hfind3 : ((candsP f a 3).run O).find? (fun q => q.2) = none ∨
      ∃ q : ℕ × Bool, ((candsP f a 3).run O).find? (fun q => q.2) = some q ∧
        q.1 ≤ 3 * Fintype.card (Fin 3 ↪ Fin f.natDegree) ^ 2 + 1 := by
    rcases h : ((candsP f a 3).run O).find? (fun q : ℕ × Bool => q.2) with _ | q
    · exact Or.inl rfl
    · exact Or.inr ⟨q, rfl, cands_find_le h⟩
  have hfind4 : ((candsP f a 4).run O).find? (fun q => q.2) = none ∨
      ∃ q : ℕ × Bool, ((candsP f a 4).run O).find? (fun q => q.2) = some q ∧
        q.1 ≤ 4 * Fintype.card (Fin 4 ↪ Fin f.natDegree) ^ 2 + 1 := by
    rcases h : ((candsP f a 4).run O).find? (fun q : ℕ × Bool => q.2) with _ | q
    · exact Or.inl rfl
    · exact Or.inr ⟨q, rfl, cands_find_le h⟩
  by_cases hn0 : f.natDegree = 0
  · simp only [coordMain, dif_pos hn0, Prog.cost_pure']
    omega
  · simp only [coordMain, dif_neg hn0, Prog.cost_bind]
    rcases hfind3 with h3 | ⟨q3, h3, hq3⟩ <;> rcases hfind4 with h4 | ⟨q4, h4, hq4⟩
    · rw [h3, h4]
      dsimp only
      simp only [Prog.cost_pure', G]
      omega
    · rw [h3, h4]
      dsimp only
      simp only [Prog.cost_pure', G]
      omega
    · rw [h3, h4]
      dsimp only
      simp only [Prog.cost_pure', G]
      omega
    · rw [h3, h4]
      dsimp only
      simp only [Prog.cost_bind, add_zero, cost_ite_pure]
      have hrt3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP q3.1))).cost O +
            (factorQP ((symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP q3.1))).run O)).cost O
            ≤ K₅ * R3 X ^ K₅ := by
          refine (le_of_eq ?_).trans ((hK₅ f a 3 q3.1).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
          · simp only [resolventTestP, Prog.cost_bind, Prog.cost_pure', add_zero]
          · simp only [R3]
            have hN : Fintype.card (Fin 3 ↪ Fin f.natDegree) ≤ X ^ 3 :=
              (card_tuples_le 3 f.natDegree).trans (Nat.pow_le_pow_left hnX 3)
            have hN2 : Fintype.card (Fin 3 ↪ Fin f.natDegree) ^ 2 ≤ X ^ 6 := by
              calc Fintype.card (Fin 3 ↪ Fin f.natDegree) ^ 2 ≤ (X ^ 3) ^ 2 :=
                    Nat.pow_le_pow_left hN 2
                _ = X ^ 6 := by rw [← pow_mul]
            have hqq : q3.1 ≤ 3 * X ^ 6 + 1 := by
              have h := Nat.mul_le_mul_left 3 hN2
              omega
            omega
      have hrt4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP q4.1))).cost O +
            (factorQP ((symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP q4.1))).run O)).cost O
            ≤ K₅ * R4 X ^ K₅ := by
          refine (le_of_eq ?_).trans ((hK₅ f a 4 q4.1).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
          · simp only [resolventTestP, Prog.cost_bind, Prog.cost_pure', add_zero]
          · simp only [R4]
            have hN : Fintype.card (Fin 4 ↪ Fin f.natDegree) ≤ X ^ 4 :=
              (card_tuples_le 4 f.natDegree).trans (Nat.pow_le_pow_left hnX 4)
            have hN2 : Fintype.card (Fin 4 ↪ Fin f.natDegree) ^ 2 ≤ X ^ 8 := by
              calc Fintype.card (Fin 4 ↪ Fin f.natDegree) ^ 2 ≤ (X ^ 4) ^ 2 :=
                    Nat.pow_le_pow_left hN 2
                _ = X ^ 8 := by rw [← pow_mul]
            have hqq : q4.1 ≤ 4 * X ^ 8 + 1 := by
              have h := Nat.mul_le_mul_left 4 hN2
              omega
            omega
      simp only [G]
      omega

end GaloisGroups.E2E.OuterSubs
