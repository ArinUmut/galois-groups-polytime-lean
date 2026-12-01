import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.P49FinalGood
import GaloisGroups.E2E.NumberTheoryProg.P49A4

/-!
# Proposition 4.9 with the good-prime contract, in the form used by Theorem A4

The public `P49Cost`/`P49A4` with the contract `OuterSubsSpecGood` and the correctness theorem
`outerProg_correct_good`:

* `outerProg_cost_good`: the cost of `outerProg` under `OuterSubsSpecGood` (the cost clause of the
  contract is unchanged, so the public `outerProg_cost_le` applies);
* `outerProg_cost_p₀_good`: one polynomial bounds the cost and `p₀`;
* `scanBoundGood_of_size`: a polynomial bound `chebSize f S ≤ C B^C` makes the Chebotarev bound
  `K (chebSize f S)^K` fit inside `bound49 c f`;
* **`isOuterAlgA4_outerProg_good`**: `OuterSubsSpecGood C model coord → IsOuterAlgA4
  (outerProg model coord)`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory
  GaloisGroups.E2E.NumberTheoryProg

variable {O : GOracle}

/-- **A polynomial bound on `chebSize` dominates the Chebotarev bound by the scan bound.** With
`B = 2 deg f + polySize f + 2`, `chebSize f S ≤ C B^C` gives
`chebSize f S ≤ (C+1) B^(C+1)`, hence `K (chebSize f S)^K ≤ c B^c` for
`c = K (C+1)^K + (C+1) K + 1`; this is `bound49 c f`. -/
theorem scanBoundGood_of_size (C K : ℕ) : ∃ c : ℕ, ScanBoundGood C K c := by
  refine ⟨K * (C + 1) ^ K + (C + 1) * K + 1, fun f S hcheb => ?_⟩
  set B := 2 * f.natDegree + polySize f + 2 with hB
  have hB1 : 1 ≤ B := by omega
  have hcheb' : chebSize f S ≤ (C + 1) * B ^ (C + 1) := by
    refine hcheb.trans ?_
    exact Nat.mul_le_mul (Nat.le_succ C) (Nat.pow_le_pow_right (by omega) (Nat.le_succ C))
  have hKB : K * (chebSize f S) ^ K ≤ K * (((C + 1) * B ^ (C + 1)) ^ K) :=
    Nat.mul_le_mul_left K (Nat.pow_le_pow_left hcheb' K)
  have hpow : K * (((C + 1) * B ^ (C + 1)) ^ K) =
      (K * (C + 1) ^ K) * B ^ ((C + 1) * K) := by
    rw [mul_pow, ← pow_mul]
    ring
  rw [hpow] at hKB
  have hcK : K * (C + 1) ^ K ≤ K * (C + 1) ^ K + (C + 1) * K + 1 := by omega
  have hexp : (C + 1) * K ≤ K * (C + 1) ^ K + (C + 1) * K + 1 := by omega
  have hfin : (K * (C + 1) ^ K) * B ^ ((C + 1) * K) ≤
      (K * (C + 1) ^ K + (C + 1) * K + 1) *
        B ^ (K * (C + 1) ^ K + (C + 1) * K + 1) :=
    Nat.mul_le_mul hcK (Nat.pow_le_pow_right (by omega) hexp)
  refine hKB.trans ?_
  show _ ≤ bound49 (K * (C + 1) ^ K + (C + 1) * K + 1) f
  unfold bound49
  rw [← hB]
  exact hfin

/-- **The cost of `outerProg` under the good-prime contract.** -/
theorem outerProg_cost_good (hO : Level0Spec O) (hA : AnsSizeBound O) {C : ℕ} {model : ModelProg}
    {coord : CoordProg} (hspec : OuterSubsSpecGood C model coord) (c : ℕ) :
    ∃ K : ℕ, ∀ f a, (outerProg model coord c f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨Km, hKm⟩ := (hspec O hO).2 ⟨KA, hKA⟩
  obtain ⟨K, hK⟩ := polyB_phi49 c K₀ KA Km
  exact ⟨K, fun f a => (outerProg_cost_le hK₀ hKA c f a (hKm f a).1 (hKm f a).2).trans (hK _)⟩

/-- **One polynomial bounds the cost of `outerProg` and `p₀`.** -/
theorem outerProg_cost_p₀_good (hO : Level0Spec O) (hA : AnsSizeBound O) {C : ℕ} {model : ModelProg}
    {coord : CoordProg} (hspec : OuterSubsSpecGood C model coord) (c : ℕ) :
    ∃ K : ℕ, (∀ f a, (outerProg model coord c f a).cost O ≤ K * (inSize f a + 2) ^ K) ∧
      ∀ f a out, (outerProg model coord c f a).run O = some out →
        out.p₀ ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := outerProg_cost_good hO hA hspec c
  refine ⟨K + c * 3 ^ c + c, fun f a => (hK f a).trans ?_,
    fun f a out h => (outerProg_p₀_le h).trans ?_⟩
  · gcongr <;> omega
  · unfold bx49
    gcongr <;> omega

/-- **Proposition 4.9 for Theorem A4 with the good-prime contract and a general scan bound.**
Given the weakened contract, the scan bound for every bad set allowed by it, and the bad-prime
behaviour of the coordinatization program, the family `outerProg model coord` meets
`IsOuterAlgA4`. The cutoff `c` is the constant of `cheb49Good_exists` when
`QRH δ ∧ AnalyticLiterature` holds and `0` otherwise. -/
theorem isOuterAlgA4_outerProg_good_of_bound {C : ℕ} {model : ModelProg} {coord : CoordProg}
    (hspec : OuterSubsSpecGood C model coord)
    (hbound : ∀ K : ℕ, ∃ c : ℕ, ScanBoundGood C K c) :
    IsOuterAlgA4 (outerProg model coord) := by
  intro δ hδ hδ'
  classical
  by_cases hq : QRH δ ∧ AnalyticLiterature
  · obtain ⟨K, hK⟩ := cheb49Good_exists hδ hδ' hq.1 hq.2
    obtain ⟨c, hc⟩ := hbound K
    refine ⟨c, fun O hO => ⟨fun _ _ hLit f a ℓ hg h45 => ?_,
      fun hA => outerProg_cost_p₀_good hO hA hspec c⟩⟩
    obtain ⟨out, hrun, hall⟩ := outerProg_correct_good hO hspec hLit hK hc hg h45
    have hpos : 0 < f.natDegree := by have := h45.2.2.1; omega
    exact ⟨out, hrun, outerProg_labelsOK hO hg.1 ℓ hpos hrun, hall⟩
  · exact ⟨0, fun O hO => ⟨fun hQ hAL => absurd ⟨hQ, hAL⟩ hq,
      fun hA => outerProg_cost_p₀_good hO hA hspec 0⟩⟩

/-- **Proposition 4.9 for Theorem A4 with the good-prime contract.** -/
theorem isOuterAlgA4_outerProg_good {C : ℕ} {model : ModelProg} {coord : CoordProg}
    (hspec : OuterSubsSpecGood C model coord) :
    IsOuterAlgA4 (outerProg model coord) :=
  isOuterAlgA4_outerProg_good_of_bound hspec (fun K => scanBoundGood_of_size C K)

/-- **The final target of the good-prime route** at the programs `modelMain`, `coordMain`, from the
certified contract at the size parameter `C`. -/
theorem isOuterAlgA4_main_good (C : ℕ) (hspec : OuterSubsSpecGood C modelMain coordMain) :
    IsOuterAlgA4 (outerProg modelMain coordMain) :=
  isOuterAlgA4_outerProg_good hspec

end GaloisGroups.E2E.OuterSubs
