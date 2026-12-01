import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.OuterSubsGoodMain
import GaloisGroups.E2E.OuterSubs.CoordCost
import GaloisGroups.E2E.OuterSubs.ChebSizeMain
import GaloisGroups.E2E.OuterSubs.P49A4Good

/-!
# Assembly of the certified contract

The model clause with its two certificates and the cost clause, with the bad-set size bound as the
remaining explicit input. Once the size bound is supplied, this gives
`OuterSubsSpecGood C modelMain coordMain`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg

/-- **`OuterSubsSpecGood` from the bad-set size bound.** -/
theorem outerSubsSpecGood_main_of_size (hSG : SymplecticTransvectionsGenerate) (C : ℕ)
    (hsize : ∀ (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
      (c3 c4 : ℕ) (R3c R4c : ℤ[X]),
      Level0Spec O → GoodInput f a ℓ → Prop45Hyp f ℓ →
      ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true) →
      ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true) →
      (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c →
      (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c →
      chebSize f (badSet R3c R4c) ≤ C * (2 * f.natDegree + polySize f + 2) ^ C) :
    OuterSubsSpecGood C modelMain coordMain := by
  intro O hO
  refine ⟨?_, ?_⟩
  · intro lit f a ℓ hg h45
    obtain ⟨out, hrun⟩ := ((isRecognitionAlg_recogMain hSG O hO).1 lit f a ℓ hg).1 h45
    rcases out with ⟨gS, gA⟩
    have hfam := recogMain_family hSG hO lit hg h45 hrun
    obtain ⟨c3, hc3⟩ := exists_cands_some hO hg 3
    obtain ⟨c4, hc4⟩ := exists_cands_some hO hg 4
    set R3c := (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O with hR3c
    set R4c := (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O with hR4c
    have hn : 3 ≤ f.natDegree := by have := h45.2.2.1; omega
    have hn4 : 4 ≤ f.natDegree := by have := h45.2.2.1; omega
    have hinj3 := cands_injective hO hg hc3
    have hinj4 := cands_injective hO hg hc4
    have hd3 : R3c.discr ≠ 0 := resolvent_discr_ne_zero hO hg hn hR3c hinj3
    have hd4 : R4c.discr ≠ 0 := resolvent_discr_ne_zero hO hg hn4 hR4c hinj4
    have hS : SBad O f a (badSet R3c R4c) := by
      intro p _ hpS hd c3' c4' R3c' R4c' hc3' hc4' hR3' hR4'
      have h3eq : c3' = c3 := by
        have h : some (c3', true) = some (c3, true) := hc3'.symm.trans hc3
        exact (Prod.mk.inj (Option.some.inj h)).1
      have h4eq : c4' = c4 := by
        have h : some (c4', true) = some (c4, true) := hc4'.symm.trans hc4
        exact (Prod.mk.inj (Option.some.inj h)).1
      have hR3eq : R3c' = R3c := by rw [← hR3', h3eq]
      have hR4eq : R4c' = R4c := by rw [← hR4', h4eq]
      rw [hR3eq, hR4eq]
      exact not_dvd_discr_of_not_mem_badSet (Fact.out : p.Prime) hd3 hd4 hpS
    have hread : ∀ (p : ℕ) [Fact p.Prime], p ∈ badSet R3c R4c →
        ∀ m R, (coordMain f a (modelOf gS gA) p m R).run O = none := by
      intro p _ hp m R
      exact coordMain_none_of_mem_badSet hO hg h45 hc3 hc4 hR3c hR4c hp _ m R
    have hsz : chebSize f (badSet R3c R4c) ≤
        C * (2 * f.natDegree + polySize f + 2) ^ C :=
      hsize O f a ℓ c3 c4 R3c R4c hO hg h45 hc3 hc4 hR3c hR4c
    rcases hfam with hP | hL | hY | hY2 | hQ
    · obtain ⟨M, hM, hOK⟩ := modelOK_P_good_of_SBad hO lit hSG hg h45 hrun hP hS
      exact ⟨M, badSet R3c R4c, hM, hOK, hread, hsz⟩
    · obtain ⟨M, hM, hOK⟩ := modelOK_L_good_of_SBad hO lit hSG hg h45 hrun hL hS
      exact ⟨M, badSet R3c R4c, hM, hOK, hread, hsz⟩
    · obtain ⟨M, hM, hOK⟩ := modelOK_Y_good_of_SBad hO lit hSG hg h45 hrun hY hS
      exact ⟨M, badSet R3c R4c, hM, hOK, hread, hsz⟩
    · obtain ⟨M, hM, hOK⟩ := modelOK_Y2_good_of_SBad hO lit hSG hg h45 hrun hY2 hS
      exact ⟨M, badSet R3c R4c, hM, hOK, hread, hsz⟩
    · obtain ⟨M, hM, hOK⟩ := modelOK_Q_good_of_SBad hO lit hSG hg h45 hrun hQ hS
      exact ⟨M, badSet R3c R4c, hM, hOK, hread, hsz⟩
  · intro hA
    obtain ⟨Krec, hKrec⟩ := (isRecognitionAlg_recogMain hSG O hO).2 hA
    obtain ⟨Kcoord, hKcoord⟩ := coordMain_cost (O := O) hO hA
    refine ⟨max Krec Kcoord + 1, fun f a => ⟨?_, ?_⟩⟩
    · rw [modelMain_cost]
      refine (hKrec f a).trans ?_
      gcongr
      · omega
      · omega
    · intro M p m R
      refine (hKcoord f a M p m R).trans ?_
      gcongr
      · omega
      · omega

/-- **The certified contract of `modelMain` and `coordMain`** at the size parameter `23`. -/
theorem outerSubsSpecGood_main (hSG : SymplecticTransvectionsGenerate) :
    OuterSubsSpecGood 23 modelMain coordMain :=
  outerSubsSpecGood_main_of_size hSG 23 fun O f a ℓ c3 c4 R3c R4c hO hg h45 hc3 hc4 hR3 hR4 =>
    chebSize_badSet_le hO hg h45 hc3 hc4 hR3 hR4

/-- **The final target** at the programs `modelMain`, `coordMain`. -/
theorem isOuterAlgA4_main (hSG : SymplecticTransvectionsGenerate) :
    IsOuterAlgA4 (outerProg modelMain coordMain) :=
  isOuterAlgA4_main_good 23 (outerSubsSpecGood_main hSG)

end GaloisGroups.E2E.OuterSubs
