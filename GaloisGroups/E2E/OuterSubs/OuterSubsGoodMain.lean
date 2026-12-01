import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.ModelOKGoodFamilies
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import GaloisGroups.E2E.OuterSubs.ModelOKFull
import GaloisGroups.E2E.OuterSubs.CoordRun
import GaloisGroups.E2E.NumberTheoryProg.P12Search

/-!
# The model clause of `OuterSubsSpecGood`

The bad set is the union of the prime divisors of the two tuple-resolvent discriminants at the
separating constants chosen by `candsP`. The model clause of the weakened contract is supplied by
the family data and `modelOK_*_good_of_SBad`; the bad-prime behaviour comes from the separability
guard of `coordMain` (`coordMain_run_none`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}

/-- The bad set of the actual separating constants of `candsP f a 3` and `candsP f a 4`. -/
noncomputable def badSetMain (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) : Finset ℕ :=
  let c3 := (((candsP f a 3).run O).find? (fun q => q.2)).map Prod.fst |>.getD 1
  let c4 := (((candsP f a 4).run O).find? (fun q => q.2)).map Prod.fst |>.getD 1
  let R3c := (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O
  let R4c := (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O
  badSet R3c R4c

/-- **The model program costs exactly the recognition**: the field-part search is local. -/
theorem modelMain_cost (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (modelMain f a).cost O = (recogMain f a).cost O := by
  unfold modelMain
  rw [Prog.cost_bind]
  cases h : (recogMain f a).run O <;> simp

/-- **`coordMain` returns `none` at a prime of the bad set.** The separability test of the
corresponding resolvent fails, because the prime divides its discriminant. -/
theorem coordMain_none_of_mem_badSet (hO : Level0Spec O) (hg : GoodInput f a ℓ)
    (h45 : Prop45Hyp f ℓ) {c3 c4 : ℕ}
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    {R3c R4c : ℤ[X]}
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c)
    {p : ℕ} [Fact p.Prime] (hp : p ∈ badSet R3c R4c)
    (M : OuterModel f.natDegree) (m : ℤ[X]) (R : List ℤ[X]) :
    (coordMain f a M p m R).run O = none := by
  classical
  have hn3 : 3 ≤ f.natDegree := by have := h45.2.2.1; omega
  have hn4 : 4 ≤ f.natDegree := by have := h45.2.2.1; omega
  have hd3 : R3c.discr ≠ 0 :=
    resolvent_discr_ne_zero hO hg hn3 hR3 (cands_injective hO hg hc3)
  have hd4 : R4c.discr ≠ 0 :=
    resolvent_discr_ne_zero hO hg hn4 hR4 (cands_injective hO hg hc4)
  -- the prime divides one of the two discriminants
  have hbad : (p : ℤ) ∣ R3c.discr ∨ (p : ℤ) ∣ R4c.discr := by
    rw [badSet, Finset.mem_union] at hp
    rcases hp with h | h
    · exact Or.inl (dvd_discr_of_mem_primeFactors h)
    · exact Or.inr (dvd_discr_of_mem_primeFactors h)
  -- the separability test of that resolvent fails
  have hguard : (sepModB (coeffs R3c) p && sepModB (coeffs R4c) p) = false := by
    rcases hbad with h3 | h4
    · have hf3 : sepModB (coeffs R3c) p = false := by
        cases hb : sepModB (coeffs R3c) p with
        | false => rfl
        | true =>
          obtain ⟨hRm3, hRsplit3⟩ := resolvent_spec (t := 3) hO hg c3 hR3
          have hpos3 : 0 < R3c.natDegree := by
            rw [resolvent_natDegree c3 hRsplit3]
            exact Fintype.card_pos_iff.2 ⟨Fin.castLEEmb hn3⟩
          exact absurd h3 ((sepModB_iff hRm3 hpos3 p).1 hb)
      rw [hf3]
      rfl
    · have hf4 : sepModB (coeffs R4c) p = false := by
        cases hb : sepModB (coeffs R4c) p with
        | false => rfl
        | true =>
          obtain ⟨hRm4, hRsplit4⟩ := resolvent_spec (t := 4) hO hg c4 hR4
          have hpos4 : 0 < R4c.natDegree := by
            rw [resolvent_natDegree c4 hRsplit4]
            exact Fintype.card_pos_iff.2 ⟨Fin.castLEEmb hn4⟩
          exact absurd h4 ((sepModB_iff hRm4 hpos4 p).1 hb)
      rw [hf4]
      simp
  exact coordMain_run_none (O := O) (f := f) (a := a) (M := M) (p := p) (m := m) (R := R)
    (out3 := (tupleOrbP f a 3).run O) (out4 := (tupleOrbP f a 4).run O)
    (by have := h45.2.2.1; omega)
    c3 c4 R3c ((factorQP R3c).run O) R4c ((factorQP R4c).run O)
    rfl rfl hc3 hc4 hR3 rfl hR4 rfl hguard

/-- **The model clause of the weakened contract, with the bad-prime certificate.** -/
theorem modelClause_read_main (hSG : SymplecticTransvectionsGenerate) :
    ∀ (O : GOracle) (_ : Level0Spec O) (lit : Literature) (f : ℤ[X])
      (a : List (ℚ × ℚ)) (ℓ : Labelling f), GoodInput f a ℓ → Prop45Hyp f ℓ →
      ∃ (M : OuterModel f.natDegree) (S : Finset ℕ),
        (modelMain f a).run O = some M ∧
        ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S ∧
        (∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ m R,
          (coordMain f a M p m R).run O = none) := by
  intro O hO lit f a ℓ hg h45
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
  rcases hfam with hP | hL | hY | hY2 | hQ
  · obtain ⟨M, hM, hOK⟩ := modelOK_P_good_of_SBad hO lit hSG hg h45 hrun hP hS
    exact ⟨M, badSet R3c R4c, hM, hOK, hread⟩
  · obtain ⟨M, hM, hOK⟩ := modelOK_L_good_of_SBad hO lit hSG hg h45 hrun hL hS
    exact ⟨M, badSet R3c R4c, hM, hOK, hread⟩
  · obtain ⟨M, hM, hOK⟩ := modelOK_Y_good_of_SBad hO lit hSG hg h45 hrun hY hS
    exact ⟨M, badSet R3c R4c, hM, hOK, hread⟩
  · obtain ⟨M, hM, hOK⟩ := modelOK_Y2_good_of_SBad hO lit hSG hg h45 hrun hY2 hS
    exact ⟨M, badSet R3c R4c, hM, hOK, hread⟩
  · obtain ⟨M, hM, hOK⟩ := modelOK_Q_good_of_SBad hO lit hSG hg h45 hrun hQ hS
    exact ⟨M, badSet R3c R4c, hM, hOK, hread⟩

end GaloisGroups.E2E.OuterSubs
