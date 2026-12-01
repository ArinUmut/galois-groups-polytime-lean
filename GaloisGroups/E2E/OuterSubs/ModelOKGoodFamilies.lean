import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.ModelOKGoodGeneric
import GaloisGroups.E2E.OuterSubs.ModelOKFull
import GaloisGroups.E2E.OuterSubs.CoordClauseP

/-!
# `ModelOKGood` for the five families

The family assemblies of `ModelOKFull.lean` with the public coord clause replaced by the `p ∉ S`
clause of `ModelOKGood`. The coordinatization hypothesis is assumed in this `p ∉ S` shape; the
theorems `coordClauseGood_*` derive it from the explicit good-prime clause
`coordClause_*_good` (`CoordClauseP.lean`) and the link `SBad O f a S` between `S` and the runtime
resolvent discriminants. The combined forms are `modelOK*_good_of_SBad`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry
  GaloisGroups.E2E.Core

/-! ### Family (P) -/

/-- **`ModelOKGood` for family (P)** from the `p ∉ S` coordinatization hypothesis. -/
theorem modelOK_P_good {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamPData (GalLab f ℓ) gS gA) {S : Finset ℕ}
    (hco : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S := by
  classical
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp
    (modelDecomp_P hO pslTransNoncollinear outerQuotientSpec hg hrun hfam)
  have hMo : modelOf gS gA = M := by
    unfold modelOf
    rw [hM]
    rfl
  have hMrun : (modelMain f a).run O = some M := by
    simp [modelMain, Prog.run_bind, hrun, hM, modelOf]
  obtain ⟨z1, z0, hz1, hz0, hnorm, hgen, heM, hMeq⟩ := findModel_spec hM
  have hMs : M.sGens = gS := by rw [hMeq]
  have hcl := (isRecognitionAlg_recogMain hSG O hO).1 lit f a ℓ hg
  obtain ⟨hSGle, hSnormG, hGA, hSnorm, hder, hidx⟩ := hcl.2 gS gA hrun h45
  have hSleA : ∀ s, s ∈ gS → memGenP gA s = true := by
    intro s hs
    exact memGenP_iff.2 (hGA (hSGle (Subgroup.subset_closure hs)))
  obtain ⟨p, e, d, hp, he, hd, ψ, hPSL, hPΓL, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  have hpsi := findModel_psi_spec hM hSleA hSnorm
  have hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2 := by
    intro x hx
    have hx' : x ∈ genGroup gA := hx
    rw [hgenA] at hx'
    exact orderOf_mem_tr_PGammaL_le he hd ψ hx'
  refine ⟨M, hMrun, Subgroup.closure {g | g ∈ gA}, 1, hpsi.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hMs]
    exact hSGle.trans hGA
  · intro g hg s hs
    rw [hMs] at hs ⊢
    haveI := hSnorm
    exact conj_mem_of_normal (S := genGroup gS) (A := genGroup gA)
      (hSGle.trans hGA) hg hs
  · intro x hx y hy
    exact hpsi.2.1 x (memGenP_iff.2 hx) y (memGenP_iff.2 hy)
  · intro s hs
    rw [hMs] at hs
    exact hpsi.2.2.1 s (memGenP_iff.2 hs)
  · rw [hMs]
    obtain ⟨z, hz, hz0, hker⟩ := hpsi.2.2.2
    refine ⟨z, memGenP_iff.1 hz, hz0, ?_⟩
    intro x hx hx0
    obtain ⟨j, hj⟩ := hker x (memGenP_iff.2 hx) hx0
    exact ⟨j, memGenP_iff.1 hj⟩
  · intro x hx
    exact hord x hx
  · rw [hMs]
    exact hidx
  · rw [hMs, conjSub_one]
    exact hSGle
  · rw [conjSub_one]
    exact hGA
  · simpa [hMo] using hco

/-- **The `p ∉ S` coordinatization clause of family (P)** from the explicit good-prime clause and
the link `SBad`. -/
theorem coordClauseGood_P {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))} (hfam : FamPData (GalLab f ℓ) gS gA)
    {S : Finset ℕ} (hS : SBad O f a S) :
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA} := by
  intro p _ hpS hd m R hR
  obtain ⟨c3, hc3⟩ := exists_cands_some hO hg 3
  obtain ⟨c4, hc4⟩ := exists_cands_some hO hg 4
  obtain ⟨R3c, hR3c⟩ : ∃ R3c : ℤ[X],
      (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : List ℤ[X], (factorQP R3c).run O = F3 := ⟨_, rfl⟩
  obtain ⟨R4c, hR4c⟩ : ∃ R4c : ℤ[X],
      (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : List ℤ[X], (factorQP R4c).run O = F4 := ⟨_, rfl⟩
  obtain ⟨h3, h4⟩ := hS p hpS hd c3 c4 R3c R4c hc3 hc4 hR3c hR4c
  obtain ⟨ιp, hrun, hA⟩ := coordClause_P_good hO hg lit h45 hfam hd hR c3 c4 hc3 hc4
    (cands_injective hO hg hc3) (cands_injective hO hg hc4) hR3c hF3 h3 hR4c hF4 h4
  exact ⟨ιp, hrun, fun φ ℓ' hcomp => by simpa using hA φ ℓ' hcomp⟩

/-- **`ModelOKGood` for family (P)** from `coordClause_P_good` and the link `SBad`. -/
theorem modelOK_P_good_of_SBad {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamPData (GalLab f ℓ) gS gA) {S : Finset ℕ} (hS : SBad O f a S) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S :=
  modelOK_P_good hO lit hSG hg h45 hrun hfam (coordClauseGood_P hO lit hg h45 hfam hS)

/-! ### Family (L) -/

/-- **`ModelOKGood` for family (L)** from the `p ∉ S` coordinatization hypothesis. -/
theorem modelOK_L_good {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamLData (GalLab f ℓ) gS gA) {S : Finset ℕ}
    (hco : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S := by
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp
    (modelDecomp_L hO slTransIndepPairs outerQuotientSpec hg hrun hfam)
  obtain ⟨p, e, a₀, hp, he, ha, hK, ι, hASL, hAGL, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  have hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2 := by
    intro x hx
    have hx' : x ∈ genGroup gA := hx
    rw [hgenA] at hx'
    exact orderOf_mem_tr_AGammaL_le he ha ι hx'
  exact ⟨M, modelOK_of_data_good hO lit hSG hg h45 hrun hM hord hco⟩

/-- **The `p ∉ S` coordinatization clause of family (L).** -/
theorem coordClauseGood_L {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))} (hfam : FamLData (GalLab f ℓ) gS gA)
    {S : Finset ℕ} (hS : SBad O f a S) :
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA} := by
  intro p _ hpS hd m R hR
  obtain ⟨c3, hc3⟩ := exists_cands_some hO hg 3
  obtain ⟨c4, hc4⟩ := exists_cands_some hO hg 4
  obtain ⟨R3c, hR3c⟩ : ∃ R3c : ℤ[X],
      (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : List ℤ[X], (factorQP R3c).run O = F3 := ⟨_, rfl⟩
  obtain ⟨R4c, hR4c⟩ : ∃ R4c : ℤ[X],
      (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : List ℤ[X], (factorQP R4c).run O = F4 := ⟨_, rfl⟩
  obtain ⟨h3, h4⟩ := hS p hpS hd c3 c4 R3c R4c hc3 hc4 hR3c hR4c
  obtain ⟨ιp, hrun, hA⟩ := coordClause_L_good hO hg lit h45 hfam hd hR c3 c4 hc3 hc4
    (cands_injective hO hg hc3) (cands_injective hO hg hc4) hR3c hF3 h3 hR4c hF4 h4
  exact ⟨ιp, hrun, fun φ ℓ' hcomp => by simpa using hA φ ℓ' hcomp⟩

/-- **`ModelOKGood` for family (L)** from `coordClause_L_good` and the link `SBad`. -/
theorem modelOK_L_good_of_SBad {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamLData (GalLab f ℓ) gS gA) {S : Finset ℕ} (hS : SBad O f a S) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S :=
  modelOK_L_good hO lit hSG hg h45 hrun hfam (coordClauseGood_L hO lit hg h45 hfam hS)

/-! ### Family (Y) -/

/-- **`ModelOKGood` for family (Y)** from the `p ∉ S` coordinatization hypothesis. -/
theorem modelOK_Y_good {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamYData (GalLab f ℓ) gS gA) {S : Finset ℕ}
    (hco : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S := by
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp
    (modelDecomp_Y hO (spTransPairs_of_witt lit.wittSymplectic) hSG hg hrun hfam)
  obtain ⟨p, e, m, hp, he, hm, hK3, B, hBa, hBn, ι, hASp, hASpG, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  have hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2 := by
    intro x hx
    have hx' : x ∈ genGroup gA := hx
    rw [hgenA] at hx'
    exact orderOf_mem_tr_AGammaSp_le he hm B ι hx'
  exact ⟨M, modelOK_of_data_good hO lit hSG hg h45 hrun hM hord hco⟩

/-- **The `p ∉ S` coordinatization clause of family (Y).** -/
theorem coordClauseGood_Y {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))} (hfam : FamYData (GalLab f ℓ) gS gA)
    {S : Finset ℕ} (hS : SBad O f a S) :
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA} := by
  intro p _ hpS hd m R hR
  obtain ⟨c3, hc3⟩ := exists_cands_some hO hg 3
  obtain ⟨c4, hc4⟩ := exists_cands_some hO hg 4
  obtain ⟨R3c, hR3c⟩ : ∃ R3c : ℤ[X],
      (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : List ℤ[X], (factorQP R3c).run O = F3 := ⟨_, rfl⟩
  obtain ⟨R4c, hR4c⟩ : ∃ R4c : ℤ[X],
      (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : List ℤ[X], (factorQP R4c).run O = F4 := ⟨_, rfl⟩
  obtain ⟨h3, h4⟩ := hS p hpS hd c3 c4 R3c R4c hc3 hc4 hR3c hR4c
  obtain ⟨ιp, hrun, hA⟩ := coordClause_Y_good hO hg lit h45 hfam hd hR c3 c4 hc3 hc4
    (cands_injective hO hg hc3) (cands_injective hO hg hc4) hR3c hF3 h3 hR4c hF4 h4
  exact ⟨ιp, hrun, fun φ ℓ' hcomp => by simpa using hA φ ℓ' hcomp⟩

/-- **`ModelOKGood` for family (Y)** from `coordClause_Y_good` and the link `SBad`. -/
theorem modelOK_Y_good_of_SBad {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamYData (GalLab f ℓ) gS gA) {S : Finset ℕ} (hS : SBad O f a S) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S :=
  modelOK_Y_good hO lit hSG hg h45 hrun hfam (coordClauseGood_Y hO lit hg h45 hfam hS)

/-! ### Family (Y2) -/

/-- **`ModelOKGood` for family (Y2)** from the `p ∉ S` coordinatization hypothesis. -/
theorem modelOK_Y2_good {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamY2Data (GalLab f ℓ) gS gA) {S : Finset ℕ}
    (hco : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S := by
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp (modelDecomp_Y2 hfam)
  obtain ⟨p, e, m, hp, he, hm, hK, B, hBa, hBn, ι, hASp, hASpG, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  have hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2 := by
    intro x hx
    have hxG : x ∈ GalLab f ℓ := by
      rw [← hgenA]
      exact hx
    have hxAg : x ∈ tr ι.symm (AGammaSp (GaloisField p e) B) := by
      rw [mem_tr]
      exact hASpG (permCongr_mem_tr hxG)
    exact orderOf_mem_tr_AGammaSp_le he hm B ι hxAg
  exact ⟨M, modelOK_of_data_good hO lit hSG hg h45 hrun hM hord hco⟩

/-- **The `p ∉ S` coordinatization clause of family (Y2).** -/
theorem coordClauseGood_Y2 {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))} (hfam : FamY2Data (GalLab f ℓ) gS gA)
    {S : Finset ℕ} (hS : SBad O f a S) :
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA} := by
  intro p _ hpS hd m R hR
  obtain ⟨c3, hc3⟩ := exists_cands_some hO hg 3
  obtain ⟨c4, hc4⟩ := exists_cands_some hO hg 4
  obtain ⟨R3c, hR3c⟩ : ∃ R3c : ℤ[X],
      (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : List ℤ[X], (factorQP R3c).run O = F3 := ⟨_, rfl⟩
  obtain ⟨R4c, hR4c⟩ : ∃ R4c : ℤ[X],
      (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : List ℤ[X], (factorQP R4c).run O = F4 := ⟨_, rfl⟩
  obtain ⟨h3, h4⟩ := hS p hpS hd c3 c4 R3c R4c hc3 hc4 hR3c hR4c
  obtain ⟨ιp, hrun, hA⟩ := coordClause_Y2_good hO hg lit h45 hfam hd hR c3 c4 hc3 hc4
    (cands_injective hO hg hc3) (cands_injective hO hg hc4) hR3c hF3 h3 hR4c hF4 h4
  exact ⟨ιp, hrun, fun φ ℓ' hcomp => by simpa using hA φ ℓ' hcomp⟩

/-- **`ModelOKGood` for family (Y2)** from `coordClause_Y2_good` and the link `SBad`. -/
theorem modelOK_Y2_good_of_SBad {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamY2Data (GalLab f ℓ) gS gA) {S : Finset ℕ} (hS : SBad O f a S) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S :=
  modelOK_Y2_good hO lit hSG hg h45 hrun hfam (coordClauseGood_Y2 hO lit hg h45 hfam hS)

/-! ### Family (Q) -/

/-- **`ModelOKGood` for family (Q)** from the `p ∉ S` coordinatization hypothesis. -/
theorem modelOK_Q_good {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamQData (GalLab f ℓ) gS gA) {S : Finset ℕ}
    (hco : ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S := by
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp (modelDecomp_Q hfam)
  obtain ⟨d, ε, hd, hε, ι, hGι, hgenS, hgenA⟩ := hfam
  have hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2 := by
    intro x hx
    have hxG : x ∈ GalLab f ℓ := by
      rw [← hgenA]
      exact hx
    have hxSp : x ∈ tr ι.symm (Sp2dOmega d ε) := by
      rw [mem_tr]
      rw [← hGι]
      exact permCongr_mem_tr hxG
    exact orderOf_mem_tr_Sp2dOmega_le (by omega) hε ι hxSp
  exact ⟨M, modelOK_of_data_good hO lit hSG hg h45 hrun hM hord hco⟩

/-- **The `p ∉ S` coordinatization clause of family (Q).** -/
theorem coordClauseGood_Q {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))} (hfam : FamQData (GalLab f ℓ) gS gA)
    {S : Finset ℕ} (hS : SBad O f a S) :
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * (1 : Perm (Fin f.natDegree))⁻¹ ∈
            Subgroup.closure {g | g ∈ gA} := by
  intro p _ hpS hd m R hR
  obtain ⟨c3, hc3⟩ := exists_cands_some hO hg 3
  obtain ⟨c4, hc4⟩ := exists_cands_some hO hg 4
  obtain ⟨R3c, hR3c⟩ : ∃ R3c : ℤ[X],
      (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3 : List ℤ[X], (factorQP R3c).run O = F3 := ⟨_, rfl⟩
  obtain ⟨R4c, hR4c⟩ : ∃ R4c : ℤ[X],
      (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F4 : List ℤ[X], (factorQP R4c).run O = F4 := ⟨_, rfl⟩
  obtain ⟨h3, h4⟩ := hS p hpS hd c3 c4 R3c R4c hc3 hc4 hR3c hR4c
  obtain ⟨ιp, hrun, hA⟩ := coordClause_Q_good hO hg lit h45 hfam hd hR c3 c4 hc3 hc4
    (cands_injective hO hg hc3) (cands_injective hO hg hc4) hR3c hF3 h3 hR4c hF4 h4
  exact ⟨ιp, hrun, fun φ ℓ' hcomp => by simpa using hA φ ℓ' hcomp⟩

/-- **`ModelOKGood` for family (Q)** from `coordClause_Q_good` and the link `SBad`. -/
theorem modelOK_Q_good_of_SBad {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamQData (GalLab f ℓ) gS gA) {S : Finset ℕ} (hS : SBad O f a S) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOKGood f ℓ M (fun p m R => (coordMain f a M p m R).run O) S :=
  modelOK_Q_good hO lit hSG hg h45 hrun hfam (coordClauseGood_Q hO lit hg h45 hfam hS)

end GaloisGroups.E2E.OuterSubs
