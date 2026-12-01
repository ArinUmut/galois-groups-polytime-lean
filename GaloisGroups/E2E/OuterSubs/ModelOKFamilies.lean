import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.ModelOKGeneric
import GaloisGroups.E2E.OuterSubs.ModelDecomp
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import GaloisGroups.E2E.OuterSubs.OrderBounds

/-!
# `ModelOK` for families (L), (Y), (Y2), (Q)
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

/-- **`ModelOK` for family (L).** -/
theorem modelOK_L {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamLData (GalLab f ℓ) gS gA)
    (hdec : ModelDecomp gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp hdec
  obtain ⟨p, e, a₀, hp, he, ha, hK, ι, hASL, hAGL, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  have hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2 := by
    intro x hx
    have hx' : x ∈ genGroup gA := hx
    rw [hgenA] at hx'
    exact orderOf_mem_tr_AGammaL_le he ha ι hx'
  exact ⟨M, modelOK_of_data hO lit hSG hg h45 hrun hM hord hco⟩

/-- **`ModelOK` for family (Y).** -/
theorem modelOK_Y {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamYData (GalLab f ℓ) gS gA)
    (hdec : ModelDecomp gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp hdec
  obtain ⟨p, e, m, hp, he, hm, hK3, B, hBa, hBn, ι, hASp, hASpG, hgenS, hgenA⟩ := hfam
  haveI : Fact p.Prime := ⟨hp⟩
  have hord : ∀ x ∈ Subgroup.closure {g | g ∈ gA}, orderOf x ≤ f.natDegree ^ 2 := by
    intro x hx
    have hx' : x ∈ genGroup gA := hx
    rw [hgenA] at hx'
    exact orderOf_mem_tr_AGammaSp_le he hm B ι hx'
  exact ⟨M, modelOK_of_data hO lit hSG hg h45 hrun hM hord hco⟩

/-- **`ModelOK` for family (Y2).** -/
theorem modelOK_Y2 {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamY2Data (GalLab f ℓ) gS gA)
    (hdec : ModelDecomp gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp hdec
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
  exact ⟨M, modelOK_of_data hO lit hSG hg h45 hrun hM hord hco⟩

/-- **`ModelOK` for family (Q).** -/
theorem modelOK_Q {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamQData (GalLab f ℓ) gS gA)
    (hdec : ModelDecomp gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  obtain ⟨M, hM⟩ := findModel_exists_of_decomp hdec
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
  exact ⟨M, modelOK_of_data hO lit hSG hg h45 hrun hM hord hco⟩

end GaloisGroups.E2E.OuterSubs
