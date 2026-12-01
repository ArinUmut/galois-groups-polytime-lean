import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.ModelOKP
import GaloisGroups.E2E.OuterSubs.ModelOKFamilies
import GaloisGroups.E2E.OuterSubs.ModelDecompRecog

/-!
# `ModelOK` from the recognition run, without the decomposition hypothesis

The list-level `ModelDecomp` is supplied by the concrete recognition output, so the family
assemblies depend only on the coordinatization clause.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

/-- **Family (P), full.** -/
theorem modelOK_P_full {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamPData (GalLab f ℓ) gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  exact modelOK_P hO lit hSG hg h45 hrun hfam
    (modelDecomp_P hO pslTransNoncollinear outerQuotientSpec hg hrun hfam) hco

/-- **Family (L), full.** -/
theorem modelOK_L_full {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamLData (GalLab f ℓ) gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  exact modelOK_L hO lit hSG hg h45 hrun hfam
    (modelDecomp_L hO slTransIndepPairs outerQuotientSpec hg hrun hfam) hco

/-- **Family (Y), full.** -/
theorem modelOK_Y_full {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamYData (GalLab f ℓ) gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  haveI : NeZero f.natDegree := ⟨by have := h45.2.2.1; omega⟩
  exact modelOK_Y hO lit hSG hg h45 hrun hfam
    (modelDecomp_Y hO (spTransPairs_of_witt lit.wittSymplectic) hSG hg hrun hfam) hco

/-- **Family (Y2), full.** -/
theorem modelOK_Y2_full {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamY2Data (GalLab f ℓ) gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  exact modelOK_Y2 hO lit hSG hg h45 hrun hfam (modelDecomp_Y2 hfam) hco

/-- **Family (Q), full.** -/
theorem modelOK_Q_full {O : GOracle} (hO : Level0Spec O) (lit : Literature)
    (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (h45 : Prop45Hyp f ℓ)
    {gS gA : List (Perm (Fin f.natDegree))}
    (hrun : (recogMain f a).run O = some (gS, gA))
    (hfam : FamQData (GalLab f ℓ) gS gA)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, (coordMain f a (modelOf gS gA) p m R).run O = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' ∈ Subgroup.closure {g | g ∈ gA}) :
    ∃ M, (modelMain f a).run O = some M ∧
      ModelOK f ℓ M (fun p m R => (coordMain f a M p m R).run O) := by
  exact modelOK_Q hO lit hSG hg h45 hrun hfam (modelDecomp_Q hfam) hco

end GaloisGroups.E2E.OuterSubs
