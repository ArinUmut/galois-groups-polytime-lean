import GaloisGroups.E2E.Main.Paper
import GaloisGroups.E2E.NumberTheoryProg.P49A4
import GaloisGroups.E2E.OuterSubs.OuterSubsSpecMain

/-!
# The final statements with the outer programs of Proposition 4.9

The outer program `outerProg modelMain coordMain` of the `OuterSubs` package meets the contract
`IsOuterAlgA4` of Theorem A4 by `isOuterAlgA4_main`. With it, the final statements assume:
- the cited computations `CitedSqTestAlg`, `CitedChainPresAlg` and `IsRootStageAlg`;
- the literature hypotheses inside the statements;
- `hSG : SymplecticTransvectionsGenerate`, the generation of the symplectic group by
  transvections (Artin, *Geometric Algebra*, ch. III), used by the recognition.

`paperAlgorithmsOuter_correct` and `paper_theoremsOuter` keep the outer program and the model and
coordinatization programs as parameters. `paperAlgorithmsMain_correct` and `paper_theoremsMain`
instantiate them with `outerProg modelMain coordMain`.
-/

namespace GaloisGroups.E2E

open NumberTheoryProg

/-- **All algorithmic statements of the paper** for `paperAlgorithmsFinal` with the outer program
`outerProg model coord`. -/
theorem paperAlgorithmsOuter_correct {model : ModelProg} {coord : CoordProg}
    {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg} {stage : RootStageProg}
    (hspec : OuterSubsSpec model coord) (hsq : CitedSqTestAlg sq)
    (hpres : CitedChainPresAlg pres) (hstage : IsRootStageAlg stage) :
    (paperAlgorithmsFinal (outerProg model coord) sq pres stage).Correct :=
  paperAlgorithmsFinal_correct (isOuterAlgA4_outerProg hspec) hsq hpres hstage

/-- **The final statements** with the outer program `outerProg model coord`. -/
theorem paper_theoremsOuter {model : ModelProg} {coord : CoordProg}
    {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg} {stage : RootStageProg}
    (hspec : OuterSubsSpec model coord) (hsq : CitedSqTestAlg sq)
    (hpres : CitedChainPresAlg pres) (hstage : IsRootStageAlg stage) :
    (TheoremA ∧ Theorem11 ∧ TheoremA3 ∧ TheoremA4 ∧ Prop12 ∧ Prop13 ∧ TheoremB) ∧
      Theorem64 ∧ TheoremC2 :=
  paper_theoremsFinal (isOuterAlgA4_outerProg hspec) hsq hpres hstage

/-- **All algorithmic statements of the paper** for the programs `modelMain` and `coordMain`. -/
theorem paperAlgorithmsMain_correct (hSG : SymplecticTransvectionsGenerate)
    {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg} {stage : RootStageProg}
    (hsq : CitedSqTestAlg sq) (hpres : CitedChainPresAlg pres) (hstage : IsRootStageAlg stage) :
    (paperAlgorithmsFinal (outerProg OuterSubs.modelMain OuterSubs.coordMain) sq pres stage).Correct :=
  paperAlgorithmsFinal_correct (OuterSubs.isOuterAlgA4_main hSG) hsq hpres hstage

/-- **The final statements** for the programs `modelMain` and `coordMain`. -/
theorem paper_theoremsMain (hSG : SymplecticTransvectionsGenerate)
    {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg} {stage : RootStageProg}
    (hsq : CitedSqTestAlg sq) (hpres : CitedChainPresAlg pres) (hstage : IsRootStageAlg stage) :
    (TheoremA ∧ Theorem11 ∧ TheoremA3 ∧ TheoremA4 ∧ Prop12 ∧ Prop13 ∧ TheoremB) ∧
      Theorem64 ∧ TheoremC2 :=
  paper_theoremsFinal (OuterSubs.isOuterAlgA4_main hSG) hsq hpres hstage

end GaloisGroups.E2E
