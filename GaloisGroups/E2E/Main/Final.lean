import GaloisGroups.E2E.Main.Paper
import GaloisGroups.E2E.NumberTheoryProg.P49A4

/-!
# The final statements with the outer program of Proposition 4.9

The outer program `outerProg model coord` of Proposition 4.9 meets the contract `IsOuterAlgA4`
of Theorem A4 by `isOuterAlgA4_outerProg`. With it, the final statements assume:
- the contract `OuterSubsSpec model coord` of the model and coordinatization programs;
- the cited computations `CitedSqTestAlg`, `CitedChainPresAlg` and `IsRootStageAlg`;
- the literature hypotheses inside the statements.

`OuterSubsSpec` asks for the residue-side coordinates of the recognized geometry at the primes
of the scan.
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

end GaloisGroups.E2E
