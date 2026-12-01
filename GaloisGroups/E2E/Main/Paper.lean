import Mathlib
import GaloisGroups.E2E.Main.Theorem11
import GaloisGroups.E2E.Main.TheoremA4
import GaloisGroups.E2E.Main.Towers
import GaloisGroups.E2E.Main.TheoremC2
import GaloisGroups.E2E.Main.QRH
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Main.Recognition
import GaloisGroups.E2E.Main.Cited
import GaloisGroups.E2E.Main.GiantRel
import GaloisGroups.E2E.NumberTheoryProg.P12Cost3

/-!
# The paper's algorithms and statements

`paperAlgorithms` assembles the named programs of the algorithmic statements:

* Theorem A and Theorem 1.1: `algAWith ord`;
* Theorem A3: `algA3Main`;
* Theorem A4: `algA4With outer`;
* Proposition 1.2: `red`;
* Proposition 1.3: WP-8b's `prop13Prog` and `check13 pres giantRel`;
* Theorem B (b): WP-8b's `thmBProg sq`.

The programs `ord`, `outer`, `red`, `sq`, `pres`, `giantRel` are parameters; each comes with its
contract (`IsOrderAlg`, `IsOuterAlgA4`, `IsProp12Alg`, `IsSqTestAlg`, `IsChainPresAlg`,
`IsGiantTestRelAlg`). The report lists, for each, the program that discharges it or the justification
of the contract.

* `paperAlgorithms_correct`: **`PaperAlgorithms.Correct`** from these contracts;
* `paper_statements`: the statements of `Statements.lean` (Theorems A, 1.1, A3, A4, B, Propositions 1.2,
  1.3), with `sizeHyp`;
* `paper_theorems`: together with Theorem 6.4 and Theorem C2;
* `isOrderAlg_groupOrderP`: the Schreier–Sims program `groupOrderP` meets `IsOrderAlg`, and
  `algAMain`, `paperAlgorithmsMain`, `paperAlgorithmsMain_correct_generic`,
  `paper_theoremsMain_generic` are the statements above with `ord := groupOrderP` and the outer
  program and the reduction as parameters;
* `paperAlgorithmsFinal_correct`, `paper_theoremsFinal`: with `ord := groupOrderP`, WP-7c's
  `red := red12` (`isProp12Alg_red12`) and the relative giant test `giantRel := giantRelP stage`
  (`giantRel_isAlg`). The remaining hypotheses are `IsOuterAlgA4 outer` and the cited computations
  `CitedSqTestAlg sq`, `CitedChainPresAlg pres`, `IsRootStageAlg stage` (`Main/Cited`). `Main/Final`
  instantiates the outer program with `outerProg modelMain coordMain`; its `paper_theoremsMain` and
  `paperAlgorithmsMain_correct` take only `hSG` and the cited computations.
-/

namespace GaloisGroups.E2E

open Polynomial

/-- **The named programs of the paper.** -/
def paperAlgorithms (ord : OrderProg) (outer : ℕ → OuterProg) (red : ℕ → PrimProg → PrimProg)
    (sq : TowersField.SqTestProg) (pres : TowersField.ChainPresProg)
    (giantRel : NFData → NFPoly → GProg Bool) : PaperAlgorithms where
  algA := algAWith ord
  algA3 := algA3Main
  algA4 := algA4With outer
  red12 := red
  prog13 := TowersField.prop13Prog
  check13 := TowersField.check13 pres giantRel
  thmB := TowersField.thmBProg sq

/-- **Theorem A** for `algAWith ord`. -/
theorem algAWith_theoremAFor {ord : OrderProg} (hord : IsOrderAlg ord) :
    TheoremAFor (algAWith ord) := fun _ hO =>
  ⟨fun hLit hAut f hf => algAWith_correct hord hO hLit hAut f hf, fun hA => algAWith_cost hord hO hA⟩

/-- **Theorem 1.1** for `algAWith ord`. -/
theorem algAWith_theorem11For {ord : OrderProg} (hord : IsOrderAlg ord) :
    Theorem11For (algAWith ord) :=
  ⟨⟨algAWith_theoremAFor hord, algAWith_theorem11Costs hord⟩, five_pow_le_card⟩

/-- **All algorithmic statements of the paper hold for the named programs.** -/
theorem paperAlgorithms_correct {ord : OrderProg} {outer : ℕ → OuterProg}
    {red : ℕ → PrimProg → PrimProg} {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg}
    {giantRel : NFData → NFPoly → GProg Bool} (hord : IsOrderAlg ord) (houter : IsOuterAlgA4 outer)
    (hred : IsProp12Alg red) (hsq : TowersField.IsSqTestAlg sq)
    (hpres : TowersField.IsChainPresAlg pres) (hgr : IsGiantTestRelAlg giantRel) :
    (paperAlgorithms ord outer red sq pres giantRel).Correct :=
  ⟨algAWith_theorem11For hord, algA3Main_correct, algA4With_isTheoremA4Alg houter, hred,
    prop13_main hpres hgr, theoremBFor_main hsq⟩

/-- **The statements of `Statements.lean`** for the algorithmic theorems. -/
theorem paper_statements {ord : OrderProg} {outer : ℕ → OuterProg}
    {red : ℕ → PrimProg → PrimProg} {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg}
    {giantRel : NFData → NFPoly → GProg Bool} (hord : IsOrderAlg ord) (houter : IsOuterAlgA4 outer)
    (hred : IsProp12Alg red) (hsq : TowersField.IsSqTestAlg sq)
    (hpres : TowersField.IsChainPresAlg pres) (hgr : IsGiantTestRelAlg giantRel) :
    TheoremA ∧ Theorem11 ∧ TheoremA3 ∧ TheoremA4 ∧ Prop12 ∧ Prop13 ∧ TheoremB :=
  PaperAlgorithms.statements (paperAlgorithms_correct hord houter hred hsq hpres hgr) sizeHyp

/-- **The final statements**: the algorithmic theorems, Theorem 6.4 and Theorem C2. -/
theorem paper_theorems {ord : OrderProg} {outer : ℕ → OuterProg}
    {red : ℕ → PrimProg → PrimProg} {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg}
    {giantRel : NFData → NFPoly → GProg Bool} (hord : IsOrderAlg ord) (houter : IsOuterAlgA4 outer)
    (hred : IsProp12Alg red) (hsq : TowersField.IsSqTestAlg sq)
    (hpres : TowersField.IsChainPresAlg pres) (hgr : IsGiantTestRelAlg giantRel) :
    (TheoremA ∧ Theorem11 ∧ TheoremA3 ∧ TheoremA4 ∧ Prop12 ∧ Prop13 ∧ TheoremB) ∧
      Theorem64 ∧ TheoremC2 :=
  ⟨paper_statements hord houter hred hsq hpres hgr, theorem64, theoremC2⟩

/-- **The Schreier–Sims program meets `IsOrderAlg`.** -/
theorem isOrderAlg_groupOrderP : IsOrderAlg groupOrderP :=
  ⟨fun O n gens => run_groupOrderP O n gens, fun _ hO => cost_groupOrderP hO⟩

/-- **The program of Theorem A and Theorem 1.1**, with the Schreier–Sims order computation.

Uncharged local steps: those of `algAWith` and `groupOrderP`. -/
def algAMain : (f : ℤ[X]) → GProg (AOut f.natDegree) := algAWith groupOrderP

/-- **The named programs of the paper**, with `ord := groupOrderP`. -/
def paperAlgorithmsMain (outer : ℕ → OuterProg) (red : ℕ → PrimProg → PrimProg)
    (sq : TowersField.SqTestProg) (pres : TowersField.ChainPresProg)
    (giantRel : NFData → NFPoly → GProg Bool) : PaperAlgorithms :=
  paperAlgorithms groupOrderP outer red sq pres giantRel

/-- **All algorithmic statements of the paper** for `paperAlgorithmsMain`, for a general outer
program and reduction. -/
theorem paperAlgorithmsMain_correct_generic {outer : ℕ → OuterProg} {red : ℕ → PrimProg → PrimProg}
    {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg}
    {giantRel : NFData → NFPoly → GProg Bool} (houter : IsOuterAlgA4 outer)
    (hred : IsProp12Alg red) (hsq : TowersField.IsSqTestAlg sq)
    (hpres : TowersField.IsChainPresAlg pres) (hgr : IsGiantTestRelAlg giantRel) :
    (paperAlgorithmsMain outer red sq pres giantRel).Correct :=
  paperAlgorithms_correct isOrderAlg_groupOrderP houter hred hsq hpres hgr

/-- **The final statements** with `ord := groupOrderP`, for a general outer program and reduction. -/
theorem paper_theoremsMain_generic {outer : ℕ → OuterProg} {red : ℕ → PrimProg → PrimProg}
    {sq : TowersField.SqTestProg} {pres : TowersField.ChainPresProg}
    {giantRel : NFData → NFPoly → GProg Bool} (houter : IsOuterAlgA4 outer)
    (hred : IsProp12Alg red) (hsq : TowersField.IsSqTestAlg sq)
    (hpres : TowersField.IsChainPresAlg pres) (hgr : IsGiantTestRelAlg giantRel) :
    (TheoremA ∧ Theorem11 ∧ TheoremA3 ∧ TheoremA4 ∧ Prop12 ∧ Prop13 ∧ TheoremB) ∧
      Theorem64 ∧ TheoremC2 :=
  paper_theorems isOrderAlg_groupOrderP houter hred hsq hpres hgr

/-- **The named programs of the paper**, with `ord := groupOrderP`, `red := red12` and
`giantRel := giantRelP stage`. -/
def paperAlgorithmsFinal (outer : ℕ → OuterProg) (sq : TowersField.SqTestProg)
    (pres : TowersField.ChainPresProg) (stage : RootStageProg) : PaperAlgorithms :=
  paperAlgorithmsMain outer NumberTheoryProg.red12 sq pres (giantRelP stage)

/-- **All algorithmic statements of the paper** for `paperAlgorithmsFinal`. -/
theorem paperAlgorithmsFinal_correct {outer : ℕ → OuterProg} {sq : TowersField.SqTestProg}
    {pres : TowersField.ChainPresProg} {stage : RootStageProg}
    (houter : IsOuterAlgA4 outer) (hsq : CitedSqTestAlg sq)
    (hpres : CitedChainPresAlg pres) (hstage : IsRootStageAlg stage) :
    (paperAlgorithmsFinal outer sq pres stage).Correct :=
  paperAlgorithmsMain_correct_generic houter NumberTheoryProg.isProp12Alg_red12 hsq hpres
    (giantRel_isAlg hstage)

/-- **The final statements** with `ord := groupOrderP`, `red := red12` and the relative giant test
`giantRelP stage`. -/
theorem paper_theoremsFinal {outer : ℕ → OuterProg} {sq : TowersField.SqTestProg}
    {pres : TowersField.ChainPresProg} {stage : RootStageProg}
    (houter : IsOuterAlgA4 outer) (hsq : CitedSqTestAlg sq)
    (hpres : CitedChainPresAlg pres) (hstage : IsRootStageAlg stage) :
    (TheoremA ∧ Theorem11 ∧ TheoremA3 ∧ TheoremA4 ∧ Prop12 ∧ Prop13 ∧ TheoremB) ∧
      Theorem64 ∧ TheoremC2 :=
  paper_theoremsMain_generic houter NumberTheoryProg.isProp12Alg_red12 hsq hpres
    (giantRel_isAlg hstage)

end GaloisGroups.E2E