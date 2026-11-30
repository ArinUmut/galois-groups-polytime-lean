import Mathlib
import GaloisGroups.E2E.Geometry.RecognitionCorrect
import GaloisGroups.E2E.Classical.ContractsWP5
import GaloisGroups.E2E.Classical.QuadFormsAction
import GaloisGroups.E2E.Core.Orbits2
import GaloisGroups.E2E.Core.TupleOrb

/-!
# The recognition step of Theorem A4 (Propositions 4.5 and 4.8)

WP-6's `recogProg` with WP-1b's orbit programs `setOrbP` and `tupleOrbP` meets the interface's
contract `IsRecognitionAlg`. Its `RecAlg` with the answer-size predicate `AnsSizeBound` is
`IsRecognitionAlg` (the same body), and its hypotheses `OuterQuotientSpec` and `QuadFormFacts` are
WP-5's `outerQuotientSpec` and `quadFormFacts`. `SymplecticTransvectionsGenerate` ([Art57, Chapter III],
L†) is a hypothesis of the recognition, as in the interface.

* `recogMain`: the program;
* `isRecognitionAlg_recogMain`: **`IsRecognitionAlg recogMain`**;
* `recognitionSpec'_main`: **`RecognitionSpec'`**.
-/

namespace GaloisGroups.E2E

/-- **The recognition program** of Propositions 4.5 and 4.8: WP-6's `recogProg` on WP-1b's orbits of
`3`-sets and of `3`- and `4`-tuples.

Uncharged local steps: those of `recogLocal` (listed in its docstring). -/
def recogMain : RecognitionProg := Geometry.recogProg Core.setOrbP Core.tupleOrbP

/-- **`IsRecognitionAlg recogMain`** (Propositions 4.5 and 4.8), under
`SymplecticTransvectionsGenerate`. -/
theorem isRecognitionAlg_recogMain (hSG : SymplecticTransvectionsGenerate) :
    IsRecognitionAlg recogMain :=
  Geometry.recogProg_correct AnsSizeBound Core.setOrbP Core.tupleOrbP
    Core.setOrbP_isResolventOrbitsAlg Core.tupleOrbP_isResolventTupleOrbitsAlg outerQuotientSpec
    quadFormFacts hSG

/-- **`RecognitionSpec'`**, under `SymplecticTransvectionsGenerate`. -/
theorem recognitionSpec'_main (hSG : SymplecticTransvectionsGenerate) : RecognitionSpec' :=
  recognitionSpec'_of (isRecognitionAlg_recogMain hSG) sizeHyp

end GaloisGroups.E2E
