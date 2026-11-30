import Mathlib
import GaloisGroups.E2E.TowersField.ThmBProg
import GaloisGroups.E2E.TowersField.Prop13Prog

/-!
# Theorem B and Proposition 1.3

The programs are WP-8b's: `thmBProg sq` (Theorem B (b), six square tests through the subroutine
`sq`), `prop13Prog` (Landau with `b = 2^{2C(k+1)}`) and `check13 pres giant` (the check of the chain
hypothesis through the layer presentations `pres` and the relative giant test `giant`). The
subroutines `sq`, `pres` and `giant` are parameters with the contracts `IsSqTestAlg`,
`IsChainPresAlg` and `IsGiantTestRelAlg` (see the report for their status).

* `theoremBFor_main`, `theoremB_main`: **`TheoremBFor (thmBProg sq)`** and `TheoremB`;
* `prop13_main`, `prop13_statement`: **`IsProp13Alg prop13Prog (check13 pres giant)`** and `Prop13`.
-/

namespace GaloisGroups.E2E

/-- **Theorem B** for the program `thmBProg sq`. -/
theorem theoremBFor_main {sq : TowersField.SqTestProg} (hsq : TowersField.IsSqTestAlg sq) :
    TheoremBFor (TowersField.thmBProg sq) :=
  TowersField.theoremBFor_thmBProg hsq

/-- **Theorem B** (`Statements.lean`). -/
theorem theoremB_main {sq : TowersField.SqTestProg} (hsq : TowersField.IsSqTestAlg sq) : TheoremB :=
  theoremB_of (theoremBFor_main hsq) sizeHyp

/-- **Proposition 1.3** for the programs `prop13Prog` and `check13 pres giant`. -/
theorem prop13_main {pres : TowersField.ChainPresProg} {giant : NFData → NFPoly → GProg Bool}
    (hP : TowersField.IsChainPresAlg pres) (hG : IsGiantTestRelAlg giant) :
    IsProp13Alg TowersField.prop13Prog (TowersField.check13 pres giant) :=
  TowersField.prop13_isProp13Alg hP hG

/-- **Proposition 1.3** (`Statements.lean`). -/
theorem prop13_statement {pres : TowersField.ChainPresProg} {giant : NFData → NFPoly → GProg Bool}
    (hP : TowersField.IsChainPresAlg pres) (hG : IsGiantTestRelAlg giant) : Prop13 :=
  prop13_of (prop13_main hP hG) sizeHyp

end GaloisGroups.E2E
