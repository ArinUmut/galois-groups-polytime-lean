import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.F1
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace

/-!
# Phase D: Almost Simple (`AS`) Branches

Thin barrel re-exporting the modular `PhaseD_AS` development:
* `PhaseD_AS.CoreHelpers`: shared geometric and cost helpers (`algorithmGP`, `subsetFamilyResolventP`,
  the `G4`/`G5`/`G3` infrastructure lemmas);
* `PhaseD_AS.F1`: the `F1` branch program `f1BranchP` with
  `f1BranchP_isASBranchQRHFreeAlg`;
* `PhaseD_AS.G5`: the `G5` family (`Sp_{2m}(2^f)` on `O^{±}`) with
  `f2Q_G5BranchP_isASBranchQRHFreeAlg`;
* `PhaseD_AS.F2LKSpace`: the `F2.L` family (`PSL_d(q)` on `k`-spaces) with
  `f2LBranchQRHFreeP_isASBranchQRHFreeAlg`.
-/
