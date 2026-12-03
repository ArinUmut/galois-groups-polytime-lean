import GaloisGroups.E2E.Primitive.PhaseA_SD.DiagonalCore
import GaloisGroups.E2E.Primitive.PhaseA_SD.Geometry
import GaloisGroups.E2E.Primitive.PhaseA_SD.Recover
import GaloisGroups.E2E.Primitive.PhaseA_SD.RecoverComplete
import GaloisGroups.E2E.Primitive.PhaseA_SD.Aut
import GaloisGroups.E2E.Primitive.PhaseA_SD.Branch

/-!
# Simple Diagonal (`SD`) Branch (`PhaseA_SD`)

Thin barrel re-exporting the modular `PhaseA_SD` development:

* `GaloisGroups.E2E.Primitive.PhaseA_SD.DiagonalCore` — `DiagSpace`, `sdSocle`, `sdNormalCore`,
  `sdTop`, `sd_threshold_of_card_gt`, `sd_auto_normal_of_primitive`;
* `GaloisGroups.E2E.Primitive.PhaseA_SD.Geometry` — coordinate lines `sdLine`, collinearity graph
  `sdAdj`, `sdLine_eq_commonNeighbors`, `sd_aut_lines_eq_sdTop`, `sdOGenSet`, `sdFoliationSet`;
* `GaloisGroups.E2E.Primitive.PhaseA_SD.Recover` — computable `sdRelRecoverP`, `SDRecovery`,
  `SDGraphSpec`, `sdRelRecoverP_sound`, `sdRelRecoverP_cost`;
* `GaloisGroups.E2E.Primitive.PhaseA_SD.RecoverComplete` — `sdRelRecoverP_complete`;
* `GaloisGroups.E2E.Primitive.PhaseA_SD.Aut` — `SDAutData`, `sdAutP`, `sdAutP_spec`, `sdAutP_cost`,
  `sdPermFin`, `rightCoordStep`, `sdNormalCoreGens`, `sdOGenOfAut`, `sdFoliationList`;
* `GaloisGroups.E2E.Primitive.PhaseA_SD.Branch` — `sdQuotientReps`, `phaseASDProg`,
  `phaseASDProg_sound`, `phaseASDProg_complete`, `phaseASDProg_cost`, `phaseASDProg_isSDBranchAlg`.
-/