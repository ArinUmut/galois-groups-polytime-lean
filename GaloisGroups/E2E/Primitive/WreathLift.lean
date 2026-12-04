import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.NormalChain
import GaloisGroups.E2E.Primitive.WreathLift.LinearAndPolyHelpers
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetupBase
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetupNode
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetupStep
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetup
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreHelpers
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSLP
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreDAG
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBSGS
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreStepAAndII
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCaseIII
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCaseIIISub
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCaseIIIVdm
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSpecBranches
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreRecSpec
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSpec
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCostHelpers
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCostCaseIII
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreCost

/-!
# Wreath Lifting (`WreathLift`)

Thin barrel re-exporting the modular `WreathLift` development:
* `AlgebraicLemmas`, `GroupHelpers`, `NormalChain`, `LinearAndPolyHelpers`: wreath algebraic lemmas,
  BFS transversals and stabilizer chains, minimal normal chains, and `𝔽_p`-linear algebra with
  number-field rounding;
* `TowerSetup*`: relative tower construction `buildTowerP`;
* `GiantCore*`: the giant-core recursion `giantCoreRecP`, its SLP assembly
  `giantCoreSLPBndP`/`giantCoreSLPP`, and their specifications and polynomial cost bounds.
-/
