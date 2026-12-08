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
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingJoin
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingMulSize
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingCost
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingPartition
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingSocle
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBfs
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingField
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingM6
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingSound
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinking
import GaloisGroups.E2E.Primitive.WreathLift.HomMuP
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreTree
import GaloisGroups.E2E.Primitive.WreathLift.C2WreathExtract
import GaloisGroups.E2E.Primitive.WreathLift.Case2LiftBase
import GaloisGroups.E2E.Primitive.WreathLift.Case2Lift
import GaloisGroups.E2E.Primitive.WreathLift.SingleExpBase
import GaloisGroups.E2E.Primitive.WreathLift.SingleExp

/-!
# Wreath Lifting (`WreathLift`)

Thin barrel re-exporting the modular `WreathLift` development:
* `AlgebraicLemmas`, `GroupHelpers`, `NormalChain`, `LinearAndPolyHelpers`, `HomMuP`: wreath
  algebraic lemmas, BFS transversals and stabilizer chains, minimal normal chains, `𝔽_p`-linear
  algebra with number-field rounding, and elementary abelian character spaces;
* `TowerSetup*`: relative tower construction `buildTowerP`;
* `GiantCore*`, `GiantCoreTree`: the giant-core recursion `giantCoreRecP`, SLP assembly, and
  recursive block tree `giantCoreTreeP` with specifications and polynomial cost bounds;
* `GiantLinking*`: giant linking test `giantLinkingP` (`_sound`, `_complete`, `_cost`);
* `C2WreathExtract`, `Case2LiftBase`, `Case2Lift`, `SingleExpBase`, `SingleExp`: Case 1 `C₂ ≀ H`
  extraction, Case 2 normal-chain lifting for general primes `p`, and single-exponential / Cameron
  drivers `singleExpGalP`, `c2TopGalP`, `cameronWreathLiftP`, and `case2WreathLiftP`.
-/
