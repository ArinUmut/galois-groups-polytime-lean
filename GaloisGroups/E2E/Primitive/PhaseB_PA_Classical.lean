import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSpInv
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmegaOddInv
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupLift
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineHeringBridge
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmega2fSetup
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSLPSUFlagInv
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSLPSUBounded
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSLPSUQRHCompanion
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PSpPOmega
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineRecog
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineStepL0PartA
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineStepL0PartB
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineOuterInvs
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineLinkingL1L2
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineOmega2fAndMain
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PAProductCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmega2fBranch
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PAAffineC2Core
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PAAffineFull
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.PALargeOrderBranch

/-!
# Phase B: Product Action with Classical Components (`PA`)

Thin barrel re-exporting the modular `PhaseB_PA_Classical` development:
* `SetupCore`, `SetupLift`: shared `PA` setup, the `m^{10}` cutoff, and concrete `paWreathLiftOps`;
* `PSpInv`, `POmegaOddInv`, `PSpPOmega`, `PSLPSUFlagInv`, `PSLPSUBounded`, `PSLPSUQRHCompanion`:
  projective classical `PA` invariants and `m^{10}` bounded branch;
* `PAProductCore`: shared bounded-component `PA` product solver (`paProductSmallCompP`);
* `POmega2fSetup`, `POmega2fBranch`: `PA PΩ^ε_{2m₀}(2^f)` closure (`m₀ ≤ 4` and `Orth2fKSN` Case-2);
* `AffineHeringBridge`, `AffineRecog`, `AffineStepL0PartA`, `AffineStepL0PartB`, `AffineOuterInvs`,
  `AffineLinkingL1L2`, `AffineOmega2fAndMain`, `PAAffineC2Core`, `PAAffineFull`:
  `(n^8, n^9]` affine, concrete `AffineCompRecogSpec`, `C₂` linear imprimitivity (`AGL₁(5) ≀ S_l`),
  and Case-2 affine driver;
* `PALargeOrderBranch`: residual large-order `PA` (`NonstandardAS` / `M₁₁ ≀ S_r`, `d ≤ 8`
  classical, and `9 ≤ d` Case-2 dispatch).
-/
