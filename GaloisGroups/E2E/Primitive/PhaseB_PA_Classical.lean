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

/-!
# Phase B: Product Action with Classical Components (`PA`)

Thin barrel re-exporting the modular `PhaseB_PA_Classical` development:
* `SetupCore`, `SetupLift`: shared `PA` setup, the `m^{10}` cutoff, and the quotient lift;
* `PSpInv`, `POmegaOddInv`: cross-ratio invariants for `PSp` and odd-characteristic `PΩ`;
* `AffineHeringBridge`: the affine `HA` component bridge;
* `POmega2fSetup`: the even-characteristic orthogonal `M_proj` setup.
-/
