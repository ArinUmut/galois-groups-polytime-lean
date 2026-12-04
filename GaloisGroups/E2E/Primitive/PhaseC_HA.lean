import GaloisGroups.E2E.Primitive.PhaseC_HA.SharedK0
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterBase

/-!
# Phase C: Affine (`HA`) Branches

Thin barrel re-exporting the modular `PhaseC_HA` development:
* `PhaseC_HA.SharedK0`: the shared `K₀`-anchored outer engine and tensor-partner lemmas;
* `PhaseC_HA.F3Alt`: the `F3.alt` branches `f3AltB1P` and `f3AltBGe2P`, with
  `f3AltB1P_isHABranchQRHFreeAlg` and `f3AltBGe2P_isHABranchQRHFreeAlg`;
* `PhaseC_HA.F3ClB1OuterBase`: the `F3.cl`, `b = 1` model recognition and outer core
  `f3ClB1OuterCoreP` together with the `Orth2fDicksonSpec` interface.
-/
