import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.Model
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.GraphGeometry
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.NormAlt
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.Rigidity
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterSLP
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.SliceRecog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVBlocks
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcV
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.B1Recog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterEquiv
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.ModelBridge
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.B1Branch
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.BGe2Step
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.BGe2Tree
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.BGe2Recog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.BGe2Branch

set_option autoImplicit false

/-!
# Phase C `HA` `F3.alt` Barrel (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt`)

Re-exports the modular `F3.alt` implementation and proofs under
`GaloisGroups.E2E.Primitive.PhaseC_HA`:
* `reconSliceCore`, `reconPGe5B1`, `f3AltB1ModelP`, `f3AltBGe2ModelP`,
  `f3AltB1P`, `f3AltBGe2P`;
* `f3AltB1P_isHABranchQRHFreeAlg` and `f3AltBGe2P_isHABranchQRHFreeAlg`.
-/
