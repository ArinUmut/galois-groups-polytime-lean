import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Action
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Coord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.ArtinSchreier
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.SpAction
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.OrbitGeom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Setup
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.BranchCost
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Branch

/-!
# Family `G5` (`Sp_{2m}(2^f)` on `O^{±}(2m, 2^f)`, `q = 2^f ≥ 4`, `m ≥ 3`)

Thin barrel module re-exporting the modular `G5` implementation under
`GaloisGroups.E2E.Primitive`:
* `G5.Defs`: `edgeParaGraph`, `pairOrbGraph`, `isSelfPairedOrb2`, `isBaryParaOrb4`,
  `buildDomClasses`, `buildPerpRel`, `buildLineRel`, `SympSpaceData`, `buildSympSpaceData?`,
  `verifySympSpaceB`, `sympTransvOnM`, `frobOnM`, `liftPermViaInc?`, `tryG5SpaceP`,
  `tryG5PairP`, and `f2Q_G5BranchP`.
* `G5.Geom`: standard alternating form `stdSympEven`, `mem_gammaSp_of_preserves_perp`, and
  `psp_le_of_primitive_pgammaSp` (QRH-free via `ClassicalCertPart4.psp_cert_of_aschbacher`).
* `G5.Action`: `domClasses_invariant`, finite-field table reconstruction `FinF`, and
  `verifyFieldTableB_equiv`.
* `G5.Coord`: `VerifiedSympGeom`, `verifySympSpaceB_geom`, `buildSympSpaceData?_complete`,
  `sympTransvOnM_gen_PSp`, and `frobOnM_spec`.
* `G5.ArtinSchreier`: characteristic-2 Artin–Schreier trace `trAS`, quadratic-form action
  `OmegaEpsF` / `spOmegaF` / `gammaSpOmegaF` / `IsF2Q_G5`, and `q ≥ 4` 2-step connectivity.
* `G5.SpAction`: `Sp` transitivity on `OmegaEpsF`, `Q`-stabilizers, and Witt-extension actions.
* `G5.OrbitGeom`: `isPreprimitive_of_connected_pairOrbs`, `psp_pairOrb_connected`, and
  non-isotropic pair-orbit geometry on `OmegaEpsF`.
* `G5.Setup`: `g5_orbit_setup` (orbit existence, `isSelfPairedOrb2`/`isBaryParaOrb4`,
  `buildDomClasses` bijection to `PG(2m-1, 2^f)`, and `perp`/`line`/`PSp` recovery).
* `G5.BranchCost`: polynomial cost bound `f2Q_G5BranchP_cost`.
* `G5.Branch`: `f2Q_G5BranchP_sound`, `f2Q_G5BranchP_complete`, and
  `f2Q_G5BranchP_isASBranchQRHFreeAlg`.
-/
