import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Preds
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Descent
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ProjCoord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegRed
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Nondeg1Bounds
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarAmbientCtx
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarGeomSound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarCoordComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.AltFormComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Cost
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarAmbientComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Sound
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Eichler
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSDescentCore
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKJoinComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSDescentComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSBoundsSpU
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarGeomComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegBoundsSpU
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenBase
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.SingComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSBoundsOrth
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegBoundsOrth
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSCtx
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ActionCompleteTS
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSp
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSUAux
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSU
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenOrthAux
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenOrth
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ActionCompleteNK
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Complete

/-!
# Projective Polar-Space & Classical Point-Space Recognition (`PhaseD_AS.G4Recog`)

Thin barrel re-exporting all submodules of `GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog` under
namespace `GaloisGroups.E2E.Primitive`, including:
- Types & predicates: `G4Kind`, `G4ActionKind`, `g4Cutoff`, `G4Model`, `G4ModelValid`,
  `IsG4Instance`, `IsF2P_G4`, `IsF2P_G4_QRHFree`, `IsF2P_G4_ComplexPoly`,
  `isF2P_G4_of_qrhFree`, `isF2P_G4_of_complexPoly`.
- Computable programs: `polarGrassDescent`, `nKBlockCands`, `verifyProjPolarB`,
  `buildProjPolarData?`, `verifySingSpaceP`, `trySingCandP`, `g4RecogCandsP`, `g4RecogP`.
- Theorems: `g4RecogCandsP_{sound,complete,cost}`, `g4RecogP_{sound,complete,cost,size}`,
  `g4RecogP_complete_qrhFree`, `g4RecogP_complete_complexPoly`.
-/
