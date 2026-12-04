import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.ChowThm
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.FrobQuadInv
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassCliques
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassDescent
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassGeom
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassStep
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.KSubCert
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.OuterHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.OuterQRHFree
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.OuterSep
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.ProjVerify
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.Recog
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.RecogHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.SimplexCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.SimplexEnum
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.SimplexHit
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.SimplexInv

/-!
# Family `F2.L` (`PSL_d(q)` on `k`-spaces)

Thin barrel module re-exporting the modular `F2.L` implementation under
`GaloisGroups.E2E.Primitive`:
* `F2LKSpace.ChowThm`: the Chow theorem for the Grassmannian incidence geometry;
* `F2LKSpace.FrobQuadInv`: Frobenius and quadratic invariants of `PSL_d(q)`-space actions;
* `F2LKSpace.Grass*`: Grassmannian cliques, descent, geometry and the recognition step;
* `F2LKSpace.KSubCert`: certification of the `k`-subspace action;
* `F2LKSpace.OuterHelpers`, `OuterSep`, `OuterQRHFree`: separation of the outer action and the
  QRH-free branch program `f2LBranchQRHFreeP` with `f2LBranchQRHFreeP_isASBranchQRHFreeAlg`;
* `F2LKSpace.ProjVerify`, `Recog`, `RecogHelpers`, `Simplex*`: projective verification and the
  simplex invariants used by the branch.
-/
