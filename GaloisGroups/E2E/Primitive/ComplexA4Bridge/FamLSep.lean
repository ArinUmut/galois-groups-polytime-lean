import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.PhiGL
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.Geom
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.InvSLP
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.BoxScan
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.SolveL
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.Bridge

/-!
# Family `(L)` separator and QRH-free complex-label affine bridge (barrel)

Re-exports the modular Family `(L)` implementation and QRH-free affine bridge under
`GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep`:
* `PhiGL`: projective-line determinant homomorphism `phiGL = det` and character `chiZeta`;
* `Geom`: `4`-tuple geometric family `famLSet`/`famLFam`, punctured lines `lineReps`/`linePt`, and `powBase`;
* `InvSLP`: cyclic product `famLCycPoly`, resultant `famLFZ`, `SL_a(q)`-invariance, and `5`-box existence;
* `BoxScan`: `pairCheckAlpha0P`, `scan5Aux`, and `famLBoxScanP`;
* `SolveL`: `famLSepP`, `famLSepP_spec`, and `famLSepP_cost`;
* `Bridge`: `complexA4BridgeAffQRHFreeP`, soundness, completeness, cost, and `IsHABranchQRHFreeAlg`.
-/

set_option autoImplicit false
