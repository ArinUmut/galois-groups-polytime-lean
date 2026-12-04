import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Arena
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamQRHFree
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamYSep
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep

/-!
# `ComplexA4Bridge` (`TheoremA4` complex-label bridge barrel)

Re-exports the complete `ComplexA4Bridge` stack for `TheoremA4` recognition subfamilies:
* `DispatchAlpha0`: `MaxPrimePowDiv`, `isNormalFamPB`, five-way `dispatchBranch`, `recogMainTripleP`, `mkAlpha0NF`;
* `P1Arena`: computable `cyclotomicZ` and append-only shared `SLPArena`;
* `P1Vandermonde`: Sylvester–Berkowitz resultant `p1ResSLP`, Vandermonde curves `vdmCurveAt`, and `p1OuterP`;
* `FamQRHFree`: bounded BFS `cosetsP`, relative resolvent solver `solveViaAlpha0P`, and `cyclicPolyProdSLP`;
* `FamYSep`: QRH-free Family `(Y)` (`q ≥ 3`) separator and solver `famYSepP`;
* `FamLSep`: QRH-free Family `(L)` (`a ≥ 3, q ≥ 3`) separator `famLSepP` and affine bridge `complexA4BridgeAffQRHFreeP`.
-/

set_option autoImplicit false
