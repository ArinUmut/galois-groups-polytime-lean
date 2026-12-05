import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Defs
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.BoseMesner
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Induction
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Bridge

/-!
# Shared even-characteristic orthogonal `K_{SN}` bridge

Thin barrel re-exporting the four modules of the shared orthogonal `K_{SN}` development:
* `Defs`: the data, program and evaluation contracts of `orth2fKSNBuildP` / `orth2fKSNDicksonSLPP`;
* `BoseMesner`: the Bose--Mesner eigenvalue and precision bounds;
* `Induction`: the Walsh/Fourier basis-independence and Schur-reduction algebra of Theorem 3.2;
* `Bridge`: the `O^-_6(2^f)` base data, the `O^+`/`O^-` witness reductions and the unified
  Dickson-SLP API.
-/
