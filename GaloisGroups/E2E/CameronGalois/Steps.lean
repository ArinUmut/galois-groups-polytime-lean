import Mathlib
import GaloisGroups.E2E.Interface.Contracts2

/-!
# Step specifications used by Algorithm 3.7

The step specifications requested by this package (labelled resolvents of `G`-stable families of
expressions, and Landau's algorithm on labelled roots of separable polynomials) are part of the
revised interface: `ApproxLabels`, `IsLabelledResolventAlg` and `IsLandauLabSepAlg` in
`E2E.Interface.Contracts2`, with expressions given as straight-line programs and measured by
`size + deg`. This module keeps its name so that the package's imports are unchanged.
-/
