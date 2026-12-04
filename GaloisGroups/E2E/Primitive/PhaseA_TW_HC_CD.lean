import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebraBase
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebra
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductSetup
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.CDAlign

/-!
# Phase A: Twisted Wreath, Holomorph Compound, and Compound Diagonal (`TW`, `HC`, `CD`)

Thin barrel re-exporting the modular `PhaseA_TW_HC_CD` development:
* `ProductAlgebraBase`, `ProductAlgebra`: product-action algebra, Cartesian primality of `TW`/`HC`
  and `CD` factor graphs, and the `CoordTower` bridge;
* `ProductSetup`: slice-tower assembly `buildSliceTowerP`, candidate coarsening
  `coarsenCartCandsP`, and slice Landau comparison `sliceLandauCompP`;
* `CDAlign`: alignment data `CDAlignData` and the slice-recovery program `cdRecoverSlicesP`.
-/
