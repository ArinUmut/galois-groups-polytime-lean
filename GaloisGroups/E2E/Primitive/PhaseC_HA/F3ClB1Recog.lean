import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.FieldForms
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.Proofs

/-!
# `F3.cl b = 1` Primitive Affine Recognizer (`PhaseC_HA/F3ClB1Recog.lean`)

Thin barrel re-exporting the modular `F3ClB1Recog` implementation under
`namespace GaloisGroups.E2E.Primitive.PhaseC_HA`:
* Finite-field operations and bilinear/quadratic/Hermitian form solvers (`FieldForms.lean`:
  `FFOps`, `FFCarrier`, `quadFormOfMat`, `hermFormOfMat`, `solveOrthForm?`, `solveUnitaryForm?`,
  plus soundness and completeness theorems).
* Computable recognizer and model validity API (`Prog.lean`: `F3ClB1Kind`, `F3ClB1Model`,
  `VTrans`, `IsF3ClB1Gal`, `F3ClB1Model.Valid`, `F3ClB1Model.valid_implies_isF3ClB1Gal`,
  `valid_implies_isF3ClB1Gal`, `f3ClB1RecogP`).
* Main soundness, completeness, and polynomial-cost theorems (`Proofs.lean`:
  `f3ClB1RecogP_sound`, `f3ClB1RecogP_complete`, `f3ClB1RecogP_cost`).
-/
