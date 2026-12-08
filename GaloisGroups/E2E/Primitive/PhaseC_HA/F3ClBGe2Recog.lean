import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundMain
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompStage3
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.ProofsCost

/-!
# `F3.cl b ≥ 2` Primitive Affine Recognizer (`PhaseC_HA/F3ClBGe2Recog.lean`)

Thin barrel re-exporting the modular `F3ClBGe2Recog` implementation under
`namespace GaloisGroups.E2E.Primitive.PhaseC_HA`:
* Data structures, predicates, and validity contract (`Defs.lean`: `C2FQFieldData`, `C2XType`,
  `C2PolarData`, `F3ClBGe2Model`, `IsF3ClBGe2Gal`, `IsF3ClBGe2QRHFreeGal`,
  `F3ClBGe2Model.Valid`).
* Computable recognizer (`Prog.lean`: `f3ClBGe2RecogP` and stage/check helpers).
* Soundness theorem (`SoundMain.lean`: `f3ClBGe2RecogP_sound`).
* Completeness theorem (`CompStage3.lean`: `f3ClBGe2RecogP_complete`).
* Polynomial cost theorem (`ProofsCost.lean`: `c2CheckC3SubfieldP_cost`, `f3ClBGe2RecogP_cost`).
-/
