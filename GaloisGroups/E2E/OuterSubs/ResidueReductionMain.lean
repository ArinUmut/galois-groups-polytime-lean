import GaloisGroups.E2E.OuterSubs.Targets
import GaloisGroups.E2E.OuterSubs.ResidueReduction

/-!
# (C) for the programs: the corrected residue reduction proves the targets

After the repair of `evalMod` in `Coord.lean` (no reversal of the coefficient list),
`residueBlocksT` is `residueBlocksTC`, so the proved corrected statement gives
`ResidueOrbitReduction 3` and `ResidueOrbitReduction 4`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg

/-- (C) for `3`-tuples, with the repaired evaluation. -/
theorem residueOrbitReduction_main3 : ResidueOrbitReduction 3 := by
  intro O f a ℓ p _ m R φ ℓ' hO hg hR hd hcomp c hc hinj Rc F hRc hF hdR
  exact residueOrbitReductionC3 O f a ℓ p m R φ ℓ' hO hg hR hd hcomp c hc hinj Rc F hRc hF hdR

/-- (C) for `4`-tuples, with the repaired evaluation. -/
theorem residueOrbitReduction_main4 : ResidueOrbitReduction 4 := by
  intro O f a ℓ p _ m R φ ℓ' hO hg hR hd hcomp c hc hinj Rc F hRc hF hdR
  exact residueOrbitReductionC4 O f a ℓ p m R φ ℓ' hO hg hR hd hcomp c hc hinj Rc F hRc hF hdR

end GaloisGroups.E2E.OuterSubs
