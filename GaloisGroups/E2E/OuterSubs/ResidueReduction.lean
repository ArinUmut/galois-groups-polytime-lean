import GaloisGroups.E2E.OuterSubs.ResidueOrbit

/-!
# The corrected residue orbit reduction

`Targets.lean` states `ResidueOrbitReduction t` with the blocks `Coord.residueBlocksT`. That definition
evaluates `evalMod`, which (contrary to its docstring) reverses the coefficient list and so tests the
*reciprocal* polynomial of each factor; the statement is false for it (see `NOTES_C.md`: the example
`f = X^3 - 3X + 1`, `p = 17`, `c = 2` puts all six tuples in one residue block).

This file states and proves the corrected form, with `residueBlocksTC` (the unreversed evaluation
`evalModC`) and the standard hypothesis `Level0Spec O` on the oracle:

* `ResidueOrbitReductionC t`: the residue blocks of the tuple values are carried to the complex orbit
  blocks of `tupleOrbP` by `relab ℓ' ℓ`;
* `residueOrbitReductionC3`, `residueOrbitReductionC4`: the instances `t = 3` and `t = 4`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg

/-- **(C) Residue orbit reduction, corrected evaluation.** The residue orbit blocks of `t`-tuples,
computed from the factors `F` of the integer tuple resolvent at the residue roots `R` with the
unreversed evaluation `evalModC`, are carried to the complex orbit blocks of `tupleOrbP` by
`relab ℓ' ℓ`. -/
def ResidueOrbitReductionC (t : ℕ) : Prop :=
  ∀ (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (p : ℕ) [Fact p.Prime] (m : ℤ[X]) (R : List ℤ[X])
    (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
    Level0Spec O →
    GoodInput f a ℓ → ResRootsOK f p m R → ¬ (p : ℤ) ∣ f.discr →
    ResidueCompatible ℓ' φ (fun i =>
      AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
    ∀ (c : ℕ), ((candsP f a t).run O).find? (fun q => q.2) = some (c, true) →
    Function.Injective (fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) →
    ∀ (Rc : ℤ[X]) (F : List ℤ[X]),
      (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc →
      (factorQP Rc).run O = F → ¬ (p : ℤ) ∣ Rc.discr →
      structureOKT t f.natDegree ((tupleOrbP f a t).run O)
        (residueBlocksTC t f.natDegree p (modBE p m) c R F) (relab ℓ' ℓ) = true

/-- **(C) for `3`-tuples, corrected evaluation.** -/
theorem residueOrbitReductionC3 : ResidueOrbitReductionC 3 := by
  intro O f a ℓ p _ m R φ ℓ' hO hg hR hd hcomp c hc hinj Rc F hRc hF hdR
  exact structureOKT_residueBlocksTC hO hg hR hd hcomp 3 c hc hinj hRc hF hdR

/-- **(C) for `4`-tuples, corrected evaluation.** -/
theorem residueOrbitReductionC4 : ResidueOrbitReductionC 4 := by
  intro O f a ℓ p _ m R φ ℓ' hO hg hR hd hcomp c hc hinj Rc F hRc hF hdR
  exact structureOKT_residueBlocksTC hO hg hR hd hcomp 4 c hc hinj hRc hF hdR

end GaloisGroups.E2E.OuterSubs
