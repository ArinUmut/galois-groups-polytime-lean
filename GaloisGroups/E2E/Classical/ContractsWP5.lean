import Mathlib
import GaloisGroups.E2E.Interface.Contracts
import GaloisGroups.E2E.Classical.Orders
import GaloisGroups.E2E.Classical.Transitivity
import GaloisGroups.E2E.Classical.OuterQuotient
import GaloisGroups.E2E.Classical.ElementOrders
import GaloisGroups.E2E.Classical.QuadFormsAction

/-!
# The WP-5 contracts of `E2E.Interface.Contracts`

* `classicalOrders : ClassicalOrders`, `elementOrderBound : ElementOrderBound` and
  `quadFormFacts : QuadFormFacts` (in `QuadFormsAction`) prove the contracts as stated.
* `ClassicalTransitivity` and `OuterQuotientSpec` hold with `3 ≤ a` in the second clause of the
  first and `2 ≤ a` in family (L) of the second; these are `ClassicalTransitivity'` and
  `OuterQuotientSpec'` below, proved as `classicalTransitivity'` and `outerQuotientSpec'`. For
  `a = 2`, `q ≥ 3`, `SL_2(q)` does not map `(e₁, e₂)` to `(e₁, c e₂)` with `c ≠ 1`; for `a = 1`,
  `[AΓL_1(4) : ASL_1(4)] = 6 > 4`. The paper uses `a ≥ 3` in family (L) and `a ≥ 2` in (Y).
-/

namespace GaloisGroups.E2E

open Equiv

open scoped LinearAlgebra.Projectivization

theorem classicalOrders : ClassicalOrders := fun p _ e d he hd => classicalOrders_proof p e he d hd

theorem elementOrderBound : ElementOrderBound := fun p _ e he => elementOrderBound_proof p e he

/-- `ClassicalTransitivity` with `3 ≤ a` in the clause on independent pairs. -/
def ClassicalTransitivity' : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 1 ≤ e →
    (∀ d : ℕ, 3 ≤ d → ∀ x y z x' y' z' : ℙ (GaloisField p e) (Fin d → GaloisField p e),
      x ≠ y → ¬ OnLine x y z → x' ≠ y' → ¬ OnLine x' y' z' →
        ∃ g ∈ PSL (GaloisField p e) (Fin d → GaloisField p e), g x = x' ∧ g y = y' ∧ g z = z') ∧
    (∀ a : ℕ, 3 ≤ a → ∀ u v u' v' : Fin a → GaloisField p e,
      LinearIndependent (GaloisField p e) ![u, v] → LinearIndependent (GaloisField p e) ![u', v'] →
        ∃ g ∈ SLV (GaloisField p e) (Fin a → GaloisField p e), g u = u' ∧ g v = v')

theorem classicalTransitivity' : ClassicalTransitivity' := fun p _ e _ =>
  ⟨fun _ _ _ _ _ _ _ _ hxy hz hxy' hz' => PSL_transitive_noncollinear_triples hxy hz hxy' hz',
    fun a ha u v u' v' huv huv' => SL_transitive_independent_pairs a ha u v u' v' huv huv'⟩

/-- `OuterQuotientSpec` with `2 ≤ a` in family (L). -/
def OuterQuotientSpec' : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 1 ≤ e →
    (∀ d : ℕ, 2 ≤ d →
      ((PSL (GaloisField p e) (Fin d → GaloisField p e)).subgroupOf
          (PGammaL (GaloisField p e) (Fin d → GaloisField p e))).Normal ∧
      (∃ k, Subgroup.derivedSeries (PGammaL (GaloisField p e) (Fin d → GaloisField p e)) k ≤
        (PSL (GaloisField p e) (Fin d → GaloisField p e)).subgroupOf
          (PGammaL (GaloisField p e) (Fin d → GaloisField p e))) ∧
      ((PSL (GaloisField p e) (Fin d → GaloisField p e)).subgroupOf
          (PGammaL (GaloisField p e) (Fin d → GaloisField p e))).index * (p ^ e - 1) ≤
        (p ^ e) ^ d - 1) ∧
    (∀ a : ℕ, 2 ≤ a →
      ((ASL (GaloisField p e) (Fin a → GaloisField p e)).subgroupOf
          (AGammaL (GaloisField p e) (Fin a → GaloisField p e))).Normal ∧
      (∃ k, Subgroup.derivedSeries (AGammaL (GaloisField p e) (Fin a → GaloisField p e)) k ≤
        (ASL (GaloisField p e) (Fin a → GaloisField p e)).subgroupOf
          (AGammaL (GaloisField p e) (Fin a → GaloisField p e))) ∧
      ((ASL (GaloisField p e) (Fin a → GaloisField p e)).subgroupOf
          (AGammaL (GaloisField p e) (Fin a → GaloisField p e))).index ≤ (p ^ e) ^ a)

theorem outerQuotientSpec' : OuterQuotientSpec' := fun p _ e he => outerQuotient_proof p e he

/-- The contract ClassicalTransitivity of the interface, which states the bounds of ClassicalTransitivity'. -/
theorem classicalTransitivity : ClassicalTransitivity := classicalTransitivity'

/-- The contract OuterQuotientSpec of the interface, which states the bounds of OuterQuotientSpec'. -/
theorem outerQuotientSpec : OuterQuotientSpec := outerQuotientSpec'

end GaloisGroups.E2E
