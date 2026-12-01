import GaloisGroups.E2E.OuterSubs.QCoordIso

/-!
# Family (Q): the two symplectic families of differences

The coordinate difference families
`dC i = Vp Rc (bC i)` and `dR i = Vp Rr (bR i)`
are linearly independent (`indep_of_symp`) and have the same Gram matrix (`QIso.gram_eq`), so they
are symplectic bases of the two coordinate spaces and the map `dR i ↦ dC i` is a symplectic
isometry between the two reconstructed forms.

`symp_of_pqB` transports the `pqB`-pattern (the output of `QCoordBasis.gsBasis`) to the vector
pairing; `indep_of_symp` gives the linear independence.  The construction of the linear equivalence
from the two bases and the quadratic defect correction are the remaining steps.

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg

namespace QIso

open QBil QCoord QF2 QCC QCoordMap QPol QInst QInst2

variable {n d : ℕ} {ε : ℤ}

/-- **The `pqB`-pattern is the vector pairing.** -/
theorem symp_of_pqB {cp : Fin n → Fin n → Fin n → Fin n → Bool}
    {R : Fin n → V2 d} {o : Fin n}
    (hR : Function.Injective R)
    (hcp : ∀ a b e f : Fin n, cp a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ R f = R a + R b + R e))
    (himg : ∀ v : V2 d, (∃ x, R x = v) ↔ Q0 d v = cEps ε)
    {b : Fin (2 * d) → Fin n × Fin n} {τ : Fin (2 * d) → Fin (2 * d)}
    (hsymp : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cp o) (b i) (b j) = if j = τ i then 1 else 0) (i j : Fin (2 * d)) :
    stdSympF2 d (Vp R (b i)) (Vp R (b j)) = if j = τ i then 1 else 0 := by
  simp only [Vp]
  rw [← pqBf_spec hR hcp himg o (b i) (b j)]
  exact hsymp i j

/-- **The coordinate difference family is linearly independent.** -/
theorem indep_of_symp {R : Fin n → V2 d} {b : Fin (2 * d) → Fin n × Fin n}
    {τ : Fin (2 * d) → Fin (2 * d)} (hτ : ∀ i, τ (τ i) = i)
    (hsymp : ∀ i j : Fin (2 * d),
      stdSympF2 d (Vp R (b i)) (Vp R (b j)) = if j = τ i then 1 else 0) :
    LinearIndependent (ZMod 2) (fun i => Vp R (b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  exact congrFun (symp_indep (w := fun i => Vp R (b i)) (τ := τ) hτ hsymp c hc) i

end QIso

end GaloisGroups.E2E.OuterSubs
