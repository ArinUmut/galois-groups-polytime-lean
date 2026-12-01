import GaloisGroups.E2E.OuterSubs.QCoordCCInst2

/-!
# Family (Q): the two reconstructed forms have the same Gram matrix

With the two symplectic families of differences `bC` (complex) and `bR` (residue), the coordinate
difference vectors `wC i = MC (Rv (bC i).1 + Rv (bC i).2)` and `wR i = MR (Rr (bR i).1 + Rr (bR i).2)`
are symplectic bases of the two coordinate spaces.  `gram_eq` is the crux of the two-side isometry:
the two families have the *same* Gram matrix, because both are the same `τ`-pattern (the pairing of
the differences is computed by `QF2.pqBf_spec`, which does not depend on the group).

The linear equivalence `wR i ↦ wC i` is then a symplectic isometry; its construction (from the two
bases) and the quadratic defect correction are the remaining proof steps.

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg

namespace QIso

open QBil QCoord QF2 QCC QCoordMap QPol QInst QInst2

variable {n d : ℕ} {ε : ℤ}

/-- **The two coordinate families have the same Gram matrix.** -/
theorem gram_eq
    {cpc cpr : Fin n → Fin n → Fin n → Fin n → Bool}
    {Rc Rr : Fin n → V2 d} {o : Fin n}
    (hRc : Function.Injective Rc) (hRr : Function.Injective Rr)
    (hcpC : ∀ a b e f : Fin n, cpc a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rc f = Rc a + Rc b + Rc e))
    (hcpR : ∀ a b e f : Fin n, cpr a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rr f = Rr a + Rr b + Rr e))
    (himgC : ∀ v : V2 d, (∃ x, Rc x = v) ↔ Q0 d v = cEps ε)
    (himgR : ∀ v : V2 d, (∃ x, Rr x = v) ↔ Q0 d v = cEps ε)
    {bC bR : Fin (2 * d) → Fin n × Fin n} {τ : Fin (2 * d) → Fin (2 * d)}
    (hsympC : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpc o) (bC i) (bC j) = if j = τ i then 1 else 0)
    (hsympR : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpr o) (bR i) (bR j) = if j = τ i then 1 else 0)
    (i j : Fin (2 * d)) :
    stdSympF2 d (Vp Rc (bC i)) (Vp Rc (bC j)) =
      stdSympF2 d (Vp Rr (bR i)) (Vp Rr (bR j)) := by
  simp only [Vp]
  rw [← pqBf_spec (R := Rc) (c := cEps ε) hRc hcpC himgC o (bC i) (bC j),
    ← pqBf_spec (R := Rr) (c := cEps ε) hRr hcpR himgR o (bR i) (bR j),
    hsympC i j, hsympR i j]

end QIso

end GaloisGroups.E2E.OuterSubs
