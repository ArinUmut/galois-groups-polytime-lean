import Mathlib
import GaloisGroups.E2E.Interface.Contracts

/-!
# Step specifications used by Algorithm 3.7 (requests for WP-1 contracts)

Algorithm 3.7 works with integer polynomials whose roots are integral expressions in the roots of
`f`: the coordinate polynomial `h` (roots `θ_{c,x}`), `∏_c (X - η_c)` and `U` (roots `u_{c,±}`).
To apply the orbit and Landau contracts to them, it needs approximations of their roots that label
the roots by the expressions. Two specifications are stated here in the form of
`E2E.Interface.Contracts`; both are routines of the algebraic–numerical core (B.6–B.8, B.12) and are
requested from WP-1.

* `LabelledResolventSpec` (B.6–B.8, Lemma 2.5): for a list of integral expressions `E_j` whose
  multiset of values is `G`-stable, decide whether the values are distinct, and if so return the
  integer polynomial `∏_j (X - E_j(α))` together with approximations labelling its roots by `j`.
  This extends `SymPolySpec` by the distinctness test and the labelling approximations, both
  obtained from the precision lemma (B.6) and error propagation (B.7).
* `LandauLabSepSpec` (Theorem 2.1 with B.12): `LandauLabSpec` for a monic polynomial that is
  separable over `ℚ` but not necessarily irreducible; [Len92, Theorem 3.2] is stated for separable
  polynomials (`LandauSpec'` of `Oracles.lean`), and `LandauLabSpec` restricts to irreducible ones
  through `GoodInput`. Algorithm 3.7 applies it to `U`, which may be reducible.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv

noncomputable section

/-- Approximations `b` label the values `v` (`b_i` strictly closer to `v_i` than to every other
`v_j`), as in `LabelledBy`. -/
def ApproxLabels {N : ℕ} (b : List (ℚ × ℚ)) (v : Fin N → ℂ) : Prop :=
  b.length = N ∧ ∀ i j : Fin N, i ≠ j →
    ‖toC (b.getD i (0, 0)) - v i‖ < ‖toC (b.getD i (0, 0)) - v j‖

/-- **Labelled resolvents** (B.6–B.8, Lemma 2.5; request to WP-1). For integral expressions
`E_0, …, E_{N-1}` in the labelled roots of `f` whose multiset of values is `G`-stable: the program
returns `none` iff two values coincide, and otherwise the integer polynomial `∏_j (X - E_j(α))` with
approximations labelling its roots by the indices `j`; the output size and the cost are polynomial
in the input size and the size of the expressions. -/
def LabelledResolventSpec : Prop :=
  ∃ prog : (f : ℤ[X]) → List (ℚ × ℚ) → (N : ℕ) → (Fin N → MvPolynomial (Fin f.natDegree) ℤ) →
      GProg (Option (ℤ[X] × List (ℚ × ℚ))),
    ∀ O : GOracle, Level0Spec O →
      (∀ f a ℓ (N : ℕ) (E : Fin N → MvPolynomial (Fin f.natDegree) ℤ), GoodInput f a ℓ →
        (∀ π ∈ GalLab f ℓ,
          (Finset.univ.val.map fun j => exprVal ℓ (MvPolynomial.rename π (E j))) =
            Finset.univ.val.map fun j => exprVal ℓ (E j)) →
        ((prog f a N E).run O = none ↔ ¬ Function.Injective fun j => exprVal ℓ (E j)) ∧
        ∀ H b, (prog f a N E).run O = some (H, b) →
          H.map (Int.castRingHom ℂ) = ∏ j, (X - C (exprVal ℓ (E j))) ∧
          ApproxLabels b fun j => exprVal ℓ (E j)) ∧
      ∃ K : ℕ,
        (∀ f a N E H b, (prog f a N E).run O = some (H, b) →
          polySize H + approxListSize b ≤
            K * (f.natDegree + inSize f a + N + ∑ j, mvSize (E j) + 2) ^ K) ∧
        ∀ f a N E, (prog f a N E).cost O ≤
          K * (f.natDegree + inSize f a + N + ∑ j, mvSize (E j) + 2) ^ K

/-- **Landau's algorithm on labelled roots of a separable polynomial** (Theorem 2.1 with B.12;
request to WP-1): `LandauLabSpec` with "`g` monic, separable over `ℚ`" in place of `GoodInput`. -/
def LandauLabSepSpec : Prop :=
  ∃ prog : (g : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (Option (List (Perm (Fin g.natDegree)))),
    ∀ O : GOracle, Level0Spec O →
      (∀ g a (ℓ : Labelling g) b, g.Monic → (fQ g).Separable → LabelledBy (fQ g) a ℓ → 1 ≤ b →
        (Nat.card (GalLab g ℓ) ≤ b →
          ∃ gens, (prog g a b).run O = some gens ∧ genGroup gens = GalLab g ℓ) ∧
        (b < Nat.card (GalLab g ℓ) → (prog g a b).run O = none)) ∧
      ∃ K : ℕ, ∀ g a b, (prog g a b).cost O ≤ K * (b + inSize g a + 2) ^ K

end

end GaloisGroups.E2E
