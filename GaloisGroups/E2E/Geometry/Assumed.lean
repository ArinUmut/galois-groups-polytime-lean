import GaloisGroups.E2E.Geometry.Families

/-!
# Results of WP-5 (classical groups) used by WP-6

WP-5 proves the facts about classical groups (plan §3.3: `ClassicalOrders`, `ClassicalTransitivity`,
`OuterQuotientSpec`). WP-0's `Contracts.lean` did not exist when WP-6 was written, so the exact forms
used here are stated below as `def … : Prop`; they enter WP-6's theorems as hypotheses, and at
integration each is replaced by (or derived from) the corresponding `Contracts` item. None of them is
a literature hypothesis: all are theorems about the groups of `ClassicalDefs`.

* `GammaLOrderBound` (`ClassicalOrders`): `|ΓL_a(q)| ≤ |GL_a(q)| · e` for `q = p^e`.
* `PGammaL2OrderBound` (`ClassicalOrders`): `|PΓL_2(q)| ≤ (q + 1) q (q - 1) e`.
* `HyperplanePointIso` (`hyperplane_action_iso`, D.10): the actions of `PSL_d(q) ≤ PΓL_d(q)` on
  hyperplanes and on points are permutation isomorphic.
* `SLTransIndepPairs` (`SL_transitive_independent_pairs`, D.12): for `a ≥ 3`, `SL_a(K)` is
  transitive on ordered pairs of linearly independent vectors.
* `PSLTransNoncollinear` (`PSL_transitive_noncollinear_triples`, D.12): for `d ≥ 3`, `PSL_d(K)` is
  transitive on ordered triples of non-collinear points.
* `SpTransPairs` (`Sp_orbits_pairs`, D.12, from Witt's theorem): `Sp(V, B)` is transitive on the
  ordered pairs `(u, w)` of linearly independent vectors with a given value `B u w`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

open scoped LinearAlgebra.Projectivization

/-- (WP-5, `ClassicalOrders`) `|ΓL_a(q)| ≤ |GL_a(q)| · e` for `q = p^e`, with
`|GL_a(q)| = ∏_{i<a} (q^a - q^i)`. -/
def GammaLOrderBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e a : ℕ), 1 ≤ e →
    Nat.card (GammaL (GaloisField p e) (Fin a → GaloisField p e)) ≤
      (∏ i ∈ Finset.range a, ((p ^ e) ^ a - (p ^ e) ^ i)) * e

/-- (WP-5, `ClassicalOrders`) `|PΓL_2(q)| ≤ (q + 1) q (q - 1) e` for `q = p^e`. -/
def PGammaL2OrderBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 1 ≤ e →
    Nat.card (PGammaL (GaloisField p e) (Fin 2 → GaloisField p e)) ≤
      (p ^ e + 1) * p ^ e * (p ^ e - 1) * e

/-- (WP-5, `hyperplane_action_iso`) For `d ≥ 3` the actions of `PSL_d(q)` and `PΓL_d(q)` on the
hyperplanes are permutation isomorphic to the actions on the points (through an inverse-transpose
automorphism). -/
def HyperplanePointIso : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e d : ℕ), 1 ≤ e → 3 ≤ d →
    ∃ θ : Hyp (GaloisField p e) (Fin d → GaloisField p e) ≃
        ℙ (GaloisField p e) (Fin d → GaloisField p e),
      tr θ (PSLhyp (GaloisField p e) (Fin d → GaloisField p e)) =
          PSL (GaloisField p e) (Fin d → GaloisField p e) ∧
        tr θ (PGammaLhyp (GaloisField p e) (Fin d → GaloisField p e)) =
          PGammaL (GaloisField p e) (Fin d → GaloisField p e)

/-- (WP-5, `SL_transitive_independent_pairs`) For `a ≥ 3`, `SL_a(K)` is transitive on ordered
pairs of linearly independent vectors. -/
def SLTransIndepPairs : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (a : ℕ), 3 ≤ a →
    ∀ u₁ u₂ w₁ w₂ : Fin a → K, LinearIndependent K ![u₁, u₂] → LinearIndependent K ![w₁, w₂] →
      ∃ g ∈ SLV K (Fin a → K), g u₁ = w₁ ∧ g u₂ = w₂

/-- (WP-5, `PSL_transitive_noncollinear_triples`) For `d ≥ 3`, `PSL_d(K)` is transitive on
ordered triples of non-collinear points. -/
def PSLTransNoncollinear : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (d : ℕ), 3 ≤ d →
    ∀ a b c a' b' c' : ℙ K (Fin d → K), a ≠ b → ¬ OnLine a b c → a' ≠ b' → ¬ OnLine a' b' c' →
      ∃ g ∈ PSL K (Fin d → K), g a = a' ∧ g b = b' ∧ g c = c'

/-- (WP-5, `Sp_orbits_pairs`, from Witt's theorem) For a nondegenerate alternating form `B`, the
group `Sp(V, B)` is transitive on the ordered pairs `(u, w)` of linearly independent vectors with a
prescribed value `B u w`. -/
def SpTransPairs : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (m : ℕ) (B : LinearMap.BilinForm K (Fin m → K)),
    B.IsAlt → B.Nondegenerate →
    ∀ u w u' w' : Fin m → K, LinearIndependent K ![u, w] → LinearIndependent K ![u', w'] →
      B u w = B u' w' → ∃ g ∈ Sp K (Fin m → K) B, g u = u' ∧ g w = w'

end GaloisGroups.E2E.Geometry
