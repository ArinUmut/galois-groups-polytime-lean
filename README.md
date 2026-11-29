# Galois groups of integer polynomials — Lean formalization

[![Lean CI](https://github.com/ArinUmut/galois-groups-polytime-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/ArinUmut/galois-groups-polytime-lean/actions/workflows/lean_action_ci.yml)

This repository contains the Lean 4 / Mathlib formalization that accompanies the paper

> Arin Umut Güneş, *Computing primitive Galois groups in quasi-polynomial time*, 2026.

## Results of the paper

Let `f ∈ ℤ[x]` be irreducible of degree `n` and bit size `s`, with Galois group `G`. The paper gives a
deterministic algorithm that decides whether `G` is primitive and, if it is, outputs `G` as a
permutation group on explicitly labelled roots:

| class of `G` | running time | assumptions |
|---|---|---|
| `G ⊇ Aₙ` | `poly(n, s)` | CFSG (Landau) |
| 3-transitive (includes `AGL_d(2)`, of order `n^{log₂ n + O(1)}`) | `poly(n, s)` | CFSG |
| 2-transitive | `poly(n, s)` | CFSG, QRH |
| socle `A_m^r` in product action | `poly(n, s, 2^r r!)` | CFSG |
| every primitive `G` | `n^{O(log n)} · poly(s)` | CFSG |

Here QRH is a zero-free half-plane `Re s > 1 − δ` for Dedekind zeta functions. It is implied by GRH and
was proved by Cureton and Thorner with `δ = 1/32`.

The paper also shows the following:

- A polynomial-time algorithm for all primitive Galois groups would compute every Galois group of
  degree `k` in time `2^{O(k)} · poly(s)`.
- For quadratic towers it gives a square test for maximality (Lemma S), a descent lemma (Lemma H90)
  and a weight bound for local methods (Proposition W).
- It determines the Kummer relation modules over giant tops (Theorem B).
- It gives a single-prime certificate in prime degree (Theorem C2).

## What is formalized

The Lean development verifies the group-theoretic and combinatorial cores of these results, and the
control flow of the algorithms. The number-theoretic subroutines and the classification theorems enter
as explicit hypotheses (`Prop`s), never as axioms. The subroutines are factorization over number
fields, Landau's splitting-field algorithm and effective Chebotarev bounds.

| File | Paper | Main results |
|---|---|---|
| [`ControlFlow.lean`](GaloisGroups/ControlFlow.lean) | Theorems A, A4 | `algA_correct`, `algA4_correct`: the algorithms return the Galois group. `quasipoly_bound`: `n^(1+⌊log₂ n⌋) ≤ 2^((⌊log₂ n⌋+1)²)` |
| [`RookCliques.lean`](GaloisGroups/RookCliques.lean) | Theorem A, product structure | `maximal_clique_iff`: the maximal cliques of `K_m □ K_m` are its rows and columns. `rook3_self_complementary`, `rook3_ambiguous` |
| [`CartesianPower.lean`](GaloisGroups/CartesianPower.lean) | Theorem A, product structure | `power_clique_line`, `power_maxClique_lift`: for `r ≠ 0`, the maximal cliques of `G^{□r}` are the lifts of maximal cliques of `G` along coordinate lines |
| [`JohnsonCliques.lean`](GaloisGroups/JohnsonCliques.lean) | Theorem A, Lemma 3.2 | `common_neighbour_cases`, `star_part_adj`, `top_part_adj`, `star_top_not_adj`: the common neighbourhood of an edge of `J(m,k)` is two cliques with no edges between them. `star_inter`: two stars meet in at most one vertex |
| [`LinkingTest.lean`](GaloisGroups/LinkingTest.lean) | Theorem A, Lemma 3.5 | `centralizer_alternating_trivial` (`m ≥ 4`), `linked_components_conj`, `linked_fixes`: linked coordinates are detected by a fixed point |
| [`PlaneAffine.lean`](GaloisGroups/PlaneAffine.lean) | Theorem A3 | `affine_of_plane_map`: a permutation of an `𝔽₂`-space that preserves `(x, y, z) ↦ x + y + z` is affine |
| [`A3Correct.lean`](GaloisGroups/A3Correct.lean) | Theorem A3 | `a3_checks_imply_affine`, `AGL_completion` (in `AGL(V)` the stabilizer of three points fixes exactly `x + y + z`), `a3_output_eq` |
| [`QuadraticForms.lean`](GaloisGroups/QuadraticForms.lean) | Theorem A4, family (Q) | `card_zeros_shift` (the Arf invariant changes by `Q v`), `completion_iff`, `basepoint_free` |
| [`OuterPart.lean`](GaloisGroups/OuterPart.lean) | Lemma 3.6, Proposition 4.10 | `eq_comap_map_of_ker_le`: `G = π⁻¹(π G)`. `eq_inf_ker_sup_zpowers`: `G = (G ∩ ker ψ) ⊔ ⟨σ₀⟩` |
| [`ResolventPoint.lean`](GaloisGroups/ResolventPoint.lean) | Lemma 2.5 | `exists_nat_not_root`, `exists_injective_eval`: a separating integer for the resolvent exists |
| [`Subdirect.lean`](GaloisGroups/Subdirect.lean) | Lemma 2.8 | `subdirect_structure`: a subdirect product of copies of a nonabelian simple group is a product of diagonals |
| [`JohnsonPrime.lean`](GaloisGroups/JohnsonPrime.lean) | Lemma 2.9 (b) | `johnson_prime`: `J(m,k)` is prime for the Cartesian product |
| [`JohnsonOrbital.lean`](GaloisGroups/JohnsonOrbital.lean) | Lemma 3.1 | `top_transitive_of_isPreprimitive`, `exists_even_pair`, `exists_even_finset` |
| [`CertifySocle.lean`](GaloisGroups/CertifySocle.lean) | Lemma 3.5 | `alternating_le_of_normal`, `commutator_alternating`, `alternating_le_map_commutator` |
| [`ProjectiveGeometry.lean`](GaloisGroups/ProjectiveGeometry.lean) | Lemmas 4.6, 4.7 | `veblen_young`, `card_line`, `card_affine_line`; `isProjectiveTriple_iff_projective`: coordinatization over `𝔽₂` |
| [`ProductPrimitive.lean`](GaloisGroups/ProductPrimitive.lean) | Lemma 5.1 | `productAction_isPreprimitive`, `lemma51` |
| [`WOrbits.lean`](GaloisGroups/WOrbits.lean) | Proposition W | `W_same_orbits`: the two groups have the same orbits on `k`-tuples for `k < N/4` |
| [`TheoremBTests.lean`](GaloisGroups/TheoremBTests.lean) | Theorem B (b) | `theoremB_tests_determine` |
| [`PrimeDegreeAverage.lean`](GaloisGroups/PrimeDegreeAverage.lean) | Theorem C2 (3) | `sum_phi`, `orbits_three_le`, `sum_phi_ge` |
| [`LemmaS.lean`](GaloisGroups/LemmaS.lean) | Lemma S | `lemmaS`: a nonzero invariant subspace of the permutation module of a transitive 2-group contains the all-ones vector |
| [`H90Descent.lean`](GaloisGroups/H90Descent.lean) | Lemma H90 | `h90_identity`, `h90_square_class` |
| [`WeightLayer.lean`](GaloisGroups/WeightLayer.lean) | Proposition W | `layer_weight`: every relation of the critical layer has weight `2^r` |
| [`KummerLattice.lean`](GaloisGroups/KummerLattice.lean) | Theorem B | `invariant_lattice`, `symmetric_lattice`, `alternating_lattice`: the invariant subspaces are `0`, `⟨1⟩`, the even-weight space and everything |
| [`MultiQuadratic.lean`](GaloisGroups/MultiQuadratic.lean) | Section 6, Corollary 6.1 | `finrank_adjoin_range`: `[K(√δ₁, …, √δ_m) : K] = 2^(m − dim R)` for the relation module `R`; `exists_sq_mem_adjoin_range_iff`: square test in a multi-quadratic extension; `relationModule_ne_bot_iff`: for conjugates permuted by a transitive 2-group, `R ≠ 0` iff the norm is a square |
| [`ShaCyc.lean`](GaloisGroups/ShaCyc.lean) | Theorem 6.4 | `shaCycVanishes_of_cyclic`, `shaCycVanishes_of_elementary`: `Sha_cyc = 0` for cyclic groups and elementary abelian 2-groups; `not_shaCycVanishes_prod`: `Sha_cyc(C_{2^a} × C_{2^b}, 𝔽₂) ≠ 0` for `a ≥ 2`, `b ≥ 1`; `H2π_eq_zero_iff_isCoboundary2` relates the cocycles to Mathlib's `H²` |
| [`PrimeDegree.lean`](GaloisGroups/PrimeDegree.lean) | Theorem C2 | `galoisPrimeDegree` (Galois: a solvable transitive group of prime degree is conjugate into `AGL₁(p)`; proved, no CFSG) and its converse `isSolvable_iff_exists_conj_isAffine`; `certificate_not_solvable'`, `certificate_alternating'`, `phi_nonneg_and_pos_iff`. `exists_mem_two_le_fixCount_of_not_isSolvable` and `one_le_moment_of_not_isSolvable`: every non-solvable transitive group of prime degree contains a certificate element, and the average of `φ` over it is at least `1` (Theorem C2 (3), without Burnside's theorem). `eq_top_of_pow_isSwap`, `alternatingGroup_le_of_pow_isThreeCycle`: CFSG-free certificates of `G = S_p` and `A_p ≤ G` (Jordan) |

### Hypotheses

| Lean name | Content |
|---|---|
| `MarotiTrichotomy` | Maróti's theorem on the orders of primitive groups (CFSG) |
| `LandauSpec` | specification of Landau's bounded splitting-field algorithm |
| `TwoTransClassification`, `RecognitionSpec` | the CFSG list of 2-transitive groups, and soundness and completeness of the geometry-recovery branch |
| `AffineThreeTransitiveIsFull` | a 3-transitive group of affine maps of `𝔽₂^d` (`d ≥ 5`) is `AGL_d(2)` (Hering, CFSG) |
| `PrimeDegreeDichotomy` | a transitive group of prime degree `p` (`p` not projective, `p ∉ {11, 23}`) is solvable or contains `A_p` (CFSG); used only in Theorem C2 (2) |

## Building

The build needs [elan](https://github.com/leanprover/elan). It uses Lean `v4.36.0` and Mathlib
`v4.36.0`.

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

## Axioms

`CheckAxioms.lean` prints the axioms of 111 main theorems. Each of them depends only on `propext`,
`Classical.choice` and `Quot.sound`, and CI fails on any other axiom.

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Arin Umut Güneş.
