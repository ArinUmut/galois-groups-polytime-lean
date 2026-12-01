# Galois groups of integer polynomials — Lean formalization

[![Lean CI](https://github.com/ArinUmut/galois-groups-polytime-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/ArinUmut/galois-groups-polytime-lean/actions/workflows/lean_action_ci.yml)

This repository contains the Lean 4 / Mathlib formalization that accompanies the paper

> Arin Umut Güneş, *Quasi-polynomial and polynomial-time algorithms for primitive Galois groups*, 2026.

## Results of the paper

Let `f ∈ ℤ[x]` be irreducible of degree `n` and bit size `s`, with Galois group `G`. The algorithms of
the paper are deterministic and output `G` by generators, as permutations of explicitly labelled roots.
The algorithm of Theorem A decides whether `G` is primitive and, if it is, computes `G`:

| class of `G` | running time | assumptions | paper |
|---|---|---|---|
| every primitive `G` | `n^{O(log n)} · poly(s)` | CFSG | Theorem A |
| `G ⊇ Aₙ` | `poly(n, s)` | CFSG | Theorem 1.1 (i), Landau |
| 3-transitive (includes `AGL_d(2)`, of order `n^{log₂ n + O(1)}`) | `poly(n, s)` | CFSG | Theorem 1.1 (ii), Theorem A3 |
| Cameron groups `A_m^r ≤ G ≤ S_m ≀ S_r` in product action, `m ≥ 5` | `poly(n, s, 2^r r!)` | CFSG | Theorem 1.1 (iii) |

A second algorithm, Theorem A4, decides whether `G` is 2-transitive and, if it is, computes `G` in time
`poly(n, s)`, assuming CFSG and QRH. In the cases of Proposition 4.9 it labels the roots `p₀`-adically,
for an explicit prime `p₀` of polynomial size.

QRH is the hypothesis that for some `δ > 0` the Dedekind zeta function of every number field has no
zero with `Re s > 1 − δ`. GRH implies it with `δ = 1/2`. Cureton and Thorner establish it with
`δ = 1/32` in a preprint, and their proof is formalized in Lean
([AxiomMath/DedekindZetaZeroFree](https://github.com/AxiomMath/DedekindZetaZeroFree)). Every result
of the paper that uses QRH states it as a hypothesis.

The paper also proves the following:

- Under QRH, a polynomial-time algorithm for all primitive Galois groups would compute every Galois
  group of degree `k` in time `2^{O(k)} · poly(s)` (Proposition 1.2).
- For quadratic towers: a square test for maximality based on Stoll's lemma (Lemma S, Corollary 6.1),
  a descent identity (Lemma H90), and pairs of towers of degree `N` that no Kummer relation of weight
  below `N/4` separates (Proposition W).
- Over a giant top, the order of the Galois group of a quadratic layer is computed in polynomial time
  (Theorem B).
- In prime degree, a single prime `q ∤ disc f` can certify that `G` is not solvable (Theorem C2).

## What is formalized

The Lean development proves every statement of the paper. The classification theorems and the
number-theoretic subroutines enter as explicit hypotheses (`Prop`s), never as axioms; the subroutines
are factorization over number fields, Landau's splitting-field algorithm and effective Chebotarev
bounds. Running times are proved in the oracle model. Section 7.2 of the paper describes the
development file by file.

| File | Paper | Main results |
|---|---|---|
| [`ControlFlow.lean`](GaloisGroups/ControlFlow.lean) | Theorems A, A4 | `algA_correct`, `algA4_correct`: the case analysis in the proofs of Theorems A and A4; with the correctness of each branch as a hypothesis, the algorithms return the Galois group. `quasipoly_bound`: `n^(1+⌊log₂ n⌋) ≤ 2^((⌊log₂ n⌋+1)²)` |
| [`RookCliques.lean`](GaloisGroups/RookCliques.lean) | Theorem A, product structure | `maximal_clique_iff`: the maximal cliques of `K_m □ K_m` are its rows and columns. `rook3_self_complementary`, `rook3_ambiguous` |
| [`CartesianPower.lean`](GaloisGroups/CartesianPower.lean) | Theorem A, product structure | `power_clique_line`, `power_maxClique_lift`: for `r ≠ 0`, the maximal cliques of `G^{□r}` are the lifts of maximal cliques of `G` along coordinate lines |
| [`JohnsonCliques.lean`](GaloisGroups/JohnsonCliques.lean) | Theorem A, Lemma 3.2 | `common_neighbour_cases`, `star_part_adj`, `top_part_adj`, `star_top_not_adj`: the common neighbourhood of an edge of `J(m,k)` is two cliques with no edges between them. `star_inter`: two stars meet in at most one vertex |
| [`LinkingTest.lean`](GaloisGroups/LinkingTest.lean) | Theorem A, Lemma 3.5 | `centralizer_alternating_trivial` (`m ≥ 4`), `linked_components_conj`, `linked_fixes`: linked coordinates are detected by a fixed point |
| [`PlaneAffine.lean`](GaloisGroups/PlaneAffine.lean) | Theorem A3 | `affine_of_plane_map`: a permutation of an `𝔽₂`-space that preserves `(x, y, z) ↦ x + y + z` is affine |
| [`A3Correct.lean`](GaloisGroups/A3Correct.lean) | Theorem A3 | `a3_checks_imply_affine`, `AGL_completion` (in `AGL(V)` the stabilizer of three points fixes exactly `x + y + z`), `a3_output_eq` |
| [`QuadraticForms.lean`](GaloisGroups/QuadraticForms.lean) | Theorem A4, family (Q) | `card_zeros_shift` (the Arf invariant changes by `Q v`), `completion_iff`, `basepoint_free` |
| [`OuterPart.lean`](GaloisGroups/OuterPart.lean) | Lemma 3.6, Proposition 4.9 | `eq_comap_map_of_ker_le`: `G = π⁻¹(π G)`. `eq_inf_ker_sup_zpowers`: `G = (G ∩ ker ψ) ⊔ ⟨σ₀⟩` |
| [`ResolventPoint.lean`](GaloisGroups/ResolventPoint.lean) | Lemma 2.5 | `exists_nat_not_root`, `exists_injective_eval`: a separating integer for the resolvent exists |
| [`Subdirect.lean`](GaloisGroups/Subdirect.lean) | Lemma 2.8 | `subdirect_structure`: a subdirect product of copies of a nonabelian simple group is a product of diagonals |
| [`JohnsonPrime.lean`](GaloisGroups/JohnsonPrime.lean) | Lemma 2.9 (b) | `johnson_prime`: `J(m,k)` is prime for the Cartesian product |
| [`JohnsonOrbital.lean`](GaloisGroups/JohnsonOrbital.lean) | Lemma 3.1 | `top_transitive_of_isPreprimitive`, `exists_even_pair`, `exists_even_finset` |
| [`JohnsonTransitive.lean`](GaloisGroups/JohnsonTransitive.lean) | Lemma 3.1 (b) | `exists_perm_smul_pair`: `S_m` maps `(S, S')` to `(T, T')` when `|S| = |T|`, `|S'| = |T'|` and `|S ∩ S'| = |T ∩ T'|`; `johnson_pair_alternating`: for `k`-sets with intersections of size `k − 1` and `m ≥ k + 3`, `A_m` does; `exists_alternating_smul_finset`: `A_m` is transitive on `k`-sets for `m ≥ k + 2` |
| [`CertifySocle.lean`](GaloisGroups/CertifySocle.lean) | Lemma 3.5 | `alternating_le_of_normal`, `commutator_alternating`, `alternating_le_map_commutator` |
| [`ProjectiveGeometry.lean`](GaloisGroups/ProjectiveGeometry.lean) | Lemmas 4.6, 4.7 | `veblen_young`, `card_line`, `card_affine_line`; `isProjectiveTriple_iff_projective`: coordinatization over `𝔽₂` |
| [`ProductPrimitive.lean`](GaloisGroups/ProductPrimitive.lean) | Lemma 5.1 | `productAction_isPreprimitive`, `lemma51` |
| [`ChainBound.lean`](GaloisGroups/ChainBound.lean) | Proposition 1.3 | `sum_prod_mul_le`: for `a_i ≥ 2`, `k = a₁ ⋯ a_t` and `y_i ≤ B a_i`, `∑_i a₁ ⋯ a_{i−1} y_i ≤ 2Bk`; `log_div_sqrt_le_one`: `log a / √a ≤ 1` |
| [`WOrbits.lean`](GaloisGroups/WOrbits.lean) | Proposition W | `W_same_orbits`: the two groups have the same orbits on `k`-tuples for `k < N/4` |
| [`PropW.lean`](GaloisGroups/PropW.lean) | Proposition W | `propW_index`: `[G₁ : G₂] = 2` for `G₁ = V_{n/2}^⊥ ⋊ W` and `G₂ = V_{n/2+1}^⊥ ⋊ W`, with `W` the iterated wreath product generated by the flips (`treeW`). `propW_transitive`: both groups are transitive on the `N` points. `propW_same_orbits`: the same orbits on `k`-tuples for `k < N/4`, for these groups. `mem_layer_iff`, `card_layer`, `layer_card_support`, `layer_eq_orbit`: `V_{n/2+1} \ V_{n/2}` is one `W`-orbit of `2^(N/4)` vectors, each of weight `N/4` |
| [`TheoremBTests.lean`](GaloisGroups/TheoremBTests.lean) | Theorem B (b) | `theoremB_tests_determine` |
| [`PrimeDegreeAverage.lean`](GaloisGroups/PrimeDegreeAverage.lean) | Theorem C2 (3) | `sum_phi`, `orbits_three_le`, `sum_phi_ge` |
| [`LemmaS.lean`](GaloisGroups/LemmaS.lean) | Lemma S | `lemmaS`: a nonzero invariant subspace of the permutation module of a transitive 2-group contains the all-ones vector |
| [`LemmaU.lean`](GaloisGroups/LemmaU.lean) | Lemma U, Theorem 6.2 (a) | `linearIndependent_bmono`, `finrank_Vspan`: the monomials `b_S` on `𝔽₂^r` are linearly independent, and the span `V_j` of the `j` monomials of smallest index has dimension `j` for `j ≤ 2^r`. `Vspan_levelFlip_mem`, `Vspan_wreathW_mem`: each `V_j` is invariant under the flips and under the group `W_r` they generate. `eq_Vspan_finrank_of_flip_invariant`: a subspace invariant under all flips is `V_j` with `j` its dimension. `eq_Vspan_finrank_of_ne_bot`: a nonzero `W_r`-invariant subspace is `V_j` with `j ≥ 1` |
| [`TowerOrder.lean`](GaloisGroups/TowerOrder.lean) | Theorem 6.2 (a) | `relationModule_eq_Vspan_finrank`: if every element of `W_r` is induced by the action on `K` and the relation module `R` of `δ` is nonzero, then `R = V_j` with `j = dim R ≥ 1` and `[K(√δ_x : x) : K] = 2^(2^r − j)`. `relationModule_wreathW_invariant` |
| [`SymbolSeparation.lean`](GaloisGroups/SymbolSeparation.lean) | Theorem 6.2 (c) | `mem_span_iff_exists_solution`: if linear forms `χ_p` on an `𝔽₂`-space `A` separate its elements, then `γ` lies in the span of the `θ_i` iff `∑ e_i χ_p(θ_i) = χ_p(γ)` for all `p` has a solution `e`; `symbolMap_injective_iff`, `mem_span_iff_symbol_mem_span` |
| [`H90Descent.lean`](GaloisGroups/H90Descent.lean) | Lemma H90 | `h90_identity`, `h90_square_class` |
| [`WeightLayer.lean`](GaloisGroups/WeightLayer.lean) | Proposition W | `layer_weight`: every relation of the critical layer has weight `2^r` |
| [`KummerLattice.lean`](GaloisGroups/KummerLattice.lean) | Theorem B | `invariant_lattice`, `symmetric_lattice`, `alternating_lattice`: the invariant subspaces are `0`, `⟨1⟩`, the even-weight space and everything |
| [`MultiQuadratic.lean`](GaloisGroups/MultiQuadratic.lean) | Section 6, Corollary 6.1 | `finrank_adjoin_range`: `[K(√δ₁, …, √δ_m) : K] = 2^(m − dim R)` for the relation module `R`; `exists_sq_mem_adjoin_range_iff`: square test in a multi-quadratic extension; `relationModule_ne_bot_iff`: for conjugates permuted by a transitive 2-group, `R ≠ 0` iff the norm is a square |
| [`ShaCyc.lean`](GaloisGroups/ShaCyc.lean) | Theorem 6.4 | `shaCycVanishes_of_cyclic`, `shaCycVanishes_of_elementary`: `Sha_cyc = 0` for cyclic groups and elementary abelian 2-groups; `not_shaCycVanishes_prod`: `Sha_cyc(C_{2^a} × C_{2^b}, 𝔽₂) ≠ 0` for `a ≥ 2`, `b ≥ 1`; `H2π_eq_zero_iff_isCoboundary2` relates the cocycles to Mathlib's `H²` |
| [`OddCohomology.lean`](GaloisGroups/OddCohomology.lean) | Section 6.5 | `isCoboundaryOn_zmultiples_of_odd`: every 2-cocycle with values in `𝔽₂` is a coboundary on each cyclic subgroup of odd order (`H²(C, 𝔽₂) = 0`); `isCoboundaryOn_of_odd`, `isCoboundary2_of_odd`; `H2_trivial_eq_zero_of_odd`: Mathlib's `H²(G, 𝔽₂)` vanishes for every finite group `G` of odd order |
| [`PrimeDegree.lean`](GaloisGroups/PrimeDegree.lean) | Theorem C2 | `galoisPrimeDegree` (Galois: a solvable transitive group of prime degree is conjugate into `AGL₁(p)`; proved, no CFSG) and its converse `isSolvable_iff_exists_conj_isAffine`; `certificate_not_solvable'`, `certificate_alternating'`, `phi_nonneg_and_pos_iff`. `exists_mem_two_le_fixCount_of_not_isSolvable` and `one_le_moment_of_not_isSolvable`: every non-solvable transitive group of prime degree contains a certificate element, and the average of `φ` over it is at least `1` (Theorem C2 (3), without Burnside's theorem). `eq_top_of_pow_isSwap`, `alternatingGroup_le_of_pow_isThreeCycle`: CFSG-free certificates of `G = S_p` and `A_p ≤ G` (Jordan) |

### End-to-end development

[`E2E.md`](E2E.md) maps the statements of the paper to their Lean names and lists the hypotheses of the final theorems `paper_theoremsMain` and `paperAlgorithmsMain_correct`.

The directory `GaloisGroups/E2E/` is the end-to-end development. Its aim is a proof of every statement
of the paper in which only the cited literature is assumed; each cited result is a hypothesis (`Prop`)
whose docstring names the source. The labelled Galois groups, the precision argument, the core
algorithms of Section 2, Section 3 with the Cameron branch as a computable program with its cost,
the classical groups of Section 4, Theorem A3 with its algorithm and cost, the number theory
(Frobenius elements, Proposition 4.9, the mathematics of Proposition 1.2, Theorem C2) and the
quadratic towers of Section 6 are in place.

| File | Paper | Main results |
|---|---|---|
| [`E2E/Galois/Labels.lean`](GaloisGroups/E2E/Galois/Labels.lean) | §2.1 | `galPerm`, `galPermGroup`: the Galois group of `f` over any field as a permutation group on labelled roots, independent of the field containing the roots; `galPermGroup_isPretransitive` for irreducible `f` |
| [`E2E/Galois/Interface.lean`](GaloisGroups/E2E/Galois/Interface.lean) | §2.1 | `galPermGroup_eq_map`; `isGalois_adjoin_rootSet`: `K(roots of f)` is finite Galois for separable `f` |
| [`E2E/Galois/Resolvent.lean`](GaloisGroups/E2E/Galois/Resolvent.lean) | Lemma 2.5 | `orbitFactorEquiv`: for an injective equivariant `φ`, the orbits correspond to the monic irreducible factors of `R = ∏ (X − φ(T))` |
| [`E2E/Galois/Separation.lean`](GaloisGroups/E2E/Galois/Separation.lean) | Lemma 2.5 | `exists_separating_nat`: a separating integer `c ≤ 2t·C(N,2) + 1` for `N` sets |
| [`E2E/Galois/Lemma25.lean`](GaloisGroups/E2E/Galois/Lemma25.lean) | Lemma 2.5 | `lemma_2_5`: Lemma 2.5 for labelled `t`-sets |
| [`E2E/Galois/Tuples.lean`](GaloisGroups/E2E/Galois/Tuples.lean) | Lemma 2.5 | `lemma_2_5_tuples`: Lemma 2.5 for ordered tuples, through the encoding `{α_{a_i} + iB}` |
| [`E2E/Galois/Lemma23.lean`](GaloisGroups/E2E/Galois/Lemma23.lean) | Lemma 2.3 | `lemma_2_3`: the irreducible factors of `f` over `K(α_1, …, α_t)` correspond to the orbits of the pointwise stabilizer; `fixingSubgroup_adjoin` |
| [`E2E/Galois/Coordinate.lean`](GaloisGroups/E2E/Galois/Coordinate.lean) | §3.3 | `adjoin_eta_eq_fixedField`: `F_c = K(η_c)` is the fixed field of `G_c`; `exists_coordPoly`: `h_c ∈ F_c[X]` |
| [`E2E/Precision/Separation.lean`](GaloisGroups/E2E/Precision/Separation.lean) | §2.1 | `separation`: distinct elements of a conjugate-closed set `E` of algebraic integers bounded by `B` differ by at least `(2B)^(−|E|²)` |
| [`E2E/Precision/CoeffBound.lean`](GaloisGroups/E2E/Precision/CoeffBound.lean) | §2.1 | `exists_int_poly_coeff_le`: `∏_{e∈E} (X − e)` is a monic integer polynomial with coefficients at most `(1+B)^|E|` |
| [`E2E/Precision/Rounding.lean`](GaloisGroups/E2E/Precision/Rounding.lean) | §2.1 | `eq_iff_norm_approx_lt_of_conjClosed`: approximations decide equality in `E`; `exists_int_poly_roundPoly_eq`: rounding the product computed from approximations returns the integer polynomial |
| [`E2E/Precision/ErrorProp.lean`](GaloisGroups/E2E/Precision/ErrorProp.lean) | §2.1 | `norm_eval_sub_eval_le`: error bound for polynomial expressions at approximate roots; `pan_eval_eq_iff`: under `PanRootApproximation`, approximations decide equalities of such expressions |
| [`E2E/Precision/Interpolation.lean`](GaloisGroups/E2E/Precision/Interpolation.lean) | §3.3 | `interpolation_of_conjugates`: `disc(μ)·e_c = u(η_c)` for a unique `u ∈ ℤ[Y]` of degree `< |O|`, the Lagrange interpolant; `roundPoly_eq_of_interpolate` |
| [`E2E/Cameron/JohnsonRec.lean`](GaloisGroups/E2E/Cameron/JohnsonRec.lean) | Lemma 3.2 | `johnsonRecognize`: the recursive recognition of Johnson graphs with the size check; `johnsonRecognize_sound'` (an output gives `ψ : G ≃ J(m, k)`, `m > 2k ≥ 2`, and the family `{V_x}`), `johnsonRecognize_of_iso` (every graph isomorphic to `J(α, k)`, `|α| > 2k`, is recognized), `johnsonRecognize_aut`, `recog_eq_of_le` (termination); `johnson_aut_induced`: every automorphism of `J(α, k)` is induced by `Sym(α)` |
| [`E2E/Cameron/JohnsonGraph.lean`](GaloisGroups/E2E/Cameron/JohnsonGraph.lean) | Lemma 2.9 | `johnson_connected`, `johnson_isPrimeGraph`; `aut_johnsonPow`: automorphisms of `J(α, k)^{□r}` act in product form, under `ImrichMillerPower` |
| [`E2E/Cameron/Structure.lean`](GaloisGroups/E2E/Cameron/Structure.lean) | Proposition 3.3 | `structureAlg`, `structureAlg_sound`, `structureAlg_complete` (under `SabidussiUnique`) |
| [`E2E/Cameron/ProductAction.lean`](GaloisGroups/E2E/Cameron/ProductAction.lean) | §3.3 | `S_m ≀ S_r` and its action on coordinates |
| [`E2E/Cameron/Certify.lean`](GaloisGroups/E2E/Cameron/Certify.lean) | Lemma 3.5 | `certify_iff`: for `G ≤ S_m ≀ S_r` transitive on the coordinates, `m ≥ 5`, `A_m^r ≤ G` iff conditions (a), (b), (c) hold, including `m = 6` with the outer automorphism of `A_6` |
| [`E2E/Cameron/TopQuotient.lean`](GaloisGroups/E2E/Cameron/TopQuotient.lean) | Lemma 3.6 | the sign homomorphism `Wr.ker_signHom`, `eq_closure_sup_ker`: `G` is generated by lifts of generators of its image and the kernel |
| [`E2E/Cameron/Branch.lean`](GaloisGroups/E2E/Cameron/Branch.lean) | Theorem 3.8, Theorem 1.1 (iii) | `cameronBranch_passes`: Cameron groups pass the certification; `johnsonPow_not_twoTransitive`: for `(k, r) ≠ (1, 1)` no automorphism group of `J(m, k)^{□r}` is 2-transitive; `cameron_small_m_bound`: the remark after Theorem 2.7 |
| [`E2E/Cameron/TopTransitive.lean`](GaloisGroups/E2E/Cameron/TopTransitive.lean) | Lemma 3.1 (a), Theorem 3.8 | `topTransitive_pull`; `cameronBranch_correct_of_primitive`: for primitive `G`, an output of the branch equals `G` |
| [`E2E/Cameron/Orbital.lean`](GaloisGroups/E2E/Cameron/Orbital.lean) | Lemma 3.1 (b) | `gammaJ_orbital`: a Cameron group is transitive on the ordered edges of `Γ_J` |
| [`E2E/Cameron/MarotiArith.lean`](GaloisGroups/E2E/Cameron/MarotiArith.lean) | §3, Theorem A step 6 | `large_order_giant_or_cameron`: under `MarotiTheorem`, a primitive group of degree `n > 24` with `|G| ≥ n^{1+⌊log₂ n⌋}` is a giant or a Cameron group with `m ≥ 5` |
| [`E2E/Core/`](GaloisGroups/E2E/Core) (39 files) | §2 | the algebraic–numerical core as computable programs with cost bounds: `monicReduceC` (the reduction to monic `f`), `labApprox_spec` and `matchLabel_spec` (labels from approximations), `symPolySLP_spec` and `symPolySLP_cost` (the integer polynomial of a stable family of straight-line expressions), `stabOrbP_isStabOrbitsAlg` and `setOrbP_isResolventOrbitsAlg` (Lemmas 2.3 and 2.5), `giantP_isGiantTestAlg` (Theorem 2.4), `primTest_isPrimitivityTestAlg` (Theorem 2.2 with the Galois correspondence), `landauLabP_isLandauLabAlg` (Theorem 2.1 on labelled roots), `labResP_isLabelledResolventAlg`; `cnorm_prod_sub_prod_le` bounds the numerical error of the interpolant of §3.3 |
| [`E2E/CameronGalois/Action.lean`](GaloisGroups/E2E/CameronGalois/Action.lean), [`Instance.lean`](GaloisGroups/E2E/CameronGalois/Instance.lean), [`Exprs.lean`](GaloisGroups/E2E/CameronGalois/Exprs.lean), [`ExprsTop.lean`](GaloisGroups/E2E/CameronGalois/ExprsTop.lean) | §3.3 | `G ≤ Aut Γ` permutes the sets `W_{c,x}` and embeds in `S_m ≀ S_r`; `θ_{c,x}`, `η_c`, `u_{c,±}` as integral expressions in the roots, equivariant, with `c₀`, `c₁` within the paper's bounds |
| [`E2E/CameronGalois/CertifyGalois.lean`](GaloisGroups/E2E/CameronGalois/CertifyGalois.lean), [`OrbitTests.lean`](GaloisGroups/E2E/CameronGalois/OrbitTests.lean), [`Certificate.lean`](GaloisGroups/E2E/CameronGalois/Certificate.lean), [`Certificate2.lean`](GaloisGroups/E2E/CameronGalois/Certificate2.lean) | Lemma 3.5 | the Galois translations: `lTop_eq_fixedField` (`L_top = L^N`), `condA_iff`, `condB_iff`, `condC_iff`; the conditions as orbit conditions of `Gal(h)` and an order comparison (`condC_iff_cards`) |
| [`E2E/CameronGalois/TopGalois.lean`](GaloisGroups/E2E/CameronGalois/TopGalois.lean), [`OutGens.lean`](GaloisGroups/E2E/CameronGalois/OutGens.lean) | Lemma 3.6 | `√D_c ↦ sgn(σ)√D_{τc}`, the choice of `λ`, `U ∈ K[X]`, `Gal(U) = π(G)` inside `C₂ ≀ S_r`; the output list generates `G` |
| [`E2E/CameronGalois/StructProg.lean`](GaloisGroups/E2E/CameronGalois/StructProg.lean), [`BranchProg.lean`](GaloisGroups/E2E/CameronGalois/BranchProg.lean), [`StructSound.lean`](GaloisGroups/E2E/CameronGalois/StructSound.lean), [`StructComplete.lean`](GaloisGroups/E2E/CameronGalois/StructComplete.lean), [`BranchComplete.lean`](GaloisGroups/E2E/CameronGalois/BranchComplete.lean) | Algorithm 3.7, Theorem 3.8 | `cameronProg`: Algorithm 3.7 as a program with oracle queries; every output generates `G` for primitive `G`, and every primitive Cameron group with `m ≥ 5` gets an output |
| [`E2E/CameronGalois/Main.lean`](GaloisGroups/E2E/CameronGalois/Main.lean), [`BranchCost.lean`](GaloisGroups/E2E/CameronGalois/BranchCost.lean), [`StructCost.lean`](GaloisGroups/E2E/CameronGalois/StructCost.lean), [`SLPCost.lean`](GaloisGroups/E2E/CameronGalois/SLPCost.lean) | Theorem 3.8 | `cameronProg_correct`, `cameronProg_cost`; `isCameronBranchAlg_cameronProg`: the computable program `cameronProg` meets the contract `IsCameronBranchAlg`, correctness and cost, from the core contracts; the expressions of §3.3 are straight-line programs (`CamSLP.lean`) and the structure recognition is computable (`StructComp.lean`, `JohnsonComp.lean`) |
| [`E2E/Towers/Kummer2.lean`](GaloisGroups/E2E/Towers/Kummer2.lean) | Corollary 6.1 | `kummer_quadratic_duality`: for finite Galois `L/F` with `2 ≠ 0`, `(Fˣ ∩ L^{×2})/F^{×2} ≃* Hom(Gal(L/F), {±1})`, from Mathlib's Hilbert 90 |
| [`E2E/Towers/Wreath.lean`](GaloisGroups/E2E/Towers/Wreath.lean) | §6 | the iterated wreath product `W_r`, `card_wreathW`; `abelianization_W`: `Hom(W_r, {±1})` has `2^r` elements, spanned by the level parities |
| [`E2E/Towers/TowerGalois.lean`](GaloisGroups/E2E/Towers/TowerGalois.lean) | §6.1 | `tower_gal_le_W`: the Galois group of a quadratic tower lies in `W_r`; `tower_order`: `|G_j| = |G_{j−1}|·2^{2^{j−1} − dim R_j}` |
| [`E2E/Towers/Stoll.lean`](GaloisGroups/E2E/Towers/Stoll.lean) | Corollary 6.1 | `cor61`: the three statements of Corollary 6.1 |
| [`E2E/Towers/IndepTest.lean`](GaloisGroups/E2E/Towers/IndepTest.lean) | Corollary 6.1 | `cor61_test`: over a pairwise coprime base of non-squares, `D_1, …, D_r` are independent modulo squares iff their sign and exponent rows are independent over `𝔽₂` |
| [`E2E/Towers/H1Layers.lean`](GaloisGroups/E2E/Towers/H1Layers.lean), [`ThetaDegree.lean`](GaloisGroups/E2E/Towers/ThetaDegree.lean), [`ThetaChars.lean`](GaloisGroups/E2E/Towers/ThetaChars.lean), [`ThetaCount.lean`](GaloisGroups/E2E/Towers/ThetaCount.lean) | Theorem 6.2 (b), (c) | `thm62b_tS`: `Θ_S/F_S^{×2}` is generated by `t_S ≤ 2^k − 1 + (|S|+1)(r−1−k)` elements; `thm62c_tS_bound`: `t_S = O_C(r log r)` in the iteration of 6.2 (c) |
| [`E2E/Towers/TheoremB.lean`](GaloisGroups/E2E/Towers/TheoremB.lean) | Theorem B (a) | `theoremB_a`: the relation module is one of the four modules, and `[L_P(√δ_1, …, √δ_m) : F] = [L_P : F]·2^{m − dim R}` |
| [`E2E/Towers/ShaGeneral.lean`](GaloisGroups/E2E/Towers/ShaGeneral.lean) | Theorem 6.4 | `Ш_cyc` for arbitrary finite groups at cocycle level, agreeing with Mathlib's `H²` and with `ShaCyc` |
| [`E2E/Towers/ShaWr.lean`](GaloisGroups/E2E/Towers/ShaWr.lean) | Theorem 6.4 (1) | `sha_W`: `Ш_cyc(W_r) = 0`, under `AdemMilgramDetection` and `KunnethDetection` |
| [`E2E/Towers/ShaQ8.lean`](GaloisGroups/E2E/Towers/ShaQ8.lean) | Theorem 6.4 (2) | `sha_Q8`: `Ш_cyc(Q_8) = H²(Q_8, 𝔽₂)`, without cohomological input |
| [`E2E/Towers/LiBound.lean`](GaloisGroups/E2E/Towers/LiBound.lean), [`PrimeCert.lean`](GaloisGroups/E2E/Towers/PrimeCert.lean) | Theorem C2 (3) | `certC2_exists`: a prime `q ∤ D`, `q ≤ (δ⁻¹ p log D)^{C/δ}`, with `2 ≤ fix(Frob_q) ≤ p − 1`, under `FSWComponents` and `DiscComponents` |
| [`E2E/NumberTheory/FrobCycle.lean`](GaloisGroups/E2E/NumberTheory/FrobCycle.lean), [`FrobLab.lean`](GaloisGroups/E2E/NumberTheory/FrobLab.lean), [`Dedekind.lean`](GaloisGroups/E2E/NumberTheory/Dedekind.lean), [`Reduction.lean`](GaloisGroups/E2E/NumberTheory/Reduction.lean), [`Unramified.lean`](GaloisGroups/E2E/NumberTheory/Unramified.lean) | §2, §4.2 | `frobCycleType`: for `p ∤ disc f` a Frobenius label exists in the labelled Galois group, and its cycle type is the multiset of degrees of the irreducible factors of `f mod p`; reduction modulo a prime is a bijection on the roots |
| [`E2E/NumberTheory/ChebConseq.lean`](GaloisGroups/E2E/NumberTheory/ChebConseq.lean), [`ScanQuot.lean`](GaloisGroups/E2E/NumberTheory/ScanQuot.lean), [`ScanBound.lean`](GaloisGroups/E2E/NumberTheory/ScanBound.lean), [`DiscBound.lean`](GaloisGroups/E2E/NumberTheory/DiscBound.lean) | Lemma 2.11, Proposition 4.9 | `serre_bound_poly`; `chebScanQuot`: under QRH, every element of `G/N` is a Frobenius class at a prime `p ≤ K(m+n+s+2)^{K/δ}`, `m = |G/N|` |
| [`E2E/NumberTheory/Readings.lean`](GaloisGroups/E2E/NumberTheory/Readings.lean), [`HenselLabels.lean`](GaloisGroups/E2E/NumberTheory/HenselLabels.lean) | Proposition 4.9 | the Frobenius readings modulo `p`, the final formula `G = ⟨ν⁻¹(C_m) ∩ A₁, σ₀⟩`; `p`-adic labels by Hensel lifting |
| [`E2E/NumberTheory/PrimeDegreeCert.lean`](GaloisGroups/E2E/NumberTheory/PrimeDegreeCert.lean), [`C2Bridge.lean`](GaloisGroups/E2E/NumberTheory/C2Bridge.lean), [`C2Final.lean`](GaloisGroups/E2E/NumberTheory/C2Final.lean) | Theorem C2 | `galois_not_solvable_of_certificate` (C2 (1), (2)); `certC2_of_literature`, `c2SpecDelta`: C2 (3) from QRH and the analytic literature |
| [`E2E/NumberTheory/E3Primes.lean`](GaloisGroups/E2E/NumberTheory/E3Primes.lean), [`Quintic.lean`](GaloisGroups/E2E/NumberTheory/Quintic.lean), [`Eisenstein.lean`](GaloisGroups/E2E/NumberTheory/Eisenstein.lean), [`Distinct.lean`](GaloisGroups/E2E/NumberTheory/Distinct.lean), `Prop12*.lean` | Proposition 1.2 | `e3_primes` (E.3), `exists_quintic_symm` (E.4, a CRT quintic with group `S₅`), `exists_inertia_moves_root` (E.8: inertia moves a root of an Eisenstein polynomial), `isPrimitiveGal_of_blocks`; `prop12_math_full`: under QRH, a monic `f ∈ ℤ[X]` of degree `5^k` with primitive Galois group exists |
| [`E2E/NumberTheory/ConductorDisc.lean`](GaloisGroups/E2E/NumberTheory/ConductorDisc.lean) | Proposition 1.2, E.3 | `exponent_dvd_discr`: `disc(minpoly γ)` lies in the conductor of `ℤ[γ]` |
| [`E2E/NumberTheoryProg/`](GaloisGroups/E2E/NumberTheoryProg) (42 files) | Proposition 1.2, Proposition 4.9 | both algorithms as computable programs with correctness and cost: `isProp12Alg_red12`, the construction of Proposition 1.2 by prime search, CRT and norm polynomials, with cost `2^{K(n+1)}(s+2)^K`; `isOuterAlg_outerProg`, Proposition 4.9 under the contract `OuterSubsSpec`, with cost `K(s+2)^K`; `isOuterAlgA4_outerProg`, the same program in the form Theorem A4 uses, with labellings compatible with the residue labels and a polynomial bound on `p₀` |
| [`E2E/OuterSubs/`](GaloisGroups/E2E/OuterSubs) (129 files) | Proposition 4.9 | the model and coordinatization programs of Proposition 4.9: `modelMain` returns the model data `(S, e, ψ)` from the recognition output, `coordMain` the residue coordinates at every scanned prime; the good-prime clauses for the families (P), (L), (Y), (Y2) and (Q); `isOuterAlgA4_main`: the program `outerProg modelMain coordMain` meets `IsOuterAlgA4`, with the generation of the symplectic group by transvections (`SymplecticTransvectionsGenerate`) as the only geometric hypothesis |
| [`E2E/TowersField/`](GaloisGroups/E2E/TowersField) (17 files) | §6, Theorem B, Proposition 1.3 | quadratic towers over `ℚ` with their labelling; Corollary 6.1, Theorem 6.2 (a)–(c) with the scan and its cost, Corollary 6.3, Proposition W for towers under `Shafarevich`; Theorem B (a) on the field side and (b) with its cost; Proposition 1.3 with the order bound `|Gal(h)| ≤ 2^{2C(k+1)}`, the program `prop13Prog` and its cost; the contracts `TowerSpecs`, `ThmBSpec`, `Prop13Spec` |
| [`E2E/Classical/Orders.lean`](GaloisGroups/E2E/Classical/Orders.lean) | §4 | `card_GLV`, `card_SLV_mul`, `card_GammaL`, `card_GammaSp_le`; `classicalOrders_proof`: the orders and indices of the classical groups used in Propositions 4.1, 4.5 and 4.8 |
| [`E2E/Classical/Transitivity.lean`](GaloisGroups/E2E/Classical/Transitivity.lean) | Lemma 4.6 | `PSL_transitive_noncollinear_triples` (`d ≥ 3`), `SL_transitive_independent_pairs` (`a ≥ 3`), `Sp_orbits_pairs` (under `WittSymplectic`) |
| [`E2E/Classical/Counting.lean`](GaloisGroups/E2E/Classical/Counting.lean) | Lemma 4.6 (Y) | `card_fiber_B`: `#{z : B(u, z − x) = c} = q^{n−1}` for nondegenerate `B` and `u ≠ 0` |
| [`E2E/Classical/Transvections.lean`](GaloisGroups/E2E/Classical/Transvections.lean) | Proposition 4.8 | `SLV_eq_closure_transvections`: `SL_d(K)`, `d ≥ 2`, is generated by transvections; `Sp_eq_closure_symplecticTransvections`, under `SymplecticTransvectionsGenerate` |
| [`E2E/Classical/OuterQuotient.lean`](GaloisGroups/E2E/Classical/OuterQuotient.lean) | Proposition 4.8 | `outerQuotient_proof`: `PSL_d(q) ⊴ PΓL_d(q)` and `ASL_a(q) ⊴ AΓL_a(q)` (`a ≥ 2`) with solvable quotients of order at most the degree |
| [`E2E/Classical/ElementOrders.lean`](GaloisGroups/E2E/Classical/ElementOrders.lean) | Proposition 4.9 | `orderOf_linearEquiv_le`: `ord(g) < q^d` for `g ∈ GL_d(q)`; `elementOrderBound_proof`: every element of `PΓL_d(q)` and `AΓL_a(q)` has order at most the square of the degree (`κ ≤ n²`) |
| [`E2E/Classical/QuadForms.lean`](GaloisGroups/E2E/Classical/QuadForms.lean), [`QuadFormsAction.lean`](GaloisGroups/E2E/Classical/QuadFormsAction.lean) | Proposition 4.8 (Q) | the forms polarizing to `B` are `Q₀ + λ_v`; `card_omegaPlus`, `card_omegaMinus`: `|Ω^±| = 2^{d−1}(2^d ± 1)`; `omegaAct_injective`: `Sp_{2d}(2)` acts faithfully on `Ω^ε` for `d ≥ 2` |
| [`E2E/Classical/Hyperplanes.lean`](GaloisGroups/E2E/Classical/Hyperplanes.lean) | Proposition 4.5 | `hyperplane_action_iso`: the actions of `PSL` and `PΓL` on hyperplanes and on points are isomorphic |
| [`E2E/Classical/ContractsWP5.lean`](GaloisGroups/E2E/Classical/ContractsWP5.lean) | §4 | the contracts `ClassicalOrders`, `ClassicalTransitivity`, `OuterQuotientSpec`, `ElementOrderBound`, `QuadFormFacts` |
| [`E2E/Geometry/`](GaloisGroups/E2E/Geometry) (116 files) | Proposition 4.5, Lemmas 4.6, 4.7, Proposition 4.8 | the geometry-recovery branch: `prop45`; Lemma 4.7 with the von Staudt coordinates, frames and completeness, also in the affine case; Proposition 4.8 in the families (P) and (L) with the quotient `A/S`; the recognition programs `recogLocal` and `recogProg` with `recogProg_correct`, in the form of `RecognitionSpec'` |
| [`E2E/Three/Prop41.lean`](GaloisGroups/E2E/Three/Prop41.lean), [`Hering.lean`](GaloisGroups/E2E/Three/Hering.lean), [`Affine.lean`](GaloisGroups/E2E/Three/Affine.lean) | Proposition 4.1 | `prop41`: a 3-transitive non-giant group of degree `n > 24` is `AGL_d(2)` or satisfies `PSL_2(q) ≤ G ≤ PΓL_2(q)` with `|G| ≤ n⁴`, under Burnside's theorem, `HeringEven` and the list of 3-transitive almost simple groups |
| [`E2E/Three/AffineFull.lean`](GaloisGroups/E2E/Three/AffineFull.lean) | Theorem A3 | `affineThreeTransitiveIsFull_of_five_le`: the hypothesis `AffineThreeTransitiveIsFull V` of `A3Correct.lean` holds for `dim V ≥ 5`; the odd element of `PGL_2(q)` is an involution fixing two points (`exists_odd_of_sharp`) |
| [`E2E/Three/AlgA3.lean`](GaloisGroups/E2E/Three/AlgA3.lean), [`Checks.lean`](GaloisGroups/E2E/Three/Checks.lean), [`Steps.lean`](GaloisGroups/E2E/Three/Steps.lean) | Algorithm 4.3 | `algA3`: Algorithm 4.3 as a program with oracle queries; `algA3_correct`: it returns generators of `G` on every input |
| [`E2E/Three/Cost.lean`](GaloisGroups/E2E/Three/Cost.lean) | Theorem A3 | `algA3_cost`: with polynomial cost bounds for the subroutines (stabilizer and tuple orbits, giant test, Landau), the cost of Algorithm 4.3 is polynomial in the input size; `a3BranchSpec_proof`: the contract `A3BranchSpec` |
| [`E2E/Three/Spec2.lean`](GaloisGroups/E2E/Three/Spec2.lean) | Theorem A3 | `algA3_isA3BranchAlg`: the named program `algA3` meets the contract `IsA3BranchAlg`; `thmA3Prog_isTheoremA3Alg`: Theorem A3 for the named program `thmA3Prog` |
| [`E2E/Main/`](GaloisGroups/E2E/Main) (25 files) | all results | the assembly: `paper_theoremsFinal` and `paperAlgorithmsFinal_correct` ([`Paper.lean`](GaloisGroups/E2E/Main/Paper.lean)) state the paper's theorems for the named programs, with every package's results discharging the contracts: Theorems A, 1.1, A3, A4, B, 6.4 and C2 and Propositions 1.2 and 1.3; the recognition contract for the geometry program `recogMain` ([`Recognition.lean`](GaloisGroups/E2E/Main/Recognition.lean)); the Schreier–Sims program `groupOrderP` for the order of `G` (`GroupOrder*.lean`); Theorem 2.4 over a number field, the program `giantRelP` with `giantRel_isAlg` (`GiantRel*.lean`); `paper_theoremsMain` and `paperAlgorithmsMain_correct` ([`Final.lean`](GaloisGroups/E2E/Main/Final.lean)), the final statements for the outer program `outerProg modelMain coordMain` of [`E2E/OuterSubs`](GaloisGroups/E2E/OuterSubs), with `hSG` and the cited computations as hypotheses; `paper_theoremsOuter` and `paperAlgorithmsOuter_correct`, the same statements with the outer program as a parameter |

The interface in `GaloisGroups/E2E/Interface/` fixes the common definitions and the final statements:

| File | Content |
|---|---|
| [`Prog.lean`](GaloisGroups/E2E/Interface/Prog.lean) | `Prog`, `run`, `cost`: programs with oracle queries, their output and their number of oracle calls; cost bounds for loops (`cost_mapM_le`, `cost_foldlM_le`, `cost_forIn_le`) |
| [`Data.lean`](GaloisGroups/E2E/Interface/Data.lean) | concrete inputs and outputs (integer polynomials, number fields, permutations, graphs) and their sizes |
| [`Labels.lean`](GaloisGroups/E2E/Interface/Labels.lean) | `Labelling`, `GalLab`: the Galois group on labelled roots; `IsPrimitiveGal`, `IsKTransitiveGal`; residue labels |
| [`ClassicalDefs.lean`](GaloisGroups/E2E/Interface/ClassicalDefs.lean) | `GL`, `SL`, `ΓL`, `PGL`, `PSL`, `PΓL`, `AGL`, `ASL`, `AΓL`, `Sp`, `ΓSp`, `Ω^ε` as permutation groups; wreath products in product action; Cameron groups (Definition 2.6) |
| [`Literature.lean`](GaloisGroups/E2E/Interface/Literature.lean) | the cited results, each a `Prop` whose docstring names the source: Maróti, the lists of 2- and 3-transitive groups, Burnside, Hering, Cameron–Kantor, the fundamental theorems of projective and affine geometry, Witt, Sabidussi, Imrich–Miller, Šafarevič, Adem–Milgram and others |
| [`Cheb.lean`](GaloisGroups/E2E/Interface/Cheb.lean) | `QRH`, `FSWChebotarev` (effective Chebotarev under a zero-free region), `SerreDiscBound` |
| [`Oracles.lean`](GaloisGroups/E2E/Interface/Oracles.lean) | the cited algorithms as oracles with specifications: root approximation, LLL, factoring over number fields, Landau, Landau–Miller, Feigenbaum–Hershberger–Schäffer; `AnsSizeBound`, the polynomial bound on the size of oracle answers |
| [`Contracts.lean`](GaloisGroups/E2E/Interface/Contracts.lean) | the statements that one part of the development provides to another |
| [`Statements.lean`](GaloisGroups/E2E/Interface/Statements.lean) | the final statements `TheoremA`, `Theorem11`, `TheoremA3`, `TheoremA4`, `Prop12`, `Prop13`, `Theorem64`, `TheoremB`, `TheoremC2` |
| [`Sanity.lean`](GaloisGroups/E2E/Interface/Sanity.lean) | checks of the definitions on small cases, e.g. `card_PSL_F2_three` (`PSL_3(2)` has 168 elements) and `card_kset_five_two` |
| [`Computable.lean`](GaloisGroups/E2E/Interface/Computable.lean), [`ComputableTest.lean`](GaloisGroups/E2E/Interface/ComputableTest.lean) | `#assert_computable`: fails unless a definition is compiled code, so that every algorithm of the development is a genuine algorithm; tests with choice, classical `if`, `noncomputable section` and overrides |
| [`SLP.lean`](GaloisGroups/E2E/Interface/SLP.lean) | straight-line programs over `ℤ` with size, depth and degree; evaluation in commutative rings; a computable rounded evaluation in `ℚ × ℚ` with an explicit error bound |
| [`Contracts2.lean`](GaloisGroups/E2E/Interface/Contracts2.lean), [`Statements2.lean`](GaloisGroups/E2E/Interface/Statements2.lean) | the contracts and final statements as predicates on named programs, with expressions sized as straight-line programs |

Running times are stated in the oracle model: oracle calls and loop steps are counted, every program is checked to be computable with `#assert_computable`, and each program lists its uncharged local steps in its docstring.

### Hypotheses

| Lean name | Content |
|---|---|
| `MarotiTrichotomy` | Maróti's theorem on the orders of primitive groups (CFSG) |
| `LandauSpec` | specification of Landau's bounded splitting-field algorithm |
| `hgt`, `hgo`, `hco` (arguments of `algA_correct`) | the giant test is correct, and the giant and Cameron branches return `G` on giants and on Cameron groups |
| `TwoTransClassification`, `RecognitionSpec` | the CFSG list of 2-transitive groups, and soundness and completeness of the geometry-recovery branch |
| `AffineThreeTransitiveIsFull` | a 3-transitive group of affine maps of `𝔽₂^d` (`d ≥ 5`) is `AGL_d(2)` (Hering, CFSG) |
| `PrimeDegreeDichotomy` | a transitive group of prime degree `p` (`p` not projective, `p ∉ {11, 23}`) is solvable or contains `A_p` (CFSG); used only in Theorem C2 (2) |
| `PanRootApproximation` | Pan's root approximation: the roots of a monic separable `f ∈ ℤ[X]` are approximated to `P` bits (E2E development) |
| `MarotiTheorem` | Maróti's theorem in the form used in Section 3 (E2E development) |
| `SabidussiUnique`, `FHSFactorization` | unique prime factorization of connected graphs for the Cartesian product (Sabidussi), computed with coordinates (Feigenbaum–Hershberger–Schäffer) |
| `ImrichMillerPower` | automorphisms of a Cartesian power of a prime connected graph permute the factors (Imrich–Miller) |
| `AutAlternating` | for `m ≥ 5`, `m ≠ 6`, every automorphism of `A_m` is conjugation by an element of `S_m` (Dixon–Mortimer §8.2); Lemma 3.5 uses it for `m ≥ 7`, and the cases `m = 5, 6` are proved |
| `AdemMilgramDetection`, `KunnethDetection` | detection of `H*(W_{r+1}, 𝔽₂)` by an elementary abelian subgroup and `W_r × W_r` (Adem–Milgram, Cor. VI.1.4), and the Künneth formula, in degrees `≤ 2` |
| `FSWComponents`, `DiscComponents` | effective Chebotarev under QRH (Frei–Sofos–Widmer) and Serre's discriminant bound, for the components of the 2- and 3-point algebras |
| `WittSymplectic`, `SymplecticTransvectionsGenerate` | Witt's theorem for alternating forms, and generation of `Sp(V, B)` by symplectic transvections (Artin, *Geometric Algebra*, ch. III) |
| `HeringTheoremEven` (`HeringEven` in `Three/Hering.lean`) | Hering's theorem in characteristic 2, with the `G₂(q)'` class given by the order of its normalizer in `ΓL_6(q)` |
| `CitedSqTestAlg`, `CitedChainPresAlg`, `IsRootStageAlg` | standard number-field computations on top of the cited factorization (H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138; [Len83, Lan85]): the square tests of Theorem B (b), the layer presentations of the Landau–Miller chain in Proposition 1.3, and the presentation of `K(α)` in the stabilizer chain of Theorem 2.4 ([`Cited.lean`](GaloisGroups/E2E/Main/Cited.lean), [`GiantRelProg.lean`](GaloisGroups/E2E/Main/GiantRelProg.lean)) |

The outer programs are part of the development: `E2E/OuterSubs/` provides `modelMain` and `coordMain`, and `isOuterAlgA4_main` proves that `outerProg modelMain coordMain` meets `IsOuterAlgA4`. The final theorems `paper_theoremsMain` and `paperAlgorithmsMain_correct` therefore assume only the cited literature and the cited computations.

## Building

The build needs [elan](https://github.com/leanprover/elan). It uses Lean `v4.36.0` and Mathlib
`v4.36.0`.

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env lean CheckComputable.lean
```

## Axioms

`CheckAxioms.lean` prints the axioms of 1399 main theorems. Each of them depends only on `propext`,
`Classical.choice` and `Quot.sound`, and CI fails on any other axiom. `CheckComputable.lean` runs `#assert_computable` on the algorithms of the end-to-end development, and CI fails if one of them is not compiled code.

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Arin Umut Güneş.
