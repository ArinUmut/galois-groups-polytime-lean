# The Complexity of Computing Galois Groups — Lean 4 Formalization

[![Lean CI](https://github.com/ArinUmut/galois-groups-polytime-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/ArinUmut/galois-groups-polytime-lean/actions/workflows/lean_action_ci.yml)

This repository contains the Lean 4 / Mathlib formalization accompanying the paper

> Arin Umut Güneş, *The Complexity of Computing Galois Groups*, 2026.

The compiled manuscript (`The_Complexity_of_Computing_Galois_Groups.pdf`) is attached to the [`v2.0`](https://github.com/ArinUmut/galois-groups-polytime-lean/releases/tag/v2.0) release. Section 8.2 (Table 5) of the paper describes the formalization pillar by pillar.

## Results of the paper

Let `f₀ ∈ ℤ[x]` be irreducible of degree `n ≥ 2` with coefficient bit size `s = max(1, ⌈log₂ ‖f₀‖_∞⌉)`, and let `G = Gal(f₀)` act on the roots of `f₀`. The algorithms of the paper are deterministic in the bit model and output `G` by generators as a permutation group on explicitly labeled roots: on the complex labeling `ℓ_ℂ` and on the `p₀`-adic labeling `ℓ_{p₀}` for an explicitly chosen odd prime `p₀ ∤ a_n disc(f₀)` of polynomial size.

| Result | Scope | Bit operations | Assumptions |
|---|---|---|---|
| Theorem 1.1 | Every primitive Galois group `G`, primitivity test, both `ℓ_ℂ` and `ℓ_{p₀}` | `O(n^{144} s³)` | CFSG |
| Theorem 1.2 | Every irreducible polynomial `V ∈ ℤ[X]` of degree `r ≥ 2` (no primitivity assumption) | `O(2^{58r} s_V³)` | None |
| Theorem 1.4 (Route I) | Almost simple and product-action `PSL_d(q)` / `PSU_d(q₀)` subspace, flag, and antiflag actions | `O(n^{34} s³)` (rank `≥ 3`), `O(n^{37} s³)` (points), `O(n^{49} s³)` (`𝒩_k`) | CFSG |
| Theorem 1.5 (Route II) | Depth-three `ΣΠΣ` averaged Levi–Mellin semi-invariants with explicit `{0,1}` witnesses and deterministic PIT bypass | `O(n^{25} s³)` (`O(n^{15} s + n^{10} s³)` after geometry recognition) | CFSG |
| Theorem 1.6 | Full branch coverage and first-acceptance dispatch across all eight O'Nan–Scott types | Table 1 / Table 4 of the paper | CFSG |

Apart from CFSG in the primitive classification, no further hypothesis enters: the algorithms use no effective Chebotarev bounds and no integer factorization.

## `PaperCore` (31 modules in 8 pillars)

The package [`GaloisGroups/E2E/Primitive/PaperCore/`](GaloisGroups/E2E/Primitive/PaperCore) (re-exported by [`PaperCore.lean`](GaloisGroups/E2E/Primitive/PaperCore.lean)) formalizes the core algebraic, combinatorial, arithmetic, and dispatch theorems behind the paper. Cited classification theorems and subroutines enter as explicit `Prop` hypotheses and never as axioms.

| Pillar | Modules | Machine-checked content | Hypotheses and scope | Paper statements |
|---|---:|---|---|---|
| [`Census`](GaloisGroups/E2E/Primitive/PaperCore/Census) | 5 | Order–degree inequalities for the 26 sporadic groups, Tits group, and exceptional Lie families; classical cutoffs; Chebyshev prime-counting step; exponent comparisons `34, 43, 10, 19, 25, 121, 144` | Sporadic orders/`|Out T|`/`m_min(T)` as numerical data; classical orders, minimal-degree bounds, Kohl's bound, and Rosser–Schoenfeld estimates as hypotheses | Thm 4.4(1)–(2), Lem 4.2, Prop 4.6, Lem 3.11 |
| [`LeviMellin`](GaloisGroups/E2E/Primitive/PaperCore/LeviMellin) | 6 | Levi index and scalar counts; `[GL, GL] = SL` and `[GU, GU] = SU` with `(3, 2)` exception; transformation law of `F_θ` and unitary Frobenius twist; incidence distinctness; three-piece `V`-stabilizer separation; Route II `{0,1}` witnesses and `[A : S] < 3 log₂ n` | Perfectness of `SU_d(q₀)` for the unitary commutator identity; `F_θ` on the line-product support; polar-space axioms for unitary geometries; non-base summand vanishing and `(3, 2)` 2-transitivity in `RouteIIWitness` | Lem 5.6, Lem 5.7, Prop 5.8, Thm 1.5 |
| [`PadicTransfer`](GaloisGroups/E2E/Primitive/PaperCore/PadicTransfer) | 3 | Deterministic prime selection `p₀ ≤ 101 + ⌈1.21y⌉ + Λ`; labeled Galois groups and exact `ℓ_ℂ ↔ ℓ_{p₀}` transport; element-order bounds; three-piece separation on `ℓ_{p₀}` | Rosser–Schoenfeld bounds as in `Census`; labeling as a bijection onto the root set | Def 3.8, Lem 3.11, Lem A.2, App A |
| [`Dispatch`](GaloisGroups/E2E/Primitive/PaperCore/Dispatch) | 3 | Branch contract and order-independent first-acceptance dispatch; formal stabilizers under certified separation; orientation sum, separating exponent via `2M × 2M` Vandermonde invertibility, fixed fields of `R^±` and `R_{PG}`; Goursat lifting; alternating order cutoffs | Abstract equivariant resolvent with `G`-invariant numerical invariant; embedding form of Goursat's lemma under trivial second kernel | Defs 4.9–4.10, Lems 4.11–4.13, Prop 4.6, Thm 7.4 |
| [`SingleExp`](GaloisGroups/E2E/Primitive/PaperCore/SingleExp) | 3 | Wreath action on indexed fibres, alignment equivariance, signed-label torsor; diagonal normalizer, exact extension recovery, `8^ρ` index induction; `58r` exponent margin and product bit-length bounds | Trivial centre for the diagonal normalizer; single step of normal-series index induction; explicit margin below `58r` for `r ≥ 5` | Thm 1.2, Def B.18, Prop B.19, Thm B.17, Thm B.13, Lem B.27, Thm B.28 |
| [`AffineKernels`](GaloisGroups/E2E/Primitive/PaperCore/AffineKernels) | 4 | Unitary norm semi-invariants; vector-level separators for `SL`, `Sp`, `SU`, `A_c`; orthogonal involution signs and `Ω`; `𝔽₂` zero-sum quadruples (`E₄`) and converse, orbit degrees, root-fibre dimensions | Hermitian and quadratic spaces through their axioms; diagonal law of `F_θ` exact, general law for `g = c u` with `det u = 1` and `u` fixing `F_θ` | Lem F.13, Lems F.21–F.23, Lem F.31, Thm G.13, Prop D.12 |
| [`CombinatorialRec`](GaloisGroups/E2E/Primitive/PaperCore/CombinatorialRec) | 2 | Kneser common-neighbour counts and Johnson adjacency; polar Grassmannian star intersections; greedy linear-form avoidance; Lagrange and stabilizer-chain bounds; Vandermonde distinctness | Finite polar spaces via total singularity and orthogonality; discriminants as products of pairwise differences | Lem E.25, Lem 7.3, Thm 7.4, Lem D.10 |
| [`DeepProofs`](GaloisGroups/E2E/Primitive/PaperCore/DeepProofs) | 5 | Multi-trace Dickson involution parity, `det M_θ` sign flip, and `r`-scan non-vanishing (`DicksonMultiTrace`); symmetrized orbital-graph block closure, `(N+1)^e` candidate bound, and polar-star peeling termination (`OrbitalClosureAndPeeling`); general-`ρ` minimal-polynomial coset transport and exponent bounds (`CosetTransportAndBounds`); Kummer `𝔽_p` and giant-layer `𝔽_2` lift alignment with cycle-discriminant Vandermonde factorization (`LiftAlignmentAndCycleDisc`); unconditional `E₄`/parallelogram affine containment, slice-preserving tensor decomposition and orbital normalizer for any nonempty `W_B ⊆ B \ {0}`, Goursat/perfectness lifting, semilinear flag/antiflag certification on `H⁺ ≤ PΓL_d(q)` from `R_P`-irreducibility over `K⁺`, and certifying first-acceptance dispatch (`AffineSocleSoundness`) | Matrix covariance of `M_θ` and trace non-degeneracy on `L ⊗_ℚ K_eig`; transitive `G`-action; pure index bijection `ρ`; finite Frobenius cycle decomposition; `G₀ ≤ ΓL_F(V)` with full column/row slice preservation, `S_A`-normalizer closure of `X` (discharged for `Stab_{GL(A)}(S_A)` and its commutator), `V ≤ G` in the affine-tensor sandwich, projected containment, quotient obstruction, and `[GGP23]` semilinear classification as explicit hypotheses | Lem E.29, Thm E.34, Lems E.25–E.26, App A, Prop B.34, Thm B.30, Lems 4.13, F.7, F.8, F.10, Thm D.13 |

## Dispatch program and repository layout

The repository contains `1,047` Lean files under `GaloisGroups/`:

- [`GaloisGroups/E2E/Primitive/PaperCore/`](GaloisGroups/E2E/Primitive/PaperCore): the `31` modules across the eight pillars above (`16,634` lines including `PaperCore.lean`, `CheckV2Axioms.lean`, and `CheckV3Axioms.lean`).
- [`GaloisGroups/E2E/Primitive/`](GaloisGroups/E2E/Primitive): the oracle-model primitive dispatch program (`Main/QRHFree.lean`, `Main/TheoremAWrapper.lean`, `Main/Coverage.lean`) proving polynomial-time computation of `GalLab(f, ℓ_ℂ)` on the union of eleven primitive families (`HS`, giants, 3-transitive, degree `≤ 24`, `|G| ≤ n⁸`, non-standard `AS`, `SD`, tensor-alternating `HA`, 2-transitive non-3-transitive `HA`, `A_m`/`S_m` partitions, `Sp_{2m}(2^f)` quadratic forms, `PSL_d(q)` subspaces/flags/antiflags in the covered range, product actions of order `≤ n^{10}`, and affine-component product actions), the primitivity wrapper, and coverage up to an explicit residual class. Detailed file maps appear in [`E2E_PRIMITIVE.md`](E2E_PRIMITIVE.md).
- [`GaloisGroups/`](GaloisGroups) and [`GaloisGroups/E2E/`](GaloisGroups/E2E): the earlier `v1.x` end-to-end development (algebraic–numerical core, Cameron branch, 3-transitive `AGL_d(2)` branch, 2-transitive geometry recovery, quadratic towers, and prime-degree certificates), mapped in [`E2E.md`](E2E.md).

The full end-to-end bit-complexity algorithms for all residual branches are proved in the attached manuscript.

## Building and auditing axioms

The build requires [elan](https://github.com/leanprover/elan) and uses Lean `v4.36.0` with Mathlib `v4.36.0`.

```bash
lake exe cache get

# Build and audit all 31 PaperCore modules (8 pillars)
lake build GaloisGroups.E2E.Primitive.PaperCore
lake env lean CheckPaperCoreAxioms.lean
lake env lean GaloisGroups/E2E/Primitive/PaperCore/CheckV2Axioms.lean
lake env lean GaloisGroups/E2E/Primitive/PaperCore/CheckV3Axioms.lean

# Build and audit the full repository and computability checks
lake build
lake env lean CheckAxioms.lean
lake env lean CheckComputable.lean
```

Axiom audit summary (every declaration depends strictly on subsets of `propext`, `Classical.choice`, and `Quot.sound`; `0 sorry`, `0` custom `axiom`, `0 native_decide`):

- [`CheckPaperCoreAxioms.lean`](CheckPaperCoreAxioms.lean): `99` declarations (`Census`, `LeviMellin`, `PadicTransfer`).
- [`GaloisGroups/E2E/Primitive/PaperCore/CheckV2Axioms.lean`](GaloisGroups/E2E/Primitive/PaperCore/CheckV2Axioms.lean): `64` declarations (`Dispatch`, `SingleExp`, `AffineKernels`, `CombinatorialRec`).
- [`GaloisGroups/E2E/Primitive/PaperCore/CheckV3Axioms.lean`](GaloisGroups/E2E/Primitive/PaperCore/CheckV3Axioms.lean): `143` declarations (`DeepProofs`, including `44` declarations in `AffineSocleSoundness`).
- [`CheckAxioms.lean`](CheckAxioms.lean): `2,167` declarations across the `GaloisGroups` library; [`CheckComputable.lean`](CheckComputable.lean) runs `#assert_computable` on the oracle-model algorithms (enforced in CI).

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Arin Umut Güneş.
