import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.LeviIndex
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.DieudonneComm
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.MellinSemiInv
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.IncidenceDistinct
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.ThreePieceStab
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.RouteIIWitness
import GaloisGroups.E2E.Primitive.PaperCore.Census.SporadicCensus
import GaloisGroups.E2E.Primitive.PaperCore.Census.ExceptionalCensus
import GaloisGroups.E2E.Primitive.PaperCore.Census.ClassicalCutoffs
import GaloisGroups.E2E.Primitive.PaperCore.Census.ChebyshevExponents
import GaloisGroups.E2E.Primitive.PaperCore.Census.MasterCensus
import GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.PrimeSelect
import GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.LabelTransfer
import GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer.TransferBridge
import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.SoundDispatch
import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.GraphOrientation
import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.SocleCert
import GaloisGroups.E2E.Primitive.PaperCore.SingleExp.EquivariantLayer
import GaloisGroups.E2E.Primitive.PaperCore.SingleExp.GiantCoreTree
import GaloisGroups.E2E.Primitive.PaperCore.SingleExp.SingleExpBounds
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.UnitaryNormSemiInv
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.VectorSeparators
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.OrthogonalSigns
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.AffineChar2AndTensor
import GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec.PolarAndKneserRec
import GaloisGroups.E2E.Primitive.PaperCore.CombinatorialRec.PitAndGreedySep
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.DicksonMultiTrace
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.OrbitalClosureAndPeeling
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.CosetTransportAndBounds
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.LiftAlignmentAndCycleDisc
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.AffineSocleSoundness
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.ExponentOptimization

/-!
# `PaperCore`: 32 modules across eight formal pillars

Umbrella module for the pure-mathematics formalization of
`research/paper_m8/The_Complexity_of_Computing_Galois_Groups.tex`. It re-exports
all 32 modules across the eight pillars under
`GaloisGroups.E2E.Primitive.PaperCore`:

## Levi--Mellin (`LeviMellin/`, 6 modules)

* `LeviIndex` (`lm01`) -- `sec_levi.tex` `r1:lem-index`, `r1:lem-herm`,
  `r1:lem-param`: Levi complement index and scalar bounds, Hermitian norm and
  determinant surjectivity, the line-product parametrization and the scalar
  count `N_F ≡ d - 1 (mod m)`.
* `DieudonneComm` (`lm02`) -- commutator perfection
  `[GL_{d-1}(q), GL_{d-1}(q)] = SL_{d-1}(q)` and
  `[GU_{d-1}(q_0), GU_{d-1}(q_0)] = SU_{d-1}(q_0)`, the `(d, q_0) = (3, 2)`
  exception, and character factorization through `det` onto `μ_m`.
* `MellinSemiInv` (`lm03`) -- `sec_levi.tex` `def:mellin`, `def:p1m`,
  `lem:levi`: the Levi transformation law `(u · F_θ)(X) = θ(det u) F_θ(X)`,
  `P_1^{(m)}`-invariance, the scalar shift `N_F ≡ d - 1 (mod m)` and the
  unitary Frobenius twist `C_r(θ) ∈ μ_m`.
* `IncidenceDistinct` (`lm04`) -- `sec_levi.tex` `lem:incidence`: incidence
  distinctness for linear subspaces (`r1:I1`), flags and antiflags (`r1:I2`)
  and unitary totally isotropic / non-degenerate spaces (`r1:I3`, `r1:I4`).
* `ThreePieceStab` (`lm05`) -- `sec_levi.tex` `prop:three-piece`: the
  three-piece `V`-stabilizer (`Θ_af`, `J_η`, `P_1^{(m)}`) across `r1:caseL`,
  `r1:caseLg`, `r1:caseU`, and separation of the squarefree resolvent
  `R_V(X)`.
* `RouteIIWitness` (`lm06`) -- Route II depth-3 semi-invariants
  `H_{PSL,θ}` and `H_{PSU,θ}`, the universal `{0,1}`-witness non-vanishing,
  the explicit `(d, q_0) = (3, 2)` vanishing edge case, and the deterministic
  PIT-bypass lemma (`[A : S] < 3 log_2 n`).

## Census (`Census/`, 5 modules)

* `SporadicCensus` (`cn01`) -- `thm:census` for the 26 sporadic groups and the
  Tits group.
* `ExceptionalCensus` (`cn02`) -- `tab:rd-exceptional` and `thm:census` for
  the exceptional Lie families.
* `ClassicalCutoffs` (`cn03`) -- `tab:rd-classical`, `lem:rd-small-types`
  and `prop:rd-affine`.
* `ChebyshevExponents` (`cn04`) -- the Chebyshev/prime-product bound behind
  `lem:prime-select` and the stage-by-stage baseline exponent inequalities.
* `MasterCensus` (`cn05`) -- the unified `thm:census` and the uniform
  exponent summary.

## Padic transfer (`PadicTransfer/`, 3 modules)

* `PrimeSelect` (`pt01`) -- `sec_prelim.tex` `lem:prime-select`: existence
  of an unramified prime `p_0` avoiding the discriminant and resultant, with
  an explicit polynomial bound.
* `LabelTransfer` (`pt02`) -- `sec_prelim.tex` `def:galab`, `lem:galab-indep`,
  `lem:fp-labels` and `app_transfer.tex` (`eq:transport`, `lem:order-bounds`):
  literal `GalLab(f, ℓ_{p_0}) ≤ Perm (Fin n)` label preservation under
  `ℓ_ℂ ↔ ℓ_{p_0}` transport, with semi-invariant and stabilizer transfer.
* `TransferBridge` (`pt03`) -- the combined algebraic transfer theorem for
  Levi--Mellin separation on the literal `ℓ_{p_0}` labels.

## Dispatch (`Dispatch/`, 3 modules, V2)

* `SoundDispatch` -- `sec_reduction.tex` `lem:rd-dispatch`, `lem:rd-extract`:
  order-independent soundness of first-acceptance dispatch, formal stabilizer
  equality under certified separation, and equivariant resolvent extraction.
* `GraphOrientation` -- orientation index `[G : G^+] ≤ 2`, orientation-sum
  sign twist, separating exponent via `2 M × 2 M` Vandermonde invertibility,
  and fixed fields of `R^±` and `R_{PG}`.
* `SocleCert` -- `prop:rd-affine` Goursat lifting, alternating order cutoffs
  in `lem:rd-socle-cert`, and affine planes over `𝔽_2`.

## SingleExp (`SingleExp/`, 3 modules, V2)

* `EquivariantLayer` -- `app_frontend.tex` `def:fe-layer`, `prop:fe-align`,
  `thm:extraction`: wreath action on indexed fibres, alignment equivariance,
  and the signed-label torsor.
* `GiantCoreTree` -- `fe:lem-diag`, `thm:fe-extend`, `thm:giant-core-full`:
  diagonal normalizer for centreless `T`, exact subgroup-extension recovery,
  and the `8^ρ` index-induction potential bound.
* `SingleExpBounds` -- baseline `58 r` exponent margin and product bit-length
  bounds for `thm:fe-giant`.

## AffineKernels (`AffineKernels/`, 4 modules, V2)

* `UnitaryNormSemiInv` -- `app_affine.tex` `af:mellin`: Hermitian norm scaling
  and unitary norm-1 semi-invariance.
* `VectorSeparators` -- `af:inv-polar`, `ap:thm-separator`: vector-level
  separators for `SL`, `Sp`, `SU`, and alternating coordinate products.
* `OrthogonalSigns` -- `af:inv-omega-odd`: involution sign parity and `Ω`
  kernel characterization in orthogonal groups.
* `AffineChar2AndTensor` -- `af:recognize`, `prop:wr-outer`, `af:alt-b2`:
  `𝔽_2` zero-sum quadruples (`E_4`), orbit-polynomial degrees, and root-fibre
  tensor dimensions.

## CombinatorialRec (`CombinatorialRec/`, 2 modules, V2)

* `PolarAndKneserRec` -- `lem:cl-polar-stars`: Kneser common-neighbour counts
  and polar-star intersection criteria.
* `PitAndGreedySep` -- `lem:wr-multilinear`, `r2:lem-pit`, `thm:route2-pit`:
  linear-form avoidance, greedy separation bounds, stabilizer-chain
  monotonicity, and Vandermonde distinctness.

## DeepProofs (`DeepProofs/`, 6 modules, V3)

* `DicksonMultiTrace` -- `app_classical.tex` `lem:cl-mproj`, `thm:dickson`:
  linear involution eigenspace splitting/trace/determinant, even-characteristic
  transvection parity on `S` and `W_θ`, block-split matrix covariance and the
  Dickson character law, trace nondegeneracy on `L ⊗_ℚ K_eig`, polynomial
  `r`-scan nonvanishing over `0 ≤ r ≤ f d_eig`, and exact `Ω`-stabilizer.
* `OrbitalClosureAndPeeling` -- `app_classical.tex` `lem:cl-polar-pairs` and
  `lem:cl-polar-stars`: symmetrized orbital-graph union, `G`-block closure
  `C(ω) = ω^{⟨G_ω, g_1, …, g_e⟩}`, candidate enumeration bound
  `∑_{j ≤ e} binom(N, j) ≤ (N + 1)^e` (`≤ D_ω^6 ≤ n^{12}`), well-founded
  polar-star peeling termination, biregular double-counting drop, and rank-gap
  concavity.
* `CosetTransportAndBounds` -- `app_transfer.tex` `lem:tr-eval`, `lem:tr-cert`,
  `lem:tr-relation`, `lem:tr-match`, `lem:tr-invariance`, `thm:tr-case3`,
  `lem:tr-align` and `app_frontend.tex` `thm:fe-constructinv`, `prop:fe-engine`:
  rational/relation transport without assuming `ρ` is a field automorphism,
  modulo-`p₀` certificate lifting, minimal-polynomial coset recovery
  `C c₀⁻¹ = ρ G ρ⁻¹`, and R3–R5 numerical exponent inequalities.
* `LiftAlignmentAndCycleDisc` -- `app_transfer.tex` `lem:tr-lift`,
  `alg:tr-case3` Step 7, `thm:tr-case3`: elementary abelian Kummer `𝔽_p`
  linear-shift alignment, giant `S_m ≀ P` block-constant `𝔽_2` parity
  alignment and `A_m^ρ`-invariance, cycle-discriminant / resultant Vandermonde
  factorization, and Frobenius sign identity `σ(Δ_u) = (-1)^{k_u - 1} Δ_u`
  yielding `σ^2(Δ_u) = Δ_u` (`Δ_u ∈ E_{2d_c}`).
* `AffineSocleSoundness` -- `app_affine.tex` `af:cert-affine`,
  `af:cert-normalizer`, `af:cert-lift`, `app_wreath.tex` `thm:flag-reduce`(3),
  `sec_reduction.tex` `lem:rd-socle-cert`, `Lem 4.12`: unconditional affine
  containment (`E_4` over `𝔽_2` and parallelograms over `𝔽_p` → `AGL(V)`),
  tensor slice geometry & normalizer `G_0 ≤ N_{ΓL}(X ⊗ 1)` (including proper
  orbits `W_B ⊊ B \ {0}`), Goursat/perfectness tensor lifting `X ⊗ 1 ≤ G_0`,
  flag/antiflag semilinear socle certification directly on `H^+ ≤ PΓL`
  (`[H : H^+] ≤ 2`, `R_P`-irreducibility over `K^+`), and end-to-end
  composition into `Dispatch.BranchProcedure` and `Dispatch.firstAccept_dispatch`.
* `ExponentOptimization` -- 36 theorems supporting `O(n^31 s^2)` (Theorem 1.1),
  `O(2^{4.6 r} s_V^2)` (Theorem 1.2(a)), `O(2^{10.6 r} s_V^2)` (Theorem 1.2(b),
  CFSG-free), the `(b, c) = (5.1, 5)` cutoff lock, and quasilinear-in-`s` `p₀`-adic
  transfer: hybrid factoring dominance, Fujiwara root bound and switch
  (`lem:lll-cost`, Case 2 Vieta bound as hypothesis), discrete log-absorption on
  powers of `2`, orbit-sum convexity,
  `|Hom(H, 𝔽_p)| ≤ p^{⌊ρ/p⌋} ≤ 3^{ρ/3}` Legendre and uniform prime-power core,
  `C = 16/5` and `C = 4` `GiantCoreTree` potentials, `(5.1, 5)` census exceptions,
  exact `B_comp(m)` component cap (`thm:pa-small`), parametrized affine census
  core at `τ = 3.251` (`prop:rd-affine`), strict gap, Horner-Tower Landau `6b < 31`
  and padded-square dominance, Theorem 1.2 and `cor:subdirect-cost` margins,
  Method B multimodular CRT primes, Way 1 direct Trager alignment without `m_z'`
  denominators, tower-basis units, half-gcd halving, `PGL_d(q)` prime-power
  element orders, classical `lem:order-bounds`(e) uniform `4/3` bounds,
  `lem:order-bounds`(f) `thm:pa-small` element-order bound `3^l m^15 ≤ m^{6 l}`,
  and Table 6 transfer dominance.

The separate `CheckPaperCoreAxioms.lean` (99 declarations), `CheckV2Axioms.lean`
(64 declarations), and `CheckV3Axioms.lean` (179 declarations) audit all 342
headline theorems across these eight pillars with `#print axioms`.
-/
