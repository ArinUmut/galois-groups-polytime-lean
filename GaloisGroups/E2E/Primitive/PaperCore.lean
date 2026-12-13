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
# `PaperCore`: the three core pillars of the primitive Galois paper

Umbrella module for the pure-mathematics formalization of
`research/paper_m8/primitive_galois_fp.tex`. It re-exports the three pillars
under `GaloisGroups.E2E.Primitive.PaperCore`:

## Levi--Mellin (`LeviMellin/`)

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

## Census (`Census/`)

* `SporadicCensus` (`cn01`) -- `thm:census` for the 27 sporadic and Tits
  groups.
* `ExceptionalCensus` (`cn02`) -- `tab:rd-exceptional` and `thm:census` for
  the exceptional Lie families.
* `ClassicalCutoffs` (`cn03`) -- `tab:rd-classical`, `lem:rd-small-types`
  and `prop:rd-affine`.
* `ChebyshevExponents` (`cn04`) -- the Chebyshev/prime-product bound behind
  `lem:prime-select` and the stage-by-stage exponent inequalities.
* `MasterCensus` (`cn05`) -- the unified `thm:census` and the uniform
  exponent summary.

## Padic transfer (`PadicTransfer/`)

* `PrimeSelect` (`pt01`) -- `sec_prelim.tex` `lem:prime-select`: existence
  of an unramified prime `p_0` avoiding the discriminant and resultant, with
  an explicit polynomial bound.
* `LabelTransfer` (`pt02`) -- `sec_prelim.tex` `def:galab`, `lem:galab-indep`,
  `lem:fp-labels` and `app_transfer.tex` (`eq:transport`, `lem:order-bounds`):
  literal `GalLab(f, ℓ_{p_0}) ≤ Perm (Fin n)` label preservation under
  `ℓ_ℂ ↔ ℓ_{p_0}` transport, with semi-invariant and stabilizer transfer.
* `TransferBridge` (`pt03`) -- the combined algebraic transfer theorem for
  Levi--Mellin separation on the literal `ℓ_{p_0}` labels.

The separate `CheckPaperCoreAxioms.lean`, `CheckV2Axioms.lean`, and
`CheckV3Axioms.lean` audit the headline theorems of these pillars with
`#print axioms`.

## DeepProofs (`DeepProofs/`, V3)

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
-/
