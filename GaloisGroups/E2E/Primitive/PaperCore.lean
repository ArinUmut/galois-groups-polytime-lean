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

The separate `CheckPaperCoreAxioms.lean` audits the headline theorems of this
module with `#print axioms`.
-/
