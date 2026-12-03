import GaloisGroups.E2E.Primitive.Omega2fSLP.BoseMesner
import GaloisGroups.E2E.Primitive.Omega2fSLP.O6Minus
import GaloisGroups.E2E.Primitive.Omega2fSLP.MProjSLP
import GaloisGroups.E2E.Primitive.Omega2fSLP.RyserPSL

/-!
# Self-Contained Algebraic SLP & Step A Package (`Omega2fSLP`)

Thin barrel module re-exporting:
* `BoseMesner`: Berkowitz linear-determinant SLP DAG builder + characteristic-2 quadratic spaces,
  orthogonal orbital dimensions, Gelfand pairs, and `W_θ` Dickson sign parity.
* `O6Minus`: `O^-_6(2^f)` non-vanishing theorem, Clifford/half-spinor cancellation & `2^{m₀}`
  DP invariants, ported `PrimitiveP_BCD` orthogonal parity lemmas, and computable `GProg` builders.
* `MProjSLP`: Bose–Mesner orthogonality, Edmonds matching rank + two-disjoint-bases full rank,
  inductive hyperbolic reduction `m₀ → m₀ - 1`, `M_proj(x)` equivariance/anti-invariance, and
  computable Berkowitz `mProjSLPP` + Vandermonde coordinate rounding.
* `RyserPSL`: `F_{d+1}^{alt}`, `F_{flag, d-1}`, matrix character `q^{\Omega(d^2)}` polarized
  flattening barriers, `GLT` & UFD factor-orbit collapse, `FlagK_Reduce`, `P_1^{(m)}`,
  `sgn_{PG} = -1`, `U_{det2}` resolvent separation, and computable `GProg` builders.
-/
