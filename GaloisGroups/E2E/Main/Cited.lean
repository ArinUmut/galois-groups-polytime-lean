import Mathlib
import GaloisGroups.E2E.TowersField.ThmBProg
import GaloisGroups.E2E.TowersField.Prop13Prog
import GaloisGroups.E2E.Main.GiantRelProg

/-!
# Cited number-field algorithms

The level-0 oracles (`Interface/Oracles.lean`) are the cited subroutines [Pan02], [LLL82],
[Len83, Lan85], [Len92], [LM85], [FHS85], [Sho90], [BDS93]. Three further computations in number
fields are standard and are used as cited algorithms. They are specified as programs with a contract,
like the programs proved in this development, and they only use the oracle `factorNF` [Len83, Lan85]
and arithmetic in number fields:

| contract | used by | source |
|---|---|---|
| `CitedSqTestAlg` | Theorem B (b) | H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer 1993; [Len83, Lan85] |
| `CitedChainPresAlg` | Proposition 1.3 | same |
| `IsRootStageAlg` (`Main/GiantRelProg`) | relative giant test (Theorem 2.4) | same |

`CitedSqTestAlg` and `CitedChainPresAlg` are the contracts `TowersField.IsSqTestAlg` and
`TowersField.IsChainPresAlg` of WP-8b under a name that records the source; their statements use
definitions of the package `TowersField` and therefore stay with it.
-/

namespace GaloisGroups.E2E

/-- **Cited algorithm: square tests in `ℚ`, `ℚ(β₁)`, `ℚ(β₁, β₂)`** (Theorem B (b)).

Statement: for good input `(g, a, ℓ)` of degree `≥ 3`, `d ∈ ℚ[X]` and `k < 3`, the program
`sq g a d c` decides for `c = 2k` whether `x_k = testElt ℓ d k` is a square in
`K_k = testField ℓ k`, and for `c = 2k + 1` whether `w² x_k` is a square there, at cost polynomial
in `inSize g a + qpolySize d`.

Source: `K_k` is presented by a primitive element and its minimal polynomial, computed with
resultants, and `x_k` is expressed in this presentation (H. Cohen, *A Course in Computational
Algebraic Number Theory*, GTM 138, Springer 1993). The element is a square in `K_k`
iff `X² − x_k` has more than one irreducible factor over `K_k`; the factorization is the level-0
query `factorNF` [Len83, Lan85] (`TowersField.squareTestNF_correct`). -/
def CitedSqTestAlg (sq : TowersField.SqTestProg) : Prop := TowersField.IsSqTestAlg sq

/-- **Cited algorithm: presentations of the layers of a maximal chain of subfields**
(Proposition 1.3).

Statement: for monic irreducible `h` and the Landau–Miller answer `γ`, the output has one entry
`(K_i, g_i, a_i)` per layer; `K_i` is a valid presentation, `g_i` is monic irreducible over `K_i` of
degree `a_i`, and for every root `α` and every generator `β` of `F_{i+1}(α)` over `F_i(α)` the minimal
polynomial of `β` over `F_i(α)` has degree `a_i` and its Galois group is a giant iff that of `g_i`
over `K_i` is. Cost and output size are polynomial in `size h`.

Source: the fields `F_i = ℚ(γ_i(α))` are presented by primitive elements and minimal polynomials from
resultants, the generator `β` of a layer and its minimal polynomial over `F_i` by a relative
factorization (H. Cohen, *A Course in Computational Algebraic Number Theory*, GTM 138, Springer
1993; the factorization is [Len83, Lan85]). -/
def CitedChainPresAlg (pres : TowersField.ChainPresProg) : Prop := TowersField.IsChainPresAlg pres

end GaloisGroups.E2E
