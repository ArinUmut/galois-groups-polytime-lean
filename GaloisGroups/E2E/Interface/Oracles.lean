import Mathlib
import GaloisGroups.E2E.Interface.Prog
import GaloisGroups.E2E.Interface.Data
import GaloisGroups.E2E.Interface.Literature

/-!
# Level-0 oracles (plan §2.2, §2.4)

The cited subroutines and the primitive operations form one query signature `Query` with answer
types `Query.Ans`; all programs of the E2E development are `GProg α = Prog Query Query.Ans α`, run
against an oracle `O : GOracle`. `Level0Spec O` collects the literature specifications of the
answers and the cost hypothesis `O.cost q ≤ K (size q + 2)^K` (one exponent `K` for all queries, as
the literature gives `O(1)` exponents; the size of a Landau query contains the bound `b`, and the
sizes of the finite-field queries contain `p` in unary, as in the cited running times), together
with the bound `AnsSizeBound O` on the sizes of the answers (`ansSize`), which the same running
times give.

Each specification constrains the answers only on the inputs for which the source makes a claim
(monic, separable, valid presentation, …); elsewhere the oracle is arbitrary.

| query | source | specification |
|---|---|---|
| `approxRoots f P` | [Pan02] | `PanSpec` |
| `factorQ f` | [LLL82] | `LLLSpec` |
| `factorNF K g` | [Len83, Lan85] | `NFFactorSpec` |
| `landau K g b` | [Len92, Theorem 3.2] | `LandauSpec'` |
| `subfieldChain f` | [LM85] | `LandauMillerSpec` |
| `cartesianFactor Γ` | [FHS85] | `FHSSpec` |
| `finiteField p κ` | [Sho90] | `ShoupSpec` |
| `ffRoots p m g` | Berlekamp (deterministic) | `BerlekampSpec` |
| `factorRefine l` | [BDS93] | `FactorRefinementSpec` |
| `prim o` | — | exact answers `PrimOp.eval` |
-/

namespace GaloisGroups.E2E

open Polynomial

noncomputable section

/-! ### Primitive operations -/

/-- Primitive operations: integer and rational arithmetic and comparison, rounding, and one unit of
bookkeeping (`step`, for list and array access and branching). -/
inductive PrimOp : Type
  | zadd (a b : ℤ) | zsub (a b : ℤ) | zmul (a b : ℤ) | zdiv (a b : ℤ) | zmod (a b : ℤ)
  | zle (a b : ℤ)
  | qadd (a b : ℚ) | qsub (a b : ℚ) | qmul (a b : ℚ) | qdiv (a b : ℚ) | qle (a b : ℚ)
  | qround (a : ℚ)
  | step

/-- Answer types of the primitive operations. -/
def PrimOp.Ans : PrimOp → Type
  | .zadd _ _ => ℤ | .zsub _ _ => ℤ | .zmul _ _ => ℤ | .zdiv _ _ => ℤ | .zmod _ _ => ℤ
  | .zle _ _ => Bool
  | .qadd _ _ => ℚ | .qsub _ _ => ℚ | .qmul _ _ => ℚ | .qdiv _ _ => ℚ | .qle _ _ => Bool
  | .qround _ => ℤ
  | .step => Unit

/-- The correct answers of the primitive operations. -/
def PrimOp.eval : (o : PrimOp) → o.Ans
  | .zadd a b => a + b | .zsub a b => a - b | .zmul a b => a * b | .zdiv a b => a / b
  | .zmod a b => a % b | .zle a b => decide (a ≤ b)
  | .qadd a b => a + b | .qsub a b => a - b | .qmul a b => a * b | .qdiv a b => a / b
  | .qle a b => decide (a ≤ b)
  | .qround a => round a
  | .step => ()

/-- Bit size of a primitive operation. -/
def PrimOp.size : PrimOp → ℕ
  | .zadd a b => bitLen a + bitLen b | .zsub a b => bitLen a + bitLen b
  | .zmul a b => bitLen a + bitLen b | .zdiv a b => bitLen a + bitLen b
  | .zmod a b => bitLen a + bitLen b | .zle a b => bitLen a + bitLen b
  | .qadd a b => ratSize a + ratSize b | .qsub a b => ratSize a + ratSize b
  | .qmul a b => ratSize a + ratSize b | .qdiv a b => ratSize a + ratSize b
  | .qle a b => ratSize a + ratSize b
  | .qround a => ratSize a
  | .step => 1

/-! ### Answer types -/

/-- The image in `ℚ[θ_M] = ℚ[X]/(μ)` of a coefficient vector. -/
def mElt (μ : ℤ[X]) (c : List ℚ) : AdjoinRoot (fQ μ) := AdjoinRoot.mk _ (listToPoly c)

/-- Output of Landau's algorithm: a defining polynomial `μM` of the splitting field `M`, the image
`embK` of the generator of `K` in `M`, the roots of `g` in `M`, and `Gal(M/K)` as the list of
permutations of these roots. -/
structure LandauOut where
  μM : ℤ[X]
  embK : List ℚ
  roots : List (List ℚ)
  perms : List (Equiv.Perm (Fin roots.length))

/-- Output of Cartesian factorization of a graph on `Fin N`: the prime factors (graphs on
`Fin (sizes i)`) and the coordinates of every vertex. -/
structure FHSOut (N : ℕ) where
  s : ℕ
  sizes : Fin s → ℕ
  factor : ∀ i, Fin (sizes i) → Fin (sizes i) → Bool
  coord : Fin N → ∀ i, Fin (sizes i)

/-- The factor graphs of an `FHSOut`. -/
def FHSOut.factorGraph {N : ℕ} (out : FHSOut N) (i : Fin out.s) : SimpleGraph (Fin (out.sizes i)) :=
  GraphData.toGraph ⟨out.sizes i, out.factor i⟩

/-! ### Queries -/

/-- The queries: the cited subroutines and the primitive operations. -/
inductive Query : Type
  /-- approximations of the complex roots of `f` to `P` bits [Pan02] -/
  | approxRoots (f : ℤ[X]) (P : ℕ)
  /-- the irreducible factors of `f` over `ℚ` [LLL82] -/
  | factorQ (f : ℤ[X])
  /-- the irreducible factors of `g` over the number field `K` [Len83, Lan85] -/
  | factorNF (K : NFData) (g : NFPoly)
  /-- Landau's algorithm with bound `b` [Len92, Theorem 3.2] -/
  | landau (K : NFData) (g : NFPoly) (b : ℕ)
  /-- a maximal chain of subfields of `ℚ(α)`, `f(α) = 0` [LM85] -/
  | subfieldChain (f : ℤ[X])
  /-- Cartesian prime factorization with coordinates [FHS85] -/
  | cartesianFactor (Γ : GraphData)
  /-- an irreducible polynomial of degree `κ` over `𝔽_p` [Sho90] -/
  | finiteField (p κ : ℕ)
  /-- the roots of `g` in `𝔽_p[x]/(m)` (Berlekamp) -/
  | ffRoots (p : ℕ) (m g : ℤ[X])
  /-- a coprime base of the list `l` [BDS93] -/
  | factorRefine (l : List ℕ)
  /-- a primitive operation -/
  | prim (o : PrimOp)

/-- Answer types. -/
def Query.Ans : Query → Type
  | .approxRoots _ _ => List (ℚ × ℚ)
  | .factorQ _ => List ℤ[X]
  | .factorNF _ _ => List NFPoly
  | .landau _ _ _ => Option LandauOut
  | .subfieldChain _ => List (List ℚ)
  | .cartesianFactor Γ => FHSOut Γ.N
  | .finiteField _ _ => ℤ[X]
  | .ffRoots _ _ _ => List ℤ[X]
  | .factorRefine _ => List ℕ
  | .prim o => o.Ans

/-- Size of a query: the bit size of its data, with the Landau bound `b`, and `p` for the
finite-field queries, in unary. -/
def Query.size : Query → ℕ
  | .approxRoots f P => polySize f + P
  | .factorQ f => polySize f
  | .factorNF K g => K.size + g.size
  | .landau K g b => K.size + g.size + b
  | .subfieldChain f => polySize f
  | .cartesianFactor Γ => Γ.size
  | .finiteField p κ => p + κ
  | .ffRoots p m g => p + polySize m + polySize g
  | .factorRefine l => (l.map fun a => Nat.size a + 1).sum + 1
  | .prim o => o.size

/-- Oracles for the E2E signature. -/
abbrev GOracle : Type := Oracle Query Query.Ans

/-- Programs over the E2E signature. -/
abbrev GProg (α : Type) : Type := Prog Query Query.Ans α

/-- Ask a query. -/
abbrev ask (q : Query) : GProg q.Ans := Prog.ask q

/-! ### Answers with their types -/

section Answers

variable (O : GOracle)

/-- The answer to `approxRoots f P`. -/
def ansRoots (f : ℤ[X]) (P : ℕ) : List (ℚ × ℚ) := O.ans (.approxRoots f P)
/-- The answer to `factorQ f`. -/
def ansFactorQ (f : ℤ[X]) : List ℤ[X] := O.ans (.factorQ f)
/-- The answer to `factorNF K g`. -/
def ansFactorNF (K : NFData) (g : NFPoly) : List NFPoly := O.ans (.factorNF K g)
/-- The answer to `landau K g b`. -/
def ansLandau (K : NFData) (g : NFPoly) (b : ℕ) : Option LandauOut := O.ans (.landau K g b)
/-- The answer to `subfieldChain f`. -/
def ansChain (f : ℤ[X]) : List (List ℚ) := O.ans (.subfieldChain f)
/-- The answer to `cartesianFactor Γ`. -/
def ansFHS (Γ : GraphData) : FHSOut Γ.N := O.ans (.cartesianFactor Γ)
/-- The answer to `finiteField p κ`. -/
def ansField (p κ : ℕ) : ℤ[X] := O.ans (.finiteField p κ)
/-- The answer to `ffRoots p m g`. -/
def ansFFRoots (p : ℕ) (m g : ℤ[X]) : List ℤ[X] := O.ans (.ffRoots p m g)
/-- The answer to `factorRefine l`. -/
def ansRefine (l : List ℕ) : List ℕ := O.ans (.factorRefine l)

end Answers

/-! ### Answer sizes -/

/-- Size of a list of approximations. -/
def approxListSize (a : List (ℚ × ℚ)) : ℕ := (a.map approxSize).sum + 1

/-- Size of a Landau output. -/
def landauOutSize (out : LandauOut) : ℕ :=
  polySize out.μM + listSize out.embK + (out.roots.map listSize).sum +
    permListSize out.roots.length out.perms

/-- Size of an oracle answer. -/
def ansSize : (q : Query) → q.Ans → ℕ
  | .approxRoots _ _, a => approxListSize a
  | .factorQ _, l => ((l : List ℤ[X]).map polySize).sum + 1
  | .factorNF _ _, l => ((l : List NFPoly).map NFPoly.size).sum + 1
  | .landau _ _ _, o => match (o : Option LandauOut) with
    | none => 1
    | some out => landauOutSize out
  | .subfieldChain _, l => ((l : List (List ℚ)).map listSize).sum + 1
  | .cartesianFactor _, _ => 1
  | .finiteField _ _, g => polySize (g : ℤ[X])
  | .ffRoots _ _ _, l => ((l : List ℤ[X]).map polySize).sum + 1
  | .factorRefine _, l => ((l : List ℕ).map fun a => Nat.size a + 1).sum + 1
  | .prim _, _ => 1

/-- **Answer sizes.** Every answer has size at most `K (size q + 2)^K`. A subroutine running in
time `T` writes at most `T` symbols, so the polynomial running times of the cited subroutines bound
the sizes of their answers; `Level0Spec` contains this bound as the field `ansBound`. -/
def AnsSizeBound (O : GOracle) : Prop :=
  ∃ K : ℕ, ∀ q : Query, ansSize q (O.ans q) ≤ K * (q.size + 2) ^ K

/-! ### Specifications -/

variable (O : GOracle)

/-- **Root approximation** [Pan02]: for monic separable `f` and any `P`, the answer is a list of
approximations of the roots, matched with them by a bijection, each within `2^{-P}`. -/
def PanSpec : Prop :=
  ∀ (f : ℤ[X]) (P : ℕ), f.Monic → (fQ f).Separable →
    ∃ ℓ : Fin (ansRoots O f P).length ≃ (fQ f).rootSet ℂ,
      ∀ i, ‖toC ((ansRoots O f P).get i) - ℓ i‖ < (2 : ℝ) ^ (-(P : ℤ))

/-- **Factoring over `ℚ`** [LLL82]: for monic `f`, the answer is a list of monic irreducible
polynomials with product `f`. -/
def LLLSpec : Prop :=
  ∀ f : ℤ[X], f.Monic →
    (∀ g ∈ ansFactorQ O f, g.Monic ∧ Irreducible g) ∧
      (ansFactorQ O f).prod = f

/-- **Factoring over number fields** [Len83, Lan85]: for a valid presentation of `K` and monic
`g ∈ K[X]`, the answer is a list of monic irreducible polynomials over `K` with product `g`. -/
def NFFactorSpec : Prop :=
  ∀ (K : NFData) (g : NFPoly), K.Valid → (g.toK K).Monic →
    (∀ h ∈ ansFactorNF O K g, (h.toK K).Monic ∧ Irreducible (h.toK K)) ∧
      ((ansFactorNF O K g).map (NFPoly.toK K)).prod = g.toK K

/-- What a Landau output asserts: `M = ℚ[X]/(μM)` embeds into `ℂ` by some `φ` that sends `embK` to
the generator of `K`, has image `ℚ(θ_K, roots of g)` (so `M` is a splitting field of `g` over `K`),
sends the listed roots bijectively onto the complex roots of `g` (labelling `e`), and under this
labelling the listed permutations are exactly the elements of `Gal(g/K)`, each once. -/
def LandauOut.Spec (K : NFData) (g : NFPoly) (out : LandauOut) : Prop :=
  out.μM.Monic ∧ Irreducible out.μM ∧
    ∃ φ : AdjoinRoot (fQ out.μM) →ₐ[ℚ] ℂ, φ (mElt out.μM out.embK) = K.gen ∧
      φ.range = (IntermediateField.adjoin ℚ (insert K.gen ((g.toK K).rootSet ℂ))).toSubalgebra ∧
      ∃ e : Fin out.roots.length ≃ (g.toK K).rootSet ℂ,
        (∀ i, (e i : ℂ) = φ (mElt out.μM (out.roots.get i))) ∧ out.perms.Nodup ∧
          ∀ π, π ∈ out.perms ↔ π ∈ galPermGroup (g.toK K) ℂ e

/-- **Landau's algorithm** [Len92, Theorem 3.2]: for a valid presentation of `K`, separable
(squarefree) `g ∈ K[X]` and `b ≥ 1`, the answer is `some out` with `out` as in `LandauOut.Spec` when
`|Gal(g/K)| ≤ b`, and `none` otherwise. (check: the output format of [Len92].) -/
def LandauSpec' : Prop :=
  ∀ (K : NFData) (g : NFPoly) (b : ℕ), K.Valid → (g.toK K).Separable → 1 ≤ b →
    (Nat.card (g.toK K).Gal ≤ b →
        ∃ out, ansLandau O K g b = some out ∧ out.Spec K g) ∧
      (b < Nat.card (g.toK K).Gal → ansLandau O K g b = none)

/-- **Landau–Miller** [LM85], see [Len92, proof of Corollary 3.5]: for monic irreducible `f`, the
answer is a list of polynomials `γ_0, …, γ_t ∈ ℚ[X]` such that for every root `α`, the fields
`ℚ(γ_i(α))` form a maximal chain from `ℚ` to `ℚ(α)`. -/
def LandauMillerSpec : Prop :=
  ∀ f : ℤ[X], f.Monic → Irreducible f → ∀ α ∈ (fQ f).rootSet ℂ,
    let F : List (IntermediateField ℚ ℂ) := (ansChain O f).map
      fun c => IntermediateField.adjoin ℚ {aeval α (listToPoly c)}
    F.head? = some ⊥ ∧ F.getLast? = some (IntermediateField.adjoin ℚ {α}) ∧
      F.IsChain fun A B => A ⋖ B

/-- **Cartesian factorization** [FHS85] with uniqueness of the factorization [Sab60]: for a
connected graph, the answer's factors are prime graphs and the coordinate map is an isomorphism onto
their Cartesian product. -/
def FHSSpec : Prop :=
  ∀ Γ : GraphData, Γ.toGraph.Connected →
    (∀ i, IsPrimeGraph ((ansFHS O Γ).factorGraph i)) ∧
      ∃ e : Γ.toGraph ≃g piBox ((ansFHS O Γ).factorGraph),
        ⇑e = (ansFHS O Γ).coord

/-- **Deterministic construction of `𝔽_{p^κ}`** [Sho90]: for a prime `p` and `κ ≥ 1`, the answer
reduces modulo `p` to a monic irreducible polynomial of degree `κ`. -/
def ShoupSpec : Prop :=
  ∀ p κ : ℕ, p.Prime → 1 ≤ κ →
    ((ansField O p κ).map (Int.castRingHom (ZMod p))).Monic ∧
      Irreducible ((ansField O p κ).map (Int.castRingHom (ZMod p))) ∧
      ((ansField O p κ).map (Int.castRingHom (ZMod p))).natDegree = κ

/-- **Berlekamp's deterministic root finding**: for `m` monic irreducible modulo `p` and `g` nonzero
modulo `p`, the answer lists the roots of `g` in `𝔽_p[x]/(m)`, each once. (A bibliography entry is
needed, plan R-8.) -/
def BerlekampSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m g : ℤ[X]),
    (m.map (Int.castRingHom (ZMod p))).Monic → Irreducible (m.map (Int.castRingHom (ZMod p))) →
    g.map (Int.castRingHom (ZMod p)) ≠ 0 →
      ((ansFFRoots O p m g).map fun r =>
          AdjoinRoot.mk (m.map (Int.castRingHom (ZMod p))) (r.map (Int.castRingHom (ZMod p)))).Nodup ∧
        ∀ z : AdjoinRoot (m.map (Int.castRingHom (ZMod p))),
          z ∈ (ansFFRoots O p m g).map (fun r =>
            AdjoinRoot.mk (m.map (Int.castRingHom (ZMod p))) (r.map (Int.castRingHom (ZMod p)))) ↔
          (g.map (Int.castRingHom (AdjoinRoot (m.map (Int.castRingHom (ZMod p)))))).IsRoot z

/-- **Factor refinement** [BDS93]: for nonzero inputs, the answer is a coprime base: pairwise
coprime numbers `≥ 2`, each dividing some input, such that every input is a product of powers of
them. -/
def FactorRefinementSpec : Prop :=
  ∀ l : List ℕ, (∀ a ∈ l, a ≠ 0) →
    (∀ b ∈ (ansRefine O l), 2 ≤ b) ∧
      (ansRefine O l).Pairwise Nat.Coprime ∧
      (∀ b ∈ (ansRefine O l), ∃ a ∈ l, b ∣ a) ∧
      ∀ a ∈ l, ∃ e : List ℕ, e.length = (ansRefine O l).length ∧
        a = (List.zipWith (· ^ ·) (ansRefine O l) e).prod

/-- **The level-0 specification**: all oracle answers meet the literature specifications, the
primitive operations are answered exactly, every query costs at most `K (size + 2)^K`, and every
answer has size at most `K (size + 2)^K` (the cited subroutines run in polynomial time, and a
subroutine writes at most as many symbols as its running time). -/
structure Level0Spec : Prop where
  pan : PanSpec O
  lll : LLLSpec O
  nfFactor : NFFactorSpec O
  landau : LandauSpec' O
  landauMiller : LandauMillerSpec O
  fhs : FHSSpec O
  shoup : ShoupSpec O
  berlekamp : BerlekampSpec O
  factorRefinement : FactorRefinementSpec O
  prim : ∀ o : PrimOp, (O.ans (.prim o) : PrimOp.Ans o) = o.eval
  cost : ∃ K : ℕ, ∀ q : Query, O.cost q ≤ K * (q.size + 2) ^ K
  ansBound : AnsSizeBound O

end

end GaloisGroups.E2E
