import Mathlib
import GaloisGroups.E2E.Interface.ClassicalDefs
import GaloisGroups.JohnsonPrime
import GaloisGroups.ProjectiveGeometry
import GaloisGroups.PrimeDegree
import GaloisGroups.LemmaU

/-!
# The literature hypotheses (plan §2.4, the L catalogue)

Every statement the paper cites from the literature is a `def … : Prop` here, with the source and
the exact form used in its docstring. None of them is an axiom: the final theorems take the
conjunction `Literature` (with `Cheb.lean`'s analytic inputs) as a hypothesis, so `#print axioms`
shows only the standard axioms and the dependence on the literature is visible in the types.

Where the Lean statement differs from the cited wording, the docstring says how. The differences are
of two kinds: a conclusion weakened to what the paper uses (Mathieu groups recorded by their degree,
sporadic 2-transitive groups by a degree bound, the unitary, Suzuki and Ree families by their order
bounds), and the normalizations needed to state the source in Lean definitions (both stated in the
docstrings). Plan §4.1 asks for a reading of this file against the sources before the final claim;
items that need particular care are marked "(check)".

Supporting definitions: `IsRegularSubgroup`, `IsAffineType`, `IsAlmostSimple`; graph products
`piBox`, `boxPow`, `IsPrimeGraph`; multiplicative 2-cocycles `IsCocycle2M`, `IsCoboundaryOnM`;
`translationsW`, `rootStabW` inside the repository's `wreathW`; detecting families `TestHom`,
`Detects`, `prodFamily`, `pairFamily` (the towers package's definitions).

Standard facts that the paper uses without citation (L†, plan §2.4) are collected at the end
(`AutAlternating`, `SymplecticTransvectionsGenerate`, `KunnethDetection`); they are not part of
`Literature`.
-/

namespace GaloisGroups.E2E

open Equiv MulAction GaloisGroups

open scoped LinearAlgebra.Projectivization

/-! ### Structure of permutation groups -/

section Structure

variable {Ω : Type*}

/-- `N` acts regularly: transitively and with trivial point stabilizers. -/
def IsRegularSubgroup (N : Subgroup (Perm Ω)) : Prop :=
  (∀ a b : Ω, ∃ g ∈ N, g a = b) ∧ ∀ g ∈ N, ∀ a, g a = a → g = 1

/-- Affine type: `G` has a regular normal subgroup that is elementary abelian. -/
def IsAffineType (G : Subgroup (Perm Ω)) : Prop :=
  ∃ N : Subgroup (Perm Ω), N ≤ G ∧ (N.subgroupOf G).Normal ∧ IsRegularSubgroup N ∧
    (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧ ∃ p : ℕ, p.Prime ∧ ∀ x ∈ N, x ^ p = 1

/-- Almost simple: `G` has a nonabelian simple normal subgroup `T` with trivial centralizer in `G`
(equivalently `T ≤ G ≤ Aut T`). -/
def IsAlmostSimple (G : Subgroup (Perm Ω)) : Prop :=
  ∃ T : Subgroup (Perm Ω), T ≤ G ∧ (T.subgroupOf G).Normal ∧ IsSimpleGroup T ∧
    (∃ x ∈ T, ∃ y ∈ T, x * y ≠ y * x) ∧ Subgroup.centralizer (T : Set (Perm Ω)) ⊓ G = ⊥

end Structure

/-! ### Primitive groups -/

/-- **Maróti's theorem** [Mar02, Theorem 1.1] (CFSG). Let `G` be a primitive permutation group of
degree `n`. Then `G` is a giant; or a Cameron group; or one of `M_11, M_12, M_23, M_24` in a
`4`-transitive action; or `|G| ≤ n ∏_{i=0}^{⌊log₂ n⌋-1} (n - 2^i)`.

Lean form: Maróti's case (i), `A_m^r ≤ G ≤ S_m ≀ S_r` on `r`-tuples of `k`-subsets, is split as in
Definition 2.6 of the paper: `(k, r) = (1, 1)` is the giant case; `k` and `m - k` give permutationally
isomorphic actions, so `2k < m` may be assumed; `2k = m` does not occur for primitive `G` (the pairs
of complementary sets give blocks). The Mathieu case is recorded through the degree only, the form
used in the paper. -/
def MarotiTheorem : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)), IsPreprimitive G Ω →
    IsGiant G ∨ IsCameronGroup G ∨ Fintype.card Ω ∈ ({11, 12, 23, 24} : Finset ℕ) ∨
      Nat.card G ≤ Fintype.card Ω *
        ∏ i ∈ Finset.range (Nat.log 2 (Fintype.card Ω)), (Fintype.card Ω - 2 ^ i)

/-- **6-transitive groups are giants** [Cam81]; see [Len92, Theorem 3.6] (CFSG). A `6`-transitive
group of degree `n ≥ 8` contains `A_n`. -/
def SixTransitiveGiant : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)),
    8 ≤ Fintype.card Ω → IsMultiplyPretransitive G Ω 6 → IsGiant G

/-! ### 2-transitive groups -/

/-- **Burnside's theorem** [DM96, Theorem 4.1B]: the socle of a finite `2`-transitive group is a
regular elementary abelian `p`-group or a nonabelian simple group. Lean form: `G` is of affine type
or almost simple (a nonabelian simple minimal normal subgroup `T` that is the unique minimal normal
subgroup has trivial centralizer). -/
def BurnsideTwoTransitive : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)),
    IsMultiplyPretransitive G Ω 2 → IsAffineType G ∨ IsAlmostSimple G

/-- **The almost simple 2-transitive groups** [DM96, §7.7], [Cam99, Chapter 7] (CFSG). An almost
simple `2`-transitive group `G` of degree `n` is one of:

* a giant;
* `PSL_d(q) ≤ G ≤ PΓL_d(q)` on the points of `PG(d-1, q)`, `d ≥ 2`;
* `PSL_d(q) ≤ G ≤ PΓL_d(q)` on the hyperplanes, `d ≥ 3`;
* `Sp_{2d}(2)` on `Ω^ε`, `d ≥ 3`;
* (unitary) `n = q³ + 1` and `|G| ≤ q³(q³+1)(q²-1) · 2e`, `q = p^e`;
* (Suzuki) `n = q² + 1` and `|G| ≤ q²(q²+1)(q-1) · e`;
* (Ree) `n = q³ + 1` and `|G| ≤ q³(q³+1)(q-1) · e`;
* (the remaining sporadic and small cases) `n ≤ 276`.

The unitary, Suzuki and Ree families are recorded by their orders (`|PΓU_3(q)|`, `|Aut Sz(q)|`,
`|Aut ²G_2(q)|`), and the remaining groups (`PSL_2(11)` on 11 points, `A_7` on 15, the Mathieu groups,
`HS` on 176, `Co_3` on 276, `PΓL_2(8)` on 28) by `n ≤ 276`; the paper uses only these bounds. (check:
the order bounds and the bound 276.) -/
def TwoTransitiveAlmostSimpleList : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)),
    IsMultiplyPretransitive G Ω 2 → IsAlmostSimple G →
      IsGiant G ∨
      (∃ (p : ℕ) (_ : Fact p.Prime) (e d : ℕ), 1 ≤ e ∧ 2 ≤ d ∧
        ∃ ι : Ω ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
          PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ G.map (permCongrHom ι).toMonoidHom ∧
          G.map (permCongrHom ι).toMonoidHom ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e)) ∨
      (∃ (p : ℕ) (_ : Fact p.Prime) (e d : ℕ), 1 ≤ e ∧ 3 ≤ d ∧
        ∃ ι : Ω ≃ Hyp (GaloisField p e) (Fin d → GaloisField p e),
          PSLhyp (GaloisField p e) (Fin d → GaloisField p e) ≤ G.map (permCongrHom ι).toMonoidHom ∧
          G.map (permCongrHom ι).toMonoidHom ≤
            PGammaLhyp (GaloisField p e) (Fin d → GaloisField p e)) ∨
      (∃ d : ℕ, 3 ≤ d ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ ι : Ω ≃ OmegaEps (stdSympF2 d) d ε,
        G.map (permCongrHom ι).toMonoidHom = Sp2dOmega d ε) ∨
      (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ Fintype.card Ω = (p ^ e) ^ 3 + 1 ∧
        Nat.card G ≤ (p ^ e) ^ 3 * ((p ^ e) ^ 3 + 1) * ((p ^ e) ^ 2 - 1) * (2 * e)) ∨
      (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ Fintype.card Ω = (p ^ e) ^ 2 + 1 ∧
        Nat.card G ≤ (p ^ e) ^ 2 * ((p ^ e) ^ 2 + 1) * (p ^ e - 1) * e) ∨
      (∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ Fintype.card Ω = (p ^ e) ^ 3 + 1 ∧
        Nat.card G ≤ (p ^ e) ^ 3 * ((p ^ e) ^ 3 + 1) * (p ^ e - 1) * e) ∨
      Fintype.card Ω ≤ 276

/-- **The almost simple 3-transitive groups** [DM96, §7.7] (CFSG): an almost simple `3`-transitive
group of degree `n > 24` that is not a giant satisfies `PSL_2(q) ≤ G ≤ PΓL_2(q)` on the `q + 1`
points of the projective line (the Mathieu groups have degree `≤ 24`). -/
def ThreeTransitiveAlmostSimple : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (G : Subgroup (Perm Ω)),
    IsMultiplyPretransitive G Ω 3 → IsAlmostSimple G → ¬ IsGiant G → 24 < Fintype.card Ω →
      ∃ (p : ℕ) (_ : Fact p.Prime) (e : ℕ), 1 ≤ e ∧
        ∃ ι : Ω ≃ ℙ (GaloisField p e) (Fin 2 → GaloisField p e),
          PSL (GaloisField p e) (Fin 2 → GaloisField p e) ≤ G.map (permCongrHom ι).toMonoidHom ∧
          G.map (permCongrHom ι).toMonoidHom ≤ PGammaL (GaloisField p e) (Fin 2 → GaloisField p e)

/-- **Hering's theorem** [Her74, Her85], see [Cam99, Appendix 1], [Lie87, Appendix] (CFSG). Let
`G_0 ≤ GL_m(p)` be transitive on the nonzero vectors of `V = 𝔽_p^m`. Then for some `q = p^f` and
`a` with `fa = m` and an `𝔽_q`-structure `V ≅ 𝔽_q^a` (an additive bijection `ι`), one of:

* `a = 1` and `G_0 ≤ ΓL_1(q)`;
* `a ≥ 2` and `SL_a(q) ≤ G_0 ≤ ΓL_a(q)` (then `SL_a(q) ⊴ G_0`);
* `a ≥ 4` even, and `Sp_a(q) ≤ G_0 ≤ ΓSp_a(q)` for a nondegenerate alternating form;
* `a = 6`, `p = 2` and `|G_0| ≤ q⁶(q⁶-1)(q²-1)(q-1)f` (the class `G_2(q)' ⊴ G_0`);
* `p^m ≤ 3481 = 59²` (the extraspecial and exceptional classes).

The `G_2` class is recorded by its order bound and the finitely many remaining classes by the bound
on `p^m`, as the paper uses them. (check: the bound `59²`.) -/
def HeringTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (G₀ : Subgroup (Perm (Fin m → ZMod p))),
    G₀ ≤ GLV (ZMod p) (Fin m → ZMod p) →
    (∀ v w : Fin m → ZMod p, v ≠ 0 → w ≠ 0 → ∃ g ∈ G₀, g v = w) →
      ∃ f a : ℕ, 1 ≤ f ∧ 1 ≤ a ∧ f * a = m ∧
        ∃ ι : (Fin m → ZMod p) ≃+ (Fin a → GaloisField p f),
          (a = 1 ∧ G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaL (GaloisField p f) (Fin a → GaloisField p f)) ∨
          (2 ≤ a ∧ SLV (GaloisField p f) (Fin a → GaloisField p f) ≤
              G₀.map (permCongrHom ι.toEquiv).toMonoidHom ∧
            G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaL (GaloisField p f) (Fin a → GaloisField p f)) ∨
          (4 ≤ a ∧ Even a ∧ ∃ B : LinearMap.BilinForm (GaloisField p f) (Fin a → GaloisField p f),
            B.IsAlt ∧ B.Nondegenerate ∧
            Sp (GaloisField p f) (Fin a → GaloisField p f) B ≤
              G₀.map (permCongrHom ι.toEquiv).toMonoidHom ∧
            G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaSp (GaloisField p f) (Fin a → GaloisField p f) B) ∨
          (a = 6 ∧ p = 2 ∧
            Nat.card G₀ ≤ (2 ^ f) ^ 6 * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1) * (2 ^ f - 1) * f) ∨
          p ^ m ≤ 3481

/-- **Hering's theorem, characteristic 2** [Her74, Her85], see [Lie87, Appendix 1] and
[Cam99, Appendix 1] (CFSG). Let `G₀ ≤ GL_m(2)` be transitive on the nonzero vectors of `V = 𝔽₂^m`.
Then for some `q = 2^f` and `a` with `fa = m` and an `𝔽_q`-structure `ι : V ≃+ 𝔽_q^a`:

* `a = 1` and `G₀ ≤ ΓL_1(q)`;
* `a ≥ 2` and `SL_a(q) ≤ G₀ ≤ ΓL_a(q)`;
* `a ≥ 4` even and `Sp_a(q) ≤ G₀ ≤ ΓSp_a(q)` for a nondegenerate alternating form;
* `a = 6` and `G₂(q)' ⊴ G₀ ≤ ΓL_6(q)`; recorded as `G₀ ≤ ΓL_6(q)` together with
  `|G₀| ∣ q⁶(q⁶-1)(q²-1)(q-1)f`, the order of the normalizer `(𝔽_q^× × G₂(q)).f` of `G₂(q)'` in
  `ΓL_6(q)`;
* `m = 4` and `G₀ ≅ A_6` or `A_7` (recorded by `m = 4`).

The extraspecial and the remaining exceptional classes of Hering's list have `p` odd. This is the
case `p = 2` of `HeringTheorem` with the `G₂` class and the exceptional class stated as in the
source; it implies that case (`heringTheorem_two_of_even` in `E2E.Main`). It is the three-transitive
package's `HeringEven`, with the same body. (check: [Lie87, Appendix 1], classes (A1)–(A4) and
(A9)–(A11).) -/
def HeringTheoremEven : Prop :=
  ∀ (m : ℕ) (G₀ : Subgroup (Perm (Fin m → ZMod 2))),
    G₀ ≤ GLV (ZMod 2) (Fin m → ZMod 2) →
    (∀ v w : Fin m → ZMod 2, v ≠ 0 → w ≠ 0 → ∃ g ∈ G₀, g v = w) →
      ∃ f a : ℕ, 1 ≤ f ∧ 1 ≤ a ∧ f * a = m ∧
        ∃ ι : (Fin m → ZMod 2) ≃+ (Fin a → GaloisField 2 f),
          (a = 1 ∧ G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaL (GaloisField 2 f) (Fin a → GaloisField 2 f)) ∨
          (2 ≤ a ∧ SLV (GaloisField 2 f) (Fin a → GaloisField 2 f) ≤
              G₀.map (permCongrHom ι.toEquiv).toMonoidHom ∧
            G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaL (GaloisField 2 f) (Fin a → GaloisField 2 f)) ∨
          (4 ≤ a ∧ Even a ∧
            ∃ B : LinearMap.BilinForm (GaloisField 2 f) (Fin a → GaloisField 2 f),
              B.IsAlt ∧ B.Nondegenerate ∧
              Sp (GaloisField 2 f) (Fin a → GaloisField 2 f) B ≤
                G₀.map (permCongrHom ι.toEquiv).toMonoidHom ∧
              G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
                GammaSp (GaloisField 2 f) (Fin a → GaloisField 2 f) B) ∨
          (a = 6 ∧ G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaL (GaloisField 2 f) (Fin a → GaloisField 2 f) ∧
            Nat.card G₀ ∣ (2 ^ f) ^ 6 * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1) * (2 ^ f - 1) * f) ∨
          m = 4

/-- **Cameron–Kantor** [CK79]: a subgroup of `PΓL_d(q)`, `d ≥ 3`, that is `2`-transitive on the
points contains `PSL_d(q)`, unless `(d, q) = (4, 2)` and `G ≅ A_7` (recorded here by
`|G| = 2520`). -/
def CameronKantor : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e d : ℕ), 1 ≤ e → 3 ≤ d →
    ∀ G : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))),
      G ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) →
      IsMultiplyPretransitive G (ℙ (GaloisField p e) (Fin d → GaloisField p e)) 2 →
        PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ G ∨
          (d = 4 ∧ p ^ e = 2 ∧ Nat.card G = 2520)

/-- **Fundamental theorem of projective geometry** [Art57, Chapter II]: for `d ≥ 3`, a bijection of
the points of `ℙ(K^d)` that preserves collinearity in both directions is induced by a semilinear
bijection, i.e. lies in `PΓL_d(K)`. Collinearity is the repository's `OnLine`. Stated for finite
fields, the case used. -/
def FTPGProjective : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d : ℕ), 3 ≤ d →
    ∀ π : Perm (ℙ K (Fin d → K)), (∀ a b c, OnLine a b c ↔ OnLine (π a) (π b) (π c)) →
      π ∈ PGammaL K (Fin d → K)

/-- **Fundamental theorem of affine geometry** [Art57, Chapter II]: for `a ≥ 2` and `|K| ≥ 3`, a
bijection of `K^a` that maps affine lines onto affine lines lies in `AΓL_a(K)`. -/
def FTPGAffine : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (a : ℕ), 2 ≤ a → 3 ≤ Fintype.card K →
    ∀ π : Perm (Fin a → K),
      (∀ x y z, x ≠ y → (AffOnLine (K := K) x y z ↔ AffOnLine (K := K) (π x) (π y) (π z))) →
        π ∈ AGammaL K (Fin a → K)

/-- **Witt's theorem for alternating forms** [Art57, Chapter III]: an isometry between subspaces of
a nondegenerate alternating space extends to an isometry of the whole space. -/
def WittSymplectic : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (a : ℕ) (B : LinearMap.BilinForm K (Fin a → K)),
    B.IsAlt → B.Nondegenerate →
    ∀ (U W : Submodule K (Fin a → K)) (φ : U ≃ₗ[K] W),
      (∀ u u' : U, B (φ u) (φ u') = B u u') →
        ∃ g : (Fin a → K) ≃ₗ[K] (Fin a → K), (∀ x y, B (g x) (g y) = B x y) ∧ ∀ u : U, g u = φ u

/-- **Witt's theorem for quadratic forms in characteristic 2**: for a quadratic form `Q` on
`𝔽_2^a` whose polar form is nondegenerate, an isometry `φ : U ≃ W` between subspaces
(`Q (φ u) = Q u`) extends to an isometry of `𝔽_2^a`. (check: a source treating characteristic 2,
e.g. M. Aschbacher, *Finite Group Theory*, §20, or D. E. Taylor, *The Geometry of the Classical
Groups*, Chapter 7; [Art57] treats bilinear forms.) -/
def WittQuadraticChar2 : Prop :=
  ∀ (a : ℕ) (Q : QuadraticForm (ZMod 2) (Fin a → ZMod 2)),
    (QuadraticMap.polarBilin Q).Nondegenerate →
    ∀ (U W : Submodule (ZMod 2) (Fin a → ZMod 2)) (φ : U ≃ₗ[ZMod 2] W),
      (∀ u : U, Q (φ u) = Q u) →
        ∃ g : (Fin a → ZMod 2) ≃ₗ[ZMod 2] (Fin a → ZMod 2), (∀ x, Q (g x) = Q x) ∧
          ∀ u : U, g u = φ u

/-! ### Graphs -/

section Graphs

/-- The Cartesian product of a family of graphs: `x ~ y` iff `x` and `y` differ in exactly one
coordinate `i`, where `x i ~ y i`. -/
def piBox {s : ℕ} {V : Fin s → Type} (F : ∀ i, SimpleGraph (V i)) : SimpleGraph (∀ i, V i) where
  Adj x y := ∃ i, (F i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j
  symm := ⟨fun _ _ ⟨i, h, h'⟩ => ⟨i, h.symm, fun j hj => (h' j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨i, h, _⟩ => (F i).loopless.irrefl _ h⟩

/-- The Cartesian power `F^{□r}`. -/
abbrev boxPow {V : Type} (F : SimpleGraph V) (r : ℕ) : SimpleGraph (Fin r → V) :=
  piBox fun _ : Fin r => F

/-- A prime graph (paper §2.4): connected, with at least two vertices, and not isomorphic to a
Cartesian product of two graphs with at least two vertices each. -/
def IsPrimeGraph {V : Type} (F : SimpleGraph V) : Prop :=
  F.Connected ∧ Nontrivial V ∧
    ∀ (β γ : Type) (G : SimpleGraph β) (H : SimpleGraph γ), Nontrivial β → Nontrivial γ →
      IsEmpty (F ≃g G □ H)

end Graphs

/-- **Sabidussi's theorem** [Sab60]: the factorization of a connected finite graph into prime
graphs under the Cartesian product is unique up to the order and isomorphism of the factors. Lean
form: two isomorphic products of prime graphs have the same number of factors, matched by a
bijection with isomorphic factors. -/
def SabidussiUnique : Prop :=
  ∀ (s t : ℕ) (V : Fin s → Type) (W : Fin t → Type) [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]
    (F : ∀ i, SimpleGraph (V i)) (F' : ∀ j, SimpleGraph (W j)),
    (∀ i, IsPrimeGraph (F i)) → (∀ j, IsPrimeGraph (F' j)) → Nonempty (piBox F ≃g piBox F') →
      ∃ π : Fin s ≃ Fin t, ∀ i, Nonempty (F i ≃g F' (π i))

/-- **Imrich–Miller** [HIK11, §6.2], for powers of a prime graph: every automorphism of `F^{□r}`, `F`
finite, connected and prime, has product form `z ↦ z'` with `z' (τ l) = ψ_l (z l)` for a
permutation `τ` of the coordinates and automorphisms `ψ_l` of `F`. -/
def ImrichMillerPower : Prop :=
  ∀ (V : Type) [Fintype V] (F : SimpleGraph V), IsPrimeGraph F →
    ∀ (r : ℕ) (φ : boxPow F r ≃g boxPow F r),
      ∃ τ : Perm (Fin r), ∃ ψ : Fin r → (F ≃g F), ∀ z l, φ z (τ l) = ψ l (z l)

/-- **Ramras–Donovan** [RD11]: for `m ≠ 2k`, every automorphism of the Johnson graph `J(m, k)` is
induced by a permutation of `[m]`. (For `2k < m` the cameron package proves this from Lemma 3.2,
`johnson_aut_induced`.) -/
def RamrasDonovan : Prop :=
  ∀ m k : ℕ, m ≠ 2 * k → ∀ φ : johnsonGraph (Fin m) k ≃g johnsonGraph (Fin m) k,
    ∃ σ : Perm (Fin m), ∀ S, (φ S).1 = S.1.map σ.toEmbedding

/-! ### Prime degree, inverse Galois theory, cohomology -/

/-- **Transitive groups of prime degree** [JZ23] (CFSG): for a prime `p ∉ {11, 23}` that is not of
the form `(ℓ^d - 1)/(ℓ - 1)` for a prime power `ℓ` and `d ≥ 2`, a transitive group of degree `p` is
solvable or contains `A_p` (the repository's `PrimeDegreeDichotomy p`). -/
def JZ23PrimeDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 11 → p ≠ 23 →
    (∀ ℓ d : ℕ, IsPrimePow ℓ → 2 ≤ d → p * (ℓ - 1) ≠ ℓ ^ d - 1) → PrimeDegreeDichotomy p

/-- **Šafarevič's theorem** [Saf54], with a complete proof in [SW98]: every finite solvable group is
the Galois group of a Galois extension of `ℚ` (here a subfield of `ℂ`). -/
def Shafarevich : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* G)

section Cocycles

variable {G : Type*} [Group G]

/-- A 2-cocycle with values in `𝔽₂` (trivial action), multiplicative notation for the group. -/
def IsCocycle2M (f : G × G → ZMod 2) : Prop :=
  ∀ u v w : G, f (u * v, w) + f (u, v) = f (v, w) + f (u, v * w)

/-- The restriction of `f` to the subgroup `H` is a coboundary. -/
def IsCoboundaryOnM (H : Subgroup G) (f : G × G → ZMod 2) : Prop :=
  ∃ x : G → ZMod 2, ∀ u ∈ H, ∀ v ∈ H, f (u, v) = x v - x (u * v) + x u

end Cocycles

/-- The translations `x ↦ x + v` of `𝔽₂^r`, inside `W_r`: the elementary abelian subgroup acting
regularly on the `2^r` leaves. -/
def translationsW (r : ℕ) : Subgroup (wreathW r) where
  carrier := {g | ∃ v : Fin r → ZMod 2, ∀ x, (g : Perm (Fin r → ZMod 2)) x = x + v}
  one_mem' := ⟨0, fun x => (add_zero x).symm⟩
  mul_mem' := by
    rintro g h ⟨v, hv⟩ ⟨w, hw⟩
    exact ⟨w + v, fun x => by
      change (g : Perm (Fin r → ZMod 2)) ((h : Perm (Fin r → ZMod 2)) x) = _
      rw [hw, hv, add_assoc]⟩
  inv_mem' := by
    rintro g ⟨v, hv⟩
    refine ⟨-v, fun x => ?_⟩
    change (g : Perm (Fin r → ZMod 2))⁻¹ x = _
    rw [Perm.inv_eq_iff_eq, hv, neg_add_cancel_right]

/-- The stabilizer in `W_r` of the first coordinate (the root level), `W_{r-1} × W_{r-1}`. -/
def rootStabW (r : ℕ) (hr : 0 < r) : Subgroup (wreathW r) where
  carrier := {g | ∀ x, (g : Perm (Fin r → ZMod 2)) x ⟨0, hr⟩ = x ⟨0, hr⟩}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x := by
    change (g : Perm (Fin r → ZMod 2)) ((h : Perm (Fin r → ZMod 2)) x) ⟨0, hr⟩ = _
    rw [hg, hh]
  inv_mem' {g} hg x := by
    change (g : Perm (Fin r → ZMod 2))⁻¹ x ⟨0, hr⟩ = _
    have := hg ((g : Perm (Fin r → ZMod 2))⁻¹ x)
    rw [perm_apply_inv_self] at this
    exact this.symm

section Detection

/-- A homomorphism from a finite group into `G`, a member of a detecting family. (Same definition as
the towers package's `TestHom`, `ShaWr.lean`.) -/
structure TestHom (G : Type) [Group G] where
  /-- the source group -/
  E : Type
  [grp : Group E]
  [fin : Finite E]
  /-- the homomorphism -/
  φ : E →* G

attribute [instance] TestHom.grp TestHom.fin

/-- The pullback of a cochain along `φ : E →* G`. -/
def cochainPullback {E G : Type*} [Group E] [Group G] (φ : E →* G) (f : G × G → ZMod 2) :
    E × E → ZMod 2 := fun q => f (φ q.1, φ q.2)

/-- **Detection** of `H^n(G, 𝔽₂)`, `n ≤ 2`, by a family of homomorphisms: the family is nonempty, a
character `G → 𝔽₂` trivial on every member is trivial, and a 2-cocycle whose pullbacks are
coboundaries is a coboundary. (Same definition as the towers package's `Detects`.) -/
structure Detects {G : Type} [Group G] {ι : Type} (S : ι → TestHom G) : Prop where
  nonempty : Nonempty ι
  deg1 : ∀ χ : G →* Multiplicative (ZMod 2), (∀ i, χ.comp (S i).φ = 1) → χ = 1
  deg2 : ∀ f : G × G → ZMod 2, IsCocycle2M f →
    (∀ i, IsCoboundaryOnM ⊤ (cochainPullback (S i).φ f)) → IsCoboundaryOnM ⊤ f

/-- The family of products of members of two families. -/
def prodFamily {A B : Type} [Group A] [Group B] {ι κ : Type} (SA : ι → TestHom A)
    (SB : κ → TestHom B) : ι × κ → TestHom (A × B) :=
  fun p => ⟨(SA p.1).E × (SB p.2).E, (SA p.1).φ.prodMap (SB p.2).φ⟩

/-- A family with two members. -/
def pairFamily {G : Type} [Group G] (T U : TestHom G) : Bool → TestHom G := fun b => cond b T U

/-- An elementary abelian 2-group. -/
def IsElementaryTwo (E : Type*) [Group E] : Prop := (∀ a b : E, a * b = b * a) ∧ ∀ a : E, a * a = 1

end Detection

/-- **Detection for `W_r`** [AM04, Corollary VI.1.4], as cited in the proof of Theorem 6.4 (1):
`H*(W_{r+1}; 𝔽₂)` is detected by an elementary abelian subgroup together with `W_r × W_r`. Stated in
degrees `≤ 2`, with the two subgroups given by homomorphisms into `W_{r+1}` (existentially, so the
statement is implied by the cited one for any choice of the subgroups). This is the towers package's
formulation (`ShaWr.lean`). -/
def AdemMilgramDetection : Prop :=
  ∀ r : ℕ, ∃ (T : TestHom (wreathW (r + 1))) (ι : wreathW r × wreathW r →* wreathW (r + 1)),
    IsElementaryTwo T.E ∧ Detects (pairFamily T ⟨wreathW r × wreathW r, ι⟩)
/-! ### The conjunction -/

/-- The group-theoretic and combinatorial literature used by the paper. The analytic inputs
(`FSWChebotarev`, `SerreDiscBound`) are in `Cheb.lean`. -/
structure Literature : Prop where
  maroti : MarotiTheorem
  sixTransitive : SixTransitiveGiant
  burnside : BurnsideTwoTransitive
  twoTransitiveList : TwoTransitiveAlmostSimpleList
  threeTransitive : ThreeTransitiveAlmostSimple
  hering : HeringTheorem
  heringEven : HeringTheoremEven
  cameronKantor : CameronKantor
  ftpgProjective : FTPGProjective
  ftpgAffine : FTPGAffine
  wittSymplectic : WittSymplectic
  wittQuadratic : WittQuadraticChar2
  sabidussi : SabidussiUnique
  imrichMiller : ImrichMillerPower
  ramrasDonovan : RamrasDonovan
  jz23 : JZ23PrimeDegree
  shafarevich : Shafarevich
  ademMilgram : AdemMilgramDetection

/-! ### Standard facts used without citation (L†) -/

/-- (L†, inventory C.13) For `m ≥ 5`, `m ≠ 6`, every automorphism of `A_m` is conjugation by an
element of `S_m` [DM96, Theorem 8.2A]. -/
def AutAlternating : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≠ 6 → ∀ φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m),
    ∃ σ : Perm (Fin m), ∀ x : alternatingGroup (Fin m), (φ x : Perm (Fin m)) = σ * x * σ⁻¹

/-- (L†, inventory D.19) `Sp(V, B)` is generated by the symplectic transvections
`x ↦ x + c B(v, x) v` [Art57, Chapter III]. -/
def SymplecticTransvectionsGenerate : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (a : ℕ) (B : LinearMap.BilinForm K (Fin a → K)),
    B.IsAlt → B.Nondegenerate →
      Sp K (Fin a → K) B = Subgroup.closure
        {g | ∃ (v : Fin a → K) (c : K), ∀ x, g x = x + (c * B v x) • v}

/-- (L†, inventory G.24) **Künneth detection** in degrees `≤ 2` (Künneth formula for group cohomology
with field coefficients, e.g. [AM04, Chapter II]): if nonempty families detect `H^{≤2}(A; 𝔽₂)` and
`H^{≤2}(B; 𝔽₂)` for finite `A`, `B`, the products of their members detect `H^{≤2}(A × B; 𝔽₂)`.
(The towers package's `KunnethDetection`.) -/
def KunnethDetection : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (ι κ : Type) (SA : ι → TestHom A)
    (SB : κ → TestHom B), Detects SA → Detects SB → Detects (prodFamily SA SB)

end GaloisGroups.E2E
