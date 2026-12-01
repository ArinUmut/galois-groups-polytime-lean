import GaloisGroups.E2E.OuterSubs.Coord
import GaloisGroups.E2E.NumberTheoryProg.P49Res2
import GaloisGroups.E2E.NumberTheoryProg.P49Read
import GaloisGroups.E2E.Geometry.Families

/-!
# Targets (C) and (D)

The two mathematical statements on which `OuterSubsSpec` rests, as `Prop`-valued definitions so that
they can be stated and discussed before they are proved.

* `ResidueOrbitReduction t` (C): for a prime `p` avoiding `disc f` and the discriminant of the tuple
  resolvent, the residue orbit blocks computed from the residue roots are carried to the complex
  orbit blocks by `relab ℓ' ℓ` (the inverse of the change of labels).
* `AutP`, `AutL`, `AutY`, `AutY2`, `AutQ` (D): a permutation preserving the tuple orbit structure of
  a group in the respective family lies in the paper's group `A` (`PΓL`, `AΓL`, `AΓSp`, `Sp_{2d}(2)`).
-/

open Polynomial Equiv

open scoped LinearAlgebra.Projectivization

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg
open GaloisGroups.E2E.Geometry

/-- **(C) Residue orbit reduction.** The residue orbit blocks of `t`-tuples, computed from the
factors `F` of the integer tuple resolvent at the residue roots `R`, are carried to the complex orbit
blocks of `tupleOrbP` by `relab ℓ' ℓ`. The prime `p` avoids `disc f` and `disc Rc`. -/
def ResidueOrbitReduction (t : ℕ) : Prop :=
  ∀ (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    (p : ℕ) [Fact p.Prime] (m : ℤ[X]) (R : List ℤ[X])
    (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
    Level0Spec O → GoodInput f a ℓ → ResRootsOK f p m R → ¬ (p : ℤ) ∣ f.discr →
    ResidueCompatible ℓ' φ (fun i =>
      AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
    ∀ (c : ℕ), ((candsP f a t).run O).find? (fun q => q.2) = some (c, true) →
    Function.Injective (fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) →
    ∀ (Rc : ℤ[X]) (F : List ℤ[X]),
      (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc →
      (factorQP Rc).run O = F → ¬ (p : ℤ) ∣ Rc.discr →
      structureOKT t f.natDegree ((tupleOrbP f a t).run O)
        (residueBlocksT t f.natDegree p (modBE p m) c R F) (relab ℓ' ℓ) = true

/-- (C) for `3`-tuples. -/
def ResidueOrbitReduction3 : Prop := ResidueOrbitReduction 3

/-- (C) for `4`-tuples. -/
def ResidueOrbitReduction4 : Prop := ResidueOrbitReduction 4

/-- `a` preserves the `G`-orbit partition of injective `t`-tuples. -/
def PreservesTupleOrbits {n : ℕ} (t : ℕ) (G : Subgroup (Perm (Fin n)))
    (a : Perm (Fin n)) : Prop :=
  ∀ x y : Fin t ↪ Fin n,
    ((∃ π ∈ G, x.trans π.toEmbedding = y) ↔
      (∃ π ∈ G, (x.trans a.toEmbedding).trans π.toEmbedding = y.trans a.toEmbedding))

/-- **(D), family (P).** A permutation preserving the `3`-tuple orbit structure of
`PSL_d(q) ≤ G ≤ PΓL_d(q)` lies in `PΓL_d(q)`. -/
def AutP (hFTPG : FTPGProjective) : Prop :=
  ∀ (p e d n : ℕ) [Fact p.Prime] (he : 1 ≤ e) (hd : 3 ≤ d)
    (G : Subgroup (Perm (Fin n)))
    (ψ : Fin n ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e)),
    PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ G →
    tr ψ G ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e) →
    ∀ a : Perm (Fin n), PreservesTupleOrbits 3 G a →
      ψ.permCongr a ∈ PGammaL (GaloisField p e) (Fin d → GaloisField p e)

/-- **(D), family (L).** A permutation preserving the `3`-tuple orbit structure of
`ASL_a(q) ≤ G ≤ AΓL_a(q)` lies in `AΓL_a(q)`. -/
def AutL (hFTPGA : FTPGAffine) : Prop :=
  ∀ (p e a₀ n : ℕ) [Fact p.Prime] (he : 1 ≤ e) (ha : 3 ≤ a₀)
    (hK : 3 ≤ Nat.card (GaloisField p e))
    (G : Subgroup (Perm (Fin n))) (ψ : Fin n ≃ (Fin a₀ → GaloisField p e)),
    ASL (GaloisField p e) (Fin a₀ → GaloisField p e) ≤ tr ψ G →
    tr ψ G ≤ AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e) →
    ∀ a : Perm (Fin n), PreservesTupleOrbits 3 G a →
      ψ.permCongr a ∈ AGammaL (GaloisField p e) (Fin a₀ → GaloisField p e)

/-- **(D), family (Y).** A permutation preserving the `3`- and `4`-tuple orbit structures of
`ASp(B) ≤ G ≤ AΓSp(B)` lies in `AΓSp(B)`. -/
def AutY (hFTPGA : FTPGAffine) (hW : WittSymplectic) : Prop :=
  ∀ (p e m n : ℕ) [Fact p.Prime] (he : 1 ≤ e) (hm : 4 ≤ m)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)),
    B.IsAlt → B.Nondegenerate →
    ∀ (G : Subgroup (Perm (Fin n))) (ψ : Fin n ≃ (Fin m → GaloisField p e)),
    ASp (GaloisField p e) B ≤ tr ψ G → tr ψ G ≤ AGammaSp (GaloisField p e) B →
    ∀ a : Perm (Fin n), PreservesTupleOrbits 3 G a → PreservesTupleOrbits 4 G a →
      ψ.permCongr a ∈ AGammaSp (GaloisField p e) B

/-- **(D), family (Y2).** The case `q = 2`: a permutation preserving the `3`- and `4`-tuple orbit
structures of `ASp(B) ≤ G ≤ AΓSp(B) = ASp(B)` lies in `ASp(B)`. -/
def AutY2 (hW : WittSymplectic) : Prop :=
  ∀ (p e m n : ℕ) [Fact p.Prime] (he : 1 ≤ e) (hm : 4 ≤ m)
    (hK : Nat.card (GaloisField p e) = 2)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e)),
    B.IsAlt → B.Nondegenerate →
    ∀ (G : Subgroup (Perm (Fin n))) (ψ : Fin n ≃ (Fin m → GaloisField p e)),
    ASp (GaloisField p e) B ≤ tr ψ G → tr ψ G ≤ AGammaSp (GaloisField p e) B →
    ∀ a : Perm (Fin n), PreservesTupleOrbits 3 G a → PreservesTupleOrbits 4 G a →
      ψ.permCongr a ∈ AGammaSp (GaloisField p e) B

/-- **(D), family (Q).** A permutation preserving the `3`- and `4`-tuple orbit structures of
`Sp_{2d}(2)` on `Ω^ε` lies in `Sp_{2d}(2)`. -/
def AutQ (hWQ : WittQuadraticChar2) : Prop :=
  ∀ (d : ℕ) (ε : ℤ) (n : ℕ), 3 ≤ d → (ε = 1 ∨ ε = -1) →
    ∀ (G : Subgroup (Perm (Fin n))) (ψ : Fin n ≃ OmegaEps (stdSympF2 d) d ε),
    tr ψ G = Sp2dOmega d ε →
    ∀ a : Perm (Fin n), PreservesTupleOrbits 3 G a → PreservesTupleOrbits 4 G a →
      ψ.permCongr a ∈ Sp2dOmega d ε

end GaloisGroups.E2E.OuterSubs
