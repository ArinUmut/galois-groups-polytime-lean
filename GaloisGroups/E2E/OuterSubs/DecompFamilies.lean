import GaloisGroups.E2E.OuterSubs.Decomp

/-!
# The decompositions in the labels `Fin n`, family by family

`Decomp.lean` proves the decomposition at the model level for family (L) and the trivial cases, and
transports it along `tr`. This file states the family theorems in the labels `Fin n`:

* (Q) and (Y2): `S = A`, so `hasCyclicDecomp_self` applies (for (Y2) after `AGammaSp = ASp`,
  `Geometry/Y2.lean:64`);
* (L): `decomp_L`, proved in `Decomp.lean`;
* (P): `decomp_P`, reduced to the model-level statement `PGammaLModelDecomp` (the step that is not
  formalised, see `NOTES_DECOMP.md`);
* (Y): `decomp_Y`, reduced to the model-level statement `AGammaSpModelDecomp`.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- The model-level statement for family (P). -/
def PGammaLModelDecomp : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d : ℕ) [NeZero d], 3 ≤ d →
    HasCyclicDecomp (PSL K (Fin d → K)) (PGammaL K (Fin d → K))

/-- The model-level statement for family (Y). -/
def AGammaSpModelDecomp : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (m : ℕ) [NeZero m]
    (B : LinearMap.BilinForm K (Fin m → K)),
    B.IsAlt → B.Nondegenerate → HasCyclicDecomp (ASp K B) (AGammaSp K B)

/-- **Family (P) in the labels `Fin n`.** -/
theorem decomp_P (hP : PGammaLModelDecomp) (p e d n : ℕ) [Fact p.Prime] (he : 1 ≤ e) (hd : 3 ≤ d)
    (ψ : Fin n ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e)) :
    HasCyclicDecomp (tr ψ.symm (PSL (GaloisField p e) (Fin d → GaloisField p e)))
      (tr ψ.symm (PGammaL (GaloisField p e) (Fin d → GaloisField p e))) := by
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  haveI : NeZero d := ⟨by omega⟩
  have h := hP (GaloisField p e) d hd
  have hS : PSL (GaloisField p e) (Fin d → GaloisField p e) ≤
      PGammaL (GaloisField p e) (Fin d → GaloisField p e) := PSL_le_PGammaL
  have := hasCyclicDecomp_map hS h (Equiv.permCongrHom ψ.symm)
  simpa [tr] using this

/-- **Family (Y) in the labels `Fin n`.** -/
theorem decomp_Y (hY : AGammaSpModelDecomp) (p e m n : ℕ) [Fact p.Prime] (he : 1 ≤ e) (hm : 4 ≤ m)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e))
    (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin n ≃ (Fin m → GaloisField p e)) :
    HasCyclicDecomp (tr ι.symm (ASp (GaloisField p e) B))
      (tr ι.symm (AGammaSp (GaloisField p e) B)) := by
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  haveI : NeZero m := ⟨by omega⟩
  have h := hY (GaloisField p e) m B hBa hBn
  have hS : ASp (GaloisField p e) B ≤ AGammaSp (GaloisField p e) B :=
    affineImage_mono _ _ (fun g hg => Sp_le_GammaSp (GaloisField p e) B hg)
  have := hasCyclicDecomp_map hS h (Equiv.permCongrHom ι.symm)
  simpa [tr] using this

/-- **Family (Y2) in the labels `Fin n`**: `S = A` once `AGammaSp = ASp` is used. -/
theorem decomp_Y2 (p e m n : ℕ) [Fact p.Prime]
    (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e))
    (hAG : AGammaSp (GaloisField p e) B = ASp (GaloisField p e) B)
    (ι : Fin n ≃ (Fin m → GaloisField p e)) :
    HasCyclicDecomp (tr ι.symm (ASp (GaloisField p e) B))
      (tr ι.symm (AGammaSp (GaloisField p e) B)) := by
  rw [hAG]
  exact hasCyclicDecomp_self _

end GaloisGroups.E2E.OuterSubs
