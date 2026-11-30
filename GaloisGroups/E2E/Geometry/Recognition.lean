import GaloisGroups.E2E.Geometry.DispatchCorrect3
import GaloisGroups.E2E.Geometry.WP5Bridge
import GaloisGroups.E2E.Geometry.Prop45
import GaloisGroups.E2E.Interface.Contracts

/-!
# The recognition program and the contract

`recogProg progR progT f a`: ask the orbits of `G` on `3`-subsets (`progR f a 3`) and on injective `3`-
and `4`-tuples (`progT f a 3`, `progT f a 4`) and run the pure decision `recogLocal`.

Uncharged local steps: all of `recogLocal` (see `Dispatch.lean`). Charged: the three orbit programs.

`OrbAlg`, `TupAlg`, `RecAlg` are `IsResolventOrbitsAlg`, `IsResolventTupleOrbitsAlg`, `IsRecognitionAlg`
of `E2E.Interface.Contracts2` with the answer-size predicate `AnsSizeBound` as a parameter `AB`
(instantiate `AB := AnsSizeBound`; the definitions agree after unfolding).

`recogProg_correct`: under the orbit programs' contracts, `OuterQuotientSpec`, `QuadFormFacts`,
`SymplecticTransvectionsGenerate` (L†), `recogProg progR progT` satisfies `RecAlg`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Polynomial

/-- Programs computing orbits on injective `t`-tuples. -/
abbrev TupProg : Type :=
  (f : ℤ[X]) → List (ℚ × ℚ) → (t : ℕ) → GProg (List (List (Fin t ↪ Fin f.natDegree)))

/-- The recognition program. -/
def recogProg
    (progR : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List (Finset (Fin f.natDegree)))))
    (progT : TupProg) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)) × List (Perm (Fin f.natDegree)))) :=
  progR f a 3 >>= fun out3 => progT f a 3 >>= fun outT3 => progT f a 4 >>= fun outT4 =>
    pure (recogLocal f.natDegree out3 outT3 outT4)

/-- `IsResolventOrbitsAlg` with the answer-size predicate `AB`. -/
def OrbAlg (AB : GOracle → Prop)
    (prog : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List (Finset (Fin f.natDegree))))) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ t, GoodInput f a ℓ →
      let out := (prog f a t).run O
      (∀ B ∈ out, ∀ S ∈ B, S.card = t) ∧
      (∀ S : Finset (Fin f.natDegree), S.card = t → ∃ B ∈ out, S ∈ B) ∧
      ∀ S T : Finset (Fin f.natDegree), S.card = t → T.card = t →
        ((∃ B ∈ out, S ∈ B ∧ T ∈ B) ↔ ∃ π ∈ GalLab f ℓ, S.map π.toEmbedding = T)) ∧
    (AB O → ∀ t : ℕ, ∃ K : ℕ, ∀ f a, (prog f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K)

/-- `IsResolventTupleOrbitsAlg` with the answer-size predicate `AB`. -/
def TupAlg (AB : GOracle → Prop) (prog : TupProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ t, GoodInput f a ℓ →
      let out := (prog f a t).run O
      (∀ x : Fin t ↪ Fin f.natDegree, ∃ B ∈ out, x ∈ B) ∧
      ∀ x y : Fin t ↪ Fin f.natDegree,
        ((∃ B ∈ out, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y)) ∧
    (AB O → ∀ t : ℕ, ∃ K : ℕ, ∀ f a, (prog f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K)

/-- `IsRecognitionAlg` with the answer-size predicate `AB`. -/
def RecAlg (AB : GOracle → Prop)
    (prog : (f : ℤ[X]) → List (ℚ × ℚ) →
      GProg (Option (List (Perm (Fin f.natDegree)) × List (Perm (Fin f.natDegree))))) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → ∀ f a ℓ, GoodInput f a ℓ →
      (Prop45Hyp f ℓ → ∃ out, (prog f a).run O = some out) ∧
      ∀ S A, (prog f a).run O = some (S, A) → Prop45Hyp f ℓ →
        genGroup S ≤ GalLab f ℓ ∧ ((genGroup S).subgroupOf (GalLab f ℓ)).Normal ∧
        GalLab f ℓ ≤ genGroup A ∧ ((genGroup S).subgroupOf (genGroup A)).Normal ∧
        (∃ k, Subgroup.derivedSeries (genGroup A) k ≤ (genGroup S).subgroupOf (genGroup A)) ∧
        ((genGroup S).subgroupOf (genGroup A)).index ≤ f.natDegree) ∧
    (AB O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

theorem recogProg_run
    (progR : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List (Finset (Fin f.natDegree)))))
    (progT : TupProg) (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (recogProg progR progT f a).run O =
      recogLocal f.natDegree ((progR f a 3).run O) ((progT f a 3).run O) ((progT f a 4).run O) := by
  simp [recogProg]

theorem recogProg_cost
    (progR : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List (Finset (Fin f.natDegree)))))
    (progT : TupProg) (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (recogProg progR progT f a).cost O =
      (progR f a 3).cost O + (progT f a 3).cost O + (progT f a 4).cost O := by
  simp [recogProg, Nat.add_assoc]

end GaloisGroups.E2E.Geometry
