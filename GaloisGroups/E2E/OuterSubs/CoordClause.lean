import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.CoordRun
import GaloisGroups.E2E.OuterSubs.ResidueReductionMain
import GaloisGroups.E2E.OuterSubs.CoordBridge
import GaloisGroups.E2E.NumberTheoryProg.P49Res2
import GaloisGroups.E2E.NumberTheoryProg.P49Read
import GaloisGroups.E2E.NumberTheory.FrobLab
import GaloisGroups.E2E.NumberTheoryProg.P49Correct

/-!
# The coordinatization clause at good primes

For a prime `p` avoiding `disc f` and the discriminants of the two tuple resolvents, the
coordinatization program succeeds and every solution differs from every residue labelling by a
permutation that preserves the `3`- and `4`-tuple orbit partitions. The automorphism theorems (D)
then put this permutation in the model group.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}

/-- A separating constant is found by `candsP`. -/
theorem exists_cands_some (hO : Level0Spec O) (hg : GoodInput f a ℓ) (t : ℕ) :
    ∃ c : ℕ, ((candsP f a t).run O).find? (fun q => q.2) = some (c, true) := by
  classical
  have hf := hg.1
  set N := Fintype.card (Fin t ↪ Fin f.natDegree) with hN
  obtain ⟨c, hc1, hcle, hinj⟩ := exists_tuple_injective (f := f) ℓ t
  rw [← hN] at hcle
  have hrun : (candsP f a t).run O =
      (List.range (t * N ^ 2 + 1)).map
        (fun k => (k + 1, (injCheckP f a t (k + 1)).run O)) := by
    simp only [candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList, hN]
  have hmem : (c, true) ∈ (candsP f a t).run O := by
    rw [hrun]
    refine List.mem_map.2 ⟨c - 1, List.mem_range.2 ?_, ?_⟩
    · omega
    · have hc : c - 1 + 1 = c := Nat.sub_add_cancel hc1
      rw [hc]
      exact Prod.ext rfl ((injCheck_spec hO hg t c hc1).2 hinj)
  have his : (((candsP f a t).run O).find? (fun q => q.2)).isSome := by
    rw [List.find?_isSome]
    exact ⟨(c, true), hmem, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 his
  have hq2 : q.2 = true := List.find?_some hq
  refine ⟨q.1, ?_⟩
  obtain ⟨c', b⟩ := q
  simp only at hq hq2 ⊢
  rw [hq, hq2]

end GaloisGroups.E2E.OuterSubs
