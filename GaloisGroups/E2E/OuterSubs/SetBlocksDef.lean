import GaloisGroups.E2E.Geometry.CompLine
import Mathlib.Data.Finset.Sort

/-!
# The 3-subset orbit partition: definitions

`setBlocks3` forgets the order of an ordered triple, turning a partition of the injective
3-tuples into one of the 3-subsets. The definitions live in this low module so that both
`SetBlocks.lean` (the proof that `TupOK` becomes `OrbitOK`) and the coordinatization program can use
them.

Uncharged local steps of `setBlocks3`: one map over the `n (n-1) (n-2)` tuples and one dedup per
block; `O(n^3)` in time and memory.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

/-- The underlying 3-subset of an injective 3-tuple. -/
def tripleSet {n : ℕ} (x : Fin 3 ↪ Fin n) : Finset (Fin n) := {x 0, x 1, x 2}

/-- The forgetful map on a block of ordered triples. -/
def setBlock3 {n : ℕ} (B : List (Fin 3 ↪ Fin n)) : List (Finset (Fin n)) :=
  (B.map tripleSet).dedup

/-- **The orbit partition of the 3-subsets**, read from the orbit partition of the ordered
3-tuples. -/
def setBlocks3 {n : ℕ} (out : List (List (Fin 3 ↪ Fin n))) : List (List (Finset (Fin n))) :=
  out.map setBlock3

theorem map_tripleSet {n : ℕ} (x : Fin 3 ↪ Fin n) (π : Perm (Fin n)) :
    (tripleSet x).map π.toEmbedding = tripleSet (x.trans π.toEmbedding) := by
  simp [tripleSet, Finset.map_insert]

end GaloisGroups.E2E.OuterSubs
