import GaloisGroups.E2E.Geometry.AffineClosure
import GaloisGroups.E2E.Geometry.CompBase

/-!
# The projective closure as a computable line structure (computable layer, affine step 1)

For a Boolean line relation `Lb` on `Fin n` and an origin `o`, the directions (parallel classes) are
represented by the canonical points `r` of the lines through `o` (`isRep`: `r ≠ o` is the least point
of the line `o r` other than `o`); `dirs` is the list of representatives, `hatN = n + |dirs|`, and
`decode : Fin hatN → Fin n ⊕ Fin n` reads an index as a point `inl a` or a direction `inr r`
(`a < n`, resp. `r = dirs[i - n]`).

`LHatB` is the line relation `LHat` of `AffineClosure` in this representation, computed from
`lineFin`, `spanC` and finite set comparisons (`ParToB`, `LHatS`).

For the affine space `K^m` (`|K| ≥ 3`) with `IsLineIso L AffOnLine ι`, `hatEquiv` is an equivalence
`Hat L o ≃ Fin hatN` with `isLineIso_hatEquiv : IsLineIso (LHat L o) (LR LHatB) hatEquiv`
(the abstract construction is isomorphic to the computed one).

Uncharged local work: `lineFin`: one pass over `Fin n`; `isRep`: `n` join tests per candidate;
`ParToB`: two `lineFin` and one `spanC`; `LHatS`: a constant number of these.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n)

/-- The points of the join of `a` and `b`. -/
def lineFin (a b : Fin n) : Finset (Fin n) := Finset.univ.filter fun z => OnJb Lb a b z = true

theorem coe_lineFin (a b : Fin n) : (lineFin Lb a b : Set (Fin n)) = lineSet (LR Lb) a b := by
  ext z
  simp [lineFin, lineSet, OnJb_iff]

/-- `r` is the canonical representative of its direction at `o`. -/
def isRep (r : Fin n) : Bool :=
  decide (r ≠ o ∧ ∀ z : Fin n, z ≠ o → OnJb Lb o r z = true → r ≤ z)

/-- The canonical representatives. -/
def dirs : List (Fin n) := (List.finRange n).filter (isRep Lb o)

/-- The number of points of the projective closure. -/
def hatN : ℕ := n + (dirs Lb o).length

/-- Points and directions of the projective closure by index. -/
def decode (i : Fin (hatN Lb o)) : Fin n ⊕ Fin n :=
  if h : i.1 < n then Sum.inl ⟨i.1, h⟩ else Sum.inr ((dirs Lb o).getD (i.1 - n) o)

/-- The direction `r` is parallel to the line `ab`. -/
def ParToB (a b r : Fin n) : Bool :=
  decide (lineFin Lb o r = lineFin Lb a b) ||
    (decide (Disjoint (lineFin Lb o r) (lineFin Lb a b)) &&
      decide (lineFin Lb o r ⊆ spanC Lb {o, a, b}))

/-- The lines of the closure, on points and directions. -/
def LHatS : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin n ⊕ Fin n → Bool
  | .inl a, .inl b, .inl c => OnJb Lb a b c
  | .inl a, .inl b, .inr r => ParToB Lb o a b r
  | .inl a, .inr r, .inl c => decide (c = a) || ParToB Lb o a c r
  | .inl _, .inr r, .inr r' => decide (r' = r)
  | .inr r, .inl b, .inl c => decide (c = b) || ParToB Lb o b c r
  | .inr r, .inl _, .inr r' => decide (r' = r)
  | .inr _, .inr _, .inl _ => false
  | .inr r, .inr r', .inr r'' =>
      decide (lineFin Lb o r'' ⊆ spanC Lb (lineFin Lb o r ∪ lineFin Lb o r'))

/-- The line relation of the projective closure on `Fin hatN`. -/
def LHatB (i j l : Fin (hatN Lb o)) : Bool := LHatS Lb o (decode Lb o i) (decode Lb o j) (decode Lb o l)

end GaloisGroups.E2E.Geometry
