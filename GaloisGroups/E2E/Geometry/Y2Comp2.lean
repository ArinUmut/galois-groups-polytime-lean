import GaloisGroups.E2E.Geometry.Y2Comp1
import GaloisGroups.E2E.Geometry.PGen1

/-!
# Family (Y), q = 2: coordinates by doubling (computable layer, step 2)

`asgR cp o j`: after `j` rounds, the labels `x` with assigned coordinates `v ∈ 𝔽₂^m`. Round `j`: take the
first unassigned label `q`; assign `e_j` to `q` and, for every assigned `s ≠ o`, the coordinate of the
label `w` with `cp s q o w` (the completion of `s, q, o`) is the coordinate of `s` plus `e_j`.
`coordsY2 cp o m`: the coordinates after `m` rounds.

Uncharged local work: each round does `n` searches over `Fin n` for a pair `(s, w)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n m : ℕ}

/-- Partial coordinate assignments. -/
abbrev Asg (n m : ℕ) : Type := Fin n → Option (Fin m → ZMod 2)

/-- The unit vector `e_j` (`0` if `j ≥ m`). -/
def unitV (m j : ℕ) : Fin m → ZMod 2 := fun i => if i.1 = j then 1 else 0

/-- The first unassigned label (`o` if there is none). -/
def firstNone (o : Fin n) (A : Asg n m) : Fin n :=
  ((List.finRange n).find? fun x => (A x).isNone).getD o

/-- One round of the doubling. -/
def stepN (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (j : ℕ) (A : Asg n m) :
    Asg n m := fun w =>
  match A w with
  | some v => some v
  | none =>
    if w = firstNone o A then some (unitV m j)
    else
      match (List.finRange n).find? (fun s =>
          decide (s ≠ o) && (A s).isSome && cp s (firstNone o A) o w) with
      | some s => (A s).map (· + unitV m j)
      | none => none

/-- The initial assignment. -/
def asg0 (o : Fin n) : Asg n m := fun x => if x = o then some 0 else none

/-- The assignment after `j` rounds. -/
def asgR (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) : ℕ → Asg n m
  | 0 => asg0 o
  | j + 1 => stepN cp o j (asgR cp o j)

/-- The computed coordinates. -/
def coordsY2 (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (m : ℕ) (x : Fin n) :
    Fin m → ZMod 2 := (asgR cp o m x).getD 0

end GaloisGroups.E2E.Geometry
