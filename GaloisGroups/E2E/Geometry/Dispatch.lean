import GaloisGroups.E2E.Geometry.YAffine
import GaloisGroups.E2E.Geometry.Y2Sound2
import GaloisGroups.E2E.Geometry.CompVY
import GaloisGroups.E2E.Geometry.CompP6

/-!
# The recognition: the computable decision (dispatcher)

`recogLocal n out3 outT3 outT4` (pure, computable): from the orbits of `G` on `3`-subsets (`out3`), on
injective `3`-tuples (`outT3`) and on injective `4`-tuples (`outT4`) compute the generator lists of
`(S, A)`.

1. `cstarNEB out3`: some three distinct labels are collinear for `lineB out3` (`C_* ≠ ∅`). Then
   `vyB (lineB out3)` decides between family (P) (`transvList`, `gensA`, dimension `kP + 3` from the
   line size `q + 1`) and the affine branch (`affGens`, dimension `k + 2` from the line size `q`).
2. Otherwise (`C_* = ∅`, `q = 2`): `n` a power of two means family (Y) with `q = 2`: the first block
   head passing `check2` gives `gens2`; else family (Q): `qGens`.

Uncharged local work: `cstarNEB` is `n³` evaluations of `lineB`; `vyB` is `n⁵` evaluations of `OnJb`;
the branches are those of `compP_correct`, `affGens`, `y2Gens`; `qGens` is `n²` generators, each `n`
searches over `Fin n`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ}

/-- `C_* ≠ ∅`: three distinct collinear labels. -/
def cstarNEB (out3 : List (List (Finset (Fin n)))) : Bool :=
  (List.finRange n).any fun x => (List.finRange n).any fun y => (List.finRange n).any fun z =>
    decide (x ≠ y ∧ x ≠ z ∧ y ≠ z) && lineB out3 x y z

/-- The number of labels on the line through the labels `0` and `1`. -/
def lineSizeB (out3 : List (List (Finset (Fin n)))) : ℕ :=
  if h : 2 ≤ n then
    ((List.finRange n).filter fun z => lineB out3 ⟨0, by omega⟩ ⟨1, by omega⟩ z).length
  else 0

/-- The dimension parameter `k` of the affine branch (`n = q^{k+2}`, `q` the line size). -/
def affK (out3 : List (List (Finset (Fin n)))) : ℕ := Nat.log (lineSizeB out3) n - 2

/-- The dimension parameter `k` of the projective branch (`n = (q^{k+3} - 1)/(q - 1)`, line size `q+1`). -/
def projK (out3 : List (List (Finset (Fin n)))) : ℕ :=
  Nat.log (lineSizeB out3 - 1) (n * (lineSizeB out3 - 2) + 1) - 3

/-- `n` is a power of two. -/
def isPow2 (n : ℕ) : Bool := decide (2 ^ Nat.log 2 n = n)

variable [NeZero n]

/-- The first block head passing `check2`. -/
def y2Found (out3 : List (List (Finset (Fin n)))) (outT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 : List (List (Fin 4 ↪ Fin n))) (m : ℕ) (o : Fin n) : Option (Finset (Fin n)) :=
  (out3.filterMap List.head?).find? (check2 (complB outT3 outT4) o m out3)

/-- The generators of (Y) with `q = 2`. -/
def y2Gens (out3 : List (List (Finset (Fin n)))) (outT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 : List (List (Fin 4 ↪ Fin n))) (m : ℕ) (o : Fin n) :
    Option (List (Perm (Fin n)) × List (Perm (Fin n))) :=
  match y2Found out3 outT3 outT4 m o with
  | some T₀ => some (gens2 (complB outT3 outT4) o m out3 T₀, gens2 (complB outT3 outT4) o m out3 T₀)
  | none => none

/-- The partner of `z` in the class of the pair `(x, y)` (family (Q)). -/
def qPartner (outT3 : List (List (Fin 3 ↪ Fin n))) (outT4 : List (List (Fin 4 ↪ Fin n)))
    (x y z : Fin n) : Fin n :=
  if z = x then y else if z = y then x else
    ((List.finRange n).find? fun w => complB outT3 outT4 x y z w).getD z

/-- The involution of the class of the pair `(x, y)` (family (Q)). -/
def qGen (outT3 : List (List (Fin 3 ↪ Fin n))) (outT4 : List (List (Fin 4 ↪ Fin n)))
    (x y : Fin n) : Perm (Fin n) := permOfFun (qPartner outT3 outT4 x y)

/-- The generators of (Q): one involution for each pair of distinct labels. -/
def qGens (outT3 : List (List (Fin 3 ↪ Fin n))) (outT4 : List (List (Fin 4 ↪ Fin n))) :
    List (Perm (Fin n)) :=
  (List.finRange n).flatMap fun x => (List.finRange n).filterMap fun y =>
    if x < y then some (qGen outT3 outT4 x y) else none

end GaloisGroups.E2E.Geometry

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

/-- **The recognition** (pure part). -/
def recogLocal (n : ℕ) (out3 : List (List (Finset (Fin n)))) (outT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 : List (List (Fin 4 ↪ Fin n))) :
    Option (List (Perm (Fin n)) × List (Perm (Fin n))) :=
  if hn : n = 0 then none else
  haveI : NeZero n := ⟨hn⟩
  if cstarNEB out3 then
    if vyB (lineB out3) then
      some (transvList (lineB out3) (gFrame (lineB out3) (projK out3)),
        gensA (lineB out3) (gFrame (lineB out3) (projK out3)))
    else some (affGens out3 (affK out3) dflt)
  else if isPow2 n then y2Gens out3 outT3 outT4 (Nat.log 2 n) dflt
  else some (qGens outT3 outT4, qGens outT3 outT4)

end GaloisGroups.E2E.Geometry
