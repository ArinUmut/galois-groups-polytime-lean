import GaloisGroups.E2E.Geometry.Y2Form
import GaloisGroups.E2E.Geometry.YZ2
import GaloisGroups.E2E.Geometry.CompPerm

/-!
# Family (Y), q = 2: the computable algorithm (step 1)

For the completion relation `cp`, the origin `o`, the dimension `m`, the block head `T₀` and the orbit
data `outS` on `3`-subsets:

* `cc x = coordsY2 cp o m x`: the coordinates; `frameQ cp o j`: the `j`-th frame label;
* `gramM`: `gramM i j = 0` iff `zrB outS T₀ o (frameQ i) (frameQ j)` (for the pair `i, j`);
* `check2`: the form `bformD gramM` is nondegenerate and its zero set from the origin is `zrB`;
* `perm2 Op`: the label permutation induced by a map `Op` of coordinate vectors;
* `gens2`: translations `x ↦ x + e_i` and the transvections `x ↦ x + B'(c y, x) c y`.

Uncharged local work: `check2` is `n²` evaluations of the `m²`-term form; `perm2` is `n` label searches.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ} [NeZero n] (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (m : ℕ)
  (outS : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n))

/-- The frame label `j`. -/
def frameQ (j : ℕ) : Fin n := firstNone (m := m) o (asgR cp o j)

/-- The coordinates. -/
def cc (x : Fin n) : Fin m → ZMod 2 := coordsY2 cp o m x

/-- The Gram bits. -/
def gramM : Fin m → Fin m → ZMod 2 := fun i j =>
  if zrB outS T₀ o (frameQ cp o m i.1) (frameQ cp o m j.1) = true then 0 else 1

/-- The check. -/
def check2 : Bool :=
  (List.finRange n).all (fun x => decide (x = o) ||
      (List.finRange n).any fun y => decide (bformD (gramM cp o m outS T₀) (cc cp o m x) (cc cp o m y) = 1)) &&
    (List.finRange n).all fun x => (List.finRange n).all fun y =>
      decide (zrB outS T₀ o x y = true ↔ bformD (gramM cp o m outS T₀) (cc cp o m x) (cc cp o m y) = 0)

/-- The label with the given coordinates. -/
def labelOf2 (w : Fin m → ZMod 2) : Fin n :=
  ((List.finRange n).find? fun y => decide (cc cp o m y = w)).getD dflt

/-- The label permutation of a map of coordinate vectors. -/
def perm2 (Op : (Fin m → ZMod 2) → (Fin m → ZMod 2)) : Perm (Fin n) :=
  permOfFun fun x => labelOf2 cp o m (Op (cc cp o m x))

/-- The generators. -/
def gens2 : List (Perm (Fin n)) :=
  (List.finRange m).map (fun i => perm2 cp o m fun w => w + unitV m i.1) ++
    (List.finRange n).map fun y => perm2 cp o m fun w =>
      w + bformD (gramM cp o m outS T₀) (cc cp o m y) w • cc cp o m y

end GaloisGroups.E2E.Geometry
