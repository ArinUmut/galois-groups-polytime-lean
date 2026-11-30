import GaloisGroups.E2E.Geometry.CompAff7
import GaloisGroups.E2E.Geometry.YZ2
import GaloisGroups.E2E.Geometry.YIndep2
import GaloisGroups.E2E.Geometry.YSeq

/-!
# Family (Y), computable layer: the Gram scalars (step 1)

Table operations on the computed closure (`aP`, `mP`, `zP`, `oP`, `negP`, `invP`) and the Gram
computation. With `m = k + 2` coordinates and blocks `a < m / 2` pairing the coordinates `2a, 2a + 1`
(the frame points `bs 1, …, bs m` of a symplectic greedy sequence), the form is
`bformC β v w = Σ_a (β a · v_{2a} w_{2a+1} + (−β a) · v_{2a+1} w_{2a})`.
`gramZ a`: the label with coordinates `e_1 + v e_{2a+1}` that is `zrB`-related to the label with
coordinates `e_0 + e_{2a}` (the label found first); `gramB a = −v⁻¹` for `a ≥ 1`, `gramB 0 = 1`.

Uncharged local work: each function is a bounded number of passes over `Fin n` and the coordinate
vectors, with table operations.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) {k : ℕ}

section Defs

/-- The table elements of the computed closure. -/
abbrev FeN := Fin (hatN Lb (affO bs))

/-- Addition. -/
def aP (a b : FeN Lb bs) : FeN Lb bs := addP (LHatB Lb (affO bs)) (affFrame Lb bs k) a b

/-- Multiplication. -/
def mP (a b : FeN Lb bs) : FeN Lb bs := mulP (LHatB Lb (affO bs)) (affFrame Lb bs k) a b

/-- Zero. -/
def zP : FeN Lb bs := zeroP (affFrame Lb bs k)

/-- One. -/
def oP : FeN Lb bs := oneP (affFrame Lb bs k)

/-- The elements of the base line. -/
def baseL : List (FeN Lb bs) := baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)

/-- Negation, by search. -/
def negP (a : FeN Lb bs) : FeN Lb bs :=
  ((baseL Lb bs (k := k)).find? fun t => decide (aP Lb bs (k := k) a t = zP Lb bs (k := k))).getD (zP Lb bs (k := k))

/-- Inverse, by search. -/
def invP (a : FeN Lb bs) : FeN Lb bs :=
  ((baseL Lb bs (k := k)).find? fun t => decide (mP Lb bs (k := k) a t = oP Lb bs (k := k))).getD (zP Lb bs (k := k))

/-- The entry `i` of a coordinate vector (`0` outside the range). -/
def ent (v : Fin (k + 2) → FeN Lb bs) (i : ℕ) : FeN Lb bs :=
  if h : i < k + 2 then v ⟨i, h⟩ else zP Lb bs (k := k)

/-- The block form with scalars `β` and `−β`. -/
def bformC (β βn : ℕ → FeN Lb bs) (v w : Fin (k + 2) → FeN Lb bs) : FeN Lb bs :=
  (List.range ((k + 2) / 2)).foldl
    (fun acc a => aP Lb bs (k := k) acc
      (aP Lb bs (k := k) (mP Lb bs (k := k) (β a) (mP Lb bs (k := k) (ent Lb bs v (2 * a)) (ent Lb bs w (2 * a + 1))))
        (mP Lb bs (k := k) (βn a) (mP Lb bs (k := k) (ent Lb bs v (2 * a + 1)) (ent Lb bs w (2 * a))))))
    (zP Lb bs (k := k))

/-- The shape of the coordinates `e_1 + v e_{2a+1}`, `v ≠ 0`. -/
def shapeB (a : ℕ) (w : Fin (k + 2) → FeN Lb bs) : Bool :=
  decide (ent Lb bs w 1 = oP Lb bs (k := k) ∧ ent Lb bs w (2 * a + 1) ≠ zP Lb bs (k := k) ∧
    ∀ l : Fin (k + 2), l.1 ≠ 1 → l.1 ≠ 2 * a + 1 → w l = zP Lb bs (k := k))

/-- The coordinates `e_0 + e_{2a}`. -/
def ptVec (a : ℕ) : Fin (k + 2) → FeN Lb bs :=
  fun l => if l.1 = 0 ∨ l.1 = 2 * a then oP Lb bs (k := k) else zP Lb bs (k := k)

variable (out : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n))

/-- The label found for the block `a`. -/
def gramZ (a : ℕ) : Fin n :=
  ((List.finRange n).find? fun z =>
    shapeB Lb bs (k := k) a (acoord (k := k) Lb bs z) &&
      zrB out T₀ (affO bs) (labelOfA (k := k) Lb bs (ptVec Lb bs (k := k) a)) z).getD dflt

/-- The Gram scalar of the block `a`. -/
def gramB (a : ℕ) : FeN Lb bs :=
  if a = 0 then oP Lb bs (k := k)
  else negP Lb bs (k := k) (invP Lb bs (k := k) (ent Lb bs (acoord (k := k) Lb bs (gramZ Lb bs (k := k) out T₀ a)) (2 * a + 1)))

/-- The Gram scalars with negations. -/
def gramN (a : ℕ) : FeN Lb bs := negP Lb bs (k := k) (gramB Lb bs (k := k) out T₀ a)

/-- The run-time check: the dimension is even, all scalars nonzero, and the form vanishes exactly on the `zrB` pairs seen
from the origin. Uncharged local work: `n²` evaluations of the form. -/
def checkG : Bool :=
  decide ((k + 2) % 2 = 0) &&
  (List.range ((k + 2) / 2)).all (fun a => decide (gramB Lb bs (k := k) out T₀ a ≠ zP Lb bs (k := k))) &&
  (List.finRange n).all fun x => (List.finRange n).all fun y =>
    decide (zrB out T₀ (affO bs) x y = true ↔
      bformC Lb bs (gramB Lb bs (k := k) out T₀) (gramN Lb bs (k := k) out T₀) (acoord (k := k) Lb bs x)
        (acoord (k := k) Lb bs y) = zP Lb bs (k := k))

end Defs

end GaloisGroups.E2E.Geometry
