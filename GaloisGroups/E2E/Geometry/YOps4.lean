import GaloisGroups.E2E.Geometry.YOps3
import GaloisGroups.E2E.Geometry.YGram7
import GaloisGroups.E2E.Geometry.CompAff7

/-!
# Family (Y), computable layer: the generator lists (step 1)

The coordinate maps `opSymp β βn v c` (symplectic transvection by the vector `v`), `opDiagB c`
(multiplication of the even coordinates by `c`), `opFrobY β` (coordinatewise `p`-th power followed by
the scaling `β^p/β` of the even coordinates of block `a`), their label permutations, and the lists

* `gensSY β βn = tlistA ++ sympL β βn` (generators of `S`),
* `gensAY β βn = gensSY ++ dgBL ++ frobYL β` (generators of `A`).

Uncharged local work: `sympL` has `n · q` entries, each `permA` costs `n` label searches over `Fin n`
with a form evaluation; `dgBL` has `q` entries; `frobYL` one.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) {k : ℕ}

/-- The symplectic transvection on coordinate vectors. -/
def opSymp (β βn : ℕ → FeN Lb bs) (v : Fin (k + 2) → FeN Lb bs) (c : FeN Lb bs)
    (w : Fin (k + 2) → FeN Lb bs) : Fin (k + 2) → FeN Lb bs :=
  fun j => aP Lb bs (k := k) (w j) (mP Lb bs (k := k) c (mP Lb bs (k := k) (bformC Lb bs β βn v w) (v j)))

/-- Multiplication of the even coordinates by `c`. -/
def opDiagB (c : FeN Lb bs) (w : Fin (k + 2) → FeN Lb bs) : Fin (k + 2) → FeN Lb bs :=
  fun j => if j.1 % 2 = 0 then mP Lb bs (k := k) c (w j) else w j

/-- The scaling factor `β^p / β` of the block `a`. -/
def sFac (β : ℕ → FeN Lb bs) (a : ℕ) : FeN Lb bs :=
  mP Lb bs (k := k) (powP (LHatB Lb (affO bs)) (affFrame Lb bs k) (β a)
      (charT (LHatB Lb (affO bs)) (affFrame Lb bs k))) (invP Lb bs (k := k) (β a))

/-- The Frobenius similitude on coordinate vectors. -/
def opFrobY (β : ℕ → FeN Lb bs) (w : Fin (k + 2) → FeN Lb bs) : Fin (k + 2) → FeN Lb bs :=
  fun j => mP Lb bs (k := k) (if j.1 % 2 = 0 then sFac Lb bs (k := k) β (j.1 / 2) else oP Lb bs (k := k))
    (powP (LHatB Lb (affO bs)) (affFrame Lb bs k) (w j) (charT (LHatB Lb (affO bs)) (affFrame Lb bs k)))

/-- The label permutations of the symplectic transvections. -/
def sympL (β βn : ℕ → FeN Lb bs) : List (Perm (Fin n)) :=
  (List.finRange n).flatMap fun y => (baseL Lb bs (k := k)).map fun c =>
    permA Lb bs (opSymp Lb bs (k := k) β βn (acoord (k := k) Lb bs y) c)

/-- The label permutations of the scalings. -/
def dgBL : List (Perm (Fin n)) :=
  ((baseL Lb bs (k := k)).filter fun c => decide (c ≠ zP Lb bs (k := k))).map fun c =>
    permA Lb bs (opDiagB Lb bs (k := k) c)

/-- The label permutation of the Frobenius similitude. -/
def frobYL (β : ℕ → FeN Lb bs) : List (Perm (Fin n)) :=
  [permA Lb bs (opFrobY Lb bs (k := k) β)]

/-- The generators of `S` in family (Y). -/
def gensSY (β βn : ℕ → FeN Lb bs) : List (Perm (Fin n)) :=
  tlistA Lb bs (k := k) ++ sympL Lb bs (k := k) β βn

/-- The generators of `A` in family (Y). -/
def gensAY (β βn : ℕ → FeN Lb bs) : List (Perm (Fin n)) :=
  gensSY Lb bs (k := k) β βn ++ dgBL Lb bs (k := k) ++ frobYL Lb bs (k := k) β

end GaloisGroups.E2E.Geometry
