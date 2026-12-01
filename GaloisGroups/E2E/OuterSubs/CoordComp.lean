import GaloisGroups.E2E.Geometry.CompP2
import GaloisGroups.E2E.Geometry.CompFrameC
import GaloisGroups.E2E.Interface.Computable

/-!
# Composition of two computable coordinatizations

Given a line relation `Lr` on the residue side with frame `Fr`, a line relation `Lc` on the complex
side with frame `Fc`, and a map `φ` between the two base lines, the composed point permutation sends
a residue point `x` to the complex label whose coordinates are `φ` applied to the residue
coordinates of `x`.

Uncharged local work: `cvec` is `O(n * (k + 3))`, `labelOf` is `n` calls of `projEqV`
(`O(n * |base| * (k + 3))`), and `permOfFun` is `O(n^2)`; the total is `O(n^2 (k + 3)^2)`.
-/

namespace GaloisGroups.E2E.OuterSubs

open Equiv GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- **The composed point permutation of two coordinatizations.** -/
def coordComp {n k : ℕ} [NeZero n] (Lc Lr : Fin n → Fin n → Fin n → Bool)
    (Fc Fr : FrameC n k) (φ : Fin n → Fin n) : Perm (Fin n) :=
  permOfFun fun x => labelOf Lc Fc (fun i => φ (cvec Lr Fr x i))

/-- The `i`-th power of `g` in a multiplicative table. -/
def tablePow {n : ℕ} (mul : Fin n → Fin n → Fin n) (one g : Fin n) : ℕ → Fin n
  | 0 => one
  | i + 1 => mul (tablePow mul one g i) g

/-- The map `g^i ↦ h^i` (with `zeroR ↦ zeroC`), read off a multiplicative table. -/
def tableMap {n : ℕ} (mulR : Fin n → Fin n → Fin n) (oneR : Fin n)
    (mulC : Fin n → Fin n → Fin n) (oneC : Fin n) (g h zeroR zeroC : Fin n)
    (x : Fin n) : Fin n :=
  if x = zeroR then zeroC
  else ((List.range n).find? (fun i => tablePow mulR oneR g i = x)).map
    (fun i => tablePow mulC oneC h i) |>.getD x

/-- A table isomorphism between the two base lines. -/
def IsTableIso {n : ℕ} (baseR baseC : List (Fin n))
    (addR mulR : Fin n → Fin n → Fin n) (zeroR oneR : Fin n)
    (addC mulC : Fin n → Fin n → Fin n) (zeroC oneC : Fin n)
    (φ : Fin n → Fin n) : Prop :=
  φ zeroR = zeroC ∧ φ oneR = oneC ∧
    ∀ x, x ∈ baseR → ∀ y, y ∈ baseR →
      ((φ x ∈ baseC ∧ (φ x = φ y → x = y)) ∧
        φ (addR x y) = addC (φ x) (φ y)) ∧
        φ (mulR x y) = mulC (φ x) (φ y)

/-- The check that `φ` is a table isomorphism on the base line. -/
def checkTableIso {n : ℕ} (baseR baseC : List (Fin n))
    (addR mulR : Fin n → Fin n → Fin n) (zeroR oneR : Fin n)
    (addC mulC : Fin n → Fin n → Fin n) (zeroC oneC : Fin n)
    (φ : Fin n → Fin n) : Bool :=
  decide (φ zeroR = zeroC) && decide (φ oneR = oneC) &&
    baseR.all fun x => baseR.all fun y =>
      decide (φ x ∈ baseC) && decide (φ x = φ y → x = y) &&
        decide (φ (addR x y) = addC (φ x) (φ y)) &&
          decide (φ (mulR x y) = mulC (φ x) (φ y))

theorem checkTableIso_iff {n : ℕ} (baseR baseC : List (Fin n))
    (addR mulR : Fin n → Fin n → Fin n) (zeroR oneR : Fin n)
    (addC mulC : Fin n → Fin n → Fin n) (zeroC oneC : Fin n)
    (φ : Fin n → Fin n) :
    checkTableIso baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC φ = true ↔
      IsTableIso baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC φ := by
  simp only [checkTableIso, IsTableIso, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    and_assoc]

/-- **The table-isomorphism search**: try every pair `(g, h)` of base elements, build the map
`g^i ↦ h^i` and keep the first one that passes the table check. At most `q^2` candidates, each
checked in `O(q^2)`, so `O(q^4)` local work with `q ≤ n`. -/
def findTableIso {n : ℕ} (baseR baseC : List (Fin n))
    (addR mulR : Fin n → Fin n → Fin n) (zeroR oneR : Fin n)
    (addC mulC : Fin n → Fin n → Fin n) (zeroC oneC : Fin n) :
    Option (Fin n → Fin n) :=
  baseR.findSome? fun g =>
    baseC.findSome? fun h =>
      let φ := tableMap mulR oneR mulC oneC g h zeroR zeroC
      if checkTableIso baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC φ then some φ else none

end GaloisGroups.E2E.OuterSubs
