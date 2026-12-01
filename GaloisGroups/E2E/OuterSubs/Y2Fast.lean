import GaloisGroups.E2E.Geometry.Y2Alg
import GaloisGroups.E2E.Geometry.CompFrame

/-!
# Family (Y) with `q = 2`: the memoized assignment rounds

The public `coordsY2`/`asgR` (`Geometry/Y2Comp2.lean`) is a depth-`m` recursive function: every
round scans `Fin n` and re-evaluates the previous round, so a direct evaluation re-derives the
earlier rounds at every step and costs super-polynomially in `n`. This module computes the rounds
once, as a list `AsgL n m = List (Option (Fin m → ZMod 2))` read at index `j`, and keeps the list
of all rounds `roundsR cp o m` (`m + 1` entries). The transition `stepL` is the public `stepN`
reading the previous list; `asgL_round` states that the stored round `j` is `asgR cp o j` at every
label.

`frameQL`, `ccL`, `gramML`, `check2L`, `labelOf2L` and `y2Head3L` are the public
`frameQ`, `cc`, `gramM`, `check2`, `labelOf2` and `y2Head3` with the precomputed rounds in place
of the recursive calls; the `_eq` lemmas rewrite them back.

Uncharged local work, with `n` labels, `m = Nat.log 2 n` and `s` the total number of stored
3-sets in the orbit list:

* `roundsR`: `m` rounds, each writing an `n`-entry list after a first-unassigned scan and a
  completion-witness scan; a `getL` reads a list cell at cost `O(n)`, so a round is `O(n³)` cell
  reads in the worst case and the whole list costs `O(m n³)`; a lookup of a round is `O(m)`;
* `gramML`: `m²` form bits, each two frame lookups (`O(n² + m)`) and one `zrB` scan (`O(s)`);
* `check2L`: `O(n² (n + m² + s))`, the two `Fin n` passes of the public `check2` with the
  precomputed coordinates;
* `y2Head3L`: at most `h` block heads of `out3` (`h ≤ n³`), each one `check2L`.

So the whole program is a fixed polynomial in `n` (and `m = Nat.log 2 n`); no evaluation of the
public `coordsY2`/`asgR` recursion remains in it.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

variable {n m : ℕ}

/-- Partial assignments stored as a list over `Fin n`. -/
abbrev AsgL (_n m : ℕ) : Type := List (Option (Fin m → ZMod 2))

/-- The list of an assignment function. -/
def asgLOfFun (A : Asg n m) : AsgL n m := List.ofFn A

/-- The initial assignment, as a list. -/
def asg0L (o : Fin n) : AsgL n m := List.ofFn (asg0 o)

/-- The assignment of a label, read from a list. -/
def getL (A : AsgL n m) (x : Fin n) : Option (Fin m → ZMod 2) := A.getD x.1 none

theorem getL_ofFn (A : Asg n m) (x : Fin n) : getL (List.ofFn A) x = A x := by
  unfold getL
  rw [List.getD_eq_getElem?_getD]
  simp

/-- The first unassigned label, read from a list. -/
def firstNoneL (o : Fin n) (A : AsgL n m) : Fin n :=
  ((List.finRange n).find? fun x => (getL A x).isNone).getD o

theorem firstNoneL_eq (o : Fin n) (A : AsgL n m) :
    firstNoneL o A = firstNone o (fun x => getL A x) := rfl

/-- One round of the doubling, reading the previous list. -/
def stepL (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (j : ℕ) (A : AsgL n m) :
    AsgL n m :=
  List.ofFn fun w =>
    match getL A w with
    | some v => some v
    | none =>
      if w = firstNoneL o A then some (unitV m j)
      else
        match (List.finRange n).find? (fun s =>
            decide (s ≠ o) && (getL A s).isSome && cp s (firstNoneL o A) o w) with
        | some s => (getL A s).map (· + unitV m j)
        | none => none

theorem getL_stepL (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (j : ℕ)
    (A : AsgL n m) (x : Fin n) :
    getL (stepL cp o j A) x = stepN cp o j (fun y => getL A y) x := by
  unfold getL stepL stepN
  rw [List.getD_eq_getElem?_getD]
  simp only [List.getElem?_ofFn, dite_eq_left x.isLt]
  rfl

theorem stepL_asgLOfFun (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (j : ℕ)
    (A : Asg n m) : stepL cp o j (asgLOfFun A) = asgLOfFun (stepN cp o j A) := by
  unfold stepL asgLOfFun
  rw [List.ofFn_inj]
  funext w
  have hfn : firstNoneL o (List.ofFn A) = firstNone o A := by
    rw [firstNoneL_eq]
    congr 1
    funext x
    exact getL_ofFn A x
  simp only [getL_ofFn, hfn]
  rfl

/-- The rounds `0, …, j` for the fixed dimension `m`. -/
def roundsAux (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) :
    ℕ → List (AsgL n m)
  | 0 => [asg0L o]
  | j + 1 =>
    let prev := roundsAux cp o j
    prev ++ [stepL cp o j (prev.getD j (asg0L o))]

/-- The rounds `0, …, m`. -/
def roundsR (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (m : ℕ) :
    List (AsgL n m) :=
  roundsAux (m := m) cp o m

variable (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n)

theorem roundsAux_succ (j : ℕ) :
    roundsAux (m := m) cp o (j + 1) =
      roundsAux (m := m) cp o j ++
        [stepL cp o j ((roundsAux (m := m) cp o j).getD j (asg0L o))] := rfl

theorem roundsAux_length (j : ℕ) : (roundsAux (m := m) cp o j).length = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [roundsAux_succ]
    simp only [List.length_append, List.length_singleton, ih]

theorem roundsAux_getD_self (j : ℕ) :
    (roundsAux (m := m) cp o j).getD j (asg0L o) = asgLOfFun (asgR (m := m) cp o j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [roundsAux_succ]
    rw [List.getD_append_right _ _ _ _ (by rw [roundsAux_length])]
    rw [show (roundsAux (m := m) cp o j).length = j + 1 from roundsAux_length (m := m) cp o j]
    simp only [Nat.sub_self, List.getD_cons_zero]
    rw [ih, stepL_asgLOfFun]
    rfl

theorem roundsAux_getD_of_le {j k : ℕ} (h : j ≤ k) :
    (roundsAux (m := m) cp o k).getD j (asg0L o) =
      (roundsAux (m := m) cp o j).getD j (asg0L o) := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.le_zero.1 h
    subst hj
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with hjk | hjk
    · subst hjk
      rfl
    · rw [roundsAux_succ]
      rw [List.getD_append _ _ _ _ (by rw [roundsAux_length]; omega)]
      exact ih (Nat.lt_succ_iff.1 hjk)

/-- **The stored round `j` is the public round `j`.** -/
theorem asgL_round {j : ℕ} (hj : j ≤ m) (x : Fin n) :
    getL ((roundsR cp o m).getD j (asg0L o)) x = asgR (m := m) cp o j x := by
  unfold roundsR
  rw [roundsAux_getD_of_le cp o hj, roundsAux_getD_self]
  unfold asgLOfFun
  exact getL_ofFn _ x

/-! ### The fast program pieces -/

/-- The frame label, from the precomputed rounds. -/
def frameQL (rs : List (AsgL n m)) (o : Fin n) (j : ℕ) : Fin n :=
  firstNoneL o (rs.getD j (asg0L o))

/-- The coordinates, from the precomputed rounds. -/
def ccL (rs : List (AsgL n m)) (o : Fin n) (x : Fin n) : Fin m → ZMod 2 :=
  ((rs.getD m (asg0L o)).getD x.1 none).getD 0

/-- The Gram bits, from the precomputed rounds. -/
def gramML (rs : List (AsgL n m)) (outS : List (List (Finset (Fin n))))
    (o : Fin n) (T₀ : Finset (Fin n)) : Fin m → Fin m → ZMod 2 := fun i j =>
  if zrB outS T₀ o (frameQL rs o i.1) (frameQL rs o j.1) = true then 0 else 1

/-- The check, from the precomputed rounds. -/
def check2L [NeZero n] (rs : List (AsgL n m)) (outS : List (List (Finset (Fin n))))
    (o : Fin n) (T₀ : Finset (Fin n)) : Bool :=
  (List.finRange n).all (fun x => decide (x = o) ||
      (List.finRange n).any fun y =>
        decide (bformD (gramML rs outS o T₀) (ccL rs o x) (ccL rs o y) = 1)) &&
    (List.finRange n).all fun x => (List.finRange n).all fun y =>
      decide (zrB outS T₀ o x y = true ↔
        bformD (gramML rs outS o T₀) (ccL rs o x) (ccL rs o y) = 0)

/-- The label with the given coordinates, from the precomputed rounds. -/
def labelOf2L [NeZero n] (rs : List (AsgL n m)) (o : Fin n) (w : Fin m → ZMod 2) : Fin n :=
  ((List.finRange n).find? fun y => decide (ccL rs o y = w)).getD dflt

/-- The first block head that passes the check, from the precomputed rounds. -/
def y2Head3L [NeZero n] (rs : List (AsgL n m)) (out3 : List (List (Finset (Fin n))))
    (_outT3 : List (List (Fin 3 ↪ Fin n))) (_outT4 : List (List (Fin 4 ↪ Fin n)))
    (o : Fin n) : Option (Finset (Fin n)) :=
  (out3.filterMap List.head?).find? fun T =>
    decide (T.card = 3) && check2L rs out3 o T

theorem frameQL_eq {j : ℕ} (hj : j ≤ m) :
    frameQL (roundsR cp o m) o j = frameQ cp o m j := by
  unfold frameQL frameQ
  rw [firstNoneL_eq]
  congr 1
  funext x
  exact asgL_round cp o hj x

theorem ccL_eq :
    ccL (roundsR cp o m) o = cc cp o m := by
  funext x
  unfold ccL cc coordsY2
  rw [show (List.getD ((roundsR cp o m).getD m (asg0L o)) x.1 none) =
    asgR (m := m) cp o m x from asgL_round cp o le_rfl x]

theorem gramML_eq (outS : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n)) :
    gramML (roundsR cp o m) outS o T₀ = gramM cp o m outS T₀ := by
  funext i j
  unfold gramML gramM
  rw [frameQL_eq cp o (j := i.1) (le_of_lt i.2),
    frameQL_eq cp o (j := j.1) (le_of_lt j.2)]

theorem check2L_eq [NeZero n] (outS : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n)) :
    check2L (roundsR cp o m) outS o T₀ = check2 cp o m outS T₀ := by
  unfold check2L check2
  rw [gramML_eq, ccL_eq]

theorem labelOf2L_eq [NeZero n] :
    labelOf2L (roundsR cp o m) o = labelOf2 cp o m := by
  funext w
  unfold labelOf2L labelOf2
  rw [ccL_eq]

end GaloisGroups.E2E.OuterSubs
