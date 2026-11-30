import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Interface.Oracles

/-!
# Tests of `#assert_computable`

Every check is wrapped in `#guard_msgs`, so this file compiles exactly when the command accepts the
computable programs and rejects the others with the recorded reason. The probes at the end check
the data-type advice of the guide in `E2E.Interface.Computable`.
-/

namespace GaloisGroups.E2E.ComputableTest

open Polynomial Equiv

/-! ### Accepted programs -/

/-- A computable program: two primitive queries and a Boolean case split. -/
def goodProg (a b : ℤ) : GProg ℤ := do
  let s : ℤ ← ask (.prim (.zadd a b))
  let c : Bool ← ask (.prim (.zle s 0))
  if c then pure 0 else pure s

/-- info: GaloisGroups.E2E.ComputableTest.goodProg is computable -/
#guard_msgs in
#assert_computable goodProg

/-- A structurally recursive program. -/
def goodRec : List ℤ → GProg ℤ
  | [] => pure 0
  | a :: l => do
    let s ← goodRec l
    ask (.prim (.zadd a s))

/-- A program by well-founded recursion. -/
def goodWF (n : ℕ) : GProg ℕ :=
  if h : n ≤ 1 then pure n else do
    let _ ← ask (.prim .step)
    goodWF (n / 2)
termination_by n
decreasing_by omega

/-- A `partial def`. -/
partial def goodPartial (n : ℕ) : GProg ℕ :=
  if n ≤ 1 then pure n else goodPartial (n / 2)

/--
info: GaloisGroups.E2E.ComputableTest.goodRec is computable
---
info: GaloisGroups.E2E.ComputableTest.goodWF is computable
---
info: GaloisGroups.E2E.ComputableTest.goodPartial is computable
-/
#guard_msgs in
#assert_computable goodRec goodWF goodPartial

/-- An inductive type of answers; a wildcard pattern makes the compiled code use the constructor
index `Tri.ctorIdx`, whose implementation Lean generates. -/
inductive Tri : Type
  | a | b | c

/-- A program matching on `Tri` with a wildcard. -/
def triProg : Tri → GProg ℕ
  | .a => pure 0
  | _ => ask (.prim .step) >>= fun _ => pure 1

/-- info: GaloisGroups.E2E.ComputableTest.triProg is computable -/
#guard_msgs in
#assert_computable triProg

/-! ### Rejected programs -/

/-- A pure step returning a value obtained by choice. -/
noncomputable def badChoice (f : ℤ[X]) : GProg ℕ :=
  pure (Classical.choice (⟨f.natDegree⟩ : Nonempty ℕ))

/-- A classical `if` through `Classical.propDecidable`. -/
noncomputable def badIf (f : ℤ[X]) : GProg Bool :=
  open Classical in pure (if Irreducible f then true else false)

/--
error: GaloisGroups.E2E.ComputableTest.badChoice is not computable: it is tagged noncomputable.
noncomputable constants in its body: none
compiler on a copy of the definition: `Classical.choice` not supported by code generator; consider marking definition as `noncomputable`
-/
#guard_msgs in
#assert_computable badChoice

/--
error: GaloisGroups.E2E.ComputableTest.badIf is not computable: it is tagged noncomputable.
noncomputable constants in its body: AddMonoidAlgebra.semiring, Classical.propDecidable
compiler on a copy of the definition: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Classical.propDecidable', which is 'noncomputable'
-/
#guard_msgs in
#assert_computable badIf

noncomputable section

open scoped Classical

/-- Inside `noncomputable section`, with `open scoped Classical`: silently noncomputable. -/
def silentIf (x : ℕ) : GProg Bool :=
  pure (if ∃ k, k * k = x then true else false)

/-- Inside `noncomputable section`: compiled, since every instance used is computable. -/
def sectionGood (x : ℕ) : GProg Bool :=
  pure (decide (∃ k < x + 1, k * k = x))

/-- A program calling a noncomputable program, silently noncomputable. -/
def callsBad (f : ℤ[X]) : GProg ℕ := badChoice f

end

/--
error: GaloisGroups.E2E.ComputableTest.silentIf is not computable: it is tagged noncomputable.
noncomputable constants in its body: Classical.propDecidable
compiler on a copy of the definition: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Classical.propDecidable', which is 'noncomputable'
-/
#guard_msgs in
#assert_computable silentIf

/-- info: GaloisGroups.E2E.ComputableTest.sectionGood is computable -/
#guard_msgs in
#assert_computable sectionGood

/--
error: GaloisGroups.E2E.ComputableTest.callsBad is not computable: it is tagged noncomputable.
noncomputable constants in its body: GaloisGroups.E2E.ComputableTest.badChoice
compiler on a copy of the definition: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'GaloisGroups.E2E.ComputableTest.badChoice', which is 'noncomputable'
-/
#guard_msgs in
#assert_computable callsBad

/--
info: GaloisGroups.E2E.ComputableTest.callsBad: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'GaloisGroups.E2E.ComputableTest.badChoice', which is 'noncomputable'
  GaloisGroups.E2E.ComputableTest.badChoice: `Classical.choice` not supported by code generator; consider marking definition as `noncomputable`
-/
#guard_msgs in
#explain_noncomputable callsBad

/-- A noncomputable value with an `implemented_by` override. -/
def zeroImpl : ℕ := 0

@[implemented_by zeroImpl]
noncomputable def chosen : ℕ := Classical.choice ⟨1⟩

/-- Compiles, because the compiler trusts `implemented_by`; the audit rejects it. -/
def badOverride : GProg ℕ := pure chosen

/--
error: GaloisGroups.E2E.ComputableTest.badOverride is not computable: its code reaches GaloisGroups.E2E.ComputableTest.chosen, whose code is replaced by GaloisGroups.E2E.ComputableTest.zeroImpl.
-/
#guard_msgs in
#assert_computable badOverride

-- An elaboration error: Lean adds the definition with the placeholder `sorryAx`, and the compiler
-- accepts it.
#guard_msgs (drop error) in
def withElabError : GProg ℕ := pure ("x" : String)

/--
error: GaloisGroups.E2E.ComputableTest.withElabError is not computable: its code reaches GaloisGroups.E2E.ComputableTest.withElabError, whose body contains sorryAx.
-/
#guard_msgs in
#assert_computable withElabError

/-! ### Probes for the guide -/

def probeFinRange (n : ℕ) : List (Fin n) := List.finRange n
def probePerm (n : ℕ) (i j : Fin n) : Perm (Fin n) := Equiv.swap i j * Equiv.swap j i
def probeFormPerm (n : ℕ) (l : List (Fin n)) : Perm (Fin n) := l.formPerm
def probeDecFin (n : ℕ) (p : Fin n → Bool) : Bool := decide (∀ i : Fin n, p i = true)
def probeEmb (n : ℕ) (x : Fin 2 ↪ Fin n) : List (Fin n) := [x 0, x 1]
def probeQ (a b : ℚ) : ℚ := a * b + a / b
def probeNatDegree (f : ℤ[X]) : ℕ := f.natDegree
def probeCoeff (f : ℤ[X]) (i : ℕ) : ℤ := f.coeff i
def probeFintypeCard (n : ℕ) : ℕ := Fintype.card (Perm (Fin n))
def probeReal (x : ℝ) : ℝ := x + 1

/--
info: GaloisGroups.E2E.ComputableTest.probeFinRange is computable
---
info: GaloisGroups.E2E.ComputableTest.probePerm is computable
---
info: GaloisGroups.E2E.ComputableTest.probeFormPerm is computable
---
info: GaloisGroups.E2E.ComputableTest.probeDecFin is computable
---
info: GaloisGroups.E2E.ComputableTest.probeEmb is computable
---
info: GaloisGroups.E2E.ComputableTest.probeQ is computable
---
info: GaloisGroups.E2E.ComputableTest.probeNatDegree is computable
---
info: GaloisGroups.E2E.ComputableTest.probeCoeff is computable
---
info: GaloisGroups.E2E.ComputableTest.probeFintypeCard is computable
---
info: GaloisGroups.E2E.ComputableTest.probeReal is computable
-/
#guard_msgs in
#assert_computable probeFinRange probePerm probeFormPerm probeDecFin probeEmb probeQ
  probeNatDegree probeCoeff probeFintypeCard probeReal

noncomputable section
def probeToList (n : ℕ) : List (Fin n) := (Finset.univ : Finset (Fin n)).toList
def probePolyMul (f g : ℤ[X]) : ℤ[X] := f * g
def probeNatCard (n : ℕ) : ℕ := Nat.card (Perm (Fin n))
open scoped Classical in
def probeFilterThree (m : ℕ) : Finset (Perm (Fin m)) :=
  Finset.univ.filter fun t : Perm (Fin m) => t.IsThreeCycle
end

/--
error: GaloisGroups.E2E.ComputableTest.probeToList is not computable: it is tagged noncomputable.
noncomputable constants in its body: Finset.toList
compiler on a copy of the definition: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Finset.toList', which is 'noncomputable'
-/
#guard_msgs in
#assert_computable probeToList

/--
error: GaloisGroups.E2E.ComputableTest.probePolyMul is not computable: it is tagged noncomputable.
noncomputable constants in its body: AddMonoidAlgebra.instMul
compiler on a copy of the definition: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'AddMonoidAlgebra.instMul', which is 'noncomputable'
-/
#guard_msgs in
#assert_computable probePolyMul

/--
error: GaloisGroups.E2E.ComputableTest.probeNatCard is not computable: it is tagged noncomputable.
noncomputable constants in its body: Nat.card
compiler on a copy of the definition: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Nat.card', which is 'noncomputable'
-/
#guard_msgs in
#assert_computable probeNatCard

/--
error: GaloisGroups.E2E.ComputableTest.probeFilterThree is not computable: it is tagged noncomputable.
noncomputable constants in its body: Classical.propDecidable
compiler on a copy of the definition: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Classical.propDecidable', which is 'noncomputable'
-/
#guard_msgs in
#assert_computable probeFilterThree

end GaloisGroups.E2E.ComputableTest
