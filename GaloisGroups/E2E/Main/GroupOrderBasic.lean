import Mathlib
import GaloisGroups.E2E.Interface.Contracts
import GaloisGroups.E2E.Core.CostLib

/-!
# Group order by Schreier–Sims: charged loops and permutation helpers

* `findP l p`: `l.find? p`, charged one primitive step per element inspected (`run_findP`,
  `cost_findP_le`).
* `run_foldlM`, `cost_foldlM_le_inv`: folds of programs; the cost bound is required only along an
  invariant of the state. `foldl_inv`: invariants of pure folds.
* `normPerm g`: `g` rebuilt from its tables of values (`normPerm_eq`), so that a product of
  permutations is evaluated once, in `O(n)`, and later applications cost `O(1)`.
* `firstMoved g`: the least point moved by `g` (`firstMoved_eq_none`, `firstMoved_eq_some`).
* `genGroup`: `genGroup_congr`, `genGroup_mono`, `genGroup_append`, `genGroup_cons_mul`.
-/

namespace GaloisGroups.E2E

open Equiv _root_.GaloisGroups.E2E.Core

/-! ### Charged loops -/

/-- `l.find? p`, charged one primitive step per element inspected.

Uncharged local steps:
* one evaluation of `p` per element inspected. -/
def findP {α : Type} : List α → (α → Bool) → GProg (Option α)
  | [], _ => pure none
  | x :: l, p => do
      stepP
      if p x then pure (some x) else findP l p

theorem cost_stepP (O : GOracle) : (stepP : GProg Unit).cost O = O.cost (.prim .step) := rfl

theorem run_findP (O : GOracle) {α : Type} (l : List α) (p : α → Bool) :
    (findP l p).run O = l.find? p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [findP, Prog.run_bind]
    split
    · rename_i h
      rw [List.find?_cons_of_pos h]
      rfl
    · rename_i h
      rw [List.find?_cons_of_neg h]
      exact ih

theorem cost_findP_le (O : GOracle) {α : Type} (l : List α) (p : α → Bool) :
    (findP l p).cost O ≤ l.length * O.cost (.prim .step) := by
  induction l with
  | nil => simp [findP]
  | cons x l ih =>
    simp only [findP, Prog.cost_bind, cost_stepP, List.length_cons, Nat.succ_mul]
    split
    · simp only [Prog.cost_pure']
      omega
    · omega

theorem run_foldlM (O : GOracle) {α β : Type} (f : β → α → GProg β) (l : List α) (s : β) :
    (l.foldlM f s).run O = l.foldl (fun s x => (f s x).run O) s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp only [List.foldlM_cons, Prog.run_bind, List.foldl_cons, ih]

/-- A fold over `l` whose step costs at most `c` from every state satisfying an invariant that the
steps preserve costs at most `|l| · c`. -/
theorem cost_foldlM_le_inv (O : GOracle) {α β : Type} {c : ℕ} (Inv : β → Prop)
    (f : β → α → GProg β) (l : List α) (s : β) (hs : Inv s)
    (hInv : ∀ s, Inv s → ∀ x ∈ l, Inv ((f s x).run O))
    (h : ∀ s, Inv s → ∀ x ∈ l, (f s x).cost O ≤ c) : (l.foldlM f s).cost O ≤ l.length * c := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldlM_cons, Prog.cost_bind, List.length_cons, Nat.succ_mul]
    have h1 := h s hs a List.mem_cons_self
    have h2 := ih ((f s a).run O) (hInv s hs a List.mem_cons_self)
      (fun s hs x hx => hInv s hs x (List.mem_cons_of_mem a hx))
      (fun s hs x hx => h s hs x (List.mem_cons_of_mem a hx))
    omega

theorem foldl_inv {α β : Type} (Inv : β → Prop) (g : β → α → β) (l : List α) (s : β)
    (hs : Inv s) (h : ∀ s, Inv s → ∀ x ∈ l, Inv (g s x)) : Inv (l.foldl g s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    exact ih (g s a) (h s hs a List.mem_cons_self)
      (fun s hs x hx => h s hs x (List.mem_cons_of_mem a hx))

/-! ### Permutations -/

variable {n : ℕ}

/-- `g` rebuilt from its tables of values: the arrays are computed once, in `O(n)`, and each later
application is an array access. -/
def normPerm (g : Perm (Fin n)) : Perm (Fin n) :=
  let a : Array (Fin n) := Array.ofFn fun x => g x
  let b : Array (Fin n) := Array.ofFn fun x => g.symm x
  { toFun := fun x => a[x.1]?.getD x
    invFun := fun x => b[x.1]?.getD x
    left_inv := fun x => by simp [a, b]
    right_inv := fun x => by simp [a, b] }

@[simp] theorem normPerm_apply (g : Perm (Fin n)) (x : Fin n) : normPerm g x = g x := by
  simp [normPerm]

@[simp] theorem normPerm_eq (g : Perm (Fin n)) : normPerm g = g := by
  ext x
  simp

/-- The least point moved by `g`, `none` for `g = 1`. -/
def firstMoved (g : Perm (Fin n)) : Option (Fin n) := Fin.find? fun j => decide (g j ≠ j)

theorem firstMoved_eq_none {g : Perm (Fin n)} : firstMoved g = none ↔ g = 1 := by
  rw [firstMoved, Fin.find?_eq_none_iff]
  constructor
  · intro h
    refine Equiv.ext fun x => ?_
    simpa using h x
  · rintro rfl x
    simp

theorem firstMoved_eq_some {g : Perm (Fin n)} {j : Fin n} :
    firstMoved g = some j ↔ g j ≠ j ∧ ∀ i < j, g i = i := by
  rw [firstMoved, Fin.find?_eq_some_iff]
  simp

/-! ### Generated subgroups -/

theorem genGroup_congr {l₁ l₂ : List (Perm (Fin n))} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    genGroup l₁ = genGroup l₂ := by
  unfold genGroup
  congr 1
  ext x
  exact h x

theorem mem_genGroup_of_mem {l : List (Perm (Fin n))} {x : Perm (Fin n)} (hx : x ∈ l) :
    x ∈ genGroup l :=
  Subgroup.subset_closure hx

theorem genGroup_le_iff {l : List (Perm (Fin n))} {H : Subgroup (Perm (Fin n))} :
    genGroup l ≤ H ↔ ∀ x ∈ l, x ∈ H :=
  Subgroup.closure_le H

theorem genGroup_mono {l₁ l₂ : List (Perm (Fin n))} (h : ∀ x ∈ l₁, x ∈ l₂) :
    genGroup l₁ ≤ genGroup l₂ :=
  genGroup_le_iff.2 fun x hx => mem_genGroup_of_mem (h x hx)

theorem genGroup_append (l₁ l₂ : List (Perm (Fin n))) :
    genGroup (l₁ ++ l₂) = genGroup l₁ ⊔ genGroup l₂ := by
  unfold genGroup
  rw [← Subgroup.closure_union]
  congr 1
  ext x
  simp

/-- Replacing a generator `g` by `h⁻¹ * g` for `h` in the group generated by the others does not
change the generated group. -/
theorem genGroup_cons_mul {l : List (Perm (Fin n))} {h : Perm (Fin n)} (hh : h ∈ genGroup l)
    (g : Perm (Fin n)) : genGroup ((h⁻¹ * g) :: l) = genGroup (g :: l) := by
  have hl : ∀ y, genGroup l ≤ genGroup (y :: l) := fun y =>
    genGroup_mono fun x hx => List.mem_cons_of_mem y hx
  apply le_antisymm
  · refine genGroup_le_iff.2 fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hl g hh))
        (mem_genGroup_of_mem List.mem_cons_self)
    · exact mem_genGroup_of_mem (List.mem_cons_of_mem g hx)
  · refine genGroup_le_iff.2 fun x hx => ?_
    rcases List.mem_cons.1 hx with hxg | hx
    · have e : x = h * (h⁻¹ * g) := by rw [hxg]; group
      rw [e]
      exact Subgroup.mul_mem _ (hl _ hh) (mem_genGroup_of_mem List.mem_cons_self)
    · exact mem_genGroup_of_mem (List.mem_cons_of_mem _ hx)

theorem genGroup_cons_one (l : List (Perm (Fin n))) : genGroup ((1 : Perm (Fin n)) :: l) = genGroup l := by
  apply le_antisymm
  · refine genGroup_le_iff.2 fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Subgroup.one_mem _
    · exact mem_genGroup_of_mem hx
  · exact genGroup_mono fun x hx => List.mem_cons_of_mem _ hx

end GaloisGroups.E2E
