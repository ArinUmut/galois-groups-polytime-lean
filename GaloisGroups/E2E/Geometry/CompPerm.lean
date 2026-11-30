import Mathlib

/-!
# Computable permutations of `Fin n` from injective functions (computable layer, step 5)

`permOfFun f`: the permutation `x ↦ f x` of `Fin n` when `f` is injective, and `1` otherwise; the
inverse is computed by a search over `Fin n`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv

variable {n : ℕ}

/-- The computed inverse of `f` (a search over `Fin n`). -/
def invOf (f : Fin n → Fin n) (y : Fin n) : Fin n :=
  ((List.finRange n).find? fun x => decide (f x = y)).getD y

theorem invOf_apply {f : Fin n → Fin n} {x y : Fin n} (h : f x = y) (hinj : Function.Injective f) :
    invOf f y = x := by
  unfold invOf
  rcases hf : (List.finRange n).find? fun z => decide (f z = y) with _ | z
  · exfalso
    have := List.find?_eq_none.1 hf x (List.mem_finRange x)
    simp [h] at this
  · have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    exact hinj (this.trans h.symm)

/-- The permutation `x ↦ f x` of `Fin n` (`1` if `f` is not injective). -/
def permOfFun (f : Fin n → Fin n) : Perm (Fin n) :=
  if h : Function.Injective f then
    { toFun := f
      invFun := invOf f
      left_inv := fun x => invOf_apply rfl h
      right_inv := fun y => by
        obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.1 h y
        rw [invOf_apply hx h]; exact hx }
  else 1

theorem permOfFun_apply {f : Fin n → Fin n} (h : Function.Injective f) (x : Fin n) :
    permOfFun f x = f x := by
  unfold permOfFun
  rw [dif_pos h]
  rfl

end GaloisGroups.E2E.Geometry
