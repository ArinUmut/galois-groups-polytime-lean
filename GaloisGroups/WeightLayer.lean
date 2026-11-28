import Mathlib

/-!
# The weight of the critical layer (Proposition W)

Leaves of the binary tree of height `r + 1` are pairs `(x, t)` with `x` the first `r` bits and `t`
the last bit. Every vector of the critical layer `L* = V_{n/2+1} \ V_{n/2}` of the iterated-wreath
permutation module has the form `(x, t) ↦ t + h x`. Its support has exactly `2 ^ r` elements, i.e.
half of the `2 ^ (r+1)` leaves, whatever `h` is. So every relation of that layer has weight `n/2`,
and moment statistics of order `< n/2` cannot see it.
-/

namespace GaloisGroups

theorem zmod2_sum_eq_one : ∀ a b : ZMod 2, a + b = 1 → a = 1 + b := by decide

theorem zmod2_one_add_add : ∀ b : ZMod 2, (1 + b) + b = 1 := by decide

/-- The support of `(x, t) ↦ t + h x` is in bijection with the first `r` bits. -/
theorem layer_support_card {X : Type*} [Fintype X] (h : X → ZMod 2)
    [Fintype {p : X × ZMod 2 // p.2 + h p.1 = 1}] :
    Fintype.card {p : X × ZMod 2 // p.2 + h p.1 = 1} = Fintype.card X := by
  apply Fintype.card_congr
  exact
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, 1 + h x), zmod2_one_add_add (h x)⟩
      left_inv := by
        intro p
        apply Subtype.ext
        have := zmod2_sum_eq_one _ _ p.2
        ext
        · rfl
        · exact this.symm
      right_inv := fun _ => rfl }

/-- **Weight of the critical layer**: exactly `2 ^ r` of the `2 ^ (r+1)` leaves. -/
theorem layer_weight (r : ℕ) (h : (Fin r → ZMod 2) → ZMod 2) :
    Fintype.card {p : (Fin r → ZMod 2) × ZMod 2 // p.2 + h p.1 = 1} = 2 ^ r := by
  classical
  rw [layer_support_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end GaloisGroups
