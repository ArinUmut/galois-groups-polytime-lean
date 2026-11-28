import Mathlib

/-!
# Quadratic forms over `𝔽₂` (family (Q) in the recognition of 2-transitive groups)

`Q : V → ZMod 2` is a quadratic form whose polarization `B` is biadditive and alternating:
`Q (x + y) = Q x + Q y + B x y`. Write `λ_v = B v`.

* `add_polar_shift`: `(Q + λ_v) x = Q (x + v) + Q v`.
* `card_zeros_shift`: `x ↦ x + v` maps the zeros of `Q + λ_v` bijectively onto the points where `Q`
  takes the value `Q v`. So `Q + λ_v` has the value distribution of `Q`, flipped exactly when
  `Q v = 1`; this is why the Arf invariant changes by `Q v`.
* `completion_iff`: if `Q v = Q w = 0`, then `Q (v + w) = 0 ↔ B v w = 0`, which decides when a triple of
  forms completes to an affine plane inside `Ω^ε`.
* `basepoint_free`: `B v (v + w) = B v w`, so the value `β` of a triple does not depend on its base
  point.
-/

namespace GaloisGroups

/-- A quadratic form on an abelian group with values in `𝔽₂`, with biadditive alternating
polarization `B`. -/
structure QuadForm2 (V : Type*) [AddCommGroup V] where
  Q : V → ZMod 2
  B : V → V → ZMod 2
  polar : ∀ x y, Q (x + y) = Q x + Q y + B x y
  B_add_left : ∀ x y z, B (x + y) z = B x z + B y z
  B_add_right : ∀ x y z, B x (y + z) = B x y + B x z
  B_self : ∀ x, B x x = 0

namespace QuadForm2

variable {V : Type*} [AddCommGroup V] (F : QuadForm2 V)

theorem B_symm (x y : V) : F.B x y = F.B y x := by
  have h := F.B_self (x + y)
  rw [F.B_add_left, F.B_add_right, F.B_add_right, F.B_self, F.B_self] at h
  have key : ∀ a b : ZMod 2, 0 + a + (b + 0) = 0 → a = b := by decide
  exact key _ _ h

/-- `(Q + λ_v)(x) = Q(x + v) + Q(v)`. -/
theorem add_polar_shift (v x : V) : F.Q x + F.B v x = F.Q (x + v) + F.Q v := by
  rw [F.polar, F.B_symm x v]
  have key : ∀ a b c : ZMod 2, a + c = a + b + c + b := by decide
  exact key _ _ _

/-- **Value distribution of `Q + λ_v`.** -/
theorem card_zeros_shift [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x // F.Q x + F.B v x = 0} = Fintype.card {y // F.Q y = F.Q v} := by
  apply Fintype.card_congr
  refine
    { toFun := fun x => ⟨x.1 + v, ?_⟩
      invFun := fun y => ⟨y.1 - v, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := x.2
    rw [F.add_polar_shift] at h
    have key : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact key _ _ h
  · have h := y.2
    show F.Q (y.1 - v) + F.B v (y.1 - v) = 0
    rw [F.add_polar_shift, sub_add_cancel, h]
    have key : ∀ a : ZMod 2, a + a = 0 := by decide
    exact key _
  · intro x; apply Subtype.ext; simp
  · intro y; apply Subtype.ext; simp

/-- **Completion of a triple.** If `Q v = Q w = 0`, then `Q (v + w) = 0 ↔ B v w = 0`. -/
theorem completion_iff {v w : V} (hv : F.Q v = 0) (hw : F.Q w = 0) :
    F.Q (v + w) = 0 ↔ F.B v w = 0 := by
  rw [F.polar, hv, hw, zero_add, zero_add]

/-- **Base-point independence.** `B v (v + w) = B v w`. -/
theorem basepoint_free (v w : V) : F.B v (v + w) = F.B v w := by
  rw [F.B_add_right, F.B_self, zero_add]

end QuadForm2

end GaloisGroups
