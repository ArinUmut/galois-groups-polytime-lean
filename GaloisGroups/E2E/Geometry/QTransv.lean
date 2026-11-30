import GaloisGroups.E2E.Geometry.QThree
import GaloisGroups.E2E.Geometry.QBranch

/-!
# Family (Q): symplectic transvections and their action on `Ω^ε`

`transvP v`: `x ↦ x + B(v, x) v`, an element of `sympPerms d`. `omegaAct_transv`: in the coordinates `r`
of `Ω^ε` the transvection acts by `r ↦ r + (Q₀(v) + B(r, v) + 1) v`: it fixes the forms with
`Q_r(v) = 1` and swaps `r` with `r + v` otherwise.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d : ℕ}

theorem B_smul_right' (a : ZMod 2) (x y : V2 d) : stdSympF2 d x (a • y) = a * stdSympF2 d x y :=
  B_smul_right a x y

theorem B_smul_left' (a : ZMod 2) (x y : V2 d) : stdSympF2 d (a • x) y = a * stdSympF2 d x y :=
  B_smul_left a x y

theorem B_v_transv (v x : V2 d) :
    stdSympF2 d v (x + stdSympF2 d v x • v) = stdSympF2 d v x := by
  rw [B_add_right, B_smul_right', B_self, mul_zero, add_zero]

/-- The symplectic transvection `x ↦ x + B(v, x) v`. -/
def transvP (v : V2 d) : Perm (V2 d) where
  toFun x := x + stdSympF2 d v x • v
  invFun x := x + stdSympF2 d v x • v
  left_inv x := by
    simp only [B_v_transv]
    rw [add_assoc, ← add_smul]
    have : stdSympF2 d v x + stdSympF2 d v x = 0 := CharTwo.add_self_eq_zero _
    rw [this, zero_smul, add_zero]
  right_inv x := by
    simp only [B_v_transv]
    rw [add_assoc, ← add_smul]
    have : stdSympF2 d v x + stdSympF2 d v x = 0 := CharTwo.add_self_eq_zero _
    rw [this, zero_smul, add_zero]

theorem transvP_apply (v x : V2 d) : transvP v x = x + stdSympF2 d v x • v := rfl

theorem transvP_mem (v : V2 d) : transvP v ∈ sympPerms d := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · simp only [transvP_apply, B_add_right, add_smul]
    abel
  · simp only [transvP_apply, B_add_left, B_add_right, B_smul_left', B_smul_right', B_self,
      mul_zero, add_zero]
    rw [B_comm x v]
    generalize stdSympF2 d x y = a
    generalize stdSympF2 d v x = s
    generalize stdSympF2 d v y = t
    revert a s t
    decide

theorem Q0_transv (v x : V2 d) :
    Q0 d (transvP v x) = Q0 d x + stdSympF2 d v x * (Q0 d v + 1) := by
  rcases zmod2_cases (stdSympF2 d v x) with h | h
  · have : transvP v x = x := by rw [transvP_apply, h, zero_smul, add_zero]
    rw [this, h]; simp
  · have : transvP v x = x + v := by rw [transvP_apply, h, one_smul]
    rw [this, Q0_polar, B_comm x v, h]
    generalize Q0 d x = a
    generalize Q0 d v = b
    revert a b
    decide
theorem omegaZ_transv (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (v : V2 d) (r : ZS d (cEps ε)) :
    ((omegaZ hd hε (omegaAct d ε ⟨transvP v, transvP_mem v⟩ ((omegaZ hd hε).symm r)) :
        ZS d (cEps ε)) : V2 d) = (r : V2 d) + (Q0 d v + stdSympF2 d r v + 1) • v := by
  set Q' := omegaAct d ε ⟨transvP v, transvP_mem v⟩ ((omegaZ hd hε).symm r) with hQ'def
  have hQ' : (omegaZ hd hε).symm (omegaZ hd hε Q') = Q' := Equiv.symm_apply_apply _ _
  apply B_nondeg
  intro x
  have h1 : Q'.1.1 x = Q0 d x + stdSympF2 d (omegaZ hd hε Q' : V2 d) x := by
    have := omegaZ_symm_apply hd hε (omegaZ hd hε Q') x
    rw [hQ'] at this
    exact this
  have h2 : Q'.1.1 x = Q0 d (transvP v x) + stdSympF2 d (r : V2 d) (transvP v x) := by
    rw [hQ'def, omegaAct_apply]
    exact omegaZ_symm_apply hd hε r _
  have h3 : stdSympF2 d (omegaZ hd hε Q' : V2 d) x = Q0 d x + Q0 d (transvP v x) +
      stdSympF2 d (r : V2 d) (transvP v x) := by
    have := h1.symm.trans h2
    revert this
    generalize Q0 d x = a
    generalize Q0 d (transvP v x) = b
    generalize stdSympF2 d (omegaZ hd hε Q' : V2 d) x = e
    generalize stdSympF2 d (r : V2 d) (transvP v x) = f
    revert a b e f
    decide
  rw [h3, Q0_transv, transvP_apply, B_add_right, B_smul_right', B_add_left, B_smul_left']
  rw [B_comm (r : V2 d) v]
  generalize Q0 d x = a
  generalize Q0 d v = b
  generalize stdSympF2 d v x = s
  generalize stdSympF2 d (r : V2 d) x = p
  generalize stdSympF2 d v (r : V2 d) = q
  revert a b s p q
  decide

end GaloisGroups.E2E.Geometry