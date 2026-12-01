import GaloisGroups.E2E.OuterSubs.CoordBridge
import GaloisGroups.E2E.Geometry.Y2Comp5
import GaloisGroups.E2E.Geometry.Y2Alg
import GaloisGroups.E2E.Geometry.QCompl2

/-!
# Family (Q): the coordinatization, auxiliary lemmas

This module collects the pieces of the `(Q)` coordinatization that do not depend on the
computation of the coordinates themselves.

* `tupOK_geom`: the local `TupOK` and the public `Geometry.TupOK` are the same statement.
* `complB_Q`: in family (Q) the completion test `complB` is the vector sum on the coordinates.
* The quadratic-function toolkit on `𝔽₂^m`: a quadratic function vanishing at `0` is determined by
  its polarization and its values on a basis, and a quadratic function with nonzero polarization
  takes the value `1`.

Uncharged local work: all statements here are about existing computable functions.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

/-! ### The two spellings of `TupOK` -/

/-- The local `TupOK` and the public `Geometry.TupOK` are the same statement. -/
theorem tupOK_geom {t n : ℕ} (G : Subgroup (Perm (Fin n)))
    (out : List (List (Fin t ↪ Fin n))) :
    TupOK t G out ↔ Geometry.TupOK G t out :=
  Iff.rfl

/-! ### The completion relation of family (Q) -/

section Completion

variable {n d : ℕ} {ε : ℤ}

/-- **The completion test is the vector sum** (family (Q), `d ≥ 4`). -/
theorem complB_Q {G : Subgroup (Perm (Fin n))}
    {outT3 : List (List (Fin 3 ↪ Fin n))} {outT4 : List (List (Fin 4 ↪ Fin n))}
    (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1) {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε}
    (hG : tr ι G = Sp2dOmega d ε)
    (h3 : TupOK 3 G outT3) (h4 : TupOK 4 G outT4)
    {x y z w : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) :
    complB outT3 outT4 x y z w = true ↔
      Rv (by omega : 1 ≤ d) hε ι w =
        Rv (by omega : 1 ≤ d) hε ι x + Rv (by omega : 1 ≤ d) hε ι y +
          Rv (by omega : 1 ≤ d) hε ι z := by
  rw [complB_iff ((tupOK_geom G outT3).1 h3) ((tupOK_geom G outT4).1 h4)
    hxy hxz hxw hyz hyw hzw]
  exact isComplG_iff_sum hd (by omega) hε ι hG hxy hxz hxw hyz hyw hzw

end Completion

/-! ### Elementary arithmetic of `𝔽₂` -/

namespace QCoord

theorem z2_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

theorem z2_nonzero_one (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem z2_add_cancel (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b; decide

theorem z2_sum_key (A B b c d e : ZMod 2) (h : A + b + c = B + d + e) :
    A + B = (b + d) + (c + e) := by
  revert A B b c d e; decide

theorem z2_three (A b c : ZMod 2) (h : A + b + c = 1) : A = 1 ∨ b = 1 ∨ c = 1 := by
  revert A b c; decide

end QCoord

/-! ### Quadratic functions on `𝔽₂^m` -/

namespace QCoord

variable {m : ℕ}

/-- `𝔽₂^m`. -/
abbrev QV (m : ℕ) : Type := Fin m → ZMod 2

/-- The decomposition of a vector into the standard basis. -/
theorem sum_single_apply (x : QV m) : (∑ i, x i • Pi.single i (1 : ZMod 2)) = x := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- `∑` of an additive function. -/
theorem map_sum_add {α : Type*} (f : QV m → ZMod 2) (hadd : ∀ x y, f (x + y) = f x + f y)
    (h0 : f 0 = 0) (s : Finset α) (g : α → QV m) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

/-- An additive function that vanishes on the standard basis is zero. -/
theorem additive_eq_zero_of_single (f : QV m → ZMod 2)
    (hadd : ∀ x y, f (x + y) = f x + f y) (h0 : f 0 = 0)
    (h : ∀ i : Fin m, f (Pi.single i 1) = 0) (x : QV m) : f x = 0 := by
  conv_lhs => rw [← sum_single_apply x]
  rw [map_sum_add f hadd h0]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases zmod2_cases (x i) with hx | hx
  · rw [hx, zero_smul, h0]
  · rw [hx, one_smul, h i]

/-- **The polarization of a quadratic function.** -/
def polarF (q : QV m → ZMod 2) (u v : QV m) : ZMod 2 := q (u + v) + q u + q v

theorem polarF_comm (q : QV m → ZMod 2) (u v : QV m) : polarF q u v = polarF q v u := by
  unfold polarF
  rw [add_comm u v]
  exact add_right_comm _ _ _

/-- For a quadratic function vanishing at `0`, the polarization is alternating. -/
theorem polarF_self {q : QV m → ZMod 2} (h0 : q 0 = 0) (u : QV m) : polarF q u u = 0 := by
  unfold polarF
  rw [show u + u = (0 : QV m) from add_self_two card_zmod2 u, h0]
  simpa using z2_self (q u)

/-- A quadratic function with nonzero polarization takes the value `1`. -/
theorem quad_exists_one {q : QV m → ZMod 2} (h : ∃ u v, polarF q u v = 1) :
    ∃ x, q x = 1 := by
  obtain ⟨u, v, huv⟩ := h
  rcases z2_three (q (u + v)) (q u) (q v) huv with h1 | h1 | h1
  · exact ⟨u + v, h1⟩
  · exact ⟨u, h1⟩
  · exact ⟨v, h1⟩

/-- **A quadratic function vanishing at `0` is determined by its polarization and its values on a
basis.** -/
theorem quad_ext {q q' : QV m → ZMod 2} (hq : q 0 = 0) (hq' : q' 0 = 0)
    (hp : ∀ u v, polarF q u v = polarF q' u v)
    (h : ∀ i : Fin m, q (Pi.single i 1) = q' (Pi.single i 1)) : q = q' := by
  funext x
  have hdiff : ∀ u v, q (u + v) + q' (u + v) = (q u + q' u) + (q v + q' v) := by
    intro u v
    have hp' := hp u v
    unfold polarF at hp'
    exact z2_sum_key _ _ _ _ _ _ hp'
  set f : QV m → ZMod 2 := fun u => q u + q' u with hf
  have hadd : ∀ u v, f (u + v) = f u + f v := fun u v => hdiff u v
  have h0 : f 0 = 0 := by
    simp only [hf, hq, hq']
    exact z2_self 0
  have hb : ∀ i : Fin m, f (Pi.single i 1) = 0 := by
    intro i
    have := h i
    simp only [hf]
    rw [this]
    exact z2_self _
  have := additive_eq_zero_of_single f hadd h0 hb x
  simp only [hf] at this
  exact z2_add_cancel (q x) (q' x) this

end QCoord

end GaloisGroups.E2E.OuterSubs
