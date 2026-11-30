import GaloisGroups.E2E.Geometry.Y2Comp2

/-!
# Family (Y), q = 2: the doubling computes affine coordinates (step 3)

Under `hcp` (the completion relation is `ι w = ι x + ι y + ι z`), `Y2Inv j` describes `asgR (m := m) cp o j`:
assigned labels are exactly those with `ι x - ι o` in the span of the first `j` frame vectors
`D i = ι (q_i) - ι o`, with the coordinates wrt these vectors, and the first `j` frame vectors are
independent. `exists_coordPack2`: `coordsY2 cp o m x = M (ι x - ι o)` for a linear bijection `M`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n m : ℕ} (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n)
  (ι : Fin n ≃ (Fin m → ZMod 2))

/-- The frame vectors. -/
def frameD (i : Fin m) : Fin m → ZMod 2 := ι (firstNone (m := m) o (asgR (m := m) cp o i.1)) - ι o

/-- The invariant after `j` rounds. -/
def Y2Inv (j : ℕ) : Prop :=
  (∀ x v, asgR (m := m) cp o j x = some v →
      (∀ i : Fin m, j ≤ i.1 → v i = 0) ∧ ι x - ι o = ∑ i, v i • frameD cp o ι i) ∧
    (∀ x, (asgR (m := m) cp o j x).isSome ↔ ∃ v : Fin m → ZMod 2, (∀ i : Fin m, j ≤ i.1 → v i = 0) ∧
      ι x - ι o = ∑ i, v i • frameD cp o ι i) ∧
    (∀ v : Fin m → ZMod 2, (∀ i : Fin m, j ≤ i.1 → v i = 0) →
      ∑ i, v i • frameD cp o ι i = 0 → v = 0)

theorem Y2Inv_zero : Y2Inv cp o ι 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v hx
    simp only [asgR, asg0] at hx
    by_cases h : x = o
    · rw [if_pos h] at hx
      cases hx
      subst h
      simp
    · rw [if_neg h] at hx; cases hx
  · intro x
    simp only [asgR, asg0]
    constructor
    · intro h
      by_cases hx : x = o
      · exact ⟨0, fun i _ => rfl, by simp [hx]⟩
      · rw [if_neg hx] at h; simp at h
    · rintro ⟨v, hv, h⟩
      have : v = 0 := funext fun i => hv i (Nat.zero_le _)
      subst this
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h
      have : x = o := ι.injective (sub_eq_zero.1 h)
      simp [this]
  · intro v hv _
    exact funext fun i => hv i (Nat.zero_le _)

variable {cp o ι}

theorem exists_none (hn : n = 2 ^ m) {j : ℕ} (hj : j < m) (h : Y2Inv cp o ι j) :
    ∃ x, (asgR (m := m) cp o j x).isNone := by
  by_contra hcon
  push Not at hcon
  have hsome : ∀ x, (asgR (m := m) cp o j x).isSome := fun x => by
    have := hcon x
    cases h : asgR (m := m) cp o j x <;> simp_all
  let φ : Fin n → (Fin j → ZMod 2) := fun x i =>
    ((asgR (m := m) cp o j x).getD 0) ⟨i.1, lt_of_lt_of_le i.2 hj.le⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.1 (hsome x)
    obtain ⟨vy, hvy⟩ := Option.isSome_iff_exists.1 (hsome y)
    have h1 := h.1 x vx hvx
    have h2 := h.1 y vy hvy
    have hv : vx = vy := by
      funext i
      by_cases hi : i.1 < j
      · have := congrFun hxy ⟨i.1, hi⟩
        simp only [φ, hvx, hvy, Option.getD_some] at this
        exact this
      · rw [h1.1 i (not_lt.1 hi), h2.1 i (not_lt.1 hi)]
    subst hv
    exact ι.injective (sub_left_injective (h1.2.trans h2.2.symm))
  have := Fintype.card_le_of_injective φ hinj
  simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card] at this
  rw [hn] at this
  exact absurd this (not_le.2 (Nat.pow_lt_pow_right (by norm_num) hj))

end GaloisGroups.E2E.Geometry