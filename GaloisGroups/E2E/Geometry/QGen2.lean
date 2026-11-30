import GaloisGroups.E2E.Geometry.QGen1
import GaloisGroups.E2E.Geometry.Dispatch

/-!
# Family (Q): the pair-class involution is the transvection `T_{R x + R y}`

`qPartner_eq`: `qPartner outT3 outT4 x y z = gv (R x + R y) z`, hence `qGen x y = gv (R x + R y)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d n : ℕ} {ε : ℤ}

section

variable (hd : 4 ≤ d) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
  (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε) {G : Subgroup (Perm (Fin n))}
  (hG : tr ι G = Sp2dOmega d ε) {outT3 : List (List (Fin 3 ↪ Fin n))}
  {outT4 : List (List (Fin 4 ↪ Fin n))} (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4)

include hd hG h3 h4 in
theorem compl_iff {x y z w : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    complB outT3 outT4 x y z w = true ↔ ((x ≠ w ∧ y ≠ w ∧ z ≠ w) ∧
      Rv hd1 hε ι w = Rv hd1 hε ι x + Rv hd1 hε ι y + Rv hd1 hε ι z) := by
  constructor
  · intro h
    have hd' : (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) := by
      unfold complB at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    obtain ⟨-, -, hxw, -, hyw, hzw⟩ := hd'
    exact ⟨⟨hxw, hyw, hzw⟩, (isComplG_iff_sum hd hd1 hε ι hG hxy hxz hxw hyz hyw hzw).1
      ((complB_iff h3 h4 hxy hxz hxw hyz hyw hzw).1 h)⟩
  · rintro ⟨⟨hxw, hyw, hzw⟩, hs⟩
    exact (complB_iff h3 h4 hxy hxz hxw hyz hyw hzw).2
      ((isComplG_iff_sum hd hd1 hε ι hG hxy hxz hxw hyz hyw hzw).2 hs)

include hd hG h3 h4 in
theorem qPartner_eq {x y : Fin n} (hxy : x ≠ y) (z : Fin n) :
    qPartner outT3 outT4 x y z = gv ι (Rv hd1 hε ι x + Rv hd1 hε ι y) z := by
  classical
  set R := Rv hd1 hε ι with hR
  have hQ : ∀ t, Q0 d (R t) = cEps ε := fun t => Q0_Rv hd1 hε ι t
  set u := R x + R y with hu
  have hxx : R x + R x = 0 := add_self_V2 _
  have hyy : R y + R y = 0 := add_self_V2 _
  have hQu : Q0 d u = stdSympF2 d (R x) (R y) := by
    rw [hu, Q0_polar, hQ x, hQ y]
    generalize cEps ε = c
    generalize stdSympF2 d (R x) (R y) = b
    revert c b
    decide
  have hBxu : stdSympF2 d (R x) u = stdSympF2 d (R x) (R y) := by
    rw [hu, B_add_right, B_self, zero_add]
  have hByu : stdSympF2 d (R y) u = stdSympF2 d (R x) (R y) := by
    rw [hu, B_add_right, B_comm (R y) (R x), B_self, add_zero]
  have hcx : Q0 d u + stdSympF2 d (R x) u + 1 = 1 := by
    rw [hQu, hBxu]
    generalize stdSympF2 d (R x) (R y) = b
    revert b
    decide
  have hcy : Q0 d u + stdSympF2 d (R y) u + 1 = 1 := by
    rw [hQu, hByu]
    generalize stdSympF2 d (R x) (R y) = b
    revert b
    decide
  unfold qPartner
  by_cases hzx : z = x
  · rw [if_pos hzx]
    apply Rv_inj hd1 hε ι
    rw [Rv_gv hd1 hε ι u z, ← hR, hzx, hcx, one_smul, hu, ← add_assoc, hxx, zero_add]
  rw [if_neg hzx]
  by_cases hzy : z = y
  · rw [if_pos hzy]
    apply Rv_inj hd1 hε ι
    rw [Rv_gv hd1 hε ι u z, ← hR, hzy, hcy, one_smul, hu, add_comm (R x) (R y), ← add_assoc, hyy,
      zero_add]
  rw [if_neg hzy]
  have hxz : x ≠ z := fun h => hzx h.symm
  have hyz : y ≠ z := fun h => hzy h.symm
  have hiff := fun w => compl_iff hd hd1 hε ι hG h3 h4 (w := w) hxy hxz hyz
  by_cases hc : Q0 d u + stdSympF2 d (R z) u + 1 = 1
  · have hRw0 : R (gv ι u z) = R x + R y + R z := by
      have hg : R (gv ι u z) = R z + (Q0 d u + stdSympF2 d (R z) u + 1) • u :=
        by rw [hR]; exact Rv_gv hd1 hε ι u z
      rw [hg, hc, one_smul, hu]; abel
    have key : ∀ a b : V2 d, a + b = a → b = 0 := fun a b h => add_eq_left.1 h
    have hcompl : complB outT3 outT4 x y z (gv ι u z) = true := by
      refine (hiff _).2 ⟨⟨?_, ?_, ?_⟩, hRw0⟩
      · intro h
        have h1 : R x + (R y + R z) = R x := by rw [← add_assoc, ← hRw0, ← h]
        exact hyz (Rv_inj hd1 hε ι (eq_of_add_eq_zero_V2 (key _ _ h1)))
      · intro h
        have h1 : R y + (R x + R z) = R y := by
          have : R y + (R x + R z) = R x + R y + R z := by abel
          rw [this, ← hRw0, ← h]
        exact hxz (Rv_inj hd1 hε ι (eq_of_add_eq_zero_V2 (key _ _ h1)))
      · intro h
        have h1 : R z + (R x + R y) = R z := by
          have : R z + (R x + R y) = R x + R y + R z := by abel
          rw [this, ← hRw0, ← h]
        exact hxy (Rv_inj hd1 hε ι (eq_of_add_eq_zero_V2 (key _ _ h1)))
    have hsome : ∃ w, (List.finRange n).find? (fun w => complB outT3 outT4 x y z w) = some w := by
      cases h : (List.finRange n).find? (fun w => complB outT3 outT4 x y z w) with
      | some w => exact ⟨w, rfl⟩
      | none =>
        exfalso
        have := List.find?_eq_none.1 h (gv ι u z) (List.mem_finRange _)
        simp [hcompl] at this
    obtain ⟨w, hw⟩ := hsome
    have hwc := List.find?_some hw
    have hwR : R w = R x + R y + R z := ((hiff w).1 hwc).2
    rw [hw, Option.getD_some]
    exact Rv_inj hd1 hε ι (hwR.trans hRw0.symm)
  · have hz0 : Q0 d u + stdSympF2 d (R z) u + 1 = 0 := by
      rcases zmod2_cases (Q0 d u + stdSympF2 d (R z) u + 1) with h | h
      · exact h
      · exact absurd h hc
    have hfix : gv ι u z = z := by
      apply Rv_inj hd1 hε ι
      rw [Rv_gv hd1 hε ι u z, ← hR, hz0, zero_smul, add_zero]
    have hnone : (List.finRange n).find? (fun w => complB outT3 outT4 x y z w) = none := by
      rw [List.find?_eq_none]
      intro w _ hw
      have hwR : R w = R x + R y + R z := ((hiff w).1 (by simpa using hw)).2
      have hRw : R w = R z + u := by rw [hwR, hu]; abel
      have h1 := hQ w
      rw [hRw, Q0_polar, hQ z] at h1
      apply hc
      revert h1
      generalize cEps ε = c
      generalize Q0 d u = a
      generalize stdSympF2 d (R z) u = b
      revert c a b
      decide
    rw [hnone, hfix]
    rfl

end

end GaloisGroups.E2E.Geometry
