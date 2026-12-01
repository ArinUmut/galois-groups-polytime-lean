import GaloisGroups.E2E.OuterSubs.QCoordAux

/-!
# The strong form of the completion test

`complB` is the conjunction of the distinctness test and the size test. For the `hcp` input of
`QF2.bf_spec_all`/`QCC.cc_spec` we need the equivalence with the distinctness of the four labels and
the vector-sum relation of their coordinates.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

variable {n d : ℕ} {ε : ℤ} {G : Subgroup (Perm (Fin n))}
  {outT3 : List (List (Fin 3 ↪ Fin n))} {outT4 : List (List (Fin 4 ↪ Fin n))}

/-- **Distinctness from the completion test.** -/
theorem complB_distinct {a b e f : Fin n} (h : complB outT3 outT4 a b e f = true) :
    a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f := by
  by_contra hcon
  have hd0 : decide (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f) = false := by
    rw [decide_eq_false_iff_not]
    exact hcon
  simp [complB, hd0] at h

/-- **The strong form of `complB` in family (Q).** -/
theorem complB_strong (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε} (hG : tr ι G = Sp2dOmega d ε)
    (h3 : TupOK 3 G outT3) (h4 : TupOK 4 G outT4) (a b e f : Fin n) :
    complB outT3 outT4 a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧
        Rv (by omega : 1 ≤ d) hε ι f = Rv (by omega : 1 ≤ d) hε ι a +
          Rv (by omega : 1 ≤ d) hε ι b + Rv (by omega : 1 ≤ d) hε ι e) := by
  constructor
  · intro h
    have hd' := complB_distinct h
    obtain ⟨h1, h2, h3', h4', h5, h6⟩ := hd'
    exact ⟨h1, h2, h3', h4', h5, h6,
      (complB_Q hd hε hG h3 h4 h1 h2 h3' h4' h5 h6).1 h⟩
  · rintro ⟨h1, h2, h3', h4', h5, h6, hsum⟩
    exact (complB_Q hd hε hG h3 h4 h1 h2 h3' h4' h5 h6).2 hsum

end GaloisGroups.E2E.OuterSubs
