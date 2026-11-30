import Mathlib

/-!
# The 3-cycles of `S_m` as an explicit list

`threeCyclesL m` lists `List.formPerm [a, b, c]` over the triples of distinct points of `[m]`;
`mem_threeCyclesL`: its members are exactly the 3-cycles (each 3-cycle `σ` is
`formPerm (toList σ x)` for a point `x` it moves).
-/

namespace GaloisGroups

open Equiv

/-- The triples of distinct points of `[m]`. -/
def tripleList (m : ℕ) : List (Fin m × Fin m × Fin m) :=
  (List.finRange m).flatMap fun a => (List.finRange m).flatMap fun b =>
    ((List.finRange m).filter fun c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)).map fun c => (a, b, c)

theorem mem_tripleList {m : ℕ} {a b c : Fin m} :
    (a, b, c) ∈ tripleList m ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp [tripleList]

/-- The 3-cycles of `S_m`, as a list (with repetitions). -/
def threeCyclesL (m : ℕ) : List (Perm (Fin m)) :=
  (tripleList m).map fun t => List.formPerm [t.1, t.2.1, t.2.2]

theorem isThreeCycle_formPerm {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (List.formPerm [a, b, c]).IsThreeCycle := by
  rw [← _root_.card_support_eq_three_iff, List.support_formPerm_of_nodup _ (by simp [hab, hac, hbc])
    (by intro x h; simp at h)]
  simp [hab, hac, hbc]

theorem mem_threeCyclesL {m : ℕ} {σ : Perm (Fin m)} : σ ∈ threeCyclesL m ↔ σ.IsThreeCycle := by
  constructor
  · intro h
    simp only [threeCyclesL, List.mem_map] at h
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := h
    obtain ⟨hab, hac, hbc⟩ := mem_tripleList.1 ht
    exact isThreeCycle_formPerm hab hac hbc
  · intro h
    obtain ⟨x, hx⟩ : σ.support.Nonempty := Finset.card_pos.1 (by rw [h.card_support]; omega)
    have hcyc := h.isCycle
    have hxs : σ x ≠ x := Perm.mem_support.1 hx
    have hco : σ.cycleOf x = σ := hcyc.cycleOf_eq hxs
    have hlen : (σ.toList x).length = 3 := by
      rw [Perm.length_toList, hco, h.card_support]
    have hnd := Perm.nodup_toList σ x
    have hform : (σ.toList x).formPerm = σ := by rw [Perm.formPerm_toList, hco]
    obtain ⟨a, b, c, habc⟩ : ∃ a b c, σ.toList x = [a, b, c] := by
      match hl : σ.toList x, hlen with
      | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
    rw [habc] at hnd hform
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hnd
    simp only [threeCyclesL, List.mem_map]
    exact ⟨(a, b, c), mem_tripleList.2 ⟨hnd.1.1, hnd.1.2, hnd.2⟩, hform⟩

end GaloisGroups
