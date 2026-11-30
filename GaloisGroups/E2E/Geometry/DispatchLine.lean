import GaloisGroups.E2E.Geometry.Dispatch

/-!
# The dispatcher: lines and dimensions (model, step 1)

* `cstarNEB_iff`: `cstarNEB out3` is the existence of three distinct collinear labels.
* `lineSizeB_eq`: `lineSizeB out3` is the number of points on the line `ι 0, ι 1` of the model.
* `cstarNEB_of_three`: a line with at least three points makes `cstarNEB` true.
* `cstarNEB_false`: if `Cstar G = ∅`, `cstarNEB out3 = false`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ} {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))}

theorem cstarNEB_iff : cstarNEB out = true ↔
    ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ lineB out x y z = true := by
  unfold cstarNEB
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, y, z, ⟨h1, h2, h3⟩, h⟩; exact ⟨x, y, z, h1, h2, h3, h⟩
  · rintro ⟨x, y, z, h1, h2, h3, h⟩; exact ⟨x, y, z, ⟨h1, h2, h3⟩, h⟩

theorem cstarNEB_false (hout : OrbitOK G out) (h : ∀ s : Finset (Fin n), s ∉ Cstar G) :
    cstarNEB out = false := by
  by_contra hne
  have := cstarNEB_iff.1 (by simpa using hne)
  obtain ⟨x, y, z, hxy, hxz, hyz, hl⟩ := this
  have := (lineB_iff hout x y z).1 hl
  rcases this with h1 | h1 | h1
  · exact hxz (h1.symm)
  · exact hyz (h1.symm)
  · exact h _ h1

theorem length_filter_eq_card (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = Nat.card {z : Fin n // p z = true} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
  congr 1
  ext z
  simp

theorem lineSizeB_eq (hn : 2 ≤ n) {X : Type} {L' : X → X → X → Prop} (ι : Fin n ≃ X)
    (hι : IsLineIso (LR (lineB out)) L' ι) :
    lineSizeB out = Nat.card {c : X // L' (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} := by
  unfold lineSizeB
  rw [dif_pos hn, length_filter_eq_card]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine Nat.card_congr (ι.subtypeEquiv fun z => ?_)
  exact hι _ _ z h01

theorem three_le_of_collinear (hn : 2 ≤ n) {X : Type} {L' : X → X → X → Prop} (ι : Fin n ≃ X)
    (hι : IsLineIso (LR (lineB out)) L' ι) (h : 3 ≤ Nat.card {c : X // L' (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c}) :
    cstarNEB out = true := by
  classical
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hsize : 3 ≤ lineSizeB out := by rw [lineSizeB_eq hn ι hι]; exact h
  rw [cstarNEB_iff]
  by_contra hcon
  push Not at hcon
  have hsub : ((List.finRange n).filter fun z => lineB out ⟨0, by omega⟩ ⟨1, by omega⟩ z).toFinset ⊆
      {(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩} := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hz
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact absurd hz (by simpa using hcon _ _ z h01 (Ne.symm hnot.1) (Ne.symm hnot.2))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)] at hcard
  have h2 : ({(⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩} : Finset (Fin n)).card ≤ 2 :=
    Finset.card_le_two
  unfold lineSizeB at hsize
  rw [dif_pos hn] at hsize
  omega

end GaloisGroups.E2E.Geometry
