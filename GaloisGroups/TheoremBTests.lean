import Mathlib
import GaloisGroups.KummerLattice

/-!
# The three tests of Theorem B (b)

Let `n ≥ 3`. By `symmetric_lattice` and `alternating_lattice`, the relation module `R ≤ 𝔽₂^n` is one
of `⊥`, `span {𝟙}`, the even-weight space `E` and `⊤`. The tests of Theorem B (b) are
`𝟙 ∈ R`, `e_i ∈ R` and `e_i + e_j ∈ R` for distinct `i, j`.

* `mem_span_onesV`, `ev_ne_zero`, `ev_ne_onesV`, `ev_add_ne_zero`, `ev_add_ne_onesV`,
  `onesV_ne_zero`, `ev_not_mem_evenSub`, `ev_add_mem_evenSub`: the outcomes of the three tests on
  each of the four modules.
* `theoremB_tests_determine`: two modules of the list with the same three outcomes are equal; so the
  three tests determine `R`.
-/

namespace GaloisGroups

variable {n : ℕ}

theorem mem_span_onesV {v : Fin n → ZMod 2} :
    v ∈ Submodule.span (ZMod 2) {onesV n} ↔ v = 0 ∨ v = onesV n := by
  rw [Submodule.mem_span_singleton]
  have h01 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  constructor
  · rintro ⟨a, rfl⟩
    rcases h01 a with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

theorem ev_ne_zero (i : Fin n) : ev i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [ev] at this

theorem ev_ne_onesV {i j : Fin n} (hij : i ≠ j) : ev i ≠ onesV n := by
  intro h
  have := congrFun h j
  simp [ev, onesV, Ne.symm hij] at this

theorem ev_add_ne_zero {i j : Fin n} (hij : i ≠ j) : ev i + ev j ≠ 0 := by
  intro h
  have := congrFun h i
  simp [ev, hij] at this

theorem ev_add_ne_onesV {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) : ev i + ev j ≠ onesV n := by
  intro h
  have := congrFun h k
  simp [ev, onesV, hki, hkj] at this

theorem onesV_ne_zero (i : Fin n) : onesV n ≠ 0 := by
  intro h
  have := congrFun h i
  simp [onesV] at this

theorem ev_not_mem_evenSub (i : Fin n) : ev i ∉ evenSub n := by
  intro h
  have h' : ∑ k, ev i k = 0 := h
  simp [ev] at h'

theorem ev_add_mem_evenSub (i j : Fin n) : ev i + ev j ∈ evenSub n := by
  show ∑ k, (ev i + ev j) k = 0
  simp only [Pi.add_apply, Finset.sum_add_distrib, ev, Finset.sum_pi_single']
  simp
  decide

/-- **Theorem B (b): the three tests determine `R`.** Let `n ≥ 3` and let `R, R'` be among `⊥`,
`span {𝟙}`, `E` and `⊤`. If `𝟙`, `e_i` and `e_i + e_j` (`i ≠ j`) lie in `R` exactly when they lie in
`R'`, then `R = R'`. -/
theorem theoremB_tests_determine (hn : 3 ≤ n) {R R' : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hR : R = ⊥ ∨ R = Submodule.span (ZMod 2) {onesV n} ∨ R = evenSub n ∨ R = ⊤)
    (hR' : R' = ⊥ ∨ R' = Submodule.span (ZMod 2) {onesV n} ∨ R' = evenSub n ∨ R' = ⊤)
    {i j : Fin n} (hij : i ≠ j)
    (h1 : onesV n ∈ R ↔ onesV n ∈ R') (h2 : ev i ∈ R ↔ ev i ∈ R')
    (h3 : ev i + ev j ∈ R ↔ ev i + ev j ∈ R') : R = R' := by
  -- a third coordinate
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have h : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        _ < n := by omega
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  have t1 : onesV n ∉ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
    rw [Submodule.mem_bot]; exact onesV_ne_zero i
  have t2 : onesV n ∈ Submodule.span (ZMod 2) {onesV n} := Submodule.mem_span_singleton_self _
  have t3 : ev i ∉ Submodule.span (ZMod 2) {onesV n} := by
    rw [mem_span_onesV, not_or]; exact ⟨ev_ne_zero i, ev_ne_onesV hij⟩
  have t4 : ev i + ev j ∉ Submodule.span (ZMod 2) {onesV n} := by
    rw [mem_span_onesV, not_or]; exact ⟨ev_add_ne_zero hij, ev_add_ne_onesV hki hkj⟩
  have t5 : ev i ∉ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
    rw [Submodule.mem_bot]; exact ev_ne_zero i
  have t6 : ev i + ev j ∉ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
    rw [Submodule.mem_bot]; exact ev_add_ne_zero hij
  have t7 : ev i ∉ evenSub n := ev_not_mem_evenSub i
  have t8 : ev i + ev j ∈ evenSub n := ev_add_mem_evenSub i j
  have t9 : ev i ∈ (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) := Submodule.mem_top
  rcases hR with rfl | rfl | rfl | rfl <;> rcases hR' with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd (h1.2 t2) t1
    | exact absurd (h1.1 t2) t1
    | exact absurd (h3.2 t8) t6
    | exact absurd (h3.1 t8) t6
    | exact absurd (h2.2 t9) t5
    | exact absurd (h2.1 t9) t5
    | exact absurd (h3.2 t8) t4
    | exact absurd (h3.1 t8) t4
    | exact absurd (h2.2 t9) t3
    | exact absurd (h2.1 t9) t3
    | exact absurd (h2.2 t9) t7
    | exact absurd (h2.1 t9) t7

end GaloisGroups
