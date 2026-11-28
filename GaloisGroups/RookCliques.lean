import Mathlib

/-!
# Product structure from the rook graph (the case `r = 2`, `k = 1` of Theorem A)

The rook graph `K_m □ K_m` on `α × α` (`p ~ q` iff `p ≠ q` and they share a row or a column):
* every nonempty clique lies in a row or in a column (`clique_sub_row_or_col`);
* rows and columns are cliques, and for `|α| ≥ 2` they are maximal (`row_maximal`, `col_maximal`);
* the maximal cliques are exactly the rows and the columns (`maximal_clique_iff`);
* rows are pairwise disjoint and a row meets a column in exactly one point;
* for `m = 3` the graph is self-complementary (`rook3_self_complementary`, via
  `(a, b) ↦ (a + b, a - b)` on `ZMod 3`), and the image of a row is neither a row nor a column of
  the original graph (`rook3_ambiguous`). So for `m = 3` the clique reconstruction alone does not
  distinguish the true orbital from the complementary one; this is why the algorithm of Theorem A
  checks that the clique sums are distinct and the action is faithful before accepting a structure.
-/

namespace GaloisGroups

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Adjacency in the rook graph `K_m □ K_m`. -/
def rookAdj (p q : α × α) : Prop := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)

instance : DecidableRel (rookAdj (α := α)) := fun p q => by unfold rookAdj; infer_instance

/-- A clique of the rook graph. -/
def IsRookClique (S : Finset (α × α)) : Prop := ∀ p ∈ S, ∀ q ∈ S, p ≠ q → rookAdj p q

def row (a : α) : Finset (α × α) := Finset.univ.filter (fun p => p.1 = a)
def col (b : α) : Finset (α × α) := Finset.univ.filter (fun p => p.2 = b)

theorem mem_row {a : α} {p : α × α} : p ∈ row a ↔ p.1 = a := by simp [row]
theorem mem_col {b : α} {p : α × α} : p ∈ col b ↔ p.2 = b := by simp [col]

theorem row_clique (a : α) : IsRookClique (row a) := by
  intro p hp q hq hpq
  exact ⟨hpq, Or.inl ((mem_row.1 hp).trans (mem_row.1 hq).symm)⟩

theorem col_clique (b : α) : IsRookClique (col b) := by
  intro p hp q hq hpq
  exact ⟨hpq, Or.inr ((mem_col.1 hp).trans (mem_col.1 hq).symm)⟩

/-- Every nonempty clique lies in a row or in a column. -/
theorem clique_sub_row_or_col {S : Finset (α × α)} (hS : IsRookClique S) {p : α × α}
    (hp : p ∈ S) : S ⊆ row p.1 ∨ S ⊆ col p.2 := by
  by_cases hrow : ∀ q ∈ S, q.1 = p.1
  · exact Or.inl (fun q hq => mem_row.2 (hrow q hq))
  · right
    push Not at hrow
    obtain ⟨q, hq, hqp⟩ := hrow
    have hqp' : q ≠ p := fun e => hqp (by rw [e])
    have hq2 : q.2 = p.2 := by
      rcases (hS q hq p hp hqp').2 with h | h
      · exact absurd h hqp
      · exact h
    intro r hr
    rw [mem_col]
    by_contra hr2
    have hrp : r ≠ p := fun e => hr2 (by rw [e])
    have hrq : r ≠ q := fun e => hr2 (by rw [e, hq2])
    have h1 : r.1 = p.1 := by
      rcases (hS r hr p hp hrp).2 with h | h
      · exact h
      · exact absurd h hr2
    have h2 : r.1 = q.1 := by
      rcases (hS r hr q hq hrq).2 with h | h
      · exact h
      · exact absurd (h.trans hq2) hr2
    exact hqp (h2.symm.trans h1)

/-- A row is a maximal clique when `|α| ≥ 2`. -/
theorem row_maximal (h2 : 2 ≤ Fintype.card α) (a : α) {T : Finset (α × α)}
    (hT : IsRookClique T) (hsub : row a ⊆ T) : T = row a := by
  apply le_antisymm _ hsub
  intro r hr
  rw [mem_row]
  by_contra hra
  obtain ⟨b, hb⟩ : ∃ b : α, b ≠ r.2 := by
    have : 1 < Fintype.card α := by omega
    exact Fintype.exists_ne_of_one_lt_card this r.2
  have hmem : (a, b) ∈ T := hsub (mem_row.2 rfl)
  have hne : r ≠ (a, b) := fun e => hra (by rw [e])
  rcases (hT r hr (a, b) hmem hne).2 with h | h
  · exact hra h
  · exact hb h.symm

/-- A column is a maximal clique when `|α| ≥ 2`. -/
theorem col_maximal (h2 : 2 ≤ Fintype.card α) (b : α) {T : Finset (α × α)}
    (hT : IsRookClique T) (hsub : col b ⊆ T) : T = col b := by
  apply le_antisymm _ hsub
  intro r hr
  rw [mem_col]
  by_contra hrb
  obtain ⟨a, ha⟩ : ∃ a : α, a ≠ r.1 := by
    have : 1 < Fintype.card α := by omega
    exact Fintype.exists_ne_of_one_lt_card this r.1
  have hmem : (a, b) ∈ T := hsub (mem_col.2 rfl)
  have hne : r ≠ (a, b) := fun e => hrb (by rw [e])
  rcases (hT r hr (a, b) hmem hne).2 with h | h
  · exact ha h.symm
  · exact hrb h

/-- **The maximal cliques of `K_m □ K_m` are exactly the rows and the columns** (`m ≥ 2`). -/
theorem maximal_clique_iff (h2 : 2 ≤ Fintype.card α) (S : Finset (α × α)) :
    (IsRookClique S ∧ S.Nonempty ∧ ∀ T, IsRookClique T → S ⊆ T → T = S) ↔
      (∃ a, S = row a) ∨ (∃ b, S = col b) := by
  constructor
  · rintro ⟨hS, ⟨p, hp⟩, hmax⟩
    rcases clique_sub_row_or_col hS hp with h | h
    · exact Or.inl ⟨p.1, (hmax _ (row_clique p.1) h).symm⟩
    · exact Or.inr ⟨p.2, (hmax _ (col_clique p.2) h).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨row_clique a, ?_, fun T hT hsub => row_maximal h2 a hT hsub⟩
      obtain ⟨b⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
      exact ⟨(a, b), mem_row.2 rfl⟩
    · refine ⟨col_clique b, ?_, fun T hT hsub => col_maximal h2 b hT hsub⟩
      obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
      exact ⟨(a, b), mem_col.2 rfl⟩

theorem rows_disjoint {a a' : α} (h : a ≠ a') : Disjoint (row a) (row a') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact h ((mem_row.1 hp).symm.trans (mem_row.1 hp'))

theorem row_inter_col (a b : α) : row a ∩ col b = {(a, b)} := by
  ext p
  simp only [Finset.mem_inter, mem_row, mem_col, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- The map `(a, b) ↦ (a + b, a - b)` on `ZMod 3 × ZMod 3`. -/
def psi3 (p : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := (p.1 + p.2, p.1 - p.2)

/-- `K_3 □ K_3` is self-complementary: `psi3` is a bijection carrying adjacency to
non-adjacency (Paley graph of order 9). -/
theorem rook3_self_complementary :
    Function.Bijective psi3 ∧
      ∀ p q : ZMod 3 × ZMod 3, p ≠ q → (rookAdj p q ↔ ¬ rookAdj (psi3 p) (psi3 q)) := by
  constructor
  · rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨by unfold psi3; decide, rfl⟩
  · unfold psi3; decide

/-- The image of a row under `psi3` is neither a row nor a column, so the complementary orbital
gives a second, different `K_3 □ K_3` structure. -/
theorem rook3_ambiguous :
    (row (0 : ZMod 3)).image psi3 ∉ (Finset.univ.image fun a : ZMod 3 => row a) ∧
      (row (0 : ZMod 3)).image psi3 ∉ (Finset.univ.image fun b : ZMod 3 => col b) := by
  unfold psi3 row col; decide

end GaloisGroups
