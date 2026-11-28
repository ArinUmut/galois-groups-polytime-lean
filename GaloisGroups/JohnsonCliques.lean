import Mathlib

/-!
# Common neighbourhoods and stars in Johnson graphs (Lemma 3.2 of the paper)

The Johnson graph `J(m,k)` has as vertices the `k`-subsets of a finite set; two of them are
adjacent when they meet in `k - 1` points. For an edge `{S, S'}` put `T = S ∩ S'` and `U = S ∪ S'`.

* `common_neighbour_cases`: a common neighbour `R` of `S` and `S'` either contains `T` and has
  exactly one point outside `U` (the *star* part), or lies in `U` and misses exactly one point of
  `T` (the *top* part).
* `star_part_adj`, `top_part_adj`, `star_top_not_adj`: each part is a clique, and there are no
  edges between the two parts. So the common neighbourhood of an edge is the disjoint union of two
  cliques with no edges between them, as used in the reconstruction algorithm.
* `star_inter`: if a `k`-set contains two distinct `(k-1)`-sets `T` and `T'`, it equals `T ∪ T'` and
  `|T ∩ T'| = k - 2`. So two stars meet in at most one vertex, and the graph of stars is `J(m,k-1)`.
* `biUnion_erase`: a set with at least two elements is the union of the sets obtained by deleting one
  of its points; this recovers a vertex from the stars that contain it.
-/

namespace GaloisGroups

open Finset

variable {α : Type*} [DecidableEq α]

/-- Adjacency of `k`-sets in the Johnson graph: they meet in `k - 1` points. -/
def JAdj (k : ℕ) (S R : Finset α) : Prop := S.card = k ∧ R.card = k ∧ (S ∩ R).card + 1 = k

theorem JAdj.symm {k : ℕ} {S R : Finset α} (h : JAdj k S R) : JAdj k R S :=
  ⟨h.2.1, h.1, by rw [inter_comm]; exact h.2.2⟩

/-- **Common neighbours of an edge.** A `k`-set adjacent to both ends of the edge `{S, S'}` either
contains `S ∩ S'` and has exactly one point outside `S ∪ S'`, or is contained in `S ∪ S'` and misses
exactly one point of `S ∩ S'`. -/
theorem common_neighbour_cases {k : ℕ} {S S' R : Finset α}
    (hSS' : JAdj k S S') (hS : JAdj k S R) (hS' : JAdj k S' R) :
    (S ∩ S' ⊆ R ∧ (R \ (S ∪ S')).card = 1) ∨ (R ⊆ S ∪ S' ∧ ((S ∩ S') \ R).card = 1) := by
  obtain ⟨_, _, hT⟩ := hSS'
  obtain ⟨_, hRk, hSR⟩ := hS
  obtain ⟨_, _, hS'R⟩ := hS'
  -- inclusion–exclusion inside `R`
  have hU : (R ∩ (S ∪ S')).card + (R ∩ (S ∩ S')).card = (S ∩ R).card + (S' ∩ R).card := by
    have e1 : R ∩ (S ∪ S') = (S ∩ R) ∪ (S' ∩ R) := by
      ext x; simp only [mem_inter, mem_union]; tauto
    have e2 : R ∩ (S ∩ S') = (S ∩ R) ∩ (S' ∩ R) := by
      ext x; simp only [mem_inter]; tauto
    rw [e1, e2, card_union_add_card_inter]
  have hRT : (R ∩ (S ∩ S')).card ≤ (S ∩ S').card := card_le_card inter_subset_right
  have hRU : (R ∩ (S ∪ S')).card ≤ R.card := card_le_card inter_subset_left
  have hdiff1 := card_sdiff_add_card_inter R (S ∪ S')
  have hdiff2 := card_sdiff_add_card_inter (S ∩ S') R
  have hcomm : (S ∩ S' ∩ R).card = (R ∩ (S ∩ S')).card := by rw [inter_comm]
  by_cases hcase : (R ∩ (S ∩ S')).card = (S ∩ S').card
  · left
    refine ⟨?_, by omega⟩
    have h : R ∩ (S ∩ S') = S ∩ S' := eq_of_subset_of_card_le inter_subset_right (by omega)
    intro x hx
    have hx' : x ∈ R ∩ (S ∩ S') := by rw [h]; exact hx
    exact (mem_inter.1 hx').1
  · right
    refine ⟨?_, by omega⟩
    have h : R ∩ (S ∪ S') = R := eq_of_subset_of_card_le inter_subset_left (by omega)
    intro x hx
    have hx' : x ∈ R ∩ (S ∪ S') := by rw [h]; exact hx
    exact (mem_inter.1 hx').2

/-- The star part is a clique: `insert b T` and `insert b' T` meet in `T`. -/
theorem star_part_adj {k : ℕ} {T : Finset α} (hT : T.card + 1 = k) {b b' : α}
    (hb : b ∉ T) (hb' : b' ∉ T) (hbb' : b ≠ b') : JAdj k (insert b T) (insert b' T) := by
  refine ⟨by rw [card_insert_of_notMem hb]; omega, by rw [card_insert_of_notMem hb']; omega, ?_⟩
  have h : insert b T ∩ insert b' T = T := by
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact absurd (h1.symm.trans h2) hbb'
      · exact h2
      · exact h1
      · exact h1
    · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
  rw [h]; exact hT

/-- The top part is a clique: `U.erase a` and `U.erase a'` meet in `k - 1` points. -/
theorem top_part_adj {k : ℕ} {U : Finset α} (hU : U.card = k + 1) {a a' : α}
    (ha : a ∈ U) (ha' : a' ∈ U) (haa' : a ≠ a') : JAdj k (U.erase a) (U.erase a') := by
  have h2 : 2 ≤ U.card := by
    have hsub : ({a, a'} : Finset α) ⊆ U := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha
      · rw [mem_singleton.1 hx]; exact ha'
    have := card_le_card hsub
    rwa [card_pair haa'] at this
  refine ⟨by rw [card_erase_of_mem ha]; omega, by rw [card_erase_of_mem ha']; omega, ?_⟩
  have h : U.erase a ∩ U.erase a' = (U.erase a).erase a' := by
    ext x; simp only [mem_inter, mem_erase]; tauto
  rw [h, card_erase_of_mem (mem_erase.2 ⟨Ne.symm haa', ha'⟩), card_erase_of_mem ha]
  omega

/-- There are no edges between the star part and the top part. -/
theorem star_top_not_adj {k : ℕ} {T U : Finset α} (hTU : T ⊆ U) (hT : T.card + 1 = k)
    {a b : α} (ha : a ∈ T) (hb : b ∉ U) : ¬ JAdj k (insert b T) (U.erase a) := by
  rintro ⟨-, -, h⟩
  have hpos : 0 < T.card := card_pos.2 ⟨a, ha⟩
  have e : insert b T ∩ U.erase a = T.erase a := by
    ext x
    simp only [mem_inter, mem_insert, mem_erase]
    constructor
    · rintro ⟨rfl | hx, hxa, hxU⟩
      · exact absurd hxU hb
      · exact ⟨hxa, hx⟩
    · rintro ⟨hxa, hx⟩; exact ⟨Or.inr hx, hxa, hTU hx⟩
  rw [e, card_erase_of_mem ha] at h
  omega

/-- **Stars meet in at most one vertex.** If a `k`-set contains two distinct `(k-1)`-sets `T` and
`T'`, then it equals `T ∪ T'`, and `|T ∩ T'| = k - 2`. -/
theorem star_inter {k : ℕ} {T T' R : Finset α} (hT : T.card + 1 = k) (hT' : T'.card + 1 = k)
    (hne : T ≠ T') (hR : R.card = k) (h1 : T ⊆ R) (h2 : T' ⊆ R) :
    R = T ∪ T' ∧ (T ∩ T').card + 2 = k := by
  have hsub : T ∪ T' ⊆ R := union_subset h1 h2
  have hlt : T.card < (T ∪ T').card := by
    apply card_lt_card
    refine ⟨subset_union_left, fun h => hne ?_⟩
    have hT'T : T' ⊆ T := fun x hx => h (mem_union_right _ hx)
    exact (eq_of_subset_of_card_le hT'T (by omega)).symm
  have hle := card_le_card hsub
  have hui := card_union_add_card_inter T T'
  refine ⟨(eq_of_subset_of_card_le hsub (by omega)).symm, by omega⟩

/-- A set with at least two elements is the union of the sets obtained by deleting one point. -/
theorem biUnion_erase {S : Finset α} (hS : 2 ≤ S.card) : S.biUnion (fun a => S.erase a) = S := by
  ext x
  simp only [mem_biUnion, mem_erase]
  constructor
  · rintro ⟨a, -, -, hx⟩; exact hx
  · intro hx
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < S.card) x
    exact ⟨y, hy, Ne.symm hyx, hx⟩

end GaloisGroups
