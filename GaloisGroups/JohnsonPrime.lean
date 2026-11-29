import Mathlib
import GaloisGroups.JohnsonCliques

/-!
# Johnson graphs are prime (Lemma 2.9 (b)); stars (Lemma 3.2)

* `boxProd_neighbors_not_adj`, `boxProd_neighbor_cases`: in `G □ H` a neighbour of `(x, x')` has the
  form `(y, x')` with `x ~ y` or `(x, y')` with `x' ~ y'`, and no neighbour of the first form is
  adjacent to one of the second form.
* `jadj_eq_insert_erase`: every neighbour of a `k`-set `S` in the Johnson graph is
  `insert b (S.erase a)` with `a ∈ S` and `b ∉ S`.
* `johnson_nbhd_dist_two`: two neighbours of `S` are equal or adjacent to a common neighbour of `S`
  (possibly one of them).
* `johnsonGraph`, `johnson_not_boxProd`: under an isomorphism `J(α, k) ≃g G □ H`, at every vertex
  one of the two factors has no edge.
* `johnson_prime`: consequently `J(α, k)` is not isomorphic to `G □ H` when `G` and `H` are connected
  and have at least two vertices each. This holds for every `k`.
* `star_meet_of_card_inter` (Lemma 3.2): if two `(k - 1)`-sets meet in `k - 2` points, their union is
  a `k`-set containing both, so their stars meet; this is the converse of `star_inter`.
-/

namespace GaloisGroups

open Finset

section Box

variable {β γ : Type*} {G : SimpleGraph β} {H : SimpleGraph γ}

/-- Neighbours of `(x, x')` in `G □ H` of the two kinds are never adjacent. -/
theorem boxProd_neighbors_not_adj {x y : β} {x' y' : γ} (hy : G.Adj x y) (hy' : H.Adj x' y') :
    ¬ (G □ H).Adj (y, x') (x, y') := by
  rw [SimpleGraph.boxProd_adj]
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact hy'.ne h
  · exact hy.ne h.symm

/-- A neighbour of `(x, x')` in `G □ H` changes exactly one coordinate. -/
theorem boxProd_neighbor_cases {x : β} {x' : γ} {z : β × γ} (h : (G □ H).Adj (x, x') z) :
    (G.Adj x z.1 ∧ z.2 = x') ∨ (H.Adj x' z.2 ∧ z.1 = x) := by
  rw [SimpleGraph.boxProd_adj] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr ⟨h1, h2.symm⟩

end Box

section Johnson

variable {α : Type*} [DecidableEq α]

/-- Exchanging one point of `S` gives a neighbour of `S`. -/
theorem jadj_exchange {k : ℕ} {S : Finset α} (hS : S.card = k) {a b : α} (ha : a ∈ S)
    (hb : b ∉ S) : JAdj k S (insert b (S.erase a)) := by
  have hbe : b ∉ S.erase a := fun h => hb (mem_of_mem_erase h)
  have hpos : 0 < S.card := card_pos.2 ⟨a, ha⟩
  refine ⟨hS, ?_, ?_⟩
  · rw [card_insert_of_notMem hbe, card_erase_of_mem ha]
    omega
  · have e : S ∩ insert b (S.erase a) = S.erase a := by
      ext z
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨hzS, rfl | h⟩
        · exact absurd hzS hb
        · exact h
      · intro h
        exact ⟨h.2, Or.inr h⟩
    rw [e, card_erase_of_mem ha]
    omega

/-- **Neighbours in the Johnson graph.** Every neighbour of `S` is `insert b (S.erase a)` with
`a ∈ S` and `b ∉ S`. -/
theorem jadj_eq_insert_erase {k : ℕ} {S R : Finset α} (h : JAdj k S R) :
    ∃ a ∈ S, ∃ b ∉ S, R = insert b (S.erase a) := by
  obtain ⟨hS, hR, hSR⟩ := h
  have h1 : (S \ R).card = 1 := by
    have := card_sdiff_add_card_inter S R
    omega
  have h2 : (R \ S).card = 1 := by
    have := card_sdiff_add_card_inter R S
    rw [inter_comm] at this
    omega
  obtain ⟨a, ha⟩ := card_eq_one.1 h1
  obtain ⟨b, hb⟩ := card_eq_one.1 h2
  have haSR : a ∈ S \ R := by rw [ha]; exact mem_singleton_self a
  have hbRS : b ∈ R \ S := by rw [hb]; exact mem_singleton_self b
  obtain ⟨haS, haR⟩ := mem_sdiff.1 haSR
  obtain ⟨hbR, hbS⟩ := mem_sdiff.1 hbRS
  refine ⟨a, haS, b, hbS, ?_⟩
  ext z
  simp only [mem_insert, mem_erase]
  constructor
  · intro hz
    by_cases hzS : z ∈ S
    · exact Or.inr ⟨fun h => haR (h ▸ hz), hzS⟩
    · left
      have : z ∈ R \ S := mem_sdiff.2 ⟨hz, hzS⟩
      rw [hb] at this
      exact mem_singleton.1 this
  · rintro (rfl | ⟨hza, hzS⟩)
    · exact hbR
    · by_contra hzR
      have : z ∈ S \ R := mem_sdiff.2 ⟨hzS, hzR⟩
      rw [ha] at this
      exact hza (mem_singleton.1 this)

/-- **The neighbourhood of a vertex of `J(α, k)` has diameter at most two.** -/
theorem johnson_nbhd_dist_two {k : ℕ} {S R₁ R₂ : Finset α} (h₁ : JAdj k S R₁)
    (h₂ : JAdj k S R₂) :
    ∃ R₃, JAdj k S R₃ ∧ (R₁ = R₃ ∨ JAdj k R₁ R₃) ∧ (R₃ = R₂ ∨ JAdj k R₃ R₂) := by
  have hS : S.card = k := h₁.1
  obtain ⟨a, ha, b, hb, rfl⟩ := jadj_eq_insert_erase h₁
  obtain ⟨a', ha', b', hb', rfl⟩ := jadj_eq_insert_erase h₂
  have hpos : 0 < S.card := card_pos.2 ⟨a, ha⟩
  refine ⟨insert b' (S.erase a), jadj_exchange hS ha hb', ?_, ?_⟩
  · by_cases hbb : b = b'
    · left
      rw [hbb]
    · right
      refine star_part_adj ?_ (fun h => hb (mem_of_mem_erase h))
        (fun h => hb' (mem_of_mem_erase h)) hbb
      rw [card_erase_of_mem ha]
      omega
  · by_cases haa : a = a'
    · left
      rw [haa]
    · right
      have hb'a : b' ≠ a := fun h => hb' (h ▸ ha)
      have hb'a' : b' ≠ a' := fun h => hb' (h ▸ ha')
      rw [← erase_insert_of_ne hb'a, ← erase_insert_of_ne hb'a']
      exact top_part_adj (by rw [card_insert_of_notMem hb', hS]) (mem_insert_of_mem ha)
        (mem_insert_of_mem ha') haa

variable (α) in
/-- The Johnson graph on the `k`-subsets of `α`: two `k`-sets are adjacent when they meet in
`k - 1` points. -/
def johnsonGraph (k : ℕ) : SimpleGraph {S : Finset α // S.card = k} where
  Adj S R := (S.1 ∩ R.1).card + 1 = k
  symm := ⟨fun S R h => by rwa [inter_comm]⟩
  loopless := ⟨fun S h => by rw [inter_self, S.2] at h; omega⟩

theorem johnsonGraph_adj_iff {k : ℕ} (S R : {S : Finset α // S.card = k}) :
    (johnsonGraph α k).Adj S R ↔ JAdj k S.1 R.1 :=
  ⟨fun h => ⟨S.2, R.2, h⟩, fun h => h.2.2⟩

/-- **No vertex of the Johnson graph sees both factors of a Cartesian product.** Under an
isomorphism `J(α, k) ≃g G □ H`, at every vertex `S` either `G` or `H` has no edge at the
corresponding coordinate. -/
theorem johnson_not_boxProd {k : ℕ} {β γ : Type*} {G : SimpleGraph β} {H : SimpleGraph γ}
    (e : johnsonGraph α k ≃g G □ H) (S : {S : Finset α // S.card = k}) :
    ¬ ((∃ y, G.Adj (e S).1 y) ∧ ∃ y', H.Adj (e S).2 y') := by
  rintro ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩
  have hS : e S = ((e S).1, (e S).2) := rfl
  set x := (e S).1
  set x' := (e S).2
  have hR₁ : (johnsonGraph α k).Adj S (e.symm (y, x')) := by
    rw [← e.map_adj_iff, e.apply_symm_apply, hS]
    exact SimpleGraph.boxProd_adj_left.2 hy
  have hR₂ : (johnsonGraph α k).Adj S (e.symm (x, y')) := by
    rw [← e.map_adj_iff, e.apply_symm_apply, hS]
    exact SimpleGraph.boxProd_adj_right.2 hy'
  obtain ⟨R₃, h₃, h13, h32⟩ :=
    johnson_nbhd_dist_two ((johnsonGraph_adj_iff _ _).1 hR₁) ((johnsonGraph_adj_iff _ _).1 hR₂)
  let V₃ : {S : Finset α // S.card = k} := ⟨R₃, h₃.2.1⟩
  have hV₃ : (johnsonGraph α k).Adj S V₃ := h₃.2.2
  have hw : (G □ H).Adj (x, x') (e V₃) := by
    rw [← hS]
    exact e.map_adj_iff.2 hV₃
  rcases boxProd_neighbor_cases hw with ⟨hG, hw2⟩ | ⟨hH, hw1⟩
  · -- `e V₃ = (w, x')` with `x ~ w`: it cannot be equal or adjacent to `(x, y')`
    have he : e V₃ = ((e V₃).1, x') := by rw [← hw2]
    rcases h32 with h | h
    · have hV : V₃ = e.symm (x, y') := Subtype.ext h
      have : e V₃ = (x, y') := by rw [hV, e.apply_symm_apply]
      rw [he] at this
      exact hy'.ne (congrArg Prod.snd this)
    · have hadj : (johnsonGraph α k).Adj V₃ (e.symm (x, y')) := h.2.2
      have h' := e.map_adj_iff.2 hadj
      rw [e.apply_symm_apply, he] at h'
      exact boxProd_neighbors_not_adj hG hy' h'
  · -- `e V₃ = (x, w')` with `x' ~ w'`: it cannot be equal or adjacent to `(y, x')`
    have he : e V₃ = (x, (e V₃).2) := by rw [← hw1]
    rcases h13 with h | h
    · have hV : e.symm (y, x') = V₃ := Subtype.ext h
      have : e V₃ = (y, x') := by rw [← hV, e.apply_symm_apply]
      rw [he] at this
      exact hy.ne (congrArg Prod.fst this)
    · have hadj : (johnsonGraph α k).Adj (e.symm (y, x')) V₃ := h.2.2
      have h' := e.map_adj_iff.2 hadj
      rw [e.apply_symm_apply, he] at h'
      exact boxProd_neighbors_not_adj hy hH h'

omit [DecidableEq α] in
/-- In a connected graph with at least two vertices every vertex has a neighbour. -/
theorem exists_adj_of_connected {β : Type*} [Nontrivial β] {G : SimpleGraph β} (hG : G.Connected)
    (x : β) : ∃ y, G.Adj x y := by
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨p⟩ := hG.preconnected x y
  cases p with
  | nil => exact absurd rfl hy
  | cons h _ => exact ⟨_, h⟩

/-- **Lemma 2.9 (b): Johnson graphs are prime.** If `G` and `H` are connected graphs with at least
two vertices each, then the Johnson graph `J(α, k)` (when it has a vertex) is not isomorphic to
`G □ H`. -/
theorem johnson_prime {k : ℕ} {β γ : Type*} [Nontrivial β] [Nontrivial γ] {G : SimpleGraph β}
    {H : SimpleGraph γ} (hG : G.Connected) (hH : H.Connected)
    (S : {S : Finset α // S.card = k}) : IsEmpty (johnsonGraph α k ≃g G □ H) :=
  ⟨fun e => johnson_not_boxProd e S
    ⟨exists_adj_of_connected hG _, exists_adj_of_connected hH _⟩⟩

/-- **Stars that meet (Lemma 3.2).** If two `(k - 1)`-sets `T` and `T'` meet in `k - 2` points,
then `T ∪ T'` is a `k`-set containing both. -/
theorem star_meet_of_card_inter {k : ℕ} {T T' : Finset α} (hT : T.card + 1 = k)
    (hT' : T'.card + 1 = k) (hTT' : (T ∩ T').card + 2 = k) :
    (T ∪ T').card = k ∧ T ⊆ T ∪ T' ∧ T' ⊆ T ∪ T' := by
  refine ⟨?_, subset_union_left, subset_union_right⟩
  have := card_union_add_card_inter T T'
  omega

end Johnson

end GaloisGroups
