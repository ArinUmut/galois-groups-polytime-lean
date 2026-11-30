import GaloisGroups.E2E.Geometry.YSymp
import GaloisGroups.E2E.Geometry.CompFrame
import GaloisGroups.E2E.Geometry.YSymp

/-!
# The symplectic greedy sequence (family (Y), computable layer and model)

For a Boolean relation `Zr` on `Fin n` (orthogonality seen from the origin `o`) the sequence
`sseq Zr o t` starts at `o` and takes as next point the first point `z ≠ o` that is `Zr`-related to all
earlier points of the current pair-block and, at even steps, not related to the partner:

* odd new index `t + 1`: `Zr (sseq i) z` for all `i ≤ t`;
* even new index `t + 1`: `Zr (sseq i) z` for all `i < t` and `¬ Zr (sseq t) z`.

`sseq_partial`: in the symplectic space `K^m` (`m` even) with `Zr x y ⇔ B (ι x - ι o) (ι y - ι o) = 0`, the
vectors `ι (sseq i) - ι o` form a partial symplectic family of every length `t ≤ m`; hence
`sseq_li` they are linearly independent for `t = m`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv

variable {n : ℕ} (Zr : Fin n → Fin n → Bool) (o : Fin n)

/-- The condition for the next point of the sequence, given the list of earlier points. -/
def condS (l : List (Fin n)) (z : Fin n) : Bool :=
  if l.length % 2 = 1 then l.all (fun y => Zr y z)
  else (l.dropLast.all (fun y => Zr y z)) && !Zr (l.getLast?.getD o) z

/-- The next point. -/
def pickS (l : List (Fin n)) : Fin n :=
  ((List.finRange n).find? fun z => decide (z ≠ o) && condS Zr o l z).getD o

/-- The lists of the sequence. -/
def sl : ℕ → List (Fin n)
  | 0 => [o]
  | t + 1 => sl t ++ [pickS Zr o (sl t)]

/-- The symplectic greedy sequence. -/
def sseq (t : ℕ) : Fin n := (sl Zr o t).getD t o

theorem length_sl (t : ℕ) : (sl Zr o t).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [sl, ih]

theorem sseq_zero : sseq Zr o 0 = o := rfl

theorem sseq_succ (t : ℕ) : sseq Zr o (t + 1) = pickS Zr o (sl Zr o t) := by
  unfold sseq
  rw [show sl Zr o (t + 1) = sl Zr o t ++ [pickS Zr o (sl Zr o t)] from rfl,
    List.getD_append_right _ _ _ _ (by rw [length_sl])]
  simp [length_sl]

theorem sl_eq (t : ℕ) : sl Zr o t = (List.range (t + 1)).map (sseq Zr o) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hr : List.range (t + 1 + 1) = List.range (t + 1) ++ [t + 1] := List.range_succ
    rw [hr, List.map_append, ← ih]
    simp [sl, sseq_succ]

theorem condS_sl (t : ℕ) (z : Fin n) :
    condS Zr o (sl Zr o t) z = true ↔
      (t % 2 = 0 ∧ ∀ i, i ≤ t → Zr (sseq Zr o i) z = true) ∨
      (t % 2 = 1 ∧ (∀ i, i < t → Zr (sseq Zr o i) z = true) ∧ Zr (sseq Zr o t) z = false) := by
  unfold condS
  rw [sl_eq, List.length_map, List.length_range]
  by_cases ht : t % 2 = 0
  · have : (t + 1) % 2 = 1 := by omega
    rw [if_pos this]
    simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Nat.lt_succ_iff]
    constructor
    · intro h; exact Or.inl ⟨ht, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · omega
  · have ht' : t % 2 = 1 := by omega
    have : ¬ (t + 1) % 2 = 1 := by omega
    rw [if_neg this]
    have hr : List.range (t + 1) = List.range t ++ [t] := List.range_succ
    rw [hr, List.map_append]
    simp only [List.map_cons, List.map_nil, List.dropLast_concat, List.getLast?_concat,
      Option.getD_some, List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨ht', h1, h2⟩
    · rintro (⟨h, -⟩ | ⟨-, h1, h2⟩)
      · omega
      · exact ⟨h1, h2⟩

theorem pickS_spec (l : List (Fin n)) (h : ∃ z, z ≠ o ∧ condS Zr o l z = true) :
    pickS Zr o l ≠ o ∧ condS Zr o l (pickS Zr o l) = true := by
  unfold pickS
  rcases hf : (List.finRange n).find? fun z => decide (z ≠ o) && condS Zr o l z with _ | z
  · exfalso
    obtain ⟨z, hz, hc⟩ := h
    have := List.find?_eq_none.1 hf z (List.mem_finRange z)
    simp [hz, hc] at this
  · have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this

section Model

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- **The symplectic greedy sequence is a partial symplectic family** of every length `t ≤ dim V`
(`dim V` even), when `Zr` is the orthogonality relation seen from `o`. -/
theorem sseq_partial (hB : B.IsAlt) (hBn : B.Nondegenerate) (ι : Fin n ≃ V)
    (hZ : ∀ x y, Zr x y = true ↔ B (ι x - ι o) (ι y - ι o) = 0) :
    ∀ t, t ≤ Module.finrank K V → PartialSymp B (fun i => ι (sseq Zr o i) - ι o) t := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun i hi hit => by omega, fun i j hi hij hjt _ => by omega,
      fun i hi ho hit => by omega⟩
  | succ t ih =>
    intro ht1
    have hP := ih (by omega)
    set w : ℕ → V := fun i => ι (sseq Zr o i) - ι o with hw
    have hw0 : w 0 = 0 := by simp [hw, sseq_zero]
    -- the vector `v` and the point `z`
    have hex : ∃ z, z ≠ o ∧ condS Zr o (sl Zr o t) z = true := by
      by_cases htp : t % 2 = 0
      · obtain ⟨v, hv0, hv⟩ := ext_odd hB hBn hP (by omega)
        refine ⟨ι.symm (ι o + v), fun h => hv0 ?_, ?_⟩
        · have := congrArg ι h
          simpa using this
        · rw [condS_sl]
          refine Or.inl ⟨htp, fun i hi => (hZ _ _).2 ?_⟩
          rw [Equiv.apply_symm_apply, add_sub_cancel_left]
          by_cases hi0 : i = 0
          · subst hi0; simp [sseq_zero]
          · exact hv i (by omega) hi
      · have htp' : t % 2 = 1 := by omega
        obtain ⟨v, hv, hvt⟩ := ext_even hB hBn hP htp' (by omega)
        have hv0 : v ≠ 0 := fun h => hvt (by rw [h, map_zero])
        refine ⟨ι.symm (ι o + v), fun h => hv0 ?_, ?_⟩
        · have := congrArg ι h
          simpa using this
        · rw [condS_sl]
          refine Or.inr ⟨htp', fun i hi => (hZ _ _).2 ?_, ?_⟩
          · rw [Equiv.apply_symm_apply, add_sub_cancel_left]
            by_cases hi0 : i = 0
            · subst hi0; simp [sseq_zero]
            · exact hv i (by omega) hi
          · rw [Bool.eq_false_iff, Ne, hZ, Equiv.apply_symm_apply, add_sub_cancel_left]
            exact hvt
    obtain ⟨hne, hcond⟩ := pickS_spec Zr o (sl Zr o t) hex
    have hsucc : sseq Zr o (t + 1) = pickS Zr o (sl Zr o t) := sseq_succ Zr o t
    have hZw : ∀ i, Zr (sseq Zr o i) (sseq Zr o (t + 1)) = true ↔ B (w i) (w (t + 1)) = 0 :=
      fun i => hZ _ _
    have hcz := (condS_sl Zr o t _).1 hcond
    rw [← hsucc] at hcz
    refine ⟨fun i hi hit => ?_, fun i j hi hij hjt hnp => ?_, fun i hi ho hit => ?_⟩
    · by_cases hit' : i ≤ t
      · exact hP.1 i hi hit'
      · have : i = t + 1 := by omega
        subst this
        intro h0
        apply hne
        rw [← hsucc] at *
        have := sub_eq_zero.1 h0
        exact ι.injective this
    · by_cases hjt' : j ≤ t
      · exact hP.2.1 i j hi hij hjt' hnp
      · have hj : j = t + 1 := by omega
        subst hj
        rcases hcz with ⟨-, h⟩ | ⟨htp, h1, h2⟩
        · exact (hZw i).1 (h i (by omega))
        · by_cases hit : i < t
          · exact (hZw i).1 (h1 i hit)
          · exfalso
            apply hnp
            exact ⟨by omega, by omega⟩
    · by_cases hit' : i + 1 ≤ t
      · exact hP.2.2 i hi ho hit'
      · have hi' : i = t := by omega
        subst hi'
        rcases hcz with ⟨h, -⟩ | ⟨-, -, h2⟩
        · omega
        · intro h0
          have := (hZw i).2 h0
          rw [h2] at this
          exact absurd this (by simp)

/-- The first `dim V` points of the sequence give a basis. -/
theorem sseq_li (hB : B.IsAlt) (hBn : B.Nondegenerate) (ι : Fin n ≃ V)
    (hZ : ∀ x y, Zr x y = true ↔ B (ι x - ι o) (ι y - ι o) = 0) :
    LinearIndependent K (fun i : Fin (Module.finrank K V) => ι (sseq Zr o (i.1 + 1)) - ι o) :=
  li_of_partial hB (sseq_partial Zr o hB hBn ι hZ _ le_rfl)
end Model
end GaloisGroups.E2E.Geometry
