import Mathlib

/-!
# Partial symplectic sequences (family (Y), model)

`PartialSymp B w t`: the vectors `w 1, …, w t` of a symplectic space are nonzero, pairwise orthogonal
except for the pairs `(w (2a - 1), w (2a))`, and the form is nonzero on these pairs.

* `li_of_partial`: such a family is linearly independent;
* `ext_odd`: if `t` is even and `t + 2 ≤ dim V` there is a nonzero vector orthogonal to all `w i`;
* `ext_even`: if `t` is odd and `t + 1 ≤ dim V` there is a vector orthogonal to `w 1, …, w (t - 1)` and
  not orthogonal to `w t`.
-/

namespace GaloisGroups.E2E.Geometry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A partial symplectic family `w 1, …, w t`. -/
def PartialSymp (B : LinearMap.BilinForm K V) (w : ℕ → V) (t : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ t → w i ≠ 0) ∧
  (∀ i j, 1 ≤ i → i < j → j ≤ t → ¬ (i % 2 = 1 ∧ j = i + 1) → B (w i) (w j) = 0) ∧
  (∀ i, 1 ≤ i → i % 2 = 1 → i + 1 ≤ t → B (w i) (w (i + 1)) ≠ 0)

/-- The partner of an index in the pairing `(1,2), (3,4), …`. -/
def partner (i : ℕ) : ℕ := if i % 2 = 1 then i + 1 else i - 1

variable {B : LinearMap.BilinForm K V} (hB : B.IsAlt)

include hB in
theorem B_swap (x y : V) : B y x = - B x y :=
  (LinearMap.BilinForm.IsAlt.neg_eq hB x y).symm

include hB in
/-- Orthogonality of non-partners. -/
theorem partial_ortho {w : ℕ → V} {t : ℕ} (h : PartialSymp B w t) {i j : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) (hit : i ≤ t) (hjt : j ≤ t) (hij : i ≠ j) (hp : j ≠ partner i) :
    B (w i) (w j) = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine h.2.1 i j hi hlt hjt ?_
    rintro ⟨ho, hj'⟩
    apply hp
    unfold partner
    rw [if_pos ho]; exact hj'
  · have := h.2.1 j i hj hgt hit (by
      rintro ⟨ho, hi'⟩
      apply hp
      unfold partner
      have : ¬ i % 2 = 1 := by omega
      rw [if_neg this]; omega)
    rw [B_swap hB, this, neg_zero]

include hB in
/-- The form is nonzero on partner pairs. -/
theorem partial_pair {w : ℕ → V} {t : ℕ} (h : PartialSymp B w t) {j : ℕ} (hj : 1 ≤ j) (hjt : j ≤ t)
    (hpt : partner j ≤ t) : B (w j) (w (partner j)) ≠ 0 := by
  unfold partner at hpt ⊢
  by_cases hodd : j % 2 = 1
  · rw [if_pos hodd] at hpt ⊢
    exact h.2.2 j hj hodd hpt
  · rw [if_neg hodd] at hpt ⊢
    have h1 : (j - 1) % 2 = 1 := by omega
    have := h.2.2 (j - 1) (by omega) h1 (by omega)
    have e : j - 1 + 1 = j := by omega
    rw [e] at this
    rw [B_swap hB]
    exact neg_ne_zero.2 this

include hB in
theorem li_of_partial {w : ℕ → V} {t : ℕ} (h : PartialSymp B w t) :
    LinearIndependent K (fun i : Fin t => w (i.1 + 1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- the coefficient of an index with a partner in range vanishes
  have hz : ∀ a : Fin t, partner (a.1 + 1) ≤ t → c a = 0 := by
    intro a hap
    set j := partner (a.1 + 1) with hj
    have hjpos : 1 ≤ j := by unfold partner at hj; split_ifs at hj <;> omega
    have hpj : partner j = a.1 + 1 := by
      rw [hj]; unfold partner; split_ifs <;> omega
    have hp := congrArg (B (w j)) hc
    rw [map_zero, map_sum] at hp
    simp only [map_smul, smul_eq_mul] at hp
    rw [Finset.sum_eq_single a] at hp
    · have hne := partial_pair hB h hjpos hap (by rw [hpj]; omega)
      rw [hpj] at hne
      exact (mul_eq_zero.1 hp).resolve_right hne
    · intro l _ hl
      have hl' : l.1 + 1 ≠ a.1 + 1 := fun e => hl (Fin.ext (by omega))
      by_cases hjl : l.1 + 1 = j
      · rw [hjl, hB, mul_zero]
      · rw [partial_ortho hB h hjpos (by omega) hap (by omega) (Ne.symm hjl) (by rw [hpj]; exact hl'),
          mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  -- the remaining index is `t` (odd), whose partner is out of range
  have hz2 : ∀ a : Fin t, c a = 0 := by
    intro a
    by_cases hap : partner (a.1 + 1) ≤ t
    · exact hz a hap
    · -- `a + 1 = t`, `t` odd
      have hodd : (a.1 + 1) % 2 = 1 ∧ a.1 + 1 = t := by
        unfold partner at hap
        by_cases ho : (a.1 + 1) % 2 = 1
        · rw [if_pos ho] at hap; exact ⟨ho, by omega⟩
        · rw [if_neg ho] at hap; omega
      have hrest : ∑ l, c l • w (l.1 + 1) = c a • w (a.1 + 1) := by
        rw [Finset.sum_eq_single a]
        · intro l _ hl
          have : partner (l.1 + 1) ≤ t := by
            unfold partner
            split_ifs with ho <;> omega
          rw [hz l this, zero_smul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hrest] at hc
      exact (smul_eq_zero.1 hc).resolve_right (h.1 _ (by omega) (by omega))
  exact hz2

theorem partial_mono {w : ℕ → V} {t s : ℕ} (h : PartialSymp B w t) (hs : s ≤ t) :
    PartialSymp B w s :=
  ⟨fun i hi his => h.1 i hi (by omega), fun i j hi hij hjs hnp => h.2.1 i j hi hij (by omega) hnp,
    fun i hi ho his => h.2.2 i hi ho (by omega)⟩

section FD

variable [FiniteDimensional K V] (hBn : B.Nondegenerate)

include hB hBn in
/-- A nonzero vector orthogonal to a partial symplectic family of even length `t ≤ dim V - 2`. -/
theorem ext_odd {w : ℕ → V} {t : ℕ} (h : PartialSymp B w t) (ht : t + 1 ≤ Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, 1 ≤ i → i ≤ t → B (w i) v = 0 := by
  set U : Submodule K V := Submodule.span K (Set.range fun i : Fin t => w (i.1 + 1)) with hU
  have hUr : Module.finrank K U = t := by
    rw [hU, finrank_span_eq_card (li_of_partial hB h)]; simp
  have hW : Module.finrank K (B.orthogonal U) = Module.finrank K V - t := by
    rw [LinearMap.BilinForm.finrank_orthogonal hBn, hUr]
  have hne : B.orthogonal U ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hW
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨v, hv0, fun i hi hit => ?_⟩
  have hmem : w i ∈ U := Submodule.subset_span ⟨⟨i - 1, by omega⟩, by simp; congr 1; omega⟩
  exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hv) (w i) hmem

include hB hBn in
/-- A vector orthogonal to `w 1, …, w (t - 1)` and not to `w t` (`t` odd). -/
theorem ext_even {w : ℕ → V} {t : ℕ} (h : PartialSymp B w t) (hodd : t % 2 = 1)
    (ht : t + 1 ≤ Module.finrank K V) :
    ∃ v : V, (∀ i, 1 ≤ i → i < t → B (w i) v = 0) ∧ B (w t) v ≠ 0 := by
  have ht1 : 1 ≤ t := by omega
  have hp1 := partial_mono h (show t - 1 ≤ t by omega)
  set U : Submodule K V :=
    Submodule.span K (Set.range fun i : Fin (t - 1) => w (i.1 + 1)) with hU
  have hUr : Module.finrank K U = t - 1 := by
    rw [hU, finrank_span_eq_card (li_of_partial hB hp1)]; simp
  by_contra hcon
  push Not at hcon
  have hW : ∀ v ∈ B.orthogonal U, B (w t) v = 0 := by
    intro v hv
    refine hcon v fun i hi hit => ?_
    have hmem : w i ∈ U := Submodule.subset_span ⟨⟨i - 1, by omega⟩, by simp; congr 1; omega⟩
    exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hv) (w i) hmem
  have hwt : w t ∈ B.orthogonal (B.orthogonal U) := by
    refine LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => ?_
    rw [B_swap hB, hW n hn, neg_zero]
  rw [LinearMap.BilinForm.orthogonal_orthogonal hBn hB.isRefl] at hwt
  have hli := li_of_partial hB h
  set tt : Fin t := ⟨t - 1, by omega⟩ with htt
  have hle : U ≤ Submodule.span K ((fun i : Fin t => w (i.1 + 1)) '' {j | j ≠ tt}) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i.1, by omega⟩, by simp [htt]; omega, rfl⟩
  have hnot := hli.notMem_span_image (s := {j | j ≠ tt}) (x := tt) (by simp)
  apply hnot
  have e : w (tt.1 + 1) = w t := by simp [htt]; congr 1; omega
  rw [e]
  exact hle hwt
theorem partial_step {w : ℕ → V} {t : ℕ} (h : PartialSymp B w t) {v : V}
    (hv : (t % 2 = 0 ∧ v ≠ 0 ∧ ∀ i, 1 ≤ i → i ≤ t → B (w i) v = 0) ∨
      (t % 2 = 1 ∧ (∀ i, 1 ≤ i → i < t → B (w i) v = 0) ∧ B (w t) v ≠ 0)) :
    PartialSymp B (Function.update w (t + 1) v) (t + 1) := by
  have hne : ∀ i, i ≤ t → Function.update w (t + 1) v i = w i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  refine ⟨fun i hi hit => ?_, fun i j hi hij hjt hnp => ?_, fun i hi ho hit => ?_⟩
  · by_cases hit' : i ≤ t
    · rw [hne i hit']; exact h.1 i hi hit'
    · have : i = t + 1 := by omega
      subst this
      rw [Function.update_self]
      rcases hv with ⟨-, h0, -⟩ | ⟨-, -, h2⟩
      · exact h0
      · exact fun h0 => h2 (by rw [h0, map_zero])
  · by_cases hjt' : j ≤ t
    · rw [hne i (by omega), hne j hjt']; exact h.2.1 i j hi hij hjt' hnp
    · have hj : j = t + 1 := by omega
      subst hj
      rw [hne i (by omega), Function.update_self]
      rcases hv with ⟨-, -, h0⟩ | ⟨ht, h1, -⟩
      · exact h0 i hi (by omega)
      · exact h1 i hi (by
          by_contra hcon
          exact hnp ⟨by omega, by omega⟩)
  · by_cases hit' : i + 1 ≤ t
    · rw [hne i (by omega), hne (i + 1) hit']; exact h.2.2 i hi ho hit'
    · have hi' : i = t := by omega
      subst hi'
      rw [hne i le_rfl, Function.update_self]
      rcases hv with ⟨h0, -⟩ | ⟨-, -, h2⟩
      · omega
      · exact h2

section FD2

variable [FiniteDimensional K V] (hBn : B.Nondegenerate)

include hB hBn in
theorem exists_partial : ∀ t, t ≤ Module.finrank K V → ∃ w : ℕ → V, PartialSymp B w t := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨fun _ => 0, fun i hi hit => by omega, fun i j hi hij hjt _ => by omega,
      fun i hi ho hit => by omega⟩
  | succ t ih =>
    intro ht
    obtain ⟨w, hw⟩ := ih (by omega)
    by_cases htp : t % 2 = 0
    · obtain ⟨v, hv0, hv⟩ := ext_odd hB hBn hw (by omega)
      exact ⟨_, partial_step hw (Or.inl ⟨htp, hv0, hv⟩)⟩
    · obtain ⟨v, hv, hvt⟩ := ext_even hB hBn hw (by omega) (by omega)
      exact ⟨_, partial_step hw (Or.inr ⟨by omega, hv, hvt⟩)⟩

include hB hBn in
/-- A nondegenerate alternating form lives on a space of even dimension. -/
theorem even_finrank : Module.finrank K V % 2 = 0 := by
  by_contra hodd
  set d := Module.finrank K V with hd
  obtain ⟨w, hw⟩ := exists_partial hB hBn d le_rfl
  have hli := li_of_partial hB hw
  have hd1 : 1 ≤ d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hspan : Submodule.span K (Set.range fun i : Fin d => w (i.1 + 1)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [hd])
  have hwd : w d ≠ 0 := hw.1 d hd1 le_rfl
  apply hwd
  apply hBn.1
  intro y
  have hy : y ∈ Submodule.span K (Set.range fun i : Fin d => w (i.1 + 1)) := by rw [hspan]; trivial
  refine Submodule.span_induction (p := fun y _ => B (w d) y = 0) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    show B (w d) (w (i.1 + 1)) = 0
    by_cases hid : i.1 + 1 = d
    · rw [hid]; exact hB _
    · exact partial_ortho hB hw hd1 (by omega) le_rfl (by omega) (by omega)
        (by unfold partner; rw [if_pos (by omega)]; omega)
  · exact map_zero _
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro a x _ hx
    rw [map_smul, hx, smul_zero]

end FD2
end FD

end GaloisGroups.E2E.Geometry