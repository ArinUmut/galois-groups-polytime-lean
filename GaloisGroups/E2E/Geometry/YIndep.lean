import GaloisGroups.E2E.Geometry.CompAff1

/-!
# Affine independence of a sequence checked through `spanC` (family (Y), step 1)

`seq_aff_indep`: in `AG(m, K)` (`|K| ≥ 3`), if `bs (j + 1) ∉ spanC Lb {bs 0, …, bs j}` for `j < m`, then
the vectors `ι (bs (i + 1)) - ι (bs 0)`, `i < m`, are linearly independent.
`indepB`: the Boolean test of the hypothesis.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) {k : ℕ}

/-- The independence test: `bs (j + 1) ∉ spanC {bs 0, …, bs j}` for `j < m`.
Uncharged local work: `m` closure computations. -/
def indepB (bs : ℕ → Fin n) (m : ℕ) : Bool :=
  (List.range m).all fun j => !decide (bs (j + 1) ∈ spanC Lb ((Finset.range (j + 1)).image bs))

theorem indepB_iff (bs : ℕ → Fin n) (m : ℕ) :
    indepB Lb bs m = true ↔ ∀ j, j < m → bs (j + 1) ∉ spanC Lb ((Finset.range (j + 1)).image bs) := by
  simp [indepB]

section Aff

variable {K : Type} [Field K] [Finite K] {m : ℕ} {ι : Fin n ≃ (Fin m → K)}
/-- **The greedy sequence is affinely independent** (`|K| ≥ 3`). -/
theorem seq_aff_indep (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) (bs : ℕ → Fin n)
    (hnot : ∀ j, j < m → bs (j + 1) ∉ spanC Lb ((Finset.range (j + 1)).image bs)) :
    ∀ j ≤ m, LinearIndependent K
      (fun i : Fin j => ι (bs (i.1 + 1)) - ι (bs 0)) := by
  intro j
  induction j with
  | zero => intro _; exact linearIndependent_empty_type
  | succ j ih =>
    intro hj
    have hli := ih (by omega)
    set w : Fin j → (Fin m → K) := fun i => ι (bs (i.1 + 1)) - ι (bs 0) with hw
    set S : Finset (Fin n) := (Finset.range (j + 1)).image (bs) with hS
    have h0S : bs 0 ∈ S := Finset.mem_image.2 ⟨0, by simp, rfl⟩
    have hspan : Submodule.span K ((· - ι (bs 0)) '' (ι '' (S : Set (Fin n)))) =
        Submodule.span K (Set.range w) := by
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        obtain ⟨i, hi, rfl⟩ := by simpa [hS] using hs
        rcases i with _ | i
        · simp
        · exact Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨bs (i.1 + 1), by simp [hS]; exact ⟨i.1 + 1, by omega, rfl⟩, rfl⟩, rfl⟩
    have hmemC : ∀ z, z ∈ spanC Lb S ↔ ι z - ι (bs 0) ∈ Submodule.span K (Set.range w) := by
      intro z
      rw [← Finset.mem_coe, ← spanC_eq, hι.mem_span,
        spanL_aff h3 (S := ι '' (S : Set (Fin n))) (x := ι (bs 0))
          ⟨bs 0, by exact_mod_cast h0S, rfl⟩]
      simp only [Set.mem_setOf_eq]
      rw [hspan]
    have hex : ∃ z, z ∉ spanC Lb S := by
      have hfin : Module.finrank K (Submodule.span K (Set.range w)) = j := by
        rw [finrank_span_eq_card hli]; simp
      have hne : Submodule.span K (Set.range w) ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top, Module.finrank_fin_fun] at hfin
        omega
      obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span K (Set.range w) := by
        by_contra hcon
        push Not at hcon
        exact hne (eq_top_iff.2 fun v _ => hcon v)
      refine ⟨ι.symm (ι (bs 0) + v), fun hz => hv ?_⟩
      rw [hmemC, Equiv.apply_symm_apply, add_sub_cancel_left] at hz
      exact hz
    have hz := hnot j (by omega)
    rw [← hS, hmemC] at hz
    have hfun : (fun i : Fin (j + 1) => ι (bs (i.1 + 1)) - ι (bs 0)) =
        Fin.snoc (α := fun _ => Fin m → K) w (ι (bs (j + 1)) - ι (bs 0)) := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, hw]
    rw [hfun, linearIndependent_finSnoc]
    exact ⟨hli, hz⟩
end Aff

end GaloisGroups.E2E.Geometry
