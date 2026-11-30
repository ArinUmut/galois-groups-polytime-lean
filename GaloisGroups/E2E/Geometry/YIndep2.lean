import GaloisGroups.E2E.Geometry.YIndep

/-!
# Affine independence, converse (family (Y), step 2)

`indep_of_li`: if the vectors `ι (bs (i + 1)) - ι (bs 0)`, `i < m`, are linearly independent, then
`indepB Lb bs m = true`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)

section Aff

variable {K : Type} [Field K] [Finite K] {m : ℕ} {ι : Fin n ≃ (Fin m → K)}

theorem mem_spanC_iff (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) (bs : ℕ → Fin n) (j : ℕ) (z : Fin n) :
    z ∈ spanC Lb ((Finset.range (j + 1)).image bs) ↔
      ι z - ι (bs 0) ∈ Submodule.span K (Set.range fun i : Fin j => ι (bs (i.1 + 1)) - ι (bs 0)) := by
  set w : Fin j → (Fin m → K) := fun i => ι (bs (i.1 + 1)) - ι (bs 0) with hw
  set S : Finset (Fin n) := (Finset.range (j + 1)).image bs with hS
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
  rw [← Finset.mem_coe, ← spanC_eq, hι.mem_span,
    spanL_aff h3 (S := ι '' (S : Set (Fin n))) (x := ι (bs 0))
      ⟨bs 0, by exact_mod_cast h0S, rfl⟩]
  simp only [Set.mem_setOf_eq]
  rw [hspan]

theorem indep_of_li (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) (bs : ℕ → Fin n)
    (hli : LinearIndependent K (fun i : Fin m => ι (bs (i.1 + 1)) - ι (bs 0))) :
    indepB Lb bs m = true := by
  rw [indepB_iff]
  intro j hj hz
  rw [mem_spanC_iff Lb h3 hι] at hz
  apply hli.notMem_span_image (s := {i : Fin m | i.1 < j}) (x := ⟨j, hj⟩) (by simp)
  refine Submodule.span_mono ?_ hz
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i.1, by omega⟩, by simp, rfl⟩

end Aff

end GaloisGroups.E2E.Geometry