import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.ModelAssembly
import GaloisGroups.E2E.OuterSubs.Coord
import GaloisGroups.E2E.OuterSubs.RecognitionFamily
import GaloisGroups.E2E.OuterSubs.OrderBounds
import GaloisGroups.E2E.OuterSubs.QDim

/-!
# `ModelOK` from the family data (family (P))

The assembly for family (P). The decomposition hypothesis `ModelDecomp` is the list-level form of
the cyclic-by-cyclic decomposition of `A = ⟨gA⟩` over `S = ⟨gS⟩`: `z₁` and `z₀` are in the
polynomial candidate set and pass the normality/generation checks. The coordinatization hypothesis
`hco` is the output clause of `coordMain`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {n : ℕ}

/-- The list-level decomposition searched by `findModel`: two candidates passing the checks. -/
def ModelDecomp (gS gA : List (Perm (Fin n))) : Prop :=
  ∃ z1 z0 : Perm (Fin n), z1 ∈ modelCandidates gA ∧ z0 ∈ modelCandidates gA ∧
    normCheck gS gA z1 = true ∧ genCheck gS gA z1 z0 = true

/-- `findModel` succeeds from a `ModelDecomp`. -/
theorem findModel_exists_of_decomp {gS gA : List (Perm (Fin n))}
    (h : ModelDecomp gS gA) : ∃ M, findModel gS gA = some M := by
  obtain ⟨z1, z0, hz1, hz0, hn, hg⟩ := h
  exact findModel_exists hz1 hz0 hn hg (modOrderP_pos (gS ++ [z1]) z0)

/-- The trivial decomposition when `S = A = G`: both witnesses are the identity. -/
theorem modelDecomp_one {G : Subgroup (Perm (Fin n))} {gS gA : List (Perm (Fin n))}
    (hS : genGroup gS = G) (hA : genGroup gA = G) : ModelDecomp gS gA := by
  have hA1 : genGroup (gS ++ [1]) = G := by
    rw [show genGroup (gS ++ [(1 : Perm (Fin n))]) =
        Subgroup.closure (((Subgroup.closure {g | g ∈ gS}) : Set (Perm (Fin n))) ∪ {1}) from
      closure_append_singleton gS 1]
    rw [show Subgroup.closure {g | g ∈ gS} = G from hS]
    simp
  refine ⟨1, 1, one_mem_modelCandidates gA, one_mem_modelCandidates gA, ?_, ?_⟩
  · unfold normCheck
    rw [List.all_eq_true]
    intro a ha
    rw [List.all_eq_true]
    intro g hg
    rw [memGenP_iff]
    have hAcl : a ∈ genGroup (gS ++ [1]) := by
      rw [hA1, ← hA]
      exact Subgroup.subset_closure ha
    have hgcl : g ∈ genGroup (gS ++ [1]) := by
      rw [hA1]
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · rw [← hS]
        exact Subgroup.subset_closure hg
      · have hg1 : g = 1 := by simpa using hg
        subst hg1
        exact G.one_mem
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hAcl hgcl) (Subgroup.inv_mem _ hAcl)
  · unfold genCheck
    rw [List.all_eq_true]
    intro a ha
    rw [memGenP_iff]
    have haS : a ∈ genGroup gS := by
      rw [hS, ← hA]
      exact Subgroup.subset_closure ha
    exact Subgroup.closure_mono (by
      intro x hx
      exact List.mem_append_left _ hx) haS

end GaloisGroups.E2E.OuterSubs
