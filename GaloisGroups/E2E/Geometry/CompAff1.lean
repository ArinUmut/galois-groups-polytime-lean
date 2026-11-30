import GaloisGroups.E2E.Geometry.CompFrame
import GaloisGroups.E2E.Geometry.AffineSpan

/-!
# Frames from linearly independent points; affine greedy independence (affine step 4)

* `isFrame_of_li`, `thirdPts_of_li`: in `PG(d - 1, K)`, for any `e` whose representatives are linearly
  independent, `(e, frameU e)` is a frame and `yfC e` are admissible third points
  (`isFrame_greedy`, `thirdPts_yfC` of `CompFrame` are the case `e = frameE`).
* `gseq_aff_indep`: in the affine space `K^m` (`|K| ≥ 3`, `IsLineIso (LR Lb) AffOnLine ι`) the greedy
  sequence `gseq Lb 0, …, gseq Lb m` is affinely independent: the vectors `ι (gseq i) - ι (gseq 0)`,
  `1 ≤ i ≤ m`, are linearly independent.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) {k : ℕ}

section Proj

variable {K : Type} [Field K] [Finite K] {ψ : Fin n ≃ ℙ K (Fin (k + 3) → K)}

theorem isFrame_of_li (hψ : IsLineIso (LR Lb) OnLine ψ) (e : Fin (k + 3) → Fin n)
    (hli : LinearIndependent K (fun i => (ψ (e i)).rep)) :
    IsFrame (LR Lb) e (frameU Lb e) where
  indep i := by
    intro hi
    have h1 := (mem_span_rep_iff Lb hψ _ _).1 hi
    rw [Set.image_image] at h1
    exact hli.notMem_span_image (s := {j | j ≠ i}) (x := i) (by simp) (by simpa using h1)
  unit0 := by simp [frameU]
  unit j hj := by
    have hinj : Function.Injective e := fun a b h => by
      have h' : (ψ (e a)).rep = (ψ (e b)).rep := by rw [h]
      exact hli.injective h'
    have hne : e (i0 k) ≠ e j := fun h => hj (hinj h).symm
    have := thirdOf_spec Lb (thirdOf_exists Lb hψ hne)
    simpa [frameU, hj] using this

theorem thirdPts_of_li (hψ : IsLineIso (LR Lb) OnLine ψ) (e : Fin (k + 3) → Fin n)
    (hli : LinearIndependent K (fun i => (ψ (e i)).rep)) :
    ThirdPts (LR Lb) e (yfC Lb e) := by
  intro x hx
  have hfr := isFrame_of_li Lb hψ e hli
  have hne : e (i0 k) ≠ x := fun h => hfr.indep (i0 k) (h ▸ hx)
  exact thirdOf_spec Lb (thirdOf_exists Lb hψ hne)

end Proj

section Aff

variable {K : Type} [Field K] [Finite K] {m : ℕ} {ι : Fin n ≃ (Fin m → K)}

/-- **The greedy sequence is affinely independent** (`|K| ≥ 3`). -/
theorem gseq_aff_indep (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) :
    ∀ j ≤ m, LinearIndependent K
      (fun i : Fin j => ι (gseq Lb (i.1 + 1)) - ι (gseq Lb 0)) := by
  intro j
  induction j with
  | zero => intro _; exact linearIndependent_empty_type
  | succ j ih =>
    intro hj
    have hli := ih (by omega)
    set w : Fin j → (Fin m → K) := fun i => ι (gseq Lb (i.1 + 1)) - ι (gseq Lb 0) with hw
    set S : Finset (Fin n) := (Finset.range (j + 1)).image (gseq Lb) with hS
    have h0S : gseq Lb 0 ∈ S := Finset.mem_image.2 ⟨0, by simp, rfl⟩
    have hspan : Submodule.span K ((· - ι (gseq Lb 0)) '' (ι '' (S : Set (Fin n)))) =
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
        exact Submodule.subset_span ⟨_, ⟨gseq Lb (i.1 + 1), by simp [hS]; exact ⟨i.1 + 1, by omega, rfl⟩, rfl⟩, rfl⟩
    have hmemC : ∀ z, z ∈ spanC Lb S ↔ ι z - ι (gseq Lb 0) ∈ Submodule.span K (Set.range w) := by
      intro z
      rw [← Finset.mem_coe, ← spanC_eq, hι.mem_span,
        spanL_aff h3 (S := ι '' (S : Set (Fin n))) (x := ι (gseq Lb 0))
          ⟨gseq Lb 0, by exact_mod_cast h0S, rfl⟩]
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
      refine ⟨ι.symm (ι (gseq Lb 0) + v), fun hz => hv ?_⟩
      rw [hmemC, Equiv.apply_symm_apply, add_sub_cancel_left] at hz
      exact hz
    have hz := firstOut_spec Lb S hex
    rw [← gseq_def Lb (j + 1), hmemC] at hz
    have hfun : (fun i : Fin (j + 1) => ι (gseq Lb (i.1 + 1)) - ι (gseq Lb 0)) =
        Fin.snoc (α := fun _ => Fin m → K) w (ι (gseq Lb (j + 1)) - ι (gseq Lb 0)) := by
      funext i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, hw]
    rw [hfun, linearIndependent_finSnoc]
    exact ⟨hli, hz⟩
end Aff

end GaloisGroups.E2E.Geometry
