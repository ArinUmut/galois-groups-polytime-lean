import GaloisGroups.E2E.OuterSubs.CoordComp

/-!
# Correctness of the composed coordinatization (projective case)

If `φ` maps the residue base line to the complex one and intertwines the two table
isomorphisms (`σc ∘ φ = σr` on the base line), then the composed point permutation
`coordComp Lc Lr Fc Fr φ` is exactly `ιc⁻¹ ∘ ιr`: it carries the residue coordinates to the
complex ones. This is the projective half of the composition step.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **The composed coordinatization is `ιc⁻¹ ∘ ιr`** in the projective case. -/
theorem coordComp_proj_eq {n k : ℕ} [NeZero n]
    {Lc Lr : Fin n → Fin n → Fin n → Bool} {Fc Fr : FrameC n k}
    {K : Type} [Field K] {σc σr : Fin n → K}
    {ιc ιr : Fin n ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr)
    {φ : Fin n → Fin n}
    (hφ : ∀ x, x ∈ baseList Lr Fr → σc (φ x) = σr x)
    (hφbase : ∀ x, x ∈ baseList Lr Fr → φ x ∈ baseList Lc Fc)
    (x : Fin n) :
    ιc (coordComp Lc Lr Fc Fr φ x) = ιr x := by
  classical
  have hkey : ∀ y : Fin n,
      ιc (labelOf Lc Fc (fun i => φ (cvec Lr Fr y i))) = ιr y := by
    intro y
    have hbaseR : ∀ i, cvec Lr Fr y i ∈ baseList Lr Fr :=
      fun i => (mem_baseList Lr Fr).2 (Dr.base y i)
    set w : Fin (k + 3) → Fin n := fun i => φ (cvec Lr Fr y i) with hw
    have hOnC : ∀ i, OnBase (LR Lc) (Fc.e) (w i) :=
      fun i => (mem_baseList Lc Fc).1 (hφbase _ (hbaseR i))
    have hEq : sv σc w = sv σr (cvec Lr Fr y) := by
      funext i
      exact hφ _ (hbaseR i)
    obtain ⟨hcR, hcoordR⟩ := Dr.coord y
    have hneC : sv σc w ≠ 0 := by rw [hEq]; exact hcR
    rw [labelOf_spec Dc hOnC hneC]
    simp only [hEq]
    exact hcoordR.symm
  have hinj : Function.Injective
      fun y => labelOf Lc Fc (fun i => φ (cvec Lr Fr y i)) := by
    intro y z hyz
    have h := congrArg ιc hyz
    exact ιr.injective (by rw [← hkey y, h, hkey z])
  unfold coordComp
  rw [permOfFun_apply hinj]
  exact hkey x

end GaloisGroups.E2E.OuterSubs
