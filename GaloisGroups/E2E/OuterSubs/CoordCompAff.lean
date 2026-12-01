import GaloisGroups.E2E.Geometry.CompAff5
import GaloisGroups.E2E.OuterSubs.CoordCompSpec

/-!
# Correctness of the composed affine coordinatization

The affine counterpart of `coordComp_proj_eq`: if `φ` maps the residue base line to the complex
one and intertwines the two table isomorphisms on the base line, then the composed point
permutation sends a residue point to the complex point with the same affine coordinates
(`κc (coordCompAff ... x) = κr x`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-- **The composed affine point permutation.** -/
def coordCompAff {n k : ℕ} [NeZero n] (Lc Lr : Fin n → Fin n → Fin n → Bool)
    (bsc bsr : ℕ → Fin n)
    (φ : Fin (hatN Lr (affO bsr)) → Fin (hatN Lc (affO bsc))) : Perm (Fin n) :=
  permOfFun fun x => labelOfA Lc bsc (fun j => φ (acoord (k := k) Lr bsr x j))

/-- **The composed affine coordinatization is `κc⁻¹ ∘ κr`.** -/
theorem coordCompAff_eq {n k : ℕ} [NeZero n]
    {Lc Lr : Fin n → Fin n → Fin n → Bool} {bsc bsr : ℕ → Fin n}
    {K : Type} [Field K] [Finite K]
    {σc : Fin (hatN Lc (affO bsc)) → K} {σr : Fin (hatN Lr (affO bsr)) → K}
    {ιc : Fin (hatN Lc (affO bsc)) ≃ ℙ K (Fin (k + 3) → K)}
    {ιr : Fin (hatN Lr (affO bsr)) ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData (LHatB Lc (affO bsc)) (affFrame Lc bsc k) σc ιc)
    (Dr : PData (LHatB Lr (affO bsr)) (affFrame Lr bsr k) σr ιr)
    (κc : Fin n ≃ (Fin (k + 2) → K)) (hκc : ∀ x, κc x = sva σc (acoord (k := k) Lc bsc x))
    (κr : Fin n ≃ (Fin (k + 2) → K)) (hκr : ∀ x, κr x = sva σr (acoord (k := k) Lr bsr x))
    {φ : Fin (hatN Lr (affO bsr)) → Fin (hatN Lc (affO bsc))}
    (hφ : ∀ y, y ∈ baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k) → σc (φ y) = σr y)
    (hφbase : ∀ y, y ∈ baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k) →
      φ y ∈ baseList (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
    (x : Fin n) :
    κc (coordCompAff (k := k) Lc Lr bsc bsr φ x) = κr x := by
  classical
  have hbaseC : ∀ x j,
      OnBase (LR (LHatB Lc (affO bsc))) (affFrame Lc bsc k).e (acoord (k := k) Lc bsc x j) :=
    fun x j => Dc.base _ _
  have hbaseR : ∀ x j,
      OnBase (LR (LHatB Lr (affO bsr))) (affFrame Lr bsr k).e (acoord (k := k) Lr bsr x j) :=
    fun x j => Dr.base _ _
  have hmemR : ∀ x j, acoord (k := k) Lr bsr x j ∈
      baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k) :=
    fun x j => (mem_baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k)).2 (hbaseR x j)
  have hacinjC : ∀ x y, acoord (k := k) Lc bsc x = acoord (k := k) Lc bsc y → x = y := by
    intro x y h
    apply κc.injective
    rw [hκc, hκc, h]
  have hf : ∀ x, labelOfA Lc bsc (fun j => φ (acoord (k := k) Lr bsr x j)) = κc.symm (κr x) := by
    intro x
    set y₀ := κc.symm (κr x) with hy₀
    have hy : acoord (k := k) Lc bsc y₀ = fun j => φ (acoord (k := k) Lr bsr x j) := by
      funext j
      apply Dc.inj _ _ (hbaseC y₀ j)
        ((mem_baseList (LHatB Lc (affO bsc)) (affFrame Lc bsc k)).1 (hφbase _ (hmemR x j)))
      have h1 : σc (acoord (k := k) Lc bsc y₀ j) = κr x j := by
        change sva σc (acoord (k := k) Lc bsc y₀) j = κr x j
        rw [← congrFun (hκc y₀) j, hy₀, Equiv.apply_symm_apply]
      have h2 : σc (φ (acoord (k := k) Lr bsr x j)) = κr x j := by
        rw [hφ _ (hmemR x j)]
        change sva σr (acoord (k := k) Lr bsr x) j = κr x j
        rw [← congrFun (hκr x) j]
      exact h1.trans h2.symm
    unfold labelOfA
    rcases hfind : (List.finRange n).find?
        (fun y => decide (acoord (k := k) Lc bsc y = fun j => φ (acoord (k := k) Lr bsr x j)))
      with _ | y
    · exfalso
      have := List.find?_eq_none.1 hfind y₀ (List.mem_finRange y₀)
      simp [hy] at this
    · have := List.find?_some hfind
      simp only [decide_eq_true_eq] at this
      show y = y₀
      exact hacinjC _ _ (this.trans hy.symm)
  have hinj : Function.Injective
      fun x => labelOfA Lc bsc (fun j => φ (acoord (k := k) Lr bsr x j)) := by
    intro x y hxy
    simp only [hf] at hxy
    exact κr.injective (κc.symm.injective hxy)
  unfold coordCompAff
  rw [permOfFun_apply hinj]
  simp only [hf, Equiv.apply_symm_apply]

end GaloisGroups.E2E.OuterSubs
