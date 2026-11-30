import GaloisGroups.E2E.Geometry.Y2Comp4

/-!
# Family (Y), q = 2: the coordinate package (step 5)

`CoordPack2 cp o ι`: a linear bijection `M` with `coordsY2 cp o m x = M (ι x - ι o)`.
`exists_coordPack2`: it exists when `cp` is the completion relation of `ι`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n m : ℕ} (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n)
  (ι : Fin n ≃ (Fin m → ZMod 2))

/-- The coordinate package over `𝔽₂`. -/
structure CoordPack2 where
  M : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)
  hco : ∀ x, coordsY2 cp o m x = M (ι x - ι o)
  hD : ∀ i : Fin m, M (frameD cp o ι i) = Pi.single i 1

variable {cp o ι}

theorem Y2Inv_all (hcp : ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (cp x y z w = true ↔ ι w = ι x + ι y + ι z))
    (hn : n = 2 ^ m) : ∀ j, j ≤ m → Y2Inv cp o ι j := by
  intro j
  induction j with
  | zero => intro _; exact Y2Inv_zero cp o ι
  | succ j ih => intro hj; exact Y2Inv_succ hcp hn (by omega) (ih (by omega))

theorem exists_coordPack2 (hcp : ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (cp x y z w = true ↔ ι w = ι x + ι y + ι z)) :
    Nonempty (CoordPack2 cp o ι) := by
  have hn : n = 2 ^ m := by
    have := Fintype.card_congr ι
    simpa using this
  have hI := Y2Inv_all (o := o) hcp hn m le_rfl
  let T : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun v => ∑ i, v i • frameD cp o ι i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, smul_smul] }
  have hT : ∀ v, T v = ∑ i, v i • frameD cp o ι i := fun v => rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact hI.2.2 v (fun i hi => absurd i.2 (not_lt.2 hi)) (by rw [← hT]; exact hv)
  have hbij : Function.Bijective T := ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨⟨(LinearEquiv.ofBijective T hbij).symm, fun x => ?_, fun i => ?_⟩⟩
  swap
  · have hTi : T (Pi.single i 1) = frameD cp o ι i := by
      rw [hT, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_apply, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hTi]
    exact (LinearEquiv.ofBijective T hbij).symm_apply_apply _
  obtain ⟨u, hu⟩ := hbij.2 (ι x - ι o)
  have hS : (asgR (m := m) cp o m x).isSome := (hI.2.1 x).2 ⟨u, fun i hi => absurd i.2 (not_lt.2 hi),
    by rw [← hu, hT]⟩
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 hS
  have hsum := (hI.1 x v' hv').2
  have hTv : T v' = ι x - ι o := by rw [hT, ← hsum]
  unfold coordsY2
  rw [hv', Option.getD_some]
  rw [← hTv]
  exact ((LinearEquiv.ofBijective T hbij).symm_apply_apply v').symm

end GaloisGroups.E2E.Geometry