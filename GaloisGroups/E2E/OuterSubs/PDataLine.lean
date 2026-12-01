import GaloisGroups.E2E.Geometry.CompP2
import GaloisGroups.E2E.Geometry.RecognizeP

/-!
# The `PData` coordinate map is a line isomorphism

`PData` is the output of `exists_pdata`: the computed coordinates `cvec` and table map `σ` give a
bijection `ι` to the projective model. We show that `ι` preserves the line relation: it equals
`coordMap`, and `coordMap_eq` writes `coordMap` as `pmap ρ ∘ ψ'`, a composition of line
isomorphisms.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

variable {n k : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {F : FrameC n k}
  {K : Type} [Field K] [Finite K] [Fintype K]

/-- `PData` makes `σ` a table isomorphism. -/
theorem pdata_isTableIso {σ : Fin n → K} {ι : Fin n ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData Lb F σ ι) : IsTableIso (LR Lb) F.e F.u σ where
  bij := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact Set.mem_univ _
    · intro x hx y hy h
      exact D.inj x y hx hy h
    · intro c _
      obtain ⟨s, hs, hsc⟩ := D.surj c
      exact ⟨s, hs, hsc⟩
  add := by
    intro a b ha hb
    rw [← vsAddC_eq]
    exact D.add a b ha hb
  mul := by
    intro a b ha hb
    rw [← vsMulC_eq]
    exact D.mul a b ha hb

/-- `PData.ι` equals the computed `coordMap`. -/
theorem pdata_ι_eq_coordMap {σ : Fin n → K} {ι : Fin n ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData Lb F σ ι) :
    ι = coordMap (LR Lb) F.e F.u F.yf σ := by
  funext x
  obtain ⟨hc, hx⟩ := D.coord x
  rw [hx]
  unfold coordMap
  have hvec : (fun i => σ (coordWith (LR Lb) F.e F.u F.yf x i)) = sv σ (cvec Lb F x) := by
    funext i
    rw [← coordWithC_eq]
    rfl
  rw [dif_pos (by rw [hvec]; exact hc)]
  simp only [hvec]

/-- **The `PData` coordinate map preserves the lines.** -/
theorem pdata_isLineIso {σ : Fin n → K} {ι : Fin n ≃ ℙ K (Fin (k + 3) → K)}
    {ψ : Fin n ≃ ℙ K (Fin (k + 3) → K)} (hψ : IsLineIso (LR Lb) OnLine ψ)
    (D : PData Lb F σ ι) (hfr : IsFrame (LR Lb) F.e F.u)
    (hyf : ThirdPts (LR Lb) F.e F.yf) :
    IsLineIso (LR Lb) OnLine ι := by
  obtain ⟨ρ, g, hcoord⟩ := coordMap_eq (L := LR Lb) ψ hψ hfr hyf (pdata_isTableIso D)
  let e : Fin n ≃ ℙ K (Fin (k + 3) → K) :=
    (ψ.trans (projPerm g).symm).trans (pmap ρ (k + 3))
  have he : IsLineIso (LR Lb) OnLine e :=
    (hψ.trans (isLineIso_projPerm g).symm).trans (isLineIso_pmap ρ (k + 3))
  have hcm : ∀ x y z, x ≠ y →
      (LR Lb x y z ↔ OnLine (coordMap (LR Lb) F.e F.u F.yf σ x)
        (coordMap (LR Lb) F.e F.u F.yf σ y) (coordMap (LR Lb) F.e F.u F.yf σ z)) := by
    intro x y z hxy
    rw [hcoord x, hcoord y, hcoord z]
    exact he x y z hxy
  have hι_eq : ι = coordMap (LR Lb) F.e F.u F.yf σ := pdata_ι_eq_coordMap D
  intro x y z hxy
  rw [hι_eq]
  exact hcm x y z hxy

/-- **`PData` with the line isomorphism and the subgroup identifications**, from a line
isomorphism to the model. -/
theorem exists_pdata_line {ψ : Fin n ≃ ℙ K (Fin (k + 3) → K)}
    (hψ : IsLineIso (LR Lb) OnLine ψ) (hfr : IsFrame (LR Lb) F.e F.u)
    (hyf : ThirdPts (LR Lb) F.e F.yf) :
    ∃ (σ : Fin n → K) (ι : Fin n ≃ ℙ K (Fin (k + 3) → K)),
      PData Lb F σ ι ∧ IsLineIso (LR Lb) OnLine ι ∧
        tr ι.symm (PSL K (Fin (k + 3) → K)) = tr ψ.symm (PSL K (Fin (k + 3) → K)) ∧
        tr ι.symm (PGammaL K (Fin (k + 3) → K)) =
          tr ψ.symm (PGammaL K (Fin (k + 3) → K)) := by
  obtain ⟨σ, ι, hD, h1, h2⟩ := exists_pdata ψ hψ hfr hyf
  exact ⟨σ, ι, hD, pdata_isLineIso hψ hD hfr hyf, h1, h2⟩

end GaloisGroups.E2E.OuterSubs
