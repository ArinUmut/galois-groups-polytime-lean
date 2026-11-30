import GaloisGroups.E2E.Geometry.Y2Gens
import GaloisGroups.E2E.Geometry.YSound1
import GaloisGroups.E2E.Geometry.YSound2
import GaloisGroups.E2E.Geometry.OrthInv

/-!
# Family (Y), q = 2: soundness of the computed generators (step 3)

Setting: `G` with `ASp B ≤ ι G ι⁻¹ ≤ AΓSp B` over `𝔽₂ = ZMod 2`, `cp = complB outT3 outT4`.
`comp2_sound`: any block head `T₀` with `check2 = true` gives `genGroup (gens2) = tr ι⁻¹ (ASp B)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n m : ℕ} [NeZero n] {cp : Fin n → Fin n → Fin n → Fin n → Bool} {o : Fin n}
  {ι : Fin n ≃ (Fin m → ZMod 2)}

theorem cc_eq (P : CoordPack2 cp o ι) (x : Fin n) : cc cp o m x = P.M (ι x - ι o) := P.hco x

theorem form2_cc (P : CoordPack2 cp o ι) (B : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2))
    (x y : Fin n) :
    formComp B P.M (cc cp o m x) (cc cp o m y) = B (ι x - ι o) (ι y - ι o) := by
  rw [cc_eq P, cc_eq P]
  simp

/-- The affine map `v ↦ M (v - ι o)`. -/
noncomputable def alpha2 (P : CoordPack2 cp o ι) : Perm (Fin m → ZMod 2) :=
  Equiv.addRight (- P.M (ι o)) * linearToPerm (ZMod 2) _ P.M

theorem kvE2_eq (P : CoordPack2 cp o ι) : kvE2 P = ι.trans (alpha2 P) := by
  ext x : 1
  show cc cp o m x = _
  rw [cc_eq P]
  simp only [Equiv.trans_apply, alpha2]
  show P.M (ι x - ι o) = P.M (ι x) + - P.M (ι o)
  rw [map_sub]; abel

theorem tr2_ASp (P : CoordPack2 cp o ι) (B : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2)) :
    tr (kvE2 P).symm (ASp (ZMod 2) (formComp B P.M)) = tr ι.symm (ASp (ZMod 2) B) := by
  have hASp : tr (alpha2 P) (ASp (ZMod 2) B) = ASp (ZMod 2) (formComp B P.M) := by
    unfold ASp alpha2
    rw [tr_affine_conj]
    simp only [tr_lin_Sp B P.M]
  have htr : ∀ H : Subgroup (Perm (Fin n)), tr (kvE2 P) H = tr (alpha2 P) (tr ι H) := by
    intro H; rw [kvE2_eq, tr_trans]
  rw [tr_eq_iff, Equiv.symm_symm, htr, tr_tr_symm, hASp]

theorem ASp_le_tr2 (P : CoordPack2 cp o ι) (B : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2))
    {G : Subgroup (Perm (Fin n))} (hS : ASp (ZMod 2) B ≤ tr ι G) :
    ASp (ZMod 2) (formComp B P.M) ≤ tr (kvE2 P) G := by
  have h := tr2_ASp P B
  rw [tr_eq_iff, Equiv.symm_symm] at h
  rw [h]
  exact tr_mono (tr_le_iff.2 (by rw [Equiv.symm_symm]; exact hS))

theorem cc_origin (P : CoordPack2 cp o ι) : cc cp o m o = 0 := by
  rw [cc_eq P]; simp

end GaloisGroups.E2E.Geometry
