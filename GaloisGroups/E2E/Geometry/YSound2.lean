import GaloisGroups.E2E.Geometry.YGram7
import GaloisGroups.E2E.Geometry.YSound1
import GaloisGroups.E2E.Geometry.OrthInv

/-!
# Family (Y): transport of the groups to the computed coordinates (soundness, step 2)

`kvE P : Fin n ≃ K^m` is `x ↦ σ ∘ acoord x`. For `B''  = Btr P B`:
* `tr (kvE P).symm (ASp B'') = tr ι.symm (ASp B)` and the same for `AGammaSp`;
* `ASp B'' ≤ tr (kvE P) G` when `ASp B ≤ tr ι G`; `AGammaSp B'' ≥ tr (kvE P) G` when `tr ι G ≤ AGammaSp B`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
  {K : Type} [Field K] [Finite K] {ι : Fin n ≃ (Fin (k + 2) → K)}

/-- The coordinates as an equivalence. -/
noncomputable def kvE (P : CoordPack Lb bs (k := k) ι) : Fin n ≃ (Fin (k + 2) → K) :=
  Equiv.ofBijective (kv P) ⟨kv_inj P, fun q => kv_surj P q⟩

theorem kvE_apply (P : CoordPack Lb bs (k := k) ι) (x : Fin n) : kvE P x = kv P x := rfl

section Transport

variable (P : CoordPack Lb bs (k := k) ι) (B : LinearMap.BilinForm K (Fin (k + 2) → K))

/-- The affine map `v ↦ M (v - ι o)`. -/
noncomputable def alphaP : Perm (Fin (k + 2) → K) :=
  Equiv.addRight (- P.M (ι (affO bs))) * linearToPerm K _ P.M

theorem kvE_eq : kvE P = (ι.trans (alphaP P)).trans (vmap P.ρ (k + 2)) := by
  ext x : 1
  show kv P x = _
  rw [kv_eq]
  simp only [Equiv.trans_apply, alphaP]
  congr 1
  show P.M (ι x - ι (affO bs)) = P.M (ι x) + - P.M (ι (affO bs))
  rw [map_sub]; abel

theorem trY_ASp : tr (kvE P).symm (ASp K (Btr P B)) = tr ι.symm (ASp K B) := by
  have hASp : tr (vmap P.ρ (k + 2)) (tr (alphaP P) (ASp K B)) = ASp K (Btr P B) := by
    unfold ASp alphaP
    rw [tr_affine_conj]
    simp only [tr_lin_Sp B P.M]
    exact tr_vmap_ASp P.ρ (formComp B P.M)
  have htr : ∀ H : Subgroup (Perm (Fin n)), tr (kvE P) H =
      tr (vmap P.ρ (k + 2)) (tr (alphaP P) (tr ι H)) := by
    intro H; rw [kvE_eq, ← tr_trans, ← tr_trans]
  rw [tr_eq_iff, Equiv.symm_symm, htr, tr_tr_symm, hASp]

theorem trY_AGammaSp : tr (kvE P).symm (AGammaSp K (Btr P B)) = tr ι.symm (AGammaSp K B) := by
  have hASp : tr (vmap P.ρ (k + 2)) (tr (alphaP P) (AGammaSp K B)) = AGammaSp K (Btr P B) := by
    unfold AGammaSp alphaP
    rw [tr_affine_conj]
    simp only [tr_lin_GammaSp B P.M]
    exact tr_vmap_AGammaSp P.ρ (formComp B P.M)
  have htr : ∀ H : Subgroup (Perm (Fin n)), tr (kvE P) H =
      tr (vmap P.ρ (k + 2)) (tr (alphaP P) (tr ι H)) := by
    intro H; rw [kvE_eq, ← tr_trans, ← tr_trans]
  rw [tr_eq_iff, Equiv.symm_symm, htr, tr_tr_symm, hASp]

theorem ASp_le_trY {G : Subgroup (Perm (Fin n))} (hS : ASp K B ≤ tr ι G) :
    ASp K (Btr P B) ≤ tr (kvE P) G := by
  have h := trY_ASp P B
  rw [tr_eq_iff, Equiv.symm_symm] at h
  rw [h]
  exact tr_mono (tr_le_iff.2 (by rw [Equiv.symm_symm]; exact hS))

theorem trY_le_AGammaSp {G : Subgroup (Perm (Fin n))} (hA : tr ι G ≤ AGammaSp K B) :
    tr (kvE P) G ≤ AGammaSp K (Btr P B) := by
  have h := trY_AGammaSp P B
  rw [tr_eq_iff, Equiv.symm_symm] at h
  rw [h]
  exact tr_mono (by rw [le_tr_iff, Equiv.symm_symm]; exact hA)

end Transport

end GaloisGroups.E2E.Geometry
