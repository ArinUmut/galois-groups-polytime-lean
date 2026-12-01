import GaloisGroups.E2E.OuterSubs.AffineA
import GaloisGroups.E2E.Geometry.CompHat3

/-!
# The closure cardinality is the same on the two sides

`hatN Lb o = n + (dirs Lb o).length` is the number of points of the projective closure of the
affine structure at `o`. `exists_dirEquiv` identifies the directions at `o` with `dirs Lb o`, so
`(dirs Lb o).length = Nat.card (DirO (LR Lb) o)`. Transporting directions along the affine model and
translating in the model shows that this number does not depend on the line structure or on the
base point: the two sides of the coordinatization have the same `hatN`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- Translation in the affine model preserves collinearity. -/
theorem affOnLine_addRight {K : Type} [Field K] {m : ℕ} (c x y z : Fin m → K) :
    AffOnLine (K := K) (x + c) (y + c) (z + c) ↔ AffOnLine (K := K) x y z := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h' : z + c = (x + t • (y - x)) + c := by
      rw [ht]
      simp only [add_sub_add_right_eq_sub]
      abel
    exact add_right_cancel h'
  · rintro ⟨t, rfl⟩
    exact ⟨t, by
      simp only [add_sub_add_right_eq_sub, smul_add]
      abel⟩

/-- Translation is a line isomorphism of the affine model. -/
theorem isLineIso_addRight {K : Type} [Field K] {m : ℕ} (c : Fin m → K) :
    IsLineIso (AffOnLine (K := K)) (AffOnLine (K := K)) (Equiv.addRight c) := by
  intro x y z _
  show AffOnLine (K := K) x y z ↔ AffOnLine (K := K) (x + c) (y + c) (z + c)
  exact (affOnLine_addRight c x y z).symm

/-- The number of canonical direction representatives is the number of directions. -/
theorem card_dirs_eq_natCard_dirO {n : ℕ} [NeZero n] {K : Type} [Field K] [Finite K] {m : ℕ}
    {Lb : Fin n → Fin n → Fin n → Bool} {o : Fin n} {ι : Fin n ≃ (Fin m → K)}
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) :
    (dirs Lb o).length = Nat.card (DirO (LR Lb) o) := by
  classical
  obtain ⟨e, -⟩ := exists_dirEquiv (Lb := Lb) (o := o) (K := K) (m := m) hι
  rw [Nat.card_congr e]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnodup : (dirs Lb o).Nodup := nodup_dirs Lb o
  rw [show (Finset.univ.filter fun r : Fin n => r ∈ dirs Lb o) = (dirs Lb o).toFinset from by
    ext r
    simp [List.mem_toFinset, Finset.mem_filter]]
  exact (List.toFinset_card_of_nodup hnodup).symm

/-- **The closure has the same number of points on the two sides.** -/
theorem hatN_eq_of_affine {n : ℕ} [NeZero n] {K : Type} [Field K] [Finite K] {m : ℕ}
    {Lc Lr : Fin n → Fin n → Fin n → Bool} {oc or : Fin n}
    {ιc : Fin n ≃ (Fin m → K)} (hιc : IsLineIso (LR Lc) (AffOnLine (K := K)) ιc)
    {ιr : Fin n ≃ (Fin m → K)} (hιr : IsLineIso (LR Lr) (AffOnLine (K := K)) ιr) :
    hatN Lc oc = hatN Lr or := by
  classical
  rw [hatN, hatN]
  congr 1
  rw [card_dirs_eq_natCard_dirO hιc, card_dirs_eq_natCard_dirO hιr]
  -- directions at `oc` ≃ directions at `ιc oc` ≃ directions at `ιr or` ≃ directions at `or`
  have hmid : DirO (AffOnLine (K := K)) (ιc oc) ≃ DirO (AffOnLine (K := K)) (ιr or) := by
    have hτ : IsLineIso (AffOnLine (K := K)) (AffOnLine (K := K))
        (Equiv.addRight (ιr or - ιc oc)) := isLineIso_addRight (ιr or - ιc oc)
    have h := hτ.dirMap (ιc oc)
    show DirO AffOnLine (ιc oc) ≃ DirO AffOnLine (ιr or)
    convert h using 2
    show ιr or = (Equiv.addRight (ιr or - ιc oc)) (ιc oc)
    show ιr or = ιc oc + (ιr or - ιc oc)
    abel
  exact Nat.card_congr ((hιc.dirMap oc).trans (hmid.trans (hιr.dirMap or).symm))

end GaloisGroups.E2E.OuterSubs
