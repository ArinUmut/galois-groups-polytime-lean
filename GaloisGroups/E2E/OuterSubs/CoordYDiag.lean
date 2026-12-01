import GaloisGroups.E2E.OuterSubs.CoordYFast
import GaloisGroups.E2E.Geometry.FormLemmas

/-!
# Algebraic lemmas for the `(Y)` correction

* `Bg_vmap`: a field automorphism applied to the scalars and to the vectors multiplies `Bg` by the
  same automorphism;
* `opDiagY`: the diagonal scaling on the base-line coordinates, with its `PData` model
  (`opDiagY_base`, `sva_opDiagY`) and the induced permutation of the labels (`permA_opDiagY`);
* `dgPermS` preserves affine lines (`isLineIso_dgPermS`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-! ### `Bg` under a field automorphism -/

theorem pe_vmap {K K' : Type*} [Field K] [Field K'] {m : ℕ} (τ : K ≃+* K')
    (u : Fin m → K) (i : ℕ) :
    pe (vmap τ m u) i = τ (pe u i) := by
  unfold pe
  by_cases h : i < m
  · rw [dif_pos h, dif_pos h]
    rfl
  · rw [dif_neg h, dif_neg h, map_zero]

theorem Bg_vmap {K K' : Type*} [Field K] [Field K'] {m : ℕ} (τ : K ≃+* K')
    (g : ℕ → K) (u w : Fin m → K) :
    Bg (m := m) (fun a => τ (g a)) (vmap τ m u) (vmap τ m w) = τ (Bg g u w) := by
  rw [Bg_apply, Bg_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pe_vmap, pe_vmap, pe_vmap, pe_vmap]
  simp only [map_mul, map_sub]

/-! ### The diagonal scaling on the base line -/

theorem opDiagY_base {n : ℕ} {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
    {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {sc : ℕ → FeN Lb bs} (hsc : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (sc a))
    {w : Fin (k + 2) → FeN Lb bs} (hw : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (w j)) :
    ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (opDiagY (k := k) sc w j) := by
  intro j
  show Bse (Lb := Lb) (bs := bs) (k := k)
    (if j.1 % 2 = 0 then mP Lb bs (k := k) (sc (j.1 / 2)) (w j) else w j)
  by_cases hj : j.1 % 2 = 0
  · rw [if_pos hj]
    exact (D.closed _ _ (hsc _) (hw j)).2
  · rw [if_neg hj]
    exact hw j

theorem sva_opDiagY {n : ℕ} {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
    {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {sc : ℕ → FeN Lb bs} (hsc : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (sc a))
    {w : Fin (k + 2) → FeN Lb bs} (hw : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (w j)) :
    sva σ (opDiagY (k := k) sc w) = dgv (fun a => σ (sc a)) (sva σ w) := by
  funext j
  show σ (if j.1 % 2 = 0 then mP Lb bs (k := k) (sc (j.1 / 2)) (w j) else w j) =
    (if j.1 % 2 = 0 then σ (sc (j.1 / 2)) else 1) * σ (w j)
  by_cases hj : j.1 % 2 = 0
  · rw [if_pos hj, if_pos hj]
    exact D.mul _ _ (hsc _) (hw j)
  · rw [if_neg hj, if_neg hj, one_mul]

theorem permA_opDiagY {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n}
    {k : ℕ} {K : Type} [Field K] [Finite K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {κ : Fin n ≃ (Fin (k + 2) → K)} (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    {sc : ℕ → FeN Lb bs} (hsc : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (sc a))
    (hsc0 : ∀ a, σ (sc a) ≠ 0) (y : Fin n) :
    κ (permA Lb bs (opDiagY (k := k) sc) y) = dgv (fun a => σ (sc a)) (κ y) := by
  have hbase : ∀ (x : Fin n) (j : Fin (k + 2)),
      Bse (Lb := Lb) (bs := bs) (k := k) (acoord (k := k) Lb bs x j) :=
    fun x j => D.base _ _
  have hOp : ∀ x, (∀ j, Bse (Lb := Lb) (bs := bs) (k := k)
        (opDiagY (k := k) sc (acoord (k := k) Lb bs x) j)) ∧
      sva σ (opDiagY (k := k) sc (acoord (k := k) Lb bs x)) =
        (dgPermS (fun a => σ (sc a)) hsc0) (sva σ (acoord (k := k) Lb bs x)) := by
    intro x
    have hb := opDiagY_base D hsc (hbase x)
    refine ⟨hb, ?_⟩
    rw [sva_opDiagY D hsc (hbase x)]
    rfl
  have heq := permA_eq D κ hκ (dgPermS (fun a => σ (sc a)) hsc0) (opDiagY (k := k) sc) hOp
  rw [heq]
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

/-! ### The diagonal permutation preserves affine lines -/

theorem dgv_sub {K : Type} [Field K] {m : ℕ} (s : ℕ → K) (x y : Fin m → K) :
    dgv s (x - y) = dgv s x - dgv s y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, dgv_add]
  congr 1
  rw [show -y = (-1 : K) • y from (neg_one_smul K y).symm, dgv_smul, neg_one_smul]

theorem dgv_inv {K : Type} [Field K] {m : ℕ} (s : ℕ → K) (hs : ∀ a, s a ≠ 0)
    (v : Fin m → K) : dgv (fun a => (s a)⁻¹) (dgv s v) = v := by
  funext j
  unfold dgv
  split_ifs with hj
  · rw [← mul_assoc, inv_mul_cancel₀ (hs _), one_mul]
  · simp

theorem isLineIso_dgPermS {K : Type} [Field K] {m : ℕ} (s : ℕ → K) (hs : ∀ a, s a ≠ 0) :
    IsLineIso (AffOnLine (K := K) (V := Fin m → K)) (AffOnLine (K := K) (V := Fin m → K))
      (dgPermS (m := m) s hs) := by
  intro a b c _
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change dgv s (a + t • (b - a)) = dgv s a + t • (dgv s b - dgv s a)
    rw [dgv_add, dgv_smul, dgv_sub]
  · intro h
    change AffOnLine (K := K) (dgv s a) (dgv s b) (dgv s c) at h
    rcases h with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h2 := congrArg (dgv (fun a => (s a)⁻¹)) ht
    simpa only [dgv_inv s hs, dgv_add, dgv_smul, dgv_sub] using h2


/-! ### Componentwise maps of a field automorphism -/

theorem vmap_add {K K' : Type*} [Field K] [Field K'] {m : ℕ} (τ : K ≃+* K')
    (x y : Fin m → K) : vmap τ m (x + y) = vmap τ m x + vmap τ m y := by
  funext j
  simp [vmap_apply, map_add]

theorem vmap_sub {K K' : Type*} [Field K] [Field K'] {m : ℕ} (τ : K ≃+* K')
    (x y : Fin m → K) : vmap τ m (x - y) = vmap τ m x - vmap τ m y := by
  funext j
  simp [vmap_apply, map_sub]

end GaloisGroups.E2E.OuterSubs
