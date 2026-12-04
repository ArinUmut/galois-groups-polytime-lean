import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompNorm
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrder
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA

/-!
# Completeness Setup: Unitary (`SU`) Classical Vector Set `C2GoodSetA`

Constructs `c2_goodSetA_su` for `SUV(A, H)` (`26 ≤ a₀`) using orthogonal hyperbolic-pair blocks.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-- Build an `SU` element acting as a block on 2 mutually orthogonal hyperbolic pairs and `id`
on their orthogonal complement. -/
private lemma c2_su_mem_of_hyp_block {p dQ a₀ : ℕ} [Fact p.Prime]
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ) (hσ_inv : σ₀.symm = σ₀)
    (H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hH : IsHermitianForm σ₀ H)
    {e₁ f₁ e₂ f₂ : Fin a₀ → GaloisField p dQ}
    (he₁ : H e₁ e₁ = 0) (hf₁ : H f₁ f₁ = 0) (hef₁ : H e₁ f₁ = 1)
    (he₂ : H e₂ e₂ = 0) (hf₂ : H f₂ f₂ = 0) (hef₂ : H e₂ f₂ = 1)
    (h12_ee : H e₁ e₂ = 0) (h12_ef : H e₁ f₂ = 0) (h12_fe : H f₁ e₂ = 0) (h12_ff : H f₁ f₂ = 0) :
    (∀ α : GaloisField p dQ, α ≠ 0 → ∃ g ∈ SUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H, g e₁ = α • e₁) ∧
    (∃ g ∈ SUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H, g e₁ = f₁) := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  have hfe₁ : H f₁ e₁ = 1 := by rw [hH.herm_symm, hef₁, map_one]
  have hfe₂ : H f₂ e₂ = 1 := by rw [hH.herm_symm, hef₂, map_one]
  have h21_ee : H e₂ e₁ = 0 := by rw [hH.herm_symm, h12_ee, map_zero]
  have h21_ef : H e₂ f₁ = 0 := by rw [hH.herm_symm, h12_fe, map_zero]
  have h21_fe : H f₂ e₁ = 0 := by rw [hH.herm_symm, h12_ef, map_zero]
  have h21_ff : H f₂ f₁ = 0 := by rw [hH.herm_symm, h12_ff, map_zero]
  let v : Fin 4 → A := ![e₁, f₁, e₂, f₂]
  let dual : Fin 4 → A := ![f₁, e₁, f₂, e₂]
  have hgram : ∀ i j : Fin 4, H (dual i) (v j) = if i = j then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [v, dual, he₁, hf₁, hef₁, hfe₁, he₂, hf₂, hef₂, hfe₂,
        h12_ee, h12_ef, h12_fe, h12_ff, h21_ee, h21_ef, h21_fe, h21_ff]
  let proj (x : A) : A := ∑ i : Fin 4, H (dual i) x • v i
  have hproj_v : ∀ j : Fin 4, proj (v j) = v j := fun j => by
    simp only [proj, hgram]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  let U : Submodule K A :=
    { carrier := {x : A | ∀ i : Fin 4, H (dual i) x = 0}
      zero_mem' := fun i => hH.zero_right _
      add_mem' := fun ha hb i => by rw [hH.add_right, ha i, hb i, add_zero]
      smul_mem' := fun c _ ha i => by rw [hH.smul_right, ha i, mul_zero] }
  have hrem_U : ∀ x : A, x - proj x ∈ U := fun x j => by
    simp only [sub_eq_add_neg, hH.add_right, hH.neg_right, proj]
    have hsum : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A), H (dual j) (∑ i ∈ t, g i) = ∑ i ∈ t, H (dual j) (g i) := fun t g => by
      induction t using Finset.induction_on with
      | empty => simp [hH.zero_right]
      | insert a t ha ih => rw [Finset.sum_insert ha, hH.add_right, ih, Finset.sum_insert ha]
    rw [hsum]
    have h1 : ∑ i : Fin 4, H (dual j) (H (dual i) x • v i) = H (dual j) x := by
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [hH.smul_right, hgram, if_neg (Ne.symm hi), mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), hH.smul_right, hgram, if_pos rfl, mul_one]
    rw [h1, add_neg_cancel]
  let basU := Module.finBasis K U
  let r := Module.finrank K U
  let basAll_fn : Fin 4 ⊕ Fin r → A := Sum.elim v (fun j => (basU j).1)
  have hli_all : LinearIndependent K basAll_fn := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    cases i with
    | inl i0 =>
      have h0 := congrArg (H (dual i0)) hsum
      rw [hH.zero_right] at h0
      have hmap : ∀ (t : Finset (Fin 4 ⊕ Fin r)) (fn : Fin 4 ⊕ Fin r → A),
          H (dual i0) (∑ x ∈ t, fn x) = ∑ x ∈ t, H (dual i0) (fn x) := fun t fn => by
        induction t using Finset.induction_on with
        | empty => simp [hH.zero_right]
        | insert a t ha ih => rw [Finset.sum_insert ha, hH.add_right, ih, Finset.sum_insert ha]
      rw [hmap] at h0
      rw [Finset.sum_eq_single (Sum.inl i0) (fun x _ hx => by
        cases x with
        | inl j => rw [hH.smul_right]; change g (Sum.inl j) * H (dual i0) (v j) = 0
                   rw [hgram, if_neg (fun h => hx (congrArg Sum.inl h.symm)), mul_zero]
        | inr j => rw [hH.smul_right]; change g (Sum.inr j) * H (dual i0) (basU j).1 = 0
                   rw [(basU j).2 i0, mul_zero]) (fun h => absurd hi h)] at h0
      rw [hH.smul_right] at h0
      change g (Sum.inl i0) * H (dual i0) (v i0) = 0 at h0
      rwa [hgram, if_pos rfl, mul_one] at h0
    | inr j0 =>
      have hzero_l : ∀ i0 : Fin 4, Sum.inl i0 ∈ s → g (Sum.inl i0) = 0 := fun i0 hi0 => by
        have h0 := congrArg (H (dual i0)) hsum; rw [hH.zero_right] at h0
        have hmap : ∀ (t : Finset (Fin 4 ⊕ Fin r)) (fn : Fin 4 ⊕ Fin r → A),
            H (dual i0) (∑ x ∈ t, fn x) = ∑ x ∈ t, H (dual i0) (fn x) := fun t fn => by
          induction t using Finset.induction_on with
          | empty => simp [hH.zero_right]
          | insert a t ha ih => rw [Finset.sum_insert ha, hH.add_right, ih, Finset.sum_insert ha]
        rw [hmap] at h0
        rw [Finset.sum_eq_single (Sum.inl i0) (fun x _ hx => by
          cases x with
          | inl j => rw [hH.smul_right]; change g (Sum.inl j) * H (dual i0) (v j) = 0
                     rw [hgram, if_neg (fun h => hx (congrArg Sum.inl h.symm)), mul_zero]
          | inr j => rw [hH.smul_right]; change g (Sum.inr j) * H (dual i0) (basU j).1 = 0
                     rw [(basU j).2 i0, mul_zero]) (fun h => absurd hi0 h)] at h0
        rw [hH.smul_right] at h0; change g (Sum.inl i0) * H (dual i0) (v i0) = 0 at h0
        rwa [hgram, if_pos rfl, mul_one] at h0
      let sR : Finset (Fin r) := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
      have hsumU : ∑ j ∈ sR, g (Sum.inr j) • basU j = 0 := Subtype.ext (by
        rw [Submodule.coe_sum, Submodule.coe_zero, ← hsum]
        symm
        refine Finset.sum_bij_ne_zero (fun x _ _ => by
          cases x with | inl _ => exact j0 | inr j => exact j) ?_ ?_ ?_ ?_
        · intro x hx hne
          cases x with
          | inl i => exact absurd (by simp [hzero_l i hx]) hne
          | inr j => exact Finset.mem_preimage.2 hx
        · intro x₁ hx₁ hne₁ x₂ hx₂ hne₂ heq
          cases x₁ with
          | inl i => exact absurd (by simp [hzero_l i hx₁]) hne₁
          | inr j₁ =>
            cases x₂ with
            | inl i => exact absurd (by simp [hzero_l i hx₂]) hne₂
            | inr j₂ => exact congrArg Sum.inr heq
        · intro j hj hne
          refine ⟨Sum.inr j, Finset.mem_preimage.1 hj, hne, rfl⟩
        · intro x hx hne
          cases x with
          | inl i => exact absurd (by simp [hzero_l i hx]) hne
          | inr j => rfl)
      exact linearIndependent_iff'.1 basU.linearIndependent sR (fun j => g (Sum.inr j)) hsumU j0
        (Finset.mem_preimage.2 hi)
  have hsp_all : ⊤ ≤ Submodule.span K (Set.range basAll_fn) := fun x _ => by
    have hx : x = proj x + (x - proj x) := (add_sub_cancel _ _).symm
    rw [hx]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)) ?_
    have hmemU : x - proj x ∈ U := hrem_U x
    have hlin := basU.sum_repr ⟨x - proj x, hmemU⟩
    have hcoe := congrArg Subtype.val hlin
    rw [Submodule.coe_sum] at hcoe
    change _ = x - proj x at hcoe
    rw [← hcoe]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  let basAll : Module.Basis (Fin 4 ⊕ Fin r) K A := Module.Basis.mk hli_all hsp_all
  have hdet_block : ∀ (L : A ≃ₗ[K] A) (M : Matrix (Fin 4) (Fin 4) K),
      (∀ j : Fin 4, L (v j) = ∑ i : Fin 4, M i j • v i) →
      (∀ u ∈ U, L u = u) →
      (L : A →ₗ[K] A).det = M.det := fun L M hLv hLU => by
    rw [← LinearMap.det_toMatrix basAll]
    have hmat : LinearMap.toMatrix basAll basAll (L : A →ₗ[K] A) = Matrix.fromBlocks M 0 0 1 := by
      ext a b
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, LinearEquiv.coe_coe]
          have h1 : basAll (Sum.inl j) = v j := by simp [basAll, basAll_fn]
          change basAll.coord (Sum.inl i) (L (basAll (Sum.inl j))) = M i j
          rw [h1, hLv j, map_sum]
          simp only [map_smul, smul_eq_mul]
          rw [Finset.sum_eq_single i (fun k _ hk => by
            have : basAll.coord (Sum.inl i) (v k) = 0 := by
              rw [show v k = basAll (Sum.inl k) by simp [basAll, basAll_fn], Module.Basis.coord_apply, basAll.repr_self]
              exact Finsupp.single_eq_of_ne (fun h => hk (Sum.inl.inj h).symm)
            rw [this, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
          rw [show v i = basAll (Sum.inl i) by simp [basAll, basAll_fn], Module.Basis.coord_apply, basAll.repr_self,
            Finsupp.single_eq_same, mul_one]
        | inr j =>
          simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, LinearEquiv.coe_coe]
          have h1 : basAll (Sum.inr j) = (basU j).1 := by simp [basAll, basAll_fn]
          rw [h1, hLU _ (basU j).2, ← h1, basAll.repr_self]
          exact Finsupp.single_eq_of_ne (by simp)
      | inr i =>
        cases b with
        | inl j =>
          simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearEquiv.coe_coe]
          have h1 : basAll (Sum.inl j) = v j := by simp [basAll, basAll_fn]
          change basAll.coord (Sum.inr i) (L (basAll (Sum.inl j))) = 0
          rw [h1, hLv j, map_sum]
          simp only [map_smul, smul_eq_mul]
          exact Finset.sum_eq_zero fun k _ => by
            rw [show v k = basAll (Sum.inl k) by simp [basAll, basAll_fn], Module.Basis.coord_apply, basAll.repr_self,
              Finsupp.single_eq_of_ne (by simp), mul_zero]
        | inr j =>
          simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, LinearEquiv.coe_coe]
          have h1 : basAll (Sum.inr j) = (basU j).1 := by simp [basAll, basAll_fn]
          rw [h1, hLU _ (basU j).2, ← h1, basAll.repr_self, Finsupp.single_apply]
          by_cases hij : j = i
          · subst hij; simp
          · simp [hij, Ne.symm hij]
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hH_split : ∀ x y : A, H x y = H (proj x) (proj y) + H (x - proj x) (y - proj y) := fun x y => by
    have hU_v : ∀ u ∈ U, ∀ i : Fin 4, H (v i) u = 0 := fun u hu i => by
      have hmap : ∃ j : Fin 4, dual j = v i := by fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨3, rfl⟩; exact ⟨2, rfl⟩]
      obtain ⟨j, hj⟩ := hmap; rw [← hj]; exact hu j
    have hpu : ∀ x' : A, ∀ u ∈ U, H (proj x') u = 0 := fun x' u hu => by
      have hsum : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A), H (∑ i ∈ t, g i) u = ∑ i ∈ t, H (g i) u := fun t g => by
        induction t using Finset.induction_on with
        | empty => simp [hH.zero_left]
        | insert a t ha ih => rw [Finset.sum_insert ha, hH.add_left, ih, Finset.sum_insert ha]
      simp only [proj, hsum]; exact Finset.sum_eq_zero fun i _ => by rw [hH.smul_left, hU_v u hu i, mul_zero]
    have hup : ∀ u ∈ U, ∀ y' : A, H u (proj y') = 0 := fun u hu y' => by
      rw [hH.herm_symm, hpu y' u hu, map_zero]
    conv_lhs => rw [show x = proj x + (x - proj x) from (add_sub_cancel _ _).symm,
      show y = proj y + (y - proj y) from (add_sub_cancel _ _).symm]
    rw [hH.add_left, hH.add_right, hH.add_right, hpu x _ (hrem_U y), hup _ (hrem_U x) y, add_zero, zero_add]
  constructor
  · intro α hα
    have hσα : σ₀ α ≠ 0 := (map_ne_zero σ₀).2 hα
    let d : Fin 4 → K := ![α, (σ₀ α)⁻¹, α⁻¹, σ₀ α]
    let dInv : Fin 4 → K := ![α⁻¹, σ₀ α, α, (σ₀ α)⁻¹]
    have hd_inv : ∀ i : Fin 4, dInv i * d i = 1 := fun i => by
      fin_cases i <;> simp [d, dInv, inv_mul_cancel₀ hα, mul_inv_cancel₀ hα, inv_mul_cancel₀ hσα, mul_inv_cancel₀ hσα]
    have hd_inv2 : ∀ i : Fin 4, d i * dInv i = 1 := fun i => by rw [mul_comm]; exact hd_inv i
    let fFn (c : Fin 4 → K) (x : A) : A := (∑ i : Fin 4, (c i * H (dual i) x) • v i) + (x - proj x)
    have hf_proj : ∀ c x, proj (fFn c x) = ∑ i : Fin 4, (c i * H (dual i) x) • v i := fun c x => by
      have hproj_add : ∀ a b, proj (a + b) = proj a + proj b := fun a b => by
        simp only [proj, hH.add_right, add_smul, Finset.sum_add_distrib]
      have hproj_U : ∀ u ∈ U, proj u = 0 := fun u hu => Finset.sum_eq_zero fun i _ => by rw [hu i, zero_smul]
      have hproj_sm : ∀ (r : K) (a : A), proj (r • a) = r • proj a := fun r a => by
        simp only [proj, hH.smul_right, mul_smul, Finset.smul_sum]
      have hproj_sum : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A), proj (∑ i ∈ t, g i) = ∑ i ∈ t, proj (g i) := fun t g => by
        induction t using Finset.induction_on with
        | empty => simp [proj, hH.zero_right]
        | insert a t ha ih => rw [Finset.sum_insert ha, hproj_add, ih, Finset.sum_insert ha]
      rw [hproj_add, hproj_U _ (hrem_U x), add_zero, hproj_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hproj_sm, hproj_v]
    have hrem_f : ∀ c x, fFn c x - proj (fFn c x) = x - proj x := fun c x => by
      rw [hf_proj]; exact add_sub_cancel_left _ _
    have hf_comp : ∀ c₁ c₂ x, fFn c₁ (fFn c₂ x) = fFn (fun i => c₁ i * c₂ i) x := fun c₁ c₂ x => by
      have hdual_f : ∀ j : Fin 4, H (dual j) (fFn c₂ x) = c₂ j * H (dual j) x := fun j => by
        simp only [fFn, hH.add_right, (hrem_U x) j, add_zero]
        have hsum : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A), H (dual j) (∑ i ∈ t, g i) = ∑ i ∈ t, H (dual j) (g i) := fun t g => by
          induction t using Finset.induction_on with
          | empty => simp [hH.zero_right]
          | insert a t ha ih => rw [Finset.sum_insert ha, hH.add_right, ih, Finset.sum_insert ha]
        rw [hsum, Finset.sum_eq_single j (fun i _ hi => by rw [hH.smul_right, hgram, if_neg (Ne.symm hi), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), hH.smul_right, hgram, if_pos rfl, mul_one]
      simp only [fFn, hrem_f, hdual_f, mul_assoc]
    let L : A ≃ₗ[K] A :=
      { toFun := fFn d
        invFun := fFn dInv
        left_inv := fun x => by rw [hf_comp]; simp [fFn, hd_inv, proj]
        right_inv := fun x => by rw [hf_comp]; simp [fFn, hd_inv2, proj]
        map_add' := fun x y => by
          simp only [fFn, proj, hH.add_right, mul_add, add_smul, Finset.sum_add_distrib]; abel
        map_smul' := fun r x => by
          simp only [fFn, proj, hH.smul_right, RingHom.id_apply, smul_add, smul_sub, Finset.smul_sum, smul_smul]
          congr 1; exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm] }
    have hLv : ∀ j : Fin 4, L (v j) = d j • v j := fun j => by
      change fFn d (v j) = d j • v j
      simp only [fFn, hproj_v, sub_self, add_zero, hgram]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hLU : ∀ u ∈ U, L u = u := fun u hu => by
      have hu' : ∀ i : Fin 4, H (dual i) u = 0 := hu
      change fFn d u = u; simp only [fFn, proj, hu', mul_zero, zero_smul, Finset.sum_const_zero, zero_add, sub_zero]
    have hdet : LinearEquiv.det L = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det, Units.val_one]
      rw [hdet_block L (Matrix.diagonal d) (fun j => by
        rw [hLv j, Finset.sum_eq_single j (fun i _ hi => by simp [Matrix.diagonal_apply, hi])
          (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.diagonal_apply]) hLU]
      rw [Matrix.det_diagonal, Fin.prod_univ_four]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      calc α * (σ₀ α)⁻¹ * α⁻¹ * σ₀ α = (α * α⁻¹) * ((σ₀ α)⁻¹ * σ₀ α) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hα, inv_mul_cancel₀ hσα, mul_one]
    have hH_pres : ∀ x y : A, H (L x) (L y) = H x y := fun x y => by
      rw [hH_split (L x) (L y), hH_split x y]
      change H (proj (fFn d x)) (proj (fFn d y)) + H (fFn d x - proj (fFn d x)) (fFn d y - proj (fFn d y)) = _
      rw [hrem_f, hrem_f, hf_proj, hf_proj]; congr 1
      have hpair : ∀ (a b : Fin 4 → K),
          H (∑ i : Fin 4, a i • v i) (∑ j : Fin 4, b j • v j) =
            σ₀ (a 0) * b 1 + σ₀ (a 1) * b 0 + σ₀ (a 2) * b 3 + σ₀ (a 3) * b 2 := fun a b => by
        have hsumL : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A) (z : A), H (∑ i ∈ t, g i) z = ∑ i ∈ t, H (g i) z := fun t g z => by
          induction t using Finset.induction_on with
          | empty => simp [hH.zero_left]
          | insert k t hk ih => rw [Finset.sum_insert hk, hH.add_left, ih, Finset.sum_insert hk]
        have hsumR : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A) (z : A), H z (∑ i ∈ t, g i) = ∑ i ∈ t, H z (g i) := fun t g z => by
          induction t using Finset.induction_on with
          | empty => simp [hH.zero_right]
          | insert k t hk ih => rw [Finset.sum_insert hk, hH.add_right, ih, Finset.sum_insert hk]
        rw [hsumL]
        have hv0 : v 0 = e₁ := rfl; have hv1 : v 1 = f₁ := rfl; have hv2 : v 2 = e₂ := rfl; have hv3 : v 3 = f₂ := rfl
        simp only [Fin.sum_univ_four, hsumR, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
          hv0, hv1, hv2, hv3, he₁, hf₁, hef₁, hfe₁, he₂, hf₂, hef₂, hfe₂,
          h12_ee, h12_ef, h12_fe, h12_ff, h21_ee, h21_ef, h21_fe, h21_ff]
        ring
      rw [hpair, hpair]
      have hd0 : d 0 = α := rfl; have hd1 : d 1 = (σ₀ α)⁻¹ := rfl; have hd2 : d 2 = α⁻¹ := rfl; have hd3 : d 3 = σ₀ α := rfl
      simp only [hd0, hd1, hd2, hd3,
        map_mul, map_inv₀, show σ₀ (σ₀ α) = α by have := σ₀.apply_symm_apply α; rwa [hσ_inv] at this]
      have h1 : σ₀ α * (σ₀ α)⁻¹ = 1 := mul_inv_cancel₀ hσα
      have h2 : α⁻¹ * α = 1 := inv_mul_cancel₀ hα
      have h3 : (σ₀ α)⁻¹ * σ₀ α = 1 := inv_mul_cancel₀ hσα
      have h4 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
      linear_combination (H (dual 1) y * σ₀ (H (dual 0) x)) * h1 +
        (H (dual 0) y * σ₀ (H (dual 1) x)) * h2 +
        (H (dual 3) y * σ₀ (H (dual 2) x)) * h3 +
        (H (dual 2) y * σ₀ (H (dual 3) x)) * h4
    refine ⟨linearToPerm K A L, ⟨⟨L, rfl, hH_pres⟩, ⟨L, hdet, rfl⟩⟩, ?_⟩
    exact hLv 0
  · let τ : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    have hτ2 : ∀ i : Fin 4, τ (τ i) = i := fun i => by fin_cases i <;> decide
    let sFn (x : A) : A := (∑ i : Fin 4, H (dual i) x • v (τ i)) + (x - proj x)
    have hs_proj : ∀ x, proj (sFn x) = ∑ i : Fin 4, H (dual i) x • v (τ i) := fun x => by
      have hproj_add : ∀ a b, proj (a + b) = proj a + proj b := fun a b => by
        simp only [proj, hH.add_right, add_smul, Finset.sum_add_distrib]
      have hproj_U : ∀ u ∈ U, proj u = 0 := fun u hu => Finset.sum_eq_zero fun i _ => by rw [hu i, zero_smul]
      have hproj_sm : ∀ (r : K) (a : A), proj (r • a) = r • proj a := fun r a => by
        simp only [proj, hH.smul_right, mul_smul, Finset.smul_sum]
      have hproj_sum : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A), proj (∑ i ∈ t, g i) = ∑ i ∈ t, proj (g i) := fun t g => by
        induction t using Finset.induction_on with
        | empty => simp [proj, hH.zero_right]
        | insert a t ha ih => rw [Finset.sum_insert ha, hproj_add, ih, Finset.sum_insert ha]
      rw [hproj_add, hproj_U _ (hrem_U x), add_zero, hproj_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hproj_sm, hproj_v]
    have hrem_s : ∀ x, sFn x - proj (sFn x) = x - proj x := fun x => by
      rw [hs_proj]; exact add_sub_cancel_left _ _
    have hs_inv : ∀ x, sFn (sFn x) = x := fun x => by
      have hdual_s : ∀ j : Fin 4, H (dual j) (sFn x) = H (dual (τ j)) x := fun j => by
        simp only [sFn, hH.add_right, (hrem_U x) j, add_zero]
        have hsum : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A), H (dual j) (∑ i ∈ t, g i) = ∑ i ∈ t, H (dual j) (g i) := fun t g => by
          induction t using Finset.induction_on with
          | empty => simp [hH.zero_right]
          | insert a t ha ih => rw [Finset.sum_insert ha, hH.add_right, ih, Finset.sum_insert ha]
        rw [hsum, Finset.sum_eq_single (τ j) (fun i _ hi => by
          rw [hH.smul_right, hgram, if_neg (fun h => hi (show i = τ j by rw [h, hτ2])), mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), hH.smul_right, hgram, if_pos (hτ2 j).symm, mul_one]
      have hsum_eq : ∑ i : Fin 4, H (dual (τ i)) x • v (τ i) = proj x :=
        Fintype.sum_equiv τ _ _ fun _ => rfl
      simp only [sFn, hrem_s, hdual_s, hsum_eq, add_sub_cancel]
    let L : A ≃ₗ[K] A :=
      { toFun := sFn
        invFun := sFn
        left_inv := hs_inv
        right_inv := hs_inv
        map_add' := fun x y => by simp only [sFn, proj, hH.add_right, add_smul, Finset.sum_add_distrib]; abel
        map_smul' := fun r x => by
          simp only [sFn, proj, hH.smul_right, RingHom.id_apply, smul_add, smul_sub, Finset.smul_sum, smul_smul] }
    have hLv : ∀ j : Fin 4, L (v j) = v (τ j) := fun j => by
      change sFn (v j) = v (τ j)
      simp only [sFn, hproj_v, sub_self, add_zero, hgram]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hLU : ∀ u ∈ U, L u = u := fun u hu => by
      have hu' : ∀ i : Fin 4, H (dual i) u = 0 := hu
      change sFn u = u; simp only [sFn, proj, hu', zero_smul, Finset.sum_const_zero, zero_add, sub_zero]
    have hdet : LinearEquiv.det L = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det, Units.val_one]
      let M : Matrix (Fin 4) (Fin 4) K := fun i j => if i = τ j then 1 else 0
      rw [hdet_block L M (fun j => by
        rw [hLv j, Finset.sum_eq_single (τ j) (fun i _ hi => by simp [M, hi])
          (fun h => absurd (Finset.mem_univ _) h)]; simp [M]) hLU]
      have hM_perm : M = (1 : Matrix (Fin 4) (Fin 4) K).submatrix τ id := by
        ext i j; simp [M, Matrix.one_apply, eq_comm]
        by_cases h : τ i = j
        · subst h; simp [hτ2]
        · have h' : i ≠ τ j := fun hi => h (by rw [hi, hτ2])
          simp [h, h', Ne.symm h]
      rw [hM_perm, Matrix.det_permute, Matrix.det_one, mul_one]
      have hsign : Equiv.Perm.sign τ = 1 := by decide
      rw [hsign]; simp
    have hH_pres : ∀ x y : A, H (L x) (L y) = H x y := fun x y => by
      rw [hH_split (L x) (L y), hH_split x y]
      change H (proj (sFn x)) (proj (sFn y)) + H (sFn x - proj (sFn x)) (sFn y - proj (sFn y)) = _
      rw [hrem_s, hrem_s, hs_proj, hs_proj]; congr 1
      have hsumL : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A) (z : A), H (∑ i ∈ t, g i) z = ∑ i ∈ t, H (g i) z := fun t g z => by
        induction t using Finset.induction_on with
        | empty => simp [hH.zero_left]
        | insert k t hk ih => rw [Finset.sum_insert hk, hH.add_left, ih, Finset.sum_insert hk]
      have hsumR : ∀ (t : Finset (Fin 4)) (g : Fin 4 → A) (z : A), H z (∑ i ∈ t, g i) = ∑ i ∈ t, H z (g i) := fun t g z => by
        induction t using Finset.induction_on with
        | empty => simp [hH.zero_right]
        | insert k t hk ih => rw [Finset.sum_insert hk, hH.add_right, ih, Finset.sum_insert hk]
      have hv0 : v 0 = e₁ := rfl; have hv1 : v 1 = f₁ := rfl; have hv2 : v 2 = e₂ := rfl; have hv3 : v 3 = f₂ := rfl
      simp only [proj, hsumL, hsumR, Fin.sum_univ_four, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
        show τ 0 = 1 by decide, show τ 1 = 0 by decide, show τ 2 = 3 by decide, show τ 3 = 2 by decide,
        hv0, hv1, hv2, hv3, he₁, hf₁, hef₁, hfe₁, he₂, hf₂, hef₂, hfe₂,
        h12_ee, h12_ef, h12_fe, h12_ff, h21_ee, h21_ef, h21_fe, h21_ff]
    refine ⟨linearToPerm K A L, ⟨⟨L, rfl, hH_pres⟩, ⟨L, hdet, rfl⟩⟩, ?_⟩
    exact hLv 0

/-- `C2GoodSetA` for `SU(A, H)` (`26 ≤ a₀`). -/
def c2_goodSetA_su {p f₀ f_u dQ a₀ : ℕ} [hp : Fact p.Prime] (hdQ : dQ = 2 * f_u) (hf : 1 ≤ f_u)
    (ha0 : 26 ≤ a₀) (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (σ₀ : GaloisField p dQ ≃+* GaloisField p dQ) (hσ_inv : σ₀.symm = σ₀) (hσ_ne : σ₀ ≠ RingEquiv.refl _)
    (H : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (hH : IsHermitianForm σ₀ H)
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    (hG''_mem : ∀ gA ∈ G''_A, gA ∈ GammaUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H) :
    C2GoodSetA alg (SUV (GaloisField p dQ) (Fin a₀ → GaloisField p dQ) H) G''_A := by
  classical
  let K := GaloisField p dQ; let A := Fin a₀ → K
  haveI : Fintype K := Fintype.ofFinite K
  have hQcard : Fintype.card K = p ^ dQ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hQ02 : 2 ≤ p ^ f_u := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hQ_eq : p ^ dQ = (p ^ f_u) ^ 2 := by rw [hdQ, show 2 * f_u = f_u * 2 by ring, pow_mul]
  have hSA_count : ∀ (S : Finset A), S.card ≤ 2 →
      (p ^ dQ) ^ (a₀ - 4) + 2 ≤ Nat.card {v : A // (∀ s ∈ S, H s v = 0) ∧ H v v = 0 ∧ v ≠ 0} := fun S hSc => by
    obtain ⟨e, f, heS, hfS, he0, hf0, hef1⟩ := c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH S (by omega)
    have hfe1 : H f e = 1 := by rw [hH.herm_symm, hef1, map_one]
    let W' : Submodule K A :=
      { carrier := {w : A | (∀ s ∈ S, H s w = 0) ∧ H e w = 0 ∧ H f w = 0}
        zero_mem' := ⟨fun s _ => hH.zero_right s, hH.zero_right e, hH.zero_right f⟩
        add_mem' := fun ha hb => ⟨fun s hs => by rw [hH.add_right, ha.1 s hs, hb.1 s hs, add_zero],
          by rw [hH.add_right, ha.2.1, hb.2.1, add_zero], by rw [hH.add_right, ha.2.2, hb.2.2, add_zero]⟩
        smul_mem' := fun c _ ha => ⟨fun s hs => by rw [hH.smul_right, ha.1 s hs, mul_zero],
          by rw [hH.smul_right, ha.2.1, mul_zero], by rw [hH.smul_right, ha.2.2, mul_zero]⟩ }
    let ev : A →ₗ[K] (S → K) × K × K :=
      { toFun := fun w => (fun s => H s.1 w, H e w, H f w)
        map_add' := fun u v => by ext <;> simp [hH.add_right]
        map_smul' := fun c u => by ext <;> simp [hH.smul_right] }
    have hW'_ker : W' = LinearMap.ker ev := by ext w; simp [W', ev, funext_iff]
    have hW'_dim : a₀ - 4 ≤ Module.finrank K W' := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      rw [Module.finrank_fin_fun, ← hW'_ker] at h1
      have h2 : Module.finrank K (LinearMap.range ev) ≤ S.card + 2 := by
        calc Module.finrank K (LinearMap.range ev)
            ≤ Module.finrank K ((S → K) × K × K) := Submodule.finrank_le _
          _ = S.card + 2 := by
            rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
              Fintype.card_coe, Module.finrank_self]
      omega
    have hα_ex : ∀ (β : Kˣ) (x : W'), ∃ α : K, H (α • e + β.1 • f + x.1) (α • e + β.1 • f + x.1) = 0 := fun β x => by
      have hfix : σ₀ (-H x.1 x.1) = -H x.1 x.1 := by rw [map_neg, ← hH.herm_symm]
      obtain ⟨t, ht⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 _ hfix
      refine ⟨(σ₀ β.1)⁻¹ * t, ?_⟩
      have hxe : H x.1 e = 0 := by rw [hH.herm_symm, x.2.2.1, map_zero]
      have hxf : H x.1 f = 0 := by rw [hH.herm_symm, x.2.2.2, map_zero]
      have hσβ : σ₀ β.1 ≠ 0 := (map_ne_zero σ₀).2 β.ne_zero
      have hσ2 : σ₀ (σ₀ β.1) = β.1 := by have := σ₀.apply_symm_apply β.1; rwa [hσ_inv] at this
      simp only [hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
        he0, hf0, hef1, hfe1, x.2.2.1, x.2.2.2, hxe, hxf, mul_zero, add_zero, zero_add, mul_one,
        map_mul, map_inv₀, hσ2]
      have h1 : (β.1)⁻¹ * σ₀ t * β.1 = σ₀ t := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ β.ne_zero, one_mul]
      have h2 : σ₀ β.1 * ((σ₀ β.1)⁻¹ * t) = t := by rw [← mul_assoc, mul_inv_cancel₀ hσβ, one_mul]
      rw [h1, h2]; linear_combination ht
    let mkV : Kˣ × W' → {v : A // (∀ s ∈ S, H s v = 0) ∧ H v v = 0 ∧ v ≠ 0} := fun ⟨β, x⟩ =>
      let α := (hα_ex β x).choose
      ⟨α • e + β.1 • f + x.1,
        ⟨fun s hs => by rw [hH.add_right, hH.add_right, hH.smul_right, hH.smul_right, heS s hs, hfS s hs, x.2.1 s hs]; simp,
         (hα_ex β x).choose_spec,
         fun h0 => β.ne_zero (by
           have := congrArg (H e) h0
           rw [hH.add_right, hH.add_right, hH.smul_right, hH.smul_right, he0, hef1, x.2.2.1, hH.zero_right] at this
           simpa using this)⟩⟩
    have hmk_inj : Function.Injective mkV := by
      rintro ⟨β₁, x₁⟩ ⟨β₂, x₂⟩ h
      have hv := congrArg Subtype.val h
      dsimp only [mkV] at hv
      have hβ : β₁ = β₂ := Units.ext (by
        have := congrArg (H e) hv
        simp only [hH.add_right, hH.smul_right, he0, hef1, x₁.2.2.1, x₂.2.2.1, mul_zero, mul_one, zero_add, add_zero] at this
        exact this)
      subst hβ
      generalize (hα_ex β₁ x₁).choose = α₁ at hv
      generalize (hα_ex β₁ x₂).choose = α₂ at hv
      have hα := congrArg (H f) hv
      simp only [hH.add_right, hH.smul_right, hfe1, hf0, x₁.2.2.2, x₂.2.2.2, mul_zero, mul_one, add_zero] at hα
      have hx : x₁ = x₂ := Subtype.ext (by rw [hα] at hv; exact add_left_cancel hv)
      exact Prod.ext rfl hx
    have hle := Nat.card_le_card_of_injective mkV hmk_inj
    have hprod_c : Nat.card (Kˣ × W') = (p ^ dQ - 1) * (p ^ dQ) ^ Module.finrank K W' := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units, hQcard,
        Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := W'), hQcard]
    rw [hprod_c] at hle
    have hQ4 : 4 ≤ p ^ dQ := by rw [hQ_eq]; nlinarith
    have hpow_le : (p ^ dQ) ^ (a₀ - 4) ≤ (p ^ dQ) ^ Module.finrank K W' := Nat.pow_le_pow_right (by omega) hW'_dim
    have hpos : 1 ≤ (p ^ dQ) ^ (a₀ - 4) := Nat.one_le_pow _ _ (by omega)
    have hmul3 : 3 * (p ^ dQ) ^ (a₀ - 4) ≤ (p ^ dQ - 1) * (p ^ dQ) ^ Module.finrank K W' :=
      Nat.mul_le_mul (by omega) hpow_le
    omega
  have hne_SA : ({v : A | v ≠ 0 ∧ H v v = 0}).Nonempty := by
    obtain ⟨e, f, _, _, he0, _, hef1⟩ := c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH ∅ (by simp; omega)
    exact ⟨e, fun h => one_ne_zero (by rw [h, hH.zero_left] at hef1; exact hef1.symm), he0⟩
  refine
    { SA := {v : A | v ≠ 0 ∧ H v v = 0}
      zero_nmem := fun h => h.1 rfl
      nonempty := hne_SA
      smul_closed := fun c hc v hv =>
        ⟨fun h => hv.1 ((smul_eq_zero.1 h).resolve_left hc), by rw [hH.smul_left, hH.smul_right, hv.2, mul_zero, mul_zero]⟩
      X_trans := ?_
      G''_pres := fun gA hgA v hv => by
        obtain ⟨hgL, τ, c, hc, _, hHg⟩ := hG''_mem gA hgA
        refine ⟨fun h0 => hv.1 (gA.injective (h0.trans (GammaL_map_zero K A hgL).symm)), ?_⟩
        rw [hHg v v, hv.2, map_zero, mul_zero]
      sum_two := ?_
      card_ge := ?_
      common_ge := ?_ }
  · have hcase1 : ∀ (u : A), u ≠ 0 → H u u = 0 → ∀ (α : K), α ≠ 0 → ∃ g ∈ SUV K A H, g u = α • u := by
      intro u hu hu0 α hα
      obtain ⟨w0, hw0⟩ : ∃ w0, H u w0 ≠ 0 := by by_contra h; push Not at h; exact hu (hH.nondeg u h)
      set f0 := (H u w0)⁻¹ • w0
      have huf0 : H u f0 = 1 := by simp only [f0, hH.smul_right, inv_mul_cancel₀ hw0]
      have hf0u : H f0 u = 1 := by rw [hH.herm_symm, huf0, map_one]
      obtain ⟨lam, hlam⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 (-H f0 f0) (by rw [map_neg, ← hH.herm_symm])
      let f₁ := f0 + lam • u
      have hf₁0 : H f₁ f₁ = 0 := by
        simp only [f₁, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
          hu0, huf0, hf0u, mul_zero, add_zero, mul_one]; linear_combination hlam
      have huf₁ : H u f₁ = 1 := by simp only [f₁, hH.add_right, hH.smul_right, hu0, mul_zero, add_zero, huf0]
      obtain ⟨e₂, f₂, he₂S, hf₂S, he₂0, hf₂0, hef₂⟩ :=
        c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH {u, f₁}
          (by have := Finset.card_insert_le u {f₁}; simp at this; omega)
      exact (c2_su_mem_of_hyp_block σ₀ hσ_inv H hH hu0 hf₁0 huf₁ he₂0 hf₂0 hef₂
        (he₂S u (by simp)) (hf₂S u (by simp)) (he₂S f₁ (by simp)) (hf₂S f₁ (by simp))).1 α hα
    have hcase2 : ∀ (u v : A), u ≠ 0 → H u u = 0 → v ≠ 0 → H v v = 0 → H u v ≠ 0 → ∃ g ∈ SUV K A H, g u = v := by
      intro u v hu hu0 hv hv0 huv
      let v' := (H u v)⁻¹ • v
      have hv'0 : H v' v' = 0 := by rw [hH.smul_left, hH.smul_right, hv0, mul_zero, mul_zero]
      have huv' : H u v' = 1 := by rw [hH.smul_right, inv_mul_cancel₀ huv]
      obtain ⟨e₂, f₂, he₂S, hf₂S, he₂0, hf₂0, hef₂⟩ :=
        c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH {u, v'}
          (by have := Finset.card_insert_le u {v'}; simp at this; omega)
      obtain ⟨g₁, hg₁, hg₁u⟩ := (c2_su_mem_of_hyp_block σ₀ hσ_inv H hH hu0 hv'0 huv' he₂0 hf₂0 hef₂
        (he₂S u (by simp)) (hf₂S u (by simp)) (he₂S v' (by simp)) (hf₂S v' (by simp))).2
      obtain ⟨g₂, hg₂, hg₂v'⟩ := hcase1 v' (fun h => hv ((smul_eq_zero.1 h).resolve_left (inv_ne_zero huv))) hv'0 (H u v) huv
      refine ⟨g₂ * g₁, (SUV K A H).mul_mem hg₂ hg₁, ?_⟩
      rw [Perm.mul_apply, hg₁u, hg₂v', smul_smul, mul_inv_cancel₀ huv, one_smul]
    intro u hu v hv
    by_cases huv : H u v ≠ 0
    · exact hcase2 u v hu.1 hu.2 hv.1 hv.2 huv
    · push Not at huv
      by_cases hdep : ∃ α : K, v = α • u
      · obtain ⟨α, rfl⟩ := hdep
        exact hcase1 u hu.1 hu.2 α fun h0 => hv.1 (by simp [h0])
      · let ev2 : A →ₗ[K] K × K :=
          { toFun := fun z => (H u z, H v z)
            map_add' := fun x y => Prod.ext (hH.add_right u x y) (hH.add_right v x y)
            map_smul' := fun c x => Prod.ext (hH.smul_right u c x) (hH.smul_right v c x) }
        have hsurj2 : Function.Surjective ev2 := by
          rw [← LinearMap.range_eq_top]
          by_contra hne
          obtain ⟨ψ, hψ_ne, hψ_ker⟩ := ev2.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
          let c₁ := ψ (1, 0); let c₂ := ψ (0, 1)
          have hnz : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
            by_contra h0; push Not at h0
            apply hψ_ne; apply LinearMap.ext; rintro ⟨a, b⟩
            have : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
            rw [this, map_add, map_smul, map_smul]; simp [c₁, c₂, h0.1, h0.2]
          have hlin : σ₀.symm c₁ • u + σ₀.symm c₂ • v = 0 := hH.nondeg _ fun z => by
            rw [hH.add_left, hH.smul_left, hH.smul_left, σ₀.apply_symm_apply, σ₀.apply_symm_apply]
            have h1 : ψ (ev2 z) = 0 := hψ_ker (LinearMap.mem_range_self ev2 z)
            have h2 : ev2 z = H u z • (1, 0) + H v z • (0, 1) := by ext <;> simp [ev2]
            rw [h2, map_add, map_smul, map_smul] at h1
            simpa [c₁, c₂, mul_comm] using h1
          rcases hnz with hc₁ | hc₂
          · have hc₂' : c₂ ≠ 0 := fun h0 => by
              rw [h0, map_zero, zero_smul, add_zero] at hlin
              exact hu.1 ((smul_eq_zero.1 hlin).resolve_left ((map_ne_zero σ₀.symm).2 hc₁))
            have h1 := eq_neg_of_add_eq_zero_right hlin
            have h2 := congrArg ((σ₀.symm c₂)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero σ₀.symm).2 hc₂'), one_smul, smul_neg, smul_smul, ← neg_smul] at h2
            exact hdep ⟨_, h2⟩
          · have h1 := eq_neg_of_add_eq_zero_right hlin
            have h2 := congrArg ((σ₀.symm c₂)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero σ₀.symm).2 hc₂), one_smul, smul_neg, smul_smul, ← neg_smul] at h2
            exact hdep ⟨_, h2⟩
        obtain ⟨z, hz⟩ := hsurj2 (1, 1)
        have huz : H u z = 1 := congrArg Prod.fst hz
        have hvz : H v z = 1 := congrArg Prod.snd hz
        have hzu : H z u = 1 := by rw [hH.herm_symm, huz, map_one]
        obtain ⟨lam, hlam⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 (-H z z) (by rw [map_neg, ← hH.herm_symm])
        let w := z + lam • u
        have hw0 : H w w = 0 := by
          rw [hH.add_left, hH.add_right, hH.add_right, hH.smul_left, hH.smul_right, hH.smul_left, hH.smul_right,
            hu.2, huz, hzu, mul_zero, mul_zero, add_zero, mul_one, mul_one]; linear_combination hlam
        have huw : H u w = 1 := by rw [hH.add_right, hH.smul_right, hu.2, mul_zero, add_zero, huz]
        have hvw : H v w = 1 := by
          have hvu : H v u = 0 := by rw [hH.herm_symm, huv, map_zero]
          rw [hH.add_right, hH.smul_right, hvu, mul_zero, add_zero, hvz]
        have hw_nz : w ≠ 0 := fun h => one_ne_zero (by rw [h, hH.zero_right] at huw; exact huw.symm)
        have hwu : H w v ≠ 0 := by rw [hH.herm_symm, hvw, map_one]; exact one_ne_zero
        obtain ⟨g₁, hg₁, hg₁u⟩ := hcase2 u w hu.1 hu.2 hw_nz hw0 (by rw [huw]; exact one_ne_zero)
        obtain ⟨g₂, hg₂, hg₂w⟩ := hcase2 w v hw_nz hw0 hv.1 hv.2 hwu
        exact ⟨g₂ * g₁, (SUV K A H).mul_mem hg₂ hg₁, by rw [Perm.mul_apply, hg₁u, hg₂w]⟩
  · intro a ha
    by_cases ha0 : H a a = 0
    · exact Or.inl ⟨ha, ha0⟩
    · right
      obtain ⟨e, f, heS, hfS, he0, hf0, hef1⟩ :=
        c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH {a} (by simp; omega)
      have hae : H a e = 0 := heS a (by simp)
      have haf : H a f = 0 := hfS a (by simp)
      have hea : H e a = 0 := by rw [hH.herm_symm, hae, map_zero]
      have hfa : H f a = 0 := by rw [hH.herm_symm, haf, map_zero]
      have hfe1 : H f e = 1 := by rw [hH.herm_symm, hef1, map_one]
      obtain ⟨c, hc⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 1 (map_one σ₀)
      have hfix : σ₀ (-(σ₀ c * c * H a a)) = -(σ₀ c * c * H a a) := by
        have hσ2 : σ₀ (σ₀ c) = c := by have := σ₀.apply_symm_apply c; rwa [hσ_inv] at this
        rw [map_neg, map_mul, map_mul, hσ2, ← hH.herm_symm]; ring
      obtain ⟨d, hd⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 _ hfix
      let v₁ : A := c • a + d • e + f
      let v₂ : A := a - v₁
      have hv₁_iso : H v₁ v₁ = 0 := by
        simp only [v₁, hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
          hae, haf, hea, hfa, he0, hf0, hef1, hfe1, mul_zero, add_zero, zero_add, mul_one]
        linear_combination hd
      have hv₂_eq : v₂ = (1 - c) • a + (-d) • e + (-1 : K) • f := by
        simp only [v₂, v₁, sub_smul, one_smul, neg_smul]; abel
      have hv₂_iso : H v₂ v₂ = 0 := by
        rw [hv₂_eq]
        simp only [hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
          hae, haf, hea, hfa, he0, hf0, hef1, hfe1, mul_zero, add_zero, zero_add, mul_one,
          map_sub, map_one, map_neg]
        have hc3 : (1 - σ₀ c) * (1 - c) = σ₀ c * c := by linear_combination -hc
        linear_combination H a a * hc3 + hd
      have hv₁_nz : v₁ ≠ 0 := fun h0 => one_ne_zero (by
        have := congrArg (H e) h0
        simp only [v₁, hH.add_right, hH.smul_right, hea, he0, hef1, hH.zero_right, mul_zero, zero_add] at this
        exact this)
      have hv₂_nz : v₂ ≠ 0 := fun h0 => one_ne_zero (by
        have := congrArg (H e) h0; rw [hv₂_eq] at this
        simp only [hH.add_right, hH.smul_right, hea, he0, hef1, hH.zero_right, mul_zero, zero_add, mul_one] at this
        exact neg_eq_zero.1 this)
      exact ⟨v₁, ⟨hv₁_nz, hv₁_iso⟩, v₂, ⟨hv₂_nz, hv₂_iso⟩, add_sub_cancel _ _⟩
  · obtain ⟨e, f, _, _, he0, hf0, hef1⟩ := c2_herm_hyp_in_perp hdQ hf σ₀ hσ_inv hσ_ne H hH ∅ (by simp; omega)
    have hfe1 : H f e = 1 := by rw [hH.herm_symm, hef1, map_one]
    let W' : Submodule K A :=
      { carrier := {w : A | H e w = 0 ∧ H f w = 0}
        zero_mem' := ⟨hH.zero_right e, hH.zero_right f⟩
        add_mem' := fun ha hb => ⟨by rw [hH.add_right, ha.1, hb.1, add_zero], by rw [hH.add_right, ha.2, hb.2, add_zero]⟩
        smul_mem' := fun c _ ha => ⟨by rw [hH.smul_right, ha.1, mul_zero], by rw [hH.smul_right, ha.2, mul_zero]⟩ }
    let ev : A →ₗ[K] K × K :=
      { toFun := fun w => (H e w, H f w)
        map_add' := fun u v => Prod.ext (hH.add_right e u v) (hH.add_right f u v)
        map_smul' := fun c u => Prod.ext (hH.smul_right e c u) (hH.smul_right f c u) }
    have hW'_dim : a₀ - 2 ≤ Module.finrank K W' := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ev
      rw [Module.finrank_fin_fun, show LinearMap.ker ev = W' by ext w; simp [W', ev]] at h1
      have h2 : Module.finrank K (LinearMap.range ev) ≤ 2 :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_prod, Module.finrank_self])
      omega
    have hα_ex : ∀ x : W', ∃ α : K, H (α • e + f + x.1) (α • e + f + x.1) = 0 := fun x => by
      obtain ⟨t, ht⟩ := (c2_herm_trace_surj hdQ hf σ₀ hσ_inv hσ_ne).1 (-H x.1 x.1) (by rw [map_neg, ← hH.herm_symm])
      refine ⟨t, ?_⟩
      have hxe : H x.1 e = 0 := by rw [hH.herm_symm, x.2.1, map_zero]
      have hxf : H x.1 f = 0 := by rw [hH.herm_symm, x.2.2, map_zero]
      simp only [hH.add_left, hH.add_right, hH.smul_left, hH.smul_right,
        he0, hf0, hef1, hfe1, x.2.1, x.2.2, hxe, hxf, mul_zero, add_zero, zero_add, mul_one]
      linear_combination ht
    let mkV : W' → {v : A // v ≠ 0 ∧ H v v = 0} := fun x =>
      ⟨(hα_ex x).choose • e + f + x.1,
        ⟨fun h0 => one_ne_zero (by
          have := congrArg (H e) h0
          simp only [hH.add_right, hH.smul_right, he0, hef1, x.2.1, hH.zero_right, mul_zero, zero_add, add_zero] at this
          exact this), (hα_ex x).choose_spec⟩⟩
    have hmk_inj : Function.Injective mkV := fun x₁ x₂ h => by
      have hv := congrArg Subtype.val h
      dsimp only [mkV] at hv
      generalize (hα_ex x₁).choose = α₁ at hv
      generalize (hα_ex x₂).choose = α₂ at hv
      have hα := congrArg (H f) hv
      simp only [hH.add_right, hH.smul_right, hfe1, hf0, x₁.2.2, x₂.2.2, mul_zero, mul_one, add_zero] at hα
      exact Subtype.ext (by rw [hα] at hv; exact add_left_cancel hv)
    have hle := Nat.card_le_card_of_injective mkV hmk_inj
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := W'), hQcard] at hle
    exact (Nat.pow_le_pow_right (by rw [hQ_eq]; nlinarith) hW'_dim).trans hle
  · intro v₁ hv₁ v₂ hv₂ _
    have hc := hSA_count {v₁, v₂} (by have := Finset.card_insert_le v₁ {v₂}; simp at this; omega)
    let T := {v : A // (∀ s ∈ ({v₁, v₂} : Finset A), H s v = 0) ∧ H v v = 0 ∧ v ≠ 0}
    let bad : Finset T := Finset.univ.filter fun x => x.1 = v₁ ∨ x.1 = v₂
    have hbad_le : bad.card ≤ 2 := by
      have hsub : bad.image Subtype.val ⊆ {v₁, v₂} := fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
        simpa using (Finset.mem_filter.1 hy).2
      rw [← Finset.card_image_of_injective bad Subtype.val_injective]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    let good : Finset T := Finset.univ \ bad
    have hgood_ge : (p ^ dQ) ^ (a₀ - 4) ≤ good.card := by
      have h1 : good.card + bad.card = Fintype.card T := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad); simpa [good] using this
      change (p ^ dQ) ^ (a₀ - 4) + 2 ≤ Nat.card T at hc
      rw [Nat.card_eq_fintype_card] at hc; omega
    refine hgood_ge.trans ?_
    rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
    let Target := {v : A // (v ≠ 0 ∧ H v v = 0) ∧ (v - v₁ ≠ 0 ∧ H (v - v₁) (v - v₁) = 0) ∧
      (v - v₂ ≠ 0 ∧ H (v - v₂) (v - v₂) = 0)}
    let fEmb : good → Target := fun x => ⟨x.1.1, by
      have hx := x.1.2
      have hnb : x.1.1 ≠ v₁ ∧ x.1.1 ≠ v₂ := by
        have := (Finset.mem_sdiff.1 x.2).2
        simpa [bad, not_or] using this
      have hv₁x : H v₁ x.1.1 = 0 := hx.1 v₁ (by simp)
      have hv₂x : H v₂ x.1.1 = 0 := hx.1 v₂ (by simp)
      have hxv₁ : H x.1.1 v₁ = 0 := by rw [hH.herm_symm, hv₁x, map_zero]
      have hxv₂ : H x.1.1 v₂ = 0 := by rw [hH.herm_symm, hv₂x, map_zero]
      refine ⟨⟨hx.2.2, hx.2.1⟩, ⟨sub_ne_zero.2 hnb.1, ?_⟩, ⟨sub_ne_zero.2 hnb.2, ?_⟩⟩
      · simp only [sub_eq_add_neg, hH.add_left, hH.add_right, hH.neg_left, hH.neg_right,
          hx.2.1, hv₁.2, hv₁x, hxv₁]; ring
      · simp only [sub_eq_add_neg, hH.add_left, hH.add_right, hH.neg_left, hH.neg_right,
          hx.2.1, hv₂.2, hv₂x, hxv₂]; ring⟩
    exact Fintype.card_le_of_injective fEmb (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : Target => z.1) h)))

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
