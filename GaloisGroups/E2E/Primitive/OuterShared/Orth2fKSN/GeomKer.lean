/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomKerFourier

/-!
# Theorem 3.2 Induction Kernel for `M_proj(1_{S_out})` (`m₀ ≥ 3`)

Completes Theorem 3.2(1)–(2) for the concrete `mProjKSNMatrix`:
computes the Gram matrix `Φ₀ * E_θ * Φ₀ᵀ`, proves `ker(Φ₀|_R) = liftWTheta(R')`,
identifies `M_proj(1_{S_out})|_{S_out}` with `-C_{Q=0} ∘ Φ₀`, and shows
`M_proj(1_{S_out})(y) + 1_{S_out} z ∈ V_S` implies `y = liftWTheta y'` and `z = liftVS z'`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section GramAndKernel

private lemma dotProduct_mulVec_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℂ) (M : Matrix ι κ ℂ) (b : κ → ℂ) :
    a ⬝ᵥ (M *ᵥ b) = (Mᵀ *ᵥ a) ⬝ᵥ b := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
  {instF : Field (F2qCarrier inp.ops)} {hF : instF = F2qOps.toField inp.ops hv.hops}
  [CharP (F2qCarrier inp.ops) 2]

/-- Map `y : Fin N₁ → ℂ` to `V' → ℂ` by summing over `n1OutVec b u` (`b ∈ F^×`). -/
noncomputable def phi0Mat (d : HypSplitData inp hv hF) :
    Matrix (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
      (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ :=
  fun u w => if ∃ b : {b : F2qCarrier inp.ops // b ≠ 0}, w = d.n1OutVec b u then 1 else 0

theorem phi0Mat_mulVec_apply (d : HypSplitData inp hv hF)
    (y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (phi0Mat d *ᵥ y) u = ∑ b : {b : F2qCarrier inp.ops // b ≠ 0}, y (d.n1OutVec b u) := by
  simp only [Matrix.mulVec, dotProduct, phi0Mat, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun w => ∃ b : {b : F2qCarrier inp.ops // b ≠ 0}, w = d.n1OutVec b u)]
  have himg : (Finset.univ.filter fun w =>
        ∃ b : {b : F2qCarrier inp.ops // b ≠ 0}, w = d.n1OutVec b u) =
      Finset.univ.image (fun b : {b : F2qCarrier inp.ops // b ≠ 0} => d.n1OutVec b u) := by
    ext w; simp [eq_comm]
  rw [himg, Finset.sum_image]
  intro b₁ _ b₂ _ h
  have hv_eq := congrArg (n1VecAt inp) h
  rw [d.n1OutVec_vec, d.n1OutVec_vec] at hv_eq
  exact Subtype.ext (d.hypUnsplit_inj hv_eq).2.1

theorem phi0Mat_transpose_mulVec_apply (d : HypSplitData inp hv hF)
    (f : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    ((phi0Mat d)ᵀ *ᵥ f) w =
      ∑ u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        (if ∃ b : {b : F2qCarrier inp.ops // b ≠ 0}, w = d.n1OutVec b u then f u else 0) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, phi0Mat, ite_mul, one_mul, zero_mul]

private theorem n1OutVec_B_eq (d : HypSplitData inp hv hF)
    (b₁ b₂ : {b : F2qCarrier inp.ops // b ≠ 0})
    (u v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.qs.B (n1VecAt inp (d.n1OutVec b₁ u)) (n1VecAt inp (d.n1OutVec b₂ v)) =
      let r := b₂.1⁻¹ * b₁.1
      (r⁻¹ + r) + r * (b₂.1 ^ 2 * d.qs'.Q (u + v)) := by
  rw [d.n1OutVec_vec, d.n1OutVec_vec, d.hypUnsplit_B, d.qs'.B_smul_left, d.qs'.B_smul_right]
  have hb₁ : b₁.1 ≠ 0 := b₁.2
  have hb₂ : b₂.1 ≠ 0 := b₂.2
  have hB_uv : d.qs'.B u v = d.qs'.Q u + d.qs'.Q v + d.qs'.Q (u + v) := by
    have hp := d.qs'.polar u v
    calc d.qs'.B u v = d.qs'.B u v + (d.qs'.Q u + d.qs'.Q u) + (d.qs'.Q v + d.qs'.Q v) := by
          simp_rw [CharTwo.add_self_eq_zero, add_zero]
      _ = d.qs'.Q u + d.qs'.Q v + (d.qs'.Q u + d.qs'.Q v + d.qs'.B u v) := by ring
      _ = d.qs'.Q u + d.qs'.Q v + d.qs'.Q (u + v) := by rw [hp]
  rw [hB_uv]
  have h1 : (b₁.1⁻¹ + b₁.1 * d.qs'.Q u) * b₂.1 + (b₂.1⁻¹ + b₂.1 * d.qs'.Q v) * b₁.1 +
      b₁.1 * (b₂.1 * (d.qs'.Q u + d.qs'.Q v + d.qs'.Q (u + v))) =
      (b₂.1 * b₁.1⁻¹ + b₁.1 * b₂.1⁻¹) +
        b₁.1 * b₂.1 * (d.qs'.Q u + d.qs'.Q u + (d.qs'.Q v + d.qs'.Q v) + d.qs'.Q (u + v)) := by
    ring
  rw [h1]
  simp_rw [CharTwo.add_self_eq_zero, zero_add]
  have hr : (b₂.1⁻¹ * b₁.1)⁻¹ = b₁.1⁻¹ * b₂.1 := by rw [mul_inv, inv_inv, mul_comm]
  rw [hr]
  field_simp [hb₁, hb₂]

theorem thm32_Phi_gram_eq (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    phi0Mat d * eThetaCMat inp α * (phi0Mat d)ᵀ =
      (((inp.q : ℂ) - 1) * (inp.q : ℂ) ^ (inp.m₀ - 1)) • (1 : Matrix _ _ ℂ) -
        ((inp.q : ℂ) * (inp.ε : ℂ)) • cQ0Mat d +
        (inp.ε : ℂ) • Matrix.of (fun _ _ => (1 : ℂ)) := by
  have hQ_zero : d.qs'.Q 0 = 0 := by simpa using d.qs'.Q_smul 0 0
  ext u v
  have hentry_sum : (phi0Mat d * eThetaCMat inp α * (phi0Mat d)ᵀ) u v =
      ∑ b₂ : {b : F2qCarrier inp.ops // b ≠ 0},
        ∑ b₁ : {b : F2qCarrier inp.ops // b ≠ 0},
          eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b₂ v) := by
    rw [Matrix.mul_apply]
    have hinner : ∀ w₂, (phi0Mat d * eThetaCMat inp α) u w₂ =
        ∑ b₁ : {b : F2qCarrier inp.ops // b ≠ 0}, eThetaCMat inp α (d.n1OutVec b₁ u) w₂ := fun w₂ => by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        phi0Mat_mulVec_apply d (fun w₁ => eThetaCMat inp α w₁ w₂) u
    simp_rw [hinner, Matrix.transpose_apply, mul_comm _ (phi0Mat d v _)]
    simpa [Matrix.mulVec, dotProduct] using
      phi0Mat_mulVec_apply d (fun w₂ => ∑ b₁ : {b : F2qCarrier inp.ops // b ≠ 0},
        eThetaCMat inp α (d.n1OutVec b₁ u) w₂) v
  rw [hentry_sum]
  have hnz_card : ((Finset.univ : Finset {b : F2qCarrier inp.ops // b ≠ 0}).card : ℂ) =
      (inp.q : ℂ) - 1 := by
    have h1 : (Finset.univ : Finset {b : F2qCarrier inp.ops // b ≠ 0}).card = inp.q - 1 := by
      have hcomp := Finset.card_filter_add_card_filter_not
        (fun b : F2qCarrier inp.ops => b ≠ 0) (s := Finset.univ)
      have h0 : (Finset.univ.filter fun b : F2qCarrier inp.ops => ¬ b ≠ 0).card = 1 := by
        rw [show (Finset.univ.filter fun b : F2qCarrier inp.ops => ¬ b ≠ 0) = {0} from by
          ext b; simp]
        simp
      rw [Finset.card_univ, Fintype.card_subtype]
      rw [h0, Finset.card_univ, f2qCarrier_card] at hcomp
      omega
    rw [h1, Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
  have hdiag_b : ∀ b : {b : F2qCarrier inp.ops // b ≠ 0},
      (∑ b₁ : {b₁ : F2qCarrier inp.ops // b₁ ≠ 0},
        eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b v)) =
        ∑ r : {r : F2qCarrier inp.ops // r ≠ 0},
          eThetaCMat inp α (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u) (d.n1OutVec b v) :=
    fun b => by
      let hbij : {r : F2qCarrier inp.ops // r ≠ 0} ≃ {b₁ : F2qCarrier inp.ops // b₁ ≠ 0} :=
        { toFun := fun r => ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩
          invFun := fun b₁ => ⟨b₁.1 * b.1⁻¹, mul_ne_zero b₁.2 (inv_ne_zero b.2)⟩
          left_inv := fun r => Subtype.ext (by simp [mul_assoc, mul_inv_cancel₀ b.2])
          right_inv := fun b₁ => Subtype.ext (by simp [mul_assoc, inv_mul_cancel₀ b.2]) }
      exact (Fintype.sum_equiv hbij _ _ fun _ => rfl).symm
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, cQ0Mat,
    Matrix.of_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, show u + u = 0 from by funext k; dsimp; exact CharTwo.add_self_eq_zero _,
      if_pos hQ_zero, mul_one, mul_one, mul_one]
    have hinner : ∀ b : {b : F2qCarrier inp.ops // b ≠ 0},
        (∑ b₁ : {b₁ : F2qCarrier inp.ops // b₁ ≠ 0},
          eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b u)) =
          (inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ) := fun b => by
      rw [hdiag_b b, ← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}))]
      have h1 : eThetaCMat inp α (d.n1OutVec ⟨1 * b.1, mul_ne_zero one_ne_zero b.2⟩ u)
          (d.n1OutVec b u) = (inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ) := by
        have heq : d.n1OutVec ⟨1 * b.1, mul_ne_zero one_ne_zero b.2⟩ u = d.n1OutVec b u := by
          congr 1; exact Subtype.ext (one_mul _)
        rw [heq, buildEThetaInt_entry_eq hv hF hp₀ hα, if_pos rfl]
      have hrest : (∑ r ∈ Finset.univ.erase
            (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}),
          eThetaCMat inp α (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u) (d.n1OutVec b u)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : r.1 ≠ 1 := fun h1' => (Finset.ne_of_mem_erase hr) (Subtype.ext h1')
        have hne : d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u ≠ d.n1OutVec b u := fun h => by
          have hv_eq := congrArg (n1VecAt inp) h
          rw [d.n1OutVec_vec, d.n1OutVec_vec] at hv_eq
          have hrb := (d.hypUnsplit_inj hv_eq).2.1
          dsimp only at hrb
          apply hr1
          calc r.1 = (r.1 * b.1) * b.1⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ b.2, mul_one]
            _ = b.1 * b.1⁻¹ := by rw [hrb]
            _ = 1 := mul_inv_cancel₀ b.2
        rw [buildEThetaInt_entry_eq hv hF hp₀ hα, if_neg hne]
        change eThetaVal inp hv α hF (d.qs.B
          (n1VecAt inp (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u))
          (n1VecAt inp (d.n1OutVec b u))) = 0
        rw [n1OutVec_B_eq]; dsimp only
        have hQ0 : d.qs'.Q (u + u) = 0 := by
          rw [show u + u = 0 from by funext k; dsimp; exact CharTwo.add_self_eq_zero _]; exact hQ_zero
        have hr_id : b.1⁻¹ * (r.1 * b.1) = r.1 := by
          rw [mul_comm r.1 b.1, ← mul_assoc, inv_mul_cancel₀ b.2, one_mul]
        rw [hQ0, mul_zero, mul_zero, add_zero, hr_id]
        exact eThetaVal_add_inv_eq_zero hv hF α r.2 hr1
      rw [h1, hrest, add_zero]
    simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, hnz_card]
    ring
  · rw [if_neg huv, mul_zero, zero_sub, mul_one]
    have hne_all : ∀ b₁ b₂ : {b : F2qCarrier inp.ops // b ≠ 0},
        d.n1OutVec b₁ u ≠ d.n1OutVec b₂ v := fun b₁ b₂ h => by
      have hv_eq := congrArg (n1VecAt inp) h
      rw [d.n1OutVec_vec, d.n1OutVec_vec] at hv_eq
      obtain ⟨_, hb_eq, hu_eq⟩ := d.hypUnsplit_inj hv_eq
      apply huv
      calc u = b₁.1⁻¹ • (b₁.1 • u) := by rw [smul_smul, inv_mul_cancel₀ b₁.2, one_smul]
        _ = b₂.1⁻¹ • (b₂.1 • v) := by rw [hu_eq, hb_eq]
        _ = v := by rw [smul_smul, inv_mul_cancel₀ b₂.2, one_smul]
    by_cases hQ : d.qs'.Q (u + v) = 0
    · rw [if_pos hQ, mul_one]
      have hinner : ∀ b : {b : F2qCarrier inp.ops // b ≠ 0},
          (∑ b₁ : {b₁ : F2qCarrier inp.ops // b₁ ≠ 0},
            eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b v)) = -(inp.ε : ℂ) := fun b => by
        rw [hdiag_b b, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}))]
        have h1 : eThetaCMat inp α (d.n1OutVec ⟨1 * b.1, mul_ne_zero one_ne_zero b.2⟩ u)
            (d.n1OutVec b v) = -(inp.ε : ℂ) := by
          rw [buildEThetaInt_entry_eq hv hF hp₀ hα, if_neg (hne_all _ _)]
          change eThetaVal inp hv α hF (d.qs.B
            (n1VecAt inp (d.n1OutVec ⟨1 * b.1, mul_ne_zero one_ne_zero b.2⟩ u))
            (n1VecAt inp (d.n1OutVec b v))) = -(inp.ε : ℂ)
          rw [n1OutVec_B_eq]; dsimp only
          rw [hQ, mul_zero, mul_zero, add_zero,
            show b.1⁻¹ * (1 * b.1) = (1 : F2qCarrier inp.ops) from by
              rw [one_mul, inv_mul_cancel₀ b.2], inv_one, CharTwo.add_self_eq_zero,
            eThetaVal_zero_eq]
        have hrest : (∑ r ∈ Finset.univ.erase
              (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}),
            eThetaCMat inp α (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u) (d.n1OutVec b v)) = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr1 : r.1 ≠ 1 := fun h1' => (Finset.ne_of_mem_erase hr) (Subtype.ext h1')
          rw [buildEThetaInt_entry_eq hv hF hp₀ hα, if_neg (hne_all _ _)]
          change eThetaVal inp hv α hF (d.qs.B
            (n1VecAt inp (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u))
            (n1VecAt inp (d.n1OutVec b v))) = 0
          rw [n1OutVec_B_eq]; dsimp only
          rw [hQ, mul_zero, mul_zero, add_zero,
            show b.1⁻¹ * (r.1 * b.1) = r.1 from by
              rw [mul_comm r.1 b.1, ← mul_assoc, inv_mul_cancel₀ b.2, one_mul]]
          exact eThetaVal_add_inv_eq_zero hv hF α r.2 hr1
        rw [h1, hrest, add_zero]
      simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, hnz_card]
      ring
    · rw [if_neg hQ, mul_zero]; simp only [neg_zero, zero_add]
      have hswap : (∑ b : {b : F2qCarrier inp.ops // b ≠ 0},
          ∑ b₁ : {b₁ : F2qCarrier inp.ops // b₁ ≠ 0},
            eThetaCMat inp α (d.n1OutVec b₁ u) (d.n1OutVec b v)) =
          ∑ r : {r : F2qCarrier inp.ops // r ≠ 0},
            ∑ b : {b : F2qCarrier inp.ops // b ≠ 0},
              eThetaVal inp hv α hF ((r.1⁻¹ + r.1) + r.1 * (b.1 ^ 2 * d.qs'.Q (u + v))) := by
        simp_rw [hdiag_b]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
        rw [buildEThetaInt_entry_eq hv hF hp₀ hα, if_neg (hne_all _ _)]
        change eThetaVal inp hv α hF (d.qs.B
          (n1VecAt inp (d.n1OutVec ⟨r.1 * b.1, mul_ne_zero r.2 b.2⟩ u))
          (n1VecAt inp (d.n1OutVec b v))) = _
        rw [n1OutVec_B_eq, show b.1⁻¹ * (r.1 * b.1) = r.1 from by
          rw [mul_comm r.1 b.1, ← mul_assoc, inv_mul_cancel₀ b.2, one_mul]]
      rw [hswap]
      have hinner_r : ∀ r : {r : F2qCarrier inp.ops // r ≠ 0},
          (∑ b : {b : F2qCarrier inp.ops // b ≠ 0},
            eThetaVal inp hv α hF ((r.1⁻¹ + r.1) + r.1 * (b.1 ^ 2 * d.qs'.Q (u + v)))) =
            -eThetaVal inp hv α hF (r.1⁻¹ + r.1) := fun r => by
        let fBij : F2qCarrier inp.ops → F2qCarrier inp.ops :=
          fun b => (r.1⁻¹ + r.1) + r.1 * (b ^ 2 * d.qs'.Q (u + v))
        let hbij : F2qCarrier inp.ops ≃ F2qCarrier inp.ops :=
          Equiv.ofBijective fBij
            ⟨fun b₁ b₂ h => by
              have h1 : r.1 * (b₁ ^ 2 * d.qs'.Q (u + v)) = r.1 * (b₂ ^ 2 * d.qs'.Q (u + v)) :=
                add_left_cancel h
              have h2 : b₁ ^ 2 = b₂ ^ 2 :=
                mul_right_cancel₀ hQ (mul_left_cancel₀ r.2 h1)
              exact (sq_bijective_char2 (F := F2qCarrier inp.ops)).1 h2,
             fun y => by
              obtain ⟨b, hb⟩ := (sq_bijective_char2 (F := F2qCarrier inp.ops)).2
                ((r.1⁻¹ * (y + (r.1⁻¹ + r.1))) * (d.qs'.Q (u + v))⁻¹)
              dsimp only at hb
              refine ⟨b, ?_⟩
              dsimp only [fBij]
              rw [hb, mul_assoc, inv_mul_cancel₀ hQ, mul_one, ← mul_assoc, mul_inv_cancel₀ r.2,
                one_mul]
              rw [add_comm y (r.1⁻¹ + r.1), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
        have hfull : (∑ b : F2qCarrier inp.ops, eThetaVal inp hv α hF (fBij b)) = 0 := by
          rw [Fintype.sum_equiv hbij (fun b => eThetaVal inp hv α hF (fBij b))
            (eThetaVal inp hv α hF) fun _ => rfl]
          exact eVal_sum_eq_zero hv hF hp₀ hα
        have hsplit : (∑ b : F2qCarrier inp.ops, eThetaVal inp hv α hF (fBij b)) =
            eThetaVal inp hv α hF (r.1⁻¹ + r.1) +
              ∑ b : {b : F2qCarrier inp.ops // b ≠ 0}, eThetaVal inp hv α hF (fBij b.1) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))]
          congr 1
          · simp [fBij]
          · rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F2qCarrier inp.ops))]
            exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ : F2qCarrier inp.ops => by simp)
              (fun b : ↥(Finset.univ.erase (0 : F2qCarrier inp.ops)) => eThetaVal inp hv α hF (fBij b.1))
              (fun b : {b : F2qCarrier inp.ops // b ≠ 0} => eThetaVal inp hv α hF (fBij b.1))
              fun _ => rfl
        rw [hsplit] at hfull
        exact eq_neg_of_add_eq_zero_right hfull
      simp_rw [hinner_r]
      rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}))]
      have h1 : -eThetaVal inp hv α hF (((⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}).1)⁻¹ + 1) =
          (inp.ε : ℂ) := by
        simp only [inv_one, CharTwo.add_self_eq_zero, eThetaVal_zero_eq, neg_neg]
      have hrest : (∑ r ∈ Finset.univ.erase
            (⟨1, one_ne_zero⟩ : {r : F2qCarrier inp.ops // r ≠ 0}),
          -eThetaVal inp hv α hF (r.1⁻¹ + r.1)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : r.1 ≠ 1 := fun h => (Finset.ne_of_mem_erase hr) (Subtype.ext h)
        rw [eThetaVal_add_inv_eq_zero hv hF α r.2 hr1, neg_zero]
      rw [h1, hrest, add_zero]

theorem thm32_Phi_gram_mulVec_chiV' (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (phi0Mat d * eThetaCMat inp α * (phi0Mat d)ᵀ) *ᵥ chiV' d a =
      if a = 0 ∨ d.qs'.Q a = 0 then 0 else ((inp.q : ℂ) ^ inp.m₀) • chiV' d a := by
  have hsmul_mv : ∀ (c : ℂ)
      (M : Matrix (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) ℂ)
      (v : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ),
      (c • M) *ᵥ v = c • (M *ᵥ v) := fun c M v => by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [thm32_Phi_gram_eq d hm3 hp₀ hα, Matrix.add_mulVec, Matrix.sub_mulVec,
    hsmul_mv, hsmul_mv, hsmul_mv, Matrix.one_mulVec, cQ0Mat_mulVec_chiV' d hm3 a]
  have hJ : Matrix.of (fun _ _ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops => (1 : ℂ)) *ᵥ
      chiV' d a =
      if a = 0 then ((inp.q : ℂ) ^ (2 * inp.m₀ - 2)) • chiV' d a else 0 := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul]
    by_cases ha0 : a = 0
    · subst ha0
      simp_rw [chiV'_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, f2qCarrier_card, nsmul_eq_mul, mul_one]
      simp [Nat.cast_pow, show 2 * (inp.m₀ - 1) = 2 * inp.m₀ - 2 from by omega, chiV'_zero_left]
    · rw [if_neg ha0, Pi.zero_apply, chiV'_sum_eq_zero d hm3 ha0]
  rw [hJ]
  have hpow1 : (inp.q : ℂ) ^ (2 * inp.m₀ - 2) =
      (inp.q : ℂ) * (inp.q : ℂ) ^ (2 * inp.m₀ - 3) := by
    rw [← pow_succ']; congr 1; omega
  have hpow2 : (inp.q : ℂ) ^ (inp.m₀ - 1) =
      (inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) := by
    rw [← pow_succ']; congr 1; omega
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_pos rfl, if_pos (Or.inl rfl)]
    simp only [cQ0Eig, ite_true]
    ext u; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [hpow1, hpow2]
    rcases hv.hε with hε | hε <;> rw [hε] <;> ring
  · by_cases haQ : d.qs'.Q a = 0
    · rw [if_neg ha0, smul_zero, add_zero, if_pos (Or.inr haQ)]
      simp only [cQ0Eig, if_neg ha0, if_pos haQ]
      ext u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hpow2]
      rcases hv.hε with hε | hε <;> rw [hε] <;> ring
    · have hnot : ¬ (a = 0 ∨ d.qs'.Q a = 0) := fun h => h.elim ha0 haQ
      rw [if_neg ha0, smul_zero, add_zero, if_neg hnot]
      simp only [cQ0Eig, if_neg ha0, if_neg haQ]
      ext u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hpow3 : (inp.q : ℂ) ^ inp.m₀ = (inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow3, hpow2]
      rcases hv.hε with hε | hε <;> rw [hε] <;> ring

private theorem eTheta_real_vec_norm_zero
    {v : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hv_real : ∀ w, star (v w) = v w) (hnorm : v ⬝ᵥ v = 0) : v = 0 := by
  have hre : ∑ w, Complex.normSq (v w) = 0 := by
    have h0 : (v ⬝ᵥ v).re = 0 := by rw [hnorm, Complex.zero_re]
    have hsum : (v ⬝ᵥ v) = ∑ w, ((Complex.normSq (v w) : ℝ) : ℂ) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Complex.mul_conj, show (starRingEnd ℂ) (v w) = star (v w) from rfl, hv_real w]
    rw [hsum, Complex.re_sum] at h0
    simpa using h0
  ext w
  have hw0 := Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Complex.normSq_nonneg (v w)) |>.1
    hre w (Finset.mem_univ w)
  exact Complex.normSq_eq_zero.1 hw0

theorem phi0_eTheta_range_fourier_vanish (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin')
    {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (ha : a = 0 ∨ d.qs'.Q a = 0) :
    chiV' d a ⬝ᵥ (phi0Mat d *ᵥ y) = 0 := by
  obtain ⟨u, rfl⟩ := hy
  change chiV' d a ⬝ᵥ (phi0Mat d *ᵥ (eThetaCMat inp α *ᵥ u)) = 0
  let x := (phi0Mat d)ᵀ *ᵥ chiV' d a
  let v := eThetaCMat inp α *ᵥ x
  have hx_real : ∀ w, star (x w) = x w := fun w => by
    change (starRingEnd ℂ) (x w) = x w
    dsimp only [x]
    rw [phi0Mat_transpose_mulVec_apply, map_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    split_ifs
    · simpa using chiV'_real d a _
    · simp
  have hE_real : ∀ w₁ w₂, star (eThetaCMat inp α w₁ w₂) = eThetaCMat inp α w₁ w₂ := fun w₁ w₂ => by
    rw [buildEThetaInt_entry_eq hv hF hp₀ hα]
    split_ifs
    · simp
    · exact eThetaVal_real hv hF hp₀ hα _
  have hv_real : ∀ w, star (v w) = v w := fun w => by
    change (starRingEnd ℂ) (v w) = v w
    dsimp only [v]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun w₂ _ => by
      change (starRingEnd ℂ) (eThetaCMat inp α w w₂) * (starRingEnd ℂ) (x w₂) = _
      have h1 : (starRingEnd ℂ) (eThetaCMat inp α w w₂) = eThetaCMat inp α w w₂ := hE_real w w₂
      have h2 : (starRingEnd ℂ) (x w₂) = x w₂ := hx_real w₂
      rw [h1, h2]
  have hsmul_mv : ∀ (c : ℂ)
      (M : Matrix (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) ℂ)
      (w : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ),
      (c • M) *ᵥ w = c • (M *ᵥ w) := fun c M w => by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hnorm : v ⬝ᵥ v = 0 := by
    have hsymm : (eThetaCMat inp α)ᵀ = eThetaCMat inp α := eThetaCMat_symm hv hp₀ hα
    have hsq := eThetaCMat_sq_eq hv hp₀ hα
    have h1 : v ⬝ᵥ v =
        chiV' d a ⬝ᵥ ((phi0Mat d * (eThetaCMat inp α * eThetaCMat inp α) * (phi0Mat d)ᵀ) *ᵥ
          chiV' d a) := by
      calc v ⬝ᵥ v = (eThetaCMat inp α *ᵥ x) ⬝ᵥ (eThetaCMat inp α *ᵥ x) := rfl
        _ = ((eThetaCMat inp α)ᵀ *ᵥ (eThetaCMat inp α *ᵥ x)) ⬝ᵥ x := by
            rw [dotProduct_mulVec_comm]
        _ = ((eThetaCMat inp α * eThetaCMat inp α) *ᵥ x) ⬝ᵥ x := by
            rw [hsymm, Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ ((eThetaCMat inp α * eThetaCMat inp α) *ᵥ x) := by
            simp only [dotProduct, mul_comm]
        _ = chiV' d a ⬝ᵥ (phi0Mat d *ᵥ ((eThetaCMat inp α * eThetaCMat inp α) *ᵥ
              ((phi0Mat d)ᵀ *ᵥ chiV' d a))) := by
            exact (dotProduct_mulVec_comm (chiV' d a) (phi0Mat d) _).symm
        _ = _ := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hsq, Matrix.mul_smul, Matrix.smul_mul, hsmul_mv,
      thm32_Phi_gram_mulVec_chiV' d hm3 hp₀ hα a, if_pos ha, smul_zero, dotProduct_zero]
  have hv0 : v = 0 := eTheta_real_vec_norm_zero hv_real hnorm
  have hswap : chiV' d a ⬝ᵥ (phi0Mat d *ᵥ (eThetaCMat inp α *ᵥ u)) = v ⬝ᵥ u := by
    have hsymm : (eThetaCMat inp α)ᵀ = eThetaCMat inp α := eThetaCMat_symm hv hp₀ hα
    calc chiV' d a ⬝ᵥ (phi0Mat d *ᵥ (eThetaCMat inp α *ᵥ u))
        = x ⬝ᵥ (eThetaCMat inp α *ᵥ u) := dotProduct_mulVec_comm (chiV' d a) (phi0Mat d) _
      _ = ((eThetaCMat inp α)ᵀ *ᵥ x) ⬝ᵥ u := dotProduct_mulVec_comm x (eThetaCMat inp α) u
      _ = v ⬝ᵥ u := by rw [hsymm]
  rw [hswap, hv0, zero_dotProduct]

private theorem orthD0_sub_eq_Q_ne_zero (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    (orthD0 inp.m₀ inp.q inp.ε).toNat - (orthD0 (inp.m₀ - 1) inp.q inp.ε).toNat =
      Fintype.card {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q a ≠ 0} := by
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  have hQ0_V' : (Nat.card {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0} : ℤ) =
      (inp.q : ℤ) ^ (2 * inp.m₀ - 3) +
        inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
    have h0 := valid_Q0_card hv' hF
    change (Nat.card {v : Fin (2 * d.inp'.m₀) → F2qCarrier d.inp'.ops // _} : ℤ) = _ at h0
    rw [f2qCarrier_card (ops := d.inp'.ops),
      show 2 * d.inp'.m₀ - 1 = 2 * inp.m₀ - 3 from by
        change 2 * (inp.m₀ - 1) - 1 = 2 * inp.m₀ - 3; omega,
      show d.inp'.m₀ - 1 = inp.m₀ - 2 from by
        change (inp.m₀ - 1) - 1 = inp.m₀ - 2; omega] at h0
    exact h0
  have hpart : Fintype.card (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) =
      Fintype.card {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q a = 0} +
      Fintype.card {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q a ≠ 0} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun a => d.qs'.Q a = 0)).symm
  have htot : (Fintype.card (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) : ℤ) =
      (inp.q : ℤ) ^ (2 * inp.m₀ - 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, f2qCarrier_card, Nat.cast_pow]
    congr 1; omega
  have hQ_ne_int : (Fintype.card {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops //
        d.qs'.Q a ≠ 0} : ℤ) =
      (inp.q : ℤ) ^ (2 * inp.m₀ - 2) -
        ((inp.q : ℤ) ^ (2 * inp.m₀ - 3) +
          inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 2)) := by
    have hZ := congrArg (Nat.cast (R := ℤ)) hpart
    rw [Nat.cast_add, htot, ← Nat.card_eq_fintype_card, hQ0_V'] at hZ
    omega
  have hd_mul := orthD0_mul_add_one inp.m₀ inp.q inp.ε hv.hε (by omega)
  have hd'_mul := orthD0_mul_add_one (inp.m₀ - 1) inp.q inp.ε hv.hε (by omega)
  have hq1_pos : (0 : ℤ) < (inp.q : ℤ) + 1 := by omega
  have hdiff_mul : (orthD0 inp.m₀ inp.q inp.ε - orthD0 (inp.m₀ - 1) inp.q inp.ε) *
      ((inp.q : ℤ) + 1) =
      ((inp.q : ℤ) ^ (2 * inp.m₀ - 2) -
        ((inp.q : ℤ) ^ (2 * inp.m₀ - 3) +
          inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 2))) * ((inp.q : ℤ) + 1) := by
    rw [sub_mul, hd_mul, hd'_mul]
    have hpowA : (inp.q : ℤ) ^ inp.m₀ = (inp.q : ℤ) ^ 2 * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
      rw [← pow_add]; congr 1; omega
    have hpowB : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
      rw [← pow_succ']; congr 1; omega
    have hpowC : (inp.q : ℤ) ^ (2 * inp.m₀ - 2) =
        (inp.q : ℤ) ^ 2 * (inp.q : ℤ) ^ (inp.m₀ - 2) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpowD : (inp.q : ℤ) ^ (2 * inp.m₀ - 3) =
        (inp.q : ℤ) ^ 1 * (inp.q : ℤ) ^ (inp.m₀ - 2) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpowA, hpowB, hpowC, hpowD, pow_one, show (inp.m₀ - 1 - 1) = inp.m₀ - 2 from by omega]
    ring
  have hdiffZ : orthD0 inp.m₀ inp.q inp.ε - orthD0 (inp.m₀ - 1) inp.q inp.ε =
      (Fintype.card {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q a ≠ 0} : ℤ) := by
    rw [hQ_ne_int]
    exact mul_right_cancel₀ hq1_pos.ne' hdiff_mul
  have hd_nn : 0 ≤ orthD0 inp.m₀ inp.q inp.ε := by
    have hmul : 0 ≤ orthD0 inp.m₀ inp.q inp.ε * ((inp.q : ℤ) + 1) := by
      rw [hd_mul]
      have h1 : (1 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 1) := by
        have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
        calc (1 : ℤ) < 2 := by norm_num
          _ ≤ (inp.q : ℤ) ^ 1 := by simpa using hq2
          _ ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := pow_le_pow_right₀ (by omega) (by omega)
      have h2 : (1 : ℤ) < (inp.q : ℤ) ^ inp.m₀ := by
        have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
        calc (1 : ℤ) < 2 := by norm_num
          _ ≤ (inp.q : ℤ) ^ 1 := by simpa using hq2
          _ ≤ (inp.q : ℤ) ^ inp.m₀ := pow_le_pow_right₀ (by omega) (by omega)
      rcases hv.hε with h | h <;> rw [h] <;> exact mul_nonneg (by omega) (by omega)
    exact nonneg_of_mul_nonneg_left hmul hq1_pos
  have hd'_nn : 0 ≤ orthD0 (inp.m₀ - 1) inp.q inp.ε := by
    have hmul : 0 ≤ orthD0 (inp.m₀ - 1) inp.q inp.ε * ((inp.q : ℤ) + 1) := by
      rw [hd'_mul]
      have h1 : (1 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 1 - 1) := by
        have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
        calc (1 : ℤ) < 2 := by norm_num
          _ ≤ (inp.q : ℤ) ^ 1 := by simpa using hq2
          _ ≤ (inp.q : ℤ) ^ (inp.m₀ - 1 - 1) := pow_le_pow_right₀ (by omega) (by omega)
      have h2 : (1 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 1) := by
        have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
        calc (1 : ℤ) < 2 := by norm_num
          _ ≤ (inp.q : ℤ) ^ 1 := by simpa using hq2
          _ ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := pow_le_pow_right₀ (by omega) (by omega)
      rcases hv.hε with h | h <;> rw [h] <;> exact mul_nonneg (by omega) (by omega)
    exact nonneg_of_mul_nonneg_left hmul hq1_pos
  omega

theorem thm32_phi0_ker_eq_liftWTheta (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin')
    (hphi : phi0Mat d *ᵥ y = 0) :
    ∃ y' ∈ LinearMap.range (eThetaCMat d.inp' α).toLin', d.liftWTheta hm3 y' = y := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  have hQ_zero : d.qs'.Q 0 = 0 := by simpa using d.qs'.Q_smul 0 0
  let R := LinearMap.range (eThetaCMat inp α).toLin'
  let fPhi : R →ₗ[ℂ] ((Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ) :=
    (phi0Mat d).toLin'.domRestrict R
  let R' := LinearMap.range (eThetaCMat d.inp' α).toLin'
  let liftSub : R' →ₗ[ℂ] R :=
    { toFun := fun ⟨y', hy'⟩ => ⟨d.liftWTheta hm3 y', d.liftWTheta_mem_range_eTheta hm3 hp₀ hα hy'⟩
      map_add' := fun ⟨y₁', _⟩ ⟨y₂', _⟩ =>
        Subtype.ext ((d.liftWTheta_linear hm3).map_add y₁' y₂')
      map_smul' := fun c ⟨y', _⟩ =>
        Subtype.ext ((d.liftWTheta_linear hm3).map_smul c y') }
  have hlift_inj : Function.Injective liftSub := fun ⟨y₁', _⟩ ⟨y₂', _⟩ h =>
    Subtype.ext (d.liftWTheta_injective hm3 (congrArg Subtype.val h))
  have hlift_le_ker : LinearMap.range liftSub ≤ LinearMap.ker fPhi := by
    rintro _ ⟨⟨y', hy'⟩, rfl⟩
    rw [LinearMap.mem_ker]
    ext u
    change (phi0Mat d *ᵥ d.liftWTheta hm3 y') u = 0
    rw [phi0Mat_mulVec_apply]
    exact Finset.sum_eq_zero fun b _ => d.liftWTheta_out hm3 y' b u
  have hdim_R : Module.finrank ℂ R = (orthD0 inp.m₀ inp.q inp.ε).toNat := by
    have hsp := buildWThetaBlock_spec hv hp₀ hα
    refine (LinearEquiv.finrank_eq (LinearEquiv.ofEq R _ hsp.2.2.2.symm)).trans ?_
    rw [finrank_span_eq_card hsp.2.2.1, Fintype.card_fin, hsp.1]
  have hdim_R' : Module.finrank ℂ R' = (orthD0 (inp.m₀ - 1) inp.q inp.ε).toNat := by
    have hsp := buildWThetaBlock_spec hv' hp₀ hα
    have hsp' : ((buildWThetaBlock d.inp').get (buildWThetaBlock_isSome hv')).length =
        (orthD0 (inp.m₀ - 1) inp.q inp.ε).toNat := hsp.1
    refine (LinearEquiv.finrank_eq (LinearEquiv.ofEq R' _ hsp.2.2.2.symm)).trans ?_
    rw [finrank_span_eq_card hsp.2.2.1, Fintype.card_fin, hsp']
  have hker_ge : (orthD0 (inp.m₀ - 1) inp.q inp.ε).toNat ≤ Module.finrank ℂ (LinearMap.ker fPhi) := by
    rw [← hdim_R', ← LinearMap.finrank_range_of_inj hlift_inj]
    exact Submodule.finrank_mono hlift_le_ker
  let K := Submodule.span ℂ (Set.range fun a : {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops //
      d.qs'.Q a ≠ 0} => chiV' d a.1)
  have hK_le : K ≤ LinearMap.range fPhi := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨a, haQ⟩, rfl⟩
    have hq_ne : (inp.q : ℂ) ^ inp.m₀ ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega))
    refine ⟨⟨((inp.q : ℂ) ^ inp.m₀)⁻¹ • (eThetaCMat inp α *ᵥ ((phi0Mat d)ᵀ *ᵥ chiV' d a)), ?_⟩, ?_⟩
    · exact Submodule.smul_mem _ _ ⟨(phi0Mat d)ᵀ *ᵥ chiV' d a, rfl⟩
    · change (phi0Mat d) *ᵥ (((inp.q : ℂ) ^ inp.m₀)⁻¹ •
          (eThetaCMat inp α *ᵥ ((phi0Mat d)ᵀ *ᵥ chiV' d a))) = chiV' d a
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        thm32_Phi_gram_mulVec_chiV' d hm3 hp₀ hα a, if_neg (by push Not; exact ⟨fun h0 =>
          haQ (by rw [h0, hQ_zero]), haQ⟩), smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
  have hK_dim : Module.finrank ℂ K =
      Fintype.card {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q a ≠ 0} := by
    change Module.finrank ℂ (Submodule.span ℂ (Set.range (chiV' d ∘ Subtype.val))) = _
    rw [finrank_span_eq_card ((chiV'_linIndep d hm3).comp Subtype.val Subtype.val_injective)]
  have hrange_ge : Fintype.card {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q a ≠ 0} ≤
      Module.finrank ℂ (LinearMap.range fPhi) := by
    rw [← hK_dim]; exact Submodule.finrank_mono hK_le
  have hrn := LinearMap.finrank_range_add_finrank_ker fPhi
  have hdiff := orthD0_sub_eq_Q_ne_zero d hm3
  have hker_eq_dim : Module.finrank ℂ (LinearMap.range liftSub) =
      Module.finrank ℂ (LinearMap.ker fPhi) := by
    rw [LinearMap.finrank_range_of_inj hlift_inj, hdim_R']
    omega
  have hker_eq : LinearMap.range liftSub = LinearMap.ker fPhi :=
    Submodule.eq_of_le_of_finrank_eq hlift_le_ker hker_eq_dim
  have hy_ker : (⟨y, hy⟩ : R) ∈ LinearMap.ker fPhi := by
    rw [LinearMap.mem_ker]
    exact hphi
  rw [← hker_eq] at hy_ker
  obtain ⟨⟨y', hy'⟩, hy_eq⟩ := hy_ker
  exact ⟨y', hy', congrArg Subtype.val hy_eq⟩

theorem mProjKSNOp_sOut_sOut (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin')
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (mProjKSNOp (HypSplitData.ksnTransvAct inp) (fun s : Fin inp.sReps.length =>
        if d.sOutPred s then (1 : ℂ) else 0) *ᵥ y) (d.sOutPoint u) =
      -(cQ0Mat d *ᵥ (phi0Mat d *ᵥ y)) u := by
  have hsum_y : ∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length, y w = 0 := by
    obtain ⟨v, rfl⟩ := hy
    change ∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length, (eThetaCMat inp α *ᵥ v) w = 0
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w₀ _ => ?_
    rw [← Finset.sum_mul]
    have hsymm : ∀ w, eThetaCMat inp α w w₀ = eThetaCMat inp α w₀ w := fun w => by
      have hs := congrFun (congrFun (eThetaCMat_symm hv hp₀ hα) w₀) w
      simpa [Matrix.transpose_apply] using hs
    simp_rw [hsymm, eThetaCMat_row_sum hv hF hp₀ hα w₀, zero_mul]
  have hsum_split : (∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length, y w) =
      (∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, (phi0Mat d *ᵥ y) x) +
      (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
        y (d.n1PerpVec hm3 p.1 p.2)) := by
    rw [← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Finset.sum_comm]
    congr 1
    simp_rw [phi0Mat_mulVec_apply]
    rfl
  rw [hsum_split] at hsum_y
  have hperp_sum : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      y (d.n1PerpVec hm3 p.1 p.2)) =
      -∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, (phi0Mat d *ᵥ y) x :=
    eq_neg_of_add_eq_zero_right hsum_y
  simp only [Matrix.mulVec, dotProduct, mProjKSNOp]
  rw [← Fintype.sum_equiv (d.n1HypEquiv hm3) _ _ fun _ => rfl, Fintype.sum_sum_type]
  change (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      (if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2) (d.sOutPoint u)) then (1 : ℂ) else 0) *
        y (d.n1OutVec p.1 p.2)) +
    (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      (if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 p.1 p.2) (d.sOutPoint u)) then (1 : ℂ) else 0) *
        y (d.n1PerpVec hm3 p.1 p.2)) = _
  have h1 : (∑ p : {b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops),
      (if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1OutVec p.1 p.2) (d.sOutPoint u)) then (1 : ℂ) else 0) *
        y (d.n1OutVec p.1 p.2)) =
      ∑ x, (if d.qs'.Q (x + u) ≠ 0 then (1 : ℂ) else 0) * (phi0Mat d *ᵥ y) x := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [phi0Mat_mulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hQ : d.qs'.Q (x + u) ≠ 0
    · rw [if_pos ((d.transvAct_sOut_out hm3 u).1 b x |>.2 hQ), if_pos hQ]
    · rw [if_neg (mt ((d.transvAct_sOut_out hm3 u).1 b x).1 hQ), if_neg hQ]
  have h2 : (∑ p : F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length,
      (if d.sOutPred (HypSplitData.ksnTransvAct inp (d.n1PerpVec hm3 p.1 p.2) (d.sOutPoint u)) then (1 : ℂ) else 0) *
        y (d.n1PerpVec hm3 p.1 p.2)) =
      -∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, (phi0Mat d *ᵥ y) x := by
    rw [← hperp_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [if_pos ((d.transvAct_sOut_out hm3 u).2 p.1 p.2), one_mul]
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  simp only [cQ0Mat, Pi.neg_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show u + x = x + u from add_comm u x]
  by_cases hQ : d.qs'.Q (x + u) = 0
  · rw [if_neg (not_not.2 hQ), zero_mul, zero_sub, if_pos hQ, one_mul]
  · rw [if_pos hQ, one_mul, sub_self, if_neg hQ, zero_mul, neg_zero]

theorem thm32_ker_Mproj_1SOut (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin')
    {z : Fin inp.sReps.length → ℂ} (hz : z ∈ vSubspace inp)
    (hker : mProjKSNOp (HypSplitData.ksnTransvAct inp) (fun s : Fin inp.sReps.length =>
        if d.sOutPred s then (1 : ℂ) else 0) *ᵥ y +
      (fun s => (if d.sOutPred s then (1 : ℂ) else 0) * z s) ∈ vSubspace inp) :
    (∃ y' ∈ LinearMap.range (eThetaCMat d.inp' α).toLin', d.liftWTheta hm3 y' = y) ∧
      (∃ z' ∈ vSubspace d.inp', d.liftVS hm3 z' = z) := by
  have hQ_zero : d.qs'.Q 0 = 0 := by simpa using d.qs'.Q_smul 0 0
  let v := mProjKSNOp (HypSplitData.ksnTransvAct inp) (fun s : Fin inp.sReps.length =>
      if d.sOutPred s then (1 : ℂ) else 0) *ᵥ y +
    (fun s => (if d.sOutPred s then (1 : ℂ) else 0) * z s)
  have hv_aniso : ∀ a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, d.qs'.Q a ≠ 0 →
      chiV' d a ⬝ᵥ (phi0Mat d *ᵥ y) = 0 := fun a haQ => by
    have hdot_v := congrArg (fun f : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ =>
        chiV' d a ⬝ᵥ f) (funext fun u => congrFun hker.2 (d.sOutPoint u))
    rw [fourier_adjSMat_sOut_eq d hm3 haQ v] at hdot_v
    have hrhs_v : (chiV' d a ⬝ᵥ fun u => (rSC inp • v) (d.sOutPoint u)) =
        rSC inp * (chiV' d a ⬝ᵥ fun u => v (d.sOutPoint u)) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hrhs_v] at hdot_v
    have hdot_z := congrArg (fun f : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ =>
        chiV' d a ⬝ᵥ f) (funext fun u => congrFun hz.2 (d.sOutPoint u))
    rw [fourier_adjSMat_sOut_eq d hm3 haQ z] at hdot_z
    have hrhs_z : (chiV' d a ⬝ᵥ fun u => (rSC inp • z) (d.sOutPoint u)) =
        rSC inp * (chiV' d a ⬝ᵥ fun u => z (d.sOutPoint u)) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hrhs_z] at hdot_z
    have hne_eig : cQ0Eig d a - 1 - rSC inp ≠ 0 := by
      have ha0 : a ≠ 0 := fun h => haQ (by rw [h, hQ_zero])
      simp only [cQ0Eig, if_neg ha0, if_neg haQ, rSC]
      have hneZ : -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 -
          (inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1) ≠ 0 := by
        have hpow : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
          rw [← pow_succ']; congr 1; omega
        have hpow_pos : (0 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 2) := pow_pos (by have := hv.hq_ge2; omega) _
        have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
        rw [hpow]
        rcases hv.hε with h | h <;> rw [h] <;> nlinarith
      exact_mod_cast hneZ
    have hv_hat0 : (chiV' d a ⬝ᵥ fun u => v (d.sOutPoint u)) = 0 :=
      (mul_eq_zero.1 (show (cQ0Eig d a - 1 - rSC inp) * _ = 0 by linear_combination hdot_v)).resolve_left hne_eig
    have hz_hat0 : (chiV' d a ⬝ᵥ fun u => z (d.sOutPoint u)) = 0 :=
      (mul_eq_zero.1 (show (cQ0Eig d a - 1 - rSC inp) * _ = 0 by linear_combination hdot_z)).resolve_left hne_eig
    have hv_out_eq : (fun u => v (d.sOutPoint u)) = -(cQ0Mat d *ᵥ (phi0Mat d *ᵥ y)) +
        (fun u => z (d.sOutPoint u)) := by
      ext u
      dsimp only [v, Pi.add_apply, Pi.neg_apply]
      rw [mProjKSNOp_sOut_sOut d hm3 hp₀ hα hy u, if_pos (d.sOutPoint_sOutPred u), one_mul]
    have hsplit : (chiV' d a ⬝ᵥ fun u => v (d.sOutPoint u)) =
        -(chiV' d a ⬝ᵥ (cQ0Mat d *ᵥ (phi0Mat d *ᵥ y))) +
          (chiV' d a ⬝ᵥ fun u => z (d.sOutPoint u)) := by
      rw [hv_out_eq]
      simp only [dotProduct, Pi.add_apply, Pi.neg_apply, mul_add, mul_neg, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
    rw [hv_hat0, hz_hat0, add_zero, zero_eq_neg] at hsplit
    have hswap : chiV' d a ⬝ᵥ (cQ0Mat d *ᵥ (phi0Mat d *ᵥ y)) =
        (cQ0Mat d *ᵥ chiV' d a) ⬝ᵥ (phi0Mat d *ᵥ y) := by
      rw [dotProduct_mulVec_comm, cQ0Mat_symm]
    rw [hswap, cQ0Mat_mulVec_chiV' d hm3 a] at hsplit
    have hcQ_ne : cQ0Eig d a ≠ 0 := by
      have ha0 : a ≠ 0 := fun h => haQ (by rw [h, hQ_zero])
      simp only [cQ0Eig, if_neg ha0, if_neg haQ]
      have hneZ : -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) ≠ 0 := by
        have hpow_ne : (inp.q : ℤ) ^ (inp.m₀ - 2) ≠ 0 := pow_ne_zero _ (by have := hv.hq_ge2; omega)
        rcases hv.hε with h | h <;> rw [h] <;> omega
      exact_mod_cast hneZ
    have hmul0 : cQ0Eig d a * (chiV' d a ⬝ᵥ (phi0Mat d *ᵥ y)) = 0 := by
      rw [smul_dotProduct, smul_eq_mul] at hsplit
      exact hsplit
    exact (mul_eq_zero.1 hmul0).resolve_left hcQ_ne
  have hphi0 : phi0Mat d *ᵥ y = 0 := by
    refine fourier_eq_zero_of_all d hm3 fun a => ?_
    by_cases ha : a = 0 ∨ d.qs'.Q a = 0
    · exact phi0_eTheta_range_fourier_vanish d hm3 hp₀ hα hy ha
    · push Not at ha
      exact hv_aniso a ha.2
  obtain ⟨y', hy', hy_eq⟩ := thm32_phi0_ker_eq_liftWTheta d hm3 hp₀ hα hy hphi0
  have hMproj0 : mProjKSNOp (HypSplitData.ksnTransvAct inp) (fun s : Fin inp.sReps.length =>
      if d.sOutPred s then (1 : ℂ) else 0) *ᵥ y = 0 := by
    rw [← hy_eq]
    exact d.transvOp_sOut_liftWTheta_eq_zero hm3 hp₀ hα hy'
  have hz_out_vSub : (fun s => (if d.sOutPred s then (1 : ℂ) else 0) * z s) ∈ vSubspace inp := by
    have hv_eq : (fun s => (if d.sOutPred s then (1 : ℂ) else 0) * z s) = v := by
      dsimp only [v]
      rw [hMproj0, zero_add]
    rw [hv_eq]
    exact hker
  have hz_out0_all : (fun s => (if d.sOutPred s then (1 : ℂ) else 0) * z s) = 0 :=
    thm32_VS_cap_SOut_eq_zero_geom d hm3 hz_out_vSub fun s hs => by rw [if_neg hs, zero_mul]
  have hz_van : ∀ x, z (d.sOutPoint x) = 0 := fun x => by
    have h0 := congrFun hz_out0_all (d.sOutPoint x)
    rwa [if_pos (d.sOutPoint_sOutPred x), one_mul, Pi.zero_apply] at h0
  exact ⟨⟨y', hy', hy_eq⟩, thm32_VS_vanish_SOut_eq_liftVS d hm3 hz hz_van⟩

end GramAndKernel

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
