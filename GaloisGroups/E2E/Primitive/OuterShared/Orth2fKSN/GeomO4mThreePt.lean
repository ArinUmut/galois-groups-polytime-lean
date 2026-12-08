/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO4mBump

/-!
# Genuine `O⁻_6(2^f)` Base-Case Non-Vanishing for `mProjKSNMatrix`

Proves Theorem 1.4 (`M4_Attack_O6m_and_Clifford2m.md`) directly for the concrete `mProjKSNMatrix`
on any `ValidOrth2fGeomInput inp` with `inp.m₀ = 3` and `inp.ε = -1`:
1. `o4m_three_point_rank_q2`: `O⁻_4(q)` 3-point rank bump to `q²` at a bounded `t₂ ∈ [1, 2q² + 1]`.
2. Block decomposition of `mProjKSNMatrix` at `m₀ = 3, ε = -1` into `(q⁴) ⊕ (q² + 1)` with `A₀`
   invertible (`thm32_ker_Mproj_1SOut`, `vSubspace_o4m_eq_bot`), `E₀ = 0`, `g₀`-equivariance Schur
   symmetry (`o6m_g0_schur_symmetry`), and Artin–Schreier pullback (`o6m_pullback_exact`).
3. Genuine `mProjKSNMatrix`-backed `O6mBaseData` fields (`O6mKSNBundle`) and bounded integer
   non-vanishing witness `o6m_mProjKSNMatrix_nonvanishing` via `o6m_nonvanishing_bounded_t`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section Part1_ThreePointRank

private lemma poly_quad_mul_coeff (a b c : ℂ) (p : ℂ[X]) :
    ((Polynomial.C a + Polynomial.X * Polynomial.C b + Polynomial.X ^ 2 * Polynomial.C c) * p).coeff 0 =
      a * p.coeff 0 ∧
    ((Polynomial.C a + Polynomial.X * Polynomial.C b + Polynomial.X ^ 2 * Polynomial.C c) * p).coeff 1 =
      a * p.coeff 1 + b * p.coeff 0 ∧
    ∀ m : ℕ,
      ((Polynomial.C a + Polynomial.X * Polynomial.C b + Polynomial.X ^ 2 * Polynomial.C c) * p).coeff (m + 2) =
        a * p.coeff (m + 2) + b * p.coeff (m + 1) + c * p.coeff m := by
  have hx2_0 : (Polynomial.X ^ 2 * (Polynomial.C c * p)).coeff 0 = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp
  have hx2_1 : (Polynomial.X ^ 2 * (Polynomial.C c * p)).coeff 1 = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    simp
  have hx2_s : ∀ m : ℕ, (Polynomial.X ^ 2 * (Polynomial.C c * p)).coeff (m + 2) = c * p.coeff m := by
    intro m
    rw [show Polynomial.X ^ 2 * (Polynomial.C c * p) = (Polynomial.C c * p) * Polynomial.X ^ 2 by ring,
      Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul_zero,
      mul_assoc, hx2_0, add_zero, add_zero]
  · rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      mul_assoc, hx2_1, add_zero]
  · intro m
    rw [add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      mul_assoc, hx2_s m]

variable {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
  [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
  [CharP (F2qCarrier inp'.ops) 2]
include hv' hF'

private lemma o4m_y0_orth_and_ne (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {p₀ p₁ p₂ : Fin inp'.sReps.length} (hp01 : p₀ ≠ p₁)
    (hu_not : uVec' inp' α p₁ p₂ ∉
      Submodule.span ℂ {v | ∃ s' : Fin inp'.sReps.length, v = uVec' inp' α p₀ s'}) :
    ∃ y₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ,
      y₀ ∈ LinearMap.range (eThetaCMat inp' α).toLin' ∧
      (∀ s' : Fin inp'.sReps.length, uVec' inp' α p₀ s' ⬝ᵥ y₀ = 0) ∧
      uVec' inp' α p₁ p₂ ⬝ᵥ y₀ ≠ 0 := by
  let I := {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁}
  let G : Matrix I I ℂ :=
    Matrix.of fun i j => uVec' inp' α p₀ i.1 ⬝ᵥ uVec' inp' α p₀ j.1
  have hG_det : G.det ≠ 0 := uVec'_minor_det_ne_zero hv' hF' hm2 hε hp₀ hα hp01
  let instGdet : Invertible G.det := invertibleOfNonzero hG_det
  let instG : Invertible G := Matrix.invertibleOfDetInvertible G
  let rhsVec : I → ℂ := fun i => uVec' inp' α p₀ i.1 ⬝ᵥ uVec' inp' α p₁ p₂
  let coeff_y : I → ℂ := G⁻¹ *ᵥ rhsVec
  let y₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ :=
    uVec' inp' α p₁ p₂ - ∑ i : I, coeff_y i • uVec' inp' α p₀ i.1
  have hy₀_mem : y₀ ∈ LinearMap.range (eThetaCMat inp' α).toLin' := by
    refine Submodule.sub_mem _ (uVec'_mem_range α p₁ p₂) ?_
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (uVec'_mem_range α p₀ i.1)
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    apply hu_not
    have heq : uVec' inp' α p₁ p₂ = ∑ i : I, coeff_y i • uVec' inp' α p₀ i.1 :=
      sub_eq_zero.1 h0
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
  have hy₀_real : ∀ w, star (y₀ w) = y₀ w := by
    have hu_real : ∀ p s' w, star (uVec' inp' α p s' w) = uVec' inp' α p s' w :=
      fun p s' w => o4m_uVec_real hv' hF' hp₀ hα p s' w
    have hG_real : ∀ i j, star (G i j) = G i j := fun i j => by
      dsimp only [G, Matrix.of_apply]
      rw [dotProduct, star_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [star_mul', hu_real, hu_real, mul_comm]
    have hrhs_real : ∀ i, star (rhsVec i) = rhsVec i := fun i => by
      dsimp only [rhsVec]
      rw [dotProduct, star_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [star_mul', hu_real, hu_real, mul_comm]
    have hcoeff_star : G *ᵥ (fun i => star (coeff_y i)) = rhsVec := by
      ext i
      have hGc : (G *ᵥ coeff_y) i = rhsVec i := by
        dsimp only [coeff_y]
        rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
      have hs := congrArg star hGc
      rw [hrhs_real i] at hs
      change star (∑ j : I, G i j * coeff_y j) = rhsVec i at hs
      rw [star_sum] at hs
      change ∑ j : I, G i j * star (coeff_y j) = rhsVec i
      rw [← hs]
      refine Finset.sum_congr rfl fun j _ => by rw [star_mul', hG_real, mul_comm]
    have hcoeff_real : ∀ i, star (coeff_y i) = coeff_y i := fun i => by
      have h1 := congrFun (congrArg (G⁻¹ *ᵥ ·) hcoeff_star) i
      rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec] at h1
      exact h1
    intro w
    dsimp only [y₀]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      star_sub, star_sum, star_mul']
    rw [hu_real]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [hu_real, hcoeff_real, mul_comm]
  have hy₀_norm_ne : y₀ ⬝ᵥ y₀ ≠ 0 :=
    fun h => hy₀_ne (o4m_eTheta_real_vec_norm_zero hy₀_real h)
  have hy₀_orth_I : ∀ i : I, uVec' inp' α p₀ i.1 ⬝ᵥ y₀ = 0 := fun i => by
    have hdot : uVec' inp' α p₀ i.1 ⬝ᵥ y₀ =
        rhsVec i - ∑ j : I, coeff_y j * G i j := by
      dsimp only [y₀, rhsVec, G]
      rw [dotProduct_sub, dotProduct_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul, Matrix.of_apply, mul_comm]
    have hGc : (G *ᵥ coeff_y) i = rhsVec i := by
      dsimp only [coeff_y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have hsum_eq : (∑ j : I, coeff_y j * G i j) = rhsVec i := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hGc
    rw [hdot, hsum_eq, sub_self]
  have hy₀_orth_p₀ : uVec' inp' α p₀ p₀ ⬝ᵥ y₀ = 0 := by
    rw [uVec'_self_eq_zero hv' hF' hm2 hε hp₀ hα p₀, zero_dotProduct]
  have hy₀_orth_p₁ : uVec' inp' α p₀ p₁ ⬝ᵥ y₀ = 0 := by
    have hsum := uVec'_sum_eq_zero hv' hF' hp₀ hα p₀
    have hsplit : (∑ s' : Fin inp'.sReps.length, uVec' inp' α p₀ s') =
        uVec' inp' α p₀ p₁ + ∑ i : I, uVec' inp' α p₀ i.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀),
        uVec'_self_eq_zero hv' hF' hm2 hε hp₀ hα p₀, zero_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hp01.symm, Finset.mem_univ _⟩)]
      congr 1
      refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1,
          (Finset.mem_erase.1 hx).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, Finset.mem_erase.2 ⟨i.2.2, Finset.mem_erase.2 ⟨i.2.1, Finset.mem_univ _⟩⟩,
          rfl⟩)
        (fun _ _ => rfl)
    have hdot := congrArg (fun v => v ⬝ᵥ y₀) hsum
    rw [hsplit, zero_dotProduct, add_dotProduct, sum_dotProduct,
      Finset.sum_eq_zero fun i _ => hy₀_orth_I i, add_zero] at hdot
    exact hdot
  have hy₀_orth_all : ∀ s' : Fin inp'.sReps.length, uVec' inp' α p₀ s' ⬝ᵥ y₀ = 0 := fun s' => by
    by_cases hs0 : s' = p₀
    · rw [hs0]; exact hy₀_orth_p₀
    by_cases hs1 : s' = p₁
    · rw [hs1]; exact hy₀_orth_p₁
    exact hy₀_orth_I ⟨s', hs0, hs1⟩
  have h12_y₀_ne : uVec' inp' α p₁ p₂ ⬝ᵥ y₀ ≠ 0 := by
    have hdot : y₀ ⬝ᵥ y₀ = uVec' inp' α p₁ p₂ ⬝ᵥ y₀ := by
      simp only [y₀, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul,
        hy₀_orth_I, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [← hdot]
    exact hy₀_norm_ne
  exact ⟨y₀, hy₀_mem, hy₀_orth_all, h12_y₀_ne⟩

private lemma o4m_Npoly_det_ne_zero (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {p₀ p₁ p₂ : Fin inp'.sReps.length} (hp01 : p₀ ≠ p₁) (hp02 : p₀ ≠ p₂) (hp12 : p₁ ≠ p₂)
    {y₀ : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ}
    (hy₀_orth_all : ∀ s' : Fin inp'.sReps.length, uVec' inp' α p₀ s' ⬝ᵥ y₀ = 0)
    (h12_y₀_ne : uVec' inp' α p₁ p₂ ⬝ᵥ y₀ ≠ 0)
    (hsum_J : ∀ p : Fin inp'.sReps.length,
      (∑ r : {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁} ⊕ Unit,
        uVec' inp' α p (Sum.elim (fun i => i.1) (fun _ => p₁) r)) = - uVec' inp' α p₀ p) :
    let I := {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁}
    let J := I ⊕ Unit
    let s_pt : J → Fin inp'.sReps.length := Sum.elim (fun i => i.1) (fun _ => p₁)
    let col : J → (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) :=
      Sum.elim (fun i : I => uVec' inp' α p₀ i.1) (fun _ => y₀)
    (Matrix.of fun r k : J =>
      Polynomial.C (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
        Polynomial.X * Polynomial.C (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) +
        Polynomial.X ^ 2 * Polynomial.C (uVec' inp' α p₂ (s_pt r) ⬝ᵥ col k)).det ≠ 0 := by
  intro I J s_pt col hdet0
  let G : Matrix I I ℂ :=
    Matrix.of fun i j => uVec' inp' α p₀ i.1 ⬝ᵥ uVec' inp' α p₀ j.1
  have hG_det : G.det ≠ 0 := uVec'_minor_det_ne_zero hv' hF' hm2 hε hp₀ hα hp01
  let instGdet : Invertible G.det := invertibleOfNonzero hG_det
  let instG : Invertible G := Matrix.invertibleOfDetInvertible G
  let Npoly : Matrix J J ℂ[X] := Matrix.of fun r k =>
    Polynomial.C (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
      Polynomial.X * Polynomial.C (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) +
      Polynomial.X ^ 2 * Polynomial.C (uVec' inp' α p₂ (s_pt r) ⬝ᵥ col k)
  let M0 : Matrix J J ℂ := (Polynomial.evalRingHom (0 : ℂ)).mapMatrix Npoly
  have hadj0_ne : M0.adjugate (.inr ()) (.inr ()) ≠ 0 := by
    have hupd : M0.updateRow (.inr ()) (Pi.single (.inr ()) (1 : ℂ)) =
        Matrix.fromBlocks G 0 0 (1 : Matrix Unit Unit ℂ) := by
      ext r k
      rcases r with i | ⟨⟩ <;> rcases k with j | ⟨⟩
      · simp [M0, Npoly, s_pt, col, G, RingHom.mapMatrix_apply, Matrix.updateRow_apply]
      · simp [M0, Npoly, s_pt, col, hy₀_orth_all, RingHom.mapMatrix_apply, Matrix.updateRow_apply]
      · simp [Matrix.updateRow_apply]
      · simp [Matrix.updateRow_apply]
    have hadj_eq : M0.adjugate (.inr ()) (.inr ()) =
        (M0.updateRow (.inr ()) (Pi.single (.inr ()) (1 : ℂ))).det := by
      simpa using Matrix.adjugate_apply M0 (.inr ()) (.inr ())
    rw [hadj_eq, hupd, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hG_det
  let v : J → ℂ[X] := fun k => Npoly.adjugate k (.inr ())
  have hmul : Npoly *ᵥ v = 0 := by
    funext r
    have hma := congrFun (congrFun (Matrix.mul_adjugate Npoly) r) (.inr ())
    rw [hdet0, zero_smul, Matrix.zero_apply] at hma
    simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hma
  have hc0 : (v (.inr ())).coeff 0 ≠ 0 := by
    have hev : (Npoly.adjugate (.inr ()) (.inr ())).eval 0 =
        M0.adjugate (.inr ()) (.inr ()) := by
      have hmap := congrFun (congrFun
        (RingHom.map_adjugate (Polynomial.evalRingHom (0 : ℂ)) Npoly) (.inr ())) (.inr ())
      exact hmap
    rw [show (v (.inr ())).coeff 0 = (Npoly.adjugate (.inr ()) (.inr ())).eval 0 from
      Polynomial.coeff_zero_eq_eval_zero _, hev]
    exact hadj0_ne
  let z : ℕ → (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) :=
    fun m => ∑ k : J, (v k).coeff m • col k
  let uVec : ℕ → (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) :=
    fun m => ∑ i : I, (v (.inl i)).coeff m • uVec' inp' α p₀ i.1
  let dCoef : ℕ → ℂ := fun m => (v (.inr ())).coeff m
  have hz_eq : ∀ m, z m = uVec m + dCoef m • y₀ := fun m => by
    change ∑ k : J, (v k).coeff m • col k = uVec m + dCoef m • y₀
    rw [Fintype.sum_sum_type]
    simp [uVec, dCoef, col]
  have hdot_expand : ∀ p : Fin inp'.sReps.length, ∀ r : J, ∀ n : ℕ,
      uVec' inp' α p (s_pt r) ⬝ᵥ z n =
        ∑ k : J, (v k).coeff n * (uVec' inp' α p (s_pt r) ⬝ᵥ col k) := fun p r n => by
    simp only [z, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hmul_sum : ∀ r : J,
      (∑ k : J, (Polynomial.C (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
        Polynomial.X * Polynomial.C (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) +
        Polynomial.X ^ 2 * Polynomial.C (uVec' inp' α p₂ (s_pt r) ⬝ᵥ col k)) * v k) = 0 :=
    fun r => by
      simpa [Npoly, Matrix.mulVec, dotProduct] using congrFun hmul r
  have hm_zero : ∀ r : J, uVec' inp' α p₀ (s_pt r) ⬝ᵥ z 0 = 0 := fun r => by
    have hm := congrArg (Polynomial.lcoeff ℂ 0) (hmul_sum r)
    rw [map_sum, map_zero] at hm
    have hterm : ∀ k : J,
        (Polynomial.lcoeff ℂ 0) ((Polynomial.C (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
          Polynomial.X * Polynomial.C (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) +
          Polynomial.X ^ 2 * Polynomial.C (uVec' inp' α p₂ (s_pt r) ⬝ᵥ col k)) * v k) =
        (v k).coeff 0 * (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) := fun k => by
      change ((_ : ℂ[X]) * v k).coeff 0 = _
      rw [(poly_quad_mul_coeff _ _ _ (v k)).1, mul_comm]
    simp_rw [hterm] at hm
    rw [hdot_expand]
    exact hm
  have hm_succ : ∀ (m : ℕ) (r : J),
      uVec' inp' α p₀ (s_pt r) ⬝ᵥ z (m + 2) +
        uVec' inp' α p₁ (s_pt r) ⬝ᵥ z (m + 1) +
        uVec' inp' α p₂ (s_pt r) ⬝ᵥ z m = 0 := fun m r => by
    have hm := congrArg (Polynomial.lcoeff ℂ (m + 2)) (hmul_sum r)
    rw [map_sum, map_zero] at hm
    have hterm : ∀ k : J,
        (Polynomial.lcoeff ℂ (m + 2)) ((Polynomial.C (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
          Polynomial.X * Polynomial.C (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) +
          Polynomial.X ^ 2 * Polynomial.C (uVec' inp' α p₂ (s_pt r) ⬝ᵥ col k)) * v k) =
        (v k).coeff (m + 2) * (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
          (v k).coeff (m + 1) * (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) +
          (v k).coeff m * (uVec' inp' α p₂ (s_pt r) ⬝ᵥ col k) := fun k => by
      change ((_ : ℂ[X]) * v k).coeff (m + 2) = _
      rw [(poly_quad_mul_coeff _ _ _ (v k)).2.2 m]
      ring
    simp_rw [hterm, Finset.sum_add_distrib] at hm
    rw [hdot_expand, hdot_expand, hdot_expand]
    exact hm
  have hm_one : ∀ r : J,
      uVec' inp' α p₀ (s_pt r) ⬝ᵥ z 1 + uVec' inp' α p₁ (s_pt r) ⬝ᵥ z 0 = 0 := fun r => by
    have hm := congrArg (Polynomial.lcoeff ℂ 1) (hmul_sum r)
    rw [map_sum, map_zero] at hm
    have hterm : ∀ k : J,
        (Polynomial.lcoeff ℂ 1) ((Polynomial.C (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
          Polynomial.X * Polynomial.C (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) +
          Polynomial.X ^ 2 * Polynomial.C (uVec' inp' α p₂ (s_pt r) ⬝ᵥ col k)) * v k) =
        (v k).coeff 1 * (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
          (v k).coeff 0 * (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) := fun k => by
      change ((_ : ℂ[X]) * v k).coeff 1 = _
      rw [(poly_quad_mul_coeff _ _ _ (v k)).2.1]
      ring
    simp_rw [hterm, Finset.sum_add_distrib] at hm
    rw [hdot_expand, hdot_expand]
    exact hm
  have hu0 : uVec 0 = 0 := by
    have hGu : G *ᵥ (fun j : I => (v (.inl j)).coeff 0) = 0 := by
      ext i
      have hi := hm_zero (.inl i)
      rw [hz_eq 0, dotProduct_add, dotProduct_smul, hy₀_orth_all, smul_zero, add_zero] at hi
      change (∑ j : I, G i j * (v (.inl j)).coeff 0) = 0
      rw [← hi]
      dsimp only [uVec, G]
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul, Matrix.of_apply, mul_comm]
      rfl
    have hinv := congrArg (G⁻¹ *ᵥ ·) hGu
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    have h0 : ∀ j : I, (v (.inl j)).coeff 0 = 0 := congrFun hinv
    dsimp only [uVec]
    rw [Finset.sum_eq_zero]
    intro j _
    rw [h0 j, zero_smul]
  have hz0 : z 0 = dCoef 0 • y₀ := by rw [hz_eq 0, hu0, zero_add]
  let r₂ : J := .inl ⟨p₂, hp02.symm, hp12.symm⟩
  have heq1 : uVec' inp' α p₀ p₂ ⬝ᵥ uVec 1 + dCoef 0 * (uVec' inp' α p₁ p₂ ⬝ᵥ y₀) = 0 := by
    have h1 := hm_one r₂
    have hspt : s_pt r₂ = p₂ := rfl
    rw [hspt, hz0, hz_eq 1, dotProduct_add, dotProduct_smul, hy₀_orth_all, smul_zero, add_zero,
      dotProduct_smul, smul_eq_mul] at h1
    exact h1
  have heq2 : uVec' inp' α p₀ p₁ ⬝ᵥ uVec 2 + dCoef 0 * (uVec' inp' α p₁ p₂ ⬝ᵥ y₀) = 0 := by
    have h2 := hm_succ 0 (.inr ())
    have hspt : s_pt (.inr ()) = p₁ := rfl
    rw [hspt, hz0, hz_eq 2, dotProduct_add, dotProduct_smul, hy₀_orth_all, smul_zero, add_zero,
      uVec'_self_eq_zero hv' hF' hm2 hε hp₀ hα p₁, zero_dotProduct, add_zero,
      uVec'_symm hv' hF' α p₂ p₁, dotProduct_smul, smul_eq_mul] at h2
    exact h2
  have heq3 : - (uVec' inp' α p₀ p₁ ⬝ᵥ uVec 2) - (uVec' inp' α p₀ p₂ ⬝ᵥ uVec 1) = 0 := by
    have h3 := Finset.sum_eq_zero fun r (_ : r ∈ (Finset.univ : Finset J)) => hm_succ 1 r
    simp only [Finset.sum_add_distrib, ← sum_dotProduct] at h3
    dsimp only [s_pt] at h3
    rw [hsum_J p₀, hsum_J p₁, hsum_J p₂, neg_dotProduct, neg_dotProduct, neg_dotProduct,
      uVec'_self_eq_zero hv' hF' hm2 hε hp₀ hα p₀, zero_dotProduct, neg_zero, zero_add] at h3
    rw [hz_eq 2, dotProduct_add, dotProduct_smul, hy₀_orth_all, smul_zero, add_zero,
      hz_eq 1, dotProduct_add, dotProduct_smul, hy₀_orth_all, smul_zero, add_zero] at h3
    linear_combination h3
  have h2prod : 2 * (dCoef 0 * (uVec' inp' α p₁ p₂ ⬝ᵥ y₀)) = 0 := by
    linear_combination heq1 + heq2 + heq3
  have hmul0 : dCoef 0 * (uVec' inp' α p₁ p₂ ⬝ᵥ y₀) = 0 :=
    (mul_eq_zero.1 h2prod).resolve_left (by norm_num)
  rcases mul_eq_zero.1 hmul0 with hd0 | h120
  · exact hc0 hd0
  · exact h12_y₀_ne h120

/-- **Lemma 1.3(2)–(3) (`O⁻_4(q)` 3-point rank bump to `q²`)**:
For any `p₀ ∈ S'`, there exist distinct `p₁, p₂ ∈ S' \ {p₀}`, `t₂ ∈ [1, 2q² + 1]`, and a nonzero
`y_star ∈ range E_{θ'}` such that `v ↦ (s' ↦ (u(p₀, s') + t₂ u(p₁, s') + t₂² u(p₂, s')) ⬝ᵥ v)`
has 1-dimensional kernel `ℂ • y_star` on `range E_{θ'}`. -/
theorem o4m_three_point_rank_q2 (hm2 : inp'.m₀ = 2) (hε : inp'.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    (p₀ : Fin inp'.sReps.length) :
    ∃ p₁ p₂ : Fin inp'.sReps.length, p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
      ∃ t₂ ∈ Finset.Icc (1 : ℕ) (2 * inp'.q ^ 2 + 1),
      ∃ y_star : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ,
        y_star ∈ LinearMap.range (eThetaCMat inp' α).toLin' ∧ y_star ≠ 0 ∧
        (∀ s' : Fin inp'.sReps.length,
          (uVec' inp' α p₀ s' + (t₂ : ℂ) • uVec' inp' α p₁ s' +
            ((t₂ : ℂ) ^ 2) • uVec' inp' α p₂ s') ⬝ᵥ y_star = 0) ∧
        (∀ y' : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ,
          y' ∈ LinearMap.range (eThetaCMat inp' α).toLin' →
          (∀ s' : Fin inp'.sReps.length,
            (uVec' inp' α p₀ s' + (t₂ : ℂ) • uVec' inp' α p₁ s' +
              ((t₂ : ℂ) ^ 2) • uVec' inp' α p₂ s') ⬝ᵥ y' = 0) →
          ∃ c : ℂ, y' = c • y_star) := by
  obtain ⟨p₁, p₂, hp01, hp02, hp12, hu_not⟩ :=
    o4m_three_point_exist hv' hF' hm2 hε hp₀ hα p₀
  obtain ⟨y₀, hy₀_mem, hy₀_orth_all, h12_y₀_ne⟩ :=
    o4m_y0_orth_and_ne hv' hF' hm2 hε hp₀ hα hp01 hu_not
  let I := {s' : Fin inp'.sReps.length // s' ≠ p₀ ∧ s' ≠ p₁}
  let J := I ⊕ Unit
  let s_pt : J → Fin inp'.sReps.length := Sum.elim (fun i => i.1) (fun _ => p₁)
  let eJ : J ≃ ↥(Finset.univ.erase p₀) :=
    { toFun := fun r => ⟨s_pt r, by
        rcases r with i | ⟨⟩
        · exact Finset.mem_erase.2 ⟨i.2.1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.2 ⟨hp01.symm, Finset.mem_univ _⟩⟩
      invFun := fun x =>
        if hx : x.1 = p₁ then .inr ()
        else .inl ⟨x.1, (Finset.mem_erase.1 x.2).1, hx⟩
      left_inv := fun r => by
        rcases r with i | ⟨⟩
        · simp [s_pt, i.2.2]
        · simp [s_pt]
      right_inv := fun x => by
        by_cases hx : x.1 = p₁
        · exact Subtype.ext (by simp [hx, s_pt])
        · exact Subtype.ext (by simp [hx, s_pt]) }
  have hsum_J : ∀ p : Fin inp'.sReps.length,
      (∑ r : J, uVec' inp' α p (s_pt r)) = - uVec' inp' α p₀ p := fun p => by
    have hsum := uVec'_sum_eq_zero hv' hF' hp₀ hα p
    have hsplit : (∑ s' : Fin inp'.sReps.length, uVec' inp' α p s') =
        uVec' inp' α p p₀ + ∑ r : J, uVec' inp' α p (s_pt r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀),
        ← Finset.sum_coe_sort (Finset.univ.erase p₀)]
      congr 1
      exact (Fintype.sum_equiv eJ (fun r => uVec' inp' α p (s_pt r))
        (fun x => uVec' inp' α p x.1) fun _ => rfl).symm
    rw [hsplit] at hsum
    have hneg := eq_neg_of_add_eq_zero_right hsum
    exact hneg.trans (congrArg Neg.neg (uVec'_symm hv' hF' α p p₀))
  let col : J → (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) :=
    Sum.elim (fun i : I => uVec' inp' α p₀ i.1) (fun _ => y₀)
  let Npoly : Matrix J J ℂ[X] := Matrix.of fun r k =>
    Polynomial.C (uVec' inp' α p₀ (s_pt r) ⬝ᵥ col k) +
      Polynomial.X * Polynomial.C (uVec' inp' α p₁ (s_pt r) ⬝ᵥ col k) +
      Polynomial.X ^ 2 * Polynomial.C (uVec' inp' α p₂ (s_pt r) ⬝ᵥ col k)
  have hdet_ne : Npoly.det ≠ 0 :=
    o4m_Npoly_det_ne_zero hv' hF' hm2 hε hp₀ hα hp01 hp02 hp12 hy₀_orth_all h12_y₀_ne hsum_J
  have hcardJ : Fintype.card J = inp'.q ^ 2 := by
    have hs := o4m_sCard_eq hv' hm2 hε
    have hq2 : 2 ≤ inp'.q := hv'.hq_ge2
    have heqv : I ≃ {s' ∈ (Finset.univ.erase p₀).erase p₁ | True} :=
      { toFun := fun i => ⟨i.1, Finset.mem_filter.2
          ⟨Finset.mem_erase.2 ⟨i.2.2, Finset.mem_erase.2 ⟨i.2.1, Finset.mem_univ _⟩⟩, trivial⟩⟩
        invFun := fun s' => ⟨s'.1,
          Finset.ne_of_mem_erase (Finset.mem_erase.1 (Finset.mem_filter.1 s'.2).1).2,
          Finset.ne_of_mem_erase (Finset.mem_filter.1 s'.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcardI : Fintype.card I = inp'.q ^ 2 - 1 := by
      rw [Fintype.card_congr heqv, Fintype.card_coe]
      simp only [Finset.filter_true]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hp01.symm, Finset.mem_univ p₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin, hs]
      omega
    rw [Fintype.card_sum, Fintype.card_unit, hcardI]
    have h1 : 1 ≤ inp'.q ^ 2 := by nlinarith
    omega
  have hdeg_le : Npoly.det.natDegree ≤ 2 * inp'.q ^ 2 := by
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun σ _ => ?_
    have hsmul : (Equiv.Perm.sign σ • ∏ i : J, Npoly (σ i) i).natDegree ≤
        (∏ i : J, Npoly (σ i) i).natDegree := by
      rw [Units.smul_def, zsmul_eq_mul]
      exact Polynomial.natDegree_mul_le.trans (by simp)
    refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    have hent : ∀ i : J, (Npoly (σ i) i).natDegree ≤ 2 := fun i => by
      dsimp only [Npoly, Matrix.of_apply]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          (by simp)
          (Polynomial.natDegree_mul_le.trans (by simp))))
        (Polynomial.natDegree_mul_le.trans (by simp)))
    calc ∑ i : J, (Npoly (σ i) i).natDegree
        ≤ ∑ _i : J, 2 := Finset.sum_le_sum fun i _ => hent i
      _ = Fintype.card J * 2 := by simp
      _ = 2 * inp'.q ^ 2 := by rw [hcardJ, mul_comm]
  have hex_t : ∃ t₂ ∈ Finset.Icc (1 : ℕ) (2 * inp'.q ^ 2 + 1), Npoly.det.eval (t₂ : ℂ) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    let S_pts : Finset ℂ := (Finset.Icc 1 (2 * inp'.q ^ 2 + 1)).image (fun t : ℕ => (t : ℂ))
    have hsub : S_pts ⊆ Npoly.det.roots.toFinset := fun z hz => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hdet_ne, Polynomial.IsRoot]
      rw [Finset.mem_image] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      exact hnone t ht
    have hcard_pts : S_pts.card = 2 * inp'.q ^ 2 + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
      omega
    have hcard_roots : Npoly.det.roots.toFinset.card ≤ 2 * inp'.q ^ 2 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Npoly.det).trans hdeg_le)
    have hle := (Finset.card_le_card hsub).trans hcard_roots
    omega
  obtain ⟨t₂, ht₂, ht₂_ne⟩ := hex_t
  let N_t : Matrix J J ℂ := (Polynomial.evalRingHom (t₂ : ℂ)).mapMatrix Npoly
  have hNt_det : N_t.det ≠ 0 := by
    have h1 : N_t.det = Npoly.det.eval (t₂ : ℂ) := by
      simpa [N_t] using (RingHom.map_det (Polynomial.evalRingHom (t₂ : ℂ)) Npoly).symm
    rw [h1]; exact ht₂_ne
  let instNtdet : Invertible N_t.det := invertibleOfNonzero hNt_det
  let instNt : Invertible N_t := Matrix.invertibleOfDetInvertible N_t
  let rowPt : Fin inp'.sReps.length → (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) :=
    fun s' => uVec' inp' α p₀ s' + (t₂ : ℂ) • uVec' inp' α p₁ s' +
      ((t₂ : ℂ) ^ 2) • uVec' inp' α p₂ s'
  let rowVec : J → (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) := fun r => rowPt (s_pt r)
  have hNt_entry : ∀ r k : J, N_t r k = rowVec r ⬝ᵥ col k := fun r k => by
    dsimp only [N_t, Npoly, rowVec, rowPt]
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]
  let U_col : Submodule ℂ (Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ) :=
    Submodule.span ℂ (Set.range col)
  have hU_le : U_col ≤ LinearMap.range (eThetaCMat inp' α).toLin' := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with i | ⟨⟩
    · exact uVec'_mem_range α p₀ i.1
    · exact hy₀_mem
  have hU_dim : Module.finrank ℂ U_col ≤ inp'.q ^ 2 := by
    calc Module.finrank ℂ U_col
        ≤ Fintype.card J := (finrank_span_le_card _).trans (by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans (by simp))
      _ = inp'.q ^ 2 := hcardJ
  have hex_v : ∃ v_ex ∈ LinearMap.range (eThetaCMat inp' α).toLin', v_ex ∉ U_col := by
    by_contra hsub
    push Not at hsub
    have hle := Submodule.finrank_mono (show LinearMap.range (eThetaCMat inp' α).toLin' ≤ U_col from hsub)
    rw [o4m_eTheta_range_finrank hv' hF' hm2 hε hp₀ hα] at hle
    omega
  obtain ⟨v_ex, hv_ex_mem, hv_ex_not⟩ := hex_v
  let rhs_ex : J → ℂ := fun r => rowVec r ⬝ᵥ v_ex
  let c_vec : J → ℂ := N_t⁻¹ *ᵥ rhs_ex
  let y_star := v_ex - ∑ k : J, c_vec k • col k
  have hy_star_mem : y_star ∈ LinearMap.range (eThetaCMat inp' α).toLin' :=
    Submodule.sub_mem _ hv_ex_mem
      (Submodule.sum_mem _ fun k _ => hU_le (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
  have hy_star_ne : y_star ≠ 0 := by
    intro h0
    apply hv_ex_not
    rw [sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hy_star_J : ∀ r : J, rowVec r ⬝ᵥ y_star = 0 := fun r => by
    have hdot_sum : rowVec r ⬝ᵥ (∑ k : J, c_vec k • col k) = (N_t *ᵥ c_vec) r := by
      rw [dotProduct_sum]
      change (∑ k : J, rowVec r ⬝ᵥ (c_vec k • col k)) = ∑ k : J, N_t r k * c_vec k
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_smul, smul_eq_mul, ← hNt_entry, mul_comm]
    dsimp only [y_star]
    rw [dotProduct_sub, hdot_sum]
    have hNc : (N_t *ᵥ c_vec) r = rhs_ex r := by
      rw [show N_t *ᵥ c_vec = N_t *ᵥ (N_t⁻¹ *ᵥ rhs_ex) from rfl,
        Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    rw [hNc, sub_self]
  have hy_star_all : ∀ s' : Fin inp'.sReps.length, rowPt s' ⬝ᵥ y_star = 0 := by
    have hsum_row : (∑ r : J, rowVec r) = - rowPt p₀ := by
      have hsum_vec : (∑ r : J, rowVec r) =
          (∑ r : J, uVec' inp' α p₀ (s_pt r)) +
            (t₂ : ℂ) • (∑ r : J, uVec' inp' α p₁ (s_pt r)) +
            ((t₂ : ℂ) ^ 2) • (∑ r : J, uVec' inp' α p₂ (s_pt r)) := by
        simp only [rowVec, rowPt, Finset.sum_add_distrib, Finset.smul_sum]
      dsimp only [rowPt]
      rw [hsum_vec, hsum_J p₀, hsum_J p₁, hsum_J p₂,
        uVec'_symm hv' hF' α p₁ p₀, uVec'_symm hv' hF' α p₂ p₀]
      simp only [smul_neg]
      abel
    have hp₀_zero : rowPt p₀ ⬝ᵥ y_star = 0 := by
      have h0 := congrArg (· ⬝ᵥ y_star) hsum_row
      rw [sum_dotProduct, Finset.sum_eq_zero fun r _ => hy_star_J r, neg_dotProduct] at h0
      exact neg_eq_zero.1 h0.symm
    intro s'
    by_cases hs0 : s' = p₀
    · rw [hs0]; exact hp₀_zero
    by_cases hs1 : s' = p₁
    · rw [hs1]; exact hy_star_J (.inr ())
    · exact hy_star_J (.inl ⟨s', hs0, hs1⟩)
  refine ⟨p₁, p₂, hp01, hp02, hp12, t₂, ht₂, y_star, hy_star_mem, hy_star_ne, hy_star_all, ?_⟩
  intro y' hy'_mem hy'_orth
  let W := LinearMap.range (eThetaCMat inp' α).toLin'
  let φ : W →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun v r => rowVec r ⬝ᵥ v.1
      map_add' := fun u v => funext fun r => by simp [dotProduct_add]
      map_smul' := fun c v => funext fun r => by simp [dotProduct_smul] }
  have hφ_surj : Function.Surjective φ := fun b => by
    let coeff := N_t⁻¹ *ᵥ b
    refine ⟨⟨∑ k : J, coeff k • col k, Submodule.sum_mem _ fun k _ =>
      hU_le (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))⟩, funext fun r => ?_⟩
    have hdot_sum : rowVec r ⬝ᵥ (∑ k : J, coeff k • col k) = (N_t *ᵥ coeff) r := by
      rw [dotProduct_sum]
      change (∑ k : J, rowVec r ⬝ᵥ (coeff k • col k)) = ∑ k : J, N_t r k * coeff k
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_smul, smul_eq_mul, ← hNt_entry, mul_comm]
    have hNc : (N_t *ᵥ coeff) r = b r := by
      rw [show N_t *ᵥ coeff = N_t *ᵥ (N_t⁻¹ *ᵥ b) from rfl,
        Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    exact hdot_sum.trans hNc
  have hker_dim : Module.finrank ℂ (LinearMap.ker φ) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 hφ_surj
    have hfinJ : Module.finrank ℂ (J → ℂ) = inp'.q ^ 2 := by
      rw [Module.finrank_pi, hcardJ]
    have hfinW : Module.finrank ℂ W = inp'.q ^ 2 + 1 :=
      o4m_eTheta_range_finrank hv' hF' hm2 hε hp₀ hα
    rw [hrg, finrank_top, hfinJ, hfinW] at hrn
    omega
  have hy_star_ker : (⟨y_star, hy_star_mem⟩ : W) ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]; ext r; exact hy_star_J r
  have hy'_ker : (⟨y', hy'_mem⟩ : W) ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]; ext r
    rcases r with i | ⟨⟩
    · exact hy'_orth i.1
    · exact hy'_orth p₁
  have hspan : LinearMap.ker φ = Submodule.span ℂ {(⟨y_star, hy_star_mem⟩ : W)} := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hy_star_ker
    · rw [finrank_span_singleton (fun h => hy_star_ne (congrArg Subtype.val h)), hker_dim]
  rw [hspan, Submodule.mem_span_singleton] at hy'_ker
  obtain ⟨c, hc⟩ := hy'_ker
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end Part1_ThreePointRank

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN
