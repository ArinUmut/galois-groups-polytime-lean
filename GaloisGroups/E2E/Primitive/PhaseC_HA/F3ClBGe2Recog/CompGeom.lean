import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetAOrth

/-!
# Completeness of Stage 1 Geometry: Pure-Tensor Orbital Graphs, Slices, Foliations, Coordinates

Proves:
1. `C2PureGraph`: pure-tensor orbital graph `Γ ∈ graphs` (`N_Γ(x) = x + S_A ⊗ W_B`, `span W_B = ⊤`).
2. `c2_tmul_sub_tmul_eq_tmul`: rank-1 difference lemma for pure tensors.
3. Exact completeness of `c2RootSlicesAt`, `c2CloseSliceBFS`, `c2RowSpacesAt`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Pure-tensor orbital graphs and rank-1 difference lemma -/

/-- Pure-tensor orbital graph package on `Fin Γ.N` identified with `A ⊗_{K_q} B` via `τ`. -/
structure C2PureGraph {p f₀ dQ a₀ b : ℕ} [Fact p.Prime]
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    (Γ : GraphData)
    (τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))
    (SA : C2GoodSetA alg X G''_A) where
  WB : Set (Fin b → GaloisField p f₀)
  wb_zero_nmem : (0 : Fin b → GaloisField p f₀) ∉ WB
  wb_smul_closed : ∀ c : GaloisField p f₀, c ≠ 0 → ∀ w ∈ WB, c • w ∈ WB
  wb_span_top : Submodule.span (GaloisField p f₀) WB = ⊤
  adj_iff : letI := alg
    ∀ x y : Fin Γ.N, c2Adj Γ x y = true ↔ ∃ v ∈ SA.SA, ∃ w ∈ WB, τ y - τ x = v ⊗ₜ[GaloisField p f₀] w

/-- Any pure tensor `v ⊗ₜ w` with `v ≠ 0` and `w ≠ 0` is nonzero, and `v₁ ⊗ₜ w₁ = v₂ ⊗ₜ w₂` iff
`∃ c ∈ K_q^×, v₂ = algebraMap c • v₁ ∧ w₂ = c⁻¹ • w₁`. -/
lemma c2_tmul_ne_zero {K_q K_Q : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    {a₀ b : ℕ} {v : Fin a₀ → K_Q} {w : Fin b → K_q} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[K_q] w ≠ 0 := fun h => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hw
  have h0 := congrFun (congrFun (congrArg (c2MatTensorEquiv (K_q := K_q) (K_Q := K_Q) a₀ b).symm h) i) m
  rw [c2MatTensorEquiv_symm_tmul, map_zero] at h0
  exact (mul_ne_zero ((map_ne_zero (algebraMap K_q K_Q)).2 hm) hi) h0

lemma c2_tmul_eq_tmul_iff {K_q K_Q : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    {a₀ b : ℕ} {v₁ v₂ : Fin a₀ → K_Q} {w₁ w₂ : Fin b → K_q}
    (hv₁ : v₁ ≠ 0) (hw₁ : w₁ ≠ 0) :
    v₁ ⊗ₜ[K_q] w₁ = v₂ ⊗ₜ[K_q] w₂ ↔
      ∃ c : K_q, c ≠ 0 ∧ v₂ = c • v₁ ∧ w₂ = c⁻¹ • w₁ := by
  constructor
  · intro h
    obtain ⟨m0, hm0⟩ := Function.ne_iff.1 hw₁
    have hmat : ∀ i m, algebraMap K_q K_Q (w₁ m) * v₁ i = algebraMap K_q K_Q (w₂ m) * v₂ i := fun i m => by
      have := congrFun (congrFun (congrArg (c2MatTensorEquiv (K_q := K_q) (K_Q := K_Q) a₀ b).symm h) i) m
      simpa only [c2MatTensorEquiv_symm_tmul] using this
    have hw2_m0 : w₂ m0 ≠ 0 := fun h0 => by
      obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv₁
      have hm := hmat i0 m0; rw [h0, map_zero, zero_mul] at hm
      exact mul_ne_zero ((map_ne_zero _).2 hm0) hi0 hm
    let c : K_q := w₁ m0 * (w₂ m0)⁻¹
    have hc : c ≠ 0 := mul_ne_zero hm0 (inv_ne_zero hw2_m0)
    refine ⟨c, hc, funext fun i => ?_, funext fun m => ?_⟩
    · have hm := hmat i m0
      rw [Pi.smul_apply, Algebra.smul_def]
      have h1 := congrArg ((algebraMap K_q K_Q (w₂ m0))⁻¹ * ·) hm
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hw2_m0), one_mul] at h1
      rw [← h1, map_mul, map_inv₀]; ring
    · obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv₁
      have hm := hmat i0 m; have hm0' := hmat i0 m0
      have hv2_i0 : v₂ i0 = algebraMap K_q K_Q c * v₁ i0 := by
        have h1 := congrArg ((algebraMap K_q K_Q (w₂ m0))⁻¹ * ·) hm0'
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hw2_m0), one_mul] at h1
        rw [← h1, map_mul, map_inv₀]; ring
      rw [hv2_i0, ← mul_assoc, ← map_mul] at hm
      have h2 := (algebraMap K_q K_Q).injective (mul_right_cancel₀ hi0 hm)
      change w₂ m = c⁻¹ * w₁ m
      rw [h2, mul_comm (w₂ m) c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · rintro ⟨c, hc, rfl, rfl⟩
    rw [TensorProduct.smul_tmul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Rank-1 difference lemma: if `v ⊗ₜ w - v₁ ⊗ₜ w₁ = v' ⊗ₜ w'` with `v, v₁ ≠ 0` and `w, w₁ ≠ 0`,
then either `w ∈ K_q • w₁` or `v ∈ K_q • v₁`. -/
lemma c2_tmul_sub_tmul_eq_tmul {K_q K_Q : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    {a₀ b : ℕ} {v v₁ v' : Fin a₀ → K_Q} {w w₁ w' : Fin b → K_q}
    (hv : v ≠ 0) (hv₁ : v₁ ≠ 0) (hw : w ≠ 0) (hw₁ : w₁ ≠ 0)
    (heq : v ⊗ₜ[K_q] w - v₁ ⊗ₜ[K_q] w₁ = v' ⊗ₜ[K_q] w') :
    (∃ c : K_q, w = c • w₁) ∨ (∃ c : K_q, v = c • v₁) := by
  classical
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨hw_ind, hv_ind⟩
  have hmat : ∀ i m, algebraMap K_q K_Q (w m) * v i - algebraMap K_q K_Q (w₁ m) * v₁ i =
      algebraMap K_q K_Q (w' m) * v' i := fun i m => by
    have := congrFun (congrFun (congrArg (c2MatTensorEquiv (K_q := K_q) (K_Q := K_Q) a₀ b).symm heq) i) m
    simpa only [map_sub, Pi.sub_apply, c2MatTensorEquiv_symm_tmul] using this
  -- Since `w ∉ K_q • w₁` and `w₁ ≠ 0`, there exist `m1, m2 : Fin b` with `w m1 * w₁ m2 - w m2 * w₁ m1 ≠ 0`!
  have hdet_ex : ∃ m1 m2 : Fin b, w m1 * w₁ m2 - w m2 * w₁ m1 ≠ 0 := by
    obtain ⟨m2, hm2⟩ := Function.ne_iff.1 hw₁
    by_contra hall; push Not at hall
    apply hw_ind (w m2 * (w₁ m2)⁻¹)
    funext m1
    have h0 := sub_eq_zero.1 (hall m1 m2)
    have h1 := congrArg (· * (w₁ m2)⁻¹) h0
    rw [mul_assoc, mul_inv_cancel₀ hm2, mul_one] at h1
    change w m1 = w m2 * (w₁ m2)⁻¹ * w₁ m1
    rw [h1]; ring
  obtain ⟨m1, m2, hdet⟩ := hdet_ex
  let detQ : K_Q := algebraMap K_q K_Q (w m1 * w₁ m2 - w m2 * w₁ m1)
  have hdetQ : detQ ≠ 0 := (map_ne_zero _).2 hdet
  -- Eliminate `v₁` and `v` from rows `m1, m2` to express BOTH `v` and `v₁` as `K_q`-multiples of `v'`!
  let c_v : K_q := (w' m1 * w₁ m2 - w' m2 * w₁ m1) * (w m1 * w₁ m2 - w m2 * w₁ m1)⁻¹
  let c_v1 : K_q := (w m2 * w' m1 - w m1 * w' m2) * (w m1 * w₁ m2 - w m2 * w₁ m1)⁻¹
  have hv_eq : v = c_v • v' := funext fun i => by
    have h1 := hmat i m1; have h2 := hmat i m2
    have hcomb : detQ * v i = algebraMap K_q K_Q (w' m1 * w₁ m2 - w' m2 * w₁ m1) * v' i := by
      simp only [detQ, map_sub, map_mul]
      linear_combination algebraMap K_q K_Q (w₁ m2) * h1 - algebraMap K_q K_Q (w₁ m1) * h2
    have h3 := congrArg (detQ⁻¹ * ·) hcomb
    rw [← mul_assoc, inv_mul_cancel₀ hdetQ, one_mul] at h3
    rw [Pi.smul_apply, Algebra.smul_def, h3,
      show c_v = (w' m1 * w₁ m2 - w' m2 * w₁ m1) * (w m1 * w₁ m2 - w m2 * w₁ m1)⁻¹ from rfl,
      map_mul, map_inv₀]; change _ = algebraMap K_q K_Q _ * detQ⁻¹ * v' i; ring
  have hv1_eq : v₁ = c_v1 • v' := funext fun i => by
    have h1 := hmat i m1; have h2 := hmat i m2
    have hcomb : detQ * v₁ i = algebraMap K_q K_Q (w m2 * w' m1 - w m1 * w' m2) * v' i := by
      simp only [detQ, map_sub, map_mul]
      linear_combination algebraMap K_q K_Q (w m2) * h1 - algebraMap K_q K_Q (w m1) * h2
    have h3 := congrArg (detQ⁻¹ * ·) hcomb
    rw [← mul_assoc, inv_mul_cancel₀ hdetQ, one_mul] at h3
    rw [Pi.smul_apply, Algebra.smul_def, h3,
      show c_v1 = (w m2 * w' m1 - w m1 * w' m2) * (w m1 * w₁ m2 - w m2 * w₁ m1)⁻¹ from rfl,
      map_mul, map_inv₀]; change _ = algebraMap K_q K_Q _ * detQ⁻¹ * v' i; ring
  have hc1_nz : c_v1 ≠ 0 := fun h0 => hv₁ (by rw [hv1_eq, h0, zero_smul])
  exact hv_ind (c_v * c_v1⁻¹) (by rw [hv_eq, hv1_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hc1_nz, mul_one])

/-- Existence of a pure-tensor orbital graph `Γ ∈ (symOrbitalGraphsP f a).run O` for ANY nonzero
`w₀ ∈ B`, with `w₀ ∈ WB` and `span K_q WB = ⊤`! -/
lemma c2_pureGraph_exists {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p f₀ dQ a₀ b : ℕ} [Fact p.Prime] (ha0 : 1 ≤ a₀) (hb : 2 ≤ b)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (hPrim : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
    (src0 : Fin f.natDegree)
    (τ : Fin f.natDegree ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))
    (hτ0 : τ src0 = 0)
    {G'' : Subgroup (Perm (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)))}
    (hG_trans : ∀ t, τ.symm.permCongr (Equiv.addLeft t) ∈ GalLab f ℓ)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ g'' ∈ G'', ∀ x, τ (g x) = g'' (τ x) + τ (g src0))
    (hG_lift : ∀ g'' ∈ G'', τ.symm.permCongr g'' ∈ GalLab f ℓ)
    (hG''_add : letI := alg; ∀ g'' ∈ G'', ∀ u v, (g'' : Perm _) (u + v) = g'' u + g'' v)
    (hG''_split : letI := alg; ∀ g'' ∈ G'', ∃ (gA : Perm (Fin a₀ → GaloisField p dQ))
      (gB : Perm (Fin b → GaloisField p f₀)),
      (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
      (∀ (c : GaloisField p f₀) w, ∃ σB : GaloisField p f₀ ≃+* GaloisField p f₀, gB (c • w) = σB c • gB w) ∧
      ∀ u w, (g'' : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    (hG''_A_mem : letI := alg; ∀ g'' ∈ G'', ∀ (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
      (∀ u w, (g'' : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w) → gA ∈ G''_A)
    (hXt_in : letI := alg; ∀ x ∈ X, ∃ g'' ∈ G'', ∀ u w, (g'' : Perm _) (u ⊗ₜ[GaloisField p f₀] w) = x u ⊗ₜ[GaloisField p f₀] w)
    (SA : C2GoodSetA alg X G''_A)
    (w₀ : Fin b → GaloisField p f₀) (hw₀ : w₀ ≠ 0) :
    ∃ (Γ : GraphData) (_ : Γ ∈ (symOrbitalGraphsP f a).run O) (hN : Γ.N = f.natDegree),
      ∃ pg : C2PureGraph alg Γ ((finCongr hN).trans τ) SA, w₀ ∈ pg.WB := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q; let V := TensorProduct K_q A B
  obtain ⟨v₀, hv₀⟩ := SA.nonempty
  have hv₀_nz : v₀ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀)
  have hne0 : src0 ≠ τ.symm (v₀ ⊗ₜ[K_q] w₀) := fun h =>
    c2_tmul_ne_zero hv₀_nz hw₀ (by rw [← Equiv.apply_symm_apply τ (v₀ ⊗ₜ[K_q] w₀), ← h, hτ0])
  let x₀ : Fin 2 ↪ Fin f.natDegree := ⟨![src0, τ.symm (v₀ ⊗ₜ[K_q] w₀)], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hij
    · rfl
    · exact absurd hij hne0
    · exact absurd hij.symm hne0
    · rfl⟩
  obtain ⟨Γ, hΓ_mem, hN, hsymm, hirr, hadj⟩ := (symOrbitalGraphsP_spec hO hg).2 x₀
  let WB : Set B := {w : B | ∃ c : K_q, c ≠ 0 ∧ ∃ g'' ∈ G'', ∃ (gA : Perm A) (gB : Perm B),
    (∀ u w', (g'' : Perm V) (u ⊗ₜ[K_q] w') = gA u ⊗ₜ[K_q] gB w') ∧ w = c • gB w₀}
  have hWB_w0 : w₀ ∈ WB := ⟨1, one_ne_zero, 1, G''.one_mem, 1, 1, fun _ _ => rfl, by simp⟩
  have hWB_nz : (0 : B) ∉ WB := by
    rintro ⟨c, hc, g'', hg'', gA, gB, htm, h0⟩
    have hgB_w0 : gB w₀ = 0 := (smul_eq_zero.1 h0.symm).resolve_left hc
    have h1 := htm v₀ w₀
    rw [hgB_w0, TensorProduct.tmul_zero] at h1
    have hg0 : (g'' : Perm V) 0 = 0 := by
      have h := hG''_add g'' hg'' 0 0; rw [add_zero] at h
      exact (add_left_cancel (a := g'' 0) (by rw [add_zero]; exact h)).symm
    exact c2_tmul_ne_zero hv₀_nz hw₀ (g''.injective (h1.trans hg0.symm))
  have hWB_smul : ∀ c : K_q, c ≠ 0 → ∀ w ∈ WB, c • w ∈ WB := by
    rintro c hc w ⟨c', hc', g'', hg'', gA, gB, htm, rfl⟩
    exact ⟨c * c', mul_ne_zero hc hc', g'', hg'', gA, gB, htm, smul_smul c c' (gB w₀)⟩
  -- `span K_q WB = ⊤` by `c2_G''_irred_on_B`!
  have hWB_span : Submodule.span K_q WB = ⊤ := by
    have hinv : ∀ g'' ∈ G'', ∀ (gA : Perm A) (gB : Perm B),
        (∀ u w, (g'' : Perm V) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w) →
        ∀ w ∈ Submodule.span K_q WB, gB w ∈ Submodule.span K_q WB := by
      intro g'' hg'' gA gB htm w hw
      obtain ⟨gA', gB', _, hgB'_add, hgB'_smul, htm'⟩ := hG''_split g'' hg''
      -- `gB` and `gB'` agree up to a nonzero `K_q`-scalar `c₀`!
      have hc₀_ex : ∃ c₀ : K_q, c₀ ≠ 0 ∧ ∀ y : B, gB y = c₀ • gB' y := by
        obtain ⟨u0, hu0⟩ := SA.nonempty
        have hu0_nz : u0 ≠ 0 := fun h => SA.zero_nmem (h ▸ hu0)
        have hAg : gA u0 ≠ 0 := fun h0 => by
          have hg0 : (g'' : Perm V) 0 = 0 := by
            have h := hG''_add g'' hg'' 0 0; rw [add_zero] at h
            exact (add_left_cancel (a := g'' 0) (by rw [add_zero]; exact h)).symm
          exact c2_tmul_ne_zero hu0_nz hw₀ (g''.injective ((htm u0 w₀).trans (by rw [h0, TensorProduct.zero_tmul, hg0])))
        have hBg : gB w₀ ≠ 0 := fun h0 => by
          have hg0 : (g'' : Perm V) 0 = 0 := by
            have h := hG''_add g'' hg'' 0 0; rw [add_zero] at h
            exact (add_left_cancel (a := g'' 0) (by rw [add_zero]; exact h)).symm
          exact c2_tmul_ne_zero hu0_nz hw₀ (g''.injective ((htm u0 w₀).trans (by rw [h0, TensorProduct.tmul_zero, hg0])))
        have heq0 := (htm u0 w₀).symm.trans (htm' u0 w₀)
        obtain ⟨c, hc, hA0, hcw⟩ := (c2_tmul_eq_tmul_iff hAg hBg).1 heq0
        refine ⟨c, hc, fun y => ?_⟩
        by_cases hy : y = 0
        · subst hy
          have hgB'0 : gB' 0 = 0 := by
            have h := hgB'_add 0 0; rw [add_zero] at h
            exact (add_left_cancel (a := gB' 0) (by rw [add_zero]; exact h)).symm
          have h1 := (htm u0 0).symm.trans (htm' u0 0)
          rw [hgB'0, TensorProduct.tmul_zero] at h1
          have hgB0 : gB 0 = 0 := by by_contra hne; exact c2_tmul_ne_zero hAg hne h1
          rw [hgB0, hgB'0, smul_zero]
        · have hBg' : gB' y ≠ 0 := fun h0 => by
            have hgB'0 : gB' 0 = 0 := by
              have h := hgB'_add 0 0; rw [add_zero] at h
              exact (add_left_cancel (a := gB' 0) (by rw [add_zero]; exact h)).symm
            exact hy (gB'.injective (h0.trans hgB'0.symm))
          have h1 := (htm' u0 y).symm.trans (htm u0 y)
          have hAg' : gA' u0 ≠ 0 := fun h0 => hAg ((smul_eq_zero.1 (hA0.symm.trans h0)).resolve_left hc)
          obtain ⟨c1, hc1, hA1, hB1⟩ := (c2_tmul_eq_tmul_iff hAg' hBg').1 h1
          have hcc1 : (c1 * c - 1) • gA u0 = 0 := by
            rw [sub_smul, one_smul, mul_smul, ← hA0, ← hA1, sub_self]
          have hc1c : c1 * c = 1 := sub_eq_zero.1 ((smul_eq_zero.1 hcc1).resolve_right hAg)
          have hc1inv : c1⁻¹ = c := inv_eq_of_mul_eq_one_right hc1c
          rw [hB1, hc1inv]
      obtain ⟨c₀, hc₀, hBeq⟩ := hc₀_ex
      rw [hBeq w]
      refine Submodule.smul_mem _ c₀ ?_
      induction hw using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨c1, hc1, g₁, hg₁, gA₁, gB₁, htm₁, rfl⟩
        obtain ⟨σB, hσB⟩ := hgB'_smul c1 (gB₁ w₀)
        rw [hσB]
        refine Submodule.smul_mem _ (σB c1) (Submodule.subset_span ?_)
        refine ⟨1, one_ne_zero, g'' * g₁, G''.mul_mem hg'' hg₁, gA' * gA₁, gB' * gB₁, fun u y => ?_, by simp⟩
        rw [Perm.mul_apply, htm₁, htm', Perm.mul_apply, Perm.mul_apply]
      | zero =>
        have hgB'0 : gB' 0 = 0 := by
          have h := hgB'_add 0 0; rw [add_zero] at h
          exact (add_left_cancel (a := gB' 0) (by rw [add_zero]; exact h)).symm
        rw [hgB'0]; exact Submodule.zero_mem _
      | add x y _ _ ihx ihy => rw [hgB'_add]; exact Submodule.add_mem _ ihx ihy
      | smul r x _ ihx =>
        obtain ⟨σB, hσB⟩ := hgB'_smul r x; rw [hσB]; exact Submodule.smul_mem _ (σB r) ihx
    have hlin' : ∀ g ∈ GalLab f ℓ, ∃ g'' ∈ G'', ∀ x, τ (g x) = g'' (τ x) + τ (g (τ.symm 0)) := fun g hg => by
      obtain ⟨g'', hg'', hgx⟩ := hG_lin g hg
      have h0 : τ.symm 0 = src0 := τ.injective (by simp [hτ0])
      exact ⟨g'', hg'', fun x => by rw [h0]; exact hgx x⟩
    have hsp := c2_G''_irred_on_B ha0 hb alg hPrim τ hG_trans hlin' hG''_add
      (fun g'' hg'' => by obtain ⟨gA, gB, _, _, _, htm⟩ := hG''_split g'' hg''; exact ⟨gA, gB, htm⟩)
      (Submodule.span K_q WB) hinv
    refine hsp.resolve_left fun hbot => hw₀ ?_
    have hm : w₀ ∈ (⊥ : Submodule K_q B) := hbot ▸ Submodule.subset_span hWB_w0
    exact hm
  refine ⟨Γ, hΓ_mem, hN, ⟨WB, hWB_nz, hWB_smul, hWB_span, fun x y => ?_⟩, hWB_w0⟩
  -- Prove `c2Adj Γ x y = true ↔ ∃ v ∈ SA.SA, ∃ w ∈ WB, τ' y - τ' x = v ⊗ₜ w`
  let τ' : Fin Γ.N ≃ V := (finCongr hN).trans τ
  have hadj_iff : c2Adj Γ x y = true ↔ Γ.toGraph.Adj x y := by
    simp [c2Adj, GraphData.toGraph]
  rw [hadj_iff]
  have h1 := hadj (finCongr hN x) (finCongr hN y)
  have hx_cast : finCongr hN.symm (finCongr hN x) = x := Fin.ext rfl
  have hy_cast : finCongr hN.symm (finCongr hN y) = y := Fin.ext rfl
  rw [hx_cast, hy_cast] at h1
  rw [h1]
  have hx0_0 : x₀ 0 = src0 := rfl
  have hx0_1 : x₀ 1 = τ.symm (v₀ ⊗ₜ[K_q] w₀) := rfl
  constructor
  · rintro (⟨π, hπ, h0, h1⟩ | ⟨π, hπ, h0, h1⟩)
    · rw [hx0_0] at h0; rw [hx0_1] at h1
      obtain ⟨g'', hg'', hgx⟩ := hG_lin π hπ
      have hdiff : τ' y - τ' x = g'' (v₀ ⊗ₜ[K_q] w₀) := by
        change τ (finCongr hN y) - τ (finCongr hN x) = _
        rw [← h0, ← h1, hgx (τ.symm (v₀ ⊗ₜ[K_q] w₀)), Equiv.apply_symm_apply, add_sub_cancel_right]
      obtain ⟨gA, gB, _, _, _, htm⟩ := hG''_split g'' hg''
      rw [htm] at hdiff
      exact ⟨gA v₀, SA.G''_pres gA (hG''_A_mem g'' hg'' gA gB htm) v₀ hv₀,
        gB w₀, ⟨1, one_ne_zero, g'', hg'', gA, gB, htm, by simp⟩, hdiff⟩
    · rw [hx0_0] at h0; rw [hx0_1] at h1
      obtain ⟨g'', hg'', hgx⟩ := hG_lin π hπ
      have hdiff : τ' x - τ' y = g'' (v₀ ⊗ₜ[K_q] w₀) := by
        change τ (finCongr hN x) - τ (finCongr hN y) = _
        rw [← h0, ← h1, hgx (τ.symm (v₀ ⊗ₜ[K_q] w₀)), Equiv.apply_symm_apply, add_sub_cancel_right]
      obtain ⟨gA, gB, _, _, _, htm⟩ := hG''_split g'' hg''
      rw [htm] at hdiff
      refine ⟨(-1 : K_Q) • gA v₀, SA.smul_closed (-1) (neg_ne_zero.2 one_ne_zero) _
          (SA.G''_pres gA (hG''_A_mem g'' hg'' gA gB htm) v₀ hv₀),
        gB w₀, ⟨1, one_ne_zero, g'', hg'', gA, gB, htm, by simp⟩, ?_⟩
      rw [neg_one_smul, TensorProduct.neg_tmul, ← hdiff, neg_sub]
  · rintro ⟨v, hv, w, ⟨c, hc, g'', hg'', gA, gB, htm, rfl⟩, hdiff⟩
    left
    have hv' : (algebraMap K_q K_Q c) • v ∈ SA.SA :=
      SA.smul_closed _ ((map_ne_zero _).2 hc) v hv
    have hgAv₀ : gA v₀ ∈ SA.SA := SA.G''_pres gA (hG''_A_mem g'' hg'' gA gB htm) v₀ hv₀
    obtain ⟨xA, hxA, hxA_eq⟩ := SA.X_trans (gA v₀) hgAv₀ ((algebraMap K_q K_Q c) • v) hv'
    obtain ⟨gx, hgx_mem, hgx_tm⟩ := hXt_in xA hxA
    let g_tot : Perm V := gx * g''
    have hg_tot_mem : g_tot ∈ G'' := G''.mul_mem hgx_mem hg''
    let π_lin : Perm (Fin f.natDegree) := τ.symm.permCongr g_tot
    let π_tr : Perm (Fin f.natDegree) := τ.symm.permCongr (Equiv.addLeft (τ' x))
    let π : Perm (Fin f.natDegree) := π_tr * π_lin
    refine ⟨π, (GalLab f ℓ).mul_mem (hG_trans (τ' x)) (hG_lift g_tot hg_tot_mem), ?_, ?_⟩
    · rw [hx0_0]; apply τ.injective
      have hg0 : (g_tot : Perm V) 0 = 0 := by
        have h := hG''_add g_tot hg_tot_mem 0 0; rw [add_zero] at h
        exact (add_left_cancel (a := g_tot 0) (by rw [add_zero]; exact h)).symm
      simp only [π, π_tr, π_lin, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply, hτ0, hg0]
      change τ' x + 0 = τ (finCongr hN x)
      rw [add_zero]; rfl
    · rw [hx0_1]; apply τ.injective
      simp only [π, π_tr, π_lin, Perm.mul_apply, Equiv.permCongr_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
      have hgt : g_tot (v₀ ⊗ₜ[K_q] w₀) = v ⊗ₜ[K_q] (c • gB w₀) := by
        change gx (g'' (v₀ ⊗ₜ[K_q] w₀)) = _
        rw [htm, hgx_tm, hxA_eq]
        have hsm : algebraMap K_q K_Q c • v = c • v := funext fun i => by simp only [A, Pi.smul_apply, Algebra.smul_def]; rfl
        rw [hsm]; exact TensorProduct.smul_tmul c v (gB w₀)
      change τ' x + g_tot (v₀ ⊗ₜ[K_q] w₀) = τ (finCongr hN y)
      rw [hgt, ← hdiff, add_sub_cancel]; rfl

/-! ### Section 2: Common-neighbor bounds and exact slices / row spaces -/

/-- Cardinality bounds on `c2Nbrs Γ x` (`2 * Q^{a₀ - 2} ≤ |N(x)| ≤ Q^{a₀ + b}`). -/
lemma c2_nbrs_card_bounds {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pg : C2PureGraph alg Γ τ SA) (x : Fin Γ.N) :
    2 * (p ^ dQ) ^ (a₀ - 2) ≤ (c2Nbrs Γ x).length ∧ (c2Nbrs Γ x).length ≤ (p ^ dQ) ^ (a₀ + b) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hqcard : Fintype.card K_q = p ^ f₀ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f₀ (by omega)
  have hnd : (c2Nbrs Γ x).Nodup := (List.nodup_finRange Γ.N).filter _
  have hlen_card : (c2Nbrs Γ x).length = Nat.card {y : Fin Γ.N // c2Adj Γ x y = true} := by
    rw [← List.toFinset_card_of_nodup hnd, Nat.card_eq_fintype_card]
    have hset : (c2Nbrs Γ x).toFinset = Finset.univ.filter (fun y => c2Adj Γ x y = true) := by
      ext y; simp [c2Nbrs]
    rw [hset, Fintype.card_subtype]
  rw [hlen_card]
  constructor
  · -- Pick 2 `K_q`-linearly independent `w₁, w₂ ∈ pg.WB` (since `span WB = ⊤` and `2 ≤ b`)!
    have h2 : ∃ w₁ ∈ pg.WB, ∃ w₂ ∈ pg.WB, ∀ c : K_q, w₂ ≠ c • w₁ := by
      have hne1 : pg.WB.Nonempty := by
        by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
        have hbot : (⊤ : Submodule K_q B) = ⊥ := by rw [← pg.wb_span_top, he, Submodule.span_empty]
        have hdim : Module.finrank K_q B = 0 := by rw [← finrank_top, hbot, finrank_bot]
        rw [Module.finrank_fin_fun] at hdim; omega
      obtain ⟨w₁, hw₁⟩ := hne1
      have hne2 : ∃ w₂ ∈ pg.WB, w₂ ∉ Submodule.span K_q ({w₁} : Set B) := by
        by_contra hall; push Not at hall
        have hle : Submodule.span K_q pg.WB ≤ Submodule.span K_q ({w₁} : Set B) := Submodule.span_le.2 hall
        rw [pg.wb_span_top, top_le_iff] at hle
        have hdim := finrank_span_le_card (R := K_q) ({w₁} : Set B)
        rw [hle, finrank_top, Module.finrank_fin_fun, Set.toFinset_singleton, Finset.card_singleton] at hdim
        omega
      obtain ⟨w₂, hw₂, hw₂_n⟩ := hne2
      exact ⟨w₁, hw₁, w₂, hw₂, fun c hc => hw₂_n (Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩)⟩
    obtain ⟨w₁, hw₁, w₂, hw₂, hind⟩ := h2
    have hw₁_nz : w₁ ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw₁)
    have hw₂_nz : w₂ ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw₂)
    let inj : Bool × SA.SA → {y : Fin Γ.N // c2Adj Γ x y = true} := fun ⟨fl, v⟩ =>
      ⟨τ.symm (τ x + v.1 ⊗ₜ[K_q] (if fl then w₁ else w₂)),
        (pg.adj_iff x _).2 ⟨v.1, v.2, if fl then w₁ else w₂, by cases fl; exact hw₂; exact hw₁,
          by simp only [Equiv.apply_symm_apply, add_sub_cancel_left]; rfl⟩⟩
    have hinj : Function.Injective inj := by
      rintro ⟨f₁, v₁⟩ ⟨f₂, v₂⟩ h
      have htm : v₁.1 ⊗ₜ[K_q] (if f₁ then w₁ else w₂) = v₂.1 ⊗ₜ[K_q] (if f₂ then w₁ else w₂) := by
        have h0 := congrArg (fun z => τ z.1 - τ x) h
        simpa only [inj, Equiv.apply_symm_apply, add_sub_cancel_left] using h0
      have hv₁_nz : v₁.1 ≠ 0 := fun h0 => SA.zero_nmem (h0 ▸ v₁.2)
      cases f₁ <;> cases f₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at htm
      · obtain ⟨c, hc, hv_eq, hw_eq⟩ := (c2_tmul_eq_tmul_iff hv₁_nz hw₂_nz).1 htm
        have hc1 : c⁻¹ = 1 := sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, one_smul, ← hw_eq, sub_self])).resolve_right hw₂_nz)
        have hc1' : c = 1 := inv_inj.1 (hc1.trans inv_one.symm)
        exact Prod.ext rfl (Subtype.ext (by rw [hv_eq, hc1', one_smul]))
      · exfalso; obtain ⟨c, hc, _, hw_eq⟩ := (c2_tmul_eq_tmul_iff hv₁_nz hw₂_nz).1 htm
        exact hind c (by rw [hw_eq, smul_smul, mul_inv_cancel₀ hc, one_smul])
      · exfalso; obtain ⟨c, hc, _, hw_eq⟩ := (c2_tmul_eq_tmul_iff hv₁_nz hw₁_nz).1 htm
        exact hind c⁻¹ hw_eq
      · obtain ⟨c, hc, hv_eq, hw_eq⟩ := (c2_tmul_eq_tmul_iff hv₁_nz hw₁_nz).1 htm
        have hc1 : c⁻¹ = 1 := sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, one_smul, ← hw_eq, sub_self])).resolve_right hw₁_nz)
        have hc1' : c = 1 := inv_inj.1 (hc1.trans inv_one.symm)
        exact Prod.ext rfl (Subtype.ext (by rw [hv_eq, hc1', one_smul]))
    have hle := Nat.card_le_card_of_injective inj hinj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle
    exact (Nat.mul_le_mul_left 2 SA.card_ge).trans hle
  · -- Upper bound: every `y ∈ N(x)` corresponds to `(v, w) ∈ A × B`, so `|N(x)| ≤ |A| * |B| = Q^{a₀} * q^b ≤ Q^{a₀ + b}`!
    let surj : A × B → Option {y : Fin Γ.N // c2Adj Γ x y = true} := fun ⟨v, w⟩ =>
      if h : c2Adj Γ x (τ.symm (τ x + v ⊗ₜ[K_q] w)) = true then some ⟨_, h⟩ else none
    let pick : {y : Fin Γ.N // c2Adj Γ x y = true} → A × B := fun y =>
      let h := (pg.adj_iff x y.1).1 y.2
      (h.choose, h.choose_spec.2.choose)
    have hpick_inj : Function.Injective pick := fun y₁ y₂ h => by
      have h1 := ((pg.adj_iff x y₁.1).1 y₁.2).choose_spec.2.choose_spec.2
      have h2 := ((pg.adj_iff x y₂.1).1 y₂.2).choose_spec.2.choose_spec.2
      have hv : pick y₁ = pick y₂ := h
      have hteq : τ y₁.1 - τ x = τ y₂.1 - τ x := by
        rw [h1, h2]; change (pick y₁).1 ⊗ₜ[K_q] (pick y₁).2 = (pick y₂).1 ⊗ₜ[K_q] (pick y₂).2; rw [hv]
      exact Subtype.ext (τ.injective (sub_left_inj.1 hteq))
    have hle := Nat.card_le_card_of_injective pick hpick_inj
    simp only [A, B, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, hQcard, hqcard, Fintype.card_fin] at hle
    rw [Nat.card_eq_fintype_card]
    refine hle.trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.out.pos hfdQ) b)

/-- Same-slice common neighbor count strictly exceeds `Nat.sqrt (c2Nbrs Γ x).length`. -/
lemma c2_common_same_slice {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pg : C2PureGraph alg Γ τ SA)
    (x u u' : Fin Γ.N) {v₁ v₂ : Fin a₀ → GaloisField p dQ} {w : Fin b → GaloisField p f₀}
    (hv₁ : v₁ ∈ SA.SA) (hv₂ : v₂ ∈ SA.SA) (hw : w ∈ pg.WB) (huu' : u ≠ u')
    (hu : letI := alg; τ u - τ x = v₁ ⊗ₜ[GaloisField p f₀] w)
    (hu' : letI := alg; τ u' - τ x = v₂ ⊗ₜ[GaloisField p f₀] w) :
    Nat.sqrt (c2Nbrs Γ x).length < c2CommonIn Γ (c2Nbrs Γ x) u u' := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  have hv12 : v₁ ≠ v₂ := fun h => huu' (τ.injective (sub_left_inj.1 (hu.trans (h ▸ hu'.symm))))
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hge : (p ^ dQ) ^ (a₀ - 4) ≤ c2CommonIn Γ (c2Nbrs Γ x) u u' := by
    have hnd : ((c2Nbrs Γ x).filter fun z => c2Adj Γ u z && c2Adj Γ u' z).Nodup :=
      ((List.nodup_finRange Γ.N).filter _).filter _
    change _ ≤ ((c2Nbrs Γ x).filter fun z => c2Adj Γ u z && c2Adj Γ u' z).length
    rw [← List.toFinset_card_of_nodup hnd]
    refine (SA.common_ge v₁ hv₁ v₂ hv₂ hv12).trans ?_
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective
      (fun v => ⟨τ.symm (τ x + v.1 ⊗ₜ[K_q] w), by
        rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true]
        refine ⟨List.mem_filter.2 ⟨List.mem_finRange _, (pg.adj_iff x _).2 ⟨v.1, v.2.1, w, hw,
            by simp only [Equiv.apply_symm_apply, add_sub_cancel_left]; rfl⟩⟩,
          (pg.adj_iff u _).2 ⟨v.1 - v₁, v.2.2.1, w, hw, by
            rw [Equiv.apply_symm_apply, TensorProduct.sub_tmul, ← hu]; abel⟩,
          (pg.adj_iff u' _).2 ⟨v.1 - v₂, v.2.2.2, w, hw, by
            rw [Equiv.apply_symm_apply, TensorProduct.sub_tmul, ← hu']; abel⟩⟩⟩)
      (fun a b h => by
        have h0 := congrArg (fun z => τ z.1 - τ x) h
        simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at h0
        have ha_nz : a.1 ≠ 0 := fun h1 => SA.zero_nmem (h1 ▸ a.2.1)
        have hw_nz : w ≠ 0 := fun h1 => pg.wb_zero_nmem (h1 ▸ hw)
        obtain ⟨c, _, hv_eq, hw_eq⟩ := (c2_tmul_eq_tmul_iff ha_nz hw_nz).1 h0
        have hc1 : c⁻¹ = 1 := sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, one_smul, ← hw_eq, sub_self])).resolve_right hw_nz)
        have hc1' : c = 1 := inv_inj.1 (hc1.trans inv_one.symm)
        exact (Subtype.ext (by rw [hv_eq, hc1', one_smul])).symm)
  have hub := (c2_nbrs_card_bounds hf0 hfdQ ha0 hb alg pg x).2
  have hexp : a₀ + b < 2 * (a₀ - 4) := by omega
  have hsq : (c2Nbrs Γ x).length < ((p ^ dQ) ^ (a₀ - 4)) ^ 2 := by
    calc (c2Nbrs Γ x).length ≤ (p ^ dQ) ^ (a₀ + b) := hub
      _ < (p ^ dQ) ^ (2 * (a₀ - 4)) := Nat.pow_lt_pow_right (by omega) hexp
      _ = ((p ^ dQ) ^ (a₀ - 4)) ^ 2 := by rw [mul_comm, pow_mul]
  have hlt : Nat.sqrt (c2Nbrs Γ x).length < (p ^ dQ) ^ (a₀ - 4) := by
    rw [Nat.sqrt_lt']
    simpa [sq] using hsq
  exact lt_of_lt_of_le hlt hge

/-- Different-slice common neighbor count is at most `Nat.sqrt (c2Nbrs Γ x).length`. -/
lemma c2_common_diff_slice {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pg : C2PureGraph alg Γ τ SA)
    (x u u' : Fin Γ.N) {v₁ v₂ : Fin a₀ → GaloisField p dQ} {w₁ w₂ : Fin b → GaloisField p f₀}
    (hv₁ : v₁ ∈ SA.SA) (hv₂ : v₂ ∈ SA.SA) (hw₁ : w₁ ∈ pg.WB) (hw₂ : w₂ ∈ pg.WB)
    (hind : ∀ c : GaloisField p f₀, w₂ ≠ c • w₁)
    (hu : letI := alg; τ u - τ x = v₁ ⊗ₜ[GaloisField p f₀] w₁)
    (hu' : letI := alg; τ u' - τ x = v₂ ⊗ₜ[GaloisField p f₀] w₂) :
    c2CommonIn Γ (c2Nbrs Γ x) u u' ≤ Nat.sqrt (c2Nbrs Γ x).length := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hqcard : Fintype.card K_q = p ^ f₀ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f₀ (by omega)
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hq_le_Q : p ^ f₀ ≤ p ^ dQ := Nat.pow_le_pow_right hp.out.pos hfdQ
  have hv₁_nz : v₁ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₁)
  have hv₂_nz : v₂ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₂)
  have hw₁_nz : w₁ ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw₁)
  have hw₂_nz : w₂ ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw₂)
  -- Every common neighbor `z` lies in `(K_q • (v₂ ⊗ w₁)) ∪ (K_q • (v₁ ⊗ w₂)) ∪ (v₁ ⊗ B)`!
  let S : Finset (Fin Γ.N) :=
    (Finset.univ.image fun c : K_q => τ.symm (τ x + (c • v₂) ⊗ₜ[K_q] w₁)) ∪
    (Finset.univ.image fun c : K_q => τ.symm (τ x + (c • v₁) ⊗ₜ[K_q] w₂)) ∪
    (Finset.univ.image fun w : B => τ.symm (τ x + v₁ ⊗ₜ[K_q] w))
  have hsub : ((c2Nbrs Γ x).filter fun z => c2Adj Γ u z && c2Adj Γ u' z).toFinset ⊆ S := by
    intro z hz
    rw [List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hz
    have hxz : c2Adj Γ x z = true := (List.mem_filter.1 hz.1).2
    obtain ⟨v, hv, w, hw, hzx⟩ := (pg.adj_iff x z).1 hxz
    obtain ⟨va, _, wa, _, hzu⟩ := (pg.adj_iff u z).1 hz.2.1
    obtain ⟨vb, _, wb, _, hzu'⟩ := (pg.adj_iff u' z).1 hz.2.2
    have hv_nz : v ≠ 0 := fun h => SA.zero_nmem (h ▸ hv)
    have hw_nz : w ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw)
    have hdiff1 : v ⊗ₜ[K_q] w - v₁ ⊗ₜ[K_q] w₁ = va ⊗ₜ[K_q] wa := by rw [← hzx, ← hu, ← hzu]; abel
    have hdiff2 : v ⊗ₜ[K_q] w - v₂ ⊗ₜ[K_q] w₂ = vb ⊗ₜ[K_q] wb := by rw [← hzx, ← hu', ← hzu']; abel
    have h1 := c2_tmul_sub_tmul_eq_tmul hv_nz hv₁_nz hw_nz hw₁_nz hdiff1
    have h2 := c2_tmul_sub_tmul_eq_tmul hv_nz hv₂_nz hw_nz hw₂_nz hdiff2
    have hzeq : z = τ.symm (τ x + v ⊗ₜ[K_q] w) := τ.injective (by rw [Equiv.apply_symm_apply, ← hzx, add_sub_cancel])
    rw [hzeq]
    rcases h1 with ⟨c1, rfl⟩ | ⟨c1, rfl⟩
    · rcases h2 with ⟨c2, hc2⟩ | ⟨c2, rfl⟩
      · exfalso
        have hc2_nz : c2 ≠ 0 := fun h0 => hw_nz (by rw [hc2, h0, zero_smul])
        have h3 := congrArg (c2⁻¹ • ·) hc2
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hc2_nz, one_smul] at h3
        exact hind (c2⁻¹ * c1) h3.symm
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨c2 * c1, Finset.mem_univ _, ?_⟩))
        congr 2; rw [mul_comm, mul_smul, TensorProduct.smul_tmul]
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨c1 • w, Finset.mem_univ _, ?_⟩)
      rw [TensorProduct.smul_tmul]
  have hnd : ((c2Nbrs Γ x).filter fun z => c2Adj Γ u z && c2Adj Γ u' z).Nodup :=
    ((List.nodup_finRange Γ.N).filter _).filter _
  have hub_c : c2CommonIn Γ (c2Nbrs Γ x) u u' ≤ 3 * (p ^ f₀) ^ b := by
    change ((c2Nbrs Γ x).filter fun z => c2Adj Γ u z && c2Adj Γ u' z).length ≤ _
    rw [← List.toFinset_card_of_nodup hnd]
    refine (Finset.card_le_card hsub).trans ?_
    have hS_le : S.card ≤ Fintype.card K_q + Fintype.card K_q + Fintype.card B := by
      calc S.card ≤ ((Finset.univ.image fun c : K_q => τ.symm (τ x + (c • v₂) ⊗ₜ[K_q] w₁)) ∪
              (Finset.univ.image fun c : K_q => τ.symm (τ x + (c • v₁) ⊗ₜ[K_q] w₂))).card +
              (Finset.univ.image fun w : B => τ.symm (τ x + v₁ ⊗ₜ[K_q] w)).card := Finset.card_union_le _ _
        _ ≤ (Finset.univ.image fun c : K_q => τ.symm (τ x + (c • v₂) ⊗ₜ[K_q] w₁)).card +
              (Finset.univ.image fun c : K_q => τ.symm (τ x + (c • v₁) ⊗ₜ[K_q] w₂)).card +
              (Finset.univ.image fun w : B => τ.symm (τ x + v₁ ⊗ₜ[K_q] w)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ Fintype.card K_q + Fintype.card K_q + Fintype.card B :=
              Nat.add_le_add (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
                (Finset.card_image_le.trans (by simp))
    have hBcard : Fintype.card B = (p ^ f₀) ^ b := by rw [Fintype.card_fun, hqcard, Fintype.card_fin]
    have hq_le_qb : p ^ f₀ ≤ (p ^ f₀) ^ b := Nat.le_self_pow (by omega) _
    rw [hqcard, hBcard] at hS_le; omega
  have hlb := (c2_nbrs_card_bounds hf0 hfdQ ha0 hb alg pg x).1
  rw [Nat.le_sqrt]
  have h9 : 9 ≤ 2 * (p ^ dQ) ^ 3 := by
    have : 8 ≤ (p ^ dQ) ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ (p ^ dQ) ^ 3 := Nat.pow_le_pow_left hQ2 3
    omega
  have hexp : 2 * b + 3 ≤ a₀ - 2 := by omega
  calc c2CommonIn Γ (c2Nbrs Γ x) u u' * c2CommonIn Γ (c2Nbrs Γ x) u u'
      ≤ (3 * (p ^ f₀) ^ b) * (3 * (p ^ f₀) ^ b) := Nat.mul_le_mul hub_c hub_c
    _ = 9 * ((p ^ f₀) ^ (2 * b)) := by rw [two_mul, pow_add]; ring
    _ ≤ (2 * (p ^ dQ) ^ 3) * (p ^ dQ) ^ (2 * b) := Nat.mul_le_mul h9 (Nat.pow_le_pow_left hq_le_Q _)
    _ = 2 * (p ^ dQ) ^ (2 * b + 3) := by rw [mul_assoc, ← pow_add, add_comm 3]
    _ ≤ 2 * (p ^ dQ) ^ (a₀ - 2) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hexp)
    _ ≤ (c2Nbrs Γ x).length := hlb

/-- Exact completeness of `c2RootSlicesAt Γ x`: its elements are precisely the slices
`{y | ∃ v ∈ SA.SA, τ y - τ x = v ⊗ₜ w}` for `[w] ∈ [pg.WB]` (nodup, length `≥ 2`). -/
lemma c2RootSlicesAt_complete {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pg : C2PureGraph alg Γ τ SA) (x : Fin Γ.N) :
    letI := alg
    let K_q := GaloisField p f₀
    (∀ S ∈ c2RootSlicesAt Γ x, S.Nodup ∧ ∃ w ∈ pg.WB, ∀ y, y ∈ S ↔ ∃ v ∈ SA.SA, τ y - τ x = v ⊗ₜ[K_q] w) ∧
    (∀ w ∈ pg.WB, ∃! S, S ∈ c2RootSlicesAt Γ x ∧ ∀ y, y ∈ S ↔ ∃ v ∈ SA.SA, τ y - τ x = v ⊗ₜ[K_q] w) ∧
    2 ≤ (c2RootSlicesAt Γ x).length := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let thresh := Nat.sqrt (c2Nbrs Γ x).length
  let SG := c2SliceGraphAt Γ x thresh
  -- Characterize `SG.toGraph.Adj u u'`!
  have hsmul_alg : ∀ (c : K_q) (v : Fin a₀ → K_Q), algebraMap K_q K_Q c • v = c • v := fun c v =>
    funext fun i => by simp [Pi.smul_apply, Algebra.smul_def]
  have hSG_adj : ∀ u u' : Fin Γ.N, SG.toGraph.Adj u u' ↔
      u ≠ u' ∧ ∃ v₁ ∈ SA.SA, ∃ v₂ ∈ SA.SA, ∃ w ∈ pg.WB,
        τ u - τ x = v₁ ⊗ₜ[K_q] w ∧ τ u' - τ x = v₂ ⊗ₜ[K_q] w := by
    intro u u'
    have hgetD_bool : ∀ (a : Array Bool) (i : ℕ) (hi : i < a.size), a.getD i false = a[i]'hi := fun a i hi => by
      unfold Array.getD; rw [dif_pos hi]; rfl
    have hSG_adj_eq : ∀ a b : Fin Γ.N, SG.adj a b =
        ((a != b) && c2Adj Γ x a && c2Adj Γ x b && decide (thresh < c2CommonIn Γ (c2Nbrs Γ x) a b)) := fun a b => by
      unfold SG c2SliceGraphAt; dsimp only
      rw [hgetD_bool (Array.ofFn fun u : Fin Γ.N => c2Adj Γ x u) a.1 (by simp), Array.getElem_ofFn,
        hgetD_bool (Array.ofFn fun u : Fin Γ.N => c2Adj Γ x u) b.1 (by simp), Array.getElem_ofFn]
    have hsym : ∀ a b : Fin Γ.N, SG.adj a b = SG.adj b a := fun a b => by
      rw [hSG_adj_eq a b, hSG_adj_eq b a]
      have hne : (a != b) = (b != a) := by
        by_cases h : a = b
        · subst h; simp
        · simp [bne, h, Ne.symm h]
      have hflt : c2CommonIn Γ (c2Nbrs Γ x) a b = c2CommonIn Γ (c2Nbrs Γ x) b a := by
        unfold c2CommonIn; congr 1
        exact List.filter_congr fun z _ => Bool.and_comm _ _
      rw [hne, hflt]; cases (b != a) <;> cases c2Adj Γ x a <;> cases c2Adj Γ x b <;> rfl
    have hadj_eq : SG.toGraph.Adj u u' ↔ u ≠ u' ∧ c2Adj Γ x u = true ∧ c2Adj Γ x u' = true ∧
        thresh < c2CommonIn Γ (c2Nbrs Γ x) u u' := by
      have h0 : SG.toGraph.Adj u u' ↔ u ≠ u' ∧ (SG.adj u u' = true ∨ SG.adj u' u = true) := Iff.rfl
      rw [h0, hsym u' u, or_self, hSG_adj_eq u u']
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      tauto
    rw [hadj_eq]
    constructor
    · rintro ⟨hne, hu, hu', hgt⟩
      obtain ⟨v₁, hv₁, w₁, hw₁, heq1⟩ := (pg.adj_iff x u).1 hu
      obtain ⟨v₂, hv₂, w₂, hw₂, heq2⟩ := (pg.adj_iff x u').1 hu'
      by_cases hdep : ∃ c : K_q, w₂ = c • w₁
      · obtain ⟨c, rfl⟩ := hdep
        have hc : c ≠ 0 := fun h0 => pg.wb_zero_nmem (by rw [h0, zero_smul] at hw₂; exact hw₂)
        refine ⟨hne, v₁, hv₁, algebraMap K_q K_Q c • v₂, SA.smul_closed _ ((map_ne_zero _).2 hc) v₂ hv₂,
          w₁, hw₁, heq1, ?_⟩
        rw [heq2, hsmul_alg]; exact (TensorProduct.smul_tmul c v₂ w₁).symm
      · push Not at hdep
        have hle := c2_common_diff_slice hf0 hfdQ ha0 hb h6b alg pg x u u' hv₁ hv₂ hw₁ hw₂ hdep heq1 heq2
        omega
    · rintro ⟨hne, v₁, hv₁, v₂, hv₂, w, hw, heq1, heq2⟩
      exact ⟨hne, (pg.adj_iff x u).2 ⟨v₁, hv₁, w, hw, heq1⟩, (pg.adj_iff x u').2 ⟨v₂, hv₂, w, hw, heq2⟩,
        c2_common_same_slice hf0 hfdQ ha0 hb h6b alg pg x u u' hv₁ hv₂ hw hne heq1 heq2⟩
  -- Hence reachability in `SG` for `u ≠ u'` is literally same-slice membership!
  have hSG_reach : ∀ u u' : Fin Γ.N, SG.toGraph.Reachable u u' ↔
      u = u' ∨ ∃ v₁ ∈ SA.SA, ∃ v₂ ∈ SA.SA, ∃ w ∈ pg.WB,
        τ u - τ x = v₁ ⊗ₜ[K_q] w ∧ τ u' - τ x = v₂ ⊗ₜ[K_q] w := by
    intro u u'
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact Or.inl rfl
      | @cons a b c hab _ ih =>
        obtain ⟨hne, v₁, hv₁, v₂, hv₂, w, hw, ha, hb'⟩ := (hSG_adj a b).1 hab
        rcases ih with rfl | ⟨v₃, hv₃, v₄, hv₄, w', hw', hb'', hc⟩
        · exact Or.inr ⟨v₁, hv₁, v₂, hv₂, w, hw, ha, hb'⟩
        · have hv₂_nz : v₂ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₂)
          have hw_nz : w ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw)
          obtain ⟨c', hc', _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₂_nz hw_nz).1 (hb'.symm.trans hb'')
          refine Or.inr ⟨v₁, hv₁, algebraMap K_q K_Q c'⁻¹ • v₄,
            SA.smul_closed _ ((map_ne_zero _).2 (inv_ne_zero hc')) v₄ hv₄, w, hw, ha, ?_⟩
          rw [hc, hweq, hsmul_alg]; exact (TensorProduct.smul_tmul c'⁻¹ v₄ w).symm
    · rintro (rfl | ⟨v₁, hv₁, v₂, hv₂, w, hw, heq1, heq2⟩)
      · exact SimpleGraph.Reachable.refl u
      · by_cases hne : u = u'
        · subst hne; exact SimpleGraph.Reachable.refl u
        · exact SimpleGraph.Adj.reachable ((hSG_adj u u').2 ⟨hne, v₁, hv₁, v₂, hv₂, w, hw, heq1, heq2⟩)
  -- Helper: every slice has at least 2 elements (`|SA| ≥ Q^{a₀ - 2} ≥ 2^12 ≥ 2`)!
  have hSA_ge2 : ∃ v₁ ∈ SA.SA, ∃ v₂ ∈ SA.SA, v₁ ≠ v₂ := by
    obtain ⟨v₁, hv₁⟩ := SA.nonempty
    have hcard := SA.card_ge
    have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
    have hgt1 : 1 < Nat.card SA.SA := by
      have : 2 ≤ (p ^ dQ) ^ (a₀ - 2) := le_trans hQ2 (Nat.le_self_pow (by omega) _)
      omega
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := (Finite.one_lt_card_iff_nontrivial.1 hgt1)
    exact ⟨a, ha, b, hb, fun h => hab (Subtype.ext h)⟩
  have hpart1 : ∀ S ∈ c2RootSlicesAt Γ x, S.Nodup ∧ ∃ w ∈ pg.WB, ∀ y, y ∈ S ↔ ∃ v ∈ SA.SA, τ y - τ x = v ⊗ₜ[K_q] w := by
    intro S hS
    rcases List.mem_filter.1 hS with ⟨hS_comp, hS_len⟩
    have hS_nd := graphComponents_nodup SG S hS_comp
    have hgt1 : 1 < S.length := of_decide_eq_true hS_len
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ : ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ := by
      cases hSe : S with
      | nil => rw [hSe] at hgt1; simp at hgt1
      | cons a tl => cases tl with
        | nil => rw [hSe] at hgt1; simp at hgt1
        | cons b tl' =>
          rw [hSe] at hS_nd
          exact ⟨a, by simp, b, by simp, fun h => (List.nodup_cons.1 hS_nd).1 (h ▸ List.mem_cons_self)⟩
    have hreach := (graphComponents_same_iff SG u₁ u₂).1 ⟨S, hS_comp, hu₁, hu₂⟩
    rcases (hSG_reach u₁ u₂).1 hreach with hEq | ⟨v₁, hv₁, v₂, hv₂, w, hw, heq1, heq2⟩
    · exact absurd hEq hu12
    refine ⟨hS_nd, w, hw, fun y => ?_⟩
    constructor
    · intro hy
      have hr := (graphComponents_same_iff SG u₁ y).1 ⟨S, hS_comp, hu₁, hy⟩
      rcases (hSG_reach u₁ y).1 hr with rfl | ⟨v₁', hv₁', vy, hvy, w', hw', heq1', heqy⟩
      · exact ⟨v₁, hv₁, heq1⟩
      · have hv₁_nz : v₁ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₁)
        have hw_nz : w ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw)
        obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₁_nz hw_nz).1 (heq1.symm.trans heq1')
        exact ⟨algebraMap K_q K_Q c⁻¹ • vy, SA.smul_closed _ ((map_ne_zero _).2 (inv_ne_zero hc)) vy hvy,
          by rw [heqy, hweq, hsmul_alg]; exact (TensorProduct.smul_tmul c⁻¹ vy w).symm⟩
    · rintro ⟨vy, hvy, heqy⟩
      have hr := (hSG_reach u₁ y).2 (Or.inr ⟨v₁, hv₁, vy, hvy, w, hw, heq1, heqy⟩)
      obtain ⟨B', hB', hu₁', hy'⟩ := (graphComponents_same_iff SG u₁ y).2 hr
      rwa [graphComponents_disjoint SG S hS_comp B' hB' u₁ hu₁ hu₁']
  have hpart2 : ∀ w ∈ pg.WB, ∃! S, S ∈ c2RootSlicesAt Γ x ∧ ∀ y, y ∈ S ↔ ∃ v ∈ SA.SA, τ y - τ x = v ⊗ₜ[K_q] w := by
    intro w hw
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := hSA_ge2
    let u₁ := τ.symm (τ x + v₁ ⊗ₜ[K_q] w)
    let u₂ := τ.symm (τ x + v₂ ⊗ₜ[K_q] w)
    have hu12 : u₁ ≠ u₂ := fun h => by
      have h0 : v₁ ⊗ₜ[K_q] w = v₂ ⊗ₜ[K_q] w := by
        have := congrArg (fun z => τ z - τ x) h; simpa [u₁, u₂] using this
      have hv₁_nz : v₁ ≠ 0 := fun h' => SA.zero_nmem (h' ▸ hv₁)
      have hw_nz : w ≠ 0 := fun h' => pg.wb_zero_nmem (h' ▸ hw)
      obtain ⟨c, _, hv_eq, hw_eq⟩ := (c2_tmul_eq_tmul_iff hv₁_nz hw_nz).1 h0
      have hc1 : c⁻¹ = 1 := sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, one_smul, ← hw_eq, sub_self])).resolve_right hw_nz)
      have hc1' : c = 1 := inv_inj.1 (hc1.trans inv_one.symm)
      exact hv12 (show v₂ = v₁ by rw [hv_eq, hc1', one_smul]).symm
    obtain ⟨S, hS_comp, hu₁S⟩ := graphComponents_cover SG u₁
    have hu₂S : u₂ ∈ S := by
      have hr := (hSG_reach u₁ u₂).2 (Or.inr ⟨v₁, hv₁, v₂, hv₂, w, hw, by simp [u₁], by simp [u₂]⟩)
      obtain ⟨B', hB', hu₁', hu₂'⟩ := (graphComponents_same_iff SG u₁ u₂).2 hr
      rwa [graphComponents_disjoint SG S hS_comp B' hB' u₁ hu₁S hu₁']
    have hS_len : 1 < S.length := by
      have hnd := graphComponents_nodup SG S hS_comp
      rw [← List.toFinset_card_of_nodup hnd]
      have hsub : ({u₁, u₂} : Finset (Fin Γ.N)) ⊆ S.toFinset := fun z hz => by
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact List.mem_toFinset.2 hu₁S
        · rw [Finset.mem_singleton.1 hz']; exact List.mem_toFinset.2 hu₂S
      have hcard2 : 1 < ({u₁, u₂} : Finset (Fin Γ.N)).card := by rw [Finset.card_pair hu12]; decide
      exact lt_of_lt_of_le hcard2 (Finset.card_le_card hsub)
    have hS_mem : S ∈ c2RootSlicesAt Γ x := List.mem_filter.2 ⟨hS_comp, decide_eq_true hS_len⟩
    have hS_iff : ∀ y, y ∈ S ↔ ∃ v ∈ SA.SA, τ y - τ x = v ⊗ₜ[K_q] w := by
      obtain ⟨_, w', hw', hiff'⟩ := hpart1 S hS_mem
      obtain ⟨v₁', hv₁', heq1'⟩ := (hiff' u₁).1 hu₁S
      have hv₁_nz : v₁ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₁)
      have hw_nz : w ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw)
      have heq1'' : v₁ ⊗ₜ[K_q] w = v₁' ⊗ₜ[K_q] w' := by simpa [u₁] using heq1'
      obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₁_nz hw_nz).1 heq1''
      intro y
      constructor
      · intro hy
        obtain ⟨v, hv, heqy⟩ := (hiff' y).1 hy
        exact ⟨algebraMap K_q K_Q c⁻¹ • v, SA.smul_closed _ ((map_ne_zero _).2 (inv_ne_zero hc)) v hv,
          by rw [heqy, hweq, hsmul_alg]; exact (TensorProduct.smul_tmul c⁻¹ v w).symm⟩
      · rintro ⟨v, hv, heqy⟩
        exact (hiff' y).2 ⟨algebraMap K_q K_Q c • v, SA.smul_closed _ ((map_ne_zero _).2 hc) v hv,
          by rw [heqy, hweq, hsmul_alg, ← TensorProduct.smul_tmul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    refine ⟨S, ⟨hS_mem, hS_iff⟩, fun S' ⟨hS'_mem, hS'_iff⟩ => ?_⟩
    exact graphComponents_disjoint SG S' (List.mem_filter.1 hS'_mem).1 S hS_comp u₁
      ((hS'_iff u₁).2 ⟨v₁, hv₁, by simp [u₁]⟩) hu₁S
  -- Finally, `2 ≤ (c2RootSlicesAt Γ x).length` since `WB` contains 2 `K_q`-independent vectors!
  refine ⟨hpart1, hpart2, ?_⟩
  have h2 : ∃ w₁ ∈ pg.WB, ∃ w₂ ∈ pg.WB, ∀ c : K_q, w₂ ≠ c • w₁ := by
    have hne1 : pg.WB.Nonempty := by
      by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
      have hbot : (⊤ : Submodule K_q (Fin b → K_q)) = ⊥ := by rw [← pg.wb_span_top, he, Submodule.span_empty]
      have hdim : Module.finrank K_q (Fin b → K_q) = 0 := by rw [← finrank_top, hbot, finrank_bot]
      rw [Module.finrank_fin_fun] at hdim; omega
    obtain ⟨w₁, hw₁⟩ := hne1
    have hne2 : ∃ w₂ ∈ pg.WB, w₂ ∉ Submodule.span K_q ({w₁} : Set (Fin b → K_q)) := by
      by_contra hall; push Not at hall
      have hle : Submodule.span K_q pg.WB ≤ Submodule.span K_q ({w₁} : Set (Fin b → K_q)) := Submodule.span_le.2 hall
      rw [pg.wb_span_top, top_le_iff] at hle
      have hdim := finrank_span_le_card (R := K_q) ({w₁} : Set (Fin b → K_q))
      rw [hle, finrank_top, Module.finrank_fin_fun, Set.toFinset_singleton, Finset.card_singleton] at hdim; omega
    obtain ⟨w₂, hw₂, hw₂_n⟩ := hne2
    exact ⟨w₁, hw₁, w₂, hw₂, fun c hc => hw₂_n (Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩)⟩
  obtain ⟨w₁, hw₁, w₂, hw₂, hind⟩ := h2
  obtain ⟨S₁, ⟨hS₁_mem, hS₁_iff⟩, _⟩ := hpart2 w₁ hw₁
  obtain ⟨S₂, ⟨hS₂_mem, hS₂_iff⟩, _⟩ := hpart2 w₂ hw₂
  have hS12 : S₁ ≠ S₂ := fun h => by
    obtain ⟨v₀, hv₀⟩ := SA.nonempty
    let u := τ.symm (τ x + v₀ ⊗ₜ[K_q] w₂)
    have hu2 : u ∈ S₂ := (hS₂_iff u).2 ⟨v₀, hv₀, by simp [u]⟩
    obtain ⟨v', hv', heq⟩ := (hS₁_iff u).1 (h ▸ hu2)
    simp only [u, Equiv.apply_symm_apply, add_sub_cancel_left] at heq
    have hv₀_nz : v₀ ≠ 0 := fun h0 => SA.zero_nmem (h0 ▸ hv₀)
    have hw₂_nz : w₂ ≠ 0 := fun h0 => pg.wb_zero_nmem (h0 ▸ hw₂)
    obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₀_nz hw₂_nz).1 heq
    exact hind c (by rw [hweq, smul_smul, mul_inv_cancel₀ hc, one_smul])
  have hnd_all : (c2RootSlicesAt Γ x).Nodup := by
    have hnd_c : (graphComponents SG).Nodup := by
      rw [graphComponents_eq]
      exact (List.nodup_finRange _).filter _ |>.map_on fun i hi j hj hbij => by
        have hi' : i ∈ compBlock SG i := (mem_compBlock_iff SG i i).2 (SimpleGraph.Reachable.refl i)
        have hj' : j ∈ compBlock SG j := (mem_compBlock_iff SG j j).2 (SimpleGraph.Reachable.refl j)
        rw [hbij] at hi'
        have hij := (mem_compBlock_iff SG j i).1 hi'
        have h1 := (mem_compReps_iff SG i).1 hi j hij.symm
        have h2 := (mem_compReps_iff SG j).1 hj i hij
        exact Fin.ext (by omega)
    exact hnd_c.filter _
  rw [← List.toFinset_card_of_nodup hnd_all]
  have hsub : ({S₁, S₂} : Finset (List (Fin Γ.N))) ⊆ (c2RootSlicesAt Γ x).toFinset := fun S hS => by
    rcases Finset.mem_insert.1 hS with rfl | hS'
    · exact List.mem_toFinset.2 hS₁_mem
    · rw [Finset.mem_singleton.1 hS']; exact List.mem_toFinset.2 hS₂_mem
  exact (by rw [Finset.card_pair hS12] : 2 ≤ ({S₁, S₂} : Finset _).card).trans (Finset.card_le_card hsub)

/-- Exact completeness of `c2CloseSliceBFS`: closes any slice `x + S_A ⊗ w` to the exact affine
row space `x + A ⊗ w` (nodup, length `Q^{a₀}`). -/
lemma c2CloseSliceBFS_complete {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pg : C2PureGraph alg Γ τ SA)
    (x : Fin Γ.N) {rx : List (Fin Γ.N)} {w : Fin b → GaloisField p f₀} (hw : w ∈ pg.WB)
    (hrx_nd : rx.Nodup)
    (hrx_iff : letI := alg; ∀ y, y ∈ rx ↔ ∃ v ∈ SA.SA, τ y - τ x = v ⊗ₜ[GaloisField p f₀] w) :
    letI := alg
    let out := c2CloseSliceBFS Γ x rx (Nat.sqrt (c2Nbrs Γ x).length)
    out.Nodup ∧ out.length = (p ^ dQ) ^ a₀ ∧
      ∀ y, y ∈ out ↔ ∃ v : Fin a₀ → GaloisField p dQ, τ y - τ x = v ⊗ₜ[GaloisField p f₀] w := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q
  let thresh := Nat.sqrt (c2Nbrs Γ x).length
  have hw_nz : w ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw)
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hQcard : Fintype.card K_Q = p ^ dQ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  have hxnmem : x ∉ rx := fun hx => by
    obtain ⟨v, hv, heq⟩ := (hrx_iff x).1 hx
    rw [sub_self] at heq
    exact c2_tmul_ne_zero (fun h => SA.zero_nmem (h ▸ hv)) hw_nz heq.symm
  -- Note `|N(u)| = |N(x)|` for ALL `u : Fin Γ.N` (translation invariance of `pg.adj_iff`)!
  have hnbr_len : ∀ u : Fin Γ.N, (c2Nbrs Γ u).length = (c2Nbrs Γ x).length := fun u => by
    have hnd_u : (c2Nbrs Γ u).Nodup := (List.nodup_finRange Γ.N).filter _
    have hnd_x : (c2Nbrs Γ x).Nodup := (List.nodup_finRange Γ.N).filter _
    rw [← List.toFinset_card_of_nodup hnd_u, ← List.toFinset_card_of_nodup hnd_x]
    let eShift : Fin Γ.N ≃ Fin Γ.N := τ.trans ((Equiv.addLeft (τ x - τ u)).trans τ.symm)
    have heShift_τ : ∀ z, τ (eShift z) = (τ x - τ u) + τ z := fun z => by
      change τ (τ.symm ((τ x - τ u) + τ z)) = _; exact Equiv.apply_symm_apply τ _
    have heShift_symm_τ : ∀ z, τ (eShift.symm z) = τ z - (τ x - τ u) := fun z => by
      have h1 := heShift_τ (eShift.symm z); rw [Equiv.apply_symm_apply] at h1
      exact eq_sub_of_add_eq' h1.symm
    refine Finset.card_bij (fun z _ => eShift z) (fun z hz => ?_) (fun a _ b _ h => eShift.injective h) (fun z hz => ?_)
    · rw [List.mem_toFinset, c2Nbrs, List.mem_filter] at hz ⊢
      refine ⟨List.mem_finRange _, ?_⟩
      obtain ⟨v, hv, w', hw', hzu⟩ := (pg.adj_iff u z).1 hz.2
      exact (pg.adj_iff x _).2 ⟨v, hv, w', hw', by rw [heShift_τ, ← hzu]; abel⟩
    · refine ⟨eShift.symm z, ?_, eShift.apply_symm_apply z⟩
      rw [List.mem_toFinset, c2Nbrs, List.mem_filter] at hz ⊢
      refine ⟨List.mem_finRange _, ?_⟩
      obtain ⟨v, hv, w', hw', hzx⟩ := (pg.adj_iff x z).1 hz.2
      exact (pg.adj_iff u _).2 ⟨v, hv, w', hw', by rw [heShift_symm_τ, ← hzx]; abel⟩
  -- For any `(u, par)` with `τ u - τ x = v_u ⊗ w` and `τ par - τ u = v_p ⊗ w` (`v_p ∈ SA`),
  -- `sliceU` in `c2CloseSliceBFS` equals EXACTLY `{z | ∃ v ∈ SA, τ z - τ u = v ⊗ w}`!
  have hsliceU : ∀ u par : Fin Γ.N, (∃ vp ∈ SA.SA, τ par - τ u = vp ⊗ₜ[K_q] w) →
      ∀ z : Fin Γ.N, z ∈ (par :: (c2Nbrs Γ u).filter fun z => z != par && thresh < c2CommonIn Γ (c2Nbrs Γ u) par z) ↔
        ∃ v ∈ SA.SA, τ z - τ u = v ⊗ₜ[K_q] w := by
    have hsmul_alg : ∀ (c : K_q) (v : A), algebraMap K_q K_Q c • v = c • v := fun c v =>
      funext fun i => by simp [A, Pi.smul_apply, Algebra.smul_def]
    intro u par ⟨vp, hvp, hpar⟩ z
    have hthresh_u : thresh = Nat.sqrt (c2Nbrs Γ u).length := by rw [hnbr_len u]
    rw [List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨hz_n, hz_ne, hgt⟩)
      · exact ⟨vp, hvp, hpar⟩
      · obtain ⟨vz, hvz, wz, hwz, hzu⟩ := (pg.adj_iff u z).1 (List.mem_filter.1 hz_n).2
        by_cases hdep : ∃ c : K_q, wz = c • w
        · obtain ⟨c, rfl⟩ := hdep
          have hc : c ≠ 0 := fun h0 => pg.wb_zero_nmem (by rw [h0, zero_smul] at hwz; exact hwz)
          exact ⟨algebraMap K_q K_Q c • vz, SA.smul_closed _ ((map_ne_zero _).2 hc) vz hvz,
            by rw [hzu, hsmul_alg]; exact (TensorProduct.smul_tmul c vz w).symm⟩
        · push Not at hdep
          have hle := c2_common_diff_slice hf0 hfdQ ha0 hb h6b alg pg u par z hvp hvz hw hwz hdep hpar hzu
          rw [← hthresh_u] at hle; omega
    · rintro ⟨vz, hvz, hzu⟩
      by_cases hzp : z = par
      · exact Or.inl hzp
      · refine Or.inr ⟨List.mem_filter.2 ⟨List.mem_finRange z, (pg.adj_iff u z).2 ⟨vz, hvz, w, hw, hzu⟩⟩,
          hzp, ?_⟩
        rw [hthresh_u]
        exact c2_common_same_slice hf0 hfdQ ha0 hb h6b alg pg u par z hvp hvz hw (Ne.symm hzp) hpar hzu
  -- Invariant of `c2CloseSliceBFS.loop`:
  -- 1. `vis.size = Γ.N` and `∀ y, vis.getD y.1 false = true ↔ y ∈ acc`
  -- 2. `acc.Nodup` and `∀ y ∈ acc, ∃ v : A, τ y - τ x = v ⊗ₜ w`
  -- 3. `∀ (u, par) ∈ qs, (∃ vu : A, τ u - τ x = vu ⊗ₜ w) ∧ (∃ vp ∈ SA.SA, τ par - τ u = vp ⊗ₜ w)`
  -- 4. `acc.length + qs.length` vs fuel: actually every push into `qs` strictly increases `acc.length` (from a NEW vertex in `acc`!),
  --    so `fuel ≥ Γ.N - acc.length + qs.length` (or simply `acc.length + fuel ≥ Γ.N + qs.length`? Better:
  --    every newly pushed item into `qs` increments `acc.length` by 1 and `qs.length` by 1, so `acc.length - qs.length` is invariant on pushes,
  --    and each pop decreases `qs.length` by 1 and `fuel` by 1! Hence `qs.length + (m - acc.length) ≤ fuel` is preserved!!).
  have hgetD : ∀ (a : Array Bool) (i : ℕ) (hi : i < a.size), a.getD i false = a[i]'hi := fun a i hi => by
    unfold Array.getD; rw [dif_pos hi]; rfl
  have hset_eq : ∀ (a : Array Bool) (r i : ℕ) (x : Bool) (hi : i < a.size),
      (a.set! r x)[i]'(by simp [hi]) = if i = r then x else a[i]'hi := fun a r i x hi => by
    by_cases hr : r < a.size
    · simp only [Array.set!, Array.setIfInBounds, hr, ↓reduceDIte]
      by_cases hir : i = r
      · subst hir; simp
      · rw [Array.getElem_set_ne hr hi (Ne.symm hir), if_neg hir]
    · simp only [Array.set!, Array.setIfInBounds, hr, ↓reduceDIte]
      rw [if_neg (fun (h : i = r) => hr (h ▸ hi))]
  let m := (p ^ dQ) ^ a₀
  have hm_card : Nat.card {y : Fin Γ.N // ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w} = m := by
    let mkY (v : A) : {y : Fin Γ.N // ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w} :=
      ⟨τ.symm (τ x + v ⊗ₜ[K_q] w), ⟨v, by simp⟩⟩
    let eA : A ≃ {y : Fin Γ.N // ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w} :=
      { toFun := mkY
        invFun := fun y => (y.2).choose
        left_inv := fun v => by
          change (mkY v).2.choose = v
          let v' := (mkY v).2.choose
          have h1 : v' ⊗ₜ[K_q] w = v ⊗ₜ[K_q] w := by
            have h0 : τ (mkY v).1 - τ x = v' ⊗ₜ[K_q] w := (mkY v).2.choose_spec
            change τ (τ.symm (τ x + v ⊗ₜ[K_q] w)) - τ x = v' ⊗ₜ[K_q] w at h0
            rw [Equiv.apply_symm_apply, add_sub_cancel_left] at h0
            exact h0.symm
          by_cases hv : v = 0
          · subst hv; rw [TensorProduct.zero_tmul] at h1
            by_contra hc; exact c2_tmul_ne_zero hc hw_nz h1
          · obtain ⟨c, _, hv_eq, hw_eq⟩ := (c2_tmul_eq_tmul_iff hv hw_nz).1 h1.symm
            have hc1 : c⁻¹ = 1 := sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, one_smul, ← hw_eq, sub_self])).resolve_right hw_nz)
            have hc1' : c = 1 := inv_inj.1 (hc1.trans inv_one.symm)
            exact hv_eq.trans (by rw [hc1', one_smul])
        right_inv := fun y => Subtype.ext (τ.injective (by
          change τ (τ.symm (τ x + y.2.choose ⊗ₜ[K_q] w)) = τ y.1
          rw [Equiv.apply_symm_apply, ← y.2.choose_spec, add_sub_cancel])) }
    rw [← Nat.card_congr eA, Nat.card_eq_fintype_card, Fintype.card_fun, hQcard, Fintype.card_fin]
  have hacc_le_m : ∀ acc : List (Fin Γ.N), acc.Nodup →
      (∀ y ∈ acc, ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) → acc.length ≤ m := fun acc hnd hsub => by
    rw [← List.toFinset_card_of_nodup hnd, ← hm_card, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun y : acc.toFinset => ⟨y.1, hsub y.1 (List.mem_toFinset.1 y.2)⟩)
      (fun a b h => Subtype.ext (congrArg (Subtype.val (p := fun y : Fin Γ.N => ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w)) h))
  -- Main BFS invariant showing: `out.Nodup`, `out ⊆ rowSpace x w`, AND every `(u, par) ∈ qs` gets processed
  -- (so all its `sliceU` neighbors enter `out`)!
  have hloop : ∀ (fuel : ℕ) (vis : Array Bool) (qs : List (Fin Γ.N × Fin Γ.N)) (acc : List (Fin Γ.N)),
      vis.size = Γ.N → (∀ y : Fin Γ.N, vis.getD y.1 false = true ↔ y ∈ acc) →
      acc.Nodup → (∀ y ∈ acc, ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) →
      (∀ pr ∈ qs, (∃ vu : A, τ pr.1 - τ x = vu ⊗ₜ[K_q] w) ∧ (∃ vp ∈ SA.SA, τ pr.2 - τ pr.1 = vp ⊗ₜ[K_q] w)) →
      qs.length + (m - acc.length) ≤ fuel →
      let res := c2CloseSliceBFS.loop Γ thresh fuel vis qs acc
      res.Nodup ∧ (∀ y ∈ acc, y ∈ res) ∧ (∀ y ∈ res, ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) ∧
      (∀ pr ∈ qs, ∀ z : Fin Γ.N, (∃ v ∈ SA.SA, τ z - τ pr.1 = v ⊗ₜ[K_q] w) → z ∈ res) := by
    intro fuel; induction fuel with
    | zero =>
      intro vis qs acc _ _ hnd hsub _ hfuel
      have hqs0 : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hqs0
      exact ⟨hnd, fun _ h => h, hsub, fun _ h => by cases h⟩
    | succ fuel ih =>
      intro vis qs acc hsz hvis hnd hsub hqs hfuel
      cases qs with
      | nil => exact ⟨hnd, fun _ h => h, hsub, fun _ h => by cases h⟩
      | cons pr qs' =>
        rcases pr with ⟨u, par⟩
        have hpr := hqs (u, par) List.mem_cons_self
        have hqs'_ok : ∀ p ∈ qs', (∃ vu : A, τ p.1 - τ x = vu ⊗ₜ[K_q] w) ∧ (∃ vp ∈ SA.SA, τ p.2 - τ p.1 = vp ⊗ₜ[K_q] w) :=
          fun p hp => hqs p (List.mem_cons_of_mem _ hp)
        let sliceU := par :: (c2Nbrs Γ u).filter fun z => z != par && thresh < c2CommonIn Γ (c2Nbrs Γ u) par z
        have hfold_step : ∀ (l : List (Fin Γ.N)) (v0 : Array Bool) (q0 : List (Fin Γ.N × Fin Γ.N)) (a0 : List (Fin Γ.N)),
            v0.size = Γ.N → (∀ y : Fin Γ.N, v0.getD y.1 false = true ↔ y ∈ a0) →
            a0.Nodup → (∀ y ∈ a0, ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) →
            (∀ p ∈ q0, (∃ vu : A, τ p.1 - τ x = vu ⊗ₜ[K_q] w) ∧ (∃ vp ∈ SA.SA, τ p.2 - τ p.1 = vp ⊗ₜ[K_q] w)) →
            (∀ z ∈ l, ∃ v ∈ SA.SA, τ z - τ u = v ⊗ₜ[K_q] w) →
            let st := l.foldl (fun (st : Array Bool × List (Fin Γ.N × Fin Γ.N) × List (Fin Γ.N)) z =>
              if st.1.getD z.1 false then st else (st.1.set! z.1 true, st.2.1 ++ [(z, u)], z :: st.2.2)) (v0, q0, a0)
            st.1.size = Γ.N ∧ (∀ y : Fin Γ.N, st.1.getD y.1 false = true ↔ y ∈ st.2.2) ∧
            st.2.2.Nodup ∧ (∀ y ∈ a0, y ∈ st.2.2) ∧ (∀ z ∈ l, z ∈ st.2.2) ∧
            (∀ y ∈ st.2.2, ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w) ∧
            (∀ p ∈ q0, p ∈ st.2.1) ∧
            (∀ p ∈ st.2.1, (∃ vu : A, τ p.1 - τ x = vu ⊗ₜ[K_q] w) ∧ (∃ vp ∈ SA.SA, τ p.2 - τ p.1 = vp ⊗ₜ[K_q] w)) ∧
            st.2.1.length + (m - st.2.2.length) = q0.length + (m - a0.length) := by
          intro l; induction l with
          | nil =>
            intro v0 q0 a0 h1 h2 h3 h4 h5 _
            exact ⟨h1, h2, h3, fun _ h => h, (fun _ h => by cases h), h4, fun _ h => h, h5, rfl⟩
          | cons z zs ihL =>
            intro v0 q0 a0 h1 h2 h3 h4 h5 hl
            rw [List.foldl_cons]
            have hz_sa := hl z List.mem_cons_self
            have hzs_sa : ∀ z' ∈ zs, ∃ v ∈ SA.SA, τ z' - τ u = v ⊗ₜ[K_q] w := fun z' hz' => hl z' (List.mem_cons_of_mem _ hz')
            by_cases hvis_z : v0.getD z.1 false = true
            · simp only [hvis_z, ↓reduceIte]
              have hres := ihL v0 q0 a0 h1 h2 h3 h4 h5 hzs_sa
              exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun z' hz' => by
                rcases List.mem_cons.1 hz' with hzeq | hzs'
                · rw [hzeq]; exact hres.2.2.2.1 z ((h2 z).1 hvis_z)
                · exact hres.2.2.2.2.1 z' hzs',
                hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2⟩
            · rw [if_neg hvis_z]
              have hznmem : z ∉ a0 := fun hm => hvis_z ((h2 z).2 hm)
              have hsz' : (v0.set! z.1 true).size = Γ.N := by simp [h1]
              have h2' : ∀ y : Fin Γ.N, (v0.set! z.1 true).getD y.1 false = true ↔ y ∈ z :: a0 := fun y => by
                have hylt : y.1 < v0.size := h1.symm ▸ y.2
                rw [hgetD _ y.1 (by simp [hylt]), hset_eq v0 z.1 y.1 true hylt, List.mem_cons]
                by_cases hyz : y = z
                · subst hyz; simp
                · rw [if_neg (fun h => hyz (Fin.ext h)), ← hgetD v0 y.1 hylt, h2 y]; simp [hyz]
              have h3' : (z :: a0).Nodup := List.nodup_cons.2 ⟨hznmem, h3⟩
              have hz_row : ∃ v : A, τ z - τ x = v ⊗ₜ[K_q] w := by
                obtain ⟨vu, hvu⟩ := hpr.1; obtain ⟨vz, _, hvz⟩ := hz_sa
                exact ⟨vu + vz, by rw [TensorProduct.add_tmul, ← hvu, ← hvz]; abel⟩
              have h4' : ∀ y ∈ z :: a0, ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w := fun y hy => by
                rcases List.mem_cons.1 hy with rfl | hy'
                · exact hz_row
                · exact h4 y hy'
              have h5' : ∀ p ∈ q0 ++ [(z, u)], (∃ vu : A, τ p.1 - τ x = vu ⊗ₜ[K_q] w) ∧
                  (∃ vp ∈ SA.SA, τ p.2 - τ p.1 = vp ⊗ₜ[K_q] w) := fun p hp => by
                rcases List.mem_append.1 hp with hp1 | hp2
                · exact h5 p hp1
                · rcases List.mem_singleton.1 hp2 with rfl
                  obtain ⟨vz, hvz, hzu⟩ := hz_sa
                  exact ⟨hz_row, (-1 : K_Q) • vz, SA.smul_closed (-1) (neg_ne_zero.2 one_ne_zero) vz hvz,
                    by rw [neg_one_smul, TensorProduct.neg_tmul, ← hzu, neg_sub]⟩
              have hle_m : (z :: a0).length ≤ m := hacc_le_m (z :: a0) h3' h4'
              have hres := ihL (v0.set! z.1 true) (q0 ++ [(z, u)]) (z :: a0) hsz' h2' h3' h4' h5' hzs_sa
              refine ⟨hres.1, hres.2.1, hres.2.2.1, fun y hy => hres.2.2.2.1 y (List.mem_cons_of_mem _ hy),
                fun z' hz' => by
                  rcases List.mem_cons.1 hz' with hzeq | hzs'
                  · rw [hzeq]; exact hres.2.2.2.1 z List.mem_cons_self
                  · exact hres.2.2.2.2.1 z' hzs',
                hres.2.2.2.2.2.1, fun p hp => hres.2.2.2.2.2.2.1 p (List.mem_append_left _ hp),
                hres.2.2.2.2.2.2.2.1, ?_⟩
              have hlen_eq := hres.2.2.2.2.2.2.2.2
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq hle_m ⊢
              omega
        have hst := hfold_step sliceU vis qs' acc hsz hvis hnd hsub hqs'_ok
          (fun z hz => (hsliceU u par hpr.2 z).1 hz)
        set st := sliceU.foldl _ (vis, qs', acc)
        have hfuel' : st.2.1.length + (m - st.2.2.length) ≤ fuel := by
          rw [hst.2.2.2.2.2.2.2.2]; simp only [List.length_cons] at hfuel; omega
        have hrec := ih st.1 st.2.1 st.2.2 hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.2.2.1 hst.2.2.2.2.2.2.2.1 hfuel'
        refine ⟨hrec.1, fun y hy => hrec.2.1 y (hst.2.2.2.1 y hy), hrec.2.2.1, fun p hp z hz => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact hrec.2.1 z (hst.2.2.2.2.1 z ((hsliceU u par hpr.2 z).2 hz))
        · exact hrec.2.2.2 p (hst.2.2.2.2.2.2.1 p hp') z hz
  -- Apply `hloop` to the initial state `(initVis, rx.map (·, x), x :: rx)`!
  let initVis := (x :: rx).foldl (fun (arr : Array Bool) u => arr.set! u.1 true) (Array.replicate Γ.N false)
  have hinit_vis : initVis.size = Γ.N ∧ ∀ y : Fin Γ.N, initVis.getD y.1 false = true ↔ y ∈ x :: rx := by
    have hfold_v : ∀ (l : List (Fin Γ.N)) (a0 : Array Bool) (S0 : List (Fin Γ.N)),
        a0.size = Γ.N → (∀ y : Fin Γ.N, a0.getD y.1 false = true ↔ y ∈ S0) →
        let a1 := l.foldl (fun (arr : Array Bool) u => arr.set! u.1 true) a0
        a1.size = Γ.N ∧ ∀ y : Fin Γ.N, a1.getD y.1 false = true ↔ y ∈ l ++ S0 := by
      intro l; induction l with
      | nil => intro a0 S0 h1 h2; exact ⟨h1, h2⟩
      | cons u us ih =>
        intro a0 S0 h1 h2; rw [List.foldl_cons]
        have hres := ih (a0.set! u.1 true) (u :: S0) (by simp [h1]) fun y => by
          have hylt : y.1 < a0.size := h1.symm ▸ y.2
          rw [hgetD _ y.1 (by simp [hylt]), hset_eq a0 u.1 y.1 true hylt, List.mem_cons]
          by_cases hyu : y = u
          · subst hyu; simp
          · rw [if_neg (fun h => hyu (Fin.ext h)), ← hgetD a0 y.1 hylt, h2 y]; simp [hyu]
        exact ⟨hres.1, fun y => (hres.2 y).trans (by simp [or_comm, or_left_comm])⟩
    have h0 := hfold_v (x :: rx) (Array.replicate Γ.N false) [] (by simp) (fun y => by
      rw [hgetD _ y.1 (by simp [y.2]), Array.getElem_replicate]; simp)
    simpa only [List.append_nil] using h0
  have hinit_nd : (x :: rx).Nodup := List.nodup_cons.2 ⟨hxnmem, hrx_nd⟩
  have hinit_sub : ∀ y ∈ x :: rx, ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨0, by simp⟩
    · obtain ⟨v, _, hv⟩ := (hrx_iff y).1 hy'; exact ⟨v, hv⟩
  have hinit_qs : ∀ pr ∈ rx.map (·, x), (∃ vu : A, τ pr.1 - τ x = vu ⊗ₜ[K_q] w) ∧
      (∃ vp ∈ SA.SA, τ pr.2 - τ pr.1 = vp ⊗ₜ[K_q] w) := fun pr hpr => by
    rcases List.mem_map.1 hpr with ⟨u, hu, rfl⟩
    obtain ⟨vu, hvu, hequ⟩ := (hrx_iff u).1 hu
    exact ⟨⟨vu, hequ⟩, (-1 : K_Q) • vu, SA.smul_closed (-1) (neg_ne_zero.2 one_ne_zero) vu hvu,
      by rw [neg_one_smul, TensorProduct.neg_tmul, ← hequ, neg_sub]⟩
  have hm_le_N : m ≤ Γ.N := by
    rw [← hm_card, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
  have hfuel0 : (rx.map (·, x)).length + (m - (x :: rx).length) ≤ Γ.N := by
    rw [List.length_map, List.length_cons]
    have hle := hacc_le_m (x :: rx) hinit_nd hinit_sub
    rw [List.length_cons] at hle; omega
  have hres := hloop Γ.N initVis (rx.map (·, x)) (x :: rx) hinit_vis.1 hinit_vis.2 hinit_nd hinit_sub hinit_qs hfuel0
  have hout_iff : ∀ y : Fin Γ.N, y ∈ (c2CloseSliceBFS.loop Γ thresh Γ.N initVis (rx.map (·, x)) (x :: rx)).reverse ↔
      ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] w := fun y => by
    rw [List.mem_reverse]
    refine ⟨hres.2.2.1 y, ?_⟩
    rintro ⟨v, hv⟩
    by_cases hv0 : v = 0
    · subst hv0; rw [TensorProduct.zero_tmul] at hv
      have hyx : y = x := τ.injective (sub_eq_zero.1 hv)
      rw [hyx]; exact hres.2.1 x List.mem_cons_self
    · rcases SA.sum_two v hv0 with hvSA | ⟨v₁, hv₁, v₂, hv₂, hsum⟩
      · exact hres.2.1 y (List.mem_cons_of_mem _ ((hrx_iff y).2 ⟨v, hvSA, hv⟩))
      · let u₁ := τ.symm (τ x + v₁ ⊗ₜ[K_q] w)
        have hu₁_rx : u₁ ∈ rx := (hrx_iff u₁).2 ⟨v₁, hv₁, by simp only [u₁, Equiv.apply_symm_apply, add_sub_cancel_left]; rfl⟩
        exact hres.2.2.2 (u₁, x) (List.mem_map.2 ⟨u₁, hu₁_rx, rfl⟩) y
          ⟨v₂, hv₂, by rw [show τ u₁ = τ x + v₁ ⊗ₜ[K_q] w from Equiv.apply_symm_apply τ _,
            show τ y = τ x + (v₁ + v₂) ⊗ₜ[K_q] w from eq_add_of_sub_eq' (hsum ▸ hv), TensorProduct.add_tmul]; abel⟩
  have hout_nd : (c2CloseSliceBFS Γ x rx thresh).Nodup := List.nodup_reverse.2 hres.1
  have hout_len : (c2CloseSliceBFS Γ x rx thresh).length = m := by
    rw [← List.toFinset_card_of_nodup hout_nd, ← hm_card, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun y => ⟨y.1, (hout_iff y.1).1 (List.mem_toFinset.1 y.2)⟩
        invFun := fun y => ⟨y.1, List.mem_toFinset.2 ((hout_iff y.1).2 y.2)⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  exact ⟨hout_nd, hout_len, hout_iff⟩

/-- Exact completeness of `c2RowSpacesAt Γ x`: its elements are precisely the affine row spaces
`x + A ⊗ w` for `[w] ∈ [pg.WB]` (each nodup of length `Q^{a₀}`). -/
lemma c2RowSpacesAt_complete {p f₀ dQ a₀ b : ℕ} [Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pg : C2PureGraph alg Γ τ SA) (x : Fin Γ.N) :
    letI := alg
    let K_q := GaloisField p f₀
    (∀ S ∈ c2RowSpacesAt Γ x, S.Nodup ∧ S.length = (p ^ dQ) ^ a₀ ∧
      ∃ w ∈ pg.WB, ∀ y, y ∈ S ↔ ∃ v : Fin a₀ → GaloisField p dQ, τ y - τ x = v ⊗ₜ[K_q] w) ∧
    (∀ w ∈ pg.WB, ∃! S, S ∈ c2RowSpacesAt Γ x ∧
      ∀ y, y ∈ S ↔ ∃ v : Fin a₀ → GaloisField p dQ, τ y - τ x = v ⊗ₜ[K_q] w) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀
  obtain ⟨h1, h2, _⟩ := c2RootSlicesAt_complete hf0 hfdQ ha0 hb h6b alg pg x
  constructor
  · intro S hS
    rcases List.mem_map.1 hS with ⟨rs, hrs, rfl⟩
    obtain ⟨hrnd, w, hw, hriff⟩ := h1 rs hrs
    obtain ⟨hnd, hlen, hiff⟩ := c2CloseSliceBFS_complete hf0 hfdQ ha0 hb h6b alg pg x hw hrnd hriff
    exact ⟨hnd, hlen, w, hw, hiff⟩
  · intro w hw
    obtain ⟨rs, ⟨hrs_mem, hrs_iff⟩, hrs_uniq⟩ := h2 w hw
    have hrnd := (h1 rs hrs_mem).1
    obtain ⟨_, _, hiff⟩ := c2CloseSliceBFS_complete hf0 hfdQ ha0 hb h6b alg pg x hw hrnd hrs_iff
    refine ⟨c2CloseSliceBFS Γ x rs (Nat.sqrt (c2Nbrs Γ x).length),
      ⟨List.mem_map.2 ⟨rs, hrs_mem, rfl⟩, hiff⟩, fun S' ⟨hS'_mem, hS'_iff⟩ => ?_⟩
    rcases List.mem_map.1 hS'_mem with ⟨rs', hrs'_mem, rfl⟩
    obtain ⟨hrnd', w', hw', hriff'⟩ := h1 rs' hrs'_mem
    obtain ⟨_, _, hiff'⟩ := c2CloseSliceBFS_complete hf0 hfdQ ha0 hb h6b alg pg x hw' hrnd' hriff'
    -- `S' = x + A ⊗ w = x + A ⊗ w'` forces `w' ∈ K_q • w`, hence `rs' = rs`!
    obtain ⟨v₀, hv₀⟩ := SA.nonempty
    have hv₀_nz : v₀ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀)
    have hw_nz : w ≠ 0 := fun h => pg.wb_zero_nmem (h ▸ hw)
    have hsmul_alg : ∀ (c : K_q) (v : Fin a₀ → GaloisField p dQ), algebraMap K_q (GaloisField p dQ) c • v = c • v := fun c v =>
      funext fun i => by simp [Pi.smul_apply, Algebra.smul_def]
    have hmem' := (hiff' (τ.symm (τ x + v₀ ⊗ₜ[K_q] w))).1 ((hS'_iff _).2 ⟨v₀, by simp only [Equiv.apply_symm_apply, add_sub_cancel_left]; rfl⟩)
    obtain ⟨v', heq'⟩ := hmem'
    simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at heq'
    obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₀_nz hw_nz).1 heq'
    have hrs'_eq : rs' = rs := hrs_uniq rs' ⟨hrs'_mem, fun y => by
      rw [hriff' y]; constructor
      · rintro ⟨v, hv, hy⟩
        exact ⟨algebraMap K_q (GaloisField p dQ) c⁻¹ • v, SA.smul_closed _ ((map_ne_zero _).2 (inv_ne_zero hc)) v hv,
          by rw [hy, hweq, hsmul_alg]; exact (TensorProduct.smul_tmul c⁻¹ v w).symm⟩
      · rintro ⟨v, hv, hy⟩
        exact ⟨algebraMap K_q (GaloisField p dQ) c • v, SA.smul_closed _ ((map_ne_zero _).2 hc) v hv,
          by rw [hy, hweq, hsmul_alg, ← TensorProduct.smul_tmul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩⟩
    rw [hrs'_eq]

end

end GaloisGroups.E2E.Primitive.PhaseC_HA
