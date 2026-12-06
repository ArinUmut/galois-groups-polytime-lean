import Mathlib
import GaloisGroups.E2E.Classical.OuterQuotient
import GaloisGroups.E2E.Primitive.Omega2fSLP.RyserPSL
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSoundLift
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterQRHFreeSLPs

/-!
# Family `G3` Outer Group Tower, Cosets, Signs, & Cross-Ratios (`PhaseD_AS.G3Flag.OuterTower`)

Shared group-theoretic and geometric engine consumed by both `OuterQRHFree.lean` (QRH-free
Vandermonde outer solver) and `G3Flag.lean` (certified normal-quotient Chebotarev wrapper):
1. `ker_projHom_eq_scalars` and `dualGammaL_frob`.
2. Tower structure of a valid `G3Model`: `g3_T_normal_A`, `g3_Z_normal_A`, `g3_commutator_mem_Z`,
   `g3_Z_mod_T_cyclic`, and Cayley–Hamilton order bound `g3_orderOf_le` (`≤ 2 * n^2`).
3. Coset transversal `g3Cosets`: `g3Cosets_mem_A`, `one_mem_g3Cosets`, `g3Cosets_cover`,
   `g3Cosets_uniq`.
4. Sign & cross-ratio separation: `psl_sign_eq_one_of_odd_char`, `diag_sign_eq_neg_one`,
   `vandermonde_relabel_sign`, `isCrossRatioB_iff`, `crossRatio4Tuples_perm_GL`,
   `crossRatio4Tuples_frob_ne`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso OnBase FrameC gFrame baseList addP mulP
  zeroP oneP cvec sv PData i0 transvList)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section OuterTower

/-! ## 1. Projective Kernel & Frobenius Duality -/

/-- For `d ≥ 2`, the kernel of `projHom K (Fin d → K)` consists exactly of nonzero scalars. -/
theorem ker_projHom_eq_scalars {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) [NeZero d]
    (h : GammaL K (Fin d → K)) (hh : projHom K (Fin d → K) h = 1) :
    ∃ c : Kˣ, h = scalarHom K (Fin d → K) c := by
  have he_ne : ∀ i : Fin d, (Pi.single i (1 : K) : Fin d → K) ≠ 0 := fun i h0 =>
    one_ne_zero (α := K) (by simpa using congrFun h0 i)
  have hcol : ∀ v : Fin d → K, v ≠ 0 → ∃ c : Kˣ, (h : Perm (Fin d → K)) v = (c : K) • v := by
    intro v hv
    have h1 : projPerm h (Projectivization.mk K v hv) = Projectivization.mk K v hv := by
      change projHom K (Fin d → K) h (Projectivization.mk K v hv) = Projectivization.mk K v hv
      rw [hh]; rfl
    rw [projPerm_mk h v hv (GammaL_apply_ne_zero h hv), Projectivization.mk_eq_mk_iff] at h1
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, by rw [← Units.smul_def]; exact hc.symm⟩
  choose cs hcs using fun i : Fin d => hcol (Pi.single i (1 : K)) (he_ne i)
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun heq => by have := congrArg Fin.val heq; dsimp [i0, i1] at this; omega
  have hcs_eq : ∀ i : Fin d, cs i = cs i0 := fun i => by
    by_cases hi : i = i0
    · rw [hi]
    · have hne : (Pi.single i0 (1 : K) + Pi.single i (1 : K) : Fin d → K) ≠ 0 := fun h0 =>
        one_ne_zero (α := K) (by
          have := congrFun h0 i0
          simp [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hi)] at this)
      obtain ⟨c, hc⟩ := hcol _ hne
      have hadd := GammaL_map_add h (Pi.single i0 1) (Pi.single i 1)
      rw [hcs i0, hcs i] at hadd
      have h0 := congrFun (hadd.symm.trans hc) i0
      have h1 := congrFun (hadd.symm.trans hc) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (Ne.symm hi), mul_zero, mul_one, add_zero, zero_add] at h0 h1
      exact Units.ext (h1.trans h0.symm)
  have hσ1 : gammaSigma K (Fin d → K) h = 1 := by
    ext x
    have hne : (x • Pi.single i0 (1 : K) + Pi.single i1 (1 : K) : Fin d → K) ≠ 0 := fun h0 =>
      one_ne_zero (α := K) (by
        have := congrFun h0 i1
        simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h01.symm] at this)
    obtain ⟨c, hc⟩ := hcol _ hne
    have hadd := GammaL_map_add h (x • Pi.single i0 1) (Pi.single i1 1)
    rw [gammaSigma_spec h x _, hcs i0, hcs i1, hcs_eq i1] at hadd
    have h1 := congrFun (hadd.symm.trans hc) i1
    have h0 := congrFun (hadd.symm.trans hc) i0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h01.symm, mul_zero, mul_one, add_zero, zero_add] at h0 h1
    rw [← h1] at h0
    have hmul : (cs i0 : K) * gammaSigma K (Fin d → K) h x = (cs i0 : K) * x := by
      calc (cs i0 : K) * gammaSigma K (Fin d → K) h x = gammaSigma K (Fin d → K) h x * (cs i0 : K) := mul_comm _ _
        _ = (cs i0 : K) * x := h0
    exact mul_left_cancel₀ (cs i0).ne_zero hmul
  refine ⟨cs i0, Subtype.ext (Equiv.ext fun v => ?_)⟩
  have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : K) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hmap_sum : ∀ (s : Finset (Fin d)) (f : Fin d → Fin d → K),
      (h : Perm (Fin d → K)) (∑ i ∈ s, f i) = ∑ i ∈ s, (h : Perm (Fin d → K)) (f i) := by
    intro s f; classical induction s using Finset.induction_on with
    | empty => simp [GammaL_map_zero K _ h.2]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, GammaL_map_add h, ih]
  conv_lhs => rw [hv]
  rw [hmap_sum]
  change ∑ i : Fin d, (h : Perm (Fin d → K)) (v i • Pi.single i (1 : K)) = (cs i0 : K) • v
  have hterm : ∀ i : Fin d, (h : Perm (Fin d → K)) (v i • Pi.single i (1 : K)) =
      (cs i0 : K) • (v i • Pi.single i (1 : K)) := fun i => by
    rw [gammaSigma_spec h (v i), hσ1, show (1 : RingAut K) (v i) = v i from rfl, hcs i, hcs_eq i, smul_comm]
  simp_rw [hterm, ← Finset.smul_sum, ← hv]

/-- Coordinatewise Frobenius `coordAut d (frobAut K p)` is self-dual under `dualGammaL`. -/
theorem dualGammaL_frob {K : Type} [Field K] [Finite K] {p d : ℕ} [Fact p.Prime] [CharP K p] [NeZero d] :
    let hF : GammaL K (Fin d → K) := ⟨coordAut d (Geometry.frobAut K p), coordAut_mem d _⟩
    dualGammaL hF = hF := by
  intro hF
  apply Subtype.ext; apply Equiv.ext; intro v
  apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro w
  rw [map_sub, sub_eq_zero]
  obtain ⟨u, rfl⟩ := (hF : Perm (Fin d → K)).surjective w
  rw [dotBilin_dualGammaL]
  have hσ : gammaSigma K (Fin d → K) hF = Geometry.frobAut K p := by
    ext x
    have h1 := gammaSigma_spec hF x (Pi.single 0 (1 : K))
    have h2 := congrFun h1 0
    simp only [hF, coordAut, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      map_one, mul_one] at h2
    exact h2.symm
  rw [hσ]
  simp only [dotBilin_apply, hF, coordAut, Equiv.coe_fn_mk, map_sum, map_mul]

/-- `dualGammaL` is a group homomorphism. -/
theorem dualGammaL_mul' {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (g₁ g₂ : GammaL K (Fin d → K)) :
    dualGammaL (g₁ * g₂) = dualGammaL g₁ * dualGammaL g₂ := by
  apply Subtype.ext; apply Equiv.ext; intro v
  apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro w
  rw [map_sub, sub_eq_zero]
  obtain ⟨u, rfl⟩ := ((g₁ * g₂ : GammaL K (Fin d → K)) : Perm (Fin d → K)).surjective w
  have h1 := dotBilin_dualGammaL (g₁ * g₂) u v
  have h2 := dotBilin_dualGammaL g₁ ((g₂ : Perm _) u) ((dualGammaL g₂ : Perm _) v)
  have h3 := dotBilin_dualGammaL g₂ u v
  change dotBilin K d ((g₁ : Perm _) ((g₂ : Perm _) u)) ((dualGammaL (g₁ * g₂) : Perm _) v) =
    dotBilin K d ((g₁ : Perm _) ((g₂ : Perm _) u)) ((dualGammaL g₁ : Perm _) ((dualGammaL g₂ : Perm _) v))
  rw [h2, h3]; simpa [map_mul] using h1

/-- `dualGammaL` is an involution. -/
theorem dualGammaL_invol' {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (g : GammaL K (Fin d → K)) : dualGammaL (dualGammaL g) = g := by
  apply Subtype.ext; apply Equiv.ext; intro v
  apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro w
  rw [map_sub, sub_eq_zero]
  obtain ⟨u, rfl⟩ := (dualGammaL g : Perm (Fin d → K)).surjective w
  have h1 := dotBilin_dualGammaL (dualGammaL g) u v
  have h2 := dotBilin_dualGammaL g v u
  have hσ : gammaSigma K (Fin d → K) (dualGammaL g) = gammaSigma K (Fin d → K) g := by
    have hspec : ∀ x : K, (dualGammaL g : Perm (Fin d → K)) (x • Pi.single 0 (1 : K)) =
        gammaSigma K _ g x • (dualGammaL g : Perm (Fin d → K)) (Pi.single 0 (1 : K)) := fun x => by
      apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro y
      rw [map_sub, sub_eq_zero]
      obtain ⟨z, rfl⟩ := (g : Perm (Fin d → K)).surjective y
      rw [dotBilin_dualGammaL, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
        dotBilin_dualGammaL, map_mul]
    ext x
    have hne : (dualGammaL g : Perm (Fin d → K)) (Pi.single 0 (1 : K)) ≠ 0 := fun h0 =>
      one_ne_zero (α := K) (by
        have := (dualGammaL g).1.injective (h0.trans (GammaL_map_zero K _ (dualGammaL g).2).symm)
        simpa using congrFun this 0)
    have hsub : (gammaSigma K _ (dualGammaL g) x - gammaSigma K _ g x) •
        (dualGammaL g : Perm (Fin d → K)) (Pi.single 0 (1 : K)) = 0 := by
      rw [sub_smul, ← gammaSigma_spec (dualGammaL g) x _, ← hspec x, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hne)
  rw [h1, hσ, dotBilin_symm u v, ← h2, dotBilin_symm]

/-- `dualGammaL` fixes the identity element. -/
theorem dualGammaL_one {K : Type*} [Field K] {d : ℕ} [NeZero d] :
    dualGammaL (1 : GammaL K (Fin d → K)) = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro v
  apply sub_eq_zero.1; apply (dotBilin_nondegenerate K d).2; intro w
  rw [map_sub, sub_eq_zero]
  have h := dotBilin_dualGammaL (1 : GammaL K (Fin d → K)) w v
  simpa using h

/-! ## 2. Tower Normality, Cyclic Quotient `Z / T`, and Cayley–Hamilton Order Bound -/

private theorem permOnSubsetFamily_mul_A {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    {x y : Perm (Fin f.natDegree)} (hx : x ∈ genGroup m.aGens) (hy : y ∈ genGroup m.aGens) :
    permOnSubsetFamily m.B_all (x * y) = permOnSubsetFamily m.B_all x * permOnSubsetFamily m.B_all y := by
  ext j; refine congrArg Fin.val (V.hA_sub.1 ?_)
  dsimp only
  have h1 := permOnSubsetFamily_apply V.hA_sub ((genGroup m.aGens).mul_mem hx hy) j
  have h2 := permOnSubsetFamily_apply V.hA_sub hy j
  have h3 := permOnSubsetFamily_apply V.hA_sub hx (permOnSubsetFamily m.B_all y j)
  have hcomp : (m.B_all j).toFinset.map (x * y).toEmbedding =
      ((m.B_all j).toFinset.map y.toEmbedding).map x.toEmbedding := by rw [Finset.map_map]; rfl
  rw [← h1, hcomp, h2, h3]; rfl

private theorem permOnSubsetFamily_one_A {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    permOnSubsetFamily m.B_all 1 = 1 := Equiv.ext fun j => V.hA_sub.1 (by
  dsimp only
  have h1 := permOnSubsetFamily_apply V.hA_sub (genGroup m.aGens).one_mem j
  rw [← h1]; ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset]
  exact ⟨fun ⟨y, hy, hyx⟩ => by simpa [Perm.one_apply] using hyx ▸ hy, fun hx => ⟨x, hx, by simp [Perm.one_apply]⟩⟩)

private theorem permOnSubsetFamily_inv_A {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    {x : Perm (Fin f.natDegree)} (hx : x ∈ genGroup m.aGens) :
    permOnSubsetFamily m.B_all x⁻¹ = (permOnSubsetFamily m.B_all x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← permOnSubsetFamily_mul_A V ((genGroup m.aGens).inv_mem hx) hx, inv_mul_cancel,
    permOnSubsetFamily_one_A V]

private theorem permOnSubsetFamily_pow_A {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    {x : Perm (Fin f.natDegree)} (hx : x ∈ genGroup m.aGens) :
    ∀ k : ℕ, permOnSubsetFamily m.B_all (x ^ k) = (permOnSubsetFamily m.B_all x) ^ k
  | 0 => permOnSubsetFamily_one_A V
  | k + 1 => by
    rw [pow_succ, pow_succ, permOnSubsetFamily_mul_A V ((genGroup m.aGens).pow_mem hx k) hx,
      permOnSubsetFamily_pow_A V hx k]

/-- Helper: action of `γ * g * γ⁻¹` on `PG ⊔ PG^*` when `g ∈ A⁺` acts via `h ∈ ΓL`. -/
private theorem gamma_conj_action {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    {g : Perm (Fin f.natDegree)} (hg : g ∈ genGroup m.aPlusGens)
    {h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e)}
    (hP : ∀ P, permOnSubsetFamily m.B_all g (inl2M m.M P) = inl2M m.M (ι.symm (projHom _ _ h (ι P))))
    (hQ : ∀ Q, permOnSubsetFamily m.B_all g (inr2M m.M Q) = inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q)))) :
    let _ : NeZero (m.kd + 3) := ⟨by omega⟩
    (∀ P, permOnSubsetFamily m.B_all (m.γPerm * g * m.γPerm⁻¹) (inl2M m.M P) =
      inl2M m.M (ι.symm (projHom _ _ (dualGammaL h) (ι P)))) ∧
    (∀ Q, permOnSubsetFamily m.B_all (m.γPerm * g * m.γPerm⁻¹) (inr2M m.M Q) =
      inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL (dualGammaL h)) (ιStar Q)))) := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  have hγ_inv : m.γPerm⁻¹ = m.γPerm := eq_inv_of_mul_eq_one_left V.hγ_sq |>.symm
  have hdual_bij : Function.Bijective m.dualBij :=
    ⟨fun P₁ P₂ h => ι.injective (by rw [← V.hDualBij P₁, ← V.hDualBij P₂, h]),
     fun Q => ⟨ι.symm (ιStar Q), ιStar.injective (by rw [V.hDualBij, Equiv.apply_symm_apply])⟩⟩
  have hinv_r : ∀ Q, m.dualBij (m.dualBijInv Q) = Q := (dualSwap2M_spec hdual_bij).2.2.1
  have hinv_l : ∀ P, m.dualBijInv (m.dualBij P) = P := (dualSwap2M_spec hdual_bij).2.2.2
  have hinv_ι : ∀ Q, ι (m.dualBijInv Q) = ιStar Q := fun Q => by rw [← V.hDualBij, hinv_r]
  have hmul : permOnSubsetFamily m.B_all (m.γPerm * g * m.γPerm⁻¹) =
      permOnSubsetFamily m.B_all m.γPerm * permOnSubsetFamily m.B_all g * permOnSubsetFamily m.B_all m.γPerm := by
    rw [hγ_inv, permOnSubsetFamily_mul_A V ((genGroup m.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg)) V.hγ_mem,
      permOnSubsetFamily_mul_A V V.hγ_mem (V.hAp_le_A hg)]
  constructor
  · intro P
    rw [hmul, Perm.mul_apply, Perm.mul_apply, V.hγ_act.1 P, hQ, V.hγ_act.2]
    congr 1; apply ι.injective; rw [hinv_ι, Equiv.apply_symm_apply, V.hDualBij, Equiv.apply_symm_apply]
  · intro Q
    rw [hmul, Perm.mul_apply, Perm.mul_apply, V.hγ_act.2 Q, hP, V.hγ_act.1]
    congr 1; apply ιStar.injective
    rw [V.hDualBij, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hinv_ι, dualGammaL_invol']

/-- Every `a ∈ genGroup m.aGens` decomposes as `a⁺` or `γ * a⁺` with `a⁺ ∈ genGroup m.aPlusGens`. -/
theorem g3_mem_A_cases {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    {a : Perm (Fin f.natDegree)} (ha : a ∈ genGroup m.aGens) :
    (a ∈ genGroup m.aPlusGens) ∨ (∃ g ∈ genGroup m.aPlusGens, a = m.γPerm * g) := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  have hγ_norm : ∀ g ∈ genGroup m.aPlusGens, m.γPerm * g * m.γPerm⁻¹ ∈ genGroup m.aPlusGens := by
    intro g hg
    obtain ⟨h, hP, hQ⟩ := V.hAp_GammaL g hg
    obtain ⟨hP', hQ'⟩ := gamma_conj_action V hg hP hQ
    obtain ⟨g', hg', hg'P, hg'Q⟩ := V.hPGammaL_surj (dualGammaL h)
    have heq : m.γPerm * g * m.γPerm⁻¹ = g' := V.hAct_inj _
      ((genGroup m.aGens).mul_mem ((genGroup m.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg))
        ((genGroup m.aGens).inv_mem V.hγ_mem)) _ (V.hAp_le_A hg') (by
      ext j; by_cases hj : j.1 < m.M
      · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hje, hP', hg'P]
      · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
        rw [hje, hQ', hg'Q])
    exact heq ▸ hg'
  have hγ_inv : m.γPerm⁻¹ = m.γPerm := (eq_inv_of_mul_eq_one_left V.hγ_sq).symm
  -- Show `{ g ∈ A⁺ } ∪ { γ * g | g ∈ A⁺ }` is a subgroup containing `A⁺` and `γ`!
  let S : Subgroup (Perm (Fin f.natDegree)) :=
    { carrier := { x | x ∈ genGroup m.aPlusGens ∨ ∃ g ∈ genGroup m.aPlusGens, x = m.γPerm * g }
      one_mem' := Or.inl (genGroup m.aPlusGens).one_mem
      mul_mem' := by
        rintro x y (hx | ⟨gx, hgx, rfl⟩) (hy | ⟨gy, hgy, rfl⟩)
        · exact Or.inl ((genGroup m.aPlusGens).mul_mem hx hy)
        · right
          refine ⟨(m.γPerm * x * m.γPerm⁻¹) * gy,
            (genGroup m.aPlusGens).mul_mem (hγ_norm x hx) hgy, ?_⟩
          rw [hγ_inv]; calc x * (m.γPerm * gy) = (m.γPerm * m.γPerm) * x * m.γPerm * gy := by rw [V.hγ_sq, one_mul]; group
            _ = m.γPerm * (m.γPerm * x * m.γPerm * gy) := by group
        · exact Or.inr ⟨gx * y, (genGroup m.aPlusGens).mul_mem hgx hy, by group⟩
        · left
          have h1 := (genGroup m.aPlusGens).mul_mem (hγ_norm gx hgx) hgy
          have heq : m.γPerm * gx * (m.γPerm * gy) = m.γPerm * gx * m.γPerm⁻¹ * gy := by rw [hγ_inv]; group
          exact heq ▸ h1
      inv_mem' := by
        rintro x (hx | ⟨gx, hgx, rfl⟩)
        · exact Or.inl ((genGroup m.aPlusGens).inv_mem hx)
        · right
          refine ⟨m.γPerm * gx⁻¹ * m.γPerm⁻¹, hγ_norm gx⁻¹ ((genGroup m.aPlusGens).inv_mem hgx), ?_⟩
          rw [mul_inv_rev, hγ_inv]; calc gx⁻¹ * m.γPerm = (m.γPerm * m.γPerm) * gx⁻¹ * m.γPerm := by rw [V.hγ_sq, one_mul]
            _ = m.γPerm * (m.γPerm * gx⁻¹ * m.γPerm) := by group }
  have hle : genGroup m.aGens ≤ S := by
    rw [V.hA_eq_join]
    refine sup_le (fun x hx => Or.inl hx) ?_
    rw [Subgroup.zpowers_le]
    exact Or.inr ⟨1, (genGroup m.aPlusGens).one_mem, by simp⟩
  exact hle ha

/-- `T = genGroup m.tGens` is normal in `A = genGroup m.aGens`. -/
theorem g3_T_normal_A {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    ∀ a ∈ genGroup m.aGens, ∀ t ∈ genGroup m.tGens, a * t * a⁻¹ ∈ genGroup m.tGens := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  have hAp_conj : ∀ g ∈ genGroup m.aPlusGens, ∀ t ∈ genGroup m.tGens, g * t * g⁻¹ ∈ genGroup m.tGens := by
    intro g hg t ht
    obtain ⟨hg', hg'P, hg'Q⟩ := V.hAp_GammaL g hg
    obtain ⟨ht', ht'SL, ht'P, ht'Q⟩ := V.hT_SL t ht
    have hconj_SL : ((hg' * ht' * hg'⁻¹ : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e)) :
        Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈ SLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) :=
      (SLV_normal_GammaL (K := GaloisField m.p m.e) (d := m.kd + 3) (by omega)).conj_mem ht' ht'SL hg'
    obtain ⟨t', ht', ht''P, ht''Q⟩ := V.hPSL_surj (hg' * ht' * hg'⁻¹) hconj_SL
    have heq : g * t * g⁻¹ = t' := V.hAct_inj _
      ((genGroup m.aGens).mul_mem ((genGroup m.aGens).mul_mem (V.hAp_le_A hg)
        (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht)))) ((genGroup m.aGens).inv_mem (V.hAp_le_A hg))) _
      (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht'))) (by
      have hmul : permOnSubsetFamily m.B_all (g * t * g⁻¹) =
          permOnSubsetFamily m.B_all g * permOnSubsetFamily m.B_all t * (permOnSubsetFamily m.B_all g)⁻¹ := by
        rw [permOnSubsetFamily_mul_A V ((genGroup m.aGens).mul_mem (V.hAp_le_A hg)
          (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht)))) ((genGroup m.aGens).inv_mem (V.hAp_le_A hg)),
          permOnSubsetFamily_mul_A V (V.hAp_le_A hg) (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))),
          permOnSubsetFamily_inv_A V (V.hAp_le_A hg)]
      ext j; by_cases hj : j.1 < m.M
      · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hje, hmul, Perm.mul_apply, Perm.mul_apply, ht''P]
        have hginv : (permOnSubsetFamily m.B_all g)⁻¹ (inl2M m.M ⟨j.1, hj⟩) =
            inl2M m.M (ι.symm ((projHom _ _ hg')⁻¹ (ι ⟨j.1, hj⟩))) := by
          apply (permOnSubsetFamily m.B_all g).injective
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg'P, Equiv.apply_symm_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Equiv.symm_apply_apply]
        rw [hginv, ht'P, hg'P, map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
        rw [hje, hmul, Perm.mul_apply, Perm.mul_apply, ht''Q]
        have hginv : (permOnSubsetFamily m.B_all g)⁻¹ (inr2M m.M ⟨j.1 - m.M, by omega⟩) =
            inr2M m.M (ιStar.symm ((projHom _ _ (dualGammaL hg'))⁻¹ (ιStar ⟨j.1 - m.M, by omega⟩))) := by
          apply (permOnSubsetFamily m.B_all g).injective
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg'Q, Equiv.apply_symm_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Equiv.symm_apply_apply]
        rw [hginv, ht'Q, hg'Q]
        have hdg_inv : dualGammaL hg'⁻¹ = (dualGammaL hg')⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← dualGammaL_mul' hg'⁻¹ hg', inv_mul_cancel, dualGammaL_one])
        rw [dualGammaL_mul', dualGammaL_mul', hdg_inv, map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    exact heq ▸ ht'
  have hγ_conj : ∀ t ∈ genGroup m.tGens, m.γPerm * t * m.γPerm⁻¹ ∈ genGroup m.tGens := by
    intro t ht
    obtain ⟨ht', ht'SL, ht'P, ht'Q⟩ := V.hT_SL t ht
    obtain ⟨hP', hQ'⟩ := gamma_conj_action V (V.hZ_le_Ap (V.hT_le_Z ht)) ht'P ht'Q
    have hSL' : (dualGammaL ht' : Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈
        SLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) := dualGammaL_mem_SLV ht'SL
    obtain ⟨t', ht', ht''P, ht''Q⟩ := V.hPSL_surj (dualGammaL ht') hSL'
    have heq : m.γPerm * t * m.γPerm⁻¹ = t' := V.hAct_inj _
      ((genGroup m.aGens).mul_mem ((genGroup m.aGens).mul_mem V.hγ_mem (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))))
        ((genGroup m.aGens).inv_mem V.hγ_mem)) _ (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht'))) (by
      ext j; by_cases hj : j.1 < m.M
      · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl; rw [hje, hP', ht''P]
      · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega); rw [hje, hQ', ht''Q])
    exact heq ▸ ht'
  intro a ha t ht
  rcases g3_mem_A_cases V ha with hAp | ⟨g, hg, rfl⟩
  · exact hAp_conj a hAp t ht
  · have h1 := hγ_conj (g * t * g⁻¹) (hAp_conj g hg t ht)
    rwa [show m.γPerm * (g * t * g⁻¹) * m.γPerm⁻¹ = m.γPerm * g * t * (m.γPerm * g)⁻¹ by group] at h1

/-- Surjectivity of `genGroup m.zGens` onto `PGL_d(q)` (`T` + `m.diagGen`). -/
theorem g3_PGL_surj {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    (h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e))
    (hhGL : (h : Perm _) ∈ GLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e)) :
    ∃ (r : ℕ) (t : Perm (Fin f.natDegree)), t ∈ genGroup m.tGens ∧
      (∀ P, permOnSubsetFamily m.B_all (m.diagGen ^ r * t) (inl2M m.M P) =
        inl2M m.M (ι.symm (projHom _ _ h (ι P)))) ∧
      (∀ Q, permOnSubsetFamily m.B_all (m.diagGen ^ r * t) (inr2M m.M Q) =
        inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q)))) := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  obtain ⟨u, hu, huGen⟩ := V.hPrim
  obtain ⟨L, hL⟩ := hhGL
  have hdet_mem : LinearEquiv.det L ∈ Subgroup.zpowers u := huGen (LinearEquiv.det L)
  obtain ⟨kZ, hkZ⟩ := Subgroup.mem_zpowers_iff.1 hdet_mem
  have hord_pos : 0 < orderOf u := orderOf_pos u
  let r : ℕ := (kZ % (orderOf u : ℤ)).toNat
  have hur : u ^ r = LinearEquiv.det L := by
    rw [← hkZ, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg kZ (by positivity))]
    exact zpow_mod_orderOf u kZ
  let hD : GammaL K (Fin (m.kd + 3) → K) := ⟨Geometry.dgPerm (i0 m.kd) u, Geometry.dgPerm_mem_Gamma (i0 m.kd) u⟩
  have hhD_det : LinearEquiv.det (diag0Lin (i0 m.kd) u) = u := det_diag0Lin (i0 m.kd) u
  have hhD_eq : (hD : Perm (Fin (m.kd + 3) → K)) = linearToPerm K _ (diag0Lin (i0 m.kd) u) := by
    ext v j
    change Geometry.dgLin (i0 m.kd) u v j = (diag0Lin (i0 m.kd) u) v j
    rw [Geometry.dgLin_apply]; unfold diag0Lin
    by_cases hj : j = i0 m.kd <;> simp [hj]
  let s : GammaL K (Fin (m.kd + 3) → K) := hD⁻¹ ^ r * h
  have hs_SL : (s : Perm (Fin (m.kd + 3) → K)) ∈ SLV K (Fin (m.kd + 3) → K) := by
    refine ⟨(diag0Lin (i0 m.kd) u)⁻¹ ^ r * L, ?_, ?_⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_pow, map_inv, hhD_det, inv_pow, ← hur, inv_mul_cancel]
    · change linearToPerm K _ ((diag0Lin (i0 m.kd) u)⁻¹ ^ r * L) = (hD⁻¹ ^ r * h : Perm _)
      rw [map_mul, map_pow, map_inv, ← hhD_eq, hL]; rfl
  obtain ⟨t, ht, htP, htQ⟩ := V.hPSL_surj s hs_SL
  obtain ⟨hdP, hdQ⟩ := V.hdiag_act u hu
  have hdpow : ∀ k : ℕ,
      (∀ P, permOnSubsetFamily m.B_all (m.diagGen ^ k) (inl2M m.M P) =
        inl2M m.M (ι.symm (projHom K _ (hD ^ k) (ι P)))) ∧
      (∀ Q, permOnSubsetFamily m.B_all (m.diagGen ^ k) (inr2M m.M Q) =
        inr2M m.M (ιStar.symm (projHom K _ (dualGammaL (hD ^ k)) (ιStar Q)))) := by
    intro k; induction k with
    | zero =>
      refine ⟨fun P => by simp [permOnSubsetFamily_one_A V], fun Q => by simp [permOnSubsetFamily_one_A V, dualGammaL_one]⟩
    | succ k ih =>
      have hdA : m.diagGen ∈ genGroup m.aGens := V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)
      rw [pow_succ, permOnSubsetFamily_mul_A V ((genGroup m.aGens).pow_mem hdA k) hdA, pow_succ]
      refine ⟨fun P => by
        rw [Perm.mul_apply, hdP, ih.1, map_mul, Perm.mul_apply, Equiv.apply_symm_apply], fun Q => by
        rw [Perm.mul_apply, hdQ, ih.2, dualGammaL_mul', map_mul, Perm.mul_apply, Equiv.apply_symm_apply]⟩
  have hdt_mul : permOnSubsetFamily m.B_all (m.diagGen ^ r * t) =
      permOnSubsetFamily m.B_all (m.diagGen ^ r) * permOnSubsetFamily m.B_all t :=
    permOnSubsetFamily_mul_A V ((genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)) r)
      (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht)))
  have hhs : hD ^ r * s = h := by simp [s, inv_pow]
  refine ⟨r, t, ht, fun P => ?_, fun Q => ?_⟩
  · rw [hdt_mul, Perm.mul_apply, htP, (hdpow r).1, Equiv.apply_symm_apply, ← Perm.mul_apply, ← map_mul, hhs]
  · rw [hdt_mul, Perm.mul_apply, htQ, (hdpow r).2, Equiv.apply_symm_apply, ← Perm.mul_apply, ← map_mul,
      ← dualGammaL_mul', hhs]

/-- `Z = genGroup m.zGens` is normal in `A = genGroup m.aGens`. -/
theorem g3_Z_normal_A {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    ∀ a ∈ genGroup m.aGens, ∀ z ∈ genGroup m.zGens, a * z * a⁻¹ ∈ genGroup m.zGens := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  have hZ_of_GL : ∀ g ∈ genGroup m.aGens,
      (∃ h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e),
        (h : Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈ GLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) ∧
        (∀ P, permOnSubsetFamily m.B_all g (inl2M m.M P) = inl2M m.M (ι.symm (projHom _ _ h (ι P)))) ∧
        (∀ Q, permOnSubsetFamily m.B_all g (inr2M m.M Q) = inr2M m.M (ιStar.symm (projHom _ _ (dualGammaL h) (ιStar Q))))) →
      g ∈ genGroup m.zGens := by
    intro g hg ⟨h, hhGL, hP, hQ⟩
    obtain ⟨r, t, ht, hrtP, hrtQ⟩ := g3_PGL_surj V h hhGL
    have hrtZ : m.diagGen ^ r * t ∈ genGroup m.zGens :=
      (genGroup m.zGens).mul_mem ((genGroup m.zGens).pow_mem V.hdiag_mem r) (V.hT_le_Z ht)
    have heq : g = m.diagGen ^ r * t := V.hAct_inj g hg _ (V.hAp_le_A (V.hZ_le_Ap hrtZ)) (by
      ext j; by_cases hj : j.1 < m.M
      · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl; rw [hje, hP, hrtP]
      · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega); rw [hje, hQ, hrtQ])
    exact heq ▸ hrtZ
  have hGL_norm : ∀ (g h : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e)),
      (h : Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈ GLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) →
      ((g * h * g⁻¹ : GammaL (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e)) :
        Perm (Fin (m.kd + 3) → GaloisField m.p m.e)) ∈ GLV (GaloisField m.p m.e) (Fin (m.kd + 3) → GaloisField m.p m.e) := by
    intro g h hh
    rw [← Subgroup.mem_subgroupOf, ← ker_gammaSigma, MonoidHom.mem_ker, map_mul, map_mul, map_inv]
    have hσh : gammaSigma _ _ h = 1 := by rwa [← MonoidHom.mem_ker, ker_gammaSigma]
    rw [hσh, mul_one, mul_inv_cancel]
  intro a ha z hz
  have hmemA : a * z * a⁻¹ ∈ genGroup m.aGens :=
    (genGroup m.aGens).mul_mem ((genGroup m.aGens).mul_mem ha (V.hAp_le_A (V.hZ_le_Ap hz)))
      ((genGroup m.aGens).inv_mem ha)
  obtain ⟨hz', hz'GL, hz'P, hz'Q⟩ := V.hZ_GL z hz
  rcases g3_mem_A_cases V ha with hAp | ⟨g, hg, rfl⟩
  · obtain ⟨hg', hg'P, hg'Q⟩ := V.hAp_GammaL a hAp
    refine hZ_of_GL _ hmemA ⟨hg' * hz' * hg'⁻¹, hGL_norm hg' hz' hz'GL, fun P => ?_, fun Q => ?_⟩
    · rw [permOnSubsetFamily_mul_A V ((genGroup m.aGens).mul_mem ha (V.hAp_le_A (V.hZ_le_Ap hz)))
        ((genGroup m.aGens).inv_mem ha), permOnSubsetFamily_mul_A V ha (V.hAp_le_A (V.hZ_le_Ap hz)),
        permOnSubsetFamily_inv_A V ha, Perm.mul_apply, Perm.mul_apply]
      have hinv : (permOnSubsetFamily m.B_all a)⁻¹ (inl2M m.M P) =
          inl2M m.M (ι.symm ((projHom _ _ hg')⁻¹ (ι P))) := by
        apply (permOnSubsetFamily m.B_all a).injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg'P, Equiv.apply_symm_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Equiv.symm_apply_apply]
      rw [hinv, hz'P, hg'P, map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [permOnSubsetFamily_mul_A V ((genGroup m.aGens).mul_mem ha (V.hAp_le_A (V.hZ_le_Ap hz)))
        ((genGroup m.aGens).inv_mem ha), permOnSubsetFamily_mul_A V ha (V.hAp_le_A (V.hZ_le_Ap hz)),
        permOnSubsetFamily_inv_A V ha, Perm.mul_apply, Perm.mul_apply]
      have hinv : (permOnSubsetFamily m.B_all a)⁻¹ (inr2M m.M Q) =
          inr2M m.M (ιStar.symm ((projHom _ _ (dualGammaL hg'))⁻¹ (ιStar Q))) := by
        apply (permOnSubsetFamily m.B_all a).injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg'Q, Equiv.apply_symm_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Equiv.symm_apply_apply]
      have hdg_inv : dualGammaL hg'⁻¹ = (dualGammaL hg')⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← dualGammaL_mul' hg'⁻¹ hg', inv_mul_cancel, dualGammaL_one])
      rw [hinv, hz'Q, hg'Q, dualGammaL_mul', dualGammaL_mul', hdg_inv, map_mul, map_mul, map_inv,
        Perm.mul_apply, Perm.mul_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · have hgz : g * z * g⁻¹ ∈ genGroup m.zGens := by
      have hgA := V.hAp_le_A hg
      have hgzA := (genGroup m.aGens).mul_mem ((genGroup m.aGens).mul_mem hgA (V.hAp_le_A (V.hZ_le_Ap hz)))
        ((genGroup m.aGens).inv_mem hgA)
      obtain ⟨hg', hg'P, hg'Q⟩ := V.hAp_GammaL g hg
      refine hZ_of_GL _ hgzA ⟨hg' * hz' * hg'⁻¹, hGL_norm hg' hz' hz'GL, fun P => ?_, fun Q => ?_⟩
      · rw [permOnSubsetFamily_mul_A V ((genGroup m.aGens).mul_mem hgA (V.hAp_le_A (V.hZ_le_Ap hz)))
          ((genGroup m.aGens).inv_mem hgA), permOnSubsetFamily_mul_A V hgA (V.hAp_le_A (V.hZ_le_Ap hz)),
          permOnSubsetFamily_inv_A V hgA, Perm.mul_apply, Perm.mul_apply]
        have hinv : (permOnSubsetFamily m.B_all g)⁻¹ (inl2M m.M P) =
            inl2M m.M (ι.symm ((projHom _ _ hg')⁻¹ (ι P))) := by
          apply (permOnSubsetFamily m.B_all g).injective
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg'P, Equiv.apply_symm_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Equiv.symm_apply_apply]
        rw [hinv, hz'P, hg'P, map_mul, map_mul, map_inv, Perm.mul_apply, Perm.mul_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · rw [permOnSubsetFamily_mul_A V ((genGroup m.aGens).mul_mem hgA (V.hAp_le_A (V.hZ_le_Ap hz)))
          ((genGroup m.aGens).inv_mem hgA), permOnSubsetFamily_mul_A V hgA (V.hAp_le_A (V.hZ_le_Ap hz)),
          permOnSubsetFamily_inv_A V hgA, Perm.mul_apply, Perm.mul_apply]
        have hinv : (permOnSubsetFamily m.B_all g)⁻¹ (inr2M m.M Q) =
            inr2M m.M (ιStar.symm ((projHom _ _ (dualGammaL hg'))⁻¹ (ιStar Q))) := by
          apply (permOnSubsetFamily m.B_all g).injective
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hg'Q, Equiv.apply_symm_apply, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, Equiv.symm_apply_apply]
        have hdg_inv : dualGammaL hg'⁻¹ = (dualGammaL hg')⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← dualGammaL_mul' hg'⁻¹ hg', inv_mul_cancel, dualGammaL_one])
        rw [hinv, hz'Q, hg'Q, dualGammaL_mul', dualGammaL_mul', hdg_inv, map_mul, map_mul, map_inv,
          Perm.mul_apply, Perm.mul_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    obtain ⟨h1, h1GL, h1P, h1Q⟩ := V.hZ_GL _ hgz
    obtain ⟨hP', hQ'⟩ := gamma_conj_action V (V.hZ_le_Ap hgz) h1P h1Q
    have hconj_eq : m.γPerm * g * z * (m.γPerm * g)⁻¹ = m.γPerm * (g * z * g⁻¹) * m.γPerm⁻¹ := by group
    rw [hconj_eq]
    exact hZ_of_GL _ (hconj_eq ▸ hmemA) ⟨dualGammaL h1, dualGammaL_mem_GLV h1GL, hP', hQ'⟩

/-- Every `a ∈ genGroup m.aPlusGens` factors as `frobGen ^ j * z` (`j < m.e`, `z ∈ genGroup m.zGens`). -/
theorem g3_Aplus_factor_frob_Z {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    {g : Perm (Fin f.natDegree)} (hg : g ∈ genGroup m.aPlusGens) :
    ∃ (j : ℕ) (z : Perm (Fin f.natDegree)), j < m.e ∧ z ∈ genGroup m.zGens ∧ g = m.frobGen ^ j * z := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  let _ : Fintype K := Fintype.ofFinite K
  have _ : Finite (RingAut K) := Finite.of_injective (fun f : RingAut K => (f : K → K)) (fun _ _ h => RingEquiv.ext (congrFun h))
  obtain ⟨h, hP, hQ⟩ := V.hAp_GammaL g hg
  -- `gammaSigma K _ h ∈ RingAut K` is a power `frobAut^j` (`j < m.e`)!
  let φ : RingAut K := Geometry.frobAut K m.p
  have hφ_pow : ∀ τ : RingAut K, ∃ j < m.e, φ ^ j = τ := by
    intro τ
    -- Use `GaloisField.card` + `IsCyclic (K ≃ₐ[ZMod m.p] K)`: `φ` has order `m.e` = `|RingAut K|`!
    have hord_φ : orderOf φ = m.e := by
      have hpow_e : φ ^ m.e = 1 := by
        ext x; have hfn : ∀ k : ℕ, (φ ^ k) x = x ^ (m.p ^ k) := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ']
            change φ ((φ ^ k) x) = _
            rw [ih, Geometry.frobAut_apply, ← pow_mul, ← pow_succ]
        rw [hfn m.e]; change x ^ (m.p ^ m.e) = x; rw [V.hq]
        have hcard : Fintype.card K = m.q := by rw [Fintype.card_eq_nat_card, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq]
        rw [← hcard]; exact FiniteField.pow_card x
      have hdvd : orderOf φ ∣ m.e := orderOf_dvd_of_pow_eq_one hpow_e
      have hge : m.e ≤ orderOf φ := by
        by_contra hlt; push Not at hlt
        obtain ⟨u, -, huGen⟩ := V.hPrim
        have hpos : 0 < orderOf φ := orderOf_pos φ
        have h1 : (φ ^ (orderOf φ)) (u : K) = (u : K) := by rw [pow_orderOf_eq_one]; rfl
        have hfn : ∀ k : ℕ, (φ ^ k) (u : K) = (u : K) ^ (m.p ^ k) := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ']
            change φ ((φ ^ k) (u : K)) = _
            rw [ih, Geometry.frobAut_apply, ← pow_mul, ← pow_succ]
        rw [hfn] at h1
        have hu_pow : u ^ (m.p ^ orderOf φ - 1) = 1 := by
          apply Units.ext
          have hmul : (u : K) ^ (m.p ^ orderOf φ - 1) * (u : K) = 1 * (u : K) := by
            rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : m.p.Prime).pos), h1, one_mul]
          exact mul_right_cancel₀ u.ne_zero (by simpa using hmul)
        have hord_u : orderOf u = m.p ^ m.e - 1 := by
          have := orderOf_eq_card_of_forall_mem_zpowers huGen
          rw [Nat.card_units, GaloisField.card m.p m.e (Nat.ne_of_gt V.he)] at this; exact this
        have hdvd2 : m.p ^ m.e - 1 ∣ m.p ^ orderOf φ - 1 := hord_u ▸ orderOf_dvd_of_pow_eq_one hu_pow
        have hlt2 : m.p ^ orderOf φ < m.p ^ m.e := Nat.pow_lt_pow_right (Fact.out : m.p.Prime).one_lt hlt
        have hpos2 : 0 < m.p ^ orderOf φ - 1 := by
          have : 1 < m.p ^ orderOf φ := Nat.one_lt_pow (by omega) (Fact.out : m.p.Prime).one_lt; omega
        have := Nat.le_of_dvd hpos2 hdvd2; omega
      exact le_antisymm (Nat.le_of_dvd V.he hdvd) hge
    have hcard_aut : Nat.card (RingAut K) = m.e := by
      let _ := ZMod.algebra K m.p
      have heqv := ringAutEquivAlgEquiv K m.p
      rw [Nat.card_congr heqv, IsGalois.card_aut_eq_finrank (ZMod m.p) K]
      have hcard : Fintype.card K = m.p ^ m.e := by rw [Fintype.card_eq_nat_card, GaloisField.card m.p m.e (Nat.ne_of_gt V.he)]
      have hfr := Module.card_eq_pow_finrank (K := ZMod m.p) (V := K)
      rw [ZMod.card, hcard] at hfr
      exact (Nat.pow_right_injective (Fact.out : m.p.Prime).two_le hfr).symm
    have hsub : Subgroup.zpowers φ = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hord_φ, hcard_aut]
    obtain ⟨kZ, hkZ⟩ := Subgroup.mem_zpowers_iff.1 (hsub ▸ Subgroup.mem_top τ)
    let j : ℕ := (kZ % (m.e : ℤ)).toNat
    have he_posZ : (0 : ℤ) < (m.e : ℤ) := by have := V.he; omega
    have he_neZ : (m.e : ℤ) ≠ 0 := by omega
    refine ⟨j, ?_, ?_⟩
    · have hlt := Int.emod_lt_of_pos kZ he_posZ
      have hnn := Int.emod_nonneg kZ he_neZ
      omega
    · rw [← hkZ, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg kZ he_neZ)]
      have hmod : (kZ % (m.e : ℤ)) = kZ % (orderOf φ : ℤ) := by rw [hord_φ]
      rw [hmod]; exact zpow_mod_orderOf φ kZ
  obtain ⟨j, hj, hφj⟩ := hφ_pow (gammaSigma K _ h)
  let hF : GammaL K (Fin (m.kd + 3) → K) := ⟨coordAut (m.kd + 3) φ, coordAut_mem _ _⟩
  have hσF : gammaSigma K _ hF = φ := by
    ext x; have h1 := congrFun (gammaSigma_spec hF x (Pi.single 0 (1 : K))) 0
    simp only [hF, coordAut, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      map_one, mul_one] at h1; exact h1.symm
  let hL : GammaL K (Fin (m.kd + 3) → K) := (hF ^ j)⁻¹ * h
  have hL_GL : (hL : Perm (Fin (m.kd + 3) → K)) ∈ GLV K (Fin (m.kd + 3) → K) := by
    rw [← Subgroup.mem_subgroupOf, ← ker_gammaSigma, MonoidHom.mem_ker, map_mul, map_inv, map_pow, hσF, hφj,
      inv_mul_cancel]
  obtain ⟨r, t, ht, hrtP, hrtQ⟩ := g3_PGL_surj V hL hL_GL
  let z := m.diagGen ^ r * t
  have hzZ : z ∈ genGroup m.zGens := (genGroup m.zGens).mul_mem ((genGroup m.zGens).pow_mem V.hdiag_mem r) (V.hT_le_Z ht)
  have hfpow : ∀ k : ℕ,
      (∀ P, permOnSubsetFamily m.B_all (m.frobGen ^ k) (inl2M m.M P) =
        inl2M m.M (ι.symm (projHom K _ (hF ^ k) (ι P)))) ∧
      (∀ Q, permOnSubsetFamily m.B_all (m.frobGen ^ k) (inr2M m.M Q) =
        inr2M m.M (ιStar.symm (projHom K _ (dualGammaL (hF ^ k)) (ιStar Q)))) := by
    intro k; induction k with
    | zero => exact ⟨fun P => by simp [permOnSubsetFamily_one_A V], fun Q => by simp [permOnSubsetFamily_one_A V, dualGammaL_one]⟩
    | succ k ih =>
      have hfA : m.frobGen ∈ genGroup m.aGens := V.hAp_le_A V.hfrob_mem
      rw [pow_succ, permOnSubsetFamily_mul_A V ((genGroup m.aGens).pow_mem hfA k) hfA, pow_succ]
      refine ⟨fun P => by
        rw [Perm.mul_apply, V.hfrob_act.1, ih.1, map_mul, Perm.mul_apply, Equiv.apply_symm_apply], fun Q => by
        rw [Perm.mul_apply, V.hfrob_act.2, ih.2, dualGammaL_mul', map_mul, Perm.mul_apply, Equiv.apply_symm_apply]⟩
  have hfz : g = m.frobGen ^ j * z := V.hAct_inj g (V.hAp_le_A hg) _
    ((genGroup m.aGens).mul_mem ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) j) (V.hAp_le_A (V.hZ_le_Ap hzZ))) (by
    rw [permOnSubsetFamily_mul_A V ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) j) (V.hAp_le_A (V.hZ_le_Ap hzZ))]
    ext idx; by_cases hlt : idx.1 < m.M
    · have he : idx = inl2M m.M ⟨idx.1, hlt⟩ := Fin.ext rfl
      rw [he, hP, Perm.mul_apply, hrtP, (hfpow j).1, Equiv.apply_symm_apply, ← Perm.mul_apply, ← map_mul]
      simp [hL]; rfl
    · have he : idx = inr2M m.M ⟨idx.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
      rw [he, hQ, Perm.mul_apply, hrtQ, (hfpow j).2, Equiv.apply_symm_apply, ← Perm.mul_apply, ← map_mul,
        ← dualGammaL_mul']
      simp [hL]; rfl)
  exact ⟨j, z, hj, hzZ, hfz⟩

/-- `m.γPerm` commutes with `m.frobGen` in `genGroup m.aGens`. -/
theorem g3_gamma_comm_frob {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    m.γPerm * m.frobGen = m.frobGen * m.γPerm := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  let hF : GammaL K (Fin (m.kd + 3) → K) := ⟨coordAut (m.kd + 3) (Geometry.frobAut K m.p), coordAut_mem _ _⟩
  obtain ⟨hP', hQ'⟩ := gamma_conj_action V V.hfrob_mem V.hfrob_act.1 V.hfrob_act.2
  have hconj : m.γPerm * m.frobGen * m.γPerm⁻¹ = m.frobGen := V.hAct_inj _
    ((genGroup m.aGens).mul_mem ((genGroup m.aGens).mul_mem V.hγ_mem (V.hAp_le_A V.hfrob_mem))
      ((genGroup m.aGens).inv_mem V.hγ_mem)) _ (V.hAp_le_A V.hfrob_mem) (by
    ext j; by_cases hj : j.1 < m.M
    · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hje, hP', dualGammaL_frob (K := K) (p := m.p) (d := m.kd + 3), V.hfrob_act.1]
    · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
      rw [hje, hQ', dualGammaL_frob (K := K) (p := m.p) (d := m.kd + 3), V.hfrob_act.2])
  calc m.γPerm * m.frobGen = (m.γPerm * m.frobGen * m.γPerm⁻¹) * m.γPerm := by group
    _ = m.frobGen * m.γPerm := by rw [hconj]

/-- Every commutator `[a, b]` of `a, b ∈ A` lies in `Z` (`A / Z` is abelian). -/
theorem g3_commutator_mem_Z {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    ∀ a ∈ genGroup m.aGens, ∀ b ∈ genGroup m.aGens, a * b * a⁻¹ * b⁻¹ ∈ genGroup m.zGens := by
  have hZnorm := g3_Z_normal_A V
  have hγf := g3_gamma_comm_frob V
  -- Every `a ∈ A` writes as `γ^ba * frob^ja * za` with `za ∈ Z`!
  have hform : ∀ a ∈ genGroup m.aGens, ∃ (ba : Bool) (ja : ℕ) (za : Perm (Fin f.natDegree)),
      za ∈ genGroup m.zGens ∧ a = (if ba then m.γPerm else 1) * m.frobGen ^ ja * za := by
    intro a ha
    rcases g3_mem_A_cases V ha with hAp | ⟨g, hg, rfl⟩
    · obtain ⟨j, z, -, hz, rfl⟩ := g3_Aplus_factor_frob_Z V hAp
      exact ⟨false, j, z, hz, by simp⟩
    · obtain ⟨j, z, -, hz, rfl⟩ := g3_Aplus_factor_frob_Z V hg
      exact ⟨true, j, z, hz, by simp [mul_assoc]⟩
  -- `γ` and `frob` commute, so the `(ba, ja)` parts commute identically!
  have hcomm_part : ∀ (ba bb : Bool) (ja jb : ℕ),
      ((if ba then m.γPerm else 1) * m.frobGen ^ ja) * ((if bb then m.γPerm else 1) * m.frobGen ^ jb) =
      ((if bb then m.γPerm else 1) * m.frobGen ^ jb) * ((if ba then m.γPerm else 1) * m.frobGen ^ ja) := by
    intro ba bb ja jb
    have hpow : ∀ k : ℕ, m.γPerm * m.frobGen ^ k = m.frobGen ^ k * m.γPerm := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hγf, ← mul_assoc]
    cases ba <;> cases bb <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · rw [← pow_add, ← pow_add, add_comm]
    · rw [← mul_assoc, ← hpow ja, mul_assoc, ← pow_add, mul_assoc, ← pow_add, add_comm]
    · rw [mul_assoc, ← pow_add, ← mul_assoc, ← hpow jb, mul_assoc, ← pow_add, add_comm]
    · calc m.γPerm * m.frobGen ^ ja * (m.γPerm * m.frobGen ^ jb)
          = m.γPerm * (m.frobGen ^ ja * m.γPerm) * m.frobGen ^ jb := by group
        _ = m.γPerm * (m.γPerm * m.frobGen ^ ja) * m.frobGen ^ jb := by rw [hpow ja]
        _ = m.γPerm * m.γPerm * (m.frobGen ^ (ja + jb)) := by rw [pow_add]; group
        _ = m.γPerm * m.γPerm * (m.frobGen ^ (jb + ja)) := by rw [add_comm]
        _ = m.γPerm * (m.γPerm * m.frobGen ^ jb) * m.frobGen ^ ja := by rw [pow_add]; group
        _ = m.γPerm * (m.frobGen ^ jb * m.γPerm) * m.frobGen ^ ja := by rw [hpow jb]
        _ = m.γPerm * m.frobGen ^ jb * (m.γPerm * m.frobGen ^ ja) := by group
  intro a ha b hb
  obtain ⟨ba, ja, za, hza, rfl⟩ := hform a ha
  obtain ⟨bb, jb, zb, hzb, rfl⟩ := hform b hb
  set pa := (if ba then m.γPerm else 1) * m.frobGen ^ ja
  set pb := (if bb then m.γPerm else 1) * m.frobGen ^ jb
  have hpaA : pa ∈ genGroup m.aGens := (genGroup m.aGens).mul_mem
    (by cases ba; exact (genGroup m.aGens).one_mem; exact V.hγ_mem)
    ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) ja)
  have hpbA : pb ∈ genGroup m.aGens := (genGroup m.aGens).mul_mem
    (by cases bb; exact (genGroup m.aGens).one_mem; exact V.hγ_mem)
    ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) jb)
  have hcomm : pa * pb = pb * pa := hcomm_part ba bb ja jb
  have h1 : pa * za * (pb * zb) * (pa * za)⁻¹ * (pb * zb)⁻¹ =
      (pa * za * pa⁻¹) * ((pa * pb) * zb * (pa * pb)⁻¹) * (pb * (pa * za⁻¹ * pa⁻¹) * pb⁻¹) * (pb * zb⁻¹ * pb⁻¹) := by
    have hcomm_inv : pa⁻¹ * pb⁻¹ = pb⁻¹ * pa⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, hcomm]
    have hp : pa * pb * pa⁻¹ = pb := by rw [hcomm]; group
    calc pa * za * (pb * zb) * (pa * za)⁻¹ * (pb * zb)⁻¹
        = pa * za * pb * zb * za⁻¹ * (pa⁻¹ * pb⁻¹) * pb * zb⁻¹ * pb⁻¹ := by group
      _ = pa * za * pb * zb * za⁻¹ * (pb⁻¹ * pa⁻¹) * pb * zb⁻¹ * pb⁻¹ := by rw [hcomm_inv]
      _ = (pa * za * pa⁻¹) * ((pa * pb) * zb * (pa * pb)⁻¹) *
            ((pa * pb * pa⁻¹) * (pa * za⁻¹ * pa⁻¹) * (pa * pb * pa⁻¹)⁻¹) * (pb * zb⁻¹ * pb⁻¹) := by group
      _ = (pa * za * pa⁻¹) * ((pa * pb) * zb * (pa * pb)⁻¹) *
            (pb * (pa * za⁻¹ * pa⁻¹) * pb⁻¹) * (pb * zb⁻¹ * pb⁻¹) := by rw [hp]
  rw [h1]
  refine (genGroup m.zGens).mul_mem ((genGroup m.zGens).mul_mem ((genGroup m.zGens).mul_mem ?_ ?_) ?_) ?_
  · exact hZnorm pa hpaA za hza
  · exact hZnorm (pa * pb) ((genGroup m.aGens).mul_mem hpaA hpbA) zb hzb
  · exact hZnorm pb hpbA (pa * za⁻¹ * pa⁻¹) (hZnorm pa hpaA za⁻¹ ((genGroup m.zGens).inv_mem hza))
  · exact hZnorm pb hpbA zb⁻¹ ((genGroup m.zGens).inv_mem hzb)

/-- `Z / T` inside `A / T` is cyclic, generated by the image of `m.diagGen`. -/
theorem g3_Z_mod_T_cyclic {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    [hTn : ((genGroup m.tGens).subgroupOf (genGroup m.aGens)).Normal] :
    IsCyclic (((genGroup m.zGens).subgroupOf (genGroup m.aGens)).map
      (QuotientGroup.mk' ((genGroup m.tGens).subgroupOf (genGroup m.aGens)))) := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let TA := (genGroup m.tGens).subgroupOf (genGroup m.aGens)
  let ZA := (genGroup m.zGens).subgroupOf (genGroup m.aGens)
  let π := QuotientGroup.mk' TA
  let dA : genGroup m.aGens := ⟨m.diagGen, V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)⟩
  refine ⟨⟨⟨π dA, ⟨dA, V.hdiag_mem, rfl⟩⟩, fun x => ?_⟩⟩
  rcases x with ⟨q, z, hzZ, rfl⟩
  obtain ⟨h, hhGL, hP, hQ⟩ := V.hZ_GL z.1 hzZ
  obtain ⟨r, t, ht, hrtP, hrtQ⟩ := g3_PGL_surj V h hhGL
  have hz_eq : z.1 = m.diagGen ^ r * t := V.hAct_inj z.1 z.2 _
    ((genGroup m.aGens).mul_mem ((genGroup m.aGens).pow_mem dA.2 r) (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht)))) (by
    ext j; by_cases hj : j.1 < m.M
    · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl; rw [hje, hP, hrtP]
    · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega); rw [hje, hQ, hrtQ])
  refine Subgroup.mem_zpowers_iff.2 ⟨(r : ℤ), Subtype.ext ?_⟩
  rw [zpow_natCast]
  change (π dA) ^ r = π z
  have hz_sub : z = dA ^ r * ⟨t, V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))⟩ := Subtype.ext hz_eq
  rw [hz_sub, map_mul, map_pow]
  have ht1 : π ⟨t, V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))⟩ = 1 :=
    (QuotientGroup.eq_one_iff _).2 ht
  rw [ht1, mul_one]

/-- Cayley–Hamilton element-order bound: every `x ∈ genGroup m.aGens` has `orderOf x ≤ 2 * n^2`. -/
theorem g3_orderOf_le {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    ∀ x ∈ genGroup m.aGens, orderOf x ≤ 2 * f.natDegree ^ 2 := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  let d := m.kd + 3
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = m.q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq]
  have hq2 : 2 ≤ m.q := by have := Fintype.one_lt_card (α := K); omega
  have hZnorm := g3_Z_normal_A V
  -- Every `z ∈ Z` has `orderOf z ≤ q^d` via Cayley–Hamilton on `K[L] ⊆ End_K(K^d)`!
  have hz_ord : ∀ z ∈ genGroup m.zGens, orderOf z ≤ m.q ^ d := by
    intro z hz
    obtain ⟨h, hhGL, hP, hQ⟩ := V.hZ_GL z hz
    obtain ⟨L, hL⟩ := hhGL
    -- Any power `z^k` with `L^k = 1` satisfies `z^k = 1`!
    have hzk_eq : ∀ k : ℕ, L ^ k = 1 → z ^ k = 1 := fun k hk => by
      have hhk : (h ^ k : GammaL K (Fin d → K)) = 1 := Subtype.ext (by
        change (h : Perm (Fin d → K)) ^ k = 1; rw [← hL, ← map_pow, hk, map_one])
      have hact : ∀ k' : ℕ,
          (∀ P, permOnSubsetFamily m.B_all (z ^ k') (inl2M m.M P) =
            inl2M m.M (ι.symm (projHom K _ (h ^ k') (ι P)))) ∧
          (∀ Q, permOnSubsetFamily m.B_all (z ^ k') (inr2M m.M Q) =
            inr2M m.M (ιStar.symm (projHom K _ (dualGammaL (h ^ k')) (ιStar Q)))) := by
        intro k'; induction k' with
        | zero => exact ⟨fun P => by simp [permOnSubsetFamily_one_A V], fun Q => by simp [permOnSubsetFamily_one_A V, dualGammaL_one]⟩
        | succ k' ih =>
          have hzA := V.hAp_le_A (V.hZ_le_Ap hz)
          rw [pow_succ, permOnSubsetFamily_mul_A V ((genGroup m.aGens).pow_mem hzA k') hzA, pow_succ]
          exact ⟨fun P => by rw [Perm.mul_apply, hP, ih.1, map_mul, Perm.mul_apply, Equiv.apply_symm_apply],
            fun Q => by rw [Perm.mul_apply, hQ, ih.2, dualGammaL_mul', map_mul, Perm.mul_apply, Equiv.apply_symm_apply]⟩
      refine V.hAct_inj (z ^ k) ((genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap hz)) k) 1 (genGroup m.aGens).one_mem ?_
      rw [permOnSubsetFamily_one_A V]
      ext j; by_cases hj : j.1 < m.M
      · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hje, (hact k).1, hhk, map_one]; simp
      · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
        rw [hje, (hact k).2, hhk, dualGammaL_one, map_one]; simp
    have _ : Finite ((Fin d → K) ≃ₗ[K] (Fin d → K)) :=
      Finite.of_injective (fun f => (f : (Fin d → K) → (Fin d → K))) (fun _ _ h => LinearEquiv.ext (congrFun h))
    have hord_le_L : orderOf z ≤ orderOf L :=
      Nat.le_of_dvd (orderOf_pos L) (orderOf_dvd_of_pow_eq_one (hzk_eq (orderOf L) (pow_orderOf_eq_one L)))
    -- Bound `orderOf L ≤ q^d` by mapping `Fin (orderOf L) ↪ R := K[L]` and `Fin d → K ↠ R` via Cayley–Hamilton!
    let Aend := (Fin d → K) →ₗ[K] (Fin d → K)
    let M : Aend := L.toLinearMap
    let R : Subalgebra K Aend := Algebra.adjoin K {M}
    have _ : Finite Aend :=
      Finite.of_injective (fun f : Aend => (f : (Fin d → K) → (Fin d → K))) (fun _ _ h => LinearMap.ext (congrFun h))
    let _ : Fintype Aend := Fintype.ofFinite Aend
    let _ : Fintype R := Fintype.ofFinite R
    have hfin_R : Fintype.card R ≤ m.q ^ d := by
      let ev : (Fin d → K) → R := fun c => ∑ i : Fin d, c i • ⟨M ^ i.1, Subalgebra.pow_mem R (Algebra.subset_adjoin rfl) i.1⟩
      have hev_surj : Function.Surjective ev := by
        intro r
        have hr : r.1 ∈ Algebra.adjoin K ({M} : Set Aend) := r.2
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
        obtain ⟨P, hP⟩ := hr
        let χ : K[X] := LinearMap.charpoly M
        have hχ_mon : χ.Monic := LinearMap.charpoly_monic M
        have hχ_deg : χ.natDegree = d := by
          rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
        have hχ_M : Polynomial.aeval M χ = 0 := LinearMap.aeval_self_charpoly M
        let Q := P %ₘ χ
        have hQ_aeval : Polynomial.aeval M Q = r.1 := by
          have hdiv := Polynomial.modByMonic_add_div P χ
          have := congrArg (Polynomial.aeval M) hdiv
          rw [map_add, map_mul, hχ_M, zero_mul, add_zero] at this
          exact this.trans hP
        have hQ_deg : Q.natDegree < d ∨ Q = 0 := by
          by_cases h0 : Q = 0
          · exact Or.inr h0
          · left; rw [← hχ_deg]
            have hlt := Polynomial.degree_modByMonic_lt P hχ_mon
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hχ_mon.ne_zero] at hlt
            exact WithBot.coe_lt_coe.1 hlt
        refine ⟨fun i => Q.coeff i.1, Subtype.ext ?_⟩
        rw [← hQ_aeval]
        change R.val (∑ i : Fin d, Q.coeff i.1 • (⟨M ^ i.1, Subalgebra.pow_mem R (Algebra.subset_adjoin rfl) i.1⟩ : R)) =
          Polynomial.aeval M Q
        rw [map_sum]; simp only [map_smul]
        rw [Polynomial.aeval_eq_sum_range' (n := d) (by
          rcases hQ_deg with hlt | h0
          · exact hlt
          · rw [h0]; simp; omega)]
        rw [← Fin.sum_univ_eq_sum_range]; rfl
      calc Fintype.card R ≤ Fintype.card (Fin d → K) := Fintype.card_le_of_surjective ev hev_surj
        _ = m.q ^ d := by rw [Fintype.card_fun, Fintype.card_fin, hcardK]
    have hinj : Function.Injective (fun i : Fin (orderOf L) =>
        (⟨M ^ i.1, Subalgebra.pow_mem R (Algebra.subset_adjoin rfl) i.1⟩ : R)) := by
      intro i j hij
      wlog hle : i.1 ≤ j.1 generalizing i j
      · exact (this hij.symm (by omega)).symm
      have hM : M ^ i.1 = M ^ j.1 := congrArg Subtype.val hij
      have hLpow : ∀ k : ℕ, (L ^ k).toLinearMap = M ^ k := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
      have hLeq : L ^ i.1 = L ^ j.1 := LinearEquiv.toLinearMap_injective (by rw [hLpow, hLpow, hM])
      exact Fin.ext (by
        by_contra hne
        have hdiff : L ^ (j.1 - i.1) = 1 := by
          apply mul_left_cancel (a := L ^ i.1)
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hLeq]
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        have := Nat.le_of_dvd (by omega) hdvd; omega)
    have hL_le : orderOf L ≤ m.q ^ d := by
      have h1 := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at h1
      exact h1.trans hfin_R
    exact hord_le_L.trans hL_le
  -- Now for any `x ∈ A`, `x ^ (2 * m.e) ∈ Z`!
  intro x hx
  have hx2e_Z : x ^ (2 * m.e) ∈ genGroup m.zGens := by
    -- `x^2 ∈ A⁺`, and `(x^2)^e ∈ Z` (since `frob^e = 1` on `K`)!
    have hx2_Ap : x ^ 2 ∈ genGroup m.aPlusGens := by
      rcases g3_mem_A_cases V hx with hAp | ⟨g, hg, rfl⟩
      · exact (genGroup m.aPlusGens).pow_mem hAp 2
      · rw [sq]
        have hγ_inv : m.γPerm⁻¹ = m.γPerm := (eq_inv_of_mul_eq_one_left V.hγ_sq).symm
        have hγ_norm : m.γPerm * g * m.γPerm⁻¹ ∈ genGroup m.aPlusGens := by
          obtain ⟨h, hP, hQ⟩ := V.hAp_GammaL g hg
          obtain ⟨hP', hQ'⟩ := gamma_conj_action V hg hP hQ
          obtain ⟨g', hg', hg'P, hg'Q⟩ := V.hPGammaL_surj (dualGammaL h)
          have heq : m.γPerm * g * m.γPerm⁻¹ = g' := V.hAct_inj _
            ((genGroup m.aGens).mul_mem ((genGroup m.aGens).mul_mem V.hγ_mem (V.hAp_le_A hg))
              ((genGroup m.aGens).inv_mem V.hγ_mem)) _ (V.hAp_le_A hg') (by
            ext j; by_cases hj : j.1 < m.M
            · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl; rw [hje, hP', hg'P]
            · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega); rw [hje, hQ', hg'Q])
          exact heq ▸ hg'
        have h1 : m.γPerm * g * (m.γPerm * g) = (m.γPerm * g * m.γPerm⁻¹) * g := by rw [hγ_inv]; group
        rw [h1]; exact (genGroup m.aPlusGens).mul_mem hγ_norm hg
    obtain ⟨h, hP, hQ⟩ := V.hAp_GammaL (x ^ 2) hx2_Ap
    have hpow_Z : (h ^ m.e : GammaL K (Fin d → K)).1 ∈ GLV K _ := by
      rw [← Subgroup.mem_subgroupOf, ← ker_gammaSigma, MonoidHom.mem_ker, map_pow]
      let _ := ZMod.algebra K m.p
      have _ : Finite (RingAut K) := Finite.of_injective (fun f : RingAut K => (f : K → K)) (fun _ _ h => RingEquiv.ext (congrFun h))
      let _ : Fintype (RingAut K) := Fintype.ofFinite (RingAut K)
      have hcard_aut : Nat.card (RingAut K) = m.e := by
        rw [Nat.card_congr (ringAutEquivAlgEquiv K m.p), IsGalois.card_aut_eq_finrank (ZMod m.p) K]
        have hfr := Module.card_eq_pow_finrank (K := ZMod m.p) (V := K)
        rw [ZMod.card, hcardK, ← V.hq] at hfr
        exact (Nat.pow_right_injective (Fact.out : m.p.Prime).two_le hfr).symm
      have hpow_card : ∀ a : RingAut K, a ^ Fintype.card (RingAut K) = 1 := fun _ => pow_card_eq_one
      rw [← Nat.card_eq_fintype_card, hcard_aut] at hpow_card
      exact hpow_card _
    obtain ⟨r, t, ht, hrtP, hrtQ⟩ := g3_PGL_surj V (h ^ m.e) hpow_Z
    have hrtZ : m.diagGen ^ r * t ∈ genGroup m.zGens :=
      (genGroup m.zGens).mul_mem ((genGroup m.zGens).pow_mem V.hdiag_mem r) (V.hT_le_Z ht)
    set x2 := x ^ 2
    have hpow_act : ∀ k : ℕ,
        (∀ P, permOnSubsetFamily m.B_all (x2 ^ k) (inl2M m.M P) =
          inl2M m.M (ι.symm (projHom K _ (h ^ k) (ι P)))) ∧
        (∀ Q, permOnSubsetFamily m.B_all (x2 ^ k) (inr2M m.M Q) =
          inr2M m.M (ιStar.symm (projHom K _ (dualGammaL (h ^ k)) (ιStar Q)))) := by
      intro k; induction k with
      | zero => exact ⟨fun P => by simp [permOnSubsetFamily_one_A V], fun Q => by simp [permOnSubsetFamily_one_A V, dualGammaL_one]⟩
      | succ k ih =>
        have hx2A := V.hAp_le_A hx2_Ap
        rw [pow_succ, permOnSubsetFamily_mul_A V ((genGroup m.aGens).pow_mem hx2A k) hx2A, pow_succ]
        exact ⟨fun P => by rw [Perm.mul_apply, hP, ih.1, map_mul, Perm.mul_apply, Equiv.apply_symm_apply],
          fun Q => by rw [Perm.mul_apply, hQ, ih.2, dualGammaL_mul', map_mul, Perm.mul_apply, Equiv.apply_symm_apply]⟩
    have heq : x ^ (2 * m.e) = m.diagGen ^ r * t := V.hAct_inj _ ((genGroup m.aGens).pow_mem hx _) _
      (V.hAp_le_A (V.hZ_le_Ap hrtZ)) (by
      rw [pow_mul]
      ext j; by_cases hj : j.1 < m.M
      · have hje : j = inl2M m.M ⟨j.1, hj⟩ := Fin.ext rfl; rw [hje, (hpow_act m.e).1, hrtP]
      · have hje : j = inr2M m.M ⟨j.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega); rw [hje, (hpow_act m.e).2, hrtQ])
    exact heq ▸ hrtZ
  have hord_x : orderOf x ≤ (2 * m.e) * orderOf (x ^ (2 * m.e)) := by
    have hdvd : orderOf x ∣ (2 * m.e) * orderOf (x ^ (2 * m.e)) :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_mul, pow_orderOf_eq_one])
    exact Nat.le_of_dvd (Nat.mul_pos (by have := V.he; omega) (orderOf_pos _)) hdvd
  have he_le_q : m.e ≤ m.q := Nat.le_of_lt <|
    calc m.e < 2 ^ m.e := Nat.lt_two_pow_self
      _ ≤ m.p ^ m.e := Nat.pow_le_pow_left (Fact.out : m.p.Prime).two_le m.e
      _ = m.q := V.hq
  have hqd1_le_M : m.q ^ (d - 1) ≤ m.M := by
    have hM : m.M = ∑ j ∈ Finset.range d, m.q ^ j := by
      have h1 := Nat.card_congr ι
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom, hcardK, qBinom_one_eq_sum] at h1
      exact h1
    rw [hM]
    exact Finset.single_le_sum (f := fun j => m.q ^ j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by have := V.hd9; omega))
  have hqd1_le_n : m.q ^ (d - 1) ≤ f.natDegree := hqd1_le_M.trans (by have := V.h3M; omega)
  calc orderOf x ≤ (2 * m.e) * orderOf (x ^ (2 * m.e)) := hord_x
    _ ≤ (2 * m.q) * m.q ^ d := Nat.mul_le_mul (by omega) (hz_ord _ hx2e_Z)
    _ = 2 * m.q ^ (d + 1) := by rw [mul_assoc, ← pow_succ']
    _ ≤ 2 * m.q ^ (2 * (d - 1)) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by have := V.hd9; omega))
    _ = 2 * (m.q ^ (d - 1)) ^ 2 := by rw [mul_comm 2 (d - 1), pow_mul]
    _ ≤ 2 * f.natDegree ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hqd1_le_n 2)

end OuterTower

end GaloisGroups.E2E.Primitive
