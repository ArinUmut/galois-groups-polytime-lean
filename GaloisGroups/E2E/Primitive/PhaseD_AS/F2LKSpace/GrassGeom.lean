import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0

/-!
# Family `F2.L` (`PSL_d(q)` on `k`-subspaces): Predicates, Actions, and `q`-Binomial Bounds

Defines the Grassmannian `k`-subspace model and predicates for Family `F2.L`:
* `KSubspace K d k`, `kSubActHom`, `kSubDualInv`, `PSLKSubspace`, `AutKSubspace`;
* `IsF2LKSpace`, `IsF2LKSpaceQRHFree`, `IsF2LKSpaceNormal`, `IsF2LKSpaceComplexPoly`;
* `qBinom_mul_sub_one`, `pow_lt_qBinom`, `qBinom_one_lt_pow`, `qBinom_pred_lt`,
  `qBinom_one_pow_le_sq`;
* `card_kSubspace_eq_qBinom`: `Nat.card (KSubspace K d k) = qBinom (Nat.card K) d k`;
* `card_PG_eq_qBinom_one`: `Nat.card (ℙ K (Fin d → K)) = qBinom (Nat.card K) d 1`;
* `card_AutKSubspace_le_pow_eight_of_eq_or_le8`: `|AutKSubspace| ≤ n^8` whenever `d = 2k`
  (`Prop. 18.1`) or `d ≤ 8`, forcing `9 ≤ d` and `2 ≤ k < d / 2` after `FrontEnd.frontEndP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators Matrix GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

noncomputable section F2LGrassGeom

/-! ## 1. `k`-subspaces, `PΓL_d(K)` action, duality involution at `d = 2k`, and predicates -/

/-- The type of `k`-dimensional `K`-subspaces of `Fin d → K`. -/
abbrev KSubspace (K : Type*) [Field K] (d k : ℕ) : Type _ :=
  { W : Submodule K (Fin d → K) // Module.finrank K W = k }

/-- Extract the field automorphism `σ : K ≃+* K` of `g ∈ GammaL K V`. -/
def gammaLAut {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : GammaL K V) : K ≃+* K :=
  Classical.choose g.2

theorem gammaLAut_spec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : GammaL K V) :
    (∀ x y : V, g.1 (x + y) = g.1 x + g.1 y) ∧
    (∀ (c : K) (x : V), g.1 (c • x) = gammaLAut g c • g.1 x) :=
  Classical.choose_spec g.2

theorem gammaL_map_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (g : GammaL K V) : g.1 0 = 0 := by
  have h := (gammaLAut_spec g).2 0 0
  simpa using h

/-- Image of a `k`-subspace under `g ∈ GammaL K (Fin d → K)`. -/
def kSubMapGammaL {K : Type*} [Field K] {d k : ℕ} (g : GammaL K (Fin d → K))
    (W : KSubspace K d k) : KSubspace K d k :=
  let σ : K ≃+* K := gammaLAut g
  have hadd : ∀ u v : Fin d → K, g.1 (u + v) = g.1 u + g.1 v := (gammaLAut_spec g).1
  have hsmul : ∀ (r : K) (v : Fin d → K), g.1 (r • v) = σ r • g.1 v := (gammaLAut_spec g).2
  have hadd_inv : ∀ u v : Fin d → K, g.1.symm (u + v) = g.1.symm u + g.1.symm v := fun u v => by
    apply g.1.injective
    rw [g.1.apply_symm_apply, hadd, g.1.apply_symm_apply, g.1.apply_symm_apply]
  have hzero_inv : g.1.symm 0 = 0 := by
    apply g.1.injective
    rw [g.1.apply_symm_apply, gammaL_map_zero]
  have hsmul_inv : ∀ (r : K) (v : Fin d → K), g.1.symm (r • v) = σ.symm r • g.1.symm v := fun r v => by
    apply g.1.injective
    rw [g.1.apply_symm_apply, hsmul, σ.apply_symm_apply, g.1.apply_symm_apply]
  let W' : Submodule K (Fin d → K) :=
    { carrier := { v | g.1.symm v ∈ W.1 }
      add_mem' := fun {a b} ha hb => by
        show g.1.symm (a + b) ∈ W.1
        rw [hadd_inv]; exact W.1.add_mem ha hb
      zero_mem' := by
        show g.1.symm 0 ∈ W.1
        rw [hzero_inv]; exact W.1.zero_mem
      smul_mem' := fun c {x} hx => by
        show g.1.symm (c • x) ∈ W.1
        rw [hsmul_inv]; exact W.1.smul_mem (σ.symm c) hx }
  ⟨W', by
    let b : Module.Basis (Fin k) K W.1 := Module.finBasisOfFinrankEq K W.1 W.2
    let f : Fin k → Fin d → K := fun i => g.1 (b i).1
    let gAdd : (Fin d → K) →+ (Fin d → K) :=
      ⟨⟨g.1, gammaL_map_zero g⟩, hadd⟩
    let gInvAdd : (Fin d → K) →+ (Fin d → K) :=
      ⟨⟨g.1.symm, hzero_inv⟩, hadd_inv⟩
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : gInvAdd (∑ i : Fin k, c i • f i) = 0 := by rw [hc, map_zero]
      rw [map_sum] at h0
      have hsum : (∑ i : Fin k, σ.symm (c i) • b i : W.1) = 0 := by
        apply Subtype.ext
        simpa [gInvAdd, f, hsmul_inv, g.1.symm_apply_apply] using h0
      intro i
      have hci : σ.symm (c i) = 0 := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ hsum i
      simpa using congrArg σ hci
    have hspan : Submodule.span K (Set.range f) = W' := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        show g.1.symm (g.1 (b i).1) ∈ W.1
        rw [g.1.symm_apply_apply]; exact (b i).2
      · intro v hv
        have hrepr : ∑ i : Fin k, (b.repr ⟨g.1.symm v, hv⟩ i) • (b i).1 = g.1.symm v := by
          have h1 := congrArg Subtype.val (b.sum_repr ⟨g.1.symm v, hv⟩)
          simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
        have hgv : ∑ i : Fin k, σ (b.repr ⟨g.1.symm v, hv⟩ i) • f i = v := by
          have h1 := congrArg gAdd hrepr
          rw [map_sum] at h1
          simpa [gAdd, f, hsmul, g.1.apply_symm_apply] using h1
        rw [← hgv]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]⟩

theorem mem_kSubMapGammaL_iff {K : Type*} [Field K] {d k : ℕ} (g : GammaL K (Fin d → K))
    (W : KSubspace K d k) (v : Fin d → K) :
    v ∈ (kSubMapGammaL g W).1 ↔ g.1.symm v ∈ W.1 :=
  Iff.rfl

theorem kSubMapGammaL_one {K : Type*} [Field K] {d k : ℕ} (W : KSubspace K d k) :
    kSubMapGammaL (1 : GammaL K (Fin d → K)) W = W := by
  apply Subtype.ext; ext v
  rw [mem_kSubMapGammaL_iff]; rfl

theorem kSubMapGammaL_mul {K : Type*} [Field K] {d k : ℕ} (g₁ g₂ : GammaL K (Fin d → K))
    (W : KSubspace K d k) :
    kSubMapGammaL (g₁ * g₂) W = kSubMapGammaL g₁ (kSubMapGammaL g₂ W) := by
  apply Subtype.ext; ext v
  rw [mem_kSubMapGammaL_iff, mem_kSubMapGammaL_iff, mem_kSubMapGammaL_iff]
  rfl

private theorem nontrivial_fin_fun {K : Type*} [Field K] {d : ℕ} (hd : 0 < d) :
    Nontrivial (Fin d → K) :=
  ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, hd⟩)⟩⟩

/-- Two lifts in `GammaL K V` with the same `projHom` image map every subspace identically. -/
theorem kSubMapGammaL_eq_of_projHom_eq {K : Type*} [Field K] {d k : ℕ}
    [Nontrivial (Fin d → K)] {g₁ g₂ : GammaL K (Fin d → K)}
    (h : projHom K (Fin d → K) g₁ = projHom K (Fin d → K) g₂) (W : KSubspace K d k) :
    kSubMapGammaL g₁ W = kSubMapGammaL g₂ W := by
  have hmem : ∀ (g a : GammaL K (Fin d → K)),
      projHom K (Fin d → K) g = projHom K (Fin d → K) a →
      ∀ x : Fin d → K, x ∈ (kSubMapGammaL g W).1 → x ∈ (kSubMapGammaL a W).1 := by
    intro g a hga x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    · rw [mem_kSubMapGammaL_iff] at hx ⊢
      have h1 : g.1.symm x ≠ 0 := by
        intro h0
        have := congrArg g.1 h0
        rw [g.1.apply_symm_apply, gammaL_map_zero g] at this
        exact hx0 this
      have h2 : a.1.symm x ≠ 0 := by
        intro h0
        have := congrArg a.1 h0
        rw [a.1.apply_symm_apply, gammaL_map_zero a] at this
        exact hx0 this
      have hmk : Projectivization.mk K (g.1.symm x) h1 = Projectivization.mk K (a.1.symm x) h2 := by
        have hinv : (projHom K (Fin d → K) g)⁻¹ = (projHom K (Fin d → K) a)⁻¹ := congrArg Inv.inv hga
        have hpt := congrArg (fun π : Perm (ℙ K (Fin d → K)) => π (Projectivization.mk K x hx0)) hinv
        have hact : ∀ (u : GammaL K (Fin d → K)) (hu : u.1.symm x ≠ 0),
            (projHom K (Fin d → K) u)⁻¹ (Projectivization.mk K x hx0) =
              Projectivization.mk K (u.1.symm x) hu := by
          intro u hu
          rw [Perm.inv_eq_iff_eq]
          change Projectivization.mk K x hx0 = GaloisGroups.E2E.projPerm u (Projectivization.mk K (u.1.symm x) hu)
          rw [GaloisGroups.E2E.projPerm_mk u (u.1.symm x) hu (by rw [u.1.apply_symm_apply]; exact hx0)]
          congr 1
          exact (u.1.apply_symm_apply x).symm
        rw [hact g h1, hact a h2] at hpt
        exact hpt
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ h1 h2).1 hmk
      rw [← inv_smul_smul c (a.1.symm x), hc]
      exact W.1.smul_mem (c⁻¹ : Kˣ) hx
  apply Subtype.ext; ext x
  exact ⟨hmem g₁ g₂ h x, hmem g₂ g₁ h.symm x⟩

/-- Group action homomorphism `PΓL_d(K) →* Perm (KSubspace K d k)`. -/
def kSubActHom (K : Type*) [Field K] (d k : ℕ) :
    PGammaL K (Fin d → K) →* Perm (KSubspace K d k) := by
  classical
  by_cases hd : d = 0
  · exact 1
  · letI : Nontrivial (Fin d → K) := nontrivial_fin_fun (Nat.pos_of_ne_zero hd)
    have hlift : ∀ π : PGammaL K (Fin d → K),
        ∃ g : GammaL K (Fin d → K), projHom K (Fin d → K) g = π.1 := fun π => by
      have hmem : π.1 ∈ (projHom K (Fin d → K)).range := by
        rw [← PGammaL_eq_range]; exact π.2
      exact hmem
    let pick : PGammaL K (Fin d → K) → GammaL K (Fin d → K) := fun π => Classical.choose (hlift π)
    have hpick : ∀ π : PGammaL K (Fin d → K), projHom K (Fin d → K) (pick π) = π.1 :=
      fun π => Classical.choose_spec (hlift π)
    refine
      { toFun := fun π =>
          { toFun := kSubMapGammaL (pick π)
            invFun := kSubMapGammaL (pick π⁻¹)
            left_inv := fun W => by
              rw [← kSubMapGammaL_mul]
              have h1 : projHom K (Fin d → K) (pick π⁻¹ * pick π) = projHom K (Fin d → K) 1 := by
                rw [map_mul, map_one, hpick, hpick, Subgroup.coe_inv, inv_mul_cancel]
              rw [kSubMapGammaL_eq_of_projHom_eq h1 W, kSubMapGammaL_one]
            right_inv := fun W => by
              rw [← kSubMapGammaL_mul]
              have h1 : projHom K (Fin d → K) (pick π * pick π⁻¹) = projHom K (Fin d → K) 1 := by
                rw [map_mul, map_one, hpick, hpick, Subgroup.coe_inv, mul_inv_cancel]
              rw [kSubMapGammaL_eq_of_projHom_eq h1 W, kSubMapGammaL_one] }
        map_one' := by
          apply Equiv.ext; intro W
          have h1 : projHom K (Fin d → K) (pick 1) = projHom K (Fin d → K) 1 := by
            rw [hpick, map_one]; rfl
          change kSubMapGammaL (pick 1) W = W
          rw [kSubMapGammaL_eq_of_projHom_eq h1 W, kSubMapGammaL_one]
        map_mul' := fun π₁ π₂ => by
          apply Equiv.ext; intro W
          change kSubMapGammaL (pick (π₁ * π₂)) W = kSubMapGammaL (pick π₁) (kSubMapGammaL (pick π₂) W)
          rw [← kSubMapGammaL_mul]
          have hm : projHom K (Fin d → K) (pick (π₁ * π₂)) = projHom K (Fin d → K) (pick π₁ * pick π₂) := by
            rw [map_mul, hpick, hpick, hpick]; rfl
          rw [kSubMapGammaL_eq_of_projHom_eq hm W] }

theorem kSubActHom_projHom {K : Type*} [Field K] {d k : ℕ} (hd : 0 < d)
    [Nontrivial (Fin d → K)] (g : GammaL K (Fin d → K)) (W : KSubspace K d k) :
    kSubActHom K d k ⟨projHom K (Fin d → K) g, by rw [PGammaL_eq_range]; exact ⟨g, rfl⟩⟩ W =
      kSubMapGammaL g W := by
  classical
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  unfold kSubActHom
  rw [dite_eq_right hd0]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
  apply kSubMapGammaL_eq_of_projHom_eq
  exact Classical.choose_spec (show ∃ g' : GammaL K (Fin d → K),
    projHom K (Fin d → K) g' = projHom K (Fin d → K) g from ⟨g, rfl⟩)

/-- A projective point lies in `kSubActHom π W` iff `π⁻¹ p` lies in `W`. -/
theorem mem_kSubActHom_pt_iff {K : Type*} [Field K] {d k : ℕ} (hd : 0 < d)
    (π : PGammaL K (Fin d → K)) (W : KSubspace K d k) (p : ℙ K (Fin d → K)) :
    p.rep ∈ (kSubActHom K d k π W).1 ↔ (π.1⁻¹ p).rep ∈ W.1 := by
  let _ : Nontrivial (Fin d → K) := nontrivial_fin_fun hd
  have hmem : π.1 ∈ (projHom K (Fin d → K)).range := by rw [← PGammaL_eq_range]; exact π.2
  obtain ⟨g, hg⟩ := hmem
  have hπ : π = ⟨projHom K (Fin d → K) g, by rw [PGammaL_eq_range]; exact ⟨g, rfl⟩⟩ := Subtype.ext hg.symm
  have hπ1 : π.1 = projHom K (Fin d → K) g := hg.symm
  rw [hπ, kSubActHom_projHom hd, mem_kSubMapGammaL_iff]
  change g.1.symm p.rep ∈ W.1 ↔ ((projHom K (Fin d → K) g)⁻¹ p).rep ∈ W.1
  have hne : g.1.symm p.rep ≠ 0 := by
    intro h0
    have := congrArg g.1 h0
    rw [g.1.apply_symm_apply, gammaL_map_zero g] at this
    exact p.rep_ne_zero this
  have hmk : Projectivization.mk K (g.1.symm p.rep) hne = (projHom K (Fin d → K) g)⁻¹ p := by
    rw [eq_comm, Perm.inv_eq_iff_eq]
    change p = GaloisGroups.E2E.projPerm g (Projectivization.mk K (g.1.symm p.rep) hne)
    rw [GaloisGroups.E2E.projPerm_mk g (g.1.symm p.rep) hne (by rw [g.1.apply_symm_apply]; exact p.rep_ne_zero)]
    refine (Projectivization.mk_rep p).symm.trans ?_
    congr 1
    exact (g.1.apply_symm_apply p.rep).symm
  have hmk2 : Projectivization.mk K (g.1.symm p.rep) hne =
      Projectivization.mk K ((projHom K (Fin d → K) g)⁻¹ p).rep ((projHom K (Fin d → K) g)⁻¹ p).rep_ne_zero := by
    rw [hmk, Projectivization.mk_rep]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hne _).1 hmk2
  constructor
  · intro hv
    rw [← inv_smul_smul c (((projHom K (Fin d → K) g)⁻¹ p).rep), hc]
    exact W.1.smul_mem (c⁻¹ : Kˣ) hv
  · intro hv
    rw [← hc]; exact W.1.smul_mem (c : K) hv

/-- Orthogonal complement of a subspace of `Fin d → K` under the standard dot product. -/
def stdDotOrth {K : Type*} [Field K] {d : ℕ} (W : Submodule K (Fin d → K)) :
    Submodule K (Fin d → K) where
  carrier := { v | ∀ w ∈ W, ∑ i : Fin d, v i * w i = 0 }
  add_mem' := fun hu hv w hw => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu w hw, hv w hw, add_zero]
  zero_mem' := fun w _ => by simp
  smul_mem' := fun c v hv w hw => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hv w hw, mul_zero]

theorem finrank_stdDotOrth {K : Type*} [Field K] {d : ℕ} (W : Submodule K (Fin d → K)) :
    Module.finrank K (stdDotOrth W) + Module.finrank K W = d := by
  let φ : (Fin d → K) →ₗ[K] (W →ₗ[K] K) :=
    { toFun := fun v =>
        { toFun := fun w => ∑ i : Fin d, v i * w.1 i
          map_add' := fun w₁ w₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun v₁ v₂ => by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hker : LinearMap.ker φ = stdDotOrth W := by
    ext v
    simp only [LinearMap.mem_ker, stdDotOrth, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
    constructor
    · intro h w hw; exact h ⟨w, hw⟩
    · intro h ⟨w, hw⟩; exact h w hw
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let fExt : (Fin d → K) →ₗ[K] K := f.comp (Submodule.projectionOnto W W' hW')
    refine ⟨fun i => fExt (Pi.single i 1), ?_⟩
    ext ⟨w, hw⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    have hw_eq : w = ∑ i : Fin d, w i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hval : f ⟨w, hw⟩ = fExt w := by
      change f ⟨w, hw⟩ = f (Submodule.projectionOnto W W' hW' w)
      exact congrArg f (Submodule.projectionOnto_apply_left hW' ⟨w, hw⟩).symm
    rw [hval]
    conv_rhs => rw [hw_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hdual : Module.finrank K (W →ₗ[K] K) = Module.finrank K W := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hdual, hker,
    Module.finrank_fin_fun, add_comm] at hrn
  exact hrn

theorem stdDotOrth_stdDotOrth {K : Type*} [Field K] {d : ℕ} (W : Submodule K (Fin d → K)) :
    stdDotOrth (stdDotOrth W) = W := by
  have hle : W ≤ stdDotOrth (stdDotOrth W) := fun w hw v hv => by
    have := hv w hw
    simpa [mul_comm] using this
  have hdim1 := finrank_stdDotOrth W
  have hdim2 := finrank_stdDotOrth (stdDotOrth W)
  have heq : Module.finrank K W = Module.finrank K (stdDotOrth (stdDotOrth W)) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm

/-- The duality involution `W ↦ W^⊥` on `KSubspace K d k` when `2 * k = d`. -/
def kSubDualInv (K : Type*) [Field K] {d k : ℕ} (hdk : 2 * k = d) :
    Perm (KSubspace K d k) where
  toFun W := ⟨stdDotOrth W.1, by have := finrank_stdDotOrth W.1; have := W.2; omega⟩
  invFun W := ⟨stdDotOrth W.1, by have := finrank_stdDotOrth W.1; have := W.2; omega⟩
  left_inv W := Subtype.ext (stdDotOrth_stdDotOrth W.1)
  right_inv W := Subtype.ext (stdDotOrth_stdDotOrth W.1)

theorem kSubDualInv_sq {K : Type*} [Field K] {d k : ℕ} (hdk : 2 * k = d) :
    kSubDualInv K hdk * kSubDualInv K hdk = 1 := by
  apply Equiv.ext; intro W; apply Subtype.ext
  exact stdDotOrth_stdDotOrth W.1

/-- `kSubDualInv` normalizes `(kSubActHom K d k).range` (`γ (g W) = (g⁻ᵀ) (γ W)`). -/
theorem kSubDualInv_conj_mem_range {K : Type*} [Field K] {d k : ℕ} (hd : 0 < d) (hdk : 2 * k = d)
    (π : PGammaL K (Fin d → K)) :
    kSubDualInv K hdk * kSubActHom K d k π * (kSubDualInv K hdk)⁻¹ ∈ (kSubActHom K d k).range := by
  let _ : Nontrivial (Fin d → K) := nontrivial_fin_fun hd
  have hmem : π.1 ∈ (projHom K (Fin d → K)).range := by rw [← PGammaL_eq_range]; exact π.2
  obtain ⟨g, hg⟩ := hmem
  have hπ : π = ⟨projHom K (Fin d → K) g, by rw [PGammaL_eq_range]; exact ⟨g, rfl⟩⟩ := Subtype.ext hg.symm
  let σ : K ≃+* K := gammaLAut g
  let cInv : (Fin d → K) → (Fin d → K) := fun v i => σ.symm (v i)
  let cFwd : (Fin d → K) → (Fin d → K) := fun v i => σ (v i)
  let L : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
    { toFun := fun v => cInv (g.1 v)
      invFun := fun v => g.1.symm (cFwd v)
      left_inv := fun v => by
        have h1 : cFwd (cInv (g.1 v)) = g.1 v := funext fun i => σ.apply_symm_apply _
        change g.1.symm (cFwd (cInv (g.1 v))) = v
        rw [h1, g.1.symm_apply_apply]
      right_inv := fun v => funext fun i => by
        change σ.symm (g.1 (g.1.symm (cFwd v)) i) = v i
        rw [g.1.apply_symm_apply]
        exact σ.symm_apply_apply (v i)
      map_add' := fun u v => funext fun i => by
        change σ.symm (g.1 (u + v) i) = σ.symm (g.1 u i) + σ.symm (g.1 v i)
        rw [(gammaLAut_spec g).1 u v, Pi.add_apply, map_add]
      map_smul' := fun r v => funext fun i => by
        change σ.symm (g.1 (r • v) i) = r * σ.symm (g.1 v i)
        rw [(gammaLAut_spec g).2 r v, Pi.smul_apply, smul_eq_mul, map_mul, σ.symm_apply_apply] }
  let A : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix' L.toLinearMap
  let B : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix' L.symm.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
    change LinearMap.toMatrix' (L.toLinearMap.comp L.symm.toLinearMap) = 1
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_mul]
    have hcomp : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext x; simp
    change LinearMap.toMatrix' (L.symm.toLinearMap.comp L.toLinearMap) = 1
    rw [hcomp, LinearMap.toMatrix'_id]
  let hFun : Perm (Fin d → K) :=
    { toFun := fun v => cFwd (B.transpose.mulVec v)
      invFun := fun v => A.transpose.mulVec (cInv v)
      left_inv := fun v => by
        have h1 : cInv (cFwd (B.transpose.mulVec v)) = B.transpose.mulVec v :=
          funext fun i => σ.symm_apply_apply _
        change A.transpose.mulVec (cInv (cFwd (B.transpose.mulVec v))) = v
        rw [h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBA, Matrix.transpose_one, Matrix.one_mulVec]
      right_inv := fun v => by
        change cFwd (B.transpose.mulVec (A.transpose.mulVec (cInv v))) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAB, Matrix.transpose_one, Matrix.one_mulVec]
        exact funext fun i => σ.apply_symm_apply (v i) }
  have hh_mem : hFun ∈ GammaL K (Fin d → K) := by
    refine ⟨σ, fun x y => funext fun i => ?_, fun r x => funext fun i => ?_⟩
    · change σ ((B.transpose.mulVec (x + y)) i) = σ ((B.transpose.mulVec x) i) + σ ((B.transpose.mulVec y) i)
      rw [Matrix.mulVec_add, Pi.add_apply, map_add]
    · change σ ((B.transpose.mulVec (r • x)) i) = σ r * σ ((B.transpose.mulVec x) i)
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  let hG : GammaL K (Fin d → K) := ⟨hFun, hh_mem⟩
  refine ⟨⟨projHom K (Fin d → K) hG, by rw [PGammaL_eq_range]; exact ⟨hG, rfl⟩⟩, ?_⟩
  apply Equiv.ext; intro W; apply Subtype.ext; ext v
  rw [kSubActHom_projHom hd, hπ, Perm.mul_apply, Perm.mul_apply]
  have hinv_d : (kSubDualInv K hdk)⁻¹ = kSubDualInv K hdk := by
    rw [inv_eq_iff_mul_eq_one, kSubDualInv_sq]
  rw [hinv_d, kSubActHom_projHom hd]
  change v ∈ (kSubMapGammaL hG W).1 ↔ v ∈ stdDotOrth (kSubMapGammaL g (kSubDualInv K hdk W)).1
  rw [mem_kSubMapGammaL_iff]
  simp only [stdDotOrth, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, mem_kSubMapGammaL_iff, kSubDualInv, Equiv.coe_fn_mk]
  have he_eq : ∀ w, g.1 w = cFwd (A.mulVec w) := fun w => by
    have hL : cInv (g.1 w) = A.mulVec w := by
      change L w = A.mulVec w; simp [A, LinearMap.toMatrix'_mulVec]
    ext i
    have hi := congrFun hL i
    change σ.symm (g.1 w i) = A.mulVec w i at hi
    change g.1 w i = σ (A.mulVec w i)
    rw [← hi, σ.apply_symm_apply]
  have hdot : ∀ (u w : Fin d → K),
      ∑ i : Fin d, u i * (g.1 w) i = σ (∑ j : Fin d, (A.transpose.mulVec (cInv u)) j * w j) := by
    intro u w
    rw [he_eq w, map_sum]
    have h1 : ∀ i : Fin d, u i * (cFwd (A.mulVec w)) i =
        σ ((cInv u) i * (A.mulVec w) i) := fun i => by
      change u i * σ (A.mulVec w i) = σ (σ.symm (u i) * A.mulVec w i)
      rw [map_mul, σ.apply_symm_apply]
    simp_rw [h1, ← map_sum]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro hv w hw
    have hw' : g.1.symm w ∈ stdDotOrth W.1 := hw
    have hv' : A.transpose.mulVec (cInv v) ∈ W.1 := hv
    have h0 := hw' (A.transpose.mulVec (cInv v)) hv'
    have hsymm : w = g.1 (g.1.symm w) := (g.1.apply_symm_apply w).symm
    conv_lhs => rw [hsymm]
    rw [hdot v (g.1.symm w)]
    have hcomm : ∑ j : Fin d, (A.transpose.mulVec (cInv v)) j * g.1.symm w j =
        ∑ j : Fin d, g.1.symm w j * (A.transpose.mulVec (cInv v)) j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hcomm, h0, map_zero]
  · intro hv
    change A.transpose.mulVec (cInv v) ∈ W.1
    rw [← stdDotOrth_stdDotOrth W.1]
    intro u hu
    have h0 : ∑ i : Fin d, v i * (g.1 u) i = 0 := hv (g.1 u) (by
      have : g.1.symm (g.1 u) = u := g.1.symm_apply_apply u
      rwa [this])
    rw [hdot v u, map_eq_zero_iff σ σ.injective] at h0
    simpa [mul_comm] using h0

/-- The image of `PSL_d(K)` acting on `KSubspace K d k`. -/
def PSLKSubspace (K : Type*) [Field K] [Finite K] (d k : ℕ) :
    Subgroup (Perm (KSubspace K d k)) :=
  ((PSL K (Fin d → K)).subgroupOf (PGammaL K (Fin d → K))).map (kSubActHom K d k)

/-- The full Grassmannian automorphism group acting on `KSubspace K d k`:
`PΓL_d(K)` when `2 * k ≠ d`, and `⟨PΓL_d(K), γ⟩` when `2 * k = d`. -/
def AutKSubspace (K : Type*) [Field K] (d k : ℕ) : Subgroup (Perm (KSubspace K d k)) :=
  if hdk : 2 * k = d then
    (kSubActHom K d k).range ⊔ Subgroup.closure {kSubDualInv K hdk}
  else
    (kSubActHom K d k).range

/-- **Family `F2.L`**: `PSL_d(q) ≤ G ≤ PΓL_d(q)` (or `PΓL_d(q).⟨γ⟩` when `d = 2k`)
acting on the Grassmannian of `k`-subspaces (`2 ≤ k ≤ d / 2`). -/
def IsF2LKSpace (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d k : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 2 ≤ k ∧ 2 * k ≤ d ∧
    ∃ φ : Fin f.natDegree ≃ KSubspace (GaloisField p e) d k,
      let G' := (GalLab f ℓ).map (permCongrHom φ).toMonoidHom
      PSLKSubspace (GaloisField p e) d k ≤ G' ∧
        G' ≤ AutKSubspace (GaloisField p e) d k

/-- **QRH-free `F2.L` subfamily**: `d = 2k` (`Prop. 18.1`), `d ≤ 8` (both `|G| ≤ n^8`), or
`m*(gcd(d, q - 1)) ≤ k` (covering all `m* ≤ 2`, `g = 1, 2`, and `M^{m*} ≤ n^2`). -/
def IsF2LKSpaceQRHFree (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d k : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 2 ≤ k ∧ 2 * k ≤ d ∧
    (2 * k = d ∨ d ≤ 8 ∨ ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd d (p ^ e - 1)) ≤ k) ∧
    ∃ φ : Fin f.natDegree ≃ KSubspace (GaloisField p e) d k,
      let G' := (GalLab f ℓ).map (permCongrHom φ).toMonoidHom
      PSLKSubspace (GaloisField p e) d k ≤ G' ∧
        G' ≤ AutKSubspace (GaloisField p e) d k

/-- **Normal `F2.L` subfamily**: `PSL_d(q) ≤ G ⊴ PΓL_d(q)` (`2 ≤ k < d / 2`). -/
def IsF2LKSpaceNormal (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  ∃ (p e d k : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
    1 ≤ e ∧ 2 ≤ k ∧ 2 * k < d ∧
    ∃ φ : Fin f.natDegree ≃ KSubspace (GaloisField p e) d k,
      let G' := (GalLab f ℓ).map (permCongrHom φ).toMonoidHom
      PSLKSubspace (GaloisField p e) d k ≤ G' ∧
        G' ≤ (kSubActHom (GaloisField p e) d k).range ∧
        (G'.subgroupOf (kSubActHom (GaloisField p e) d k).range).Normal

/-- **Full complex-polynomial `F2.L` subfamily**: union of QRH-free and normal-`PΓL` regimes. -/
def IsF2LKSpaceComplexPoly (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsF2LKSpaceQRHFree f ℓ ∨ IsF2LKSpaceNormal f ℓ

theorem isF2LKSpace_of_qrhFree {f : ℤ[X]} {ℓ : Labelling f} (h : IsF2LKSpaceQRHFree f ℓ) :
    IsF2LKSpace f ℓ := by
  rcases h with ⟨p, e, d, k, hp, he, hk, hdk, -, φ, hS, hA⟩
  exact ⟨p, e, d, k, hp, he, hk, hdk, φ, hS, hA⟩

theorem isF2LKSpace_of_normal {f : ℤ[X]} {ℓ : Labelling f} (h : IsF2LKSpaceNormal f ℓ) :
    IsF2LKSpace f ℓ := by
  rcases h with ⟨p, e, d, k, hp, he, hk, hdk, φ, hS, hA, -⟩
  refine ⟨p, e, d, k, hp, he, hk, by omega, φ, hS, ?_⟩
  have hne : ¬ (2 * k = d) := by omega
  simpa [AutKSubspace, hne] using hA

theorem isF2LKSpace_of_complexPoly {f : ℤ[X]} {ℓ : Labelling f} (h : IsF2LKSpaceComplexPoly f ℓ) :
    IsF2LKSpace f ℓ :=
  h.elim isF2LKSpace_of_qrhFree isF2LKSpace_of_normal

/-! ## 2. Exact `q`-binomial identities and inequalities -/

theorem qBinom_one_eq (q d : ℕ) : qBinom q d 1 = ∑ i ∈ Finset.range d, q ^ i := by
  induction d with
  | zero => simp [qBinom]
  | succ d ih =>
    rw [qBinom, qBinom, ih, mul_one, Finset.sum_range_succ]
    simp

theorem mul_qBinom_one (q d : ℕ) (hq : 1 ≤ q) : (q - 1) * qBinom q d 1 = q ^ d - 1 := by
  induction d with
  | zero => simp [qBinom]
  | succ d ih =>
    rw [qBinom_one_eq, Finset.sum_range_succ, mul_add, ← qBinom_one_eq, ih]
    have h1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ hq
    have h2 : q ^ d ≤ q ^ (d + 1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hmul : (q - 1) * q ^ d = q ^ (d + 1) - q ^ d := by
      rw [Nat.sub_mul, one_mul, pow_succ']
    rw [hmul]
    omega

theorem qBinom_one_lt_pow {q d : ℕ} (hq : 2 ≤ q) : qBinom q d 1 < q ^ d := by
  have hm := mul_qBinom_one q d (by omega)
  have hle : qBinom q d 1 ≤ (q - 1) * qBinom q d 1 := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ (by omega)
  omega

theorem qBinom_eq_zero_of_lt (q : ℕ) : ∀ {d k : ℕ}, d < k → qBinom q d k = 0
  | 0, _ + 1, _ => rfl
  | d + 1, k + 1, hlt => by
    rw [qBinom, qBinom_eq_zero_of_lt q (by omega : d < k + 1),
      qBinom_eq_zero_of_lt q (by omega : d < k)]
    simp

theorem qBinom_self (q : ℕ) : ∀ d : ℕ, qBinom q d d = 1
  | 0 => rfl
  | d + 1 => by
    rw [qBinom, qBinom_eq_zero_of_lt q (Nat.lt_succ_self d), Nat.sub_self, pow_zero, one_mul,
      zero_add, qBinom_self q d]

theorem qBinom_pos {q : ℕ} (hq : 1 ≤ q) : ∀ {d k : ℕ}, k ≤ d → 0 < qBinom q d k
  | _, 0, _ => by simp [qBinom]
  | 0, k + 1, hk => by omega
  | d + 1, k + 1, hk => by
    rw [qBinom]
    have h1 : 0 < qBinom q d k := qBinom_pos hq (by omega)
    have h2 : 0 < q ^ (d - k) := Nat.pow_pos (by omega)
    have h3 : 0 < q ^ (d - k) * qBinom q d k := Nat.mul_pos h2 h1
    omega

/-- Fundamental ratio identity `(q^(k+1) - 1) * [d choose k+1]_q = (q^(d-k) - 1) * [d choose k]_q`. -/
theorem qBinom_mul_sub_one {q : ℕ} (hq : 1 ≤ q) :
    ∀ (d k : ℕ), (q ^ (k + 1) - 1) * qBinom q d (k + 1) = (q ^ (d - k) - 1) * qBinom q d k
  | 0, k => by simp [qBinom]
  | d + 1, 0 => by
    simpa [qBinom, pow_one] using mul_qBinom_one q (d + 1) hq
  | d + 1, k + 1 => by
    by_cases hkd : d < k + 1
    · have h1 : qBinom q (d + 1) (k + 2) = 0 := qBinom_eq_zero_of_lt q (by omega)
      have hsub : d + 1 - (k + 1) = 0 := by omega
      rw [h1, hsub]; simp
    · rw [qBinom, qBinom, mul_add, mul_add]
      have ih1 := qBinom_mul_sub_one hq d (k + 1)
      have ih2 := qBinom_mul_sub_one hq d k
      have hsub1 : d + 1 - (k + 1) = d - k := by omega
      rw [hsub1, ih1]
      have hr2 : (q ^ (d - k) - 1) * (q ^ (d - k) * qBinom q d k) =
          q ^ (d - k) * ((q ^ (k + 1) - 1) * qBinom q d (k + 1)) := by
        calc (q ^ (d - k) - 1) * (q ^ (d - k) * qBinom q d k)
            = q ^ (d - k) * ((q ^ (d - k) - 1) * qBinom q d k) := by ring
          _ = q ^ (d - k) * ((q ^ (k + 1) - 1) * qBinom q d (k + 1)) := by rw [← ih2]
      rw [hr2]
      have hL : (q ^ (d - (k + 1)) - 1) * qBinom q d (k + 1) +
            (q ^ (k + 2) - 1) * (q ^ (d - (k + 1)) * qBinom q d (k + 1)) =
          ((q ^ (d - (k + 1)) - 1) + q ^ (d - (k + 1)) * (q ^ (k + 2) - 1)) * qBinom q d (k + 1) := by ring
      have hR : (q ^ (d - k) - 1) * qBinom q d (k + 1) +
            q ^ (d - k) * ((q ^ (k + 1) - 1) * qBinom q d (k + 1)) =
          ((q ^ (d - k) - 1) + q ^ (d - k) * (q ^ (k + 1) - 1)) * qBinom q d (k + 1) := by ring
      rw [hL, hR]
      congr 1
      have hpow1 : 1 ≤ q ^ (d - (k + 1)) := Nat.one_le_pow _ _ hq
      have hpow3 : 1 ≤ q ^ (d - k) := Nat.one_le_pow _ _ hq
      have he1 : q ^ (d - (k + 1)) * q ^ (k + 2) = q ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      have he2 : q ^ (d - k) * q ^ (k + 1) = q ^ (d + 1) := by
        rw [← pow_add]; congr 1; omega
      have hl : (q ^ (d - (k + 1)) - 1) + q ^ (d - (k + 1)) * (q ^ (k + 2) - 1) = q ^ (d + 1) - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, he1]
        have : q ^ (d - (k + 1)) ≤ q ^ (d + 1) := Nat.pow_le_pow_right hq (by omega)
        omega
      have hr : (q ^ (d - k) - 1) + q ^ (d - k) * (q ^ (k + 1) - 1) = q ^ (d + 1) - 1 := by
        rw [Nat.mul_sub_left_distrib, mul_one, he2]
        have : q ^ (d - k) ≤ q ^ (d + 1) := Nat.pow_le_pow_right hq (by omega)
        omega
      rw [hl, hr]

/-- Strict monotonicity `[d choose k-1]_q < [d choose k]_q` for `2 ≤ q`, `1 ≤ k`, `2 * k ≤ d`. -/
theorem qBinom_pred_lt {q d k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hdk : 2 * k ≤ d) :
    qBinom q d (k - 1) < qBinom q d k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  have hid := qBinom_mul_sub_one (q := q) (by omega) d k'
  have hlt_pow : q ^ (k' + 1) - 1 < q ^ (d - k') - 1 := by
    have hlt : q ^ (k' + 1) < q ^ (d - k') := Nat.pow_lt_pow_right (by omega) (by omega)
    have h1 : 1 ≤ q ^ (k' + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hpos : 0 < qBinom q d k' := qBinom_pos (by omega) (by omega)
  have hmul_lt : (q ^ (k' + 1) - 1) * qBinom q d k' < (q ^ (d - k') - 1) * qBinom q d k' :=
    Nat.mul_lt_mul_of_pos_right hlt_pow hpos
  rw [← hid] at hmul_lt
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- Strict lower bound `q ^ (k * (d - k)) < qBinom q d k` for `2 ≤ q`, `1 ≤ k < d`. -/
theorem pow_lt_qBinom {q : ℕ} (hq : 2 ≤ q) :
    ∀ {d k : ℕ}, 1 ≤ k → k < d → q ^ (k * (d - k)) < qBinom q d k
  | 0, _, _, hlt => by omega
  | d + 1, 0, hk, _ => by omega
  | d + 1, 1, _, hlt => by
    rw [one_mul, Nat.succ_sub_one, qBinom_one_eq, Finset.sum_range_succ]
    have hpos : 0 < ∑ x ∈ Finset.range d, q ^ x := by
      rcases d with _ | d'
      · omega
      · rw [Finset.sum_range_succ']; simp
    omega
  | d + 1, k + 2, _, hlt => by
    rw [qBinom]
    have hsub : d + 1 - (k + 2) = d - (k + 1) := by omega
    rw [hsub]
    have hprev := pow_lt_qBinom hq (d := d) (k := k + 1) (by omega) (by omega)
    have hmul : q ^ (d - (k + 1)) * q ^ ((k + 1) * (d - (k + 1))) <
        q ^ (d - (k + 1)) * qBinom q d (k + 1) :=
      Nat.mul_lt_mul_of_pos_left hprev (Nat.pow_pos (by omega))
    have hexp : q ^ (d - (k + 1)) * q ^ ((k + 1) * (d - (k + 1))) =
        q ^ ((k + 2) * (d - (k + 1))) := by
      rw [← pow_add]; congr 1; ring
    rw [hexp] at hmul
    omega

/-- Key QRH-free bound: `[d]_q ^ mStar ≤ [d choose k]_q ^ 2` whenever `mStar ≤ k ≤ d / 2`. -/
theorem qBinom_one_pow_le_sq {q d k mStar : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hdk : 2 * k ≤ d)
    (hm : mStar ≤ k) : qBinom q d 1 ^ mStar ≤ qBinom q d k ^ 2 := by
  have hM : qBinom q d 1 ≤ q ^ d := (qBinom_one_lt_pow hq).le
  have hn : q ^ (k * (d - k)) ≤ qBinom q d k := (pow_lt_qBinom hq (by omega) (by omega)).le
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ d)
  have hexp : d * mStar ≤ 2 * (k * (d - k)) := by
    have hsub : d - k = r := by omega
    rw [hsub, hr]
    have hkr : k ≤ r := by omega
    nlinarith
  calc qBinom q d 1 ^ mStar
      ≤ (q ^ d) ^ mStar := Nat.pow_le_pow_left hM mStar
    _ = q ^ (d * mStar) := (pow_mul q d mStar).symm
    _ ≤ q ^ (2 * (k * (d - k))) := Nat.pow_le_pow_right (by omega) hexp
    _ = (q ^ (k * (d - k))) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ qBinom q d k ^ 2 := Nat.pow_le_pow_left hn 2

/-- `qBinom q d 1 ≤ qBinom q d k` for `2 ≤ q`, `2 ≤ k`, `2 * k ≤ d`. -/
theorem qBinom_one_le_qBinom {q d k : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hdk : 2 * k ≤ d) :
    qBinom q d 1 ≤ qBinom q d k := by
  have h1 : qBinom q d 1 < q ^ d := qBinom_one_lt_pow hq
  have h2 : q ^ (k * (d - k)) < qBinom q d k := pow_lt_qBinom hq (by omega) (by omega)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ d)
  have hexp : d ≤ k * (d - k) := by
    have hsub : d - k = r := by omega
    rw [hsub, hr]
    have hkr : k ≤ r := by omega
    nlinarith
  have h3 : q ^ d ≤ q ^ (k * (d - k)) := Nat.pow_le_pow_right (by omega) hexp
  omega

/-! ## 3. Exact cardinality `Nat.card (KSubspace K d k) = qBinom (Nat.card K) d k` -/

private theorem finrank_map_of_inj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) (U : Submodule K V) :
    Module.finrank K (U.map f) = Module.finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

/-- Exact cardinality of the Grassmannian `KSubspace K d k` over a finite field `K`. -/
theorem card_kSubspace_eq_qBinom (K : Type*) [Field K] [Finite K] :
    ∀ (d k : ℕ), Nat.card (KSubspace K d k) = qBinom (Nat.card K) d k
  | d, 0 => by
    have huniq : Unique (KSubspace K d 0) :=
      { default := ⟨⊥, finrank_bot K (Fin d → K)⟩
        uniq := fun W => Subtype.ext (Submodule.finrank_eq_zero.1 W.2) }
    rw [Nat.card_unique, qBinom]
  | 0, k + 1 => by
    have : IsEmpty (KSubspace K 0 (k + 1)) := ⟨fun W => by
      have hle : Module.finrank K W.1 ≤ Module.finrank K (Fin 0 → K) := Submodule.finrank_le W.1
      rw [W.2, Module.finrank_fin_fun] at hle
      omega⟩
    simp [qBinom]
  | d + 1, k + 1 => by
    classical
    let _ : Fintype K := Fintype.ofFinite K
    let q := Nat.card K
    have hq_eq : Fintype.card K = q := Fintype.card_eq_nat_card
    let emb : (Fin d → K) →ₗ[K] (Fin (d + 1) → K) :=
      { toFun := fun v => Fin.snoc v 0
        map_add' := fun u v => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
        map_smul' := fun r v => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc] }
    have hemb_inj : Function.Injective emb := fun u v h => by
      ext i
      have hi := congrFun h i.castSucc
      simpa [emb, Fin.snoc] using hi
    let H : Submodule K (Fin (d + 1) → K) := LinearMap.range emb
    have hH_mem : ∀ v : Fin (d + 1) → K, v ∈ H ↔ v (Fin.last d) = 0 := fun v => by
      constructor
      · rintro ⟨u, rfl⟩; simp [emb, Fin.snoc]
      · intro hv
        refine ⟨fun i => v i.castSucc, ?_⟩
        ext i; refine Fin.lastCases ?_ ?_ i
        · simpa [emb, Fin.snoc] using hv.symm
        · intro j; simp [emb, Fin.snoc]
    let S₁ := { W : KSubspace K (d + 1) (k + 1) // W.1 ≤ H }
    let S₂ := { W : KSubspace K (d + 1) (k + 1) // ¬ (W.1 ≤ H) }
    have hsplit : Nat.card (KSubspace K (d + 1) (k + 1)) = Nat.card S₁ + Nat.card S₂ := by
      have he : KSubspace K (d + 1) (k + 1) ≃ S₁ ⊕ S₂ :=
        { toFun := fun W => if h : W.1 ≤ H then Sum.inl ⟨W, h⟩ else Sum.inr ⟨W, h⟩
          invFun := fun s => Sum.elim Subtype.val Subtype.val s
          left_inv := fun W => by dsimp only; split_ifs <;> rfl
          right_inv := fun s => by rcases s with ⟨W, h⟩ | ⟨W, h⟩ <;> simp [h] }
      rw [Nat.card_congr he, Nat.card_sum]
    have hcard1 : Nat.card S₁ = qBinom q d (k + 1) := by
      let e1 : KSubspace K d (k + 1) ≃ S₁ :=
        { toFun := fun U =>
            ⟨⟨U.1.map emb, by rw [finrank_map_of_inj hemb_inj, U.2]⟩,
             by rintro _ ⟨u, -, rfl⟩; exact ⟨u, rfl⟩⟩
          invFun := fun W =>
            ⟨W.1.1.comap emb, by
              have hmap : (W.1.1.comap emb).map emb = W.1.1 := by
                ext x; constructor
                · rintro ⟨u, hu, rfl⟩; exact hu
                · intro hx; obtain ⟨u, rfl⟩ := W.2 hx; exact ⟨u, hx, rfl⟩
              have hfin := finrank_map_of_inj hemb_inj (W.1.1.comap emb)
              rw [hmap, W.1.2] at hfin
              exact hfin.symm⟩
          left_inv := fun U => Subtype.ext (Submodule.comap_map_eq_of_injective hemb_inj U.1)
          right_inv := fun W => by
            apply Subtype.ext; apply Subtype.ext
            ext x; constructor
            · rintro ⟨u, hu, rfl⟩; exact hu
            · intro hx; obtain ⟨u, rfl⟩ := W.2 hx; exact ⟨u, hx, rfl⟩ }
      rw [← Nat.card_congr e1, card_kSubspace_eq_qBinom K d (k + 1)]
    have hcard2 : Nat.card S₂ = q ^ (d - k) * qBinom q d k := by
      have hdim_cap : ∀ W : S₂, Module.finrank K (W.1.1.comap emb) = k := fun W => by
        have hmap : (W.1.1.comap emb).map emb = W.1.1 ⊓ H := by
          ext x; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨hu, ⟨u, rfl⟩⟩
          · rintro ⟨hxW, ⟨u, rfl⟩⟩; exact ⟨u, hxW, rfl⟩
        have hsup : W.1.1 ⊔ H = ⊤ := by
          obtain ⟨w, hwW, hwH⟩ := IsConcreteLE.not_le_iff_exists.1 W.2
          have hwlast : w (Fin.last d) ≠ 0 := fun h0 => hwH ((hH_mem w).2 h0)
          rw [eq_top_iff]
          intro v _
          let c : K := v (Fin.last d) * (w (Fin.last d))⁻¹
          have hdiff : v - c • w ∈ H := by
            rw [hH_mem]; simp [c, mul_assoc, inv_mul_cancel₀ hwlast]
          have hveq : v = c • w + (v - c • w) := by abel
          rw [hveq]
          exact Submodule.add_mem_sup (W.1.1.smul_mem c hwW) hdiff
        have hH_dim : Module.finrank K H = d := by
          have := LinearMap.finrank_range_of_inj hemb_inj
          rwa [Module.finrank_fin_fun] at this
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq W.1.1 H
        rw [hsup, finrank_top, Module.finrank_fin_fun, W.1.2, hH_dim, ← hmap,
          finrank_map_of_inj hemb_inj] at hmod
        omega
      let eLast : Fin (d + 1) → K := Pi.single (Fin.last d) 1
      have heLast : eLast (Fin.last d) = 1 := by simp [eLast]
      have hexW : ∀ W : S₂, ∃ v : Fin d → K, emb v + eLast ∈ W.1.1 := fun W => by
        obtain ⟨w, hwW, hwH⟩ := IsConcreteLE.not_le_iff_exists.1 W.2
        have hwlast : w (Fin.last d) ≠ 0 := fun h0 => hwH ((hH_mem w).2 h0)
        let w' := (w (Fin.last d))⁻¹ • w
        have hw'W : w' ∈ W.1.1 := W.1.1.smul_mem _ hwW
        have hw'last : w' (Fin.last d) = 1 := by simp [w', inv_mul_cancel₀ hwlast]
        have hdiff : w' - eLast ∈ H := by rw [hH_mem]; simp [hw'last, heLast]
        obtain ⟨v, hv⟩ := hdiff
        exact ⟨v, by rwa [hv, sub_add_cancel]⟩
      let toSig : S₂ → Σ U : KSubspace K d k, (Fin d → K) ⧸ U.1 := fun W =>
        ⟨⟨W.1.1.comap emb, hdim_cap W⟩, Submodule.Quotient.mk (Classical.choose (hexW W))⟩
      let ofSig : (Σ U : KSubspace K d k, (Fin d → K) ⧸ U.1) → S₂ := fun ⟨U, qv⟩ =>
        let v : Fin d → K := Quotient.out qv
        let W0 : Submodule K (Fin (d + 1) → K) := U.1.map emb ⊔ Submodule.span K {emb v + eLast}
        have hnotH : ¬ (W0 ≤ H) := fun hle => by
          have hmem : emb v + eLast ∈ H := hle (Submodule.mem_sup_right (Submodule.subset_span rfl))
          rw [hH_mem] at hmem
          have h0 : emb v (Fin.last d) = 0 := (hH_mem (emb v)).1 ⟨v, rfl⟩
          simp [h0, heLast] at hmem
        have hinf : U.1.map emb ⊓ Submodule.span K {emb v + eLast} = ⊥ := by
          rw [eq_bot_iff]
          rintro x ⟨⟨u, -, rfl⟩, hx⟩
          have hx' : emb u ∈ Submodule.span K {emb v + eLast} := hx
          rw [Submodule.mem_span_singleton] at hx'
          obtain ⟨c, hc⟩ := hx'
          have hlast := congrFun hc (Fin.last d)
          have h0 : emb u (Fin.last d) = 0 := (hH_mem (emb u)).1 ⟨u, rfl⟩
          have h1 : emb v (Fin.last d) = 0 := (hH_mem (emb v)).1 ⟨v, rfl⟩
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h0, h1, zero_add, heLast, mul_one] at hlast
          rw [hlast, zero_smul] at hc
          exact (Submodule.mem_bot K).2 hc.symm
        have hne : emb v + eLast ≠ 0 := fun h0 => by
          have hlast := congrFun h0 (Fin.last d)
          have h1 : emb v (Fin.last d) = 0 := (hH_mem (emb v)).1 ⟨v, rfl⟩
          simp [h1, heLast] at hlast
        have hdimW0 : Module.finrank K W0 = k + 1 := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq (U.1.map emb) (Submodule.span K {emb v + eLast})
          rw [hinf, finrank_bot, add_zero, finrank_map_of_inj hemb_inj, U.2,
            finrank_span_singleton hne] at hmod
          exact hmod
        ⟨⟨W0, hdimW0⟩, hnotH⟩
      have hleft : Function.LeftInverse ofSig toSig := fun W => by
        apply Subtype.ext; apply Subtype.ext
        dsimp only [ofSig, toSig]
        set v0 := Classical.choose (hexW W)
        have hv0 : emb v0 + eLast ∈ W.1.1 := Classical.choose_spec (hexW W)
        set v := Quotient.out (Submodule.Quotient.mk (p := W.1.1.comap emb) v0)
        have hv_sub : v - v0 ∈ W.1.1.comap emb := by
          have hq : Submodule.Quotient.mk (p := W.1.1.comap emb) v =
              Submodule.Quotient.mk (p := W.1.1.comap emb) v0 := Quotient.out_eq _
          exact (Submodule.Quotient.eq (W.1.1.comap emb)).1 hq
        have hv_mem : emb v + eLast ∈ W.1.1 := by
          have heq : emb v + eLast = emb (v - v0) + (emb v0 + eLast) := by rw [map_sub]; abel
          rw [heq]
          exact W.1.1.add_mem hv_sub hv0
        let Wlhs : Submodule K (Fin (d + 1) → K) :=
          Submodule.map emb (Submodule.comap emb W.1.1) ⊔ Submodule.span K {emb v + eLast}
        have hle : Wlhs ≤ W.1.1 :=
          sup_le (Submodule.map_comap_le emb W.1.1) ((Submodule.span_singleton_le_iff_mem _ _).2 hv_mem)
        have hdim_eq : Module.finrank K Wlhs = Module.finrank K W.1.1 := by
          have hdim_of := (ofSig (toSig W)).1.2
          rw [W.1.2]
          exact hdim_of
        exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq
      have hright : Function.RightInverse ofSig toSig := fun ⟨U, qv⟩ => by
        have hU_eq : (ofSig ⟨U, qv⟩).1.1.comap emb = U.1 := by
          ext u
          change emb u ∈ U.1.map emb ⊔ Submodule.span K {emb (Quotient.out qv) + eLast} ↔ u ∈ U.1
          constructor
          · intro hx
            rw [Submodule.mem_sup] at hx
            obtain ⟨y, ⟨u', hu', rfl⟩, z, hz, hyz⟩ := hx
            rw [Submodule.mem_span_singleton] at hz
            obtain ⟨c, rfl⟩ := hz
            have hlast := congrFun hyz (Fin.last d)
            have h0 : emb u (Fin.last d) = 0 := (hH_mem (emb u)).1 ⟨u, rfl⟩
            have h1 : emb u' (Fin.last d) = 0 := (hH_mem (emb u')).1 ⟨u', rfl⟩
            have h2 : emb (Quotient.out qv) (Fin.last d) = 0 := (hH_mem _).1 ⟨_, rfl⟩
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, h1, h2, zero_add,
              heLast, mul_one] at hlast
            rw [hlast, zero_smul, add_zero] at hyz
            rwa [← hemb_inj hyz]
          · intro hu
            exact Submodule.mem_sup_left ⟨u, hu, rfl⟩
        refine Sigma.ext (Subtype.ext hU_eq) ?_
        have hcast : ∀ (U₁ U₂ : KSubspace K d k) (hU : U₁ = U₂)
            (v₁ : Fin d → K) (q₂ : (Fin d → K) ⧸ U₂.1),
            v₁ - Quotient.out q₂ ∈ U₂.1 →
            HEq (Submodule.Quotient.mk (p := U₁.1) v₁) q₂ := by
          rintro U₁ _ rfl v₁ q₂ hsub
          refine heq_of_eq ?_
          rw [← Quotient.out_eq q₂]
          exact (Submodule.Quotient.eq U₁.1).2 hsub
        refine hcast _ U (Subtype.ext hU_eq) _ qv ?_
        have hv1 : emb (Classical.choose (hexW (ofSig ⟨U, qv⟩))) + eLast ∈ (ofSig ⟨U, qv⟩).1.1 :=
          Classical.choose_spec (hexW (ofSig ⟨U, qv⟩))
        have hv2 : emb (Quotient.out qv) + eLast ∈ (ofSig ⟨U, qv⟩).1.1 :=
          Submodule.mem_sup_right (Submodule.subset_span rfl)
        have hdiff : Classical.choose (hexW (ofSig ⟨U, qv⟩)) - Quotient.out qv ∈
            (ofSig ⟨U, qv⟩).1.1.comap emb := by
          change emb (Classical.choose (hexW (ofSig ⟨U, qv⟩)) - Quotient.out qv) ∈ (ofSig ⟨U, qv⟩).1.1
          have : emb (Classical.choose (hexW (ofSig ⟨U, qv⟩)) - Quotient.out qv) =
              (emb (Classical.choose (hexW (ofSig ⟨U, qv⟩))) + eLast) - (emb (Quotient.out qv) + eLast) := by
            rw [map_sub]; abel
          rw [this]
          exact (ofSig ⟨U, qv⟩).1.1.sub_mem hv1 hv2
        rwa [hU_eq] at hdiff
      have he2 : S₂ ≃ Σ U : KSubspace K d k, (Fin d → K) ⧸ U.1 :=
        ⟨toSig, ofSig, hleft, hright⟩
      let _ : Fintype (KSubspace K d k) := Fintype.ofFinite _
      let _ : ∀ U : KSubspace K d k, Fintype ((Fin d → K) ⧸ U.1) := fun _ => Fintype.ofFinite _
      rw [Nat.card_congr he2, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hqcard : ∀ U : KSubspace K d k, Fintype.card ((Fin d → K) ⧸ U.1) = q ^ (d - k) := fun U => by
        have hfr := Submodule.finrank_quotient_add_finrank U.1
        rw [Module.finrank_fin_fun, U.2] at hfr
        have hqfr : Module.finrank K ((Fin d → K) ⧸ U.1) = d - k := by omega
        rw [Module.card_eq_pow_finrank (K := K), hq_eq, hqfr]
      simp_rw [hqcard, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
        Fintype.card_eq_nat_card, card_kSubspace_eq_qBinom K d k]
      rfl
    rw [hsplit, hcard1, hcard2, qBinom]

/-- Exact cardinality of `ℙ K (Fin d → K)` equals `qBinom (Nat.card K) d 1`. -/
theorem card_PG_eq_qBinom_one (K : Type*) [Field K] [Finite K] (d : ℕ) :
    Nat.card (ℙ K (Fin d → K)) = qBinom (Nat.card K) d 1 := by
  classical
  have hex : ∀ W : KSubspace K d 1, ∃ v : Fin d → K, v ∈ W.1 ∧ v ≠ 0 := fun W => by
    by_contra hall
    push Not at hall
    have hbot : W.1 = ⊥ := by
      ext v; simp only [Submodule.mem_bot]
      exact ⟨fun hv => hall v hv, fun hv => hv ▸ Submodule.zero_mem _⟩
    have := W.2; rw [hbot, finrank_bot] at this; omega
  let e : ℙ K (Fin d → K) ≃ KSubspace K d 1 :=
    { toFun := fun p => ⟨Submodule.span K {p.rep}, finrank_span_singleton p.rep_ne_zero⟩
      invFun := fun W => Projectivization.mk K (Classical.choose (hex W)) (Classical.choose_spec (hex W)).2
      left_inv := fun p => by
        have hspec := Classical.choose_spec (hex ⟨Submodule.span K {p.rep}, finrank_span_singleton p.rep_ne_zero⟩)
        have hmem := hspec.1
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hc0 : c ≠ 0 := fun h0 => hspec.2 (by rw [← hc, h0, zero_smul])
        conv_rhs => rw [← Projectivization.mk_rep p]
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 c hc0, hc⟩
      right_inv := fun W => by
        apply Subtype.ext
        dsimp only
        have hspec := Classical.choose_spec (hex W)
        have hrep : (Projectivization.mk K (Classical.choose (hex W)) hspec.2).rep ∈ W.1 := by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1
            (Projectivization.mk_rep (Projectivization.mk K (Classical.choose (hex W)) hspec.2))
          rw [← hc]; exact W.1.smul_mem (c : K) hspec.1
        have hle : Submodule.span K {(Projectivization.mk K (Classical.choose (hex W)) hspec.2).rep} ≤ W.1 :=
          (Submodule.span_singleton_le_iff_mem _ _).2 hrep
        exact Submodule.eq_of_le_of_finrank_eq hle
          (by rw [finrank_span_singleton (Projectivization.rep_ne_zero _), W.2]) }
  rw [Nat.card_congr e, card_kSubspace_eq_qBinom]

/-! ## 4. Order bounds forcing `9 ≤ d` and `2 ≤ k < d / 2` after `FrontEnd.frontEndP` -/

private theorem two_mul_le_pow {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) : 2 * e ≤ p ^ e := by
  induction e, he using Nat.le_induction with
  | base => simp; omega
  | succ e he ih =>
    rw [pow_succ]
    have h2 : 2 ≤ p ^ e := le_trans (by omega) ih
    nlinarith

/-- Fast cardinality bound `|V ≃ₗ[K] V| ≤ (q - 1) * q^(d^2 - 1)` via `Matrix (Fin d) (Fin d) K`. -/
private theorem card_linearEquiv_fin_le (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    {d : ℕ} (hd : 1 ≤ d) :
    Nat.card ((Fin d → K) ≃ₗ[K] (Fin d → K)) ≤ (Fintype.card K - 1) * Fintype.card K ^ (d ^ 2 - 1) := by
  classical
  let q := Fintype.card K
  -- Embed `L : (Fin d → K) ≃ₗ[K] (Fin d → K)` into `{ M : Matrix (Fin d) (Fin d) K | IsUnit M.det }`.
  -- Every such matrix has its last column outside the span of its first `d - 1` columns (dim `d - 1`).
  let S : Finset (Matrix (Fin d) (Fin d) K) :=
    Finset.univ.filter fun M => M.det ≠ 0
  let emb : ((Fin d → K) ≃ₗ[K] (Fin d → K)) → S := fun L =>
    ⟨LinearMap.toMatrix' L.toLinearMap, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have hu : IsUnit (LinearMap.toMatrix' L.toLinearMap).det := by
        rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
        exact (LinearEquiv.det L).isUnit
      exact hu.ne_zero⟩⟩
  have hemb_inj : Function.Injective emb := fun L₁ L₂ h => by
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.toMatrix'.injective (congrArg Subtype.val h)
  have hcard_le : Nat.card ((Fin d → K) ≃ₗ[K] (Fin d → K)) ≤ S.card := by
    have h1 := Nat.card_le_card_of_injective emb hemb_inj
    have hSc : Nat.card S = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact h1.trans_eq hSc
  refine hcard_le.trans ?_
  -- Count `S` by grouping by the first `d - 1` columns `r : Fin (d - 1) → Fin d → K`.
  let colPrefix : Matrix (Fin d) (Fin d) K → (Fin (d - 1) → Fin d → K) := fun M j i =>
    M i ⟨j.1, by omega⟩
  let lastCol : Matrix (Fin d) (Fin d) K → (Fin d → K) := fun M i => M i ⟨d - 1, by omega⟩
  let fib : (Fin (d - 1) → Fin d → K) → Finset (Matrix (Fin d) (Fin d) K) := fun r =>
    S.filter fun M => colPrefix M = r
  have hfib_le : ∀ r, (fib r).card ≤ (q - 1) * q ^ (d - 1) := fun r => by
    by_cases hne : (fib r).Nonempty
    · obtain ⟨M₀, hM₀⟩ := hne
      have hM₀S : M₀.det ≠ 0 := (Finset.mem_filter.1 (Finset.mem_filter.1 hM₀).1).2
      have hM₀r : colPrefix M₀ = r := (Finset.mem_filter.1 hM₀).2
      let W : Submodule K (Fin d → K) := Submodule.span K (Set.range r)
      have hW_dim : Module.finrank K W = d - 1 := by
        have hli_cols : LinearIndependent K (fun j : Fin d => fun i : Fin d => M₀ i j) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hmv : M₀.mulVec c = 0 := by
            ext i
            have hi := congrFun hc i
            simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
          have hmul : (M₀⁻¹ * M₀).mulVec c = 0 := by rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
          have hinv : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ (isUnit_iff_ne_zero.2 hM₀S)
          rw [hinv, Matrix.one_mulVec] at hmul
          exact fun j => congrFun hmul j
        have hli : LinearIndependent K r := by
          have h1 := hli_cols.comp (fun j : Fin (d - 1) => (⟨j.1, by omega⟩ : Fin d))
            (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
          rw [← hM₀r]
          exact h1
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hW_card : (Finset.univ.filter fun v : Fin d → K => v ∈ W).card = q ^ (d - 1) := by
        have h1 : Fintype.card W = q ^ (d - 1) := by
          rw [Module.card_eq_pow_finrank (K := K), hW_dim]
        rw [← h1]
        exact (Fintype.card_of_subtype (Finset.univ.filter fun v : Fin d → K => v ∈ W)
          fun v => by simp).symm
      have hinjOn : Set.InjOn lastCol (fib r : Set (Matrix (Fin d) (Fin d) K)) := fun M₁ h1 M₂ h2 hlc => by
        have hr1 : colPrefix M₁ = r := (Finset.mem_filter.1 h1).2
        have hr2 : colPrefix M₂ = r := (Finset.mem_filter.1 h2).2
        ext i j
        by_cases hj : j.1 < d - 1
        · have := congrFun (congrFun (hr1.trans hr2.symm) ⟨j.1, hj⟩) i
          simpa [colPrefix, show (⟨j.1, by omega⟩ : Fin d) = j from Fin.ext rfl] using this
        · have hj2 := j.2
          have hj' : j = ⟨d - 1, by omega⟩ := Fin.ext (show j.1 = d - 1 by omega)
          rw [hj']; exact congrFun hlc i
      have hnotW : ∀ M ∈ fib r, lastCol M ∉ W := fun M hM hv => by
        have hMS : M.det ≠ 0 := (Finset.mem_filter.1 (Finset.mem_filter.1 hM).1).2
        have hMr : colPrefix M = r := (Finset.mem_filter.1 hM).2
        dsimp only [W] at hv
        rw [← hMr] at hv
        -- Express `lastCol M` as a linear combination of `colPrefix M` to contradict `M.det ≠ 0`.
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        obtain ⟨a, ha⟩ := hv
        let c : Fin d → K := fun j => if h : j.1 < d - 1 then a ⟨j.1, h⟩ else -1
        have hmv : M.mulVec c = 0 := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          have hsplit : ∑ j : Fin d, M i j * c j =
              (∑ j : Fin (d - 1), a j * M i ⟨j.1, by omega⟩) - M i ⟨d - 1, by omega⟩ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d - 1, by omega⟩ : Fin d))]
            have hlast : c ⟨d - 1, by omega⟩ = -1 := by
              dsimp only [c]; rw [dite_eq_right (by omega)]
            rw [hlast, mul_neg_one, add_comm, sub_eq_add_neg]
            congr 1
            refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.erase ⟨d - 1, by omega⟩) =>
              (⟨j.1, by
                have hne : j ≠ ⟨d - 1, by omega⟩ := (Finset.mem_erase.1 hj).1
                have hj2 := j.2
                have : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
                omega⟩ : Fin (d - 1))) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (fun x : Fin (d - 1) => x.1) h)
            · intro b _
              refine ⟨⟨b.1, by omega⟩, Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩, Fin.ext rfl⟩
              have hb := b.2
              have hval : b.1 = d - 1 := congrArg Fin.val h
              omega
            · intro j hj
              have hlt : j.1 < d - 1 := by
                have hne : j ≠ ⟨d - 1, by omega⟩ := (Finset.mem_erase.1 hj).1
                have hj2 := j.2
                have : j.1 ≠ d - 1 := fun h => hne (Fin.ext h)
                omega
              simp only [c, dite_eq_left hlt]
              exact mul_comm _ _
          rw [hsplit]
          have hai := congrFun ha i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colPrefix, lastCol] at hai
          rw [hai, sub_self]
        have hmul : (M⁻¹ * M).mulVec c = 0 := by rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
        rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hMS), Matrix.one_mulVec] at hmul
        have hbad := congrFun hmul ⟨d - 1, by omega⟩
        simp only [c, dite_eq_right (by omega : ¬ (d - 1 < d - 1)), Pi.zero_apply, neg_eq_zero] at hbad
        exact one_ne_zero hbad
      let Wfin := Finset.univ.filter fun v : Fin d → K => v ∈ W
      have hsub : (fib r).image lastCol ⊆ Finset.univ \ Wfin := fun v hv => by
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, by simp only [Wfin, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnotW M hM⟩
      have hle1 : (fib r).card ≤ (Finset.univ \ Wfin).card := by
        rw [← Finset.card_image_of_injOn hinjOn]; exact Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, hW_card] at hle1
      change (fib r).card ≤ q ^ d - q ^ (d - 1) at hle1
      have hmul : q ^ d - q ^ (d - 1) = (q - 1) * q ^ (d - 1) := by
        rw [Nat.sub_mul, one_mul, ← pow_succ', show d - 1 + 1 = d by omega]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have hS_eq : S.card = ∑ r : Fin (d - 1) → Fin d → K, (fib r).card := by
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne => by
      change Disjoint (fib r₁) (fib r₂)
      rw [Finset.disjoint_left]; intro M h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))]
    congr 1; ext M; simp [fib]
  rw [hS_eq]
  calc ∑ r : Fin (d - 1) → Fin d → K, (fib r).card
      ≤ ∑ _r : Fin (d - 1) → Fin d → K, (q - 1) * q ^ (d - 1) := Finset.sum_le_sum fun r _ => hfib_le r
    _ = Fintype.card (Fin (d - 1) → Fin d → K) * ((q - 1) * q ^ (d - 1)) := by simp
    _ = (q - 1) * q ^ (d ^ 2 - 1) := by
        simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
        rw [show q ^ (d * (d - 1)) * ((q - 1) * q ^ (d - 1)) =
          (q - 1) * (q ^ (d * (d - 1)) * q ^ (d - 1)) by ring, ← pow_add]
        congr 2
        rcases d with _ | d'
        · omega
        · simp only [Nat.succ_sub_one]; rw [sq]; ring_nf; omega

/-- Order bound `|PΓL_d(q)| ≤ e * q^(d^2 - 1)` for `K = GaloisField p e`. -/
theorem card_PGammaL_le {p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 1 ≤ d) :
    Nat.card (PGammaL (GaloisField p e) (Fin d → GaloisField p e)) ≤
      e * (p ^ e) ^ (d ^ 2 - 1) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := nontrivial_fin_fun (by omega)
  have hq : Fintype.card K = p ^ e := Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have _ : Finite (K ≃+* K) := Finite.of_injective (fun σ : K ≃+* K => (σ : K → K)) DFunLike.coe_injective
  have _ : Finite (V ≃ₗ[K] V) := Finite.of_injective (fun L : V ≃ₗ[K] V => (L : V → V)) DFunLike.coe_injective
  let φ : (K ≃+* K) × (V ≃ₗ[K] V) → GammaL K V := fun pair =>
    let σ := pair.1
    let L := pair.2
    let f : Perm V :=
      { toFun := fun v i => σ (L v i)
        invFun := fun v => L.symm (fun i => σ.symm (v i))
        left_inv := fun v => by
          change L.symm (fun i => σ.symm (σ (L v i))) = v
          have h1 : (fun i => σ.symm (σ (L v i))) = L v := funext fun i => σ.symm_apply_apply _
          rw [h1, L.symm_apply_apply]
        right_inv := fun v => funext fun i => by
          change σ (L (L.symm fun j => σ.symm (v j)) i) = v i
          rw [L.apply_symm_apply, σ.apply_symm_apply] }
    ⟨f, ⟨σ, fun x y => funext fun i => by
        change σ (L (x + y) i) = σ (L x i) + σ (L y i)
        rw [map_add, Pi.add_apply, map_add],
      fun r x => funext fun i => by
        change σ (L (r • x) i) = σ r * σ (L x i)
        rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]⟩⟩
  have hφ_surj : Function.Surjective φ := fun g => by
    let σ := gammaLAut g
    let L : V ≃ₗ[K] V :=
      { toFun := fun v i => σ.symm (g.1 v i)
        invFun := fun v => g.1.symm (fun i => σ (v i))
        left_inv := fun v => by
          change g.1.symm (fun i => σ (σ.symm (g.1 v i))) = v
          have h1 : (fun i => σ (σ.symm (g.1 v i))) = g.1 v := funext fun i => σ.apply_symm_apply _
          rw [h1, g.1.symm_apply_apply]
        right_inv := fun v => funext fun i => by
          change σ.symm (g.1 (g.1.symm (fun j => σ (v j))) i) = v i
          rw [g.1.apply_symm_apply, σ.symm_apply_apply]
        map_add' := fun x y => funext fun i => by
          change σ.symm (g.1 (x + y) i) = σ.symm (g.1 x i) + σ.symm (g.1 y i)
          rw [(gammaLAut_spec g).1 x y, Pi.add_apply, map_add]
        map_smul' := fun r x => funext fun i => by
          change σ.symm (g.1 (r • x) i) = r * σ.symm (g.1 x i)
          rw [(gammaLAut_spec g).2 r x, Pi.smul_apply, smul_eq_mul, map_mul, σ.symm_apply_apply] }
    refine ⟨(σ, L), Subtype.ext (Equiv.ext fun v => funext fun i => ?_)⟩
    change σ (σ.symm (g.1 v i)) = g.1 v i
    exact σ.apply_symm_apply (g.1 v i)
  have hGL_le : Nat.card (V ≃ₗ[K] V) ≤ (p ^ e - 1) * (p ^ e) ^ (d ^ 2 - 1) := by
    have := card_linearEquiv_fin_le K hd
    rwa [hq] at this
  have hAut_le : Nat.card (K ≃+* K) ≤ e := by
    let eAlg : (K ≃+* K) ≃ (K ≃ₐ[ZMod p] K) :=
      { toFun := fun σ =>
          { σ with
            commutes' := fun r => by
              have hr : (algebraMap (ZMod p) K) r = (r.val : K) := by
                have h1 : ((r.val : ℕ) : ZMod p) = r := ZMod.natCast_zmod_val r
                conv_lhs => rw [← h1]
                exact map_natCast (algebraMap (ZMod p) K) r.val
              change σ (algebraMap (ZMod p) K r) = algebraMap (ZMod p) K r
              rw [hr, map_natCast] }
        invFun := fun σ => σ.toRingEquiv
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eAlg]
    have hfr : Module.finrank (ZMod p) K = e := by
      have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
      rw [ZMod.card p, hq] at hcard
      exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard.symm
    have hcard_gal : Nat.card (K ≃ₐ[ZMod p] K) = Module.finrank (ZMod p) K :=
      IsGalois.card_aut_eq_finrank (ZMod p) K
    rw [hcard_gal, hfr]
  have hker_ge : p ^ e - 1 ≤ Nat.card (projHom K V).ker := by
    let sc : Kˣ → (projHom K V).ker := fun c =>
      let f : Perm V :=
        { toFun := fun v => (c : K) • v
          invFun := fun v => (c⁻¹ : Kˣ) • v
          left_inv := fun v => by simp [Units.smul_def]
          right_inv := fun v => by simp [Units.smul_def] }
      let g : GammaL K V := ⟨f, ⟨RingEquiv.refl K, fun x y => smul_add (c : K) x y,
        fun r x => by change (c : K) • (r • x) = r • ((c : K) • x); rw [smul_comm]⟩⟩
      ⟨g, by
        rw [MonoidHom.mem_ker]
        ext pt
        rw [← Projectivization.mk_rep pt]
        change GaloisGroups.E2E.projPerm g (Projectivization.mk K pt.rep pt.rep_ne_zero) =
          Projectivization.mk K pt.rep pt.rep_ne_zero
        rw [GaloisGroups.E2E.projPerm_mk g pt.rep pt.rep_ne_zero
            (by change (c : K) • pt.rep ≠ 0; simp [c.ne_zero, pt.rep_ne_zero]),
          Projectivization.mk_eq_mk_iff]
        exact ⟨c, rfl⟩⟩
    have hsc_inj : Function.Injective sc := fun c₁ c₂ h => by
      have hv := congrArg (fun x : (projHom K V).ker => x.1.1 (Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩) h
      have hv' : ((c₁ : K) • (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K)) ⟨0, by omega⟩ =
          ((c₂ : K) • (Pi.single ⟨0, by omega⟩ (1 : K) : Fin d → K)) ⟨0, by omega⟩ := hv
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hv'
      exact Units.ext hv'
    have hle := Nat.card_le_card_of_injective sc hsc_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hq] at hle
    exact hle
  have hGamma_le : Nat.card (GammaL K V) ≤ e * ((p ^ e - 1) * (p ^ e) ^ (d ^ 2 - 1)) := by
    have h1 := Nat.card_le_card_of_surjective φ hφ_surj
    rw [Nat.card_prod] at h1
    exact h1.trans (Nat.mul_le_mul hAut_le hGL_le)
  have hPG_mul : Nat.card (PGammaL K V) * Nat.card (projHom K V).ker = Nat.card (GammaL K V) := by
    rw [PGammaL_eq_range]
    have hq_eq : Nat.card ((GammaL K V) ⧸ (projHom K V).ker) = Nat.card (projHom K V).range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (projHom K V)).toEquiv
    rw [← hq_eq, ← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have hmul_le : Nat.card (PGammaL K V) * (p ^ e - 1) ≤ (e * (p ^ e) ^ (d ^ 2 - 1)) * (p ^ e - 1) := by
    calc Nat.card (PGammaL K V) * (p ^ e - 1)
        ≤ Nat.card (PGammaL K V) * Nat.card (projHom K V).ker := Nat.mul_le_mul_left _ hker_ge
      _ = Nat.card (GammaL K V) := hPG_mul
      _ ≤ e * ((p ^ e - 1) * (p ^ e) ^ (d ^ 2 - 1)) := hGamma_le
      _ = (e * (p ^ e) ^ (d ^ 2 - 1)) * (p ^ e - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul_le (by omega)

/-- Order bound `|AutKSubspace K d k| ≤ 2 * e * q^(d^2 - 1)` when `d = 2k`, and `≤ e * q^(d^2 - 1)`
when `d ≠ 2k`. -/
theorem card_AutKSubspace_le {p e d k : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd : 1 ≤ d) :
    Nat.card (AutKSubspace (GaloisField p e) d k) ≤
      (if 2 * k = d then 2 else 1) * (e * (p ^ e) ^ (d ^ 2 - 1)) := by
  classical
  let K := GaloisField p e
  have hrange : Nat.card (kSubActHom K d k).range ≤ e * (p ^ e) ^ (d ^ 2 - 1) :=
    (Nat.card_le_card_of_surjective (kSubActHom K d k).rangeRestrict
      (kSubActHom K d k).rangeRestrict_surjective).trans (card_PGammaL_le he hd)
  unfold AutKSubspace
  split_ifs with hdk
  · let R := (kSubActHom K d k).range
    let γ := kSubDualInv K hdk
    let S : Subgroup (Perm (KSubspace K d k)) :=
      { carrier := { x | x ∈ R ∨ ∃ r ∈ R, x = r * γ }
        mul_mem' := by
          rintro x y (hx | ⟨r₁, hr₁, rfl⟩) (hy | ⟨r₂, hr₂, rfl⟩)
          · exact Or.inl (R.mul_mem hx hy)
          · exact Or.inr ⟨x * r₂, R.mul_mem hx hr₂, by group⟩
          · obtain ⟨π, hπ⟩ := hy
            have hconj := kSubDualInv_conj_mem_range (by omega) hdk π
            rw [hπ] at hconj
            have hinv : γ⁻¹ = γ := by rw [inv_eq_iff_mul_eq_one]; exact kSubDualInv_sq hdk
            rw [hinv] at hconj
            exact Or.inr ⟨r₁ * (γ * y * γ), R.mul_mem hr₁ hconj, by
              calc r₁ * γ * y = r₁ * (γ * y * (γ * γ)) := by rw [kSubDualInv_sq hdk, mul_one, mul_assoc]
                _ = r₁ * (γ * y * γ) * γ := by group⟩
          · obtain ⟨π, hπ⟩ := hr₂
            have hconj := kSubDualInv_conj_mem_range (by omega) hdk π
            rw [hπ] at hconj
            have hinv : γ⁻¹ = γ := by rw [inv_eq_iff_mul_eq_one]; exact kSubDualInv_sq hdk
            rw [hinv] at hconj
            exact Or.inl (by
              have : r₁ * γ * (r₂ * γ) = r₁ * (γ * r₂ * γ) := by group
              rw [this]; exact R.mul_mem hr₁ hconj)
        one_mem' := Or.inl R.one_mem
        inv_mem' := by
          rintro x (hx | ⟨r, hr, rfl⟩)
          · exact Or.inl (R.inv_mem hx)
          · obtain ⟨π, hπ⟩ := R.inv_mem hr
            have hconj := kSubDualInv_conj_mem_range (by omega) hdk π
            rw [hπ] at hconj
            have hinv : γ⁻¹ = γ := by rw [inv_eq_iff_mul_eq_one]; exact kSubDualInv_sq hdk
            rw [hinv] at hconj
            exact Or.inr ⟨γ * r⁻¹ * γ, hconj, by
              calc (r * γ)⁻¹ = γ⁻¹ * r⁻¹ := mul_inv_rev r γ
                _ = γ * r⁻¹ := by rw [hinv]
                _ = γ * r⁻¹ * (γ * γ) := by rw [kSubDualInv_sq hdk, mul_one]
                _ = γ * r⁻¹ * γ * γ := by group⟩ }
    have hleS : R ⊔ Subgroup.closure {γ} ≤ S :=
      sup_le (fun x hx => Or.inl hx) ((Subgroup.closure_le S).2 fun x hx => by
        rw [Set.mem_singleton_iff.1 hx]; exact Or.inr ⟨1, R.one_mem, by simp⟩)
    let f : Bool × R → S := fun p =>
      if p.1 then ⟨p.2.1 * γ, Or.inr ⟨p.2.1, p.2.2, rfl⟩⟩ else ⟨p.2.1, Or.inl p.2.2⟩
    have hf_surj : Function.Surjective f := fun ⟨x, hx⟩ => by
      rcases hx with hr | ⟨r, hr, rfl⟩
      · exact ⟨(false, ⟨x, hr⟩), rfl⟩
      · exact ⟨(true, ⟨r, hr⟩), rfl⟩
    have hcardS : Nat.card S ≤ 2 * Nat.card R := by
      have h1 := Nat.card_le_card_of_surjective f hf_surj
      rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h1
    exact (Subgroup.card_le_of_le hleS).trans (hcardS.trans (Nat.mul_le_mul_left 2 hrange))
  · simpa using hrange

/-- **Proposition 18.1 + small-dimension cutoff**: whenever `2 * k = d` or `d ≤ 8` (with `2 ≤ k`,
`2 * k ≤ d`), `|AutKSubspace (GaloisField p e) d k| ≤ |KSubspace (GaloisField p e) d k| ^ 8`. -/
theorem card_AutKSubspace_le_pow_eight_of_eq_or_le8 {p e d k : ℕ} [Fact p.Prime]
    (he : 1 ≤ e) (hk : 2 ≤ k) (hdk : 2 * k ≤ d) (hsmall : 2 * k = d ∨ d ≤ 8) :
    Nat.card (AutKSubspace (GaloisField p e) d k) ≤
      Nat.card (KSubspace (GaloisField p e) d k) ^ 8 := by
  classical
  let K := GaloisField p e
  have hq : Nat.card K = p ^ e := GaloisField.card p e (by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have h2e : 2 * e ≤ p ^ e := two_mul_le_pow hp2 he
  have hAut := card_AutKSubspace_le (p := p) (e := e) (d := d) (k := k) he (by omega)
  have hA_pow : Nat.card (AutKSubspace K d k) ≤ (p ^ e) ^ (d ^ 2) := by
    have h2e_le : (if 2 * k = d then 2 else 1) * e ≤ p ^ e := by split_ifs <;> omega
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    calc Nat.card (AutKSubspace K d k)
        ≤ ((if 2 * k = d then 2 else 1) * e) * (p ^ e) ^ (d ^ 2 - 1) := by
          simpa [mul_assoc] using hAut
      _ ≤ (p ^ e) * (p ^ e) ^ (d ^ 2 - 1) := Nat.mul_le_mul_right _ h2e_le
      _ = (p ^ e) ^ (d ^ 2) := by rw [← pow_succ', show d ^ 2 - 1 + 1 = d ^ 2 by omega]
  have hcardK : Nat.card (KSubspace K d k) = qBinom (p ^ e) d k := by
    rw [card_kSubspace_eq_qBinom, hq]
  have hn_gt : (p ^ e) ^ (k * (d - k)) ≤ Nat.card (KSubspace K d k) := by
    rw [hcardK]
    exact (pow_lt_qBinom hq2 (by omega) (by omega)).le
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ d)
  have hsub : d - k = r := by omega
  have hexp : d ^ 2 ≤ 8 * (k * (d - k)) := by
    rw [hsub]
    rcases hsmall with hEq | hd8
    · have : r = k := by omega
      subst hEq; rw [this]; nlinarith
    · have hkr : k ≤ r := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ d)
      have hm6 : m ≤ 6 := by omega
      have h1' : 2 * m ≤ k * r := by nlinarith
      rw [hm]; nlinarith
  calc Nat.card (AutKSubspace K d k)
      ≤ (p ^ e) ^ (d ^ 2) := hA_pow
    _ ≤ (p ^ e) ^ (8 * (k * (d - k))) := Nat.pow_le_pow_right (by omega) hexp
    _ = ((p ^ e) ^ (k * (d - k))) ^ 8 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ Nat.card (KSubspace K d k) ^ 8 := Nat.pow_le_pow_left hn_gt 8

/-- Whenever `IsF2LKSpace f ℓ` holds with `f.natDegree ^ 8 < |GalLab f ℓ|`, the parameters satisfy
`9 ≤ d` and `2 ≤ k < d / 2` (and `G'` lies inside `(kSubActHom K d k).range`). -/
theorem f2l_params_ge9_of_card_gt_pow8 {f : ℤ[X]} {ℓ : Labelling f}
    (hF2L : IsF2LKSpace f ℓ) (hbig : f.natDegree ^ 8 < Nat.card (GalLab f ℓ)) :
    ∃ (p e d k : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
      1 ≤ e ∧ 9 ≤ d ∧ 2 ≤ k ∧ 2 * k < d ∧
      ∃ φ : Fin f.natDegree ≃ KSubspace (GaloisField p e) d k,
        let G' := (GalLab f ℓ).map (permCongrHom φ).toMonoidHom
        PSLKSubspace (GaloisField p e) d k ≤ G' ∧
          G' ≤ (kSubActHom (GaloisField p e) d k).range := by
  classical
  obtain ⟨p, e, d, k, hp, he, hk, hdk, φ, hS, hA⟩ := hF2L
  have _ : Fact p.Prime := ⟨hp⟩
  have hdeg : f.natDegree = Nat.card (KSubspace (GaloisField p e) d k) := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_congr φ
  have hcardG : Nat.card (GalLab f ℓ) ≤ Nat.card (AutKSubspace (GaloisField p e) d k) := by
    have hmap : Nat.card (GalLab f ℓ) =
        Nat.card ((GalLab f ℓ).map (permCongrHom φ).toMonoidHom) :=
      Nat.card_congr (Subgroup.equivMapOfInjective (GalLab f ℓ)
        (permCongrHom φ).toMonoidHom (permCongrHom φ).injective).toEquiv
    rw [hmap]
    exact Subgroup.card_le_of_le hA
  have hnot_small : ¬ (2 * k = d ∨ d ≤ 8) := fun hs => by
    have hle := hcardG.trans (card_AutKSubspace_le_pow_eight_of_eq_or_le8 (p := p) he hk hdk hs)
    rw [← hdeg] at hle
    omega
  have hd9 : 9 ≤ d := by omega
  have hlt : 2 * k < d := by omega
  have hA' : (GalLab f ℓ).map (permCongrHom φ).toMonoidHom ≤
      (kSubActHom (GaloisField p e) d k).range := by
    have hne : ¬ (2 * k = d) := by omega
    simpa [AutKSubspace, hne] using hA
  exact ⟨p, e, d, k, hp, he, hd9, hk, hlt, φ, hS, hA'⟩

end F2LGrassGeom

end GaloisGroups.E2E.Primitive
