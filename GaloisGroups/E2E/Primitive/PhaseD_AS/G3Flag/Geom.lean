import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCertPart4
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers

/-!
# Family `G3` Projective Flag & Antiflag Geometry (`GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom`)

Pure mathematical geometry and group theory for Family `G3`:
`PSL_d(q) ≤ G ≤ PΓL_d(q).⟨γ⟩` (`G ≰ PΓL_d(q)`, `d ≥ 3`, `1 ≤ k < d / 2`) acting on
`(k, d - k)` flags (`U ≤ W`) or antiflags (`U ⊓ W = ⊥`) of `PG(d - 1, q)`.

Provides:
1. Standard nondegenerate dot product `dotBilin`, orthogonal complement `dotPerp`,
   `FlagGeom K d k isAnti`, and canonical duality involution `flagDual`.
2. Semilinear flag action `flagGammaLHom`, contragredient involution `dualGammaL`,
   `diag0Lin`, `diagGammaL`, and the subgroup chain
   `FlagPSL ≤ FlagPGL ≤ FlagPGammaL ≤ FlagPGammaLGamma` with normality and index bound `≤ 2 d e`.
3. Grassmannian cardinality `card_grassmann_eq_qBinom`, `card_flagGeom_eq`,
   `3 * [d]_q ≤ |FlagGeom|`, `q^(2d - 3) ≤ |FlagGeom|`, and the small-dimension bound
   `3 ≤ d ≤ 8 → |FlagPGammaLGamma| ≤ |FlagGeom|^8`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization Matrix

/-! ## 1. Standard Dot-Product Duality & `FlagGeom` -/

section DotDuality

variable {K : Type*} [Field K] {d : ℕ}

/-- Standard symmetric dot-product bilinear form `∑ i, u i * v i` on `Fin d → K`. -/
def dotBilin (K : Type*) [Field K] (d : ℕ) : LinearMap.BilinForm K (Fin d → K) :=
  LinearMap.mk₂ K
    (fun u v => ∑ i : Fin d, u i * v i)
    (fun _ _ _ => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _)
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)
    (fun _ _ _ => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _)
    (fun _ _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

@[simp] theorem dotBilin_apply (u v : Fin d → K) :
    dotBilin K d u v = ∑ i : Fin d, u i * v i := rfl

theorem dotBilin_symm (u v : Fin d → K) : dotBilin K d u v = dotBilin K d v u := by
  simp only [dotBilin_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem dotBilin_nondegenerate (K : Type*) [Field K] (d : ℕ) :
    (dotBilin K d).Nondegenerate := by
  have hleft : ∀ u : Fin d → K, (∀ v, dotBilin K d u v = 0) → u = 0 := fun u hu => by
    ext i
    have hi := hu (Pi.single i (1 : K))
    simp only [dotBilin_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact ⟨hleft, fun v hv => hleft v fun u => by rw [dotBilin_symm]; exact hv u⟩

/-- Orthogonal complement of a subspace `W ≤ (Fin d → K)` with respect to `dotBilin`. -/
def dotPerp (W : Submodule K (Fin d → K)) : Submodule K (Fin d → K) where
  carrier := { v | ∀ w ∈ W, dotBilin K d v w = 0 }
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {v₁ v₂} h₁ h₂ w hw => by
    rw [map_add, LinearMap.add_apply, h₁ w hw, h₂ w hw, add_zero]
  smul_mem' := fun c {v} hv w hw => by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hv w hw, mul_zero]

@[simp] theorem mem_dotPerp {W : Submodule K (Fin d → K)} {v : Fin d → K} :
    v ∈ dotPerp W ↔ ∀ w ∈ W, dotBilin K d v w = 0 := Iff.rfl

theorem dotPerp_antitone {U W : Submodule K (Fin d → K)} (h : U ≤ W) :
    dotPerp W ≤ dotPerp U :=
  fun _ hv u hu => hv u (h hu)

theorem le_dotPerp_dotPerp (W : Submodule K (Fin d → K)) : W ≤ dotPerp (dotPerp W) :=
  fun w hw v hv => by rw [dotBilin_symm]; exact hv w hw

private def dotRestrict (W : Submodule K (Fin d → K)) :
    (Fin d → K) →ₗ[K] Module.Dual K W where
  toFun v := (dotBilin K d v).comp W.subtype
  map_add' _ _ := by ext ⟨_, _⟩; simp
  map_smul' _ _ := by ext ⟨_, _⟩; simp

private theorem ker_dotRestrict (W : Submodule K (Fin d → K)) :
    LinearMap.ker (dotRestrict W) = dotPerp W := by
  ext v
  simp only [LinearMap.mem_ker, mem_dotPerp, LinearMap.ext_iff, dotRestrict, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply, Subtype.forall]

private theorem dotRestrict_surjective (W : Submodule K (Fin d → K)) :
    Function.Surjective (dotRestrict W) := fun φ => by
  obtain ⟨ψ, hψ⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  let φ' : Module.Dual K (Fin d → K) := φ.comp ψ
  refine ⟨fun i => φ' (Pi.single i (1 : K)), LinearMap.ext fun ⟨w, hw⟩ => ?_⟩
  have hw_eq : w = ∑ i : Fin d, w i • Pi.single i (1 : K) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : dotRestrict W (fun i => φ' (Pi.single i (1 : K))) ⟨w, hw⟩ = φ' w := by
    change dotBilin K d (fun i => φ' (Pi.single i (1 : K))) w = φ' w
    conv_rhs => rw [hw_eq]
    rw [map_sum]
    simp only [dotBilin_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : ψ w = ⟨w, hw⟩ := by simpa using LinearMap.congr_fun hψ ⟨w, hw⟩
  rw [h1]
  simp [φ', h2]

theorem finrank_dotPerp (W : Submodule K (Fin d → K)) :
    Module.finrank K (dotPerp W) = d - Module.finrank K W := by
  have hker := LinearMap.finrank_range_add_finrank_ker (dotRestrict W)
  rw [LinearMap.range_eq_top.2 (dotRestrict_surjective W), finrank_top,
    Subspace.dual_finrank_eq, ker_dotRestrict, Module.finrank_fin_fun] at hker
  omega

theorem dotPerp_dotPerp (W : Submodule K (Fin d → K)) : dotPerp (dotPerp W) = W :=
  (Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp W) (by
    rw [finrank_dotPerp, finrank_dotPerp]
    have hle : Module.finrank K W ≤ d := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
    omega)).symm

theorem dotPerp_sup (U W : Submodule K (Fin d → K)) :
    dotPerp (U ⊔ W) = dotPerp U ⊓ dotPerp W := by
  ext v
  simp only [mem_dotPerp, Submodule.mem_inf, Submodule.mem_sup]
  constructor
  · intro hv
    exact ⟨fun u hu => hv u ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩,
      fun w hw => hv w ⟨0, Submodule.zero_mem _, w, hw, zero_add w⟩⟩
  · rintro ⟨hu, hw⟩ _ ⟨u, hu', w, hw', rfl⟩
    rw [map_add, hu u hu', hw w hw', add_zero]

theorem dotPerp_inf (U W : Submodule K (Fin d → K)) :
    dotPerp (U ⊓ W) = dotPerp U ⊔ dotPerp W := by
  rw [← dotPerp_dotPerp (dotPerp U ⊔ dotPerp W), dotPerp_sup, dotPerp_dotPerp, dotPerp_dotPerp]

theorem dotPerp_top : dotPerp (⊤ : Submodule K (Fin d → K)) = ⊥ := by
  ext v
  simp only [mem_dotPerp, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨fun h => (dotBilin_nondegenerate K d).1 v h, fun h w => by simp [h]⟩

theorem dotPerp_inf_eq_bot_of_inf_eq_bot {U W : Submodule K (Fin d → K)} {k : ℕ}
    (hk : k ≤ d) (hU : Module.finrank K U = k) (hW : Module.finrank K W = d - k)
    (hinf : U ⊓ W = ⊥) :
    dotPerp W ⊓ dotPerp U = ⊥ := by
  rw [← dotPerp_sup]
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hU, hW, hinf, finrank_bot, add_zero] at hsup_dim
  have htop : W ⊔ U = ⊤ := by
    rw [sup_comm]
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  rw [htop, dotPerp_top]

/-- Point-hyperplane incidence via `dotBilin`: `P ≤ dotPerp Q`. -/
def dotInc (P Q : ℙ K (Fin d → K)) : Prop :=
  dotBilin K d P.rep Q.rep = 0

theorem dotInc_mk_iff {u v : Fin d → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    dotInc (Projectivization.mk K u hu) (Projectivization.mk K v hv) ↔
      dotBilin K d u v = 0 := by
  unfold dotInc
  have hsc : ∀ (w : Fin d → K) (hw : w ≠ 0),
      ∃ c : Kˣ, (c : K) • w = (Projectivization.mk K w hw).rep := fun w hw =>
    (Projectivization.mk_eq_mk_iff K _ w _ hw).1 (Projectivization.mk_rep _)
  obtain ⟨c₁, hc₁⟩ := hsc u hu
  obtain ⟨c₂, hc₂⟩ := hsc v hv
  rw [← hc₁, ← hc₂, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  simp [c₁.ne_zero, c₂.ne_zero]

/-- The space of `(k, d - k)` flags (`isAnti = false`: `U ≤ W`) or antiflags
(`isAnti = true`: `U ⊓ W = ⊥`) of `Fin d → K`. -/
abbrev FlagGeom (K : Type*) [Field K] (d k : ℕ) (isAnti : Bool) : Type _ :=
  { p : Submodule K (Fin d → K) × Submodule K (Fin d → K) //
    Module.finrank K p.1 = k ∧ Module.finrank K p.2 = d - k ∧
    (if isAnti then p.1 ⊓ p.2 = ⊥ else p.1 ≤ p.2) }

/-- Canonical duality involution `γ : (U, W) ↦ (W^⊥, U^⊥)` on `FlagGeom K d k isAnti`. -/
def flagDual (K : Type*) [Field K] {d k : ℕ} (hk : k ≤ d) (isAnti : Bool) :
    Perm (FlagGeom K d k isAnti) where
  toFun p :=
    ⟨(dotPerp p.1.2, dotPerp p.1.1),
      by rw [finrank_dotPerp, p.2.2.1]; omega, by rw [finrank_dotPerp, p.2.1],
      by cases isAnti
         · exact dotPerp_antitone p.2.2.2
         · exact dotPerp_inf_eq_bot_of_inf_eq_bot hk p.2.1 p.2.2.1 p.2.2.2⟩
  invFun p :=
    ⟨(dotPerp p.1.2, dotPerp p.1.1),
      by rw [finrank_dotPerp, p.2.2.1]; omega, by rw [finrank_dotPerp, p.2.1],
      by cases isAnti
         · exact dotPerp_antitone p.2.2.2
         · exact dotPerp_inf_eq_bot_of_inf_eq_bot hk p.2.1 p.2.2.1 p.2.2.2⟩
  left_inv p := Subtype.ext (Prod.ext (dotPerp_dotPerp _) (dotPerp_dotPerp _))
  right_inv p := Subtype.ext (Prod.ext (dotPerp_dotPerp _) (dotPerp_dotPerp _))

theorem flagDual_mul_self (K : Type*) [Field K] {d k : ℕ} (hk : k ≤ d) (isAnti : Bool) :
    flagDual K hk isAnti * flagDual K hk isAnti = 1 :=
  Equiv.ext fun p => Subtype.ext (Prod.ext (dotPerp_dotPerp p.1.1) (dotPerp_dotPerp p.1.2))

theorem flagDual_inv (K : Type*) [Field K] {d k : ℕ} (hk : k ≤ d) (isAnti : Bool) :
    (flagDual K hk isAnti)⁻¹ = flagDual K hk isAnti :=
  inv_eq_of_mul_eq_one_right (flagDual_mul_self K hk isAnti)

end DotDuality

/-! ## 2. Semilinear Action, Contragredient `dualGammaL`, and `G3` Subgroup Tower -/

section FlagGroups

variable {K : Type*} [Field K] {d : ℕ}

/-- Image of a subspace `U ≤ V` under `g ∈ ΓL(K, V)`. -/
def mapSubmodule {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : GammaL K V) (U : Submodule K V) : Submodule K V :=
  Submodule.map (gammaSemilinear g) U

@[simp] theorem mem_mapSubmodule {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : GammaL K V) (U : Submodule K V) (v : V) :
    v ∈ mapSubmodule g U ↔ ∃ u ∈ U, (g : Perm V) u = v := Iff.rfl

theorem mapSubmodule_one {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (U : Submodule K V) : mapSubmodule (1 : GammaL K V) U = U := by
  ext v; simp [mem_mapSubmodule]

theorem mapSubmodule_mul {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (g₁ g₂ : GammaL K V) (U : Submodule K V) :
    mapSubmodule (g₁ * g₂) U = mapSubmodule g₁ (mapSubmodule g₂ U) := by
  ext v
  simp only [mem_mapSubmodule, Subgroup.coe_mul, Perm.mul_apply]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨(g₂ : Perm V) u, ⟨u, hu, rfl⟩, h⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => ⟨u, hu, h⟩⟩

theorem mapSubmodule_mono {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : GammaL K V) {U W : Submodule K V} (h : U ≤ W) :
    mapSubmodule g U ≤ mapSubmodule g W :=
  fun _ ⟨u, hu, hv⟩ => ⟨u, h hu, hv⟩

theorem mapSubmodule_inf {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : GammaL K V) (U W : Submodule K V) :
    mapSubmodule g (U ⊓ W) = mapSubmodule g U ⊓ mapSubmodule g W := by
  ext v
  simp only [mem_mapSubmodule, Submodule.mem_inf]
  constructor
  · rintro ⟨u, ⟨hu, hw⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, ⟨u, hw, rfl⟩⟩
  · rintro ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
    have heq : u₁ = u₂ := (g : Perm V).injective (h1.trans h2.symm)
    subst heq; exact ⟨u₁, ⟨hu₁, hu₂⟩, h1⟩

theorem mapSubmodule_bot {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : GammaL K V) : mapSubmodule g (⊥ : Submodule K V) = ⊥ := by
  ext v
  simp only [mem_mapSubmodule, Submodule.mem_bot]
  exact ⟨fun ⟨u, hu, hv⟩ => by rw [← hv, hu, GammaL_map_zero K V g.2],
    fun hv => ⟨0, rfl, by rw [hv, GammaL_map_zero K V g.2]⟩⟩

theorem finrank_mapSubmodule {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    [Module.Finite K V] (g : GammaL K V) (U : Submodule K V) :
    Module.finrank K (mapSubmodule g U) = Module.finrank K U := by
  let σ : K ≃+* K := gammaSigma K V g
  let b := Module.finBasis K U
  let v : Fin (Module.finrank K U) → mapSubmodule g U :=
    fun i => ⟨(g : Perm V) (b i).1, ⟨(b i).1, (b i).2, rfl⟩⟩
  have hmapSum : ∀ (s : Finset (Fin (Module.finrank K U))) (f : Fin (Module.finrank K U) → V),
      (g : Perm V) (∑ j ∈ s, f j) = ∑ j ∈ s, (g : Perm V) (f j) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [GammaL_map_zero K V g.2]
    | insert a s ha ih => rw [Finset.sum_insert ha, GammaL_map_add g, ih, Finset.sum_insert ha]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : (g : Perm V) (∑ j, σ.symm (c j) • (b j).1) = 0 := by
      rw [hmapSum]
      have hval := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (g : Perm V) (σ.symm (c j) • (b j).1) = c j • (g : Perm V) (b j).1
      rw [gammaSigma_spec g, σ.apply_symm_apply]
    have hzero : ∑ j, σ.symm (c j) • (b j).1 = 0 :=
      (g : Perm V).injective (hsum.trans (GammaL_map_zero K V g.2).symm)
    have hsc : σ.symm (c i) = 0 :=
      Fintype.linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext (by simpa using hzero)) i
    exact σ.symm.injective (hsc.trans (map_zero σ.symm).symm)
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨w, hw⟩ _
    obtain ⟨u, hu, rfl⟩ := (mem_mapSubmodule g U w).1 hw
    have hu_val : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i).1 := by
      have h := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    have hsum_v : (⟨(g : Perm V) u, hw⟩ : mapSubmodule g U) =
        ∑ i, σ (b.repr ⟨u, hu⟩ i) • v i := by
      apply Subtype.ext
      change (g : Perm V) u = (∑ i, σ (b.repr ⟨u, hu⟩ i) • v i : mapSubmodule g U).1
      conv_lhs => rw [hu_val, hmapSum]
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun i _ => gammaSigma_spec g _ _
    rw [hsum_v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)).trans (Fintype.card_fin _)

/-- Group homomorphism `ΓL_d(K) →* Perm (FlagGeom K d k isAnti)`. -/
def flagGammaLHom (K : Type*) [Field K] (d k : ℕ) [NeZero d] (isAnti : Bool) :
    GammaL K (Fin d → K) →* Perm (FlagGeom K d k isAnti) where
  toFun g :=
    { toFun := fun p => ⟨(mapSubmodule g p.1.1, mapSubmodule g p.1.2),
        by rw [finrank_mapSubmodule, p.2.1], by rw [finrank_mapSubmodule, p.2.2.1],
        by cases isAnti
           · exact mapSubmodule_mono g p.2.2.2
           · simp only [↓reduceIte]; rw [← mapSubmodule_inf, p.2.2.2, mapSubmodule_bot]⟩
      invFun := fun p => ⟨(mapSubmodule g⁻¹ p.1.1, mapSubmodule g⁻¹ p.1.2),
        by rw [finrank_mapSubmodule, p.2.1], by rw [finrank_mapSubmodule, p.2.2.1],
        by cases isAnti
           · exact mapSubmodule_mono g⁻¹ p.2.2.2
           · simp only [↓reduceIte]; rw [← mapSubmodule_inf, p.2.2.2, mapSubmodule_bot]⟩
      left_inv := fun p => Subtype.ext (Prod.ext
        (by dsimp only; rw [← mapSubmodule_mul, inv_mul_cancel, mapSubmodule_one])
        (by dsimp only; rw [← mapSubmodule_mul, inv_mul_cancel, mapSubmodule_one]))
      right_inv := fun p => Subtype.ext (Prod.ext
        (by dsimp only; rw [← mapSubmodule_mul, mul_inv_cancel, mapSubmodule_one])
        (by dsimp only; rw [← mapSubmodule_mul, mul_inv_cancel, mapSubmodule_one])) }
  map_one' := Equiv.ext fun _ => Subtype.ext (Prod.ext (mapSubmodule_one _) (mapSubmodule_one _))
  map_mul' g₁ g₂ := Equiv.ext fun _ => Subtype.ext (Prod.ext
    (mapSubmodule_mul g₁ g₂ _) (mapSubmodule_mul g₁ g₂ _))

/-- Diagonal coordinate scaling `e_i ↦ c · e_i` as a `K`-linear equivalence. -/
def diag0Lin (i : Fin d) (c : Kˣ) : (Fin d → K) ≃ₗ[K] (Fin d → K) where
  toFun v j := if j = i then (c : K) * v j else v j
  invFun v j := if j = i then (c⁻¹ : Kˣ) * v j else v j
  left_inv v := funext fun j => by by_cases hj : j = i <;> simp [hj]
  right_inv v := funext fun j => by by_cases hj : j = i <;> simp [hj]
  map_add' u v := funext fun j => by by_cases hj : j = i <;> simp [hj, mul_add]
  map_smul' a v := funext fun j => by by_cases hj : j = i <;> simp [hj]; ring

theorem det_diag0Lin (i : Fin d) (c : Kˣ) : LinearEquiv.det (diag0Lin i c) = c := by
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
  have hmat : LinearMap.toMatrix' (diag0Lin i c : (Fin d → K) →ₗ[K] (Fin d → K)) =
      Matrix.diagonal (fun j : Fin d => if j = i then (c : K) else 1) := by
    ext r s
    simp only [LinearMap.toMatrix'_apply, diag0Lin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.diagonal_apply, Pi.single_apply]
    by_cases hrs : r = s <;> by_cases hri : r = i <;> simp [hrs, hri]
  rw [hmat, Matrix.det_diagonal, Finset.prod_ite_eq']
  simp

/-- Diagonal element `e₀ ↦ c · e₀` inside `ΓL(K^d)`. -/
def diagGammaL [NeZero d] (c : Kˣ) : GammaL K (Fin d → K) :=
  ⟨linearToPerm K (Fin d → K) (diag0Lin ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ c),
    GLV_le_GammaL K _ ⟨diag0Lin ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ c, rfl⟩⟩

theorem diagGammaL_one [NeZero d] : diagGammaL (K := K) (d := d) 1 = 1 :=
  Subtype.ext (Equiv.ext fun v => funext fun j => by
    change (if j = ⟨0, _⟩ then ((1 : Kˣ) : K) * v j else v j) = v j
    split_ifs <;> simp)

theorem diagGammaL_mul [NeZero d] (u v : Kˣ) :
    diagGammaL (K := K) (d := d) (u * v) = diagGammaL u * diagGammaL v :=
  Subtype.ext (Equiv.ext fun x => funext fun j => by
    change (if j = ⟨0, _⟩ then ((u * v : Kˣ) : K) * x j else x j) =
      (if j = ⟨0, _⟩ then (u : K) * (if j = ⟨0, _⟩ then (v : K) * x j else x j)
       else (if j = ⟨0, _⟩ then (v : K) * x j else x j))
    split_ifs <;> simp [mul_assoc])

theorem diagGammaL_zpow [NeZero d] (u : Kˣ) (m : ℤ) :
    diagGammaL (K := K) (d := d) (u ^ m) = (diagGammaL u) ^ m := by
  let φ : Kˣ →* GammaL K (Fin d → K) :=
    { toFun := diagGammaL, map_one' := diagGammaL_one, map_mul' := diagGammaL_mul }
  exact map_zpow φ u m

/-- Transpose-inverse of a linear equivalence on `Fin d → K` with respect to `dotBilin`. -/
def dualLin (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
  let M : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix' (L : (Fin d → K) →ₗ[K] (Fin d → K))
  let Minv : Matrix (Fin d) (Fin d) K := LinearMap.toMatrix' (L.symm : (Fin d → K) →ₗ[K] (Fin d → K))
  LinearEquiv.ofLinearMap (Matrix.toLin' Minvᵀ) (Matrix.toLin' Mᵀ)
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
      have h : (L : (Fin d → K) →ₗ[K] (Fin d → K)).comp (L.symm : (Fin d → K) →ₗ[K] (Fin d → K)) =
          LinearMap.id := LinearMap.ext fun x => L.apply_symm_apply x
      rw [h, LinearMap.toMatrix'_id, Matrix.transpose_one, Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
      have h : (L.symm : (Fin d → K) →ₗ[K] (Fin d → K)).comp (L : (Fin d → K) →ₗ[K] (Fin d → K)) =
          LinearMap.id := LinearMap.ext fun x => L.symm_apply_apply x
      rw [h, LinearMap.toMatrix'_id, Matrix.transpose_one, Matrix.toLin'_one])

theorem dotBilin_dualLin (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) (u v : Fin d → K) :
    dotBilin K d (L u) (dualLin L v) = dotBilin K d u v := by
  have hL : L u = Matrix.mulVec (LinearMap.toMatrix' (L : (Fin d → K) →ₗ[K] (Fin d → K))) u := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  have hD : dualLin L v =
      Matrix.mulVec (LinearMap.toMatrix' (L.symm : (Fin d → K) →ₗ[K] (Fin d → K)))ᵀ v := rfl
  have hdot : ∀ (A : Matrix (Fin d) (Fin d) K) (x y : Fin d → K),
      dotBilin K d (Matrix.mulVec A x) y = dotBilin K d x (Matrix.mulVec Aᵀ y) := fun A x y => by
    simp only [dotBilin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hD, hdot, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp]
  have hid : (L.symm : (Fin d → K) →ₗ[K] (Fin d → K)).comp (L : (Fin d → K) →ₗ[K] (Fin d → K)) =
      LinearMap.id := LinearMap.ext fun x => L.symm_apply_apply x
  rw [hid, LinearMap.toMatrix'_id, Matrix.transpose_one, Matrix.one_mulVec]

theorem det_dualLin (L : (Fin d → K) ≃ₗ[K] (Fin d → K)) :
    LinearEquiv.det (dualLin L) = (LinearEquiv.det L)⁻¹ := by
  apply Units.ext
  have h1 : (LinearEquiv.det (dualLin L) : K) =
      (LinearMap.toMatrix' (L.symm : (Fin d → K) →ₗ[K] (Fin d → K)))ᵀ.det := by
    rw [LinearEquiv.coe_det]
    change LinearMap.det (Matrix.toLin' (LinearMap.toMatrix' (L.symm : (Fin d → K) →ₗ[K] (Fin d → K)))ᵀ) = _
    rw [LinearMap.det_toLin']
  rw [h1, Matrix.det_transpose, ← LinearMap.det_toLin', Matrix.toLin'_toMatrix']
  have h2 : LinearMap.det (L.symm : (Fin d → K) →ₗ[K] (Fin d → K)) =
      ((LinearEquiv.det L.symm : Kˣ) : K) := (LinearEquiv.coe_det L.symm).symm
  rw [h2, LinearEquiv.det_symm, map_inv]

/-- Extract the linear part `L ∈ GL(K^d)` of `g ∈ ΓL(K^d)` (`g = coordAut d σ * L`). -/
def gammaLinPart [NeZero d] (g : GammaL K (Fin d → K)) : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
  let σ := gammaSigma K (Fin d → K) g
  have hmem : ((⟨coordAut d σ⁻¹, coordAut_mem d σ⁻¹⟩ * g : GammaL K (Fin d → K)) :
      Perm (Fin d → K)) ∈ GLV K (Fin d → K) := by
    have hker : (⟨coordAut d σ⁻¹, coordAut_mem d σ⁻¹⟩ * g : GammaL K (Fin d → K)) ∈
        (gammaSigma K (Fin d → K)).ker := by
      rw [MonoidHom.mem_ker, map_mul]
      have h1 : gammaSigma K (Fin d → K) ⟨coordAut d σ⁻¹, coordAut_mem d σ⁻¹⟩ = σ⁻¹ :=
        sigma_unique (gammaSigma_spec _) fun c x => funext fun i => map_mul σ⁻¹ c (x i)
      rw [h1, inv_mul_cancel]
    rwa [ker_gammaSigma] at hker
  Classical.choose hmem

theorem gammaLinPart_spec [NeZero d] (g : GammaL K (Fin d → K)) :
    (g : Perm (Fin d → K)) =
      coordAut d (gammaSigma K (Fin d → K) g) * linearToPerm K (Fin d → K) (gammaLinPart g) := by
  let σ := gammaSigma K (Fin d → K) g
  have hmem : ((⟨coordAut d σ⁻¹, coordAut_mem d σ⁻¹⟩ * g : GammaL K (Fin d → K)) :
      Perm (Fin d → K)) ∈ GLV K (Fin d → K) := by
    have hker : (⟨coordAut d σ⁻¹, coordAut_mem d σ⁻¹⟩ * g : GammaL K (Fin d → K)) ∈
        (gammaSigma K (Fin d → K)).ker := by
      rw [MonoidHom.mem_ker, map_mul]
      have h1 : gammaSigma K (Fin d → K) ⟨coordAut d σ⁻¹, coordAut_mem d σ⁻¹⟩ = σ⁻¹ :=
        sigma_unique (gammaSigma_spec _) fun c x => funext fun i => map_mul σ⁻¹ c (x i)
      rw [h1, inv_mul_cancel]
    rwa [ker_gammaSigma] at hker
  have hch : linearToPerm K (Fin d → K) (gammaLinPart g) =
      coordAut d σ⁻¹ * (g : Perm (Fin d → K)) := Classical.choose_spec hmem
  have hinv : coordAut d σ * coordAut d σ⁻¹ = 1 :=
    Equiv.ext fun x => funext fun i => σ.apply_symm_apply (x i)
  calc (g : Perm (Fin d → K)) = (coordAut d σ * coordAut d σ⁻¹) * (g : Perm (Fin d → K)) := by
        rw [hinv, one_mul]
    _ = coordAut d σ * (coordAut d σ⁻¹ * (g : Perm (Fin d → K))) := mul_assoc _ _ _
    _ = coordAut d σ * linearToPerm K (Fin d → K) (gammaLinPart g) := by rw [hch]

/-- Contragredient automorphism `g ↦ (gᵀ)⁻¹` on `ΓL(K^d)` preserving `dotBilin` orthogonality. -/
def dualGammaL [NeZero d] (g : GammaL K (Fin d → K)) : GammaL K (Fin d → K) :=
  ⟨coordAut d (gammaSigma K (Fin d → K) g), coordAut_mem d _⟩ *
    ⟨linearToPerm K (Fin d → K) (dualLin (gammaLinPart g)), GLV_le_GammaL K _ ⟨_, rfl⟩⟩

theorem dotBilin_dualGammaL [NeZero d] (g : GammaL K (Fin d → K)) (u v : Fin d → K) :
    dotBilin K d ((g : Perm (Fin d → K)) u) ((dualGammaL g : Perm (Fin d → K)) v) =
      gammaSigma K (Fin d → K) g (dotBilin K d u v) := by
  let σ := gammaSigma K (Fin d → K) g
  rw [congrArg (fun π : Perm (Fin d → K) => π u) (gammaLinPart_spec g)]
  change dotBilin K d (coordAut d σ (gammaLinPart g u))
      (coordAut d σ (dualLin (gammaLinPart g) v)) = σ (dotBilin K d u v)
  have h1 : dotBilin K d (coordAut d σ (gammaLinPart g u))
      (coordAut d σ (dualLin (gammaLinPart g) v)) =
      σ (dotBilin K d (gammaLinPart g u) (dualLin (gammaLinPart g) v)) := by
    simp only [dotBilin_apply, coordAut, Equiv.coe_fn_mk, map_sum, map_mul]
  rw [h1, dotBilin_dualLin]

theorem mapSubmodule_dualGammaL_dotPerp [NeZero d] (g : GammaL K (Fin d → K))
    (U : Submodule K (Fin d → K)) :
    mapSubmodule (dualGammaL g) (dotPerp U) = dotPerp (mapSubmodule g U) := by
  ext w
  simp only [mem_mapSubmodule, mem_dotPerp]
  constructor
  · rintro ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [dotBilin_symm, dotBilin_dualGammaL, dotBilin_symm, hv u hu, map_zero]
  · intro hw
    refine ⟨((dualGammaL g)⁻¹ : Perm (Fin d → K)) w, fun u hu => ?_,
      perm_apply_inv_self (dualGammaL g : Perm (Fin d → K)) w⟩
    have h2 := dotBilin_dualGammaL g u (((dualGammaL g)⁻¹ : Perm (Fin d → K)) w)
    rw [perm_apply_inv_self (dualGammaL g : Perm (Fin d → K)) w, dotBilin_symm,
      hw ((g : Perm (Fin d → K)) u) ⟨u, hu, rfl⟩] at h2
    have h3 : dotBilin K d u (((dualGammaL g)⁻¹ : Perm (Fin d → K)) w) = 0 :=
      (gammaSigma K (Fin d → K) g).injective (by rw [← h2, map_zero])
    rwa [dotBilin_symm]

theorem dualGammaL_mem_GLV [NeZero d] {g : GammaL K (Fin d → K)}
    (hg : (g : Perm (Fin d → K)) ∈ GLV K (Fin d → K)) :
    (dualGammaL g : Perm (Fin d → K)) ∈ GLV K (Fin d → K) := by
  have hσ : gammaSigma K (Fin d → K) g = 1 := by
    rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact hg
  have hcoord1 : coordAut d (1 : RingAut K) = 1 := Equiv.ext fun _ => rfl
  change coordAut d (gammaSigma K (Fin d → K) g) *
      linearToPerm K (Fin d → K) (dualLin (gammaLinPart g)) ∈ GLV K (Fin d → K)
  rw [hσ, hcoord1, one_mul]
  exact ⟨dualLin (gammaLinPart g), rfl⟩

theorem dualGammaL_mem_SLV [NeZero d] {g : GammaL K (Fin d → K)}
    (hg : (g : Perm (Fin d → K)) ∈ SLV K (Fin d → K)) :
    (dualGammaL g : Perm (Fin d → K)) ∈ SLV K (Fin d → K) := by
  have hσ : gammaSigma K (Fin d → K) g = 1 := by
    rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact SLV_le_GLV K _ hg
  have hcoord1 : coordAut d (1 : RingAut K) = 1 := Equiv.ext fun _ => rfl
  have hgL : (g : Perm (Fin d → K)) = linearToPerm K (Fin d → K) (gammaLinPart g) := by
    rw [gammaLinPart_spec g, hσ, hcoord1, one_mul]
  obtain ⟨L, hLdet, hLg⟩ := hg
  have hLeq : L = gammaLinPart g := linearToPerm_injective K _ (hLg.trans hgL)
  change coordAut d (gammaSigma K (Fin d → K) g) *
      linearToPerm K (Fin d → K) (dualLin (gammaLinPart g)) ∈ SLV K (Fin d → K)
  rw [hσ, hcoord1, one_mul]
  refine ⟨dualLin (gammaLinPart g), ?_, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, det_dualLin, ← hLeq]
  rw [SetLike.mem_coe, MonoidHom.mem_ker] at hLdet
  rw [hLdet, inv_one]

theorem flagDual_conj_flagGammaLHom [NeZero d] {k : ℕ} (hk : k ≤ d) (isAnti : Bool)
    (g : GammaL K (Fin d → K)) :
    flagDual K hk isAnti * flagGammaLHom K d k isAnti g * (flagDual K hk isAnti)⁻¹ =
      flagGammaLHom K d k isAnti (dualGammaL g) := by
  rw [flagDual_inv]
  apply Equiv.ext; intro p; apply Subtype.ext; apply Prod.ext
  · change dotPerp (mapSubmodule g (dotPerp p.1.1)) = mapSubmodule (dualGammaL g) p.1.1
    have hinv := mapSubmodule_dualGammaL_dotPerp g (dotPerp p.1.1)
    rw [dotPerp_dotPerp] at hinv; exact hinv.symm
  · change dotPerp (mapSubmodule g (dotPerp p.1.2)) = mapSubmodule (dualGammaL g) p.1.2
    have hinv := mapSubmodule_dualGammaL_dotPerp g (dotPerp p.1.2)
    rw [dotPerp_dotPerp] at hinv; exact hinv.symm

/-- `PSL_d(K)` acting on `FlagGeom K d k isAnti`. -/
def FlagPSL (K : Type*) [Field K] (d k : ℕ) [NeZero d] (isAnti : Bool) :
    Subgroup (Perm (FlagGeom K d k isAnti)) :=
  ((SLV K (Fin d → K)).subgroupOf (GammaL K (Fin d → K))).map (flagGammaLHom K d k isAnti)

/-- `PGL_d(K)` acting on `FlagGeom K d k isAnti`. -/
def FlagPGL (K : Type*) [Field K] (d k : ℕ) [NeZero d] (isAnti : Bool) :
    Subgroup (Perm (FlagGeom K d k isAnti)) :=
  ((GLV K (Fin d → K)).subgroupOf (GammaL K (Fin d → K))).map (flagGammaLHom K d k isAnti)

/-- `PΓL_d(K)` acting on `FlagGeom K d k isAnti`. -/
def FlagPGammaL (K : Type*) [Field K] (d k : ℕ) [NeZero d] (isAnti : Bool) :
    Subgroup (Perm (FlagGeom K d k isAnti)) :=
  (flagGammaLHom K d k isAnti).range

/-- Full ambient `G3` group `PΓL_d(K).⟨γ⟩` acting on `FlagGeom K d k isAnti`. -/
def FlagPGammaLGamma (K : Type*) [Field K] (d k : ℕ) [NeZero d] (hk : k ≤ d) (isAnti : Bool) :
    Subgroup (Perm (FlagGeom K d k isAnti)) :=
  FlagPGammaL K d k isAnti ⊔ Subgroup.zpowers (flagDual K hk isAnti)

theorem FlagPSL_le_FlagPGL [NeZero d] (k : ℕ) (isAnti : Bool) :
    FlagPSL K d k isAnti ≤ FlagPGL K d k isAnti :=
  Subgroup.map_mono (Subgroup.subgroupOf_mono _ (SLV_le_GLV K _))

theorem FlagPGL_le_FlagPGammaL [NeZero d] (k : ℕ) (isAnti : Bool) :
    FlagPGL K d k isAnti ≤ FlagPGammaL K d k isAnti := by
  rintro _ ⟨g, -, rfl⟩; exact ⟨g, rfl⟩

theorem FlagPGammaL_le_FlagPGammaLGamma [NeZero d] {k : ℕ} (hk : k ≤ d) (isAnti : Bool) :
    FlagPGammaL K d k isAnti ≤ FlagPGammaLGamma K d k hk isAnti :=
  le_sup_left

theorem mem_FlagPGammaLGamma_iff [NeZero d] {k : ℕ} (hk : k ≤ d) (isAnti : Bool)
    {x : Perm (FlagGeom K d k isAnti)} :
    x ∈ FlagPGammaLGamma K d k hk isAnti ↔
      (∃ g : GammaL K (Fin d → K), x = flagGammaLHom K d k isAnti g) ∨
      (∃ g : GammaL K (Fin d → K), x = flagGammaLHom K d k isAnti g * flagDual K hk isAnti) := by
  have hnorm : ∀ g : GammaL K (Fin d → K),
      flagDual K hk isAnti * flagGammaLHom K d k isAnti g =
        flagGammaLHom K d k isAnti (dualGammaL g) * flagDual K hk isAnti := fun g => by
    have hc := flagDual_conj_flagGammaLHom hk isAnti g
    rw [flagDual_inv] at hc
    calc flagDual K hk isAnti * flagGammaLHom K d k isAnti g
        = (flagDual K hk isAnti * flagGammaLHom K d k isAnti g * flagDual K hk isAnti) *
            flagDual K hk isAnti := by rw [mul_assoc, flagDual_mul_self, mul_one]
      _ = flagGammaLHom K d k isAnti (dualGammaL g) * flagDual K hk isAnti := by rw [hc]
  let S : Subgroup (Perm (FlagGeom K d k isAnti)) :=
    { carrier := { x | (∃ g, x = flagGammaLHom K d k isAnti g) ∨
        (∃ g, x = flagGammaLHom K d k isAnti g * flagDual K hk isAnti) }
      one_mem' := Or.inl ⟨1, (map_one _).symm⟩
      mul_mem' := by
        rintro _ _ (⟨g₁, rfl⟩ | ⟨g₁, rfl⟩) (⟨g₂, rfl⟩ | ⟨g₂, rfl⟩)
        · exact Or.inl ⟨g₁ * g₂, (map_mul _ _ _).symm⟩
        · exact Or.inr ⟨g₁ * g₂, by rw [map_mul, mul_assoc]⟩
        · exact Or.inr ⟨g₁ * dualGammaL g₂, by rw [map_mul, mul_assoc, hnorm g₂, ← mul_assoc]⟩
        · exact Or.inl ⟨g₁ * dualGammaL g₂, by
            rw [map_mul, mul_assoc, ← mul_assoc (flagDual K hk isAnti), hnorm g₂,
              mul_assoc, flagDual_mul_self, mul_one]⟩
      inv_mem' := by
        rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
        · exact Or.inl ⟨g⁻¹, (map_inv _ _).symm⟩
        · refine Or.inr ⟨dualGammaL g⁻¹, ?_⟩
          rw [mul_inv_rev, flagDual_inv, ← map_inv, hnorm g⁻¹] }
  have hEq : FlagPGammaLGamma K d k hk isAnti = S := le_antisymm
    (sup_le (fun _ ⟨g, hg⟩ => Or.inl ⟨g, hg.symm⟩) (Subgroup.zpowers_le.2 (Or.inr ⟨1, by simp⟩)))
    (by
      rintro _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
      · exact Subgroup.mem_sup_left ⟨g, rfl⟩
      · exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨g, rfl⟩)
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
  rw [hEq]; rfl

theorem conj_mem_SLV_of_GammaL [NeZero d] (a : GammaL K (Fin d → K))
    {t : GammaL K (Fin d → K)} (ht : (t : Perm (Fin d → K)) ∈ SLV K (Fin d → K)) :
    ((a * t * a⁻¹ : GammaL K (Fin d → K)) : Perm (Fin d → K)) ∈ SLV K (Fin d → K) := by
  obtain ⟨L, hLdet, hLt⟩ := ht
  have hGL : ((a * t * a⁻¹ : GammaL K (Fin d → K)) : Perm (Fin d → K)) ∈ GLV K (Fin d → K) := by
    have hk : a * t * a⁻¹ ∈ (gammaSigma K (Fin d → K)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv]
      have ht1 : gammaSigma K (Fin d → K) t = 1 := by
        rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact SLV_le_GLV K _ ⟨L, hLdet, hLt⟩
      rw [ht1, mul_one, mul_inv_cancel]
    rwa [ker_gammaSigma] at hk
  obtain ⟨M, hM⟩ := hGL
  refine ⟨M, ?_, hM⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker] at hLdet ⊢
  let σ := gammaSigma K (Fin d → K) a
  have ha := gammaLinPart_spec a
  set La := gammaLinPart a
  have hM_mat : LinearMap.toMatrix' (M : (Fin d → K) →ₗ[K] (Fin d → K)) =
      (LinearMap.toMatrix' (La : (Fin d → K) →ₗ[K] (Fin d → K)) *
        LinearMap.toMatrix' (L : (Fin d → K) →ₗ[K] (Fin d → K)) *
        LinearMap.toMatrix' (La.symm : (Fin d → K) →ₗ[K] (Fin d → K))).map σ.toRingHom := by
    ext i j
    have hpt : M (Pi.single j (1 : K)) =
        (a : Perm (Fin d → K)) (L ((a⁻¹ : Perm (Fin d → K)) (Pi.single j (1 : K)))) := by
      have h0 := congrArg (fun π : Perm (Fin d → K) => π (Pi.single j (1 : K))) hM
      change M (Pi.single j (1 : K)) = (a : Perm _) ((t : Perm _) ((a⁻¹ : Perm _) (Pi.single j (1 : K)))) at h0
      rw [← hLt] at h0; exact h0
    have ha_inv : (a⁻¹ : Perm (Fin d → K)) = linearToPerm K _ La.symm * coordAut d σ⁻¹ := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [ha, mul_assoc, ← mul_assoc (linearToPerm K _ La), ← map_mul]
      have hLa1 : La * La.symm = 1 := LinearEquiv.ext fun x => La.apply_symm_apply x
      rw [hLa1, map_one, one_mul]
      exact Equiv.ext fun x => funext fun r => σ.apply_symm_apply (x r)
    have hcoord_single : coordAut d σ⁻¹ (Pi.single j (1 : K)) = Pi.single j (1 : K) := by
      ext r; by_cases hr : r = j <;> simp [coordAut, hr]
    rw [LinearMap.toMatrix'_apply]
    change M (Pi.single j (1 : K)) i = _
    rw [hpt, ha_inv, ha]
    change (coordAut d σ (La (L (La.symm (coordAut d σ⁻¹ (Pi.single j (1 : K))))))) i = _
    rw [hcoord_single]
    simp only [Matrix.map_apply, coordAut, Equiv.coe_fn_mk]
    apply congrArg σ
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    simp [LinearMap.toMatrix'_apply]
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix' (M : (Fin d → K) →ₗ[K] (Fin d → K)), hM_mat]
  have hdet_map : ∀ A : Matrix (Fin d) (Fin d) K,
      (A.map σ.toRingHom).det = σ.toRingHom A.det := fun A =>
    (RingHom.map_det σ.toRingHom A).symm
  rw [hdet_map, Matrix.det_mul, Matrix.det_mul,
    LinearMap.det_toMatrix', LinearMap.det_toMatrix', LinearMap.det_toMatrix']
  have h1 : LinearMap.det (L : (Fin d → K) →ₗ[K] (Fin d → K)) = 1 := by
    rw [← LinearEquiv.coe_det, hLdet, Units.val_one]
  have h2 : LinearMap.det (La : (Fin d → K) →ₗ[K] (Fin d → K)) *
      LinearMap.det (La.symm : (Fin d → K) →ₗ[K] (Fin d → K)) = 1 := by
    rw [← LinearMap.det_comp]
    have hc : (La : (Fin d → K) →ₗ[K] (Fin d → K)).comp (La.symm : (Fin d → K) →ₗ[K] (Fin d → K)) =
        LinearMap.id := LinearMap.ext fun x => La.apply_symm_apply x
    rw [hc, LinearMap.det_id]
  rw [h1, mul_one, h2, map_one, Units.val_one]

/-- Cardinality `|RingAut (GaloisField p e)| = e`. -/
theorem card_ringAut_galoisField (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) :
    Nat.card (RingAut (GaloisField p e)) = e := by
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hfin : Module.finrank (ZMod p) K = e := by
    have hc := GaloisField.card p e (by omega)
    have hf := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hc] at hf
    exact (Nat.pow_right_injective (Fact.out (p := p.Prime)).two_le hf).symm
  have hgal : Nat.card (K ≃ₐ[ZMod p] K) = e := by
    rw [IsGalois.card_aut_eq_finrank (ZMod p) K, hfin]
  refine (Nat.card_congr ?_).trans hgal
  exact
    { toFun := fun σ => AlgEquiv.ofRingEquiv (f := σ) fun x =>
        RingHom.congr_fun (Subsingleton.elim (σ.toRingHom.comp (algebraMap (ZMod p) K))
          (algebraMap (ZMod p) K)) x
      invFun := fun σ => σ.toRingEquiv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `RingAut K` is commutative for every finite field `K` (cyclic multiplicative group `Kˣ`). -/
theorem ringAut_comm_of_finite [Finite K] (σ₁ σ₂ : RingAut K) : σ₁ * σ₂ = σ₂ * σ₁ := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨m₁, hm₁⟩ := hu (Units.map σ₁.toMonoidHom u)
  obtain ⟨m₂, hm₂⟩ := hu (Units.map σ₂.toMonoidHom u)
  have hpow : ∀ (σ : RingAut K) (m : ℤ),
      σ ((u ^ m : Kˣ) : K) = ((Units.map σ.toMonoidHom u) ^ m : Kˣ) := fun σ m => by
    change (Units.map σ.toMonoidHom (u ^ m) : K) = _
    rw [map_zpow]
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨k, hk⟩ := hu (Units.mk0 x hx)
    have hxk : x = ((u ^ k : Kˣ) : K) := (congrArg Units.val hk).symm
    change σ₁ (σ₂ x) = σ₂ (σ₁ x)
    rw [hxk, hpow σ₂ k, ← hm₂, ← zpow_mul, hpow σ₁ _, ← hm₁, ← zpow_mul,
      hpow σ₁ k, ← hm₁, ← zpow_mul, hpow σ₂ _, ← hm₂, ← zpow_mul]
    congr 2; ring

theorem FlagPSL_normal_FlagPGammaLGamma [NeZero d] {k : ℕ} (hk : k ≤ d) (isAnti : Bool) :
    ∀ a ∈ FlagPGammaLGamma K d k hk isAnti, ∀ t ∈ FlagPSL K d k isAnti,
      a * t * a⁻¹ ∈ FlagPSL K d k isAnti := by
  intro a ha t ht
  obtain ⟨gt, hgt, rfl⟩ := ht
  rcases (mem_FlagPGammaLGamma_iff hk isAnti).1 ha with ⟨ga, rfl⟩ | ⟨ga, rfl⟩
  · exact ⟨ga * gt * ga⁻¹, conj_mem_SLV_of_GammaL ga hgt, by simp [map_mul, map_inv]⟩
  · refine ⟨ga * dualGammaL gt * ga⁻¹, conj_mem_SLV_of_GammaL ga (dualGammaL_mem_SLV hgt), ?_⟩
    rw [map_mul, map_mul, map_inv, ← flagDual_conj_flagGammaLHom hk isAnti gt]
    group

theorem FlagPGL_normal_FlagPGammaLGamma [NeZero d] {k : ℕ} (hk : k ≤ d) (isAnti : Bool) :
    ∀ a ∈ FlagPGammaLGamma K d k hk isAnti, ∀ z ∈ FlagPGL K d k isAnti,
      a * z * a⁻¹ ∈ FlagPGL K d k isAnti := by
  intro a ha z hz
  obtain ⟨gz, hgz, rfl⟩ := hz
  have hconjGL : ∀ ga g : GammaL K (Fin d → K),
      (g : Perm (Fin d → K)) ∈ GLV K (Fin d → K) →
      ((ga * g * ga⁻¹ : GammaL K (Fin d → K)) : Perm (Fin d → K)) ∈ GLV K (Fin d → K) := by
    intro ga g hg
    have hk' : ga * g * ga⁻¹ ∈ (gammaSigma K (Fin d → K)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv]
      have hg1 : gammaSigma K (Fin d → K) g = 1 := by
        rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact hg
      rw [hg1, mul_one, mul_inv_cancel]
    rwa [ker_gammaSigma] at hk'
  rcases (mem_FlagPGammaLGamma_iff hk isAnti).1 ha with ⟨ga, rfl⟩ | ⟨ga, rfl⟩
  · exact ⟨ga * gz * ga⁻¹, hconjGL ga gz hgz, by simp [map_mul, map_inv]⟩
  · refine ⟨ga * dualGammaL gz * ga⁻¹, hconjGL ga (dualGammaL gz) (dualGammaL_mem_GLV hgz), ?_⟩
    rw [map_mul, map_mul, map_inv, ← flagDual_conj_flagGammaLHom hk isAnti gz]
    group

theorem card_flagPGammaLGamma_le_two_mul [Finite K] [NeZero d] {k : ℕ}
    (hk : k ≤ d) (isAnti : Bool) :
    Nat.card (FlagPGammaLGamma K d k hk isAnti) ≤ 2 * Nat.card (FlagPGammaL K d k isAnti) := by
  let f : Bool × FlagPGammaL K d k isAnti → FlagPGammaLGamma K d k hk isAnti := fun ⟨b, ⟨x, hx⟩⟩ =>
    ⟨if b then x * flagDual K hk isAnti else x, by
      cases b
      · exact FlagPGammaL_le_FlagPGammaLGamma hk isAnti hx
      · exact Subgroup.mul_mem _ (FlagPGammaL_le_FlagPGammaLGamma hk isAnti hx)
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))⟩
  have hsurj : Function.Surjective f := fun ⟨_, hx⟩ => by
    rcases (mem_FlagPGammaLGamma_iff hk isAnti).1 hx with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact ⟨(false, ⟨flagGammaLHom K d k isAnti g, ⟨g, rfl⟩⟩), rfl⟩
    · exact ⟨(true, ⟨flagGammaLHom K d k isAnti g, ⟨g, rfl⟩⟩), rfl⟩
  have hle := Nat.card_le_card_of_surjective f hsurj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hle

/-- Index bound `[FlagPGammaLGamma : FlagPSL] ≤ 2 * d * e` over `K = GaloisField p e`. -/
theorem FlagPSL_relIndex_FlagPGammaLGamma_le (p : ℕ) [Fact p.Prime] {e d k : ℕ} [NeZero d]
    (he : 1 ≤ e) (hd : 3 ≤ d) (hk : k ≤ d) (isAnti : Bool) :
    (FlagPSL (GaloisField p e) d k isAnti).relIndex
      (FlagPGammaLGamma (GaloisField p e) d k hk isAnti) ≤ 2 * d * e := by
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  let T := FlagPSL K d k isAnti
  let Z := FlagPGL K d k isAnti
  let Ap := FlagPGammaL K d k isAnti
  let A := FlagPGammaLGamma K d k hk isAnti
  have hTZ : T ≤ Z := FlagPSL_le_FlagPGL k isAnti
  have hZAp : Z ≤ Ap := FlagPGL_le_FlagPGammaL k isAnti
  have hApA : Ap ≤ A := FlagPGammaL_le_FlagPGammaLGamma hk isAnti
  have h1 : T.relIndex A = T.relIndex Z * Z.relIndex A :=
    (Subgroup.relIndex_mul_relIndex T Z A hTZ (hZAp.trans hApA)).symm
  have h2 : Z.relIndex A = Z.relIndex Ap * Ap.relIndex A :=
    (Subgroup.relIndex_mul_relIndex Z Ap A hZAp hApA).symm
  have hAp_idx : Ap.relIndex A ≤ 2 := by
    have hcard := card_flagPGammaLGamma_le_two_mul (K := K) hk isAnti
    have hlag := Subgroup.card_mul_index (Ap.subgroupOf A)
    have hcard_sub : Nat.card (Ap.subgroupOf A) = Nat.card Ap :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hApA).toEquiv
    rw [hcard_sub] at hlag
    change (Ap.subgroupOf A).index ≤ 2
    have hpos : 0 < Nat.card Ap := Nat.card_pos
    nlinarith
  have hZAp_idx : Z.relIndex Ap ≤ e := by
    have hcard_aut : Nat.card (RingAut K) = e := card_ringAut_galoisField p he
    have _ : (Z.subgroupOf Ap).Normal := ⟨fun z hz a => by
      rw [Subgroup.mem_subgroupOf] at hz ⊢
      exact FlagPGL_normal_FlagPGammaLGamma hk isAnti a.1 (hApA a.2) z.1 hz⟩
    let q : GammaL K (Fin d → K) →* Ap ⧸ Z.subgroupOf Ap :=
      (QuotientGroup.mk' (Z.subgroupOf Ap)).comp (flagGammaLHom K d k isAnti).rangeRestrict
    have hq_surj : Function.Surjective q :=
      (QuotientGroup.mk'_surjective _).comp (MonoidHom.rangeRestrict_surjective _)
    have hker_le : (gammaSigma K (Fin d → K)).ker ≤ q.ker := fun g hg => by
      rw [ker_gammaSigma] at hg; rw [MonoidHom.mem_ker]
      change QuotientGroup.mk' (Z.subgroupOf Ap) _ = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact ⟨g, hg, rfl⟩
    let liftQ := QuotientGroup.lift _ q hker_le
    have hlift_surj : Function.Surjective liftQ := fun y => by
      obtain ⟨g, rfl⟩ := hq_surj y; exact ⟨QuotientGroup.mk g, rfl⟩
    have hle := Nat.card_le_card_of_surjective liftQ hlift_surj
    have hdom : Nat.card (GammaL K (Fin d → K) ⧸ (gammaSigma K (Fin d → K)).ker) = e := by
      rw [← Subgroup.index_eq_card, Subgroup.index_ker,
        MonoidHom.range_eq_top.2 (gammaSigma_surjective d), Subgroup.card_top, hcard_aut]
    rw [hdom, ← Subgroup.index_eq_card] at hle; exact hle
  have hTZ_idx : T.relIndex Z ≤ d := by
    have _ : (T.subgroupOf Z).Normal := ⟨fun t ht z => by
      rw [Subgroup.mem_subgroupOf] at ht ⊢
      exact FlagPSL_normal_FlagPGammaLGamma hk isAnti z.1 (hApA (hZAp z.2)) t.1 ht⟩
    let i0 : Fin d := ⟨0, by omega⟩
    let ψ : Kˣ →* Z ⧸ T.subgroupOf Z :=
      (QuotientGroup.mk' (T.subgroupOf Z)).comp
        { toFun := fun c => ⟨flagGammaLHom K d k isAnti (diagGammaL (K := K) (d := d) c),
            ⟨diagGammaL c, ⟨diag0Lin i0 c, rfl⟩, rfl⟩⟩
          map_one' := Subtype.ext (by
            change flagGammaLHom K d k isAnti (diagGammaL (K := K) (d := d) 1) = 1
            rw [diagGammaL_one, map_one])
          map_mul' := fun u v => Subtype.ext (by
            change flagGammaLHom K d k isAnti (diagGammaL (K := K) (d := d) (u * v)) =
              flagGammaLHom K d k isAnti (diagGammaL u) * flagGammaLHom K d k isAnti (diagGammaL v)
            rw [diagGammaL_mul, map_mul]) }
    have hsurj : Function.Surjective ψ := fun q => by
      obtain ⟨⟨_, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
      obtain ⟨g, ⟨L, hLg⟩, rfl⟩ := hx
      refine ⟨LinearEquiv.det L, ?_⟩
      change QuotientGroup.mk' (T.subgroupOf Z) _ = QuotientGroup.mk' (T.subgroupOf Z) _
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      change (flagGammaLHom K d k isAnti (diagGammaL (K := K) (d := d) (LinearEquiv.det L)))⁻¹ *
          flagGammaLHom K d k isAnti g ∈ T
      rw [← map_inv, ← map_mul]
      refine ⟨_, ⟨(diag0Lin i0 (LinearEquiv.det L))⁻¹ * L, ?_, ?_⟩, rfl⟩
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, det_diag0Lin, inv_mul_cancel]
      · change linearToPerm K (Fin d → K) ((diag0Lin i0 (LinearEquiv.det L))⁻¹ * L) =
          ((diagGammaL (K := K) (d := d) (LinearEquiv.det L) : GammaL K (Fin d → K)) : Perm (Fin d → K))⁻¹ *
            (g : Perm (Fin d → K))
        rw [map_mul, map_inv, hLg]; rfl
    have hpow_ker : ∀ c : Kˣ, c ^ d ∈ ψ.ker := fun c => by
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk' (T.subgroupOf Z) _ = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      change flagGammaLHom K d k isAnti (diagGammaL (K := K) (d := d) (c ^ d)) ∈ T
      have hscal : flagGammaLHom K d k isAnti (scalarHom K (Fin d → K) c⁻¹) = 1 := by
        apply Equiv.ext; intro p; apply Subtype.ext; apply Prod.ext
        · change mapSubmodule (scalarHom K (Fin d → K) c⁻¹) p.1.1 = p.1.1
          ext v; simp only [mem_mapSubmodule, scalarHom_apply]
          exact ⟨fun ⟨u, hu, hv⟩ => hv ▸ p.1.1.smul_mem _ hu,
            fun hv => ⟨c • v, p.1.1.smul_mem _ hv, by simp⟩⟩
        · change mapSubmodule (scalarHom K (Fin d → K) c⁻¹) p.1.2 = p.1.2
          ext v; simp only [mem_mapSubmodule, scalarHom_apply]
          exact ⟨fun ⟨u, hu, hv⟩ => hv ▸ p.1.2.smul_mem _ hu,
            fun hv => ⟨c • v, p.1.2.smul_mem _ hv, by simp⟩⟩
      refine ⟨diagGammaL (K := K) (d := d) (c ^ d) * scalarHom K (Fin d → K) c⁻¹, ?_,
        by rw [map_mul, hscal, mul_one]⟩
      refine ⟨diag0Lin i0 (c ^ d) * LinearEquiv.smulOfUnit c⁻¹, ?_, ?_⟩
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul]
        apply Units.ext
        have hsmul : (LinearEquiv.det (LinearEquiv.smulOfUnit (M := Fin d → K) c⁻¹) : K) =
            ((c⁻¹ : Kˣ) : K) ^ d := by
          rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix']
          have hmat : LinearMap.toMatrix' ((LinearEquiv.smulOfUnit (M := Fin d → K) c⁻¹) : (Fin d → K) →ₗ[K] (Fin d → K)) =
              Matrix.diagonal (fun _ : Fin d => ((c⁻¹ : Kˣ) : K)) := by
            ext r s
            rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
            change ((c⁻¹ : Kˣ) : K) * (Pi.single s (1 : K) : Fin d → K) r =
              if r = s then ((c⁻¹ : Kˣ) : K) else 0
            by_cases hrs : r = s <;> simp [hrs]
          rw [hmat, Matrix.det_diagonal]
          simp
        rw [Units.val_mul, det_diag0Lin, hsmul]
        simp
      · change linearToPerm K (Fin d → K) (diag0Lin i0 (c ^ d) * LinearEquiv.smulOfUnit c⁻¹) =
          ((diagGammaL (K := K) (d := d) (c ^ d) : GammaL K (Fin d → K)) : Perm (Fin d → K)) *
            (scalarHom K (Fin d → K) c⁻¹ : Perm (Fin d → K))
        rw [map_mul]; rfl
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
    let f : Fin d → Z ⧸ T.subgroupOf Z := fun i => ψ (u ^ i.1)
    have hf_surj : Function.Surjective f := fun q => by
      obtain ⟨x, rfl⟩ := hsurj q
      obtain ⟨m, rfl⟩ := hu x
      let r : ℕ := (m % (d : ℤ)).toNat
      have hr_lt : r < d := by
        have := Int.emod_nonneg m (by omega : (d : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos m (by omega : (0 : ℤ) < d)
        omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      dsimp only [f]
      have hdiv : (d : ℤ) * (m / (d : ℤ)) + (r : ℤ) = m := by
        have h1 := Int.emod_nonneg m (by omega : (d : ℤ) ≠ 0)
        have h2 := Int.mul_ediv_add_emod m (d : ℤ)
        have h3 : (r : ℤ) = m % (d : ℤ) := Int.toNat_of_nonneg h1
        omega
      have hpow_eq : u ^ m = (u ^ (m / (d : ℤ))) ^ d * u ^ r := by
        rw [← zpow_natCast (u ^ (m / (d : ℤ))) d, ← zpow_natCast u r, ← zpow_mul, ← zpow_add,
          mul_comm (m / (d : ℤ)), hdiv]
      rw [hpow_eq, map_mul, MonoidHom.mem_ker.1 (hpow_ker _), one_mul]
    have hcard_q : Nat.card (Z ⧸ T.subgroupOf Z) ≤ d :=
      (Nat.card_le_card_of_surjective f hf_surj).trans (by rw [Nat.card_fin])
    rw [← Subgroup.index_eq_card] at hcard_q; exact hcard_q
  rw [h1, h2]
  calc T.relIndex Z * (Z.relIndex Ap * Ap.relIndex A)
      ≤ d * (e * 2) := Nat.mul_le_mul hTZ_idx (Nat.mul_le_mul hZAp_idx hAp_idx)
    _ = 2 * d * e := by ring

end FlagGroups

end GaloisGroups.E2E.Primitive
