import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom

/-!
# Family `G3` Orbital `E1` Transitivity & Fiber Geometry (`PhaseD_AS.G3Flag.GeomE1`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization Matrix


noncomputable section OrbitalE1

/-- The canonical symmetric orbital relation `E₁` on `FlagGeom K d k isAnti`:
adjacent pairs share either `U` (with `dim(W₁ ∩ W₂) = d - k - 1`) or `W` (with `dim(U₁ ∩ U₂) = k - 1`). -/
def flagE1Rel {K : Type*} [Field K] {d k : ℕ} {isAnti : Bool}
    (x y : FlagGeom K d k isAnti) : Prop :=
  (x.1.1 = y.1.1 ∧ Module.finrank K (x.1.2 ⊓ y.1.2 : Submodule K (Fin d → K)) = d - k - 1) ∨
  (x.1.2 = y.1.2 ∧ Module.finrank K (x.1.1 ⊓ y.1.1 : Submodule K (Fin d → K)) = k - 1)

theorem flagE1Rel_irrefl {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    {isAnti : Bool} (x : FlagGeom K d k isAnti) : ¬ flagE1Rel x x := by
  rintro (⟨-, hW⟩ | ⟨-, hU⟩)
  · rw [inf_idem, x.2.2.1] at hW; omega
  · rw [inf_idem, x.2.1] at hU; omega

theorem flagE1Rel_symm {K : Type*} [Field K] {d k : ℕ} {isAnti : Bool}
    {x y : FlagGeom K d k isAnti} (h : flagE1Rel x y) : flagE1Rel y x := by
  rcases h with ⟨hU, hW⟩ | ⟨hW, hU⟩
  · exact Or.inl ⟨hU.symm, by rwa [inf_comm]⟩
  · exact Or.inr ⟨hW.symm, by rwa [inf_comm]⟩

/-- `dotPerp` dualizes intersection dimension:
`dim(A^⊥ ∩ B^⊥) = d - (dim A + dim B - dim(A ∩ B))`. -/
theorem finrank_dotPerp_inf {K : Type*} [Field K] {d : ℕ}
    (A B : Submodule K (Fin d → K)) :
    Module.finrank K (dotPerp A ⊓ dotPerp B : Submodule K (Fin d → K)) +
      Module.finrank K A + Module.finrank K B =
      d + Module.finrank K (A ⊓ B : Submodule K (Fin d → K)) := by
  have hinf : dotPerp A ⊓ dotPerp B = dotPerp (A ⊔ B) := by
    ext v; simp only [Submodule.mem_inf, dotPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_sup]
    constructor
    · rintro ⟨hA, hB⟩ _ ⟨a, ha, b, hb, rfl⟩
      rw [LinearMap.map_add, hA a ha, hB b hb, add_zero]
    · intro h
      exact ⟨fun a ha => h a ⟨a, ha, 0, B.zero_mem, add_zero a⟩,
        fun b hb => h b ⟨0, A.zero_mem, b, hb, zero_add b⟩⟩
  have h1 := finrank_dotPerp (A ⊔ B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hle : Module.finrank K (A ⊔ B : Submodule K (Fin d → K)) ≤ d := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (A ⊔ B)
  rw [hinf, h1]; omega

/-- `flagGammaLHom g` preserves `flagE1Rel`. -/
theorem flagE1Rel_map_gammaL {K : Type*} [Field K] {d k : ℕ} [NeZero d] {isAnti : Bool}
    (g : GammaL K (Fin d → K)) {x y : FlagGeom K d k isAnti} :
    flagE1Rel (flagGammaLHom K d k isAnti g x) (flagGammaLHom K d k isAnti g y) ↔ flagE1Rel x y := by
  have hinf : ∀ A B : Submodule K (Fin d → K),
      mapSubmodule g A ⊓ mapSubmodule g B = mapSubmodule g (A ⊓ B) := fun A B => by
    ext v; simp only [Submodule.mem_inf, mem_mapSubmodule]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have := (g : Perm (Fin d → K)).injective hab
      exact ⟨a, ⟨ha, this ▸ hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
  have hsub_inj : ∀ A B : Submodule K (Fin d → K), mapSubmodule g A = mapSubmodule g B ↔ A = B :=
    fun A B => ⟨fun h => by
      have h1 := congrArg (mapSubmodule g⁻¹) h
      rw [← mapSubmodule_mul, ← mapSubmodule_mul, inv_mul_cancel, mapSubmodule_one, mapSubmodule_one] at h1
      exact h1, fun h => h ▸ rfl⟩
  have hfr : ∀ A B : Submodule K (Fin d → K),
      Module.finrank K (mapSubmodule g A ⊓ mapSubmodule g B : Submodule K (Fin d → K)) =
        Module.finrank K (A ⊓ B : Submodule K (Fin d → K)) := fun A B => by
    rw [← finrank_mapSubmodule g (A ⊓ B)]
    exact (LinearEquiv.ofEq _ _ (hinf A B)).finrank_eq
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h2' : Module.finrank K (mapSubmodule g x.1.2 ⊓ mapSubmodule g y.1.2 : Submodule K (Fin d → K)) = d - k - 1 := h2
      rw [hfr] at h2'
      exact Or.inl ⟨(hsub_inj x.1.1 y.1.1).1 h1, h2'⟩
    · have h2' : Module.finrank K (mapSubmodule g x.1.1 ⊓ mapSubmodule g y.1.1 : Submodule K (Fin d → K)) = k - 1 := h2
      rw [hfr] at h2'
      exact Or.inr ⟨(hsub_inj x.1.2 y.1.2).1 h1, h2'⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨(hsub_inj x.1.1 y.1.1).2 h1, ?_⟩
      change Module.finrank K (mapSubmodule g x.1.2 ⊓ mapSubmodule g y.1.2 : Submodule K (Fin d → K)) = d - k - 1
      rw [hfr]; exact h2
    · refine Or.inr ⟨(hsub_inj x.1.2 y.1.2).2 h1, ?_⟩
      change Module.finrank K (mapSubmodule g x.1.1 ⊓ mapSubmodule g y.1.1 : Submodule K (Fin d → K)) = k - 1
      rw [hfr]; exact h2

/-- `flagDual` preserves `flagE1Rel` (swapping Type-1 and Type-2 pairs). -/
theorem flagE1Rel_map_dual {K : Type*} [Field K] {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) {isAnti : Bool}
    {x y : FlagGeom K d k isAnti} :
    flagE1Rel (flagDual K (by omega) isAnti x) (flagDual K (by omega) isAnti y) ↔ flagE1Rel x y := by
  have hU := finrank_dotPerp_inf x.1.1 y.1.1
  have hW := finrank_dotPerp_inf x.1.2 y.1.2
  rw [x.2.1, y.2.1] at hU
  rw [x.2.2.1, y.2.2.1] at hW
  have hp_inj : ∀ A B : Submodule K (Fin d → K), dotPerp A = dotPerp B ↔ A = B := fun A B =>
    ⟨fun h => by rw [← dotPerp_dotPerp A, h, dotPerp_dotPerp], fun h => h ▸ rfl⟩
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h2' : Module.finrank K (dotPerp x.1.1 ⊓ dotPerp y.1.1 : Submodule K (Fin d → K)) = d - k - 1 := h2
      exact Or.inr ⟨(hp_inj x.1.2 y.1.2).1 h1, by omega⟩
    · have h2' : Module.finrank K (dotPerp x.1.2 ⊓ dotPerp y.1.2 : Submodule K (Fin d → K)) = k - 1 := h2
      exact Or.inl ⟨(hp_inj x.1.1 y.1.1).1 h1, by omega⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inr ⟨(hp_inj x.1.1 y.1.1).2 h1, ?_⟩
      change Module.finrank K (dotPerp x.1.2 ⊓ dotPerp y.1.2 : Submodule K (Fin d → K)) = k - 1
      omega
    · refine Or.inl ⟨(hp_inj x.1.2 y.1.2).2 h1, ?_⟩
      change Module.finrank K (dotPerp x.1.1 ⊓ dotPerp y.1.1 : Submodule K (Fin d → K)) = d - k - 1
      omega

/-- Any element of `FlagPGammaLGamma` preserves `flagE1Rel`. -/
theorem flagE1Rel_map_mem_A {K : Type*} [Field K] {d k : ℕ} [NeZero d] (hk1 : 1 ≤ k) (hkd : k < d) {isAnti : Bool}
    {a : Perm (FlagGeom K d k isAnti)} (ha : a ∈ FlagPGammaLGamma K d k (by omega) isAnti)
    {x y : FlagGeom K d k isAnti} : flagE1Rel (a x) (a y) ↔ flagE1Rel x y := by
  rcases (mem_FlagPGammaLGamma_iff (by omega) isAnti).1 ha with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact flagE1Rel_map_gammaL g
  · rw [Perm.mul_apply, Perm.mul_apply, flagE1Rel_map_gammaL g, flagE1Rel_map_dual hk1 hkd]

/-- Helper: build `SL_d(K)` element sending a canonical basis to a target basis, rescaling index `i0`. -/
private theorem exists_sl_of_basis {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (b₁ b₂ : Module.Basis (Fin d) K (Fin d → K)) (i0 : Fin d) :
    ∃ L : (Fin d → K) ≃ₗ[K] (Fin d → K), LinearEquiv.det L = 1 ∧
      ∀ i : Fin d, L (b₁ i) = if i = i0 then (LinearEquiv.det (b₁.equiv b₂ (Equiv.refl _)))⁻¹ • b₂ i else b₂ i := by
  let L0 : (Fin d → K) ≃ₗ[K] (Fin d → K) := b₁.equiv b₂ (Equiv.refl _)
  let D : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
    b₂.equiv (b₂.unitsSMul (fun i => if i = i0 then (LinearEquiv.det L0)⁻¹ else 1)) (Equiv.refl _)
  let L : (Fin d → K) ≃ₗ[K] (Fin d → K) := D * L0
  have hDdet : LinearEquiv.det D = (LinearEquiv.det L0)⁻¹ := by
    have hdiag : D = (b₂.equivFun.trans ((diag0Lin i0 (LinearEquiv.det L0)⁻¹).trans b₂.equivFun.symm)) := by
      apply LinearEquiv.toLinearMap_injective; apply b₂.ext; intro i
      change (b₂.equiv _ (Equiv.refl _)) (b₂ i) = b₂.equivFun.symm (diag0Lin i0 (LinearEquiv.det L0)⁻¹ (b₂.equivFun (b₂ i)))
      have heq_self : b₂.equivFun (b₂ i) = Pi.single i (1 : K) := by
        ext j; simp [Pi.single_apply, eq_comm]
      rw [Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply, heq_self]
      have hdg : diag0Lin i0 (LinearEquiv.det L0)⁻¹ (Pi.single i (1 : K)) =
          ((if i = i0 then (LinearEquiv.det L0)⁻¹ else 1 : Kˣ) : K) • Pi.single i (1 : K) := by
        ext j
        by_cases hij : i = i0
        · subst hij
          by_cases hji : j = i <;> simp [diag0Lin, hji]
        · by_cases hji : j = i
          · subst hji; simp [diag0Lin, hij]
          · simp [diag0Lin, hij, hji]
      rw [hdg, map_smul, ← heq_self, b₂.equivFun.symm_apply_apply]; rfl
    rw [hdiag]
    apply Units.ext
    rw [LinearEquiv.coe_det]
    have hcomp : ((b₂.equivFun.trans ((diag0Lin i0 (LinearEquiv.det L0)⁻¹).trans b₂.equivFun.symm)) : (Fin d → K) →ₗ[K] (Fin d → K)) =
        b₂.equivFun.symm.toLinearMap.comp ((diag0Lin i0 (LinearEquiv.det L0)⁻¹).toLinearMap.comp b₂.equivFun.toLinearMap) := rfl
    rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, ← LinearMap.det_comp]
    have hid : b₂.equivFun.symm.toLinearMap.comp b₂.equivFun.toLinearMap = LinearMap.id := by
      ext v; simp
    rw [hid, LinearMap.det_id, mul_one, ← LinearEquiv.coe_det]
    exact congrArg Units.val (det_diag0Lin i0 (LinearEquiv.det L0)⁻¹)
  refine ⟨L, by rw [map_mul, hDdet, inv_mul_cancel], fun i => ?_⟩
  change D (L0 (b₁ i)) = _
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.equiv_apply, Equiv.refl_apply,
    Module.Basis.unitsSMul_apply]
  split_ifs with h <;> simp [h, L0]

/-- Flag case (`isAnti = false`) of `flagE1_type1_basis`. -/
private theorem flagE1_type1_basis_flag {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    {x y : FlagGeom K d k false}
    (hU : x.1.1 = y.1.1) (hW : Module.finrank K (x.1.2 ⊓ y.1.2 : Submodule K (Fin d → K)) = d - k - 1) :
    ∃ (b : Module.Basis (Fin d) K (Fin d → K)),
      x.1.1 = Submodule.span K (Set.range fun i : Fin k => b ⟨i.1, by omega⟩) ∧
      x.1.2 = Submodule.span K (Set.range fun i : Fin (d - k) => b ⟨i.1, by omega⟩) ∧
      y.1.2 = Submodule.span K ((Set.range fun i : Fin (d - k - 1) => b ⟨i.1, by omega⟩) ∪
        {b ⟨d - k, by omega⟩}) := by
  classical
  set U := x.1.1; set W₁ := x.1.2; set W₂ := y.1.2
  have hUdim : Module.finrank K U = k := x.2.1
  have hW1dim : Module.finrank K W₁ = d - k := x.2.2.1
  have hW2dim : Module.finrank K W₂ = d - k := y.2.2.1
  have hsup_dim : Module.finrank K (W₁ ⊔ W₂ : Submodule K (Fin d → K)) = d - k + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hW1dim, hW2dim, hW] at this; omega
  have hUW1 : U ≤ W₁ := x.2.2.2
  have hUW2 : U ≤ W₂ := hU ▸ y.2.2.2
  have hUI : U ≤ W₁ ⊓ W₂ := le_inf hUW1 hUW2
  set I := W₁ ⊓ W₂
  let UinI : Submodule K I := U.comap I.subtype
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl UinI
  let IinW1 : Submodule K W₁ := I.comap W₁.subtype
  obtain ⟨C1, hC1⟩ := Submodule.exists_isCompl IinW1
  let IinW2 : Submodule K W₂ := I.comap W₂.subtype
  obtain ⟨C2, hC2⟩ := Submodule.exists_isCompl IinW2
  obtain ⟨C3, hC3⟩ := Submodule.exists_isCompl (W₁ ⊔ W₂)
  have hUinI_dim : Module.finrank K UinI = k := by
    have h1 := (Submodule.equivMapOfInjective I.subtype (Submodule.injective_subtype _) UinI).finrank_eq
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hUI] at h1; omega
  have hC0_dim : Module.finrank K C0 = d - 2 * k - 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq UinI C0
    rw [hC0.sup_eq_top, hC0.inf_eq_bot, finrank_top, finrank_bot, hUinI_dim, hW] at h1; omega
  have hIinW1_dim : Module.finrank K IinW1 = d - k - 1 := by
    have h1 := (Submodule.equivMapOfInjective W₁.subtype (Submodule.injective_subtype _) IinW1).finrank_eq
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 (inf_le_left : I ≤ W₁)] at h1
    exact h1.trans hW
  have hC1_dim : Module.finrank K C1 = 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq IinW1 C1
    rw [hC1.sup_eq_top, hC1.inf_eq_bot, finrank_top, finrank_bot, hIinW1_dim, hW1dim] at h1; omega
  have hIinW2_dim : Module.finrank K IinW2 = d - k - 1 := by
    have h1 := (Submodule.equivMapOfInjective W₂.subtype (Submodule.injective_subtype _) IinW2).finrank_eq
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 (inf_le_right : I ≤ W₂)] at h1
    exact h1.trans hW
  have hC2_dim : Module.finrank K C2 = 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq IinW2 C2
    rw [hC2.sup_eq_top, hC2.inf_eq_bot, finrank_top, finrank_bot, hIinW2_dim, hW2dim] at h1; omega
  have hC3_dim : Module.finrank K C3 = k - 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W₁ ⊔ W₂) C3
    rw [hC3.sup_eq_top, hC3.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hsup_dim] at h1
    omega
  obtain ⟨bU⟩ : Nonempty (Module.Basis (Fin k) K U) :=
    ⟨(Pi.basisFun K (Fin k)).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hUdim]))⟩
  obtain ⟨bC0⟩ : Nonempty (Module.Basis (Fin (d - 2 * k - 1)) K C0) := by
    let _ : Module.Free K C0 := Module.Free.of_divisionRing K C0
    exact ⟨(Pi.basisFun K (Fin (d - 2 * k - 1))).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hC0_dim]))⟩
  obtain ⟨bC1⟩ : Nonempty (Module.Basis (Fin 1) K C1) := by
    let _ : Module.Free K C1 := Module.Free.of_divisionRing K C1
    exact ⟨(Pi.basisFun K (Fin 1)).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hC1_dim]))⟩
  obtain ⟨bC2⟩ : Nonempty (Module.Basis (Fin 1) K C2) := by
    let _ : Module.Free K C2 := Module.Free.of_divisionRing K C2
    exact ⟨(Pi.basisFun K (Fin 1)).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hC2_dim]))⟩
  obtain ⟨bC3⟩ : Nonempty (Module.Basis (Fin (k - 1)) K C3) :=
    ⟨(Pi.basisFun K (Fin (k - 1))).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hC3_dim]))⟩
  let v : Fin d → Fin d → K := fun i =>
    if h0 : i.1 < k then (bU ⟨i.1, h0⟩).1
    else if h1 : i.1 < d - k - 1 then (bC0 ⟨i.1 - k, by omega⟩).1.1
    else if h2 : i.1 = d - k - 1 then (bC1 0).1.1
    else if h3 : i.1 = d - k then (bC2 0).1.1
    else (bC3 ⟨i.1 - (d - k + 1), by omega⟩).1
  have hspanU : Submodule.span K (Set.range fun i : Fin k => v ⟨i.1, by omega⟩) = U := by
    have h1 : (Set.range fun i : Fin k => v ⟨i.1, by omega⟩) = Set.range fun i : Fin k => (bU i).1 := by
      ext x; simp [v]
    rw [h1]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bU i).2
    · intro x hx
      have hx' : x = ∑ i : Fin k, bU.repr ⟨x, hx⟩ i • (bU i).1 := by
        conv_lhs => rw [show x = U.subtype ⟨x, hx⟩ from rfl, ← bU.sum_repr ⟨x, hx⟩]
        simp only [map_sum, map_smul]; rfl
      rw [hx']; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspanI : Submodule.span K (Set.range fun i : Fin (d - k - 1) => v ⟨i.1, by omega⟩) = I := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      dsimp only [v]
      by_cases h0 : i.1 < k
      · rw [dite_eq_left h0]; exact hUI (bU _).2
      · rw [dite_eq_right h0, dite_eq_left i.2]; exact (bC0 _).1.2
    · intro x hxI
      have hdec := Submodule.projection_add_projection_eq_self hC0 ⟨x, hxI⟩
      have h1 : (UinI.projectionOnto C0 hC0 ⟨x, hxI⟩).1.1 ∈ U := (UinI.projectionOnto C0 hC0 ⟨x, hxI⟩).2
      have hx_eq : x = (UinI.projectionOnto C0 hC0 ⟨x, hxI⟩).1.1 +
          (C0.projectionOnto UinI hC0.symm ⟨x, hxI⟩).1.1 := by
        have := congrArg Subtype.val hdec; exact this.symm
      rw [hx_eq]
      refine Submodule.add_mem _ ?_ ?_
      · have hsub : U ≤ Submodule.span K (Set.range fun i : Fin (d - k - 1) => v ⟨i.1, by omega⟩) := by
          rw [← hspanU]; apply Submodule.span_mono
          rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
        exact hsub h1
      · set y : C0 := C0.projectionOnto UinI hC0.symm ⟨x, hxI⟩
        have hy' : y.1.1 = ∑ i : Fin (d - 2 * k - 1), bC0.repr y i • (bC0 i).1.1 := by
          conv_lhs => rw [show y.1.1 = (I.subtype.comp C0.subtype) y from rfl, ← bC0.sum_repr y]
          simp only [map_sum, map_smul]; rfl
        rw [hy']; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨⟨k + i.1, by omega⟩, ?_⟩
        dsimp only [v]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 2; ext; simp
  have hv_dkm1 : v ⟨d - k - 1, by omega⟩ = (bC1 0).1.1 := by
    dsimp only [v]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
  have hv_dk : v ⟨d - k, by omega⟩ = (bC2 0).1.1 := by
    dsimp only [v]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]
  have hspanW1 : Submodule.span K (Set.range fun i : Fin (d - k) => v ⟨i.1, by omega⟩) = W₁ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      dsimp only [v]
      by_cases h0 : i.1 < k
      · rw [dite_eq_left h0]; exact hUW1 (bU _).2
      · by_cases h1 : i.1 < d - k - 1
        · rw [dite_eq_right h0, dite_eq_left h1]; exact (bC0 _).1.2.1
        · rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left (by omega)]; exact (bC1 0).1.2
    · intro x hxW1
      have hdec := Submodule.projection_add_projection_eq_self hC1 ⟨x, hxW1⟩
      have h1 : (IinW1.projectionOnto C1 hC1 ⟨x, hxW1⟩).1.1 ∈ I := (IinW1.projectionOnto C1 hC1 ⟨x, hxW1⟩).2
      set y : C1 := C1.projectionOnto IinW1 hC1.symm ⟨x, hxW1⟩
      have hx_eq : x = (IinW1.projectionOnto C1 hC1 ⟨x, hxW1⟩).1.1 + y.1.1 := by
        have := congrArg Subtype.val hdec; exact this.symm
      rw [hx_eq]; refine Submodule.add_mem _ ?_ ?_
      · have hsub : I ≤ Submodule.span K (Set.range fun i : Fin (d - k) => v ⟨i.1, by omega⟩) := by
          rw [← hspanI]; apply Submodule.span_mono
          rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
        exact hsub h1
      · have hy' : y.1.1 = bC1.repr y 0 • (bC1 0).1.1 := by
          conv_lhs => rw [show y.1.1 = (W₁.subtype.comp C1.subtype) y from rfl, ← bC1.sum_repr y]
          simp only [Fin.sum_univ_one, map_smul]; rfl
        rw [hy', ← hv_dkm1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d - k - 1, by omega⟩, rfl⟩)
  have hspanW2 : Submodule.span K ((Set.range fun i : Fin (d - k - 1) => v ⟨i.1, by omega⟩) ∪
      {v ⟨d - k, by omega⟩}) = W₂ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ (⟨i, rfl⟩ | rfl)
      · have : v ⟨i.1, by omega⟩ ∈ I := by rw [← hspanI]; exact Submodule.subset_span ⟨i, rfl⟩
        exact this.2
      · rw [hv_dk]; exact (bC2 0).1.2
    · intro x hxW2
      have hdec := Submodule.projection_add_projection_eq_self hC2 ⟨x, hxW2⟩
      have h1 : (IinW2.projectionOnto C2 hC2 ⟨x, hxW2⟩).1.1 ∈ I := (IinW2.projectionOnto C2 hC2 ⟨x, hxW2⟩).2
      set y : C2 := C2.projectionOnto IinW2 hC2.symm ⟨x, hxW2⟩
      have hx_eq : x = (IinW2.projectionOnto C2 hC2 ⟨x, hxW2⟩).1.1 + y.1.1 := by
        have := congrArg Subtype.val hdec; exact this.symm
      rw [hx_eq]; refine Submodule.add_mem _ ?_ ?_
      · exact (Submodule.span_mono Set.subset_union_left) (hspanI.symm ▸ h1)
      · have hy' : y.1.1 = bC2.repr y 0 • (bC2 0).1.1 := by
          conv_lhs => rw [show y.1.1 = (W₂.subtype.comp C2.subtype) y from rfl, ← bC2.sum_repr y]
          simp only [Fin.sum_univ_one, map_smul]; rfl
        rw [hy', ← hv_dk]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))
  have hspan_top : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hdec := Submodule.projection_add_projection_eq_self hC3 x
    have h1 : ((W₁ ⊔ W₂).projectionOnto C3 hC3 x).1 ∈ W₁ ⊔ W₂ := ((W₁ ⊔ W₂).projectionOnto C3 hC3 x).2
    set y : C3 := C3.projectionOnto (W₁ ⊔ W₂) hC3.symm x
    have hx_eq : x = ((W₁ ⊔ W₂).projectionOnto C3 hC3 x).1 + y.1 := hdec.symm
    rw [hx_eq]; refine Submodule.add_mem _ ?_ ?_
    · have hW12 : W₁ ⊔ W₂ ≤ Submodule.span K (Set.range v) := sup_le
        (hspanW1 ▸ Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
        (hspanW2 ▸ Submodule.span_mono (by rintro _ (⟨i, rfl⟩ | rfl) <;> exact ⟨_, rfl⟩))
      exact hW12 h1
    · have hy' : y.1 = ∑ i : Fin (k - 1), bC3.repr y i • (bC3 i).1 := by
        conv_lhs => rw [show y.1 = C3.subtype y from rfl, ← bC3.sum_repr y]
        simp only [map_sum, map_smul]; rfl
      rw [hy']; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hi_lt : d - k + 1 + i.1 < d := by have := i.2; clear *- hk h2k this; omega
      refine ⟨⟨d - k + 1 + i.1, hi_lt⟩, ?_⟩
      dsimp only [v]
      rw [dite_eq_right (by clear *- hk h2k; omega), dite_eq_right (by clear *- hk h2k; omega),
        dite_eq_right (by clear *- hk h2k; omega), dite_eq_right (by clear *- hk h2k; omega)]
      have hi_eq : (⟨d - k + 1 + i.1 - (d - k + 1), by have := i.2; clear *- hk h2k this; omega⟩ : Fin (k - 1)) = i :=
        Fin.ext (by dsimp only; clear *- hk h2k; omega)
      rw [hi_eq]
  let b := basisOfTopLeSpanOfCardEqFinrank v (by rw [hspan_top]) (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hb : ∀ i, b i = v i := fun i => by simp [b]
  refine ⟨b, ?_⟩
  simp only [hb]
  exact ⟨hspanU.symm, hspanW1.symm, hspanW2.symm⟩

/-- Antiflag case (`isAnti = true`) of `flagE1_type1_basis`. -/
private theorem flagE1_type1_basis_anti {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    {x y : FlagGeom K d k true}
    (hU : x.1.1 = y.1.1) (hW : Module.finrank K (x.1.2 ⊓ y.1.2 : Submodule K (Fin d → K)) = d - k - 1) :
    ∃ (b : Module.Basis (Fin d) K (Fin d → K)),
      x.1.1 = Submodule.span K (Set.range fun i : Fin k => b ⟨d - k + i.1, by omega⟩) ∧
      x.1.2 = Submodule.span K (Set.range fun i : Fin (d - k) => b ⟨i.1, by omega⟩) ∧
      y.1.2 = Submodule.span K ((Set.range fun i : Fin (d - k - 1) => b ⟨i.1, by omega⟩) ∪
        {b ⟨d - k, by omega⟩ - b ⟨d - k - 1, by omega⟩}) := by
  classical
  set U := x.1.1; set W₁ := x.1.2; set W₂ := y.1.2
  have hUdim : Module.finrank K U = k := x.2.1
  have hW1dim : Module.finrank K W₁ = d - k := x.2.2.1
  have hW2dim : Module.finrank K W₂ = d - k := y.2.2.1
  have hsup_dim : Module.finrank K (W₁ ⊔ W₂ : Submodule K (Fin d → K)) = d - k + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hW1dim, hW2dim, hW] at this; omega
  have hUW1 : U ⊓ W₁ = ⊥ := x.2.2.2
  have hUW2 : U ⊓ W₂ = ⊥ := hU ▸ y.2.2.2
  have hUW12_sup : U ⊔ (W₁ ⊔ W₂) = ⊤ := by
    have h1 : U ⊔ W₁ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have := Submodule.finrank_sup_add_finrank_inf_eq U W₁
      rw [hUW1, finrank_bot, add_zero, hUdim, hW1dim] at this
      rw [Module.finrank_fin_fun]; omega)
    exact eq_top_iff.2 (h1 ▸ sup_le_sup_left le_sup_left U)
  have hUW12_dim : Module.finrank K (U ⊓ (W₁ ⊔ W₂) : Submodule K (Fin d → K)) = 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq U (W₁ ⊔ W₂)
    rw [hUW12_sup, finrank_top, Module.finrank_fin_fun, hUdim, hsup_dim] at this; omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ : ∃ u₀ ∈ U ⊓ (W₁ ⊔ W₂), u₀ ≠ 0 := by
    by_contra h; push Not at h
    rw [(Submodule.eq_bot_iff _).2 h, finrank_bot] at hUW12_dim; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hu₀_eq⟩ := Submodule.mem_sup.1 hu₀_mem.2
  have hw1_notI : w₁ ∉ W₁ ⊓ W₂ := fun h => hu₀_ne (by
    have : u₀ ∈ U ⊓ W₂ := ⟨hu₀_mem.1, hu₀_eq ▸ W₂.add_mem h.2 hw₂⟩
    rwa [hUW2, Submodule.mem_bot] at this)
  have hw2_notI : w₂ ∉ W₁ ⊓ W₂ := fun h => hu₀_ne (by
    have : u₀ ∈ U ⊓ W₁ := ⟨hu₀_mem.1, hu₀_eq ▸ W₁.add_mem hw₁ h.1⟩
    rwa [hUW1, Submodule.mem_bot] at this)
  set I := W₁ ⊓ W₂
  let bI : Module.Basis (Fin (d - k - 1)) K I :=
    (Pi.basisFun K (Fin (d - k - 1))).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hW]))
  let U0 : Submodule K U := K ∙ (⟨u₀, hu₀_mem.1⟩ : U)
  obtain ⟨Urest, hUrest⟩ := Submodule.exists_isCompl U0
  have hUrest_dim : Module.finrank K Urest = k - 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U0 Urest
    rw [hUrest.sup_eq_top, hUrest.inf_eq_bot, finrank_top, finrank_bot, hUdim,
      finrank_span_singleton (fun h => hu₀_ne (congrArg Subtype.val h))] at h1; omega
  let _ : Module.Free K Urest := Module.Free.of_divisionRing K Urest
  let bUr : Module.Basis (Fin (k - 1)) K Urest :=
    (Pi.basisFun K (Fin (k - 1))).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hUrest_dim]))
  let v : Fin d → Fin d → K := fun i =>
    if h0 : i.1 < d - k - 1 then (bI ⟨i.1, h0⟩).1
    else if h1 : i.1 = d - k - 1 then w₁
    else if h2 : i.1 = d - k then u₀
    else (bUr ⟨i.1 - (d - k + 1), by omega⟩).1.1
  have hspanI : Submodule.span K (Set.range fun i : Fin (d - k - 1) => v ⟨i.1, by omega⟩) = I := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; simp [v, i.2]
    · intro x hxI
      have hx' : x = ∑ i : Fin (d - k - 1), bI.repr ⟨x, hxI⟩ i • (bI i).1 := by
        conv_lhs => rw [show x = I.subtype ⟨x, hxI⟩ from rfl, ← bI.sum_repr ⟨x, hxI⟩]
        simp only [map_sum, map_smul]; rfl
      rw [hx']; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨i, ?_⟩; simp [v, i.2]
  have hspanW1 : Submodule.span K (Set.range fun i : Fin (d - k) => v ⟨i.1, by omega⟩) = W₁ := by
    have hle : Submodule.span K (Set.range fun i : Fin (d - k) => v ⟨i.1, by omega⟩) ≤ W₁ := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      dsimp only [v]
      by_cases h0 : i.1 < d - k - 1
      · rw [dite_eq_left h0]; exact (bI _).2.1
      · rw [dite_eq_right h0, dite_eq_left (by omega)]; exact hw₁
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hI_lt : I < Submodule.span K (Set.range fun i : Fin (d - k) => v ⟨i.1, by omega⟩) := by
      refine lt_of_le_of_ne ?_ fun heq => hw1_notI ?_
      · rw [← hspanI]; apply Submodule.span_mono; rintro _ ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩
      · rw [heq]; refine Submodule.subset_span ⟨⟨d - k - 1, by omega⟩, ?_⟩
        dsimp only [v]; rw [dite_eq_right (by omega), dite_eq_left rfl]
    have hgt := Submodule.finrank_lt_finrank_of_lt hI_lt
    have hle_d := Submodule.finrank_mono hle
    omega
  have hspanW2 : Submodule.span K ((Set.range fun i : Fin (d - k - 1) => v ⟨i.1, by omega⟩) ∪
      {v ⟨d - k, by omega⟩ - v ⟨d - k - 1, by omega⟩}) = W₂ := by
    have hdiff_eq : v ⟨d - k, by omega⟩ - v ⟨d - k - 1, by omega⟩ = w₂ := by
      dsimp only [v]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl,
        dite_eq_right (by omega), dite_eq_left rfl, ← hu₀_eq]
      abel
    rw [hdiff_eq]
    have hle : Submodule.span K ((Set.range fun i : Fin (d - k - 1) => v ⟨i.1, by omega⟩) ∪ {w₂}) ≤ W₂ := by
      rw [Submodule.span_le]; rintro _ (⟨i, rfl⟩ | rfl)
      · have : v ⟨i.1, by omega⟩ ∈ I := by rw [← hspanI]; exact Submodule.subset_span ⟨i, rfl⟩
        exact this.2
      · exact hw₂
    apply Submodule.eq_of_le_of_finrank_eq hle
    have hI_lt : I < Submodule.span K ((Set.range fun i : Fin (d - k - 1) => v ⟨i.1, by omega⟩) ∪ {w₂}) := by
      refine lt_of_le_of_ne (hspanI ▸ Submodule.span_mono Set.subset_union_left) fun heq => hw2_notI ?_
      rw [heq]; exact Submodule.subset_span (Or.inr rfl)
    have hgt := Submodule.finrank_lt_finrank_of_lt hI_lt
    have hle_d := Submodule.finrank_mono hle
    omega
  have hspanU : Submodule.span K (Set.range fun i : Fin k => v ⟨d - k + i.1, by omega⟩) = U := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      dsimp only [v]
      by_cases h2 : d - k + i.1 = d - k
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2]; exact hu₀_mem.1
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right h2]; exact (bUr _).1.2
    · intro x hxU
      have hdec := Submodule.projection_add_projection_eq_self hUrest ⟨x, hxU⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (U0.projectionOnto Urest hUrest ⟨x, hxU⟩).2
      set y : Urest := Urest.projectionOnto U0 hUrest.symm ⟨x, hxU⟩
      have hx_eq : x = c • u₀ + y.1.1 := by
        have h1 : (U0.projectionOnto Urest hUrest ⟨x, hxU⟩).1.1 + y.1.1 = x := congrArg Subtype.val hdec
        have h2 : c • u₀ = (U0.projectionOnto Urest hUrest ⟨x, hxU⟩).1.1 := congrArg Subtype.val hc
        rw [← h1, h2]
      rw [hx_eq]; refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, ?_⟩)
        dsimp only [v]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      · have hy' : y.1.1 = ∑ i : Fin (k - 1), bUr.repr y i • (bUr i).1.1 := by
          conv_lhs => rw [show y.1.1 = (U.subtype.comp Urest.subtype) y from rfl, ← bUr.sum_repr y]
          simp only [map_sum, map_smul]; rfl
        rw [hy']; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨⟨i.1 + 1, by have := i.2; clear *- hk h2k this; omega⟩, ?_⟩
        dsimp only [v]
        rw [dite_eq_right (by clear *- hk h2k; omega), dite_eq_right (by clear *- hk h2k; omega),
          dite_eq_right (by clear *- hk h2k; omega)]
        have hi_eq : (⟨d - k + (i.1 + 1) - (d - k + 1), by have := i.2; clear *- hk h2k this; omega⟩ : Fin (k - 1)) = i :=
          Fin.ext (by dsimp only; clear *- hk h2k; omega)
        rw [hi_eq]
  have hspan_top : Submodule.span K (Set.range v) = ⊤ := by
    have hUW1_top : U ⊔ W₁ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have := Submodule.finrank_sup_add_finrank_inf_eq U W₁
      rw [hUW1, finrank_bot, add_zero, hUdim, hW1dim] at this
      rw [Module.finrank_fin_fun]; omega)
    rw [eq_top_iff, ← hUW1_top]
    exact sup_le
      (hspanU ▸ Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
      (hspanW1 ▸ Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩))
  let b := basisOfTopLeSpanOfCardEqFinrank v (by rw [hspan_top]) (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hb : ∀ i, b i = v i := fun i => by simp [b]
  refine ⟨b, ?_⟩
  simp only [hb]
  exact ⟨hspanU.symm, hspanW1.symm, hspanW2.symm⟩

/-- Any Type-1 `E₁` pair `((U, W₁), (U, W₂))` admits an adapted basis of `Fin d → K` from which
`U, W₁, W₂` are canonically recovered and where basis vector `0` can be rescaled freely. -/
private theorem flagE1_type1_basis {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    (isAnti : Bool) {x y : FlagGeom K d k isAnti}
    (hU : x.1.1 = y.1.1) (hW : Module.finrank K (x.1.2 ⊓ y.1.2 : Submodule K (Fin d → K)) = d - k - 1) :
    ∃ (b : Module.Basis (Fin d) K (Fin d → K)),
      if isAnti then
        x.1.1 = Submodule.span K (Set.range fun i : Fin k => b ⟨d - k + i.1, by omega⟩) ∧
        x.1.2 = Submodule.span K (Set.range fun i : Fin (d - k) => b ⟨i.1, by omega⟩) ∧
        y.1.2 = Submodule.span K ((Set.range fun i : Fin (d - k - 1) => b ⟨i.1, by omega⟩) ∪
          {b ⟨d - k, by omega⟩ - b ⟨d - k - 1, by omega⟩})
      else
        x.1.1 = Submodule.span K (Set.range fun i : Fin k => b ⟨i.1, by omega⟩) ∧
        x.1.2 = Submodule.span K (Set.range fun i : Fin (d - k) => b ⟨i.1, by omega⟩) ∧
        y.1.2 = Submodule.span K ((Set.range fun i : Fin (d - k - 1) => b ⟨i.1, by omega⟩) ∪
          {b ⟨d - k, by omega⟩}) := by
  cases isAnti
  · exact flagE1_type1_basis_flag hk h2k hU hW
  · exact flagE1_type1_basis_anti hk h2k hU hW

/-- `FlagPSL` acts transitively on Type-1 `E₁` pairs (`U₁ = U₂ ∧ dim(W₁ ∩ W₂) = d - k - 1`). -/
theorem flagPSL_trans_type1 {K : Type*} [Field K] {d k : ℕ} [NeZero d]
    (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool)
    {x₁ y₁ x₂ y₂ : FlagGeom K d k isAnti}
    (h1U : x₁.1.1 = y₁.1.1) (h1W : Module.finrank K (x₁.1.2 ⊓ y₁.1.2 : Submodule K (Fin d → K)) = d - k - 1)
    (h2U : x₂.1.1 = y₂.1.1) (h2W : Module.finrank K (x₂.1.2 ⊓ y₂.1.2 : Submodule K (Fin d → K)) = d - k - 1) :
    ∃ g ∈ FlagPSL K d k isAnti, g x₁ = x₂ ∧ g y₁ = y₂ := by
  obtain ⟨b₁, hb₁⟩ := flagE1_type1_basis hk h2k isAnti h1U h1W
  obtain ⟨b₂, hb₂⟩ := flagE1_type1_basis hk h2k isAnti h2U h2W
  obtain ⟨L, hLdet, hLb⟩ := exists_sl_of_basis b₁ b₂ ⟨0, by omega⟩
  let gG : GammaL K (Fin d → K) := ⟨linearToPerm K _ L, GLV_le_GammaL K _ ⟨L, rfl⟩⟩
  have hgSL : (gG : Perm (Fin d → K)) ∈ SLV K (Fin d → K) := ⟨L, hLdet, rfl⟩
  have hmap_span : ∀ (S : Set (Fin d → K)),
      mapSubmodule gG (Submodule.span K S) = Submodule.span K (L '' S) := fun S => by
    have : mapSubmodule gG (Submodule.span K S) = Submodule.map L.toLinearMap (Submodule.span K S) := by
      ext z; simp only [mem_mapSubmodule, Submodule.mem_map]; rfl
    rw [this, Submodule.map_span]; rfl
  have hsc_range : ∀ {m : ℕ} (f : Fin m → Fin d),
      Submodule.span K (L '' Set.range (fun i : Fin m => b₁ (f i))) =
        Submodule.span K (Set.range fun i : Fin m => b₂ (f i)) := fun f => by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hLb]; split_ifs
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · exact Submodule.subset_span ⟨i, rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      by_cases hi : f i = ⟨0, by omega⟩
      · have h1 := hLb (f i); rw [ite_eq_left hi] at h1
        have h2 : b₂ (f i) = (LinearEquiv.det (b₁.equiv b₂ (Equiv.refl _)) : K) • L (b₁ (f i)) := by
          rw [h1, Units.smul_def, smul_smul, Units.mul_inv, one_smul]
        dsimp only; rw [h2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
      · have h1 := hLb (f i); rw [ite_eq_right hi] at h1
        dsimp only; rw [← h1]; exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨flagGammaLHom K d k isAnti gG, ⟨gG, hgSL, rfl⟩, ?_, ?_⟩
  · cases isAnti <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂
    · apply Subtype.ext; apply Prod.ext
      · change mapSubmodule gG x₁.1.1 = x₂.1.1; rw [hb₁.1, hb₂.1, hmap_span, hsc_range]
      · change mapSubmodule gG x₁.1.2 = x₂.1.2; rw [hb₁.2.1, hb₂.2.1, hmap_span, hsc_range]
    · apply Subtype.ext; apply Prod.ext
      · change mapSubmodule gG x₁.1.1 = x₂.1.1; rw [hb₁.1, hb₂.1, hmap_span, hsc_range]
      · change mapSubmodule gG x₁.1.2 = x₂.1.2; rw [hb₁.2.1, hb₂.2.1, hmap_span, hsc_range]
  · cases isAnti <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb₁ hb₂
    · apply Subtype.ext; apply Prod.ext
      · change mapSubmodule gG y₁.1.1 = y₂.1.1; rw [← h1U, ← h2U, hb₁.1, hb₂.1, hmap_span, hsc_range]
      · change mapSubmodule gG y₁.1.2 = y₂.1.2
        rw [hb₁.2.2, hb₂.2.2, hmap_span, Set.image_union, Set.image_singleton, Submodule.span_union,
          Submodule.span_union, hsc_range]
        have h0 : (⟨d - k, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [hLb, ite_eq_right h0]
    · apply Subtype.ext; apply Prod.ext
      · change mapSubmodule gG y₁.1.1 = y₂.1.1; rw [← h1U, ← h2U, hb₁.1, hb₂.1, hmap_span, hsc_range]
      · change mapSubmodule gG y₁.1.2 = y₂.1.2
        rw [hb₁.2.2, hb₂.2.2, hmap_span, Set.image_union, Set.image_singleton, Submodule.span_union,
          Submodule.span_union, hsc_range]
        have h0a : (⟨d - k, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have h0b : (⟨d - k - 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        rw [map_sub, hLb, ite_eq_right h0a, hLb, ite_eq_right h0b]

/-- Any `G` with `FlagPSL ≤ G ≤ FlagPGammaLGamma` and `G ≰ FlagPGammaL` acts transitively on `flagE1Rel`. -/
theorem flagE1Rel_trans {K : Type*} [Field K] {d k : ℕ} [NeZero d]
    (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool)
    (G : Subgroup (Perm (FlagGeom K d k isAnti)))
    (hS : FlagPSL K d k isAnti ≤ G)
    (hA : G ≤ FlagPGammaLGamma K d k (by omega) isAnti)
    (hN : ¬ G ≤ FlagPGammaL K d k isAnti)
    {x₁ y₁ x₂ y₂ : FlagGeom K d k isAnti} (h1 : flagE1Rel x₁ y₁) (h2 : flagE1Rel x₂ y₂) :
    ∃ g ∈ G, g x₁ = x₂ ∧ g y₁ = y₂ := by
  have hdual_ex : ∃ γ ∈ G, ∀ u v : FlagGeom K d k isAnti,
      (u.1.2 = v.1.2 ∧ Module.finrank K (u.1.1 ⊓ v.1.1 : Submodule K (Fin d → K)) = k - 1) →
      (γ u).1.1 = (γ v).1.1 ∧
        Module.finrank K ((γ u).1.2 ⊓ (γ v).1.2 : Submodule K (Fin d → K)) = d - k - 1 := by
    have hnot : ∃ γ ∈ G, γ ∉ FlagPGammaL K d k isAnti := by
      by_contra h; push Not at h; exact hN h
    obtain ⟨γ, hγG, hγN⟩ := hnot
    rcases (mem_FlagPGammaLGamma_iff (by omega) isAnti).1 (hA hγG) with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact absurd ⟨g, rfl⟩ hγN
    · refine ⟨flagGammaLHom K d k isAnti g * flagDual K (by omega) isAnti, hγG, fun u v ⟨hW, hU⟩ => ?_⟩
      have hinf : ∀ A B : Submodule K (Fin d → K),
          mapSubmodule g A ⊓ mapSubmodule g B = mapSubmodule g (A ⊓ B) := fun A B => by
        ext z; simp only [Submodule.mem_inf, mem_mapSubmodule]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩; exact ⟨a, ⟨ha, (g : Perm (Fin d → K)).injective hab ▸ hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      refine ⟨by change mapSubmodule g (dotPerp u.1.2) = mapSubmodule g (dotPerp v.1.2); rw [hW], ?_⟩
      change Module.finrank K (mapSubmodule g (dotPerp u.1.1) ⊓ mapSubmodule g (dotPerp v.1.1) : Submodule K (Fin d → K)) = d - k - 1
      rw [(LinearEquiv.ofEq _ _ (hinf (dotPerp u.1.1) (dotPerp v.1.1))).finrank_eq, finrank_mapSubmodule]
      have hdim := finrank_dotPerp_inf u.1.1 v.1.1
      rw [u.2.1, v.2.1, hU] at hdim
      omega
  obtain ⟨γ, hγG, hγ⟩ := hdual_ex
  have hto1 : ∀ u v : FlagGeom K d k isAnti, flagE1Rel u v →
      ∃ a ∈ G, (a u).1.1 = (a v).1.1 ∧
        Module.finrank K ((a u).1.2 ⊓ (a v).1.2 : Submodule K (Fin d → K)) = d - k - 1 := by
    intro u v huv
    rcases huv with ⟨hU, hW⟩ | ⟨hW, hU⟩
    · exact ⟨1, G.one_mem, hU, hW⟩
    · exact ⟨γ, hγG, hγ u v ⟨hW, hU⟩⟩
  obtain ⟨a₁, ha₁G, h1U, h1W⟩ := hto1 x₁ y₁ h1
  obtain ⟨a₂, ha₂G, h2U, h2W⟩ := hto1 x₂ y₂ h2
  obtain ⟨s, hsS, hsx, hsy⟩ := flagPSL_trans_type1 hk h2k isAnti h1U h1W h2U h2W
  refine ⟨a₂⁻¹ * s * a₁, G.mul_mem (G.mul_mem (G.inv_mem ha₂G) (hS hsS)) ha₁G, ?_, ?_⟩
  · simp [hsx]
  · simp [hsy]

/-- Nonemptiness of the `C_U(u)` neighborhood slice in `E₁`. -/
private theorem flagE1_CU_nonempty {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    (isAnti : Bool) (u : FlagGeom K d k isAnti) :
    ∃ x : FlagGeom K d k isAnti, x.1.1 = u.1.1 ∧
      Module.finrank K (u.1.2 ⊓ x.1.2 : Submodule K (Fin d → K)) = d - k - 1 := by
  classical
  set U := u.1.1; set W := u.1.2
  cases isAnti
  · have hUW : U ≤ W := u.2.2.2
    let UinW : Submodule K W := U.comap W.subtype
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl UinW
    have hUinW_dim : Module.finrank K UinW = k := by
      have h1 := (Submodule.equivMapOfInjective W.subtype (Submodule.injective_subtype _) UinW).finrank_eq
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hUW] at h1
      have hu1 : Module.finrank K U = k := u.2.1
      rw [hu1] at h1; exact h1
    have hC_dim : Module.finrank K C = d - 2 * k := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq UinW C
      rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, hUinW_dim, u.2.2.1] at h1; omega
    let _ : Module.Free K C := Module.Free.of_divisionRing K C
    let bC : Module.Basis (Fin (d - 2 * k)) K C :=
      (Pi.basisFun K (Fin (d - 2 * k))).map (LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hC_dim]))
    let R : Submodule K C := Submodule.span K (Set.range fun j : Fin (d - 2 * k - 1) => bC ⟨j.1 + 1, by omega⟩)
    have hR_dim : Module.finrank K R = d - 2 * k - 1 := by
      have hli : LinearIndependent K (fun j : Fin (d - 2 * k - 1) => bC ⟨j.1 + 1, by omega⟩) :=
        bC.linearIndependent.comp (fun j : Fin (d - 2 * k - 1) => (⟨j.1 + 1, by omega⟩ : Fin (d - 2 * k)))
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    let Hw : Submodule K (Fin d → K) :=
      Submodule.map W.subtype (UinW ⊔ Submodule.map C.subtype R)
    have hHw_le : Hw ≤ W := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have hHw_dim : Module.finrank K Hw = d - k - 1 := by
      have h1 := (Submodule.equivMapOfInjective W.subtype (Submodule.injective_subtype _)
        (UinW ⊔ Submodule.map C.subtype R)).finrank_eq
      dsimp only [Hw]; rw [← h1]
      have hinf : UinW ⊓ Submodule.map C.subtype R = ⊥ :=
        le_bot_iff.1 ((inf_le_inf_left UinW (by rintro _ ⟨r, _, rfl⟩; exact r.2)).trans hC.inf_eq_bot.le)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq UinW (Submodule.map C.subtype R)
      have h3 := (Submodule.equivMapOfInjective C.subtype (Submodule.injective_subtype _) R).finrank_eq
      rw [hinf, finrank_bot, add_zero, hUinW_dim, ← h3, hR_dim] at h2; omega
    have hU_le_Hw : U ≤ Hw := fun x hx =>
      ⟨⟨x, hUW hx⟩, Submodule.mem_sup_left hx, rfl⟩
    have hW_ne_top : W ≠ ⊤ := fun htop => by
      have hWdim : Module.finrank K W = d - k := u.2.2.1
      rw [htop, finrank_top, Module.finrank_fin_fun] at hWdim; omega
    obtain ⟨z, hzW⟩ : ∃ z : Fin d → K, z ∉ W := by
      by_contra h; push Not at h; exact hW_ne_top (Submodule.eq_top_iff'.2 h)
    have hz0 : z ≠ 0 := fun h => hzW (h ▸ W.zero_mem)
    let W' := Hw ⊔ (K ∙ z)
    have hinf0 : Hw ⊓ (K ∙ z) = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨hxH, hxZ⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxZ
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ (hHw_le hxH)) hzW
    have hW'_dim : Module.finrank K W' = d - k := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Hw (K ∙ z)
      rw [hinf0, finrank_bot, add_zero, hHw_dim, finrank_span_singleton hz0] at h1
      dsimp only [W']; omega
    have hWW' : W ⊓ W' = Hw := by
      apply le_antisymm
      · rintro x ⟨hxW, hxW'⟩
        obtain ⟨h, hh, _, hz', rfl⟩ := Submodule.mem_sup.1 hxW'
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
        have hcz : c • z ∈ W := by simpa using W.sub_mem hxW (hHw_le hh)
        by_cases hc : c = 0
        · simpa [hc] using hh
        · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ hcz) hzW
      · exact le_inf hHw_le le_sup_left
    exact ⟨⟨(U, W'), u.2.1, hW'_dim, hU_le_Hw.trans le_sup_left⟩, rfl, by rw [hWW', hHw_dim]⟩
  · -- Antiflag: pick any hyperplane `Hw ⊂ W` (`dim = d - k - 1`), pick `u₀ ∈ U \ {0}`, `w₀ ∈ W \ Hw`,
    -- set `W' = Hw ⊕ ⟨w₀ + u₀⟩`!
    have hWpos : 0 < Module.finrank K W := by rw [u.2.2.1]; omega
    have hUpos : 0 < Module.finrank K U := by rw [u.2.1]; omega
    let bW := Module.finBasis K W; let bU := Module.finBasis K U
    let w0 : W := bW ⟨0, hWpos⟩
    have hw0_ne : w0 ≠ 0 := bW.ne_zero ⟨0, hWpos⟩
    obtain ⟨R, hR⟩ := Submodule.exists_isCompl (K ∙ w0 : Submodule K W)
    let Hw : Submodule K (Fin d → K) := Submodule.map W.subtype R
    have hHw_le : Hw ≤ W := by rintro _ ⟨r, _, rfl⟩; exact r.2
    have hHw_dim : Module.finrank K Hw = d - k - 1 := by
      have h1 := (Submodule.equivMapOfInjective W.subtype (Submodule.injective_subtype _) R).finrank_eq
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ w0) R
      rw [hR.sup_eq_top, hR.inf_eq_bot, finrank_top, finrank_bot, finrank_span_singleton hw0_ne, u.2.2.1] at h2
      dsimp only [Hw]; rw [← h1]; omega
    let u0 : Fin d → K := (bU ⟨0, hUpos⟩).1
    have hu0_ne : u0 ≠ 0 := fun h => bU.ne_zero ⟨0, hUpos⟩ (Subtype.ext h)
    have hu0_notW : u0 ∉ W := fun h => hu0_ne (by
      have : u0 ∈ U ⊓ W := ⟨(bU _).2, h⟩; rwa [u.2.2.2, Submodule.mem_bot] at this)
    let z := w0.1 + u0
    have hz_notW : z ∉ W := fun h => hu0_notW (by simpa [z] using W.sub_mem h w0.2)
    have hz_notUHw : z ∉ U ⊔ Hw := fun h => by
      obtain ⟨u', hu', h', hh', heq⟩ := Submodule.mem_sup.1 h
      have hw_in_Hw : w0.1 - h' ∈ U ⊓ W := by
        refine ⟨?_, W.sub_mem w0.2 (hHw_le hh')⟩
        have : w0.1 - h' = u' - u0 := by
          have := congrArg (· - h' - u0) heq; dsimp only [z] at this; abel_nf at this ⊢; exact this.symm
        rw [this]; exact U.sub_mem hu' (bU _).2
      rw [u.2.2.2, Submodule.mem_bot, sub_eq_zero] at hw_in_Hw
      obtain ⟨r, hr, hreq⟩ := hw_in_Hw ▸ hh'
      have hr0 : w0 ∈ (K ∙ w0) ⊓ R := ⟨Submodule.mem_span_singleton_self _, Subtype.ext hreq.symm ▸ hr⟩
      rw [hR.inf_eq_bot, Submodule.mem_bot] at hr0; exact hw0_ne hr0
    have hz0 : z ≠ 0 := fun h => hz_notW (h ▸ W.zero_mem)
    let W' := Hw ⊔ (K ∙ z)
    have hinf0 : Hw ⊓ (K ∙ z) = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨hxH, hxZ⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxZ
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ (hHw_le hxH)) hz_notW
    have hW'_dim : Module.finrank K W' = d - k := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq Hw (K ∙ z)
      rw [hinf0, finrank_bot, add_zero, hHw_dim, finrank_span_singleton hz0] at h1
      dsimp only [W']; omega
    have hUW' : U ⊓ W' = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro x ⟨hxU, hxW'⟩
      obtain ⟨h, hh, _, hz', rfl⟩ := Submodule.mem_sup.1 hxW'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
      by_cases hc : c = 0
      · rw [hc, zero_smul, add_zero] at hxU ⊢
        have : h ∈ U ⊓ W := ⟨hxU, hHw_le hh⟩; rwa [u.2.2.2, Submodule.mem_bot] at this
      · exfalso; apply hz_notUHw
        have h1 : z = c⁻¹ • (h + c • z) + (-(c⁻¹)) • h := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_smul, add_comm (c⁻¹ • h), add_assoc, add_neg_cancel, add_zero]
        rw [h1]; exact Submodule.add_mem _ (Submodule.mem_sup_left (U.smul_mem _ hxU))
          (Submodule.mem_sup_right (Hw.smul_mem _ hh))
    have hWW' : W ⊓ W' = Hw := by
      apply le_antisymm
      · rintro x ⟨hxW, hxW'⟩
        obtain ⟨h, hh, _, hz', rfl⟩ := Submodule.mem_sup.1 hxW'
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
        have hcz : c • z ∈ W := by simpa using W.sub_mem hxW (hHw_le hh)
        by_cases hc : c = 0
        · simpa [hc] using hh
        · exact absurd (by simpa [hc] using W.smul_mem c⁻¹ hcz) hz_notW
      · exact le_inf hHw_le le_sup_left
    exact ⟨⟨(U, W'), u.2.1, hW'_dim, hUW'⟩, rfl, by rw [hWW', hHw_dim]⟩

/-- Diameter `≤ 2` of the `C_U(u)` neighborhood slice in `E₁`. -/
private theorem flagE1_CU_diam2 {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    (isAnti : Bool) (u x y : FlagGeom K d k isAnti)
    (hxU : x.1.1 = u.1.1) (hxW : Module.finrank K (u.1.2 ⊓ x.1.2 : Submodule K (Fin d → K)) = d - k - 1)
    (hyU : y.1.1 = u.1.1) (hyW : Module.finrank K (u.1.2 ⊓ y.1.2 : Submodule K (Fin d → K)) = d - k - 1) :
    x = y ∨ flagE1Rel x y ∨
      ∃ z : FlagGeom K d k isAnti, z.1.1 = u.1.1 ∧
        Module.finrank K (u.1.2 ⊓ z.1.2 : Submodule K (Fin d → K)) = d - k - 1 ∧
        flagE1Rel x z ∧ flagE1Rel z y := by
  classical
  by_cases hxy : x = y
  · exact Or.inl hxy
  · set I₁ := u.1.2 ⊓ x.1.2; set I₂ := u.1.2 ⊓ y.1.2
    by_cases h12 : Module.finrank K (x.1.2 ⊓ y.1.2 : Submodule K (Fin d → K)) = d - k - 1
    · exact Or.inr (Or.inl (Or.inl ⟨hxU.trans hyU.symm, h12⟩))
    · have hI12_ne : I₁ ≠ I₂ := fun heq => by
        have hle : I₁ ≤ x.1.2 ⊓ y.1.2 := le_inf inf_le_right (heq ▸ inf_le_right)
        have hle1 : Module.finrank K I₁ ≤ Module.finrank K (x.1.2 ⊓ y.1.2 : Submodule K (Fin d → K)) :=
          Submodule.finrank_mono hle
        have hle2 : Module.finrank K (x.1.2 ⊓ y.1.2 : Submodule K (Fin d → K)) ≤ d - k := by
          simpa [x.2.2.1] using Submodule.finrank_mono (inf_le_left : x.1.2 ⊓ y.1.2 ≤ x.1.2)
        have hneW : x.1.2 ≠ y.1.2 := fun hW => hxy (Subtype.ext (Prod.ext (hxU.trans hyU.symm) hW))
        have hlt : x.1.2 ⊓ y.1.2 < x.1.2 := lt_of_le_of_ne inf_le_left fun h => hneW
          (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by rw [x.2.2.1, y.2.2.1]))
        have hlt_d := Submodule.finrank_lt_finrank_of_lt hlt
        rw [x.2.2.1] at hlt_d; omega
      have hI12_dim : Module.finrank K (I₁ ⊓ I₂ : Submodule K (Fin d → K)) = d - k - 2 := by
        have hsup : I₁ ⊔ I₂ = u.1.2 := by
          have hle : I₁ ⊔ I₂ ≤ u.1.2 := sup_le inf_le_left inf_le_left
          have hlt : I₁ < I₁ ⊔ I₂ := lt_of_le_of_ne le_sup_left fun h => hI12_ne
            (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [hxW, hyW])).symm
          have h1 := Submodule.finrank_lt_finrank_of_lt hlt
          have h2 := Submodule.finrank_mono hle
          exact Submodule.eq_of_le_of_finrank_eq hle (by rw [u.2.2.1] at h2 ⊢; omega)
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq I₁ I₂
        rw [hsup, u.2.2.1, hxW, hyW] at h1; omega
      -- Pick `a₂ ∈ y.1.2 \ I₂` (for antiflag, ensuring `a₂ ∉ u.1.1 ⊔ I₁`)
      have ha2_ex : ∃ a₂ ∈ y.1.2, a₂ ∉ u.1.2 ∧ (isAnti = true → a₂ ∉ u.1.1 ⊔ I₁) := by
        have hI2_lt : I₂ < y.1.2 := lt_of_le_of_ne inf_le_right fun h => by
          have := congrArg (fun S : Submodule K (Fin d → K) => Module.finrank K S) h
          rw [hyW, y.2.2.1] at this; omega
        obtain ⟨a, ha_y, ha_notI2⟩ : ∃ a ∈ y.1.2, a ∉ I₂ := by
          by_contra h; push Not at h; exact hI2_lt.ne (le_antisymm hI2_lt.le h)
        have ha_notW : a ∉ u.1.2 := fun h => ha_notI2 ⟨h, ha_y⟩
        cases isAnti
        · exact ⟨a, ha_y, ha_notW, by simp⟩
        · by_cases ha_ok : a ∉ u.1.1 ⊔ I₁
          · exact ⟨a, ha_y, ha_notW, fun _ => ha_ok⟩
          · push Not at ha_ok
            -- Pick `b₂ ∈ I₂ \ I₁` (exists since `I₁ ≠ I₂` and `finrank I₁ = finrank I₂`)
            have hb2_ex : ∃ b₂ ∈ I₂, b₂ ∉ I₁ := by
              by_contra h; push Not at h
              exact hI12_ne (Submodule.eq_of_le_of_finrank_eq h (by rw [hyW, hxW])).symm
            obtain ⟨b₂, hb₂I2, hb₂notI1⟩ := hb2_ex
            refine ⟨a + b₂, y.1.2.add_mem ha_y hb₂I2.2, fun hW => ha_notW (by simpa using u.1.2.sub_mem hW hb₂I2.1),
              fun _ hsup => hb₂notI1 ?_⟩
            have hb2_in : b₂ ∈ u.1.1 ⊔ I₁ := by simpa using (u.1.1 ⊔ I₁).sub_mem hsup ha_ok
            obtain ⟨u', hu', x₁, hx₁, heq⟩ := Submodule.mem_sup.1 hb2_in
            have hu'0 : u' ∈ u.1.1 ⊓ u.1.2 :=
              ⟨hu', by have : u' = b₂ - x₁ := by rw [← heq]; abel
                       rw [this]; exact u.1.2.sub_mem hb₂I2.1 hx₁.1⟩
            rw [u.2.2.2, Submodule.mem_bot] at hu'0
            rw [hu'0, zero_add] at heq; exact heq ▸ hx₁
      obtain ⟨a₂, ha₂y, ha₂notW, ha₂anti⟩ := ha2_ex
      have ha₂0 : a₂ ≠ 0 := fun h => ha₂notW (h ▸ u.1.2.zero_mem)
      have ha₂notx : a₂ ∉ x.1.2 := fun hax => by
        have hle : (I₁ ⊓ I₂) ⊔ (K ∙ a₂) ≤ x.1.2 ⊓ y.1.2 :=
          sup_le (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
            ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨hax, ha₂y⟩)
        have hinf : (I₁ ⊓ I₂) ⊓ (K ∙ a₂) = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨h1, h2⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
          by_cases hc : c = 0
          · simp [hc]
          · exact absurd (by simpa [hc] using u.1.2.smul_mem c⁻¹ h1.1.1) ha₂notW
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (I₁ ⊓ I₂) (K ∙ a₂)
        rw [hinf, finrank_bot, add_zero, hI12_dim, finrank_span_singleton ha₂0] at h1
        have hle1 := Submodule.finrank_mono hle
        have hlt : x.1.2 ⊓ y.1.2 < x.1.2 := lt_of_le_of_ne inf_le_left fun h => hxy
          (Subtype.ext (Prod.ext (hxU.trans hyU.symm)
            (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by rw [x.2.2.1, y.2.2.1]))))
        have hlt1 := Submodule.finrank_lt_finrank_of_lt hlt
        rw [x.2.2.1] at hlt1; omega
      let W₃ := I₁ ⊔ (K ∙ a₂)
      have hinf3 : I₁ ⊓ (K ∙ a₂) = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro _ ⟨h1, h2⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd (by simpa [hc] using u.1.2.smul_mem c⁻¹ h1.1) ha₂notW
      have hW3_dim : Module.finrank K W₃ = d - k := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq I₁ (K ∙ a₂)
        rw [hinf3, finrank_bot, add_zero, hxW, finrank_span_singleton ha₂0] at h1
        dsimp only [W₃]; omega
      have hW3_cond : if isAnti then u.1.1 ⊓ W₃ = ⊥ else u.1.1 ≤ W₃ := by
        cases isAnti
        · exact (le_inf u.2.2.2 (hxU ▸ x.2.2.2)).trans le_sup_left
        · rw [Submodule.eq_bot_iff]; rintro w ⟨hwU, hw3⟩
          obtain ⟨h, hh, _, ha', rfl⟩ := Submodule.mem_sup.1 hw3
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha'
          by_cases hc : c = 0
          · rw [hc, zero_smul, add_zero] at hwU ⊢
            have : h ∈ u.1.1 ⊓ u.1.2 := ⟨hwU, hh.1⟩; rwa [u.2.2.2, Submodule.mem_bot] at this
          · exfalso; apply ha₂anti rfl
            have h1 : a₂ = c⁻¹ • (h + c • a₂) + (-(c⁻¹)) • h := by
              rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_smul, add_comm (c⁻¹ • h), add_assoc, add_neg_cancel, add_zero]
            rw [h1]; exact Submodule.add_mem _ (Submodule.mem_sup_left (u.1.1.smul_mem _ hwU))
              (Submodule.mem_sup_right (I₁.smul_mem _ hh))
      let z : FlagGeom K d k isAnti := ⟨(u.1.1, W₃), u.2.1, hW3_dim, hW3_cond⟩
      have hWz : u.1.2 ⊓ W₃ = I₁ := by
        apply le_antisymm
        · rintro w ⟨hwW, hw3⟩
          obtain ⟨h, hh, _, ha', rfl⟩ := Submodule.mem_sup.1 hw3
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha'
          by_cases hc : c = 0
          · simpa [hc] using hh
          · have hca : c • a₂ ∈ u.1.2 := by simpa using u.1.2.sub_mem hwW hh.1
            exact absurd (by simpa [hc] using u.1.2.smul_mem c⁻¹ hca) ha₂notW
        · exact le_inf inf_le_left le_sup_left
      have hxz : x.1.2 ⊓ W₃ = I₁ := by
        apply le_antisymm
        · rintro w ⟨hwx, hw3⟩
          obtain ⟨h, hh, _, ha', rfl⟩ := Submodule.mem_sup.1 hw3
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha'
          by_cases hc : c = 0
          · simpa [hc] using hh
          · have hca : c • a₂ ∈ x.1.2 := by simpa using x.1.2.sub_mem hwx hh.2
            exact absurd (by simpa [hc] using x.1.2.smul_mem c⁻¹ hca) ha₂notx
        · exact le_inf inf_le_right le_sup_left
      have hyz_dim : Module.finrank K (W₃ ⊓ y.1.2 : Submodule K (Fin d → K)) = d - k - 1 := by
        have hle : (I₁ ⊓ I₂) ⊔ (K ∙ a₂) ≤ W₃ ⊓ y.1.2 :=
          sup_le (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans inf_le_right))
            ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), ha₂y⟩)
        have hinf : (I₁ ⊓ I₂) ⊓ (K ∙ a₂) = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨h1, h2⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
          by_cases hc : c = 0
          · simp [hc]
          · exact absurd (by simpa [hc] using u.1.2.smul_mem c⁻¹ h1.1.1) ha₂notW
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (I₁ ⊓ I₂) (K ∙ a₂)
        rw [hinf, finrank_bot, add_zero, hI12_dim, finrank_span_singleton ha₂0] at h1
        have hle1 := Submodule.finrank_mono hle
        have hneWy : W₃ ≠ y.1.2 := fun h => by
          have : I₁ = I₂ := by rw [← hWz, h]
          exact hI12_ne this
        have hlt : W₃ ⊓ y.1.2 < W₃ := lt_of_le_of_ne inf_le_left fun h => hneWy
          (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by rw [hW3_dim, y.2.2.1]))
        have hlt1 := Submodule.finrank_lt_finrank_of_lt hlt
        rw [hW3_dim] at hlt1; omega
      exact Or.inr (Or.inr ⟨z, rfl, by rw [hWz, hxW], Or.inl ⟨hxU, by rw [hxz, hxW]⟩, Or.inl ⟨hyU.symm, hyz_dim⟩⟩)

/-- Neighborhood splitting of `E₁` at any `v = (U, W)`: `N_{E₁}(v) = C_U(v) ⊔ C_W(v)` where both
sides are nonempty, disjoint, have no cross-edges, and have diameter `≤ 2`. -/
theorem flagE1_nbr_split {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    (isAnti : Bool) (v : FlagGeom K d k isAnti) :
    let CU : Set (FlagGeom K d k isAnti) :=
      { x | x.1.1 = v.1.1 ∧ Module.finrank K (v.1.2 ⊓ x.1.2 : Submodule K (Fin d → K)) = d - k - 1 }
    let CW : Set (FlagGeom K d k isAnti) :=
      { x | x.1.2 = v.1.2 ∧ Module.finrank K (v.1.1 ⊓ x.1.1 : Submodule K (Fin d → K)) = k - 1 }
    (∀ x, flagE1Rel v x ↔ x ∈ CU ∨ x ∈ CW) ∧
    Disjoint CU CW ∧
    (∀ x ∈ CU, ∀ y ∈ CW, ¬ flagE1Rel x y) ∧
    CU.Nonempty ∧ CW.Nonempty ∧
    (∀ x ∈ CU, ∀ y ∈ CU, x = y ∨ flagE1Rel x y ∨ ∃ z ∈ CU, flagE1Rel x z ∧ flagE1Rel z y) ∧
    (∀ x ∈ CW, ∀ y ∈ CW, x = y ∨ flagE1Rel x y ∨ ∃ z ∈ CW, flagE1Rel x z ∧ flagE1Rel z y) := by
  classical
  have hCU_nonempty := flagE1_CU_nonempty (K := K) hk h2k isAnti
  have hCU_diam := flagE1_CU_diam2 (K := K) hk h2k isAnti
  -- Assemble all 7 clauses (dualizing `CU` via `flagDual` for `CW`)
  have hdisj : Disjoint
      { x : FlagGeom K d k isAnti | x.1.1 = v.1.1 ∧ Module.finrank K (v.1.2 ⊓ x.1.2 : Submodule K (Fin d → K)) = d - k - 1 }
      { x : FlagGeom K d k isAnti | x.1.2 = v.1.2 ∧ Module.finrank K (v.1.1 ⊓ x.1.1 : Submodule K (Fin d → K)) = k - 1 } := by
    rw [Set.disjoint_left]; intro x hxU hxW
    have := hxU.2; rw [hxW.1, inf_idem, v.2.2.1] at this; omega
  have hno_cross : ∀ x : FlagGeom K d k isAnti,
      (x.1.1 = v.1.1 ∧ Module.finrank K (v.1.2 ⊓ x.1.2 : Submodule K (Fin d → K)) = d - k - 1) →
      ∀ y : FlagGeom K d k isAnti,
      (y.1.2 = v.1.2 ∧ Module.finrank K (v.1.1 ⊓ y.1.1 : Submodule K (Fin d → K)) = k - 1) →
      ¬ flagE1Rel x y := by
    intro x hx y hy
    rintro (⟨hU, -⟩ | ⟨hW, -⟩)
    · have := hy.2; rw [← hU, hx.1, inf_idem, v.2.1] at this; omega
    · have := hx.2; rw [hW, hy.1, inf_idem, v.2.2.1] at this; omega
  let δ : Perm (FlagGeom K d k isAnti) := flagDual K (d := d) (k := k) (by omega) isAnti
  have hδδ : ∀ x : FlagGeom K d k isAnti, δ (δ x) = x := fun x => by
    have h := congrFun (congrArg DFunLike.coe (flagDual_mul_self K (d := d) (k := k) (by omega) isAnti)) x
    simpa [δ] using h
  have hδ_swap : ∀ u x : FlagGeom K d k isAnti,
      (x.1.2 = u.1.2 ∧ Module.finrank K (u.1.1 ⊓ x.1.1 : Submodule K (Fin d → K)) = k - 1) ↔
      ((δ x).1.1 = (δ u).1.1 ∧
        Module.finrank K ((δ u).1.2 ⊓ (δ x).1.2 : Submodule K (Fin d → K)) = d - k - 1) := fun u x => by
    have hdim := finrank_dotPerp_inf u.1.1 x.1.1
    rw [u.2.1, x.2.1] at hdim
    have hp : dotPerp x.1.2 = dotPerp u.1.2 ↔ x.1.2 = u.1.2 :=
      ⟨fun h => by rw [← dotPerp_dotPerp x.1.2, h, dotPerp_dotPerp], fun h => h ▸ rfl⟩
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨hp.2 h1, ?_⟩
      change Module.finrank K (dotPerp u.1.1 ⊓ dotPerp x.1.1 : Submodule K (Fin d → K)) = d - k - 1
      omega
    · rintro ⟨h1, h2⟩
      have h2' : Module.finrank K (dotPerp u.1.1 ⊓ dotPerp x.1.1 : Submodule K (Fin d → K)) = d - k - 1 := h2
      exact ⟨hp.1 h1, by omega⟩
  refine ⟨fun x => by simp [flagE1Rel, eq_comm], hdisj, hno_cross, hCU_nonempty v, ?_, ?_, ?_⟩
  · obtain ⟨x', hx'⟩ := hCU_nonempty (δ v)
    refine ⟨δ x', (hδ_swap v (δ x')).2 ?_⟩
    rw [hδδ x']; exact hx'
  · intro x hx y hy
    rcases hCU_diam v x y hx.1 hx.2 hy.1 hy.2 with h | h | ⟨z, h1, h2, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨z, ⟨h1, h2⟩, h3, h4⟩)
  · intro x hx y hy
    rcases hCU_diam (δ v) (δ x) (δ y) ((hδ_swap v x).1 hx).1 ((hδ_swap v x).1 hx).2
        ((hδ_swap v y).1 hy).1 ((hδ_swap v y).1 hy).2 with heq | hadj | ⟨z', hz'1, hz'2, hxz, hzy⟩
    · exact Or.inl (δ.injective heq)
    · exact Or.inr (Or.inl ((flagE1Rel_map_dual hk (by omega)).1 hadj))
    · refine Or.inr (Or.inr ⟨δ z', (hδ_swap v (δ z')).2 (by rw [hδδ z']; exact ⟨hz'1, hz'2⟩), ?_, ?_⟩)
      · exact (flagE1Rel_map_dual hk (by omega)).1 (by change flagE1Rel (δ x) (δ (δ z')); rw [hδδ z']; exact hxz)
      · exact (flagE1Rel_map_dual hk (by omega)).1 (by change flagE1Rel (δ (δ z')) (δ y); rw [hδδ z']; exact hzy)

/-- One-step intersection increase inside a `U`-fiber of `FlagGeom`. -/
private theorem flagE1_fiber_step {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    (isAnti : Bool) {a b : FlagGeom K d k isAnti}
    (habU : a.1.1 = b.1.1)
    (hI_lt : a.1.2 ⊓ b.1.2 < a.1.2) :
    ∃ z : FlagGeom K d k isAnti, z.1.1 = a.1.1 ∧
      Module.finrank K (a.1.2 ⊓ z.1.2 : Submodule K (Fin d → K)) = d - k - 1 ∧
      Module.finrank K (a.1.2 ⊓ b.1.2 : Submodule K (Fin d → K)) <
        Module.finrank K (z.1.2 ⊓ b.1.2 : Submodule K (Fin d → K)) := by
  classical
  set I := a.1.2 ⊓ b.1.2
  obtain ⟨H, hH_le_a, hI_le_H, hH_dim⟩ : ∃ H : Submodule K (Fin d → K),
      H ≤ a.1.2 ∧ I ≤ H ∧ Module.finrank K H = d - k - 1 := by
    let IinA : Submodule K a.1.2 := I.comap a.1.2.subtype
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl IinA
    have hIinA_dim : Module.finrank K IinA = Module.finrank K I := by
      have h1 := (Submodule.equivMapOfInjective a.1.2.subtype (Submodule.injective_subtype _) IinA).finrank_eq
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 (inf_le_left : I ≤ a.1.2)] at h1
      exact h1
    have hC_pos : 0 < Module.finrank K C := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq IinA C
      rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, hIinA_dim, a.2.2.1] at h1
      have := Submodule.finrank_lt_finrank_of_lt hI_lt; rw [a.2.2.1] at this; omega
    let _ : Module.Free K C := Module.Free.of_divisionRing K C
    let bC : Module.Basis (Fin (Module.finrank K C)) K C :=
      (Pi.basisFun K (Fin (Module.finrank K C))).map (LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun K))
    let R : Submodule K C := Submodule.span K (Set.range fun j : Fin (Module.finrank K C - 1) => bC ⟨j.1 + 1, by omega⟩)
    have hR_dim : Module.finrank K R = Module.finrank K C - 1 := by
      have hli : LinearIndependent K (fun j : Fin (Module.finrank K C - 1) => bC ⟨j.1 + 1, by omega⟩) :=
        bC.linearIndependent.comp (fun j : Fin (Module.finrank K C - 1) => (⟨j.1 + 1, by omega⟩ : Fin (Module.finrank K C)))
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    refine ⟨Submodule.map a.1.2.subtype (IinA ⊔ Submodule.map C.subtype R),
      by rintro _ ⟨w, _, rfl⟩; exact w.2,
      fun v hv => ⟨⟨v, hv.1⟩, Submodule.mem_sup_left hv, rfl⟩, ?_⟩
    have h1 := (Submodule.equivMapOfInjective a.1.2.subtype (Submodule.injective_subtype _)
      (IinA ⊔ Submodule.map C.subtype R)).finrank_eq
    have hinf : IinA ⊓ Submodule.map C.subtype R = ⊥ :=
      le_bot_iff.1 ((inf_le_inf_left IinA (by rintro _ ⟨r, _, rfl⟩; exact r.2)).trans hC.inf_eq_bot.le)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq IinA (Submodule.map C.subtype R)
    have h3 := (Submodule.equivMapOfInjective C.subtype (Submodule.injective_subtype _) R).finrank_eq
    have h5 := Submodule.finrank_sup_add_finrank_inf_eq IinA C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, a.2.2.1] at h5
    rw [hinf, finrank_bot, add_zero, ← h3, hR_dim] at h2
    rw [← h1]; omega
  -- Pick `w₂ ∈ b.1.2 \ (a.1.2 ∪ (if isAnti then a.1.1 ⊔ H else ⊥))`
  have hw2_ex : ∃ w₂ ∈ b.1.2, w₂ ∉ a.1.2 ∧ (isAnti = true → w₂ ∉ a.1.1 ⊔ H) := by
    cases isAnti
    · have hI_lt_dim : Module.finrank K I < d - k := by
        have := Submodule.finrank_lt_finrank_of_lt hI_lt; rwa [a.2.2.1] at this
      have hI_lt_b : I < b.1.2 := lt_of_le_of_ne inf_le_right fun h => by
        have := congrArg (fun S : Submodule K (Fin d → K) => Module.finrank K S) h
        rw [b.2.2.1] at this; omega
      obtain ⟨w, hwb, hwnI⟩ : ∃ w ∈ b.1.2, w ∉ I := by
        by_contra h; push Not at h; exact hI_lt_b.ne (le_antisymm hI_lt_b.le h)
      exact ⟨w, hwb, fun hwa => hwnI ⟨hwa, hwb⟩, by simp⟩
    · have hUH_dim : Module.finrank K (a.1.1 ⊔ H : Submodule K (Fin d → K)) = d - 1 := by
        have hinf : a.1.1 ⊓ H = ⊥ := le_bot_iff.1 ((inf_le_inf_left a.1.1 hH_le_a).trans a.2.2.2.le)
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq a.1.1 H
        rw [hinf, finrank_bot, add_zero, a.2.1, hH_dim] at h1; omega
      have hnot_le : ¬ b.1.2 ≤ a.1.1 ⊔ H := fun hle_b => by
        have hab_eq : a.1.1 = b.1.1 := habU
        have htop : a.1.1 ⊔ b.1.2 = ⊤ := Submodule.eq_top_of_finrank_eq (by
          rw [hab_eq]
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq b.1.1 b.1.2
          rw [b.2.2.2, finrank_bot, add_zero, b.2.1, b.2.2.1] at h1
          rw [Module.finrank_fin_fun]; omega)
        have hle_top : (⊤ : Submodule K (Fin d → K)) ≤ a.1.1 ⊔ H := htop ▸ sup_le le_sup_left hle_b
        have := Submodule.finrank_mono hle_top
        rw [finrank_top, Module.finrank_fin_fun, hUH_dim] at this; omega
      obtain ⟨w, hwb, hwn⟩ : ∃ w ∈ b.1.2, w ∉ a.1.1 ⊔ H := by
        by_contra h; push Not at h; exact hnot_le h
      exact ⟨w, hwb, fun hwa => hwn (Submodule.mem_sup_right (hI_le_H ⟨hwa, hwb⟩)), fun _ => hwn⟩
  obtain ⟨w₂, hw2b, hw2nota, hw2anti⟩ := hw2_ex
  have hw20 : w₂ ≠ 0 := fun h => hw2nota (h ▸ a.1.2.zero_mem)
  let W' := H ⊔ (K ∙ w₂)
  have hinfH : H ⊓ (K ∙ w₂) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using a.1.2.smul_mem c⁻¹ (hH_le_a h1)) hw2nota
  have hW'_dim : Module.finrank K W' = d - k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq H (K ∙ w₂)
    rw [hinfH, finrank_bot, add_zero, hH_dim, finrank_span_singleton hw20] at h1
    change Module.finrank K (H ⊔ (K ∙ w₂) : Submodule K (Fin d → K)) = d - k
    rw [h1]; clear *- hk h2k; omega
  have hcond : if isAnti then a.1.1 ⊓ W' = ⊥ else a.1.1 ≤ W' := by
    cases isAnti
    · exact (le_inf a.2.2.2 (habU ▸ b.2.2.2)).trans (hI_le_H.trans le_sup_left)
    · rw [Submodule.eq_bot_iff]; rintro v ⟨hvU, hvW'⟩
      obtain ⟨h, hh, _, hw', rfl⟩ := Submodule.mem_sup.1 hvW'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
      by_cases hc : c = 0
      · rw [hc, zero_smul, add_zero] at hvU ⊢
        have : h ∈ a.1.1 ⊓ a.1.2 := ⟨hvU, hH_le_a hh⟩; rwa [a.2.2.2, Submodule.mem_bot] at this
      · exfalso; apply hw2anti rfl
        have h1 : w₂ = c⁻¹ • (h + c • w₂) + (-(c⁻¹)) • h := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_smul, add_comm (c⁻¹ • h), add_assoc, add_neg_cancel, add_zero]
        rw [h1]; exact Submodule.add_mem _ (Submodule.mem_sup_left (a.1.1.smul_mem _ hvU))
          (Submodule.mem_sup_right (H.smul_mem _ hh))
  let z : FlagGeom K d k isAnti := ⟨(a.1.1, W'), a.2.1, hW'_dim, hcond⟩
  have haW' : a.1.2 ⊓ W' = H := by
    apply le_antisymm
    · rintro v ⟨hva, hvW'⟩
      obtain ⟨h, hh, _, hw', rfl⟩ := Submodule.mem_sup.1 hvW'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
      by_cases hc : c = 0
      · simpa [hc] using hh
      · have hcw : c • w₂ ∈ a.1.2 := by simpa using a.1.2.sub_mem hva (hH_le_a hh)
        exact absurd (by simpa [hc] using a.1.2.smul_mem c⁻¹ hcw) hw2nota
    · exact le_inf hH_le_a le_sup_left
  have hzb_gt : Module.finrank K I < Module.finrank K (W' ⊓ b.1.2 : Submodule K (Fin d → K)) := by
    have hlt : I < W' ⊓ b.1.2 := lt_of_le_of_ne (le_inf (hI_le_H.trans le_sup_left) inf_le_right) fun h => by
      have hw2_in : w₂ ∈ W' ⊓ b.1.2 := ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hw2b⟩
      rw [← h] at hw2_in
      exact hw2nota hw2_in.1
    exact Submodule.finrank_lt_finrank_of_lt hlt
  exact ⟨z, rfl, by change Module.finrank K (a.1.2 ⊓ W' : Submodule K (Fin d → K)) = d - k - 1; rw [haW', hH_dim], hzb_gt⟩

/-- Every `U`-fiber `{ (U, W) | ... }` is connected under `flagE1Rel` (induction on `(d - k) - dim(W₁ ∩ W₂)`). -/
theorem flagE1_fiberU_conn {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    (isAnti : Bool) {x y : FlagGeom K d k isAnti} (hU : x.1.1 = y.1.1) :
    Relation.ReflTransGen (fun a b : FlagGeom K d k isAnti => a.1.1 = x.1.1 ∧ b.1.1 = x.1.1 ∧ flagE1Rel a b) x y := by
  classical
  have hmain : ∀ m : ℕ, ∀ (a b : FlagGeom K d k isAnti),
      a.1.1 = x.1.1 → b.1.1 = x.1.1 →
      (d - k) - Module.finrank K (a.1.2 ⊓ b.1.2 : Submodule K (Fin d → K)) ≤ m →
      Relation.ReflTransGen (fun u v : FlagGeom K d k isAnti => u.1.1 = x.1.1 ∧ v.1.1 = x.1.1 ∧ flagE1Rel u v) a b := by
    intro m; induction m with
    | zero =>
      intro a b ha hb hdim
      have hle : Module.finrank K (a.1.2 ⊓ b.1.2 : Submodule K (Fin d → K)) ≤ d - k := by
        simpa [a.2.2.1] using Submodule.finrank_mono (inf_le_left : a.1.2 ⊓ b.1.2 ≤ a.1.2)
      have heq : a.1.2 = b.1.2 := by
        have h1 := Submodule.eq_of_le_of_finrank_eq (inf_le_left : a.1.2 ⊓ b.1.2 ≤ a.1.2) (by rw [a.2.2.1]; omega)
        exact Submodule.eq_of_le_of_finrank_eq (h1 ▸ inf_le_right) (by rw [a.2.2.1, b.2.2.1])
      have hab : a = b := Subtype.ext (Prod.ext (ha.trans hb.symm) heq)
      rw [hab]
    | succ m ih =>
      intro a b ha hb hdim
      by_cases hle : (d - k) - Module.finrank K (a.1.2 ⊓ b.1.2 : Submodule K (Fin d → K)) ≤ m
      · exact ih a b ha hb hle
      · -- Extend `a.1.2 ∩ b.1.2` to a hyperplane `H ⊂ a.1.2` (`dim = d - k - 1`)
        set I := a.1.2 ⊓ b.1.2
        have hI_lt : I < a.1.2 := lt_of_le_of_ne inf_le_left fun h => by
          have := congrArg (fun S : Submodule K (Fin d → K) => Module.finrank K S) h
          rw [a.2.2.1] at this; omega
        obtain ⟨z, hzU, hzW, hzb_gt⟩ := flagE1_fiber_step hk h2k isAnti (ha.trans hb.symm) hI_lt
        exact @Relation.ReflTransGen.head _ _ a z b ⟨ha, hzU.trans ha, Or.inl ⟨hzU.symm, hzW⟩⟩
          (ih z b (hzU.trans ha) hb (by
            have hzb_gt' : Module.finrank K I < Module.finrank K (z.1.2 ⊓ b.1.2 : Submodule K (Fin d → K)) := hzb_gt
            omega))
  exact hmain (d - k) x y rfl hU.symm (Nat.sub_le _ _)

/-- Two distinct `U`-fibers (`dim U₁ = dim U₂ = k`) have a cross-`E₁` edge iff `dim(U₁ ∩ U₂) = k - 1`
(works for BOTH flags and antiflags, including `q = 2`!). -/
theorem flagE1_cross_adj_iff {K : Type*} [Field K] {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d)
    (isAnti : Bool) {U₁ U₂ : Submodule K (Fin d → K)}
    (h1 : Module.finrank K U₁ = k) (h2 : Module.finrank K U₂ = k) (hne : U₁ ≠ U₂) :
    (∃ (x y : FlagGeom K d k isAnti), x.1.1 = U₁ ∧ y.1.1 = U₂ ∧ flagE1Rel x y) ↔
      Module.finrank K (U₁ ⊓ U₂ : Submodule K (Fin d → K)) = k - 1 := by
  classical
  constructor
  · rintro ⟨x, y, rfl, rfl, (⟨hU, -⟩ | ⟨-, hU⟩)⟩
    · exact absurd hU hne
    · exact hU
  · intro hinf
    have hsup_dim : Module.finrank K (U₁ ⊔ U₂ : Submodule K (Fin d → K)) = k + 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
      rw [h1, h2, hinf] at this; omega
    cases isAnti
    · obtain ⟨C, hC⟩ := Submodule.exists_isCompl (U₁ ⊔ U₂)
      have hC_dim : Module.finrank K C = d - k - 1 := by
        have := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊔ U₂) C
        rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hsup_dim] at this
        omega
      let bC := Module.finBasis K C
      let R : Submodule K (Fin d → K) :=
        Submodule.span K (Set.range fun j : Fin (d - 2 * k - 1) => (bC ⟨j.1, by omega⟩).1)
      have hR_le : R ≤ C := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (bC _).2)
      have hR_dim : Module.finrank K R = d - 2 * k - 1 := by
        have hli : LinearIndependent K (fun j : Fin (d - 2 * k - 1) => (bC ⟨j.1, by omega⟩).1) :=
          (bC.linearIndependent.comp (fun j : Fin (d - 2 * k - 1) => (⟨j.1, by omega⟩ : Fin (Module.finrank K C)))
            (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))).map' C.subtype (Submodule.ker_subtype _)
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      let W := (U₁ ⊔ U₂) ⊔ R
      have hW_dim : Module.finrank K W = d - k := by
        have hinfR : (U₁ ⊔ U₂) ⊓ R = ⊥ := le_bot_iff.1 ((inf_le_inf_left _ hR_le).trans hC.inf_eq_bot.le)
        have := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊔ U₂) R
        rw [hinfR, finrank_bot, add_zero, hsup_dim, hR_dim] at this; dsimp only [W]; omega
      exact ⟨⟨(U₁, W), h1, hW_dim, le_sup_left.trans le_sup_left⟩,
        ⟨(U₂, W), h2, hW_dim, le_sup_right.trans le_sup_left⟩, rfl, rfl, Or.inr ⟨rfl, hinf⟩⟩
    · -- Antiflag: `W = C ⊕ ⟨u₁ + u₂⟩` where `C` complements `U₁ ⊔ U₂`, `u₁ ∈ U₁ \ U₂`, `u₂ ∈ U₂ \ U₁`!
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl (U₁ ⊔ U₂)
      have hC_dim : Module.finrank K C = d - k - 1 := by
        have := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊔ U₂) C
        rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun, hsup_dim] at this
        omega
      obtain ⟨u₁, hu1, hu1_not⟩ : ∃ u₁ ∈ U₁, u₁ ∉ U₂ := by
        by_contra h; push Not at h; exact hne (Submodule.eq_of_le_of_finrank_eq h (by rw [h1, h2]))
      obtain ⟨u₂, hu2, hu2_not⟩ : ∃ u₂ ∈ U₂, u₂ ∉ U₁ := by
        by_contra h; push Not at h; exact hne (Submodule.eq_of_le_of_finrank_eq h (by rw [h2, h1])).symm
      have hu12_ne : u₁ + u₂ ≠ 0 := fun h => hu1_not (by
        have : u₁ = -u₂ := eq_neg_of_add_eq_zero_left h; rw [this]; exact U₂.neg_mem hu2)
      let W := C ⊔ (K ∙ (u₁ + u₂))
      have hinfC : C ⊓ (K ∙ (u₁ + u₂)) = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro v ⟨hvC, hvU⟩
        have hv12 : v ∈ U₁ ⊔ U₂ := by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hvU
          exact (U₁ ⊔ U₂).smul_mem c (Submodule.add_mem _ (Submodule.mem_sup_left hu1) (Submodule.mem_sup_right hu2))
        have : v ∈ (U₁ ⊔ U₂) ⊓ C := ⟨hv12, hvC⟩
        rwa [hC.inf_eq_bot, Submodule.mem_bot] at this
      have hW_dim : Module.finrank K W = d - k := by
        have := Submodule.finrank_sup_add_finrank_inf_eq C (K ∙ (u₁ + u₂))
        rw [hinfC, finrank_bot, add_zero, hC_dim, finrank_span_singleton hu12_ne] at this; dsimp only [W]; omega
      have hU1W : U₁ ⊓ W = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro v ⟨hv1, hvW⟩
        obtain ⟨c0, hc0, _, hu', rfl⟩ := Submodule.mem_sup.1 hvW
        obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.1 hu'
        have hc0_in : c0 ∈ (U₁ ⊔ U₂) ⊓ C :=
          ⟨by have : c0 = (c0 + c1 • (u₁ + u₂)) - c1 • (u₁ + u₂) := by abel
              rw [this]; exact (U₁ ⊔ U₂).sub_mem (Submodule.mem_sup_left hv1)
                ((U₁ ⊔ U₂).smul_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left hu1) (Submodule.mem_sup_right hu2))),
           hc0⟩
        rw [hC.inf_eq_bot, Submodule.mem_bot] at hc0_in
        rw [hc0_in, zero_add] at hv1 ⊢
        by_cases hc1 : c1 = 0
        · simp [hc1]
        · exfalso; apply hu2_not
          have h12 : u₁ + u₂ ∈ U₁ := by simpa [hc1] using U₁.smul_mem c1⁻¹ hv1
          simpa using U₁.sub_mem h12 hu1
      have hU2W : U₂ ⊓ W = ⊥ := by
        rw [Submodule.eq_bot_iff]; rintro v ⟨hv2, hvW⟩
        obtain ⟨c0, hc0, _, hu', rfl⟩ := Submodule.mem_sup.1 hvW
        obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.1 hu'
        have hc0_in : c0 ∈ (U₁ ⊔ U₂) ⊓ C :=
          ⟨by have : c0 = (c0 + c1 • (u₁ + u₂)) - c1 • (u₁ + u₂) := by abel
              rw [this]; exact (U₁ ⊔ U₂).sub_mem (Submodule.mem_sup_right hv2)
                ((U₁ ⊔ U₂).smul_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left hu1) (Submodule.mem_sup_right hu2))),
           hc0⟩
        rw [hC.inf_eq_bot, Submodule.mem_bot] at hc0_in
        rw [hc0_in, zero_add] at hv2 ⊢
        by_cases hc1 : c1 = 0
        · simp [hc1]
        · exfalso; apply hu1_not
          have h12 : u₁ + u₂ ∈ U₂ := by simpa [hc1] using U₂.smul_mem c1⁻¹ hv2
          simpa using U₂.sub_mem h12 hu2
      exact ⟨⟨(U₁, W), h1, hW_dim, hU1W⟩, ⟨(U₂, W), h2, hW_dim, hU2W⟩, rfl, rfl, Or.inr ⟨rfl, hinf⟩⟩


end OrbitalE1

end GaloisGroups.E2E.Primitive
