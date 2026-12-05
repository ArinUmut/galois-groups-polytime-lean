import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSUAux

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4NKGenSUCtx

private lemma projPerm_mk' {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : V ≃ₗ[K] V) (hgGL : g.toEquiv ∈ GammaL K V) (v : V) (hv : v ≠ 0) :
    projPerm (K := K) (V := V) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
      Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv) :=
  projPerm_mk ⟨g.toEquiv, hgGL⟩ v hv (g.map_ne_zero_iff.2 hv)

set_option maxHeartbeats 1000000 in
def φ_PSU_fun
    {K : Type*} [Field K] {d : ℕ}
    [Nontrivial (Fin d → K)] [Nontrivial (Fin (d - 2) → K)]
    {V₀ : Submodule K (Fin d → K)}
    {B : (Fin d → K) → (Fin d → K) → K}
    {B_V₀ : (Fin (d - 2) → K) → (Fin (d - 2) → K) → K}
    {eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K)}
    {H : Subgroup (Perm (ℙ K (Fin d → K)))}
    {K2 : Subgroup H}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → (Fin d → K) ≃ₗ[K] (Fin d → K)}
    (hK2_rep : ∀ π : K2, ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧
        projHom K (Fin d → K) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ = π.1.1)
    (hproj_V0_mem : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 →
        projHom K (Fin (d - 2) → K)
          ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, GLV_le_GammaL K (Fin (d - 2) → K) ⟨_, rfl⟩⟩ ∈
          PSU K (Fin (d - 2) → K) B_V₀) :
    K2 → PSU K (Fin (d - 2) → K) B_V₀ := fun π =>
  let m₀ := Classical.choose (Classical.choose_spec (hK2_rep π))
  let hsp := Classical.choose_spec (Classical.choose_spec (hK2_rep π))
  let L0 : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K) := eV₀.symm.trans (m₀.trans eV₀)
  ⟨projHom K (Fin (d - 2) → K) ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩,
    hproj_V0_mem m₀ hsp.1 hsp.2.1⟩

set_option maxHeartbeats 1000000 in
lemma φ_PSU_fun_one
    {K : Type*} [Field K] {d : ℕ}
    [Nontrivial (Fin d → K)] [Nontrivial (Fin (d - 2) → K)]
    {V₀ : Submodule K (Fin d → K)}
    {B : (Fin d → K) → (Fin d → K) → K}
    {B_V₀ : (Fin (d - 2) → K) → (Fin (d - 2) → K) → K}
    {eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K)}
    {H : Subgroup (Perm (ℙ K (Fin d → K)))}
    {K2 : Subgroup H}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → (Fin d → K) ≃ₗ[K] (Fin d → K)}
    (hK2_rep : ∀ π : K2, ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧
        projHom K (Fin d → K) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ = π.1.1)
    {U₁ : Subgroup Kˣ}
    (hlevi_scalar : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₁ x).1 (m₁ y).1 = B x.1 y.1) →
        (∀ x y : V₀, B (m₂ x).1 (m₂ y).1 = B x.1 y.1) →
        projHom K (Fin d → K) ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ =
          projHom K (Fin d → K) ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ →
        ∃ t : U₁, (∀ v : V₀, m₂ v = t.1.1 • m₁ v) ∧ lam₂ = t.1 * lam₁)
    (hproj_V0_mem : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 →
        projHom K (Fin (d - 2) → K)
          ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, GLV_le_GammaL K (Fin (d - 2) → K) ⟨_, rfl⟩⟩ ∈
          PSU K (Fin (d - 2) → K) B_V₀)
    (mkLevi_one : mkLevi 1 (LinearEquiv.refl K V₀) = LinearEquiv.refl K (Fin d → K))
    (projPerm_mk_V₀ : ∀ (g : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K))
        (hgGL : g.toEquiv ∈ GammaL K (Fin (d - 2) → K)) (v : Fin (d - 2) → K) (hv : v ≠ 0),
        projHom K (Fin (d - 2) → K) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
          Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv)) :
    φ_PSU_fun hK2_rep hproj_V0_mem 1 = 1 := by
  dsimp only [φ_PSU_fun]
  apply Subtype.ext
  set lam1 := Classical.choose (hK2_rep 1)
  set m1 := Classical.choose (Classical.choose_spec (hK2_rep 1))
  obtain ⟨hm1B, -, hm1p⟩ := Classical.choose_spec (Classical.choose_spec (hK2_rep 1))
  obtain ⟨t, htV, -⟩ := hlevi_scalar 1 lam1 (LinearEquiv.refl K V₀) m1 (fun _ _ => rfl) hm1B (by
    rw [hm1p]; ext P; induction P using Projectivization.ind with
    | h v hv =>
      have hid : mkLevi 1 (LinearEquiv.refl K V₀) v = v := by rw [mkLevi_one]; rfl
      rw [show projHom K (Fin d → K) _ _ = Projectivization.mk K (mkLevi 1 (LinearEquiv.refl K V₀) v)
          (by simpa [hid] using hv) from projPerm_mk _ v hv _]
      simp [hid])
  ext P; induction P using Projectivization.ind with
  | h v hv =>
    dsimp only
    rw [show projHom K (Fin (d - 2) → K) _ _ =
        Projectivization.mk K (eV₀ (m1 (eV₀.symm v)))
          (eV₀.map_ne_zero_iff.2 (m1.map_ne_zero_iff.2 (eV₀.symm.map_ne_zero_iff.2 hv)))
        from projPerm_mk_V₀ (g := eV₀.symm.trans (m1.trans eV₀)) (GLV_le_GammaL K _ ⟨_, rfl⟩) v hv]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t.1, ?_⟩
    change t.1.1 • v = eV₀ (m1 (eV₀.symm v))
    rw [show m1 (eV₀.symm v) = t.1.1 • eV₀.symm v from by simpa [LinearEquiv.refl_apply] using htV (eV₀.symm v)]
    rw [map_smul, eV₀.apply_symm_apply]

set_option maxHeartbeats 1000000 in
lemma φ_PSU_fun_mul
    {K : Type*} [Field K] {d : ℕ}
    [Nontrivial (Fin d → K)] [Nontrivial (Fin (d - 2) → K)]
    {V₀ : Submodule K (Fin d → K)}
    {B : (Fin d → K) → (Fin d → K) → K}
    {B_V₀ : (Fin (d - 2) → K) → (Fin (d - 2) → K) → K}
    {eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K)}
    {H : Subgroup (Perm (ℙ K (Fin d → K)))}
    {K2 : Subgroup H}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → (Fin d → K) ≃ₗ[K] (Fin d → K)}
    (hK2_rep : ∀ π : K2, ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧
        projHom K (Fin d → K) ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ = π.1.1)
    {U₁ : Subgroup Kˣ}
    (hlevi_scalar : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₁ x).1 (m₁ y).1 = B x.1 y.1) →
        (∀ x y : V₀, B (m₂ x).1 (m₂ y).1 = B x.1 y.1) →
        projHom K (Fin d → K) ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ =
          projHom K (Fin d → K) ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ →
        ∃ t : U₁, (∀ v : V₀, m₂ v = t.1.1 • m₁ v) ∧ lam₂ = t.1 * lam₁)
    (hproj_V0_mem : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 →
        projHom K (Fin (d - 2) → K)
          ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, GLV_le_GammaL K (Fin (d - 2) → K) ⟨_, rfl⟩⟩ ∈
          PSU K (Fin (d - 2) → K) B_V₀)
    (mkLevi_comp : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁))
    (projPerm_mk_V₀ : ∀ (g : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K))
        (hgGL : g.toEquiv ∈ GammaL K (Fin (d - 2) → K)) (v : Fin (d - 2) → K) (hv : v ≠ 0),
        projHom K (Fin (d - 2) → K) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
          Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv)) :
    ∀ π₁ π₂ : K2, φ_PSU_fun hK2_rep hproj_V0_mem (π₁ * π₂) =
      φ_PSU_fun hK2_rep hproj_V0_mem π₁ * φ_PSU_fun hK2_rep hproj_V0_mem π₂ := by
  intro π₁ π₂
  dsimp only [φ_PSU_fun]
  apply Subtype.ext
  set lam₁ := Classical.choose (hK2_rep π₁); set m₁ := Classical.choose (Classical.choose_spec (hK2_rep π₁))
  obtain ⟨hm₁B, -, hm₁p⟩ := Classical.choose_spec (Classical.choose_spec (hK2_rep π₁))
  set lam₂ := Classical.choose (hK2_rep π₂); set m₂ := Classical.choose (Classical.choose_spec (hK2_rep π₂))
  obtain ⟨hm₂B, -, hm₂p⟩ := Classical.choose_spec (Classical.choose_spec (hK2_rep π₂))
  set lam₁₂ := Classical.choose (hK2_rep (π₁ * π₂)); set m₁₂ := Classical.choose (Classical.choose_spec (hK2_rep (π₁ * π₂)))
  obtain ⟨hm₁₂B, -, hm₁₂p⟩ := Classical.choose_spec (Classical.choose_spec (hK2_rep (π₁ * π₂)))
  have hmul_p : projHom K (Fin d → K) ⟨(mkLevi (lam₁ * lam₂) (m₂.trans m₁)).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ =
      projHom K (Fin d → K) ⟨(mkLevi lam₁₂ m₁₂).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ := by
    rw [hm₁₂p]
    have hmul : mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁) :=
      mkLevi_comp lam₁ lam₂ m₁ m₂
    have hEq : (⟨(mkLevi (lam₁ * lam₂) (m₂.trans m₁)).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ : GammaL K (Fin d → K)) =
        ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ *
        ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K (Fin d → K) ⟨_, rfl⟩⟩ :=
      Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hmul x)
    rw [hEq, map_mul, hm₁p, hm₂p]; rfl
  obtain ⟨t, htV, -⟩ := hlevi_scalar (lam₁ * lam₂) lam₁₂ (m₂.trans m₁) m₁₂
    (fun x y => by
      rw [show (m₂.trans m₁) x = m₁ (m₂ x) from rfl, show (m₂.trans m₁) y = m₁ (m₂ y) from rfl]
      rw [hm₁B, hm₂B]) hm₁₂B hmul_p
  ext P; induction P using Projectivization.ind with
  | h v hv =>
    change (projHom K (Fin (d - 2) → K)) _ (Projectivization.mk K v hv) =
      (((projHom K (Fin (d - 2) → K)) _) * ((projHom K (Fin (d - 2) → K)) _))
        (Projectivization.mk K v hv)
    rw [Perm.mul_apply]
    rw [show projHom K (Fin (d - 2) → K)
          ⟨(eV₀.symm.trans (m₁₂.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩
          (Projectivization.mk K v hv) = Projectivization.mk K (eV₀ (m₁₂ (eV₀.symm v))) _
          from projPerm_mk' (eV₀.symm.trans (m₁₂.trans eV₀)) (GLV_le_GammaL K _ ⟨_, rfl⟩) v hv,
      show projHom K (Fin (d - 2) → K)
          ⟨(eV₀.symm.trans (m₂.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩
          (Projectivization.mk K v hv) = Projectivization.mk K (eV₀ (m₂ (eV₀.symm v))) _
          from projPerm_mk' (eV₀.symm.trans (m₂.trans eV₀)) (GLV_le_GammaL K _ ⟨_, rfl⟩) v hv]
    change Projectivization.mk K (eV₀ (m₁₂ (eV₀.symm v))) _ =
      Projectivization.mk K ((eV₀.symm.trans (m₁.trans eV₀)).toEquiv
        (eV₀ (m₂ (eV₀.symm v)))) _
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t.1, ?_⟩
    rw [show (eV₀.symm.trans (m₁.trans eV₀)).toEquiv (eV₀ (m₂ (eV₀.symm v))) = eV₀ (m₁ (m₂ (eV₀.symm v))) from by
      change (m₁.trans eV₀) (eV₀.symm (eV₀ (m₂ (eV₀.symm v)))) = eV₀ (m₁ (m₂ (eV₀.symm v)))
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]]
    change ((t.1 : Kˣ) : K) • eV₀ (m₁ (m₂ (eV₀.symm v))) = eV₀ (m₁₂ (eV₀.symm v))
    rw [htV, map_smul, LinearEquiv.trans_apply]

end G4NKGenSUCtx

end GaloisGroups.E2E.Primitive
