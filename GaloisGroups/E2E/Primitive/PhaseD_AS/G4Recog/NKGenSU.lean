import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSUAux
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSUCtx

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4NKGenSU

/-- Surjectivity of `φ_PSU : K2 →* PSU` onto the special unitary group on `Fin (d-2) → K`,
extracted from `nk_partner_and_gens_su` so that the main declaration stays inside its
heartbeat budget. The local definitions `L_all`, `K2`, `φ_det`, `U₁`, `powSub` enter through
the interface lemmas `hL_all_mem`, `hK2_mem`, `hφ_det_mk`. -/
private lemma φ_PSU_surj_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    {d : ℕ} [Nontrivial (Fin (d - 2) → K)]
    {B : V → V → K} {V₀ : Submodule K V}
    {eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K)}
    {B_V₀ : (Fin (d - 2) → K) → (Fin (d - 2) → K) → K}
    {H : Subgroup (Perm (ℙ K V))}
    {U₁ : Subgroup Kˣ} {powSub : Subgroup U₁} [powSub.Normal]
    {L_all K2 : Subgroup H}
    {φ_det : L_all →* U₁ ⧸ powSub}
    {φ_PSU : K2 →* PSU K (Fin (d - 2) → K) B_V₀}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → V ≃ₗ[K] V}
    {mkH : (g : V ≃ₗ[K] V) → g.toEquiv ∈ SUV K V B → H}
    {getM0 : L_all → V₀ ≃ₗ[K] V₀} {getLam : L_all → Kˣ}
    (hdimV₀ : Module.finrank K V₀ = d - 2)
    (hSUV_1 : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 →
        (mkLevi 1 m₀).toEquiv ∈ SUV K V B)
    (hL_all_mem : ∀ (m₀ : V₀ ≃ₗ[K] V₀)
        (hm : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1)
        (hd : LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1),
        mkH (mkLevi 1 m₀) (hSUV_1 m₀ hm hd) ∈ L_all)
    (hmkH_coe : ∀ (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B),
        (mkH g hg).1 = projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩)
    (hdet_U₁ : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) → LinearEquiv.det m₀ ∈ U₁)
    (hgetM0_B : ∀ (π : L_all) (x y : V₀), B ((getM0 π) x).1 ((getM0 π) y).1 = B x.1 y.1)
    (hK2_mem : ∀ (π : H) (hπ : π ∈ L_all), π ∈ K2 ↔ φ_det ⟨π, hπ⟩ = 1)
    (hpowSub_mem : ∀ w : U₁, w ∈ powSub ↔ ∃ u : U₁, u ^ (d - 2) = w)
    (hφ_det_mk : ∀ (πL : L_all), φ_det πL =
        QuotientGroup.mk (s := powSub)
          ⟨(getM0 πL).det, hdet_U₁ (getM0 πL) (hgetM0_B πL)⟩)
    (hgetM0_proj : ∀ (π : L_all),
        projHom K V ⟨(mkLevi (getLam π) (getM0 π)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1)
    (hlevi_scalar : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₁ x).1 (m₁ y).1 = B x.1 y.1) →
        (∀ x y : V₀, B (m₂ x).1 (m₂ y).1 = B x.1 y.1) →
        projHom K V ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
          projHom K V ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ →
        ∃ t : U₁, (∀ v : V₀, m₂ v = (t.1 : K) • m₁ v) ∧ lam₂ = t.1 * lam₁)
    (hK2_rep : ∀ π : K2, ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧
        projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1)
    (hφ_PSU_val : ∀ (π : K2),
        (φ_PSU π).1 = projHom K (Fin (d - 2) → K)
          ⟨(eV₀.symm.trans ((Classical.choose (Classical.choose_spec (hK2_rep π))).trans eV₀)).toEquiv,
            GLV_le_GammaL K _ ⟨_, rfl⟩⟩)
    (hlift_SUV₀ : ∀ g0 ∈ SUV K (Fin (d - 2) → K) B_V₀,
        ∃ m₀ : V₀ ≃ₗ[K] V₀,
          (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
          LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧
          (∀ v : V₀, m₀ v = eV₀.symm (g0 (eV₀ v)))) :
    Function.Surjective φ_PSU := by
  intro y
  obtain ⟨σ0, hσ0⟩ := y
  obtain ⟨g0, hg0_SU, hproj0⟩ := hσ0
  obtain ⟨m₀, hm₀B, hm₀det, hm₀app⟩ := hlift_SUV₀ g0 hg0_SU
  let πH : H := mkH (mkLevi 1 m₀) (hSUV_1 m₀ hm₀B hm₀det)
  have hπL : πH ∈ L_all := hL_all_mem m₀ hm₀B hm₀det
  have hπK2 : πH ∈ K2 := by
    rw [hK2_mem πH hπL, hφ_det_mk]
    change QuotientGroup.mk (s := powSub)
      (⟨(getM0 ⟨πH, hπL⟩).det, hdet_U₁ (getM0 ⟨πH, hπL⟩) (hgetM0_B ⟨πH, hπL⟩)⟩ : U₁) = 1
    obtain ⟨t, htV, -⟩ := hlevi_scalar 1 (getLam ⟨πH, hπL⟩) m₀ (getM0 ⟨πH, hπL⟩) hm₀B (hgetM0_B ⟨πH, hπL⟩)
      (by rw [← hmkH_coe (mkLevi 1 m₀) (hSUV_1 m₀ hm₀B hm₀det)]
          exact (hgetM0_proj ⟨πH, hπL⟩).symm)
    rw [QuotientGroup.eq_one_iff, hpowSub_mem]; refine ⟨t, Subtype.ext (Units.ext ?_)⟩
    have hmeq : (getM0 ⟨πH, hπL⟩ : V₀ →ₗ[K] V₀) = t.1.1 • (m₀ : V₀ →ₗ[K] V₀) := by
      apply LinearMap.ext
      intro v
      exact htV v
    change t.1.1 ^ (d - 2) = ((getM0 ⟨πH, hπL⟩).det : K)
    rw [LinearEquiv.coe_det, hmeq, LinearMap.det_smul, hm₀det, hdimV₀, mul_one]
  refine ⟨⟨πH, hπK2⟩, Subtype.ext ?_⟩
  set lamr := Classical.choose (hK2_rep ⟨πH, hπK2⟩); set mr := Classical.choose (Classical.choose_spec (hK2_rep ⟨πH, hπK2⟩))
  obtain ⟨hmrB, -, hmrp⟩ := Classical.choose_spec (Classical.choose_spec (hK2_rep ⟨πH, hπK2⟩))
  obtain ⟨t, htV, -⟩ := hlevi_scalar 1 lamr m₀ mr hm₀B hmrB
    (by rw [← hmkH_coe (mkLevi 1 m₀) (hSUV_1 m₀ hm₀B hm₀det)]
        exact hmrp.symm)
  ext P; induction P using Projectivization.ind with
  | h v hv =>
    obtain ⟨hne', hmk⟩ := hproj0 v hv
    let g₁ : GammaL K (Fin (d - 2) → K) :=
      ⟨(eV₀.symm.trans (mr.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩
    rw [hφ_PSU_val ⟨πH, hπK2⟩]
    change projHom K (Fin (d - 2) → K) g₁ (Projectivization.mk K v hv) =
      σ0 (Projectivization.mk K v hv)
    rw [show projHom K (Fin (d - 2) → K) g₁ (Projectivization.mk K v hv) =
          Projectivization.mk K (eV₀ (mr (eV₀.symm v))) (GammaL_apply_ne_zero g₁ hv)
          from projPerm_mk g₁ v hv _, hmk]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t.1, ?_⟩
    change t.1.1 • g0 v = eV₀ (mr (eV₀.symm v))
    rw [htV, map_smul, hm₀app, eV₀.apply_symm_apply, eV₀.apply_symm_apply]

/-- The determinant character `L_all →* U₁ ⧸ powSub`, extracted from `nk_partner_and_gens_su`.
`L_all`, `powSub` enter through the interface facts `hpowSub_mem`, `hgetM0_B`, `hgetM0_proj`;
`mkLevi_one`, `mkLevi_comp` replace the `eHV`/`eH₂` decompositions of the in-proof version. -/
private def φ_det_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    {d : ℕ} {B : V → V → K} {V₀ : Submodule K V}
    {H : Subgroup (Perm (ℙ K V))}
    {U₁ : Subgroup Kˣ} {powSub : Subgroup U₁} [powSub.Normal]
    {L_all : Subgroup H}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → V ≃ₗ[K] V}
    {getM0 : L_all → V₀ ≃ₗ[K] V₀} {getLam : L_all → Kˣ}
    (hdimV₀ : Module.finrank K V₀ = d - 2)
    (hdet_U₁ : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) → LinearEquiv.det m₀ ∈ U₁)
    (hgetM0_B : ∀ (π : L_all) (x y : V₀), B ((getM0 π) x).1 ((getM0 π) y).1 = B x.1 y.1)
    (hgetM0_proj : ∀ (π : L_all),
        projHom K V ⟨(mkLevi (getLam π) (getM0 π)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1)
    (hlevi_scalar : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₁ x).1 (m₁ y).1 = B x.1 y.1) →
        (∀ x y : V₀, B (m₂ x).1 (m₂ y).1 = B x.1 y.1) →
        projHom K V ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
          projHom K V ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ →
        ∃ t : U₁, (∀ v : V₀, m₂ v = (t.1 : K) • m₁ v) ∧ lam₂ = t.1 * lam₁)
    (mkLevi_one : mkLevi 1 (LinearEquiv.refl K V₀) = LinearEquiv.refl K V)
    (mkLevi_comp : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁))
    (hpowSub_mem : ∀ w : U₁, w ∈ powSub ↔ ∃ u : U₁, u ^ (d - 2) = w) :
    L_all →* U₁ ⧸ powSub :=
  { toFun := fun π => QuotientGroup.mk ⟨(getM0 π).det, hdet_U₁ (getM0 π) (hgetM0_B π)⟩
    map_one' := by
      obtain ⟨t, htV, -⟩ := hlevi_scalar 1 (getLam 1) (LinearEquiv.refl K V₀) (getM0 1)
        (fun _ _ => rfl) (hgetM0_B 1) (by
          rw [hgetM0_proj 1]; ext P; induction P using Projectivization.ind with
          | h v hv =>
            have hid : mkLevi 1 (LinearEquiv.refl K V₀) v = v := by rw [mkLevi_one]; rfl
            rw [show projHom K V _ _ = Projectivization.mk K (mkLevi 1 (LinearEquiv.refl K V₀) v)
                (by simpa [hid] using hv) from projPerm_mk _ v hv _]
            simp [hid])
      rw [QuotientGroup.eq_one_iff, hpowSub_mem]; refine ⟨t, Subtype.ext (Units.ext ?_)⟩
      have hmeq : (getM0 1 : V₀ →ₗ[K] V₀) = t.1.1 • LinearMap.id := by
        apply LinearMap.ext; intro v; simpa using htV v
      change (t.1.1 ^ (d - 2)) = ((getM0 1).det : K)
      rw [LinearEquiv.coe_det, hmeq]
      have hdet : LinearMap.det (t.1.1 • (LinearMap.id : V₀ →ₗ[K] V₀)) = t.1.1 ^ (d - 2) := by
        rw [LinearMap.det_smul, LinearMap.det_id, hdimV₀, mul_one]
      exact hdet.symm
    map_mul' := fun π₁ π₂ => by
      have hmul_proj : projHom K V ⟨(mkLevi (getLam π₁ * getLam π₂) ((getM0 π₂).trans (getM0 π₁))).toEquiv,
          GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
          projHom K V ⟨(mkLevi (getLam (π₁ * π₂)) (getM0 (π₁ * π₂))).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ := by
        rw [hgetM0_proj (π₁ * π₂)]
        have hmul : mkLevi (getLam π₁ * getLam π₂) ((getM0 π₂).trans (getM0 π₁)) =
            (mkLevi (getLam π₂) (getM0 π₂)).trans (mkLevi (getLam π₁) (getM0 π₁)) :=
          mkLevi_comp (getLam π₁) (getLam π₂) (getM0 π₁) (getM0 π₂)
        have hEq : (⟨(mkLevi (getLam π₁ * getLam π₂) ((getM0 π₂).trans (getM0 π₁))).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
            ⟨(mkLevi (getLam π₁) (getM0 π₁)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ *
            ⟨(mkLevi (getLam π₂) (getM0 π₂)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ :=
          Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hmul x)
        have hEq' := congrArg (projHom K V) hEq
        rw [map_mul, hgetM0_proj π₁, hgetM0_proj π₂] at hEq'
        exact hEq'
      obtain ⟨t, htV, -⟩ := hlevi_scalar (getLam π₁ * getLam π₂) (getLam (π₁ * π₂))
        ((getM0 π₂).trans (getM0 π₁)) (getM0 (π₁ * π₂))
        (fun x y => by simp only [LinearEquiv.trans_apply, hgetM0_B π₁, hgetM0_B π₂])
        (hgetM0_B (π₁ * π₂)) hmul_proj
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq, hpowSub_mem]
      refine ⟨t⁻¹, Subtype.ext (Units.ext ?_)⟩
      have hmeq : (getM0 (π₁ * π₂) : V₀ →ₗ[K] V₀) =
          t.1.1 • ((getM0 π₁ : V₀ →ₗ[K] V₀).comp (getM0 π₂ : V₀ →ₗ[K] V₀)) := by
        apply LinearMap.ext; intro v
        simpa [LinearEquiv.trans_apply, LinearMap.comp_apply] using htV v
      have hdet_eq : ((getM0 (π₁ * π₂)).det : K) =
          t.1.1 ^ (d - 2) * ((getM0 π₁).det : K) * ((getM0 π₂).det : K) := by
        rw [LinearEquiv.coe_det, hmeq]
        have hdet : LinearMap.det (t.1.1 •
            ((getM0 π₁ : V₀ →ₗ[K] V₀).comp (getM0 π₂ : V₀ →ₗ[K] V₀))) =
            t.1.1 ^ (d - 2) * ((getM0 π₁).det : K) * ((getM0 π₂).det : K) := by
          rw [LinearMap.det_smul, LinearMap.det_comp, ← LinearEquiv.coe_det, ← LinearEquiv.coe_det,
            hdimV₀]
          ring
        exact hdet
      simp only [Subgroup.coe_pow, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_mk,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul]
      change (t.1.1⁻¹) ^ (d - 2) = (((getM0 (π₁ * π₂)).det : K))⁻¹ * (((getM0 π₁).det : K) * ((getM0 π₂).det : K))
      rw [hdet_eq, inv_pow]
      have hd1 : ((getM0 π₁).det : K) ≠ 0 := (getM0 π₁).det.ne_zero
      have hd2 : ((getM0 π₂).det : K) ≠ 0 := (getM0 π₂).det.ne_zero
      field_simp [t.1.ne_zero, hd1, hd2] }

/-- Representation lemma for `K2 = φ_det.ker.map L_all.subtype`: every `π ∈ K2` is
`mkLevi lam m₀` with `m₀ ∈ SUV(V₀)` (`det m₀ = 1`). Extracted from `nk_partner_and_gens_su`;
`K2` enters through `hK2_mem2`, `U₁` through `hU₁_mem`, `φ_det` through `hφ_det_mk`, `powSub`
through `hpowSub_mem`. -/
private lemma hK2_rep_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    {d : ℕ} {B : V → V → K} {V₀ : Submodule K V}
    {H : Subgroup (Perm (ℙ K V))} {H₂ : Submodule K V}
    {σ : K ≃+* K}
    {U₁ : Subgroup Kˣ} {powSub : Subgroup U₁} [powSub.Normal]
    {L_all K2 : Subgroup H}
    {φ_det : L_all →* U₁ ⧸ powSub}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → V ≃ₗ[K] V}
    {getM0 : L_all → V₀ ≃ₗ[K] V₀} {getLam : L_all → Kˣ}
    {eHV : (H₂ × V₀) ≃ₗ[K] V} {eH₂ : (K × K) ≃ₗ[K] H₂}
    {s s' : V}
    (hB : IsHermitianForm σ B)
    (hdimV₀ : Module.finrank K V₀ = d - 2)
    (hU₁_mem : ∀ u : U₁, σ u.1.1 * u.1.1 = 1)
    (hdet_U₁ : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) → LinearEquiv.det m₀ ∈ U₁)
    (hgetM0_B : ∀ (π : L_all) (x y : V₀), B ((getM0 π) x).1 ((getM0 π) y).1 = B x.1 y.1)
    (hgetM0_proj : ∀ (π : L_all),
        projHom K V ⟨(mkLevi (getLam π) (getM0 π)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1)
    (mkLevi_apply : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (a b : K) (v : V₀),
        mkLevi lam m₀ (eHV (eH₂ (a, b), v)) =
          (lam.1 * a) • s + ((σ lam.1)⁻¹ * b) • s' + (m₀ v).1)
    (hφ_det_mk : ∀ (πL : L_all), φ_det πL =
        QuotientGroup.mk (s := powSub) ⟨(getM0 πL).det, hdet_U₁ (getM0 πL) (hgetM0_B πL)⟩)
    (hpowSub_mem : ∀ w : U₁, w ∈ powSub ↔ ∃ u : U₁, u ^ (d - 2) = w)
    (hK2_mem2 : ∀ π : K2, ∃ πL : L_all, πL ∈ φ_det.ker ∧ L_all.subtype πL = π.1) :
    ∀ π : K2, ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧
        projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1 := by
  intro π
  obtain ⟨πL, hker_d, hπeq⟩ := hK2_mem2 π
  have hker_mk : QuotientGroup.mk (s := powSub)
      ⟨(getM0 πL).det, hdet_U₁ (getM0 πL) (hgetM0_B πL)⟩ = 1 := by
    rw [show QuotientGroup.mk (s := powSub)
          ⟨(getM0 πL).det, hdet_U₁ (getM0 πL) (hgetM0_B πL)⟩ = φ_det πL from (hφ_det_mk πL).symm]
    exact hker_d
  obtain ⟨t, ht⟩ := (hpowSub_mem _).1 ((QuotientGroup.eq_one_iff _).1 hker_mk)
  let m₀ : V₀ ≃ₗ[K] V₀ := (getM0 πL).trans (LinearEquiv.smulOfNeZero K V₀ (t.1.1⁻¹) (inv_ne_zero t.1.ne_zero))
  refine ⟨t.1⁻¹ * getLam πL, m₀, fun x y => ?_, ?_, ?_⟩
  · change B (t.1.1⁻¹ • (getM0 πL x).1) (t.1.1⁻¹ • (getM0 πL y).1) = B x.1 y.1
    rw [hermitian_smul_left hB, hB.2.1, hgetM0_B πL, map_inv₀]
    have hσt : σ t.1.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 t.1.ne_zero
    have ht1 : σ t.1.1 * t.1.1 = 1 := hU₁_mem t
    field_simp [t.1.ne_zero, hσt]; linear_combination -B x.1 y.1 * ht1
  · have hmeq : (m₀ : V₀ →ₗ[K] V₀) = t.1.1⁻¹ • (getM0 πL : V₀ →ₗ[K] V₀) := by
      apply LinearMap.ext; intro v; rfl
    rw [hmeq, LinearMap.det_smul, hdimV₀, ← LinearEquiv.coe_det]
    have htd : ((getM0 πL).det : K) = t.1.1 ^ (d - 2) := by
      have := congrArg (fun u : U₁ => (u.1 : K)) ht.symm; simpa using this
    rw [htd, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ t.1.ne_zero)]
  · rw [← hπeq]
    change projHom K V ⟨(mkLevi (t.1⁻¹ * getLam πL) m₀).toEquiv, _⟩ = (πL.1.1 : Perm (ℙ K V))
    rw [← hgetM0_proj πL]
    ext P; induction P using Projectivization.ind with
    | h v hv =>
      rw [show projHom K V _ _ = Projectivization.mk K (mkLevi (t.1⁻¹ * getLam πL) m₀ v)
          (by intro h0; exact hv ((mkLevi (t.1⁻¹ * getLam πL) m₀).injective (by rw [h0, map_zero]))) from projPerm_mk _ v hv _,
        show projHom K V _ _ = Projectivization.mk K (mkLevi (getLam πL) (getM0 πL) v)
          (by intro h0; exact hv ((mkLevi (getLam πL) (getM0 πL)).injective (by rw [h0, map_zero]))) from projPerm_mk _ v hv _]
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t.1⁻¹, ?_⟩
      have hσt : σ t.1.1 * t.1.1 = 1 := hU₁_mem t
      have hσt_inv : (σ t.1.1)⁻¹ = t.1.1 := by
        have hσt0 : σ t.1.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 t.1.ne_zero
        field_simp [hσt0]; exact hσt.symm
      have hm₀_eq : ∀ v : V, mkLevi (t.1⁻¹ * getLam πL) m₀ v = ((((↑t : Kˣ)⁻¹) : K)) • mkLevi (getLam πL) (getM0 πL) v := by
        intro v
        obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
        obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
        rw [mkLevi_apply, mkLevi_apply]
        have hσt_inv' : σ t.1.1⁻¹ = t.1.1 := by rw [map_inv₀, hσt_inv]
        simp only [m₀, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, Submodule.coe_smul,
          smul_add, smul_smul, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hσt_inv', inv_inv]
        congr 1
        · congr 1
          · congr 1; ring
          · congr 1; rw [mul_inv_rev]; ring
      rw [hm₀_eq, Units.smul_def]
      congr 1
      exact Units.val_inv_eq_inv_val (t : Kˣ)

/-- Every `π ∈ K1 = φ_aut.ker.map B_sub.subtype` has a `K`-linear isometry `gL` fixing `K∙s`
and representing `π`. Extracted from `nk_partner_and_gens_su`; `K1` enters through `hK1_mem`
(with the `pgammaL_autHom` form of the kernel condition), `B_sub` through `hB_sub_mem`. -/
private lemma hK1_iso_aux
    {K : Type*} [Field K] [Fintype K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    {B : V → V → K} {H : Subgroup (Perm (ℙ K V))}
    {σ : K ≃+* K}
    {s s' : V} {s₀ : {P : ℙ K V // P ∈ SingPtsU B}}
    {B_sub K1 : Subgroup H}
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    (hB : IsHermitianForm σ B)
    (hH_le : H ≤ PGammaU K V B)
    (h2 : 2 ≤ Module.finrank K V)
    (hs0 : s ≠ 0) (hs's : B s' s = 1) (hss'_s : B s s' = 1)
    (hs₀ : s₀.1 = Projectivization.mk K s hs0)
    (hK1_mem : ∀ π : H, π ∈ K1 ↔ ∃ y : B_sub,
        pgammaL_autHom h2 ⟨y.1.1, (hH_le.trans (PGammaU_le_PGammaL B)) y.1.2⟩ = 1 ∧
        B_sub.subtype y = π)
    (hB_sub_mem : ∀ π' : H, π' ∈ B_sub ↔ π'.1 s₀.1 = s₀.1) :
    ∀ π : H, π ∈ K1 → ∃ gL : V ≃ₗ[K] V, (∀ x y, B (gL x) (gL y) = B x y) ∧
        gL s ∈ K ∙ s ∧ projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ = π.1 := by
  intro π hπ
  rw [hK1_mem] at hπ
  obtain ⟨⟨π', hπ'B⟩, hker, rfl⟩ := hπ
  obtain ⟨L, hL⟩ := exists_linear_of_pgammaL_autHom_eq_one h2 hker
  obtain ⟨g, ⟨hgGL, τ, c0, hc0, hsmul, hgB⟩, hproj⟩ := hH_le π'.2
  have ⟨_, hadd, _⟩ := hgGL
  have hπg : projHom K V ⟨g, hgGL⟩ = projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ := by
    rw [hL]; ext P; induction P using Projectivization.ind with
    | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; change projPerm ⟨g, hgGL⟩ _ = _; rw [projPerm_mk ⟨g, hgGL⟩ v hv hne', hmk]
  have hk : ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩⁻¹ * ⟨g, hgGL⟩ ∈ (projHom K V).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hπg, inv_mul_cancel]
  rw [gammaL_ker_projHom_eq_scalars h2] at hk
  obtain ⟨r, hr⟩ := hk
  have hg_eq : ∀ v, g v = r.1 • L v := fun v => by
    have h1 : ⟨g, hgGL⟩ = ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ * scalarHom K V r := by rw [hr]; group
    have h2' := Equiv.congr_fun (congrArg Subtype.val h1) v
    change g v = L (r.1 • v) at h2'; rw [h2', L.map_smul]
  have hτ1 : τ = RingEquiv.refl K := by
    ext a; have h1 := hsmul a s; rw [hg_eq, hg_eq, L.map_smul, smul_comm r.1 a] at h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h1.symm, RingEquiv.refl_apply, sub_self])).resolve_right
      (smul_ne_zero r.ne_zero (L.map_ne_zero_iff.2 hs0)))
  let c : K := c0 * (σ r.1 * r.1)⁻¹
  have hLB : ∀ x y, B (L x) (L y) = c * B x y := fun x y => by
    have h1 := hgB x y; rw [hg_eq, hg_eq, hτ1, RingEquiv.refl_apply,
      hermitian_smul_left hB, hB.2.1] at h1
    have hrσ : σ r.1 * r.1 ≠ 0 := mul_ne_zero ((map_ne_zero_iff σ σ.injective).2 r.ne_zero) r.ne_zero
    dsimp only [c]; field_simp [hrσ]; linear_combination h1
  have hc_fix : σ c = c := by
    have h1 := hLB s s'; rw [hss'_s, mul_one] at h1
    have h2' := hLB s' s; rw [hs's, mul_one] at h2'
    rw [← h1, ← hB.2.2.1, h2']
    exact h1.symm
  have hc_ne : c ≠ 0 := by
    intro h0; have := hLB s s'; rw [h0, zero_mul] at this
    exact one_ne_zero (α := K) (by
      have h1 := hB.2.2.2 (L s) fun w => by
        have := hLB s (L.symm w); rw [L.apply_symm_apply, h0, zero_mul] at this; exact this
      have := L.injective (h1.trans (map_zero L).symm)
      exact absurd this hs0)
  obtain ⟨t, ht⟩ := (hermitian_norm_trace_surjective σ hσ hne).1 c hc_fix
  have ht0 : t ≠ 0 := fun h0 => hc_ne (by rw [← ht, h0, map_zero, zero_mul])
  let gL : V ≃ₗ[K] V := L.trans (LinearEquiv.smulOfNeZero K V t⁻¹ (inv_ne_zero ht0))
  have hgL_apply : ∀ z : V, gL z = t⁻¹ • L z := fun z => rfl
  have hgLB : ∀ x y, B (gL x) (gL y) = B x y := fun x y => by
    rw [hgL_apply, hgL_apply]
    rw [hermitian_smul_left hB, hB.2.1, hLB, map_inv₀]
    have hσt : σ t ≠ 0 := (map_ne_zero_iff σ σ.injective).2 ht0
    rw [← ht]; field_simp [ht0, hσt]
  have hgp : projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ = π'.1 := by
    rw [← hL]; ext P; induction P using Projectivization.ind with
    | h v hv =>
      rw [show projHom K V ⟨gL.toEquiv, _⟩ _ = Projectivization.mk K (t⁻¹ • L v)
            (smul_ne_zero (inv_ne_zero ht0) (L.map_ne_zero_iff.2 hv)) from
          projPerm_mk _ v hv (by simpa [hgL_apply] using smul_ne_zero (inv_ne_zero ht0) (L.map_ne_zero_iff.2 hv)),
        show projHom K V ⟨L.toEquiv, _⟩ _ = Projectivization.mk K (L v) (L.map_ne_zero_iff.2 hv) from
          projPerm_mk _ v hv (L.map_ne_zero_iff.2 hv)]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 t⁻¹ (inv_ne_zero ht0), rfl⟩
  have hgs : gL s ∈ K ∙ s := by
    have h1 : projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ s₀.1 = s₀.1 := by
      rw [hgp]; exact (hB_sub_mem π').1 hπ'B
    rw [hs₀] at h1
    rw [show projHom K V ⟨gL.toEquiv, _⟩ (Projectivization.mk K s hs0) = Projectivization.mk K (gL s)
        (by simpa [hgL_apply] using smul_ne_zero (inv_ne_zero ht0) (L.map_ne_zero_iff.2 hs0)) from
      projPerm_mk _ s hs0 (by simpa [hgL_apply] using smul_ne_zero (inv_ne_zero ht0) (L.map_ne_zero_iff.2 hs0))] at h1
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h1
    exact Submodule.mem_span_singleton.2 ⟨a, ha⟩
  exact ⟨gL, hgLB, hgs, hgp⟩

/-- `suEichler s 0 c ∈ A_sub` for `c + σ c = 0` (transvections fixing `W₀` and `W₁` lie in `A_sub`).
Extracted from `nk_partner_and_gens_su`; `A_sub` enters through `hA_sub_mem`. -/
private lemma hTrans_in_A_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V] [FiniteDimensional K V]
    {k : ℕ} {σ : K ≃+* K}
    {B : V → V → K}
    {H : Subgroup (Perm (ℙ K V))}
    {Ω_sub : Set (SubspaceK K V k)}
    {W₀ W₁ : {W : SubspaceK K V k // W ∈ Ω_sub}}
    {actH : H →* Perm (SubspaceK K V k)}
    {A_sub : Subgroup H}
    {mkH : (g : V ≃ₗ[K] V) → g.toEquiv ∈ SUV K V B → H}
    {s : V}
    (hσ : σ.symm = σ) (hB : IsHermitianForm σ B)
    (h2 : 2 ≤ Module.finrank K V)
    (hss : B s s = 0) (hs_W0 : ∀ u ∈ W₀.1.1, B s u = 0)
    (hsup_eq : W₀.1.1 ⊔ W₁.1.1 = W₀.1.1 ⊔ (K ∙ s))
    (hA_sub_mem : ∀ π : H, π ∈ A_sub ↔ actH π W₀.1 = W₀.1 ∧ actH π W₁.1 = W₁.1)
    (hactH_mkH : ∀ (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B) (U : SubspaceK K V k),
        (actH (mkH g hg) U).1 = gammaMapSubspace ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ U.1) :
    ∀ (c : K) (hc : c + σ c = 0),
      mkH (suEichler hσ hB s 0 c hss (hermitian_zero_right hB s) (by rw [hermitian_zero_right hB, neg_zero]; exact hc))
        (suEichler_mem_SUV hσ hB s 0 c hss (hermitian_zero_right hB s)
          (by rw [hermitian_zero_right hB, neg_zero]; exact hc)) ∈ A_sub := by
  intro c hc
  let T := suEichler hσ hB s 0 c hss (hermitian_zero_right hB s) (by rw [hermitian_zero_right hB, neg_zero]; exact hc)
  have hT_SU : T.toEquiv ∈ SUV K V B :=
    suEichler_mem_SUV hσ hB s 0 c hss (hermitian_zero_right hB s) (by rw [hermitian_zero_right hB, neg_zero]; exact hc)
  have hT_fix : ∀ z : V, B s z = 0 → T z = z := fun z hsz => by
    rw [suEichler_apply_perp hσ hB s 0 c hss (hermitian_zero_right hB s)
      (by rw [hermitian_zero_right hB, neg_zero]; exact hc) hsz, hermitian_zero_left hB, zero_smul, add_zero]
  have hT_sub : ∀ (U : SubspaceK K V k), (∀ u ∈ U.1, B s u = 0) → actH (mkH T hT_SU) U = U := fun U hU => Subtype.ext (by
    rw [show (actH (mkH T hT_SU) U).1 = gammaMapSubspace ⟨T.toEquiv, GLV_le_GammaL K V ⟨T, rfl⟩⟩ U.1 from hactH_mkH T hT_SU U]
    apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace])
    intro z hz; rw [mem_gammaMapSubspace] at hz
    have h1 := hT_fix (T.symm z) (hU _ hz)
    rw [T.apply_symm_apply] at h1
    have hz' : T.symm z ∈ U.1 := hz
    rwa [← h1] at hz')
  refine (hA_sub_mem _).2 ⟨hT_sub W₀.1 hs_W0, hT_sub W₁.1 fun z hz => ?_⟩
  have hz' : z ∈ W₀.1.1 ⊔ K ∙ s := hsup_eq ▸ Submodule.mem_sup_right hz
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hz'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [hB.1, hB.2.1, hs_W0 u hu, hss]; ring

/-- `suEichler s u 0 ∈ M = closure (A_sub ∪ L_all)` for every singular `u ∈ V₀`, obtained by
conjugating the fixed `suEichler s v₀ 0 ∈ A_sub` by `mkLevi 1 m₀ ∈ L_all`. Extracted from
`nk_partner_and_gens_su`; `L_all` enters through `hL_all_intro`, `A_sub` through `hTrans_in_A`
and `hEv0_in_A`. -/
private lemma hSing_in_M_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V] [FiniteDimensional K V]
    {d k : ℕ} {σ : K ≃+* K} {B : V → V → K}
    {H : Subgroup (Perm (ℙ K V))}
    {Ω_sub : Set (SubspaceK K V k)}
    {W₀ W₁ : {W : SubspaceK K V k // W ∈ Ω_sub}}
    {s s' : V} {V₀ : Submodule K V}
    {eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K)}
    {B_V₀ : (Fin (d - 2) → K) → (Fin (d - 2) → K) → K}
    {A_sub L_all : Subgroup H}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → V ≃ₗ[K] V}
    {mkH : (g : V ≃ₗ[K] V) → g.toEquiv ∈ SUV K V B → H}
    {v₀ : V₀}
    (hσ : σ.symm = σ) (hB : IsHermitianForm σ B) (hB_V₀ : ∀ x y : V₀, B_V₀ (eV₀ x) (eV₀ y) = B x.1 y.1)
    (hss : B s s = 0)
    (hV₀ : ∀ v : V₀, B s v.1 = 0 ∧ B s' v.1 = 0)
    (hv₀_ne : v₀ ≠ 0) (hv₀_sing : B v₀.1 v₀.1 = 0)
    (hsup_eq : W₀.1.1 ⊔ W₁.1.1 = W₀.1.1 ⊔ (K ∙ s))
    (hs_W0 : ∀ u ∈ W₀.1.1, B s u = 0)
    (hmkLevi_B : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) → ∀ x y : V, B (mkLevi lam m₀ x) (mkLevi lam m₀ y) = B x y)
    (hmkLevi_det : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        LinearMap.det (mkLevi lam m₀ : V →ₗ[K] V) = lam.1 * (σ lam.1)⁻¹ * LinearMap.det (m₀ : V₀ →ₗ[K] V₀))
    (hmkLevi_s : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀), mkLevi lam m₀ s = lam.1 • s)
    (hmkLevi_V₀ : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (v : V₀), mkLevi lam m₀ v.1 = (m₀ v).1)
    (htransV₀ : ∀ (u v : Fin (d - 2) → K), u ≠ 0 → v ≠ 0 → B_V₀ u u = 0 → B_V₀ v v = 0 →
        ∃ g ∈ SUV K (Fin (d - 2) → K) B_V₀, g u = v)
    (hlift_SUV₀ : ∀ g0 ∈ SUV K (Fin (d - 2) → K) B_V₀, ∃ m₀ : V₀ ≃ₗ[K] V₀,
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧ ∀ v : V₀, m₀ v = eV₀.symm (g0 (eV₀ v)))
    (hmkH_coe : ∀ (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B),
        (mkH g hg).1 = projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩)
    (hTrans_in_A : ∀ (c : K) (hc : c + σ c = 0),
        mkH (suEichler hσ hB s 0 c hss (hermitian_zero_right hB s) (by rw [hermitian_zero_right hB, neg_zero]; exact hc))
          (suEichler_mem_SUV hσ hB s 0 c hss (hermitian_zero_right hB s)
            (by rw [hermitian_zero_right hB, neg_zero]; exact hc)) ∈ A_sub)
    (hEv0_in_A : mkH (suEichler hσ hB s v₀.1 0 hss (hV₀ v₀).1 (by rw [show v₀.1 = v₀.1 from rfl]; simpa using hv₀_sing))
        (suEichler_mem_SUV hσ hB s v₀.1 0 hss (hV₀ v₀).1 (by rw [show v₀.1 = v₀.1 from rfl]; simpa using hv₀_sing)) ∈ A_sub)
    (hL_all_intro : ∀ (m₀ : V₀ ≃ₗ[K] V₀) (hm : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1)
        (hd : LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1) (hSU : (mkLevi 1 m₀).toEquiv ∈ SUV K V B),
        mkH (mkLevi 1 m₀) hSU ∈ L_all) :
    ∀ (u : V₀) (hu : B u.1 u.1 = 0),
        mkH (suEichler hσ hB s u.1 0 hss (hV₀ u).1 (by simp [hu]))
          (suEichler_mem_SUV hσ hB s u.1 0 hss (hV₀ u).1 (by simp [hu])) ∈
        Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H)) := by
  let M : Subgroup H := Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H))
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0
    exact Subgroup.subset_closure (Or.inl (by convert hTrans_in_A 0 (by simp)))
  · obtain ⟨g0, hg0_SU, hg0_eq⟩ := htransV₀ (eV₀ v₀) (eV₀ u)
      (fun h0 => hv₀_ne (eV₀.injective (h0.trans (map_zero eV₀).symm)))
      (fun h0 => hu0 (eV₀.injective (h0.trans (map_zero eV₀).symm)))
      (by rw [hB_V₀]; exact hv₀_sing) (by rw [hB_V₀]; exact hu)
    obtain ⟨m₀, hm₀B, hm₀det, hm₀app⟩ := hlift_SUV₀ g0 hg0_SU
    have hmv0 : m₀ v₀ = u := by rw [hm₀app, hg0_eq, eV₀.symm_apply_apply]
    have hL_SU : (mkLevi 1 m₀).toEquiv ∈ SUV K V B :=
      ⟨⟨mkLevi 1 m₀, rfl, hmkLevi_B 1 m₀ hm₀B⟩,
       ⟨mkLevi 1 m₀, Units.ext (by rw [LinearEquiv.coe_det, hmkLevi_det, hm₀det]; simp), rfl⟩⟩
    have hL_in_M : mkH (mkLevi 1 m₀) hL_SU ∈ M :=
      Subgroup.subset_closure (Or.inr (hL_all_intro m₀ hm₀B hm₀det hL_SU))
    have hconj_eq : mkH (suEichler hσ hB s u.1 0 hss (hV₀ u).1 (by simp [hu]))
          (suEichler_mem_SUV hσ hB s u.1 0 hss (hV₀ u).1 (by simp [hu])) =
        mkH (mkLevi 1 m₀) hL_SU *
          mkH (suEichler hσ hB s v₀.1 0 hss (hV₀ v₀).1 (by rw [show v₀.1 = v₀.1 from rfl]; simpa using hv₀_sing))
            (suEichler_mem_SUV hσ hB s v₀.1 0 hss (hV₀ v₀).1 (by rw [show v₀.1 = v₀.1 from rfl]; simpa using hv₀_sing)) *
          (mkH (mkLevi 1 m₀) hL_SU)⁻¹ := by
      let Eu : V ≃ₗ[K] V := suEichler hσ hB s u.1 0 hss (hV₀ u).1 (by simp [hu])
      let Ev : V ≃ₗ[K] V := suEichler hσ hB s v₀.1 0 hss (hV₀ v₀).1 (by rw [show v₀.1 = v₀.1 from rfl]; simpa using hv₀_sing)
      let L : V ≃ₗ[K] V := mkLevi 1 m₀
      have hEu_SU : Eu.toEquiv ∈ SUV K V B :=
        suEichler_mem_SUV hσ hB s u.1 0 hss (hV₀ u).1 (by simp [hu])
      have hEv_SU : Ev.toEquiv ∈ SUV K V B :=
        suEichler_mem_SUV hσ hB s v₀.1 0 hss (hV₀ v₀).1 (by rw [show v₀.1 = v₀.1 from rfl]; simpa using hv₀_sing)
      change mkH Eu hEu_SU = mkH L hL_SU * mkH Ev hEv_SU * (mkH L hL_SU)⁻¹
      have hfun : ∀ y : V, Eu y = L (Ev (L.symm y)) := by
        intro y
        have h1 : L s = s := by rw [show L = mkLevi 1 m₀ from rfl, hmkLevi_s]; simp
        have h2' : L v₀.1 = u.1 := by rw [show L = mkLevi 1 m₀ from rfl, hmkLevi_V₀, hmv0]
        have hB1 : B s (L.symm y) = B s y := by
          rw [show L = mkLevi 1 m₀ from rfl, ← hmkLevi_B 1 m₀ hm₀B, (mkLevi 1 m₀).apply_symm_apply, h1]
        have hB2 : B v₀.1 (L.symm y) = B u.1 y := by
          rw [show L = mkLevi 1 m₀ from rfl, ← hmkLevi_B 1 m₀ hm₀B, (mkLevi 1 m₀).apply_symm_apply, h2']
        show y + (B u.1 y + 0 * B s y) • s - B s y • u.1 =
          mkLevi 1 m₀ ((mkLevi 1 m₀).symm y +
            (B v₀.1 ((mkLevi 1 m₀).symm y) + 0 * B s ((mkLevi 1 m₀).symm y)) • s -
            B s ((mkLevi 1 m₀).symm y) • v₀.1)
        rw [map_sub, map_add, map_smul, map_smul, (mkLevi 1 m₀).apply_symm_apply, h1, h2', hB1, hB2]
      have hG : (⟨Eu.toEquiv, GLV_le_GammaL K V ⟨Eu, rfl⟩⟩ : GammaL K V) =
          ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ * ⟨Ev.toEquiv, GLV_le_GammaL K V ⟨Ev, rfl⟩⟩ *
            (⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ : GammaL K V)⁻¹ := by
        apply Subtype.ext
        apply Equiv.ext
        intro y
        simpa [Equiv.Perm.mul_apply, LinearEquiv.trans_apply] using hfun y
      apply Subtype.ext
      calc (↑(mkH Eu hEu_SU) : Perm (ℙ K V))
          = projHom K V ⟨Eu.toEquiv, GLV_le_GammaL K V ⟨Eu, rfl⟩⟩ := hmkH_coe Eu hEu_SU
        _ = projHom K V (⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ *
              ⟨Ev.toEquiv, GLV_le_GammaL K V ⟨Ev, rfl⟩⟩ *
              (⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ : GammaL K V)⁻¹) := by rw [hG]
        _ = projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ *
              projHom K V ⟨Ev.toEquiv, GLV_le_GammaL K V ⟨Ev, rfl⟩⟩ *
              (projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩)⁻¹ := by rw [map_mul, map_mul, map_inv]
        _ = ↑((mkH L hL_SU * mkH Ev hEv_SU * (mkH L hL_SU)⁻¹ : H)) := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hmkH_coe L hL_SU, hmkH_coe Ev hEv_SU]
    rw [hconj_eq]
    exact M.mul_mem (M.mul_mem hL_in_M (Subgroup.subset_closure (Or.inl hEv0_in_A))) (M.inv_mem hL_in_M)

/-- Every `suEichler s e c` (`e ∈ V₀`, `c + σ c = -B e e`) lies in `M = closure (A_sub ∪ L_all)`,
by writing `e` as a finite combination of singular vectors and multiplying the `suEichler s _ 0`
factors. Extracted from `nk_partner_and_gens_su`. -/
private lemma hEich_in_M_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V] [FiniteDimensional K V]
    {σ : K ≃+* K} {B : V → V → K}
    {H : Subgroup (Perm (ℙ K V))}
    {s s' : V} {V₀ : Submodule K V}
    {A_sub L_all : Subgroup H}
    {mkH : (g : V ≃ₗ[K] V) → g.toEquiv ∈ SUV K V B → H}
    (hσ : σ.symm = σ) (hB : IsHermitianForm σ B) (hss : B s s = 0)
    (hV₀ : ∀ v : V₀, B s v.1 = 0 ∧ B s' v.1 = 0)
    (hspan : Submodule.span K {v : V₀ | B v.1 v.1 = 0} = ⊤)
    (hmkH_coe : ∀ (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B),
        (mkH g hg).1 = projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩)
    (hTrans_in_A : ∀ (c : K) (hc : c + σ c = 0),
        mkH (suEichler hσ hB s 0 c hss (hermitian_zero_right hB s) (by rw [hermitian_zero_right hB, neg_zero]; exact hc))
          (suEichler_mem_SUV hσ hB s 0 c hss (hermitian_zero_right hB s)
            (by rw [hermitian_zero_right hB, neg_zero]; exact hc)) ∈ A_sub)
    (hSing_in_M : ∀ (u : V₀) (hu : B u.1 u.1 = 0),
        mkH (suEichler hσ hB s u.1 0 hss (hV₀ u).1 (by simp [hu]))
          (suEichler_mem_SUV hσ hB s u.1 0 hss (hV₀ u).1 (by simp [hu])) ∈
        Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H))) :
    ∀ (e : V₀) (c : K) (hc : c + σ c = -B e.1 e.1),
        mkH (suEichler hσ hB s e.1 c hss (hV₀ e).1 hc)
          (suEichler_mem_SUV hσ hB s e.1 c hss (hV₀ e).1 hc) ∈
        Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H)) := by
  let M : Subgroup H := Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H))
  intro e c hc
  classical
  have hex_c : ∀ e' : V₀, ∃ (ce : K) (hce : ce + σ ce = -B e'.1 e'.1),
      mkH (suEichler hσ hB s e'.1 ce hss (hV₀ e').1 hce)
        (suEichler_mem_SUV hσ hB s e'.1 ce hss (hV₀ e').1 hce) ∈ M := fun e' => by
    have hmem_span : e' ∈ Submodule.span K {v : V₀ | B v.1 v.1 = 0} := by
      rw [hspan]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hmem_span
    obtain ⟨l, hl⟩ := hmem_span
    rw [← hl]
    have hlin : (Finsupp.linearCombination K Subtype.val) l = l.sum (fun a r => r • a.1) := rfl
    rw [hlin]
    have hsum_eq : (l.sum fun a r => r • a.1) = ∑ a ∈ l.support, l a • a.1 := rfl
    have hP : ∀ S : Finset {v : V₀ // B v.1 v.1 = 0},
        ∃ (ce : K)
          (hce : ce + σ ce = -B (∑ x ∈ S, l x • x.1).1 (∑ x ∈ S, l x • x.1).1),
          mkH (suEichler hσ hB s (∑ x ∈ S, l x • x.1).1 ce hss (hV₀ (∑ x ∈ S, l x • x.1)).1 hce)
            (suEichler_mem_SUV hσ hB s (∑ x ∈ S, l x • x.1).1 ce hss
              (hV₀ (∑ x ∈ S, l x • x.1)).1 hce) ∈ M := by
      intro S
      induction S using Finset.induction with
      | empty =>
        refine ⟨0, by simp [hermitian_zero_right hB], ?_⟩
        simp only [Finset.sum_empty]
        exact Subgroup.subset_closure (Or.inl (by convert hTrans_in_A 0 (by simp)))
      | insert a S haS ih =>
        obtain ⟨cS, hcS, hMS⟩ := ih
        simp only [Finset.sum_insert haS]
        let u1 : V₀ := l a • a.1
        let u2 : V₀ := ∑ x ∈ S, l x • x.1
        change ∃ (ce : K) (hce : ce + σ ce = -B (u1 + u2).1 (u1 + u2).1),
          mkH (suEichler hσ hB s (u1 + u2).1 ce hss (hV₀ (u1 + u2)).1 hce)
            (suEichler_mem_SUV hσ hB s (u1 + u2).1 ce hss (hV₀ (u1 + u2)).1 hce) ∈ M
        have hu1_sing : B u1.1 u1.1 = 0 := by
          change B (l a • a.1.1) (l a • a.1.1) = 0
          rw [hermitian_smul_left hB, hB.2.1, a.2, mul_zero, mul_zero]
        have hM1 : mkH (suEichler hσ hB s u1.1 0 hss (hV₀ u1).1 (by simp [hu1_sing]))
            (suEichler_mem_SUV hσ hB s u1.1 0 hss (hV₀ u1).1 (by simp [hu1_sing])) ∈ M :=
          hSing_in_M u1 hu1_sing
        have hc_sum : (0 + cS - B u1.1 u2.1) + σ (0 + cS - B u1.1 u2.1) =
            -B (u1 + u2).1 (u1 + u2).1 := by
          have h12 : σ (B u1.1 u2.1) = B u2.1 u1.1 := (hB.2.2.1 u2.1 u1.1).symm
          rw [Submodule.coe_add, hermitian_add_left hB, hB.1, hB.1, hu1_sing, map_sub, map_add, map_zero, h12]
          linear_combination hcS
        refine ⟨0 + cS - B u1.1 u2.1, hc_sum, ?_⟩
        · have heq : mkH (suEichler hσ hB s (u1 + u2).1 (0 + cS - B u1.1 u2.1) hss (hV₀ (u1 + u2)).1 hc_sum)
              (suEichler_mem_SUV hσ hB s (u1 + u2).1 (0 + cS - B u1.1 u2.1) hss (hV₀ (u1 + u2)).1 hc_sum) =
              mkH (suEichler hσ hB s u1.1 0 hss (hV₀ u1).1 (by simp [hu1_sing]))
                (suEichler_mem_SUV hσ hB s u1.1 0 hss (hV₀ u1).1 (by simp [hu1_sing])) *
              mkH (suEichler hσ hB s u2.1 cS hss (hV₀ u2).1 hcS)
                (suEichler_mem_SUV hσ hB s u2.1 cS hss (hV₀ u2).1 hcS) := by
            apply Subtype.ext
            rw [Subgroup.coe_mul, hmkH_coe _ _, hmkH_coe _ _, hmkH_coe _ _]
            rw [← map_mul]; congr 1; apply Subtype.ext; apply Equiv.ext; intro x
            exact (suEichler_comp hσ hB s u1.1 u2.1 0 cS hss (hV₀ u1).1 (hV₀ u2).1 (by simp [hu1_sing]) hcS x).symm
          rw [heq]; exact M.mul_mem hM1 hMS
    simp only [hsum_eq]
    exact hP l.support
  obtain ⟨ce, hce, hMe⟩ := hex_c e
  let d_c : K := c - ce
  have hdc : d_c + σ d_c = 0 := by
    dsimp only [d_c]; rw [map_sub]; linear_combination hc - hce
  have heq : mkH (suEichler hσ hB s e.1 c hss (hV₀ e).1 hc) (suEichler_mem_SUV hσ hB s e.1 c hss (hV₀ e).1 hc) =
      mkH (suEichler hσ hB s 0 d_c hss (hermitian_zero_right hB s) (by rw [hermitian_zero_right hB, neg_zero]; exact hdc))
        (suEichler_mem_SUV hσ hB s 0 d_c hss (hermitian_zero_right hB s)
          (by rw [hermitian_zero_right hB, neg_zero]; exact hdc)) *
      mkH (suEichler hσ hB s e.1 ce hss (hV₀ e).1 hce) (suEichler_mem_SUV hσ hB s e.1 ce hss (hV₀ e).1 hce) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, hmkH_coe _ _, hmkH_coe _ _, hmkH_coe _ _]
    rw [← map_mul]; congr 1; apply Subtype.ext; apply Equiv.ext; intro x
    have h1 := (suEichler_comp hσ hB s 0 e.1 d_c ce hss (hermitian_zero_right hB s) (hV₀ e).1
      (by rw [hermitian_zero_right hB, neg_zero]; exact hdc) hce x).symm
    simpa [d_c, hermitian_zero_left hB] using h1
  rw [heq]; exact M.mul_mem (Subgroup.subset_closure (Or.inl (hTrans_in_A d_c hdc))) hMe

/-- `K1 ≤ M = closure (A_sub ∪ L_all)`: every `π ∈ K1` factors as `E⁻¹ * (E * π)` with
`E ∈ M` (an Eichler map from `hEich_in_M`) and `E * π ∈ L_all`. Extracted from
`nk_partner_and_gens_su`; `L_all` enters through `hL_all_iff`. -/
private lemma hK1_le_M_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V] [FiniteDimensional K V]
    {σ : K ≃+* K} {B : V → V → K}
    {H : Subgroup (Perm (ℙ K V))}
    {s s' : V} {V₀ : Submodule K V} {H₂ : Submodule K V}
    {K1 A_sub L_all : Subgroup H}
    {eHV : (H₂ × V₀) ≃ₗ[K] V} {eH₂ : (K × K) ≃ₗ[K] H₂}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → V ≃ₗ[K] V}
    {mkH : (g : V ≃ₗ[K] V) → g.toEquiv ∈ SUV K V B → H}
    (hσ : σ.symm = σ) (hB : IsHermitianForm σ B)
    (hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0)
    (hσσ : ∀ a : K, σ (σ a) = a)
    (hs0 : s ≠ 0)
    (hss hss_s : B s s = 0) (hss' hss'_s : B s s' = 1)
    (hs's : B s' s = 1) (hs's'_s hs's' : B s' s' = 0)
    (hV₀ : ∀ v : V₀, B s v.1 = 0 ∧ B s' v.1 = 0)
    (hV₀_mem : ∀ x : V, x ∈ V₀ ↔ B s x = 0 ∧ B s' x = 0)
    (hmkH_coe : ∀ (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B),
        (mkH g hg).1 = projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩)
    (eHV_eH₂_apply : ∀ (a b : K) (v : V₀), eHV (eH₂ (a, b), v) = a • s + b • s' + v.1)
    (hmkLevi_s : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀), mkLevi lam m₀ s = lam.1 • s)
    (hmkLevi_s' : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀), mkLevi lam m₀ s' = (σ lam.1)⁻¹ • s')
    (hmkLevi_V₀ : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (v : V₀), mkLevi lam m₀ v.1 = (m₀ v).1)
    (hK1_iso : ∀ π : H, π ∈ K1 → ∃ gL : V ≃ₗ[K] V, (∀ x y, B (gL x) (gL y) = B x y) ∧
        gL s ∈ K ∙ s ∧ projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ = π.1)
    (hEich_in_M : ∀ (e : V₀) (c : K) (hc : c + σ c = -B e.1 e.1),
        mkH (suEichler hσ hB s e.1 c hss (hV₀ e).1 hc)
          (suEichler_mem_SUV hσ hB s e.1 c hss (hV₀ e).1 hc) ∈
        Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H)))
    (hL_all_iff : ∀ x : H, x ∈ L_all ↔ ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ y z : V₀, B (m₀ y).1 (m₀ z).1 = B y.1 z.1) ∧
        projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = x.1) :
    K1 ≤ Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H)) := by
  let M : Subgroup H := Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H))
  intro π hπK1
  obtain ⟨gL, hgLB, hgs, hgp⟩ := hK1_iso π hπK1
  obtain ⟨lam0, hlam0⟩ := Submodule.mem_span_singleton.1 hgs
  have hlam0_ne : lam0 ≠ 0 := fun h0 => hs0 (gL.injective (by rw [← hlam0, h0, zero_smul, map_zero]))
  let lam : Kˣ := Units.mk0 lam0 hlam0_ne
  have hgL_s : gL s = lam.1 • s := hlam0.symm
  obtain ⟨⟨hh', w⟩, hgs'_eq⟩ := eHV.surjective (gL s')
  obtain ⟨⟨α, β⟩, rfl⟩ := eH₂.surjective hh'
  have hgs'_exp : gL s' = α • s + β • s' + w.1 := by rw [← hgs'_eq, eHV_eH₂_apply]
  have hβ : β = (σ lam.1)⁻¹ := by
    have h1 := hgLB s s'
    rw [hgL_s, hgs'_exp, hermitian_smul_left hB, hB.1, hB.1, hB.2.1, hB.2.1, hss, hss', (hV₀ w).1] at h1
    have hσlam : σ lam.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 lam.ne_zero
    apply mul_left_cancel₀ hσlam
    rw [mul_inv_cancel₀ hσlam]; linear_combination h1
  let e_u : V₀ := (σ lam.1) • w
  let c_u : K := -(σ lam.1) * α - (lam.1 * σ lam.1) * B w.1 w.1
  have hc_u : c_u + σ c_u = -B e_u.1 e_u.1 := by
    have h0 := hgLB s' s'
    rw [hgs'_exp, hβ, hs's'] at h0
    simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hss_s, hs's'_s,
      hss'_s, hs's, (hV₀ w).1, (hV₀ w).2, (hSym s w.1).1 (hV₀ w).1, (hSym s' w.1).1 (hV₀ w).2, map_inv₀, hσσ] at h0
    have hσlam : σ lam.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 lam.ne_zero
    have h0' : σ lam.1 * α + lam.1 * σ α + lam.1 * σ lam.1 * B w.1 w.1 = 0 := by
      have h2 := congrArg (fun x => lam.1 * σ lam.1 * x) h0
      field_simp [lam.ne_zero, hσlam] at h2
      linear_combination h2
    have hBeu : B e_u.1 e_u.1 = lam.1 * σ lam.1 * B w.1 w.1 := by
      change B (σ lam.1 • w.1) (σ lam.1 • w.1) = _
      rw [hermitian_smul_left hB, hB.2.1, hσσ]; ring
    dsimp only [c_u]
    rw [hBeu, map_sub, map_mul, map_neg, map_mul, map_mul, hσσ, hermitian_self_fixed hB]
    linear_combination -h0'
  let E := suEichler hσ hB s e_u.1 c_u hss (hV₀ e_u).1 hc_u
  have hE_SU : E.toEquiv ∈ SUV K V B := suEichler_mem_SUV hσ hB s e_u.1 c_u hss (hV₀ e_u).1 hc_u
  have hE_M : mkH E hE_SU ∈ M := hEich_in_M e_u c_u hc_u
  let lL : V ≃ₗ[K] V := gL.trans E
  have hlL_B : ∀ x y, B (lL x) (lL y) = B x y := fun x y => by
    have hEB : ∀ a b, B (E a) (E b) = B a b := by
      obtain ⟨⟨L', hL'eq, hL'B⟩, -⟩ := hE_SU
      intro a b; have h1 : E = L' := LinearEquiv.ext fun z => Equiv.congr_fun hL'eq z; rw [h1]; exact hL'B a b
    exact (hEB (gL x) (gL y)).trans (hgLB x y)
  have hlL_s : lL s = lam.1 • s := by
    change E (gL s) = _; rw [hgL_s, map_smul, suEichler_apply_perp hσ hB s e_u.1 c_u hss (hV₀ e_u).1 hc_u hss,
      (hSym s e_u.1).1 (hV₀ e_u).1, zero_smul, add_zero]
  have hlL_s' : lL s' = (σ lam.1)⁻¹ • s' := by
    change E (gL s') = _; rw [hgs'_exp, hβ]
    change (α • s + (σ lam.1)⁻¹ • s' + w.1) +
        (B e_u.1 (α • s + (σ lam.1)⁻¹ • s' + w.1) + c_u * B s (α • s + (σ lam.1)⁻¹ • s' + w.1)) • s -
        B s (α • s + (σ lam.1)⁻¹ • s' + w.1) • e_u.1 = (σ lam.1)⁻¹ • s'
    have hBs_val : B s (α • s + (σ lam.1)⁻¹ • s' + w.1) = (σ lam.1)⁻¹ := by
      rw [hB.1, hB.1, hB.2.1, hB.2.1, hss, hss', (hV₀ w).1]; ring
    have hBe_val : B e_u.1 (α • s + (σ lam.1)⁻¹ • s' + w.1) = lam.1 * B w.1 w.1 := by
      rw [hB.1, hB.1, hB.2.1, hB.2.1, (hSym s e_u.1).1 (hV₀ e_u).1, (hSym s' e_u.1).1 (hV₀ e_u).2]
      change _ + _ + B (σ lam.1 • w.1) w.1 = _
      rw [hermitian_smul_left hB, hσσ]; ring
    rw [hBs_val, hBe_val]
    have hσlam : σ lam.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 lam.ne_zero
    have hsc : α + (lam.1 * B w.1 w.1 + c_u * (σ lam.1)⁻¹) = 0 := by
      dsimp only [c_u]; field_simp [hσlam]; ring
    have hw_cancel : w.1 - (σ lam.1)⁻¹ • e_u.1 = 0 := by
      change w.1 - (σ lam.1)⁻¹ • (σ lam.1 • w.1) = 0
      rw [smul_smul, inv_mul_cancel₀ hσlam, one_smul, sub_self]
    calc (α • s + (σ lam.1)⁻¹ • s' + w.1) + (lam.1 * B w.1 w.1 + c_u * (σ lam.1)⁻¹) • s - (σ lam.1)⁻¹ • e_u.1
        = (σ lam.1)⁻¹ • s' + (α + (lam.1 * B w.1 w.1 + c_u * (σ lam.1)⁻¹)) • s + (w.1 - (σ lam.1)⁻¹ • e_u.1) := by module
      _ = (σ lam.1)⁻¹ • s' := by rw [hsc, hw_cancel, zero_smul, add_zero, add_zero]
  have hlL_V₀_mem : ∀ v : V₀, lL v.1 ∈ V₀ := fun v => by
    have hσlam : σ lam.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 lam.ne_zero
    refine (hV₀_mem _).2 ⟨?_, ?_⟩
    · have h1 := hlL_B s v.1; rw [hlL_s, hermitian_smul_left hB, (hV₀ v).1] at h1
      exact (mul_eq_zero.1 h1).resolve_left hσlam
    · have h1 := hlL_B s' v.1; rw [hlL_s', hermitian_smul_left hB, map_inv₀, hσσ, (hV₀ v).2] at h1
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero lam.ne_zero)
  have hlL_symm_V₀ : ∀ v : V₀, lL.symm v.1 ∈ V₀ := fun v => by
    have hσlam : σ lam.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 lam.ne_zero
    refine (hV₀_mem _).2 ⟨?_, ?_⟩
    · have h1 := hlL_B s (lL.symm v.1); rw [hlL_s, lL.apply_symm_apply, hermitian_smul_left hB, (hV₀ v).1, mul_zero] at h1
      exact h1.symm
    · have h1 := hlL_B s' (lL.symm v.1); rw [hlL_s', lL.apply_symm_apply, hermitian_smul_left hB, (hV₀ v).2, mul_zero] at h1
      exact h1.symm
  let m₀ : V₀ ≃ₗ[K] V₀ :=
    { toFun := fun v => ⟨lL v.1, hlL_V₀_mem v⟩
      invFun := fun v => ⟨lL.symm v.1, hlL_symm_V₀ v⟩
      map_add' := fun _ _ => Subtype.ext (lL.map_add _ _)
      map_smul' := fun _ _ => Subtype.ext (lL.map_smul _ _)
      left_inv := fun v => Subtype.ext (lL.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (lL.apply_symm_apply v.1) }
  have hlL_eq : lL = mkLevi lam m₀ := by
    ext v; obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
    have hR : eHV (eH₂ (a, b), hv2) = a • s + b • s' + hv2.1 := eHV_eH₂_apply a b hv2
    rw [hR, map_add, map_add, map_smul, map_smul, hlL_s, hlL_s',
      map_add, map_add, map_smul, map_smul, hmkLevi_s, hmkLevi_s', hmkLevi_V₀]; rfl
  have hprod_L : mkH E hE_SU * π ∈ L_all := by
    refine (hL_all_iff (mkH E hE_SU * π)).2 ⟨lam, m₀, fun x y => hlL_B x.1 y.1, ?_⟩
    have hEq : (⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
        ⟨E.toEquiv, GLV_le_GammaL K V ⟨E, rfl⟩⟩ * ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ :=
      Subtype.ext (Equiv.ext fun x => (LinearEquiv.congr_fun hlL_eq x).symm)
    rw [hEq, map_mul, hgp]
    rw [Subgroup.coe_mul, hmkH_coe E hE_SU]
  have hπ_eq : π = (mkH E hE_SU)⁻¹ * (mkH E hE_SU * π) := by group
  rw [hπ_eq]; exact M.mul_mem (M.inv_mem hE_M) (Subgroup.subset_closure (Or.inr hprod_L))

/-- `K3 = φ_PSU.ker.map K2.subtype` is contained in the torus `Kˣ`: every `π ∈ K3` is the
projectivization of some `mkLevi μ (refl V₀)`, `μ ∈ Kˣ`. Extracted from `nk_partner_and_gens_su`
so its pointwise arithmetic tail has its own heartbeat budget; `K3` enters through `hK3_mem`. -/
private lemma hK3_torus_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V] [FiniteDimensional K V]
    {d : ℕ} [Nontrivial (Fin (d - 2) → K)]
    {σ : K ≃+* K} {B : V → V → K}
    {H : Subgroup (Perm (ℙ K V))}
    {V₀ : Submodule K V} {H₂ : Submodule K V}
    {eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K)}
    {B_V₀ : (Fin (d - 2) → K) → (Fin (d - 2) → K) → K}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → V ≃ₗ[K] V}
    {K2 K3 : Subgroup H}
    {φ_PSU : K2 →* PSU K (Fin (d - 2) → K) B_V₀}
    {eHV : (H₂ × V₀) ≃ₗ[K] V} {eH₂ : (K × K) ≃ₗ[K] H₂}
    {s s' : V}
    (hσ : σ.symm = σ) (hB : IsHermitianForm σ B) (hd24 : 24 ≤ d)
    (hpair : ∃ u v : V₀, u ≠ 0 ∧ B u.1 u.1 = 0 ∧ B v.1 v.1 = 0 ∧ B u.1 v.1 = 1)
    (hdimV₀ : Module.finrank K V₀ = d - 2)
    (hK2_rep : ∀ π : K2, ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧
        projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1)
    (hφ_PSU_val : ∀ (π : K2),
        (φ_PSU π).1 = projHom K (Fin (d - 2) → K)
          ⟨(eV₀.symm.trans ((Classical.choose (Classical.choose_spec (hK2_rep π))).trans eV₀)).toEquiv,
            GLV_le_GammaL K _ ⟨_, rfl⟩⟩)
    (hK3_mem : ∀ π : K3, ∃ π2 : K2, π2 ∈ φ_PSU.ker ∧ K2.subtype π2 = π.1)
    (eHV_eH₂_apply : ∀ (a b : K) (v : V₀), eHV (eH₂ (a, b), v) = a • s + b • s' + v.1)
    (mkLevi_apply : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (a b : K) (v : V₀),
        mkLevi lam m₀ (eHV (eH₂ (a, b), v)) =
          (lam.1 * a) • s + ((σ lam.1)⁻¹ * b) • s' + (m₀ v).1) :
    ∀ π : K3, ∃ μ : Kˣ, projHom K V ⟨(mkLevi μ (LinearEquiv.refl K V₀)).toEquiv,
        GLV_le_GammaL K V ⟨mkLevi μ (LinearEquiv.refl K V₀), rfl⟩⟩ = π.1.1 := by
  have hGL : ∀ μ : Kˣ, (mkLevi μ (LinearEquiv.refl K V₀)).toEquiv ∈ GammaL K V :=
    fun μ => GLV_le_GammaL K V ⟨mkLevi μ (LinearEquiv.refl K V₀), rfl⟩
  have hGL' : ∀ (μ : Kˣ) (m : V₀ ≃ₗ[K] V₀), (mkLevi μ m).toEquiv ∈ GammaL K V :=
    fun μ m => GLV_le_GammaL K V ⟨mkLevi μ m, rfl⟩
  intro π
  obtain ⟨π2, hker_p, hπeq⟩ := hK3_mem π
  set lam := Classical.choose (hK2_rep π2); set m₀ := Classical.choose (Classical.choose_spec (hK2_rep π2))
  obtain ⟨hm₀B, -, hm₀p⟩ := Classical.choose_spec (Classical.choose_spec (hK2_rep π2))
  let L0 : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K) := eV₀.symm.trans (m₀.trans eV₀)
  have hL0_ker : ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ ∈ (projHom K (Fin (d - 2) → K)).ker := by
    rw [MonoidHom.mem_ker]
    have h1 : (φ_PSU π2).1 = projHom K (Fin (d - 2) → K)
        ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ := by
      simpa [L0, m₀] using hφ_PSU_val π2
    have h2 : (φ_PSU π2).1 = 1 := by
      have := congrArg Subtype.val hker_p
      simpa using this
    rw [← h1]; exact h2
  rw [gammaL_ker_projHom_eq_scalars (by rw [Module.finrank_fin_fun]; omega)] at hL0_ker
  obtain ⟨t, ht⟩ := hL0_ker
  have hm₀_eq : ∀ v : V₀, m₀ v = t.1 • v := fun v => by
    have h1 := Equiv.congr_fun (congrArg Subtype.val ht) (eV₀ v)
    simp only [scalarHom_apply, Units.smul_def, L0, LinearEquiv.trans_apply, Equiv.trans_apply,
      LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply, ← map_smul] at h1
    exact (eV₀.injective h1).symm
  have ht_U₁ : σ t.1 * t.1 = 1 := by
    obtain ⟨u, v, -, -, -, huv⟩ := hpair
    have h1 := hm₀B u v; rw [hm₀_eq u, hm₀_eq v] at h1
    change B (t.1 • u.1) (t.1 • v.1) = B u.1 v.1 at h1
    rw [hermitian_smul_left hB, hB.2.1, huv, mul_one] at h1; exact h1
  refine ⟨t⁻¹ * lam, ?_⟩
  rw [← hπeq]
  change (projHom K V) ⟨(mkLevi (t⁻¹ * lam) (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = ↑↑π2
  rw [← hm₀p]
  refine Eq.symm ?_
  ext P; induction P using Projectivization.ind with
  | h v hv =>
    obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
    let gA : GammaL K V :=
      ⟨(mkLevi (t⁻¹ * lam) (LinearEquiv.refl K V₀)).toEquiv, hGL (t⁻¹ * lam)⟩
    let gB : GammaL K V := ⟨(mkLevi lam m₀).toEquiv, hGL' lam m₀⟩
    rw [show projHom K V gA (Projectivization.mk K (eHV (eH₂ (a, b), hv2)) hv) =
          Projectivization.mk K (mkLevi (t⁻¹ * lam) (LinearEquiv.refl K V₀) (eHV (eH₂ (a, b), hv2)))
            (GammaL_apply_ne_zero gA hv)
          from projPerm_mk gA _ hv _,
      show projHom K V gB (Projectivization.mk K (eHV (eH₂ (a, b), hv2)) hv) =
          Projectivization.mk K (mkLevi lam m₀ (eHV (eH₂ (a, b), hv2))) (GammaL_apply_ne_zero gB hv)
          from projPerm_mk gB _ hv _]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t, ?_⟩
    change t.1 • mkLevi (t⁻¹ * lam) (LinearEquiv.refl K V₀) (eHV (eH₂ (a, b), hv2)) =
      mkLevi lam m₀ (eHV (eH₂ (a, b), hv2))
    rw [mkLevi_apply, mkLevi_apply]
    have hσt_inv : (σ t.1)⁻¹ = t.1 := by
      have hσt0 : σ t.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 t.ne_zero
      field_simp [hσt0]; exact ht_U₁.symm
    simp only [LinearEquiv.refl_apply, hm₀_eq hv2, Units.val_mul, Units.val_inv_eq_inv_val,
      smul_add, smul_smul, map_mul, map_inv₀, hσt_inv, mul_inv, mul_inv_cancel₀ t.ne_zero,
      inv_mul_cancel₀ t.ne_zero, mul_one, one_mul, one_smul]
    have ht0 : ((t : Kˣ) : K) ≠ 0 := (t : Kˣ).ne_zero
    have hc1 : ((t : Kˣ) : K) * (((t : Kˣ) : K)⁻¹ * ↑lam * a) = ↑lam * a := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    have hc2 : ((t : Kˣ) : K) * (((t : Kˣ) : K)⁻¹ * (σ ↑lam)⁻¹ * b) = (σ ↑lam)⁻¹ * b := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    rw [hc1, hc2]
    rw [Submodule.coe_smul]

/-- The GammaL element `mkLevi μ (refl V₀)` packaged with its linearity, as a function of `μ`.
Hoisted so the `hK3_torus` statement does not re-elaborate the `GLV_le_GammaL` literal per `μ`. -/
private def gT_aux
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V]
    {V₀ : Submodule K V}
    {mkLevi : Kˣ → (V₀ ≃ₗ[K] V₀) → V ≃ₗ[K] V}
    (hmkLevi_GL : ∀ μ : Kˣ, (mkLevi μ (LinearEquiv.refl K V₀)).toEquiv ∈ GammaL K V) :
    Kˣ → GammaL K V :=
  fun μ => ⟨(mkLevi μ (LinearEquiv.refl K V₀)).toEquiv, hmkLevi_GL μ⟩

set_option maxHeartbeats 1000000 in
/-- Complete partner-pair, incidence, and `≤ 5` Levi-generator theorem for `PSU ≤ H ≤ PΓU` acting
on a non-degenerate `k`-subspace orbit `Ω_sub ⊆ NondegHerm B k` (`24 ≤ d`, `1 ≤ k`, `4 * k + 10 ≤ d`). -/
theorem nk_partner_and_gens_su (hPrimLit : PrimitiveLiterature)
    {p f d k : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd24 : 24 ≤ d)
    (hk1 : 1 ≤ k) (h4k10 : 4 * k + 10 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    (H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))))
    (hPSU : PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ H)
    (hH_le : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    (Ω_sub : Set (SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) k))
    (hΩ_sub : Ω_sub ⊆ NondegHerm B k)
    (h2 : 2 ≤ Module.finrank (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))
    [Nontrivial (Fin d → GaloisField p (2 * f))]
    (hinv : ∀ π ∈ (H.subgroupOf (PGammaL (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))).map
      (subspaceActHom (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) h2 k),
      ∀ W, W ∈ Ω_sub ↔ π W ∈ Ω_sub)
    (htransΩ : ∀ W₁ W₂ : {W : SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) k // W ∈ Ω_sub},
      ∃ π : H, subspaceActHom (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) h2 k
        ⟨π.1, (hH_le.trans (PGammaU_le_PGammaL B)) π.2⟩ W₁.1 = W₂.1)
    (W₀ : {W : SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) k // W ∈ Ω_sub}) :
    let K := GaloisField p (2 * f)
    let V := Fin d → K
    haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaU_le_PGammaL B)))
    ∃ (s₀ : {P : ℙ K V // P ∈ SingPtsU B}) (W₁ : {W : SubspaceK K V k // W ∈ Ω_sub}),
      W₁ ≠ W₀ ∧
      (∀ π : H, actH π W₀.1 = W₀.1 → actH π W₁.1 = W₁.1 → π.1 s₀.1 = s₀.1) ∧
      GenOverLE
        ({ carrier := {π : H | actH π W₀.1 = W₀.1 ∧ actH π W₁.1 = W₁.1}
           one_mem' := by simp
           mul_mem' := fun {a b} ha hb => by simp [map_mul, ha.1, hb.1, ha.2, hb.2]
           inv_mem' := fun {a} ha => by
             refine ⟨?_, ?_⟩
             · have := congrArg (fun W => (actH a : Perm (SubspaceK K V k))⁻¹ W) ha.1
               simpa [map_inv] using this.symm
             · have := congrArg (fun W => (actH a : Perm (SubspaceK K V k))⁻¹ W) ha.2
               simpa [map_inv] using this.symm } : Subgroup H)
        ({ carrier := {π : H | π.1 s₀.1 = s₀.1}
           one_mem' := rfl
           mul_mem' := fun {a b} ha hb => by change a.1 (b.1 s₀.1) = s₀.1; rw [hb, ha]
           inv_mem' := fun {a} ha => by
             change a.1⁻¹ s₀.1 = s₀.1
             have := congrArg (fun P => (a.1 : Perm _)⁻¹ P) ha
             rw [perm_inv_apply_self a.1] at this
             exact this.symm } : Subgroup H)
        5 ∧
      (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ u ∈ W.1.1, B s₀.1.rep u = 0) ↔ ∃ π : H, π.1 s₀.1 = s₀.1 ∧ actH π W₀.1 = W.1) ∧
      (∀ P₁ P₂ : {P : ℙ K V // P ∈ SingPtsU B},
        (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
          (∀ u ∈ W.1.1, B P₁.1.rep u = 0) ↔ (∀ u ∈ W.1.1, B P₂.1.rep u = 0)) → P₁ = P₂) ∧
      (∀ U₁ U₂ : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ P : {P : ℙ K V // P ∈ SingPtsU B},
          (∀ u ∈ U₁.1.1, B P.1.rep u = 0) ↔ (∀ u ∈ U₂.1.1, B P.1.rep u = 0)) → U₁ = U₂) := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  letI : Fintype K := Fintype.ofFinite K
  letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let actH : H →* Perm (SubspaceK K V k) :=
    (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaU_le_PGammaL B)))
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    rw [hB.2.2.1 y x]; exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rwa [map_zero])⟩
  have hσσ : ∀ a : K, σ (σ a) = a := herm_sigma_invol hσ
  have hW0_nd : ∀ u ∈ W₀.1.1, (∀ v ∈ W₀.1.1, B u v = 0) → u = 0 := hΩ_sub W₀.2
  -- Helper: nondegenerate orthogonal complement `U^⊥` for any nondegenerate subspace `U ≤ V`.
  have hperp_compl := nk_su_perp_compl hB
  -- Step 1: Pick a hyperbolic pair `(s, s')` in `W₀^⊥`, define `H₂ = K∙s ⊔ K∙s'`, `V₀ = H₂^⊥` (`W₀ ≤ V₀`).
  let W0p : Submodule K V :=
    { carrier := {v | ∀ u ∈ W₀.1.1, B u v = 0}
      add_mem' := fun ha hb u hu => by change B u (_ + _) = 0; rw [hB.1, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => hermitian_zero_right hB u
      smul_mem' := fun r _ ha u hu => by change B u (r • _) = 0; rw [hB.2.1, ha u hu, mul_zero] }
  obtain ⟨hcomplW0, hdimW0p, hBW0p⟩ := hperp_compl W₀.1.1 hW0_nd
  have hdimW0p_ge : 4 ≤ Module.finrank K W0p := by rw [hdimW0p, W₀.1.2]; omega
  obtain ⟨sW, s'W, hsW0, hss, hs's', hss'⟩ :=
    exists_hyp_pair_herm hf hσ hne hBW0p (le_trans (by norm_num) hdimW0p_ge)
  let s : V := sW.1
  let s' : V := s'W.1
  have hs0 : s ≠ 0 := fun h0 => hsW0 (Subtype.ext h0)
  have hs's : B s' s = 1 := by rw [hB.2.2.1, hss', map_one]
  have hss_s : B s s = 0 := hss
  have hss'_s : B s s' = 1 := hss'
  have hs's'_s : B s' s' = 0 := hs's'
  have hs'0 : s' ≠ 0 := fun h0 => one_ne_zero (by
    have h0' : s'W.1 = 0 := h0
    rw [← hss', h0']
    exact hermitian_zero_right hB sW)
  have hW0_s : ∀ u ∈ W₀.1.1, B u s = 0 := sW.2
  have hW0_s' : ∀ u ∈ W₀.1.1, B u s' = 0 := s'W.2
  have hs_W0 : ∀ u ∈ W₀.1.1, B s u = 0 := fun u hu => (hSym u s).1 (hW0_s u hu)
  have hs'_W0 : ∀ u ∈ W₀.1.1, B s' u = 0 := fun u hu => (hSym u s').1 (hW0_s' u hu)
  let s₀P : ℙ K V := Projectivization.mk K s hs0
  have hs₀_sing : s₀P ∈ SingPtsU B := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep s₀P)
    change B s₀P.rep s₀P.rep = 0
    rw [← hc, Units.smul_def, hermitian_smul_left hB, hB.2.1, hss, mul_zero, mul_zero]
  let s₀ : {P : ℙ K V // P ∈ SingPtsU B} := ⟨s₀P, hs₀_sing⟩
  have hs₀_rep : ∃ c : Kˣ, s₀.1.rep = (c : K) • s := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep s₀P)
    exact ⟨c, hc.symm⟩
  -- Hyperbolic plane `H₂` and orthogonal complement `V₀ = H₂^⊥` (`W₀ ≤ V₀`, `dim V₀ = d - 2 ≥ 22`):
  let H₂ : Submodule K V := K ∙ s ⊔ K ∙ s'
  let V₀ : Submodule K V :=
    { carrier := {v | B s v = 0 ∧ B s' v = 0}
      add_mem' := fun ha hb => ⟨by rw [hB.1, ha.1, hb.1, add_zero], by rw [hB.1, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨hermitian_zero_right hB s, hermitian_zero_right hB s'⟩
      smul_mem' := fun r _ ha => ⟨by rw [hB.2.1, ha.1, mul_zero], by rw [hB.2.1, ha.2, mul_zero]⟩ }
  have hW0_le_V₀ : W₀.1.1 ≤ V₀ := fun u hu => ⟨hs_W0 u hu, hs'_W0 u hu⟩
  have hcompl_HV : IsCompl H₂ V₀ := ⟨by
    rw [Submodule.disjoint_def]; intro z hz1 hz2
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hz1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz₂
    have h1 : b = 0 := by have := hz2.1; rw [hB.1, hB.2.1, hB.2.1, hss, hss'] at this; simpa using this
    have h2' : a = 0 := by have := hz2.2; rw [hB.1, hB.2.1, hB.2.1, hs's, hs's'] at this; simpa using this
    simp [h1, h2'], codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x =>
      Submodule.mem_sup.2 ⟨B s' x • s + B s x • s',
        Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨B s' x, rfl⟩))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨B s x, rfl⟩)),
        x - B s' x • s - B s x • s',
        ⟨by simp only [hermitian_sub_right hB, hB.2.1, hss_s, hss'_s]; ring,
         by simp only [hermitian_sub_right hB, hB.2.1, hs's, hs's'_s]; ring⟩,
        by abel⟩)⟩
  let eHV : (H₂ × V₀) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl H₂ V₀ hcompl_HV
  have hsH : s ∈ H₂ := Submodule.mem_sup_left (Submodule.mem_span_singleton_self s)
  have hs'H : s' ∈ H₂ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self s')
  let eH₂ : (K × K) ≃ₗ[K] H₂ :=
    { toFun := fun p => ⟨p.1 • s + p.2 • s', Submodule.add_mem _ (H₂.smul_mem _ hsH) (H₂.smul_mem _ hs'H)⟩
      invFun := fun z => (B s' z.1, B s z.1)
      map_add' := fun p q => Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, add_smul, Submodule.coe_add]
        abel)
      map_smul' := fun _ _ => Subtype.ext (by dsimp; module)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp; rw [hB.1, hB.2.1, hB.2.1, hs's, hs's']; ring)
        (by dsimp; rw [hB.1, hB.2.1, hB.2.1, hss, hss']; ring)
      right_inv := fun z => Subtype.ext (by
        obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := Submodule.mem_sup.1 z.2
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz₁
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz₂
        rw [← hz]; dsimp
        have ha : B s' (a • s + b • s') = a := by rw [hB.1, hB.2.1, hB.2.1, hs's, hs's'_s]; ring
        have hb : B s (a • s + b • s') = b := by rw [hB.1, hB.2.1, hB.2.1, hss_s, hss'_s]; ring
        have ha' : B s' (z : V) = a := by rw [← hz]; exact ha
        have hb' : B s (z : V) = b := by rw [← hz]; exact hb
        rw [ha', hb']) }
  have hdimH₂ : Module.finrank K H₂ = 2 := by
    rw [← LinearEquiv.finrank_eq eH₂]; simp [Module.finrank_prod]
  have hdimV₀ : Module.finrank K V₀ = d - 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq H₂ V₀
    rw [hcompl_HV.disjoint.eq_bot, hcompl_HV.codisjoint.eq_top, finrank_bot, finrank_top,
      Module.finrank_fin_fun, hdimH₂, add_zero] at h1
    omega
  have hBV₀ : IsHermitianForm σ (fun x y : V₀ => B x.1 y.1) :=
    ⟨fun a b c => hB.1 a.1 b.1 c.1, fun c a b => hB.2.1 c a.1 b.1, fun a b => hB.2.2.1 a.1 b.1,
     fun x hx => Subtype.ext <| hB.2.2.2 x.1 fun z => by
       obtain ⟨h, hh, v, hv, rfl⟩ := Submodule.mem_sup.1 (show z ∈ H₂ ⊔ V₀ by rw [hcompl_HV.codisjoint.eq_top]; trivial)
       obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Submodule.mem_sup.1 hh
       obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hh₁
       obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hh₂
       have hxv : B x.1 v = 0 := hx ⟨v, hv⟩
       rw [hB.1, hB.1, hB.2.1, hB.2.1, (hSym s x.1).1 x.2.1, (hSym s' x.1).1 x.2.2, hxv]; ring⟩
  -- Helper: embed any `g ∈ SUV K V B` into `H` via `PSU ≤ H`.
  let mkH (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B) : H :=
    ⟨projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩,
      hPSU ⟨g.toEquiv, hg, fun v hv =>
        ⟨GammaL_apply_ne_zero ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ hv,
         projPerm_mk ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ v hv _⟩⟩⟩
  -- Step 2: Partner `W₁ = suEichler s e₀ c₀ (W₀)` with `e₀ ∈ W₀` non-orth to `u₀ ∈ W₀` (`W₁ ≠ W₀`).
  have hW0_pos : 0 < Module.finrank K W₀.1.1 := by rw [W₀.1.2]; omega
  let bW0 := Module.finBasis K W₀.1.1
  let u0 : V := (bW0 ⟨0, hW0_pos⟩).1
  have hu0_ne : u0 ≠ 0 := fun h0 => bW0.ne_zero ⟨0, hW0_pos⟩ (Subtype.ext h0)
  obtain ⟨e0raw, he0rawW, hBe0raw⟩ : ∃ e ∈ W₀.1.1, B e u0 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu0_ne (hW0_nd u0 (bW0 ⟨0, hW0_pos⟩).2 fun y hy => (hSym y u0).1 (hall y hy))
  let e0 : V := σ (B e0raw u0)⁻¹ • e0raw
  have he0W : e0 ∈ W₀.1.1 := W₀.1.1.smul_mem _ he0rawW
  have hBe0u0 : B e0 u0 = 1 := by
    rw [hermitian_smul_left hB, hσσ, inv_mul_cancel₀ hBe0raw]
  have hse0 : B s e0 = 0 := hs_W0 e0 he0W
  obtain ⟨c_e0, hc_e0⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B e0 e0)
    (by rw [map_neg, hermitian_self_fixed hB])
  let E_e0 : V ≃ₗ[K] V := suEichler hσ hB s e0 c_e0 hss hse0 hc_e0
  have hE_e0_SU : E_e0.toEquiv ∈ SUV K V B := suEichler_mem_SUV hσ hB s e0 c_e0 hss hse0 hc_e0
  have hE_e0_GL : E_e0.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨E_e0, rfl⟩
  let W₁ : {W : SubspaceK K V k // W ∈ Ω_sub} :=
    ⟨actH (mkH E_e0 hE_e0_SU) W₀.1,
      (hinv (actH (mkH E_e0 hE_e0_SU))
        (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 (mkH E_e0 hE_e0_SU).2)) W₀.1).1 W₀.2⟩
  have hW₁_eq : W₁.1.1 = gammaMapSubspace ⟨E_e0.toEquiv, hE_e0_GL⟩ W₀.1.1 :=
    subspaceActHom_apply h2 k ⟨E_e0.toEquiv, hE_e0_GL⟩ W₀.1
  have hsup_eq : W₀.1.1 ⊔ W₁.1.1 = W₀.1.1 ⊔ (K ∙ s) := by
    apply le_antisymm
    · refine sup_le le_sup_left fun y hy => ?_
      rw [hW₁_eq, mem_gammaMapSubspace] at hy
      have h1 : y = E_e0 (E_e0.symm y) := (E_e0.apply_symm_apply y).symm
      rw [h1]
      rw [show E_e0 (E_e0.symm y) = E_e0.symm y + (B e0 (E_e0.symm y)) • s from
        suEichler_apply_perp hσ hB s e0 c_e0 hss hse0 hc_e0 (hs_W0 _ hy)]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hy)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨B e0 (E_e0.symm y), rfl⟩))
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      have h1 : E_e0 u0 = u0 + s := by
        rw [suEichler_apply_perp hσ hB s e0 c_e0 hss hse0 hc_e0 (hs_W0 u0 (bW0 ⟨0, hW0_pos⟩).2), hBe0u0, one_smul]
      have hmem1 : u0 + s ∈ W₁.1.1 := by
        rw [hW₁_eq, mem_gammaMapSubspace, ← h1]
        change E_e0.symm (E_e0 u0) ∈ W₀.1.1; rw [E_e0.symm_apply_apply]; exact (bW0 ⟨0, hW0_pos⟩).2
      have hsub : (u0 + s) - u0 = s := by abel
      rw [← hsub]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hmem1) (Submodule.mem_sup_left (bW0 ⟨0, hW0_pos⟩).2)
  have hW₁_ne : W₁ ≠ W₀ := by
    intro heq
    have hs_in : s ∈ W₀.1.1 := by
      have : s ∈ W₀.1.1 ⊔ W₁.1.1 := hsup_eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self s)
      rwa [heq, sup_idem] at this
    exact hs0 (hW0_nd s hs_in fun v hv => hs_W0 v hv)
  -- Radical of `W₀ ⊔ W₁ = W₀ ⊔ K∙s` is `K∙s`!
  have hrad_eq : ∀ z : V, (z ∈ W₀.1.1 ⊔ W₁.1.1 ∧ ∀ w ∈ W₀.1.1 ⊔ W₁.1.1, B z w = 0) ↔ z ∈ K ∙ s := by
    intro z; rw [hsup_eq]; constructor
    · rintro ⟨hz, horth⟩
      obtain ⟨u, huW, y, hyS, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyS
      have hu0 : u = 0 := hW0_nd u huW fun v hv => by
        have h1 := horth v (Submodule.mem_sup_left hv)
        rwa [hermitian_add_left hB, hermitian_smul_left hB, hs_W0 v hv, mul_zero, add_zero] at h1
      rw [hu0, zero_add]; exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
    · intro hz; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      refine ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨c, rfl⟩), fun w hw => ?_⟩
      obtain ⟨u, huW, y, hyS, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hyS
      rw [hB.1, hermitian_smul_left hB, hermitian_smul_left hB, hB.2.1, hs_W0 u huW, hss]; ring
  -- Hence `Stab_H(W₀, W₁) ≤ Stab_H(s₀)`!
  have hstab_s0 : ∀ π : H, actH π W₀.1 = W₀.1 → actH π W₁.1 = W₁.1 → π.1 s₀.1 = s₀.1 := by
    intro π h0 h1
    obtain ⟨g, ⟨hgGL, τ, c, hc0, hsmul, hgB⟩, hproj⟩ := hH_le π.2
    have ⟨_, hadd, _⟩ := hgGL
    have hπ_eq : π.1 = projHom K V ⟨g, hgGL⟩ := Equiv.ext fun P => by
      induction P using Projectivization.ind with
      | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
    have hmap0 : gammaMapSubspace ⟨g, hgGL⟩ W₀.1.1 = W₀.1.1 := by
      have := congrArg Subtype.val h0
      change (subspaceActHom K V h2 k ⟨π.1, _⟩ W₀.1).1 = W₀.1.1 at this
      rwa [subspaceActHom_apply_of_eq h2 k hπ_eq W₀.1] at this
    have hmap1 : gammaMapSubspace ⟨g, hgGL⟩ W₁.1.1 = W₁.1.1 := by
      have := congrArg Subtype.val h1
      change (subspaceActHom K V h2 k ⟨π.1, _⟩ W₁.1).1 = W₁.1.1 at this
      rwa [subspaceActHom_apply_of_eq h2 k hπ_eq W₁.1] at this
    have hgs_rad : g s ∈ W₀.1.1 ⊔ W₁.1.1 ∧ ∀ w ∈ W₀.1.1 ⊔ W₁.1.1, B (g s) w = 0 := by
      have hg_sup : ∀ z ∈ W₀.1.1 ⊔ W₁.1.1, g z ∈ W₀.1.1 ⊔ W₁.1.1 ∧ g⁻¹ z ∈ W₀.1.1 ⊔ W₁.1.1 := fun z hz => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
        have ha' : g a ∈ W₀.1.1 := by rw [← hmap0, mem_gammaMapSubspace, perm_inv_apply_self g]; exact ha
        have hb' : g b ∈ W₁.1.1 := by rw [← hmap1, mem_gammaMapSubspace, perm_inv_apply_self g]; exact hb
        have ha2 : g⁻¹ a ∈ W₀.1.1 := by rwa [← hmap0, mem_gammaMapSubspace] at ha
        have hb2 : g⁻¹ b ∈ W₁.1.1 := by rwa [← hmap1, mem_gammaMapSubspace] at hb
        have hinv_add : g⁻¹ (a + b) = g⁻¹ a + g⁻¹ b := by
          apply g.injective; rw [hadd, perm_apply_inv_self g, perm_apply_inv_self g, perm_apply_inv_self g]
        exact ⟨hadd a b ▸ Submodule.add_mem _ (Submodule.mem_sup_left ha') (Submodule.mem_sup_right hb'),
          hinv_add ▸ Submodule.add_mem _ (Submodule.mem_sup_left ha2) (Submodule.mem_sup_right hb2)⟩
      refine ⟨(hg_sup s (hsup_eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self s))).1, fun w hw => ?_⟩
      have h0' : B s (g⁻¹ w) = 0 := ((hrad_eq s).2 (Submodule.mem_span_singleton_self s)).2 (g⁻¹ w) (hg_sup w hw).2
      have := hgB s (g⁻¹ w); rw [perm_apply_inv_self g, h0', map_zero, mul_zero] at this; exact this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hrad_eq (g s)).1 hgs_rad)
    obtain ⟨hne', hmk⟩ := hproj s hs0
    have ha0 : a ≠ 0 := fun h0 => hne' (by rw [← ha, h0, zero_smul])
    exact hmk.trans ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 a ha0, ha⟩)
  -- Step 3: Generator tower `GenOverLE A_sub B_sub 5`!
  let A_sub : Subgroup H :=
    { carrier := {π : H | actH π W₀.1 = W₀.1 ∧ actH π W₁.1 = W₁.1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by simp [map_mul, ha.1, hb.1, ha.2, hb.2]
      inv_mem' := fun {a} ha => by
        refine ⟨?_, ?_⟩
        · have := congrArg (fun W => (actH a : Perm (SubspaceK K V k))⁻¹ W) ha.1
          simpa [map_inv] using this.symm
        · have := congrArg (fun W => (actH a : Perm (SubspaceK K V k))⁻¹ W) ha.2
          simpa [map_inv] using this.symm }
  let B_sub : Subgroup H :=
    { carrier := {π : H | π.1 s₀.1 = s₀.1}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by change a.1 (b.1 s₀.1) = s₀.1; rw [hb, ha]
      inv_mem' := fun {a} ha => by
        change a.1⁻¹ s₀.1 = s₀.1
        have := congrArg (fun P => (a.1 : Perm _)⁻¹ P) ha
        rw [perm_inv_apply_self a.1] at this
        exact this.symm }
  -- Helper: build Levi map `diag(lam, (σ lam)⁻¹) ⊕ m₀` on `H₂ ⊕ V₀ = V`.
  let mkLevi (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) : V ≃ₗ[K] V :=
    eHV.symm.trans ((LinearEquiv.prodCongr
      (eH₂.symm.trans (({ toFun := fun p => (lam.1 * p.1, (σ lam.1)⁻¹ * p.2)
                          invFun := fun p => (lam.1⁻¹ * p.1, σ lam.1 * p.2)
                          map_add' := fun x y => Prod.ext (by dsimp; ring) (by dsimp; ring)
                          map_smul' := fun _ _ => Prod.ext (by dsimp; ring) (by dsimp; ring)
                          left_inv := fun _ => Prod.ext (by field_simp [lam.ne_zero])
                            (by field_simp [show σ lam.1 ≠ 0 from map_ne_zero_iff σ σ.injective |>.2 lam.ne_zero])
                          right_inv := fun _ => Prod.ext (by field_simp [lam.ne_zero])
                            (by field_simp [show σ lam.1 ≠ 0 from map_ne_zero_iff σ σ.injective |>.2 lam.ne_zero]) } :
                          (K × K) ≃ₗ[K] (K × K)).trans eH₂)) m₀).trans eHV)
  have eH₂_apply : ∀ a b : K, (eH₂ (a, b) : H₂).1 = a • s + b • s' := fun a b => rfl
  have eHV_apply : ∀ (x : H₂) (v : V₀), eHV (x, v) = x.1 + v.1 := fun x v => Submodule.coe_prodEquivOfIsCompl' H₂ V₀ hcompl_HV (x, v)
  have eHV_eH₂_apply : ∀ (a b : K) (v : V₀), eHV (eH₂ (a, b), v) = a • s + b • s' + v.1 :=
    fun a b v => by rw [eHV_apply, eH₂_apply]
  have mkLevi_apply : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (a b : K) (v : V₀),
      mkLevi lam m₀ (eHV (eH₂ (a, b), v)) = (lam.1 * a) • s + ((σ lam.1)⁻¹ * b) • s' + (m₀ v).1 :=
    fun lam m₀ a b v => by
      simp only [mkLevi, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, Prod.map_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      rw [eHV_apply, eH₂_apply]
  have mkLevi_one : mkLevi 1 (LinearEquiv.refl K V₀) = LinearEquiv.refl K V := by
    apply LinearEquiv.ext; intro v
    obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
    rw [mkLevi_apply, eHV_eH₂_apply]; simp
  have mkLevi_comp : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
      mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁) := by
    intro lam₁ lam₂ m₁ m₂
    apply LinearEquiv.ext; intro v
    obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
    rw [mkLevi_apply]
    change (((lam₁ * lam₂).1) * a) • s + ((σ (lam₁ * lam₂).1)⁻¹ * b) • s' + ((m₂.trans m₁) hv2).1 =
      mkLevi lam₁ m₁ (mkLevi lam₂ m₂ (eHV (eH₂ (a, b), hv2)))
    conv_rhs => rw [mkLevi_apply]
    conv_rhs =>
      rw [show (lam₂.1 * a) • s + ((σ lam₂.1)⁻¹ * b) • s' + (m₂ hv2).1 =
        eHV (eH₂ (lam₂.1 * a, (σ lam₂.1)⁻¹ * b), m₂ hv2) from (eHV_eH₂_apply _ _ _).symm]
    rw [mkLevi_apply]
    simp only [LinearEquiv.trans_apply, Units.val_mul, map_mul, map_inv₀, mul_inv_rev,
      mul_assoc, mul_comm, mul_left_comm]
  have hproj_H : H₂.projection V₀ hcompl_HV s = s := by
    rw [← Submodule.coe_projectionOnto_apply, Submodule.projectionOnto_apply_of_mem_left hcompl_HV hsH]
  have hproj_V : V₀.projectionOnto H₂ hcompl_HV.symm s = 0 :=
    Submodule.projectionOnto_apply_of_mem_right hcompl_HV.symm hsH
  have hproj_H' : H₂.projection V₀ hcompl_HV s' = s' := by
    rw [← Submodule.coe_projectionOnto_apply, Submodule.projectionOnto_apply_of_mem_left hcompl_HV hs'H]
  have hproj_V' : V₀.projectionOnto H₂ hcompl_HV.symm s' = 0 :=
    Submodule.projectionOnto_apply_of_mem_right hcompl_HV.symm hs'H
  have hmkLevi_s : ∀ lam m₀, mkLevi lam m₀ s = lam.1 • s := fun lam m₀ => by
    have : s = eHV (eH₂ (1, 0), 0) := by simp [eHV, eH₂]
    rw [this]; simp [mkLevi, eHV, eH₂, hproj_H, hproj_V, hs's, hss_s]
  have hmkLevi_s' : ∀ lam m₀, mkLevi lam m₀ s' = (σ lam.1)⁻¹ • s' := fun lam m₀ => by
    have : s' = eHV (eH₂ (0, 1), 0) := by simp [eHV, eH₂]
    rw [this]; simp [mkLevi, eHV, eH₂, hproj_H', hproj_V', hss'_s, hs's'_s]
  have hmkLevi_V₀ : ∀ lam m₀ (v : V₀), mkLevi lam m₀ v.1 = (m₀ v).1 := fun lam m₀ v => by
    have : v.1 = eHV (0, v) := by simp [eHV]
    rw [this]; simp [mkLevi, eHV, eH₂, hermitian_zero_right hB]
  have hmkLevi_B : ∀ lam m₀, (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
      ∀ x y : V, B (mkLevi lam m₀ x) (mkLevi lam m₀ y) = B x y := fun lam m₀ hm₀ x y => by
    obtain ⟨⟨hx, vx⟩, rfl⟩ := eHV.surjective x
    obtain ⟨⟨hy, vy⟩, rfl⟩ := eHV.surjective y
    obtain ⟨⟨ax, bx⟩, rfl⟩ := eH₂.surjective hx
    obtain ⟨⟨ay, by_⟩, rfl⟩ := eH₂.surjective hy
    have hL1 : mkLevi lam m₀ (eHV (eH₂ (ax, bx), vx)) =
        (lam.1 * ax) • s + ((σ lam.1)⁻¹ * bx) • s' + (m₀ vx).1 := by
      simp [mkLevi, eHV, eH₂, hproj_H, hproj_H', hproj_V, hproj_V', hs's, hs's'_s, hss_s, hss'_s,
        hB.1, hB.2.1]
    have hL2 : mkLevi lam m₀ (eHV (eH₂ (ay, by_), vy)) =
        (lam.1 * ay) • s + ((σ lam.1)⁻¹ * by_) • s' + (m₀ vy).1 := by
      simp [mkLevi, eHV, eH₂, hproj_H, hproj_H', hproj_V, hproj_V', hs's, hs's'_s, hss_s, hss'_s,
        hB.1, hB.2.1]
    have hR1 : eHV (eH₂ (ax, bx), vx) = ax • s + bx • s' + vx.1 := by simp [eHV, eH₂]
    have hR2 : eHV (eH₂ (ay, by_), vy) = ay • s + by_ • s' + vy.1 := by simp [eHV, eH₂]
    rw [hL1, hL2, hR1, hR2]
    have hσlam : σ lam.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 lam.ne_zero
    simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hss_s, hs's'_s, hss'_s, hs's,
      (m₀ vx).2.1, (m₀ vx).2.2, (m₀ vy).2.1, (m₀ vy).2.2, vx.2.1, vx.2.2, vy.2.1, vy.2.2,
      (hSym s _).1 (m₀ vx).2.1, (hSym s' _).1 (m₀ vx).2.2, (hSym s _).1 vx.2.1, (hSym s' _).1 vx.2.2,
      hm₀ vx vy, map_mul, map_inv₀, hσσ]
    field_simp [lam.ne_zero, hσlam]
    ring
  have hmkLevi_det : ∀ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
      LinearMap.det (mkLevi lam m₀ : V →ₗ[K] V) = lam.1 * (σ lam.1)⁻¹ * LinearMap.det (m₀ : V₀ →ₗ[K] V₀) := fun lam m₀ => by
    let linDiag : (K × K) ≃ₗ[K] (K × K) :=
      { toFun := fun p => (lam.1 * p.1, (σ lam.1)⁻¹ * p.2)
        invFun := fun p => (lam.1⁻¹ * p.1, σ lam.1 * p.2)
        map_add' := fun x y => Prod.ext (by dsimp; ring) (by dsimp; ring)
        map_smul' := fun _ _ => Prod.ext (by dsimp; ring) (by dsimp; ring)
        left_inv := fun _ => Prod.ext (by field_simp [lam.ne_zero])
          (by field_simp [show σ lam.1 ≠ 0 from map_ne_zero_iff σ σ.injective |>.2 lam.ne_zero])
        right_inv := fun _ => Prod.ext (by field_simp [lam.ne_zero])
          (by field_simp [show σ lam.1 ≠ 0 from map_ne_zero_iff σ σ.injective |>.2 lam.ne_zero]) }
    let diag : H₂ ≃ₗ[K] H₂ := eH₂.symm.trans (linDiag.trans eH₂)
    have hdet_diag : LinearMap.det (diag : H₂ →ₗ[K] H₂) = lam.1 * (σ lam.1)⁻¹ := by
      have h1 : LinearEquiv.det diag = LinearEquiv.det linDiag := by
        have h2 : LinearEquiv.det ((eH₂.symm.trans linDiag).trans eH₂) = LinearEquiv.det linDiag :=
          LinearEquiv.det_conj linDiag eH₂
        rw [show diag = (eH₂.symm.trans linDiag).trans eH₂ from rfl]
        exact h2
      rw [← LinearEquiv.coe_det, h1, LinearEquiv.coe_det]
      have h3 : (linDiag : (K × K) →ₗ[K] (K × K)) =
          LinearMap.prodMap (lam.1 • LinearMap.id) ((σ lam.1)⁻¹ • LinearMap.id) := by
        ext p <;> simp [linDiag]
      rw [h3, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
        LinearMap.det_id, Module.finrank_self, pow_one, pow_one, mul_one, mul_one]
    have hEq : (mkLevi lam m₀ : V →ₗ[K] V) =
        (↑eHV : (H₂ × V₀) →ₗ[K] V) ∘ₗ (↑(LinearEquiv.prodCongr diag m₀) : (H₂ × V₀) →ₗ[K] (H₂ × V₀)) ∘ₗ
          (↑eHV.symm : V →ₗ[K] (H₂ × V₀)) := rfl
    rw [hEq, LinearMap.det_conj]
    change LinearMap.det (LinearMap.prodMap (diag : H₂ →ₗ[K] H₂) (m₀ : V₀ →ₗ[K] V₀)) =
      lam.1 * (σ lam.1)⁻¹ * LinearMap.det (m₀ : V₀ →ₗ[K] V₀)
    rw [LinearMap.det_prodMap, hdet_diag]
  -- Coordinate identification `V₀ ≃ₗ[K] (Fin (d - 2) → K)` for `hPrimLit.classicalPolarTrans.1`:
  let eV₀ : V₀ ≃ₗ[K] (Fin (d - 2) → K) :=
    (Module.finBasis K V₀).equivFun.trans (LinearEquiv.funCongrLeft K K (finCongr hdimV₀.symm))
  let B_V₀ : (Fin (d - 2) → K) → (Fin (d - 2) → K) → K := fun x y => B (eV₀.symm x).1 (eV₀.symm y).1
  have hB_V₀ : IsHermitianForm σ B_V₀ :=
    ⟨fun a b c => by dsimp [B_V₀]; rw [map_add]; exact hB.1 _ _ _,
     fun c a b => by dsimp [B_V₀]; rw [map_smul]; exact hB.2.1 _ _ _,
     fun a b => hB.2.2.1 _ _,
     fun x hx => eV₀.symm.injective (by
       have h := hBV₀.2.2.2 (eV₀.symm x) fun y => by simpa [B_V₀] using hx (eV₀ y)
       simpa using h)⟩
  have htransV₀ := (hPrimLit.classicalPolarTrans.1 p f (d - 2) σ B_V₀ hf (by omega) hσ hne hB_V₀).1
  have hsimpleV₀ : IsSimpleGroup (PSU K (Fin (d - 2) → K) B_V₀) :=
    (hPrimLit.classicalPolarTrans.1 p f (d - 2) σ B_V₀ hf (by omega) hσ hne hB_V₀).2.2.1
  -- Transport `SUV(V₀)` isometry on `Fin (d-2) → K` to `V₀` and into `SUV(V)`:
  have hlift_SUV₀ : ∀ g0 ∈ SUV K (Fin (d - 2) → K) B_V₀,
      ∃ m₀ : V₀ ≃ₗ[K] V₀, (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧ (∀ v : V₀, m₀ v = eV₀.symm (g0 (eV₀ v))) := by
    rintro g0 ⟨⟨L0, rfl, hL0B⟩, ⟨L1, hdet1, hL1eq⟩⟩
    have hL01 : L0 = L1 := LinearEquiv.ext fun x => (Equiv.congr_fun hL1eq x).symm
    let m₀ : V₀ ≃ₗ[K] V₀ := eV₀.trans (L0.trans eV₀.symm)
    refine ⟨m₀, fun x y => by simpa [m₀, B_V₀] using hL0B (eV₀ x) (eV₀ y), ?_, fun _ => rfl⟩
    have hdetL0 : LinearMap.det (L0 : (Fin (d - 2) → K) →ₗ[K] (Fin (d - 2) → K)) = 1 := by
      rw [hL01, ← LinearEquiv.coe_det, hdet1]; rfl
    have hconj : (↑eV₀ : V₀ →ₗ[K] (Fin (d - 2) → K)) ∘ₗ ((m₀ : V₀ →ₗ[K] V₀) ∘ₗ
        (↑eV₀.symm : (Fin (d - 2) → K) →ₗ[K] V₀)) = (L0 : (Fin (d - 2) → K) →ₗ[K] (Fin (d - 2) → K)) := by
      ext x; simp [m₀]
    rw [← LinearMap.det_conj (m₀ : V₀ →ₗ[K] V₀) eV₀, hconj, hdetL0]
  have hgen5 : GenOverLE A_sub B_sub 5 := by
    -- Layer 1 (`+1`): `B_sub → RingAut K` (cyclic!).
    let φ_aut : B_sub →* RingAut K :=
      (pgammaL_autHom h2).comp ((Subgroup.inclusion (hH_le.trans (PGammaU_le_PGammaL B))).comp B_sub.subtype)
    have : IsCyclic (RingAut K) := isCyclic_ringAut_galoisField p (2 * f) (by omega)
    suffices hker1 : GenOverLE A_sub (φ_aut.ker.map B_sub.subtype) 4 by
      exact genOverLE_of_hom_cyclic φ_aut hker1
    set K1 := φ_aut.ker.map B_sub.subtype
    -- Layer 1.5 (`+0`!): Every `π ∈ K1` has a `K`-linear EXACT isometry `gL ∈ GUV K V B` fixing `K∙s`!
    have hK1_mem : ∀ π : H, π ∈ K1 ↔ ∃ y : B_sub,
        pgammaL_autHom h2 ⟨y.1.1, (hH_le.trans (PGammaU_le_PGammaL B)) y.1.2⟩ = 1 ∧
        B_sub.subtype y = π := by
      intro π
      change π ∈ φ_aut.ker.map B_sub.subtype ↔ ∃ y : B_sub,
        pgammaL_autHom h2 ⟨y.1.1, (hH_le.trans (PGammaU_le_PGammaL B)) y.1.2⟩ = 1 ∧
        B_sub.subtype y = π
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, hxy⟩
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, hxy⟩
    have hB_sub_mem : ∀ π' : H, π' ∈ B_sub ↔ π'.1 s₀.1 = s₀.1 := fun _ => Iff.rfl
    have hK1_iso : ∀ π : H, π ∈ K1 → ∃ gL : V ≃ₗ[K] V, (∀ x y, B (gL x) (gL y) = B x y) ∧
        gL s ∈ K ∙ s ∧ projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ = π.1 :=
      hK1_iso_aux hσ hne hB hH_le h2 hs0 hs's hss'_s rfl hK1_mem hB_sub_mem
    -- Define the full Levi subgroup `L_all ≤ K1` (all `π ∈ K1` represented by `mkLevi lam m₀` with `m₀ ∈ GUV(V₀)`):
    let L_all : Subgroup H :=
      { carrier := {π : H | ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
          (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
          projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩ = π.1}
        one_mem' := ⟨1, LinearEquiv.refl K V₀, fun _ _ => rfl, by
          ext P; induction P using Projectivization.ind with
          | h v hv =>
            have hid : mkLevi 1 (LinearEquiv.refl K V₀) v = v := by
              obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
              obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
              simp [mkLevi, eHV, eH₂, hproj_H, hproj_H', hproj_V, hproj_V',
                hB.1, hB.2.1, hs's, hs's'_s, hss_s, hss'_s]
            rw [show projHom K V _ _ = Projectivization.mk K (mkLevi 1 (LinearEquiv.refl K V₀) v)
                (by simpa [hid] using hv) from projPerm_mk _ v hv (by simpa [hid] using hv)]
            simp [hid]⟩
        mul_mem' := by
          rintro _ _ ⟨lam₁, m₁, hm₁, h1⟩ ⟨lam₂, m₂, hm₂, h2'⟩
          refine ⟨lam₁ * lam₂, m₂.trans m₁, fun x y => by
            rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hm₁, hm₂], ?_⟩
          have hmul : mkLevi (lam₁ * lam₂) (m₂.trans m₁) = (mkLevi lam₂ m₂).trans (mkLevi lam₁ m₁) := by
            apply LinearEquiv.ext
            intro v
            obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
            obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
            simp [mkLevi, eHV, eH₂, map_mul, mul_assoc, mul_comm, mul_left_comm, hproj_H, hproj_H', hproj_V, hproj_V',
              LinearEquiv.trans_apply, hB.1, hB.2.1, hs's, hs's'_s, hss_s, hss'_s]
          have hEq : (⟨(mkLevi (lam₁ * lam₂) (m₂.trans m₁)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
              ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ *
              ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ :=
            Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hmul x)
          rw [hEq, map_mul, h1, h2']; rfl
        inv_mem' := by
          rintro _ ⟨lam, m₀, hm₀, h1⟩
          have hσlam : σ lam.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 lam.ne_zero
          refine ⟨lam⁻¹, m₀.symm, fun x y => by
            have := hm₀ (m₀.symm x) (m₀.symm y)
            rw [m₀.apply_symm_apply, m₀.apply_symm_apply] at this
            exact this.symm, ?_⟩
          have hinv' : mkLevi lam⁻¹ m₀.symm = (mkLevi lam m₀).symm := by
            apply LinearEquiv.ext
            intro v
            apply_fun (mkLevi lam m₀) using (mkLevi lam m₀).injective
            rw [(mkLevi lam m₀).apply_symm_apply]
            obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
            obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
            rw [mkLevi_apply]
            rw [show ((lam⁻¹).1 * a) • s + ((σ (lam⁻¹).1)⁻¹ * b) • s' + (m₀.symm hv2).1 =
                eHV (eH₂ ((lam⁻¹).1 * a, (σ (lam⁻¹).1)⁻¹ * b), m₀.symm hv2) from (eHV_eH₂_apply _ _ _).symm]
            rw [mkLevi_apply, eHV_eH₂_apply]
            simp only [Units.val_inv_eq_inv_val, inv_inv, LinearEquiv.apply_symm_apply, map_inv₀,
              mul_inv_cancel₀ lam.ne_zero, inv_mul_cancel₀ lam.ne_zero,
              mul_inv_cancel₀ hσlam, inv_mul_cancel₀ hσlam,
              mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm]
          have hEq : (⟨(mkLevi lam⁻¹ m₀.symm).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
              ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩⁻¹ :=
            Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hinv' x)
          rw [hEq, map_inv, h1]; rfl }
    have hL_le_K1 : L_all ≤ K1 := by
      rintro π ⟨lam, m₀, hm₀, hπ⟩
      have hB_mem : π ∈ B_sub := by
        change π.1 s₀.1 = s₀.1; rw [← hπ]
        rw [show projHom K V _ s₀.1 = Projectivization.mk K (mkLevi lam m₀ s)
            (by simpa [hmkLevi_s] using smul_ne_zero lam.ne_zero hs0) from
          projPerm_mk _ s hs0 (by simpa [hmkLevi_s] using smul_ne_zero lam.ne_zero hs0)]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨lam, by rw [hmkLevi_s]; exact Units.smul_def lam s⟩
      refine ⟨⟨π, hB_mem⟩, ?_, rfl⟩
      have hPG : (⟨π.1, (hH_le.trans (PGammaU_le_PGammaL B)) π.2⟩ : PGammaL K V) =
          ⟨projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩⟩,
            (SetLike.ext_iff.1 (@PGammaL_eq_range K V _ _ _ _) _).2 ⟨_, rfl⟩⟩ := Subtype.ext hπ.symm
      change pgammaL_autHom h2 ⟨π.1, _⟩ = 1
      rw [hPG, pgammaL_autHom_projHom]
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hspec := Classical.choose_spec (GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩)
      ext a; have h1 := hspec.2 a v
      have h2' : (mkLevi lam m₀) (a • v) = a • (mkLevi lam m₀) v := (mkLevi lam m₀).map_smul a v
      change (mkLevi lam m₀) (a • v) = _ at h1; rw [h2'] at h1
      change Classical.choose (GLV_le_GammaL K V ⟨mkLevi lam m₀, rfl⟩) a = a
      exact sub_eq_zero.1 ((smul_eq_zero.1 (by
        rw [sub_smul]
        exact sub_eq_zero.2 h1.symm)).resolve_right ((mkLevi lam m₀).map_ne_zero_iff.2 hv))
    -- Show every `suEichler s e c` (`e ∈ V₀`, `c + σ c = -B e e`) lies in `M := closure (A_sub ∪ L_all)`!
    let M : Subgroup H := Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H))
    have hA_sub_mem : ∀ π : H, π ∈ A_sub ↔ actH π W₀.1 = W₀.1 ∧ actH π W₁.1 = W₁.1 := fun _ => Iff.rfl
    have hactH_mkH : ∀ (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B) (U : SubspaceK K V k),
        (actH (mkH g hg) U).1 = gammaMapSubspace ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ U.1 := by
      intro g hg U
      exact subspaceActHom_apply h2 k ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ U
    have hTrans_in_A : ∀ (c : K) (hc : c + σ c = 0),
        mkH (suEichler hσ hB s 0 c hss (hermitian_zero_right hB s) (by rw [hermitian_zero_right hB, neg_zero]; exact hc))
          (suEichler_mem_SUV hσ hB s 0 c hss _ _) ∈ A_sub :=
      hTrans_in_A_aux hσ hB h2 hss hs_W0 hsup_eq hA_sub_mem hactH_mkH
    -- Pick ONE nonzero singular vector `v₀ ∈ W₀^⊥ ∩ V₀` (`dim ≥ d - k - 2 ≥ 14 ≥ 2`), so `suEichler s v₀ 0 ∈ A_sub`!
    let V₀W0p : Submodule K V :=
      { carrier := {v | v ∈ V₀ ∧ ∀ u ∈ W₀.1.1, B u v = 0}
        add_mem' := fun ha hb => ⟨V₀.add_mem ha.1 hb.1, fun u hu => by rw [hB.1, ha.2 u hu, hb.2 u hu, add_zero]⟩
        zero_mem' := ⟨V₀.zero_mem, fun u _ => hermitian_zero_right hB u⟩
        smul_mem' := fun r _ ha => ⟨V₀.smul_mem r ha.1, fun u hu => by rw [hB.2.1, ha.2 u hu, mul_zero]⟩ }
    have hV₀W0p_nd : IsHermitianForm σ (fun x y : V₀W0p => B x.1 y.1) := by
      -- `H₂ ⊔ W₀` is nondegenerate (orthogonal direct sum of nondegenerate `H₂` and `W₀`), and `V₀W0p = (H₂ ⊔ W₀)^⊥`!
      have hHW_nd : ∀ u ∈ H₂ ⊔ W₀.1.1, (∀ v ∈ H₂ ⊔ W₀.1.1, B u v = 0) → u = 0 := fun u hu horth => by
        obtain ⟨h, hh, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
        obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Submodule.mem_sup.1 hh
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hh₁
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hh₂
        have hb0 : b = 0 := by
          have := horth s (Submodule.mem_sup_left hsH)
          rw [hermitian_add_left hB, hermitian_add_left hB, hermitian_smul_left hB, hermitian_smul_left hB,
            hss, hs's, hW0_s w hw] at this
          simpa using this
        have ha0 : a = 0 := by
          have := horth s' (Submodule.mem_sup_left hs'H)
          rw [hermitian_add_left hB, hermitian_add_left hB, hermitian_smul_left hB, hermitian_smul_left hB,
            hss', hs's', hW0_s' w hw] at this
          simpa using this
        have hw0 : w = 0 := hW0_nd w hw fun y hy => by
          have := horth y (Submodule.mem_sup_right hy)
          rw [ha0, hb0, zero_smul, zero_smul, add_zero, zero_add] at this; exact this
        simp [ha0, hb0, hw0]
      obtain ⟨-, -, hnd⟩ := hperp_compl (H₂ ⊔ W₀.1.1) hHW_nd
      refine ⟨fun a b c => hB.1 a.1 b.1 c.1, fun c a b => hB.2.1 c a.1 b.1, fun a b => hB.2.2.1 a.1 b.1,
        fun x hx => Subtype.ext (by
          have h := hnd.2.2.2 ⟨x.1, fun u hu => by
            obtain ⟨h, hh, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
            obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := Submodule.mem_sup.1 hh
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hh₁
            obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hh₂
            rw [hermitian_add_left hB, hermitian_add_left hB, hermitian_smul_left hB, hermitian_smul_left hB,
              x.2.1.1, x.2.1.2, x.2.2 w hw]; ring⟩ fun y => hx ⟨y.1, ⟨⟨y.2 s (Submodule.mem_sup_left hsH),
              y.2 s' (Submodule.mem_sup_left hs'H)⟩, fun u hu => y.2 u (Submodule.mem_sup_right hu)⟩⟩
          simpa using congrArg Subtype.val h)⟩
    have hV₀W0p_dim : 2 ≤ Module.finrank K V₀W0p := by
      let HW : Submodule K V := H₂ ⊔ W₀.1.1
      let b0 := Module.finBasis K HW
      let ev : V →ₗ[K] (Fin (Module.finrank K HW) → K) :=
        { toFun := fun v i => B (b0 i).1 v, map_add' := fun _ _ => funext fun _ => hB.1 _ _ _,
          map_smul' := fun _ _ => funext fun _ => hB.2.1 _ _ _ }
      have hker : LinearMap.ker ev ≤ V₀W0p := fun v hv => by
        have hAll : ∀ u ∈ HW, B u v = 0 := fun u hu => by
          have hu_eq : u = ∑ i, (b0.repr ⟨u, hu⟩ i) • (b0 i).1 := by
            have h1 := congrArg HW.subtype (b0.sum_repr ⟨u, hu⟩).symm
            simpa only [Submodule.coe_subtype, map_sum, map_smul] using h1
          rw [hu_eq, hermitian_sum_left hB]
          exact Finset.sum_eq_zero fun i _ => by
            have hvi : B (b0 i).1 v = 0 := congrFun hv i
            rw [hermitian_smul_left hB, hvi, mul_zero]
        exact ⟨⟨hAll s (Submodule.mem_sup_left hsH), hAll s' (Submodule.mem_sup_left hs'H)⟩,
          fun u hu => hAll u (Submodule.mem_sup_right hu)⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker ev
      rw [Module.finrank_fin_fun] at hrk
      have hfin : Module.finrank K (Fin (Module.finrank K HW) → K) = Module.finrank K HW := by
        simp
      have hrg : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K HW :=
        le_of_le_of_eq (Submodule.finrank_le (LinearMap.range ev)) hfin
      have hdimHW : Module.finrank K HW ≤ 2 + k := by
        have := Submodule.finrank_sup_add_finrank_inf_eq H₂ W₀.1.1
        rw [show H₂ ⊔ W₀.1.1 = HW from rfl] at this
        rw [hdimH₂, W₀.1.2] at this; omega
      have := Submodule.finrank_mono hker; omega
    obtain ⟨v₀W, -, hv₀0_sub, hv₀_sing, -, -⟩ := exists_hyp_pair_herm hf hσ hne hV₀W0p_nd hV₀W0p_dim
    let v₀ : V₀ := ⟨v₀W.1, v₀W.2.1⟩
    have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀0_sub (by
      have h1 : (v₀W : V) = 0 := by
        rw [show (v₀W : V) = (v₀ : V) from rfl]
        exact congrArg Subtype.val h0
      exact Subtype.ext h1)
    have hv₀_W0 : ∀ u ∈ W₀.1.1, B v₀.1 u = 0 := fun u hu => (hSym u v₀.1).1 (v₀W.2.2 u hu)
    have hEv0_in_A : mkH (suEichler hσ hB s v₀.1 0 hss v₀.2.1 (by rw [show v₀.1 = v₀W.1 from rfl]; simpa using hv₀_sing))
        (suEichler_mem_SUV hσ hB s v₀.1 0 hss v₀.2.1 (by rw [show v₀.1 = v₀W.1 from rfl]; simpa using hv₀_sing)) ∈ A_sub := by
      let Ev0 := suEichler hσ hB s v₀.1 0 hss v₀.2.1 (by rw [show v₀.1 = v₀W.1 from rfl]; simpa using hv₀_sing)
      have hEv0_SU : Ev0.toEquiv ∈ SUV K V B :=
        suEichler_mem_SUV hσ hB s v₀.1 0 hss v₀.2.1 (by rw [show v₀.1 = v₀W.1 from rfl]; simpa using hv₀_sing)
      have hEv0_fix : ∀ z : V, B s z = 0 → B v₀.1 z = 0 → Ev0 z = z := fun z hsz hvz => by
        rw [suEichler_apply_perp hσ hB s v₀.1 0 hss _ _ hsz, hvz, zero_smul, add_zero]
      have hEv0_sub : ∀ (U : SubspaceK K V k), (∀ u ∈ U.1, B s u = 0 ∧ B v₀.1 u = 0) →
          actH (mkH Ev0 hEv0_SU) U = U := fun U hU => Subtype.ext (by
        rw [show (actH (mkH Ev0 hEv0_SU) U).1 = gammaMapSubspace _ U.1 from subspaceActHom_apply h2 k _ U]
        apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace])
        intro z hz; rw [mem_gammaMapSubspace] at hz
        have h1 := hEv0_fix (Ev0.symm z) (hU _ hz).1 (hU _ hz).2
        rw [Ev0.apply_symm_apply] at h1
        have hz' : Ev0.symm z ∈ U.1 := hz
        rwa [← h1] at hz')
      refine ⟨hEv0_sub W₀.1 fun u hu => ⟨hs_W0 u hu, hv₀_W0 u hu⟩, hEv0_sub W₁.1 fun z hz => ?_⟩
      have hz' : z ∈ W₀.1.1 ⊔ K ∙ s := hsup_eq ▸ Submodule.mem_sup_right hz
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hz'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact ⟨by rw [hB.1, hB.2.1, hs_W0 u hu, hss]; ring,
             by rw [hB.1, hB.2.1, hv₀_W0 u hu, (hSym s v₀.1).1 v₀.2.1]; ring⟩
    -- Conjugate `Ev0 ∈ A_sub` by `mkLevi 1 m₀ ∈ L_all` to get `suEichler s u 0 ∈ M` for ALL singular `u ∈ V₀`!
    have hL_all_intro : ∀ (m₀ : V₀ ≃ₗ[K] V₀) (hm : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1)
        (hd : LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1) (hSU : (mkLevi 1 m₀).toEquiv ∈ SUV K V B),
        mkH (mkLevi 1 m₀) hSU ∈ L_all := fun m₀ hm _ _ => ⟨1, m₀, hm, rfl⟩
    have hmkH_coe : ∀ (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B),
        (mkH g hg).1 = projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ := fun g hg => rfl
    have hSing_in_M : ∀ (u : V₀) (hu : B u.1 u.1 = 0),
        mkH (suEichler hσ hB s u.1 0 hss u.2.1 (by simp [hu]))
          (suEichler_mem_SUV hσ hB s u.1 0 hss u.2.1 (by simp [hu])) ∈ M :=
      hSing_in_M_aux hσ hB (fun x y => by simp [B_V₀]) hss (fun v => v.2) hv₀_ne hv₀_sing hsup_eq hs_W0 hmkLevi_B hmkLevi_det hmkLevi_s
        hmkLevi_V₀ htransV₀ hlift_SUV₀ hmkH_coe hTrans_in_A hEv0_in_A hL_all_intro
    -- Since singular vectors span `V₀`, EVERY `suEichler s e c` (`e ∈ V₀`, `c + σ c = -B e e`) lies in `M`!
    have hEich_in_M : ∀ (e : V₀) (c : K) (hc : c + σ c = -B e.1 e.1),
        mkH (suEichler hσ hB s e.1 c hss e.2.1 hc)
          (suEichler_mem_SUV hσ hB s e.1 c hss e.2.1 hc) ∈ M :=
      hEich_in_M_aux hσ hB hss (fun v => v.2)
        (span_sing_eq_top_herm hf hσ hne hBV₀ (by show 2 ≤ Module.finrank K V₀; rw [hdimV₀]; omega))
        hmkH_coe hTrans_in_A hSing_in_M
    -- Every `π ∈ K1` factors as `E⁻¹ * (E * π)` with `E ∈ M` and `E * π ∈ L_all`, so `K1 ≤ M`!
    have hL_all_iff : ∀ x : H, x ∈ L_all ↔ ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ y z : V₀, B (m₀ y).1 (m₀ z).1 = B y.1 z.1) ∧
        projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = x.1 := fun _ => Iff.rfl
    have hK1_le_M : K1 ≤ M :=
      hK1_le_M_aux hσ hB hSym hσσ hs0 hss hss_s hss' hss'_s hs's hs's'_s hs's' (fun v => v.2) (fun x => Iff.rfl) hmkH_coe
        eHV_eH₂_apply hmkLevi_s hmkLevi_s' hmkLevi_V₀ hK1_iso hEich_in_M hL_all_iff
    -- By `genOverLE_of_le_closure_union`, it suffices to prove `GenOverLE A_sub L_all 4`!
    refine genOverLE_of_le_closure_union hL_le_K1 hK1_le_M ?_
    -- Extract canonical `(lam, m₀)` for each `π : L_all`:
    let getLam (π : L_all) : Kˣ := Classical.choose π.2
    let getM0 (π : L_all) : V₀ ≃ₗ[K] V₀ := Classical.choose (Classical.choose_spec π.2)
    have hgetM0_B : ∀ π : L_all, ∀ x y : V₀, B (getM0 π x).1 (getM0 π y).1 = B x.1 y.1 := fun π =>
      (Classical.choose_spec (Classical.choose_spec π.2)).1
    have hgetM0_proj : ∀ π : L_all,
        projHom K V ⟨(mkLevi (getLam π) (getM0 π)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1 := fun π =>
      (Classical.choose_spec (Classical.choose_spec π.2)).2
    -- Norm-1 subgroup `U₁ = {u : Kˣ | σ u * u = 1}` (cyclic as subgroup of finite-field `Kˣ`!):
    let U₁set : Set Kˣ := {u : Kˣ | σ u.1 * u.1 = 1}
    have hU₁_one : (1 : Kˣ) ∈ U₁set := by simp [U₁set]
    have hU₁_mul : ∀ {a b : Kˣ}, a ∈ U₁set → b ∈ U₁set → a * b ∈ U₁set := fun {a b} ha hb => by
      simp only [U₁set, Set.mem_setOf_eq, Units.val_mul] at ha hb ⊢
      rw [map_mul, mul_mul_mul_comm, ha, hb, mul_one]
    have hU₁_inv : ∀ {a : Kˣ}, a ∈ U₁set → a⁻¹ ∈ U₁set := fun {a} ha => by
      simp only [U₁set, Set.mem_setOf_eq, Units.val_inv_eq_inv_val] at ha ⊢
      rw [map_inv₀]
      have hσa : σ a.1 ≠ 0 := (map_ne_zero_iff σ σ.injective).2 a.ne_zero
      field_simp [a.ne_zero, hσa]
      exact ha.symm
    let U₁ : Subgroup Kˣ :=
      { carrier := U₁set, one_mem' := hU₁_one, mul_mem' := hU₁_mul, inv_mem' := hU₁_inv }
    have hdet_U₁ : ∀ (m₀ : V₀ ≃ₗ[K] V₀), (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
        m₀.det ∈ U₁ := fun m₀ hm₀ => by
      let L0 : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K) := eV₀.symm.trans (m₀.trans eV₀)
      have hL0B : ∀ x y, B_V₀ (L0 x) (L0 y) = B_V₀ x y := fun x y => by
        simpa [L0, B_V₀] using hm₀ (eV₀.symm x) (eV₀.symm y)
      have h1 := herm_det_norm_one hB_V₀ L0 hL0B
      have hconj : eV₀.conj (m₀ : V₀ →ₗ[K] V₀) = (L0 : (Fin (d - 2) → K) →ₗ[K] (Fin (d - 2) → K)) := by
        ext x; simp [LinearEquiv.conj_apply, L0]
      have hdet_eq : (m₀.det : K) = (L0.det : K) := by
        rw [LinearEquiv.coe_det, LinearEquiv.coe_det]
        have hcomp : (L0 : (Fin (d - 2) → K) →ₗ[K] (Fin (d - 2) → K)) =
            (eV₀ : V₀ →ₗ[K] (Fin (d - 2) → K)) ∘ₗ (m₀ : V₀ →ₗ[K] V₀) ∘ₗ
              (eV₀.symm : (Fin (d - 2) → K) →ₗ[K] V₀) := rfl
        rw [hcomp, LinearMap.det_conj]
      change σ (m₀.det : K) * (m₀.det : K) = 1
      rw [hdet_eq, LinearEquiv.coe_det]
      exact h1
    -- Two representations `mkLevi lam₁ m₁` and `mkLevi lam₂ m₂` with the same projection differ by a scalar `t ∈ U₁`!
    have hlevi_scalar : ∀ (lam₁ lam₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₁ x).1 (m₁ y).1 = B x.1 y.1) →
        (∀ x y : V₀, B (m₂ x).1 (m₂ y).1 = B x.1 y.1) →
        projHom K V ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
          projHom K V ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ →
        ∃ t : U₁, (∀ v : V₀, m₂ v = t.1.1 • m₁ v) ∧ lam₂ = t.1 * lam₁ := fun lam₁ lam₂ m₁ m₂ hm₁ hm₂ hEq => by
      have hk : (⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V)⁻¹ *
          ⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ ∈ (projHom K V).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
      rw [gammaL_ker_projHom_eq_scalars h2] at hk
      obtain ⟨t, ht⟩ := hk
      have hfun : ∀ v : V, mkLevi lam₂ m₂ v = t.1 • mkLevi lam₁ m₁ v := fun v => by
        have h1 : (⟨(mkLevi lam₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
            ⟨(mkLevi lam₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ * scalarHom K V t := by rw [ht]; group
        have h2' := Equiv.congr_fun (congrArg Subtype.val h1) v
        change mkLevi lam₂ m₂ v = mkLevi lam₁ m₁ (t.1 • v) at h2'; rw [h2', map_smul]
      have ht_U₁ : t ∈ U₁ := by
        have h1 := hmkLevi_B lam₂ m₂ hm₂ s s'
        rw [hfun s, hfun s', hermitian_smul_left hB, hB.2.1, hmkLevi_B lam₁ m₁ hm₁ s s', hss', mul_one] at h1
        exact h1
      refine ⟨⟨t, ht_U₁⟩, fun v => Subtype.ext (by
        have := hfun v.1; rwa [hmkLevi_V₀, hmkLevi_V₀] at this), Units.ext (by
        have h1 := hfun s; rw [hmkLevi_s, hmkLevi_s, smul_smul] at h1
        simpa using smul_left_injective K hs0 h1)⟩
    -- Layer 2 (`+1`): `φ_det : L_all →* U₁ ⧸ powSub` (quotient of cyclic `U₁`, hence cyclic!),
    -- where `powSub = {u^(d-2) | u ∈ U₁}`!
    let powSub : Subgroup U₁ :=
      { carrier := {w : U₁ | ∃ u : U₁, u ^ (d - 2) = w}
        one_mem' := ⟨1, one_pow _⟩
        mul_mem' := by rintro _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩; exact ⟨u₁ * u₂, mul_pow u₁ u₂ _⟩
        inv_mem' := by rintro _ ⟨u, rfl⟩; exact ⟨u⁻¹, inv_pow u _⟩ }
    haveI : powSub.Normal := Subgroup.normal_of_isMulCommutative powSub
    haveI : IsCyclic (U₁ ⧸ powSub) :=
      isCyclic_of_surjective (QuotientGroup.mk' powSub) (QuotientGroup.mk'_surjective powSub)
    have hpowSub_mem : ∀ w : U₁, w ∈ powSub ↔ ∃ u : U₁, u ^ (d - 2) = w := fun _ => Iff.rfl
    let φ_det : L_all →* U₁ ⧸ powSub :=
      φ_det_aux hdimV₀ hdet_U₁ hgetM0_B hgetM0_proj hlevi_scalar mkLevi_one mkLevi_comp hpowSub_mem
    suffices hker2 : GenOverLE A_sub (φ_det.ker.map L_all.subtype) 3 by
      exact genOverLE_of_hom_cyclic φ_det hker2
    set K2 := φ_det.ker.map L_all.subtype
    -- Every `π ∈ K2` has a representation `mkLevi lam m₀` with `m₀ ∈ SUV(V₀)` (`det m₀ = 1`)!
    have hφ_det_mk : ∀ (πL : L_all), φ_det πL =
        QuotientGroup.mk (s := powSub)
          ⟨(getM0 πL).det, hdet_U₁ (getM0 πL) (hgetM0_B πL)⟩ := fun _ => rfl
    have hU₁_mem : ∀ u : U₁, σ u.1.1 * u.1.1 = 1 := fun u => u.2
    have hK2_mem2 : ∀ π : K2, ∃ πL : L_all, πL ∈ φ_det.ker ∧ L_all.subtype πL = π.1 :=
      fun π => (Subgroup.mem_map).1 π.2
    have hK2_rep : ∀ π : K2, ∃ (lam : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) ∧
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 ∧
        projHom K V ⟨(mkLevi lam m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1 :=
      hK2_rep_aux hB hdimV₀ hU₁_mem hdet_U₁ hgetM0_B hgetM0_proj mkLevi_apply hφ_det_mk hpowSub_mem hK2_mem2
    -- Layer 3 (`+2`): Surjective `φ_PSU : K2 →* PSU K (Fin (d - 2) → K) B_V₀` (simple!)
    letI : Nontrivial (Fin (d - 2) → K) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have hproj_V0_mem : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 →
        let L0 : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K) := eV₀.symm.trans (m₀.trans eV₀)
        projHom K (Fin (d - 2) → K) ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ ∈
          PSU K (Fin (d - 2) → K) B_V₀ := fun m₀ hm₀ hdet => by
      let L0 : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K) := eV₀.symm.trans (m₀.trans eV₀)
      have hL0B : ∀ x y, B_V₀ (L0 x) (L0 y) = B_V₀ x y := fun x y => by
        simpa [L0, B_V₀] using hm₀ (eV₀.symm x) (eV₀.symm y)
      have hL0det : LinearMap.det (L0 : (Fin (d - 2) → K) →ₗ[K] (Fin (d - 2) → K)) = 1 := by
        have hcomp : (L0 : (Fin (d - 2) → K) →ₗ[K] (Fin (d - 2) → K)) =
            (eV₀ : V₀ →ₗ[K] (Fin (d - 2) → K)) ∘ₗ (m₀ : V₀ →ₗ[K] V₀) ∘ₗ
              (eV₀.symm : (Fin (d - 2) → K) →ₗ[K] V₀) := rfl
        rw [hcomp, LinearMap.det_conj, hdet]
      have hSU0 : L0.toEquiv ∈ SUV K (Fin (d - 2) → K) B_V₀ := ⟨⟨L0, rfl, hL0B⟩, ⟨L0, Units.ext (by rw [LinearEquiv.coe_det, hL0det]; rfl), rfl⟩⟩
      exact ⟨L0.toEquiv, hSU0, fun v hv =>
        ⟨GammaL_apply_ne_zero ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ hv,
         projPerm_mk ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ v hv _⟩⟩
    have projPerm_mk_V₀ : ∀ (g : (Fin (d - 2) → K) ≃ₗ[K] (Fin (d - 2) → K))
        (hgGL : g.toEquiv ∈ GammaL K (Fin (d - 2) → K)) (v : Fin (d - 2) → K) (hv : v ≠ 0),
        projHom K (Fin (d - 2) → K) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
          Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv) :=
      fun g hgGL v hv => projPerm_mk ⟨g.toEquiv, hgGL⟩ v hv (g.map_ne_zero_iff.2 hv)
    let φ_PSU : K2 →* PSU K (Fin (d - 2) → K) B_V₀ :=
      { toFun := φ_PSU_fun hK2_rep hproj_V0_mem
        map_one' := φ_PSU_fun_one hK2_rep hlevi_scalar hproj_V0_mem mkLevi_one projPerm_mk_V₀
        map_mul' := φ_PSU_fun_mul hK2_rep hlevi_scalar hproj_V0_mem mkLevi_comp projPerm_mk_V₀ }
    have hSUV_1 : ∀ (m₀ : V₀ ≃ₗ[K] V₀),
        (∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1) →
        LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1 →
        (mkLevi 1 m₀).toEquiv ∈ SUV K V B := fun m₀ hm hd =>
      ⟨⟨mkLevi 1 m₀, rfl, hmkLevi_B 1 m₀ hm⟩,
       ⟨mkLevi 1 m₀, Units.ext (by rw [LinearEquiv.coe_det, hmkLevi_det, hd]; simp), rfl⟩⟩
    have hL_all_mem : ∀ (m₀ : V₀ ≃ₗ[K] V₀)
        (hm : ∀ x y : V₀, B (m₀ x).1 (m₀ y).1 = B x.1 y.1)
        (hd : LinearMap.det (m₀ : V₀ →ₗ[K] V₀) = 1),
        mkH (mkLevi 1 m₀) (hSUV_1 m₀ hm hd) ∈ L_all := fun m₀ hm _ => ⟨1, m₀, hm, rfl⟩
    have hK2_mem : ∀ (π : H) (hπ : π ∈ L_all), π ∈ K2 ↔ φ_det ⟨π, hπ⟩ = 1 := by
      intro π hπ
      change π ∈ φ_det.ker.map L_all.subtype ↔ φ_det ⟨π, hπ⟩ = 1
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hy1 : φ_det y = 1 := hy
        have hyx : y = ⟨π, hπ⟩ := Subtype.ext hxy
        rwa [hyx] at hy1
      · intro h
        exact ⟨⟨π, hπ⟩, h, rfl⟩
    have hmkH_coe : ∀ (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B),
        (mkH g hg).1 = projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ := fun g hg => rfl
    have hφ_PSU_val : ∀ (π : K2),
        (φ_PSU π).1 = projHom K (Fin (d - 2) → K)
          ⟨(eV₀.symm.trans ((Classical.choose (Classical.choose_spec (hK2_rep π))).trans eV₀)).toEquiv,
            GLV_le_GammaL K _ ⟨_, rfl⟩⟩ := fun _ => rfl
    have hφ_PSU_surj : Function.Surjective φ_PSU :=
      φ_PSU_surj_aux hdimV₀ hSUV_1 hL_all_mem hmkH_coe hdet_U₁ hgetM0_B hK2_mem hpowSub_mem hφ_det_mk
        hgetM0_proj hlevi_scalar hK2_rep hφ_PSU_val hlift_SUV₀
    suffices hker3 : GenOverLE A_sub (φ_PSU.ker.map K2.subtype) 1 by
      exact genOverLE_of_hom_simple hPrimLit hsimpleV₀ φ_PSU hφ_PSU_surj hker3
    -- Layer 4 (`+1`): `K3 := φ_PSU.ker.map K2.subtype` embeds injectively into cyclic `Kˣ`!
    set K3 := φ_PSU.ker.map K2.subtype
    have hK3_mem : ∀ π : K3, ∃ π2 : K2, π2 ∈ φ_PSU.ker ∧ K2.subtype π2 = π.1 :=
      fun π => (Subgroup.mem_map).1 π.2
    have hpairK3 : ∃ u v : V₀, u ≠ 0 ∧ B u.1 u.1 = 0 ∧ B v.1 v.1 = 0 ∧ B u.1 v.1 = 1 := by
      have hV₀2 : 2 ≤ Module.finrank K V₀ := by rw [hdimV₀]; omega
      obtain ⟨u, v, h1, h2, h3, h4⟩ := exists_hyp_pair_herm hf hσ hne hBV₀ hV₀2
      exact ⟨u, v, h1, h2, h3, h4⟩
    have hK3_torus : ∀ π : K3, ∃ μ : Kˣ,
        projHom K V ⟨(mkLevi μ (LinearEquiv.refl K V₀)).toEquiv,
          GLV_le_GammaL K V ⟨mkLevi μ (LinearEquiv.refl K V₀), rfl⟩⟩ = π.1.1 :=
      hK3_torus_aux (eV₀ := eV₀) (B_V₀ := B_V₀) hσ hB hd24 hpairK3 hdimV₀ hK2_rep hφ_PSU_val hK3_mem eHV_eH₂_apply mkLevi_apply
    have hμ_uniq : ∀ (μ₁ μ₂ : Kˣ),
        projHom K V ⟨(mkLevi μ₁ (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
          projHom K V ⟨(mkLevi μ₂ (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ →
        μ₁ = μ₂ := fun μ₁ μ₂ hEq => by
      obtain ⟨t, htV, hlam⟩ := hlevi_scalar μ₁ μ₂ (LinearEquiv.refl K V₀) (LinearEquiv.refl K V₀)
        (fun _ _ => rfl) (fun _ _ => rfl) hEq
      have ht1 : t.1 = 1 := Units.ext (by
        have h1 := htV v₀; simp only [LinearEquiv.refl_apply] at h1
        exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, Units.val_one, one_smul, ← h1, sub_self])).resolve_right hv₀_ne) |>.symm)
      rw [hlam, ht1, one_mul]
    let φ_tor_fun : K3 → Kˣ := fun π => Classical.choose (hK3_torus π)
    have φ_tor_one : φ_tor_fun 1 = 1 := hμ_uniq _ 1
      ((Classical.choose_spec (hK3_torus 1)).trans (by
        ext P; induction P using Projectivization.ind with
        | h v hv =>
          rw [show projHom K V _ _ = Projectivization.mk K (mkLevi 1 (LinearEquiv.refl K V₀) v) _ from projPerm_mk _ v hv _]
          have hid : mkLevi 1 (LinearEquiv.refl K V₀) v = v := by rw [mkLevi_one]; rfl
          · simp only [hid]
            rfl
          · simpa [mkLevi_one] using hv))
    have φ_tor_mul : ∀ π₁ π₂ : K3, φ_tor_fun (π₁ * π₂) = φ_tor_fun π₁ * φ_tor_fun π₂ :=
      fun π₁ π₂ => hμ_uniq _ _ ((Classical.choose_spec (hK3_torus (π₁ * π₂))).trans (by
        have hmul : mkLevi (Classical.choose (hK3_torus π₁) * Classical.choose (hK3_torus π₂)) (LinearEquiv.refl K V₀) =
            (mkLevi (Classical.choose (hK3_torus π₂)) (LinearEquiv.refl K V₀)).trans
              (mkLevi (Classical.choose (hK3_torus π₁)) (LinearEquiv.refl K V₀)) := by
          simpa using mkLevi_comp (Classical.choose (hK3_torus π₁)) (Classical.choose (hK3_torus π₂))
            (LinearEquiv.refl K V₀) (LinearEquiv.refl K V₀)
        have hEq : (⟨(mkLevi (Classical.choose (hK3_torus π₁) * Classical.choose (hK3_torus π₂))
              (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
            ⟨(mkLevi (Classical.choose (hK3_torus π₁)) (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ *
            ⟨(mkLevi (Classical.choose (hK3_torus π₂)) (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ :=
          Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hmul x)
        rw [hEq, map_mul, Classical.choose_spec (hK3_torus π₁), Classical.choose_spec (hK3_torus π₂)]; rfl))
    let φ_tor : K3 →* Kˣ :=
      { toFun := φ_tor_fun
        map_one' := φ_tor_one
        map_mul' := φ_tor_mul }
    have hker_tor : φ_tor.ker.map K3.subtype ≤ A_sub := by
      rintro π ⟨π3, hker_t, rfl⟩
      have h1 : Classical.choose (hK3_torus π3) = 1 := hker_t
      have hπ1 : π3.1 = 1 := Subtype.ext (by
        rw [← Classical.choose_spec (hK3_torus π3), h1]
        ext P; induction P using Projectivization.ind with
        | h v hv =>
          rw [show projHom K V _ _ = Projectivization.mk K (mkLevi 1 (LinearEquiv.refl K V₀) v) _ from projPerm_mk _ v hv _]
          have hid : mkLevi 1 (LinearEquiv.refl K V₀) v = v := by rw [mkLevi_one]; rfl
          · simp only [hid]
            rfl
          · simpa [mkLevi_one] using hv)
      change (π3 : H) ∈ A_sub
      rw [hπ1]; exact A_sub.one_mem
    exact genOverLE_of_hom_cyclic φ_tor (genOverLE_of_le hker_tor)
  -- Step 4: Incidence equivalence via nk_su_inc_iff
  have hinc_iff := nk_su_inc_iff hPrimLit hf hd24 hk1 h4k10 hσ hne hB hPSU hH_le hΩ_sub htransΩ W₀ s hs0 hss hW0_s s₀ rfl
  -- Step 5: Point separation on `SingPtsU B` (using transitivity on `S` + Eichler/Levi)!
  have hpt_sep : ∀ P₁ P₂ : {P : ℙ K V // P ∈ SingPtsU B},
      (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ u ∈ W.1.1, B P₁.1.rep u = 0) ↔ (∀ u ∈ W.1.1, B P₂.1.rep u = 0)) → P₁ = P₂ := by
    intro P₁ P₂ hEq; by_contra hneP
    -- Move `P₁ ↦ s₀` via `PSU` (`hPrimLit.classicalPolarTrans.1`), reducing to `P₁ = s₀`!
    obtain ⟨g0, hg0SU, hg0eq⟩ := (hPrimLit.classicalPolarTrans.1 p f d σ B hf (by omega) hσ hne hB).1
      P₁.1.rep s P₁.1.rep_ne_zero hs0 P₁.2 hss
    obtain ⟨⟨L0, rfl, hL0B⟩, hL0SLV⟩ := hg0SU
    let π₀ : H := mkH L0 ⟨⟨L0, rfl, hL0B⟩, hL0SLV⟩
    have hπ₀P₁ : π₀.1 P₁.1 = s₀.1 := by
      change projPerm ⟨L0.toEquiv, _⟩ P₁.1 = _
      conv_lhs => rw [← Projectivization.mk_rep P₁.1]
      rw [projPerm_mk]
      · simp [hg0eq, s₀, s₀P]
      · exact L0.map_ne_zero_iff.2 P₁.1.rep_ne_zero
    let q₂ : V := L0 P₂.1.rep
    have hq₂_ne : q₂ ≠ 0 := L0.map_ne_zero_iff.2 P₂.1.rep_ne_zero
    have hq₂_sing : B q₂ q₂ = 0 := by rw [hL0B]; exact P₂.2
    have hq₂_not_s : q₂ ∉ K ∙ s := fun hm => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
      have ha0 : a ≠ 0 := fun h0 => hq₂_ne (by rw [← ha, h0, zero_smul])
      have hP₂ : π₀.1 P₂.1 = s₀.1 := by
        change projPerm ⟨L0.toEquiv, _⟩ P₂.1 = _
        conv_lhs => rw [← Projectivization.mk_rep P₂.1]
        rw [projPerm_mk]
        · exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 a ha0, ha⟩
        · exact L0.map_ne_zero_iff.2 P₂.1.rep_ne_zero
      exact hneP (Subtype.ext (π₀.1.injective (hπ₀P₁.trans hP₂.symm)))
    -- Every `π ∈ Stab_H(s₀)` gives `W = π • W₀ ∈ Ω_sub` with `s₀ ∈ W^⊥`, so `q₂` must be in `(π • W₀)^⊥` too!
    have hq₂_all : ∀ π : H, π.1 s₀.1 = s₀.1 → ∀ u ∈ (actH π W₀.1).1, B q₂ u = 0 := fun π hπs u hu => by
      let W' : {W : SubspaceK K V k // W ∈ Ω_sub} :=
        ⟨actH (π₀⁻¹ * π) W₀.1, (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 (π₀⁻¹ * π).2)) W₀.1).1 W₀.2⟩
      have hP₁W' : ∀ x ∈ W'.1.1, B P₁.1.rep x = 0 := fun x hx => by
        have h1 : L0 x ∈ (actH π W₀.1).1 := by
          have : actH π₀ W'.1 = actH π W₀.1 := by dsimp [W']; rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
          rw [← this, show (actH π₀ W'.1).1 = gammaMapSubspace _ W'.1.1 from subspaceActHom_apply h2 k _ W'.1,
            mem_gammaMapSubspace]
          change L0.symm (L0 x) ∈ W'.1.1; rwa [L0.symm_apply_apply]
        have h2' := (hinc_iff ⟨actH π W₀.1, (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 π.2)) W₀.1).1 W₀.2⟩).2
          ⟨π, hπs, rfl⟩ (L0 x) h1
        obtain ⟨cs, hcs⟩ := hs₀_rep
        rw [hcs, hermitian_smul_left hB] at h2'
        have h3 := (mul_eq_zero.1 h2').resolve_left ((map_ne_zero_iff σ σ.injective).2 cs.ne_zero)
        rw [← hL0B]
        change B (L0.toEquiv P₁.1.rep) (L0 x) = 0
        rw [hg0eq]; exact h3
      have hP₂W' := (hEq W').1 hP₁W'
      have hu' : L0.symm u ∈ W'.1.1 := by
        have : actH π₀ W'.1 = actH π W₀.1 := by dsimp [W']; rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
        rw [← this, show (actH π₀ W'.1).1 = gammaMapSubspace _ W'.1.1 from subspaceActHom_apply h2 k _ W'.1,
          mem_gammaMapSubspace] at hu
        exact hu
      have := hP₂W' (L0.symm u) hu'
      rw [← hL0B, L0.apply_symm_apply] at this; exact this
    -- Now separate `q₂` from `s₀` using ONE explicit element `π ∈ Stab_{PSU}(s₀)`!
    by_cases h1 : ∀ u ∈ W₀.1.1, B q₂ u = 0
    · by_cases hsq : B s q₂ = 0
      · -- Case 3: `q₂ = a•s + v` with `v ∈ V₀` nonzero singular; move `v` outside `W₀^⊥ ∩ V₀` via `PSU(V₀)`!
        obtain ⟨⟨hqH, vq⟩, hq_eq⟩ := eHV.surjective q₂
        obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hqH
        have hq_exp : q₂ = a • s + b • s' + vq.1 := by rw [← hq_eq]; simp [eHV, eH₂]
        have hb0 : b = 0 := by
          have := hsq; rw [hq_exp, hB.1, hB.1, hB.2.1, hB.2.1, hss, hss', vq.2.1] at this; simpa using this
        have hvq_ne : vq ≠ 0 := fun h0 => hq₂_not_s (by
          rw [hq_exp, hb0, h0, zero_smul, add_zero, Submodule.coe_zero, add_zero]
          exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩)
        have hvq_sing : B vq.1 vq.1 = 0 := by
          have := hq₂_sing; rw [hq_exp, hb0, zero_smul, add_zero] at this
          simpa [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hss, hss_s, vq.2.1, (hSym s vq.1).1 vq.2.1] using this
        -- Since singular vectors span `V₀`, there exists a singular `w₁ ∈ V₀` NOT orthogonal to `u0 ∈ W₀`!
        obtain ⟨w₁, hw₁_sing, hw₁_nu⟩ : ∃ w₁ : V₀, B w₁.1 w₁.1 = 0 ∧ B w₁.1 u0 ≠ 0 := by
          by_contra hall; push Not at hall
          have hAll : ∀ z : V₀, B z.1 u0 = 0 := fun z => by
            have hz : z ∈ Submodule.span K {v : V₀ | B v.1 v.1 = 0} := by
              have hV₀2 : 2 ≤ Module.finrank K V₀ := by rw [hdimV₀]; omega
              rw [span_sing_eq_top_herm hf hσ hne hBV₀ hV₀2]; trivial
            refine Submodule.span_induction (p := fun z _ => B z.1 u0 = 0)
              (fun v hv => hall v hv) (hermitian_zero_left hB u0)
              (fun _ _ _ _ ha hb => by rw [Submodule.coe_add, hermitian_add_left hB, ha, hb, add_zero])
              (fun c _ _ ha => by rw [Submodule.coe_smul, hermitian_smul_left hB, ha, mul_zero]) hz
          exact hu0_ne (Subtype.ext_iff.1 (hBV₀.2.2.2 ⟨u0, hW0_le_V₀ (bW0 ⟨0, hW0_pos⟩).2⟩ fun y => (hSym y.1 u0).1 (hAll y)))
        have hw₁_ne : w₁ ≠ 0 := fun h0 => hw₁_nu (by rw [h0, Submodule.coe_zero, hermitian_zero_left hB])
        obtain ⟨gm, hgmSU, hgm_eq⟩ := htransV₀ (eV₀ w₁) (eV₀ vq)
          (fun h0 => hw₁_ne (eV₀.injective (h0.trans (map_zero eV₀).symm)))
          (fun h0 => hvq_ne (eV₀.injective (h0.trans (map_zero eV₀).symm)))
          (by simpa [B_V₀] using hw₁_sing) (by simpa [B_V₀] using hvq_sing)
        obtain ⟨m₀, hm₀B, hm₀det, hm₀app⟩ := hlift_SUV₀ gm hgmSU
        have hL_SU : (mkLevi 1 m₀).toEquiv ∈ SUV K V B :=
          ⟨⟨mkLevi 1 m₀, rfl, hmkLevi_B 1 m₀ hm₀B⟩,
           ⟨mkLevi 1 m₀, Units.ext (by rw [LinearEquiv.coe_det, hmkLevi_det, hm₀det]; simp), rfl⟩⟩
        have hπ_s : (mkH (mkLevi 1 m₀) hL_SU).1 s₀.1 = s₀.1 := by
          change projPerm _ s₀.1 = s₀.1
          rw [show s₀.1 = Projectivization.mk K s hs0 from rfl, projPerm_mk]
          · simp [hmkLevi_s]
          · simpa [hmkLevi_s] using hs0
        have hu_in : mkLevi 1 m₀ u0 ∈ (actH (mkH (mkLevi 1 m₀) hL_SU) W₀.1).1 := by
          rw [show (actH (mkH (mkLevi 1 m₀) hL_SU) W₀.1).1 = gammaMapSubspace _ W₀.1.1 from subspaceActHom_apply h2 k _ W₀.1,
            mem_gammaMapSubspace]
          change (mkLevi 1 m₀).symm (mkLevi 1 m₀ u0) ∈ W₀.1.1
          rw [(mkLevi 1 m₀).symm_apply_apply]; exact (bW0 ⟨0, hW0_pos⟩).2
        have h0 := hq₂_all (mkH (mkLevi 1 m₀) hL_SU) hπ_s (mkLevi 1 m₀ u0) hu_in
        have hmw₁ : mkLevi 1 m₀ w₁.1 = vq.1 := by
          rw [hmkLevi_V₀, hm₀app, hgm_eq, eV₀.symm_apply_apply]
        have hq₂_eq' : q₂ = mkLevi 1 m₀ (a • s + w₁.1) := by
          rw [hq_exp, hb0, zero_smul, add_zero, map_add, map_smul, hmkLevi_s, Units.val_one, one_smul, hmw₁]
        rw [hq₂_eq', hmkLevi_B 1 m₀ hm₀B, hermitian_add_left hB, hermitian_smul_left hB,
          hs_W0 u0 (bW0 ⟨0, hW0_pos⟩).2, mul_zero, zero_add] at h0
        exact hw₁_nu h0
      · -- Case 2: `B s q₂ ≠ 0`, use `E_e0⁻¹` (Wait: `E_e0` fixes `s`, and `B q₂ (E_e0 u0) = B q₂ (u0 + s) = B q₂ s ≠ 0`!)
        have hE_s : (mkH E_e0 hE_e0_SU).1 s₀.1 = s₀.1 := by
          change projPerm _ s₀.1 = s₀.1
          rw [show s₀.1 = Projectivization.mk K s hs0 from rfl, projPerm_mk]
          · have : E_e0 s = s := by
              rw [suEichler_apply_perp hσ hB s e0 c_e0 hss hse0 hc_e0 hss, (hSym s e0).1 hse0, zero_smul, add_zero]
            simp [this]
          · exact E_e0.map_ne_zero_iff.2 hs0
        have hu_in : u0 + s ∈ (actH (mkH E_e0 hE_e0_SU) W₀.1).1 := by
          have h1' : E_e0 u0 = u0 + s := by
            rw [suEichler_apply_perp hσ hB s e0 c_e0 hss hse0 hc_e0 (hs_W0 u0 (bW0 ⟨0, hW0_pos⟩).2), hBe0u0, one_smul]
          rw [show (actH (mkH E_e0 hE_e0_SU) W₀.1).1 = gammaMapSubspace _ W₀.1.1 from subspaceActHom_apply h2 k _ W₀.1,
            mem_gammaMapSubspace, ← h1']
          change E_e0.symm (E_e0 u0) ∈ W₀.1.1; rw [E_e0.symm_apply_apply]; exact (bW0 ⟨0, hW0_pos⟩).2
        have h0 := hq₂_all (mkH E_e0 hE_e0_SU) hE_s (u0 + s) hu_in
        rw [hB.1, h1 u0 (bW0 ⟨0, hW0_pos⟩).2, zero_add] at h0
        exact hsq ((hSym q₂ s).1 h0)
    · -- Case 1: `q₂ ∉ W₀^⊥` already (`π = 1`)!
      push Not at h1; obtain ⟨u, huW, hqu⟩ := h1
      exact hqu (hq₂_all 1 rfl u (by simpa using huW))
  -- Step 6: Block separation via nk_su_block_sep
  have hblk_sep := nk_su_block_sep hf hd24 hk1 h4k10 hσ hne hB hΩ_sub
  exact ⟨s₀, W₁, hW₁_ne, hstab_s0, hgen5, hinc_iff, hpt_sep, hblk_sep⟩

end G4NKGenSU

end GaloisGroups.E2E.Primitive
