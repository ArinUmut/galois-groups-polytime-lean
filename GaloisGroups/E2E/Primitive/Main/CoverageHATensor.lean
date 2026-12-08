import GaloisGroups.E2E.Primitive.Main.CoverageHAHelpers

/-!
# Residual `HA` Tensor Splitting and Classical Irreducibility (`Main.CoverageHATensor`)

Supports `Main.CoverageHA`:
1. Elementary projection-and-Schur tensor splitting (`tensor_split_of_normalizes`) from
   `X`-irreducibility and `centralizer_*_le_scalars`.
2. Direct `Submodule`-irreducibility proofs for `SLV`, `Sp`, `SUV` (`≥ 2`), and `OmegaV` (`≥ 7`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA

/-! ### 1. Tensor splitting from irreducibility and scalar centralizer -/

def haTensorProj {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (φ : B →ₗ[K] K) : TensorProduct K A B →ₗ[K] A :=
  TensorProduct.lift (LinearMap.mk₂ K (fun (a : A) (b : B) => φ b • a)
    (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _)
    (fun _ _ _ => by rw [map_add, add_smul])
    (fun _ _ _ => by rw [map_smul, smul_eq_mul, mul_smul]))

lemma haTensorProj_tmul {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (φ : B →ₗ[K] K) (a : A) (b : B) :
    haTensorProj φ (a ⊗ₜ[K] b) = φ b • a := rfl

private lemma basis_sum_haTensorProj {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {b : ℕ} (basB : Module.Basis (Fin b) K B)
    (z : TensorProduct K A B) :
    ∑ j : Fin b, haTensorProj (basB.coord j) z ⊗ₜ[K] basB j = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [haTensorProj_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    simp only [Module.Basis.coord_apply]
    exact basB.sum_repr w
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

private lemma exists_lin_eq_one {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {u : M} (hu : u ≠ 0) : ∃ ξ : M →ₗ[K] K, ξ u = 1 := by
  classical
  have hnot : u ∉ (⊥ : Submodule K M) := by simpa using hu
  obtain ⟨φ, hφ, -⟩ := Submodule.exists_le_ker_of_notMem hnot
  exact ⟨(φ u)⁻¹ • φ, by simp [inv_mul_cancel₀ hφ]⟩

lemma tensor_tmul_ne_zero {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {u : A} {w : B} (hu : u ≠ 0) (hw : w ≠ 0) :
    u ⊗ₜ[K] w ≠ 0 := fun h0 => by
  obtain ⟨φ, hφ⟩ := exists_lin_eq_one (K := K) hw
  have h1 := congrArg (haTensorProj (A := A) φ) h0
  rw [haTensorProj_tmul, hφ, one_smul, map_zero] at h1
  exact hu h1

lemma tensor_split_of_normalizes {K A B : Type*} [Field K] [Finite K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdimA : Module.finrank K A = a) (hdimB : Module.finrank K B = b)
    {G : Subgroup (Perm (TensorProduct K A B))} (hG_gam : G ≤ GammaL K (TensorProduct K A B))
    {X : Subgroup (Perm A)} (hX_GL : X ≤ GLV K A)
    (hX_irr : ∀ W : Submodule K A, (∀ x ∈ X, x '' (W : Set A) = (W : Set A)) → W = ⊥ ∨ W = ⊤)
    (hX_cent : ∀ M ∈ GammaL K A, (∀ x ∈ X, M * x = x * M) →
      M ∈ (scalarHom K A).range.map (GammaL K A).subtype)
    {Xtilde : Subgroup (Perm (TensorProduct K A B))}
    (hXt_le : Xtilde ≤ G) (hXt_norm : (Xtilde.subgroupOf G).Normal)
    (ψ : X →* Xtilde) (hψ_bij : Function.Bijective ψ)
    (hψ_tm : ∀ (g : X) (u : A) (w : B),
      (ψ g : Perm _) (u ⊗ₜ[K] w) = ((g : Perm A) u) ⊗ₜ[K] w)
    {g : Perm (TensorProduct K A B)} (hg : g ∈ G) :
    ∃ (σ : K ≃+* K) (gA : Perm A) (gB : Perm B),
      (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧ (∀ (c : K) u, gA (c • u) = σ c • gA u) ∧
      (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧ (∀ (c : K) w, gB (c • w) = σ c • gB w) ∧
      ∀ u w, g (u ⊗ₜ[K] w) = gA u ⊗ₜ[K] gB w := by
  classical
  letI : Module.Finite K A := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K A)
  letI : Module.Finite K B := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K B)
  letI : Finite A := Module.finite_of_finite K
  letI : Finite B := Module.finite_of_finite K
  let basA := Module.finBasisOfFinrankEq K A hdimA
  let basB := Module.finBasisOfFinrankEq K B hdimB
  let u₀ : A := basA ⟨0, by omega⟩
  let w₀ : B := basB ⟨0, by omega⟩
  have hu₀ : u₀ ≠ 0 := basA.ne_zero ⟨0, by omega⟩
  have hw₀ : w₀ ≠ 0 := basB.ne_zero ⟨0, by omega⟩
  obtain ⟨σ, hg_add, hg_smul⟩ := hG_gam hg
  have hguw₀ : g (u₀ ⊗ₜ[K] w₀) ≠ 0 := by
    intro h0
    have hg0 : g 0 = 0 := add_left_cancel (a := g 0) (by rw [add_zero]; exact (hg_add 0 0).symm.trans (by rw [add_zero]))
    exact tensor_tmul_ne_zero hu₀ hw₀ (g.injective (h0.trans hg0.symm))
  have hex_j0 : ∃ j₀ : Fin b, haTensorProj (basB.coord j₀) (g (u₀ ⊗ₜ[K] w₀)) ≠ 0 := by
    by_contra h
    push Not at h
    have hsum := basis_sum_haTensorProj basB (g (u₀ ⊗ₜ[K] w₀))
    have hz : ∑ j : Fin b, haTensorProj (basB.coord j) (g (u₀ ⊗ₜ[K] w₀)) ⊗ₜ[K] basB j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h j, TensorProduct.zero_tmul]
    exact hguw₀ (hsum.symm.trans hz)
  obtain ⟨j₀, hj₀⟩ := hex_j0
  have hxt_conj : ∀ x : X, g * (ψ x : Perm _) * g⁻¹ ∈ Xtilde := fun x => by
    have hx1 : (⟨(ψ x : Perm _), hXt_le (ψ x).2⟩ : G) ∈ Xtilde.subgroupOf G := by
      rw [Subgroup.mem_subgroupOf]; exact (ψ x).2
    have hc := hXt_norm.conj_mem _ hx1 ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at hc; exact hc
  let conjX : X → X := fun x => Classical.choose (hψ_bij.2 ⟨_, hxt_conj x⟩)
  have hconjX : ∀ (x : X) (z : TensorProduct K A B),
      g ((ψ x : Perm _) z) = (ψ (conjX x) : Perm _) (g z) := fun x z => by
    have hsp := congrArg Subtype.val (Classical.choose_spec (hψ_bij.2 ⟨g * (ψ x : Perm _) * g⁻¹, hxt_conj x⟩))
    have := congrArg (fun p : Perm _ => p (g z)) hsp.symm
    simpa [Perm.mul_apply, conjX] using this
  have hproj_comm : ∀ (η : B →ₗ[K] K) (y : X) (z : TensorProduct K A B),
      haTensorProj η ((ψ y : Perm _) z) = (y : Perm A) (haTensorProj η z) := fun η y z => by
    obtain ⟨L, hL⟩ := hX_GL y.2
    induction z using TensorProduct.inductionOn with
    | tmul a' b' =>
      rw [hψ_tm, haTensorProj_tmul, haTensorProj_tmul, ← hL]
      have hLa : ((linearToPerm K A) L) (η b' • a') = L (η b' • a') := rfl
      have hLa' : ((linearToPerm K A) L) a' = L a' := rfl
      rw [hLa, hLa']
      exact (map_smul L (η b') a').symm
    | add z₁ z₂ ih₁ ih₂ =>
      have hy_add : ∀ a₁ a₂ : A, (y : Perm A) (a₁ + a₂) = (y : Perm A) a₁ + (y : Perm A) a₂ := by
        intro a₁ a₂; rw [← hL]; exact map_add L a₁ a₂
      obtain ⟨_, ha', _⟩ := hG_gam (hXt_le (ψ y).2)
      rw [ha', map_add, map_add, hy_add, ← ih₁, ← ih₂]
  let F : B → (B →ₗ[K] K) → A → A := fun w η u => haTensorProj η (g (u ⊗ₜ[K] w))
  have hF_add : ∀ w η u₁ u₂, F w η (u₁ + u₂) = F w η u₁ + F w η u₂ := fun w η u₁ u₂ => by
    dsimp only [F]; rw [TensorProduct.add_tmul, hg_add, map_add]
  have hF_smul : ∀ w η (c : K) u, F w η (c • u) = σ c • F w η u := fun w η c u => by
    dsimp only [F]; rw [← TensorProduct.smul_tmul', hg_smul, map_smul]
  have hF_tw : ∀ w η (x : X) u, F w η ((x : Perm A) u) = (conjX x : Perm A) (F w η u) := fun w η x u => by
    dsimp only [F]; rw [← hψ_tm x u w, hconjX x, hproj_comm η (conjX x)]
  let F₀ : A → A := F w₀ (basB.coord j₀)
  have hF₀_nz : F₀ u₀ ≠ 0 := hj₀
  have hF₀_inj : Function.Injective F₀ := by
    let kerF : Submodule K A :=
      { carrier := {u | F₀ u = 0}
        zero_mem' := by
          have := hF_add w₀ (basB.coord j₀) 0 0
          rw [add_zero] at this
          exact add_left_cancel (a := F₀ 0) (by rw [add_zero]; exact this.symm)
        add_mem' := fun {u₁ u₂} h₁ h₂ => by
          have h₁' : F w₀ (basB.coord j₀) u₁ = 0 := h₁
          have h₂' : F w₀ (basB.coord j₀) u₂ = 0 := h₂
          change F w₀ (basB.coord j₀) (u₁ + u₂) = 0
          rw [hF_add, h₁', h₂', add_zero]
        smul_mem' := fun c {u} hu => by
          have hu' : F w₀ (basB.coord j₀) u = 0 := hu
          change F w₀ (basB.coord j₀) (c • u) = 0
          rw [hF_smul, hu', smul_zero] }
    have hker_inv : ∀ x ∈ X, x '' (kerF : Set A) = (kerF : Set A) := fun x hx => by
      ext u; constructor
      · rintro ⟨v, hv, rfl⟩
        have hv0 : F w₀ (basB.coord j₀) v = 0 := hv
        change F w₀ (basB.coord j₀) ((⟨x, hx⟩ : X).1 v) = 0
        rw [hF_tw w₀ (basB.coord j₀) ⟨x, hx⟩ v, hv0]
        obtain ⟨L, hL⟩ := hX_GL (conjX ⟨x, hx⟩).2
        change (conjX ⟨x, hx⟩ : Perm A) 0 = 0
        rw [← hL]; exact map_zero L
      · intro hu
        refine ⟨x⁻¹ u, ?_, perm_apply_inv_self x u⟩
        have h1 := hF_tw w₀ (basB.coord j₀) ⟨x, hx⟩ (x⁻¹ u)
        have hxu : ((⟨x, hx⟩ : X) : Perm A) (x⁻¹ u) = u := perm_apply_inv_self x u
        rw [hxu] at h1
        have hu0 : F₀ u = 0 := hu
        dsimp only [F₀] at hu0
        change F w₀ (basB.coord j₀) (x⁻¹ u) = 0
        rw [hu0] at h1
        obtain ⟨L, hL⟩ := hX_GL (conjX ⟨x, hx⟩).2
        have h0 : (conjX ⟨x, hx⟩ : Perm A) 0 = 0 := by rw [← hL]; exact map_zero L
        exact (conjX ⟨x, hx⟩ : Perm A).injective (h1.symm.trans h0.symm)
    have hker_bot : kerF = ⊥ := (hX_irr kerF hker_inv).resolve_right fun htop =>
      hF₀_nz (by have : u₀ ∈ kerF := htop ▸ trivial; exact this)
    intro u₁ u₂ h
    have hsub : u₁ - u₂ ∈ kerF := by
      change F₀ (u₁ - u₂) = 0
      dsimp only [F₀] at h ⊢
      rw [sub_eq_add_neg, hF_add, ← neg_one_smul K u₂, hF_smul, map_neg, map_one, neg_smul, one_smul, h, add_neg_cancel]
    rw [hker_bot, Submodule.mem_bot] at hsub
    exact sub_eq_zero.1 hsub
  let gA : Perm A := Equiv.ofBijective F₀ (Finite.injective_iff_bijective.1 hF₀_inj)
  have hgA_add : ∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂ := hF_add w₀ (basB.coord j₀)
  have hgA_smul : ∀ (c : K) u, gA (c • u) = σ c • gA u := hF_smul w₀ (basB.coord j₀)
  have hgA_inv_add : ∀ u₁ u₂, gA.symm (u₁ + u₂) = gA.symm u₁ + gA.symm u₂ := fun u₁ u₂ =>
    gA.injective (by simp [hgA_add])
  have hgA_inv_smul : ∀ (c : K) u, gA.symm (c • u) = σ.symm c • gA.symm u := fun c u =>
    gA.injective (by simp [hgA_smul])
  have hF_scalar : ∀ (w : B) (j : Fin b), ∃ c : K, ∀ u : A, F w (basB.coord j) u = σ c • gA u := by
    intro w j
    let L : A →ₗ[K] A :=
      { toFun := fun u => gA.symm (F w (basB.coord j) u)
        map_add' := fun u₁ u₂ => by simp [hF_add, hgA_inv_add]
        map_smul' := fun c u => by
          change gA.symm (F w (basB.coord j) (c • u)) = c • gA.symm (F w (basB.coord j) u)
          rw [hF_smul, hgA_inv_smul, RingEquiv.symm_apply_apply] }
    have hL_comm : ∀ x ∈ X, ∀ u : A, L (x u) = x (L u) := fun x hx u => by
      apply gA.injective
      change gA (gA.symm (F w (basB.coord j) (x u))) = gA (x (gA.symm (F w (basB.coord j) u)))
      rw [gA.apply_symm_apply]
      have h1 : F w (basB.coord j) (x u) = (conjX ⟨x, hx⟩ : Perm A) (F w (basB.coord j) u) :=
        hF_tw w (basB.coord j) ⟨x, hx⟩ u
      have h2 : gA (x (gA.symm (F w (basB.coord j) u))) =
          (conjX ⟨x, hx⟩ : Perm A) (gA (gA.symm (F w (basB.coord j) u))) :=
        hF_tw w₀ (basB.coord j₀) ⟨x, hx⟩ _
      rw [h1, h2, gA.apply_symm_apply]
    by_cases hL0 : L = 0
    · refine ⟨0, fun u => ?_⟩
      have hu0' : L u = 0 := by rw [hL0]; rfl
      have h1 := congrArg gA hu0'
      have hga0 : gA 0 = 0 := add_left_cancel (a := gA 0) (by rw [add_zero]; exact (hgA_add 0 0).symm.trans (by rw [add_zero]))
      have hgs : gA (gA.symm (F w (basB.coord j) u)) = F w (basB.coord j) u := gA.apply_symm_apply _
      change gA (gA.symm (F w (basB.coord j) u)) = gA 0 at h1
      rw [hgs, hga0] at h1
      rw [h1, map_zero, zero_smul]
    · have hker_inv : ∀ x ∈ X, x '' (LinearMap.ker L : Set A) = (LinearMap.ker L : Set A) := fun x hx => by
        ext u; constructor
        · rintro ⟨v, hv, rfl⟩
          have hv0 : L v = 0 := hv
          obtain ⟨Lx, hLx⟩ := hX_GL hx
          change L (x v) = 0
          rw [hL_comm x hx v, hv0]
          change x 0 = 0
          rw [← hLx]; exact map_zero Lx
        · intro hu
          refine ⟨x⁻¹ u, ?_, perm_apply_inv_self x u⟩
          change L (x⁻¹ u) = 0
          have h1 := hL_comm x hx (x⁻¹ u)
          rw [perm_apply_inv_self] at h1
          have h0 : L u = 0 := hu
          rw [h0] at h1
          obtain ⟨Lx, hLx⟩ := hX_GL hx
          exact x.injective (h1.symm.trans (by rw [← hLx]; exact (map_zero Lx).symm))
      have hker_bot : LinearMap.ker L = ⊥ := (hX_irr (LinearMap.ker L) hker_inv).resolve_right fun htop =>
        hL0 (LinearMap.ext fun u => by have : u ∈ LinearMap.ker L := htop ▸ trivial; exact this)
      have hL_inj : Function.Injective L := LinearMap.ker_eq_bot.1 hker_bot
      let M : Perm A := Equiv.ofBijective L (Finite.injective_iff_bijective.1 hL_inj)
      have hM_gam : M ∈ GammaL K A :=
        ⟨RingEquiv.refl K, fun _ _ => L.map_add _ _, fun _ _ => L.map_smul _ _⟩
      have hM_comm : ∀ x ∈ X, M * x = x * M := fun x hx => Equiv.ext fun u => by
        change L (x u) = x (L u); exact hL_comm x hx u
      have hF0_zero : F₀ 0 = 0 := add_left_cancel (a := F₀ 0) (by
        have h := hF_add w₀ (basB.coord j₀) 0 0
        rw [add_zero] at h
        rw [add_zero]; exact h.symm)
      have hu0_nz : u₀ ≠ 0 := fun h => hF₀_nz (by rw [h]; exact hF0_zero)
      have : Nontrivial A := ⟨⟨u₀, 0, hu0_nz⟩⟩
      obtain ⟨sc, ⟨c, rfl⟩, hsc⟩ := hX_cent M hM_gam hM_comm
      refine ⟨c.1, fun u => ?_⟩
      have hMu : M u = c.1 • u := by
        have := congrArg (fun p : Perm A => p u) hsc.symm
        change M u = ((scalarHom K A c : GammaL K A) : Perm A) u at this
        rwa [scalarHom_apply, Units.smul_def] at this
      have hLu : L u = c.1 • u := hMu
      have h1 := congrArg gA hLu
      have hgs : gA (gA.symm (F w (basB.coord j) u)) = F w (basB.coord j) u := gA.apply_symm_apply _
      change gA (gA.symm (F w (basB.coord j) u)) = gA (c.1 • u) at h1
      rwa [hgs, hgA_smul] at h1
  obtain ⟨ξ, hξ⟩ := exists_lin_eq_one (K := K) (by change gA u₀ ≠ 0; exact hF₀_nz)
  let projB : TensorProduct K A B →ₗ[K] B :=
    TensorProduct.lift (LinearMap.mk₂ K (fun (a : A) (b : B) => ξ a • b)
      (fun _ _ _ => by rw [map_add, add_smul])
      (fun _ _ _ => by rw [map_smul, smul_eq_mul, mul_smul])
      (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _))
  have hprojB_tmul : ∀ a' b', projB (a' ⊗ₜ[K] b') = ξ a' • b' := fun _ _ => rfl
  let gB_fun : B → B := fun w => projB (g (u₀ ⊗ₜ[K] w))
  have hg_tmul : ∀ u w, g (u ⊗ₜ[K] w) = gA u ⊗ₜ[K] gB_fun w := by
    intro u w
    choose c hc using hF_scalar w
    let v_w : B := ∑ j : Fin b, σ (c j) • basB j
    have hall : ∀ u' : A, g (u' ⊗ₜ[K] w) = gA u' ⊗ₜ[K] v_w := fun u' => by
      have hs := (basis_sum_haTensorProj basB (g (u' ⊗ₜ[K] w))).symm
      rw [hs]
      calc ∑ j : Fin b, F w (basB.coord j) u' ⊗ₜ[K] basB j
          = ∑ j : Fin b, (σ (c j) • gA u') ⊗ₜ[K] basB j := Finset.sum_congr rfl fun j _ => by rw [hc j u']
        _ = ∑ j : Fin b, gA u' ⊗ₜ[K] (σ (c j) • basB j) := Finset.sum_congr rfl fun j _ => by
            rw [TensorProduct.smul_tmul]
        _ = gA u' ⊗ₜ[K] v_w := by rw [← TensorProduct.tmul_sum]
    have hgu0 := hall u₀
    have hv_eq : gB_fun w = v_w := by
      dsimp only [gB_fun]; rw [hgu0, hprojB_tmul, hξ, one_smul]
    rw [hv_eq]
    exact hall u
  have hgB_inj : Function.Injective gB_fun := fun w₁ w₂ hw => by
    have h1 : g (u₀ ⊗ₜ[K] w₁) = g (u₀ ⊗ₜ[K] w₂) := by rw [hg_tmul, hg_tmul, hw]
    have h2 : u₀ ⊗ₜ[K] (w₁ - w₂) = 0 := by
      rw [TensorProduct.tmul_sub, sub_eq_zero]; exact g.injective h1
    by_contra hne
    exact tensor_tmul_ne_zero hu₀ (sub_ne_zero.2 hne) h2
  let gB : Perm B := Equiv.ofBijective gB_fun (Finite.injective_iff_bijective.1 hgB_inj)
  refine ⟨σ, gA, gB, hgA_add, hgA_smul, ?_, ?_, hg_tmul⟩
  · intro w₁ w₂
    change projB (g (u₀ ⊗ₜ[K] (w₁ + w₂))) = projB (g (u₀ ⊗ₜ[K] w₁)) + projB (g (u₀ ⊗ₜ[K] w₂))
    rw [TensorProduct.tmul_add, hg_add, map_add]
  · intro c w
    change projB (g (u₀ ⊗ₜ[K] (c • w))) = σ c • projB (g (u₀ ⊗ₜ[K] w))
    rw [TensorProduct.tmul_smul, hg_smul, map_smul]

/-! ### 2. Classical matrix group irreducibility (`SLV`, `Sp`, `SUV`, `OmegaV ≥ 7`) -/

lemma slv_irreducible {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [Module.Finite K A] (hd : 2 ≤ Module.finrank K A) :
    ∀ W : Submodule K A, (∀ x ∈ SLV K A, x '' (W : Set A) = (W : Set A)) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]; intro v _
    obtain ⟨u, huW, hu0⟩ : ∃ u ∈ W, u ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.2 h)
    by_cases hv0 : v = 0
    · rw [hv0]; exact W.zero_mem
    · let bas := Module.finBasis K A
      have hSL_conj : ∀ x ∈ SLV K (Fin (Module.finrank K A) → K),
          (permCongrHom bas.equivFun.symm.toEquiv) x ∈ SLV K A := by
        rintro _ ⟨L, hL, rfl⟩
        refine ⟨bas.equivFun.trans (L.trans bas.equivFun.symm), ?_, ?_⟩
        · change (bas.equivFun.trans (L.trans bas.equivFun.symm)).det = 1
          apply Units.ext
          rw [Units.val_one, LinearEquiv.coe_det]
          have hconj : ((bas.equivFun.trans (L.trans bas.equivFun.symm) : A ≃ₗ[K] A) : A →ₗ[K] A) =
              (bas.equivFun.symm : (Fin (Module.finrank K A) → K) →ₗ[K] A) ∘ₗ
                (L : (Fin (Module.finrank K A) → K) →ₗ[K] _) ∘ₗ
                (bas.equivFun.symm.symm : A →ₗ[K] _) := by
            ext z; rfl
          rw [hconj, LinearMap.det_conj]
          have := congrArg Units.val (MonoidHom.mem_ker.1 hL)
          simpa [LinearEquiv.coe_det] using this
        · ext z; rfl
      obtain ⟨g₀, hg₀, hgu⟩ := slv_trans_nonzero hd (bas.equivFun u) (bas.equivFun v)
        (fun h => hu0 (bas.equivFun.injective (by simpa using h)))
        (fun h => hv0 (bas.equivFun.injective (by simpa using h)))
      let g := (permCongrHom bas.equivFun.symm.toEquiv) g₀
      have hgu' : g u = v := by
        change bas.equivFun.symm (g₀ (bas.equivFun u)) = v
        rw [hgu, bas.equivFun.symm_apply_apply]
      have hg_mem : g ∈ SLV K A := hSL_conj g₀ hg₀
      have : v ∈ g '' (W : Set A) := ⟨u, huW, hgu'⟩
      rw [hW g hg_mem] at this
      exact this

lemma sp_irreducible {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    {B : LinearMap.BilinForm K A} (hBa : B.IsAlt) (hBnd : B.Nondegenerate) :
    ∀ W : Submodule K A, (∀ x ∈ Sp K A B, x '' (W : Set A) = (W : Set A)) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]; intro v _
    obtain ⟨u, huW, hu0⟩ : ∃ u ∈ W, u ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.2 h)
    by_cases hv0 : v = 0
    · rw [hv0]; exact W.zero_mem
    · obtain ⟨g, hg, hgu⟩ := sp_trans_nonzero hBa hBnd u v hu0 hv0
      have : v ∈ g '' (W : Set A) := ⟨u, huW, hgu⟩
      rw [hW g hg] at this
      exact this

lemma suv_irreducible {K A : Type*} [Field K] [Fintype K] [AddCommGroup A] [Module K A]
    [Module.Finite K A] (hd : 2 ≤ Module.finrank K A)
    {σ : K ≃+* K} (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl K)
    {B : A → A → K} (hB : IsHermitianForm σ B) :
    ∀ W : Submodule K A, (∀ x ∈ SUV K A B, x '' (W : Set A) = (W : Set A)) → W = ⊥ ∨ W = ⊤ := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : K, σ c₀ ≠ c₀ := by
      by_contra h; push Not at h; exact hσ_ne (RingEquiv.ext h)
    let lam : K := c₀ - σ c₀
    have hlam0 : lam ≠ 0 := sub_ne_zero.2 hc₀.symm
    have hσσ : ∀ z : K, σ (σ z) = z := fun z => by
      conv_lhs => rw [← (RingEquiv.ext_iff.1 hσ_inv z)]; exact σ.apply_symm_apply z
    have hlam_tr : lam + σ lam = 0 := by dsimp only [lam]; rw [map_sub, hσσ c₀]; ring
    have htransv_mem : ∀ s : A, B s s = 0 → ∀ c : K, σ c + c = 0 →
        ∀ u ∈ W, B s u ≠ 0 → c = 0 ∨ s ∈ W := by
      intro s hss c hctr u huW hsu
      by_cases hc0 : c = 0
      · exact Or.inl hc0
      · right
        let φs : A →ₗ[K] K :=
          { toFun := fun z => c * B s z
            map_add' := fun a b => by rw [hB.1, mul_add]
            map_smul' := fun r a => by simp only [RingHom.id_apply, hB.2.1, smul_eq_mul]; ring }
        have hφs : φs s = 0 := by simp [φs, hss]
        let T := LinearEquiv.transvection hφs
        have hT_SLV : T.toEquiv ∈ SLV K A := transvections_subset_SLV K A ⟨φs, s, hφs, fun _ => rfl⟩
        have hT_GUV : T.toEquiv ∈ GUV K A B := by
          refine ⟨T, rfl, fun a b => ?_⟩
          change B (a + (c * B s a) • s) (b + (c * B s b) • s) = B a b
          have has : B a s = σ (B s a) := hB.2.2.1 a s
          calc B (a + (c * B s a) • s) (b + (c * B s b) • s)
              = B (a + (c * B s a) • s) b + (c * B s b) * B (a + (c * B s a) • s) s := by
                  rw [hB.1, hB.2.1]
            _ = (B a b + σ (c * B s a) * B s b) + (c * B s b) * (B a s + σ (c * B s a) * B s s) := by
                  rw [hermitian_add_left hB, hermitian_add_left hB, hermitian_smul_left hB,
                    hermitian_smul_left hB]
            _ = B a b + (σ c + c) * B s b * σ (B s a) := by rw [hss, has, map_mul]; ring
            _ = B a b := by rw [hctr]; ring
        have hTuW : T u ∈ W := by
          have : (T.toEquiv : Perm A) u ∈ T.toEquiv '' (W : Set A) := ⟨u, huW, rfl⟩
          rw [hW T.toEquiv ⟨hT_GUV, hT_SLV⟩] at this; exact this
        have hdiff : (c * B s u) • s ∈ W := by
          have : T u - u = (c * B s u) • s := by change (u + (c * B s u) • s) - u = _; abel
          rw [← this]; exact W.sub_mem hTuW huW
        have hmul0 : c * B s u ≠ 0 := mul_ne_zero hc0 hsu
        have : s = (c * B s u)⁻¹ • ((c * B s u) • s) := by
          rw [smul_smul, inv_mul_cancel₀ hmul0, one_smul]
        rw [this]; exact W.smul_mem _ hdiff
    obtain ⟨e, f, he0, hee, hff, hef⟩ := exists_hyperbolic_pair_hermitian hσ_inv hσ_ne hB hd
    have hiso_span : Submodule.span K {s : A | B s s = 0} = ⊤ := eq_top_iff.2 fun v _ => by
      have he_in : e ∈ Submodule.span K {s : A | B s s = 0} := Submodule.subset_span hee
      have hhit : ∀ w : A, B e w ≠ 0 → w ∈ Submodule.span K {s : A | B s s = 0} := fun w hbw => by
        have hnorm_rhs : σ (-(B w w)) = -(B w w) := by rw [map_neg, hermitian_self_fixed hB w]
        obtain ⟨d, hd_tr⟩ := (hermitian_norm_trace_surjective σ hσ_inv hσ_ne).2 (-(B w w)) hnorm_rhs
        let t := d * (B w e)⁻¹
        have hwe : B w e ≠ 0 := fun h0 => hbw (by rw [hB.2.2.1, h0, map_zero])
        have hBtw : B (t • e + w) (t • e + w) = 0 := by
          rw [hB.1, hermitian_add_left hB, hermitian_add_left hB, hermitian_smul_left hB, hB.2.1,
            hermitian_smul_left hB, hB.2.1, hee]
          have hew : B e w = σ (B w e) := hB.2.2.1 e w
          have h1 : σ t * B e w + t * B w e = σ d + d := by
            simp only [t, map_mul, map_inv₀, ← hew]; field_simp [hew, hwe]
          linear_combination h1 + hd_tr
        have hw_eq : w = (t • e + w) - t • e := by abel
        rw [hw_eq]; exact Submodule.sub_mem _ (Submodule.subset_span hBtw) (Submodule.smul_mem _ t he_in)
      by_cases hbv : B e v ≠ 0
      · exact hhit v hbv
      · push Not at hbv
        have hvf := hhit (v + f) (by rw [hB.1, hbv, hef, zero_add]; exact one_ne_zero)
        have hf_in : f ∈ Submodule.span K {s : A | B s s = 0} := Submodule.subset_span hff
        have : v = (v + f) - f := by abel
        rw [this]; exact Submodule.sub_mem _ hvf hf_in
    obtain ⟨u, huW, hu0⟩ : ∃ u ∈ W, u ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.2 h)
    have hhit_iso0 : ∃ s₀ : A, B s₀ s₀ = 0 ∧ s₀ ∈ W ∧ s₀ ≠ 0 := by
      by_contra hno
      push Not at hno
      have hall_perp : ∀ s : A, B s s = 0 → B s u = 0 := fun s hss => by
        by_contra hsu
        rcases htransv_mem s hss lam (by rw [add_comm]; exact hlam_tr) u huW hsu with h0 | hsW
        · exact hlam0 h0
        · have hs0 : s = 0 := hno s hss hsW
          exact hsu (by rw [hs0, hermitian_zero_left hB])
      have hall_v : ∀ v : A, B v u = 0 := fun v => by
        have hv_sp : v ∈ Submodule.span K {s : A | B s s = 0} := hiso_span ▸ trivial
        induction hv_sp using Submodule.span_induction with
        | mem s hs => exact hall_perp s hs
        | zero => exact hermitian_zero_left hB u
        | add x y _ _ ihx ihy => rw [hermitian_add_left hB, ihx, ihy, add_zero]
        | smul r x _ ihx => rw [hermitian_smul_left hB, ihx, mul_zero]
      have hu_perp : ∀ v : A, B u v = 0 := fun v => by rw [hB.2.2.1, hall_v v, map_zero]
      exact hu0 (hB.2.2.2 u hu_perp)
    obtain ⟨s₀, hs0_iso, hs0W, hs0_nz⟩ := hhit_iso0
    have hall_iso_W : ∀ s : A, B s s = 0 → s ∈ W := fun s hs_iso => by
      by_cases hss0 : B s s₀ ≠ 0
      · exact (htransv_mem s hs_iso lam (by rw [add_comm]; exact hlam_tr) s₀ hs0W hss0).resolve_left hlam0
      · push Not at hss0
        obtain ⟨s₁, hs1_iso, hs1s0⟩ : ∃ s₁ : A, B s₁ s₁ = 0 ∧ B s₁ s₀ ≠ 0 := by
          by_contra h; push Not at h
          have hall : ∀ v : A, B v s₀ = 0 := fun v => by
            have hv_sp : v ∈ Submodule.span K {s : A | B s s = 0} := hiso_span ▸ trivial
            induction hv_sp using Submodule.span_induction with
            | mem x hx => exact h x hx
            | zero => exact hermitian_zero_left hB s₀
            | add x y _ _ ihx ihy => rw [hermitian_add_left hB, ihx, ihy, add_zero]
            | smul r x _ ihx => rw [hermitian_smul_left hB, ihx, mul_zero]
          exact hs0_nz (hB.2.2.2 s₀ fun v => by rw [hB.2.2.1, hall v, map_zero])
        have hs1W : s₁ ∈ W :=
          (htransv_mem s₁ hs1_iso lam (by rw [add_comm]; exact hlam_tr) s₀ hs0W hs1s0).resolve_left hlam0
        by_cases hss1 : B s s₁ ≠ 0
        · exact (htransv_mem s hs_iso lam (by rw [add_comm]; exact hlam_tr) s₁ hs1W hss1).resolve_left hlam0
        · push Not at hss1
          by_cases hs0' : s = 0
          · rw [hs0']; exact W.zero_mem
          · obtain ⟨s₂, hs2_iso, hs2s⟩ : ∃ s₂ : A, B s₂ s₂ = 0 ∧ B s₂ s ≠ 0 := by
              by_contra h; push Not at h
              have hall : ∀ v : A, B v s = 0 := fun v => by
                have hv_sp : v ∈ Submodule.span K {s : A | B s s = 0} := hiso_span ▸ trivial
                induction hv_sp using Submodule.span_induction with
                | mem x hx => exact h x hx
                | zero => exact hermitian_zero_left hB s
                | add x y _ _ ihx ihy => rw [hermitian_add_left hB, ihx, ihy, add_zero]
                | smul r x _ ihx => rw [hermitian_smul_left hB, ihx, mul_zero]
              exact hs0' (hB.2.2.2 s fun v => by rw [hB.2.2.1, hall v, map_zero])
            by_cases hs2s0 : B s₂ s₀ ≠ 0
            · have hs2W : s₂ ∈ W :=
                (htransv_mem s₂ hs2_iso lam (by rw [add_comm]; exact hlam_tr) s₀ hs0W hs2s0).resolve_left hlam0
              exact (htransv_mem s hs_iso lam (by rw [add_comm]; exact hlam_tr) s₂ hs2W
                (fun h0 => hs2s (by rw [hB.2.2.1, h0, map_zero]))).resolve_left hlam0
            · push Not at hs2s0
              have hs1s2_cases : ∃ c : K, c ≠ 0 ∧ B (s₁ + c • s₂) (s₁ + c • s₂) = 0 := by
                by_cases h12 : B s₁ s₂ = 0
                · refine ⟨1, one_ne_zero, ?_⟩
                  have h21 : B s₂ s₁ = 0 := by rw [hB.2.2.1, h12, map_zero]
                  simp [hB.1, hermitian_add_left hB, hs1_iso, hs2_iso, h12, h21]
                · refine ⟨lam * (B s₁ s₂)⁻¹, mul_ne_zero hlam0 (inv_ne_zero h12), ?_⟩
                  rw [hB.1, hermitian_add_left hB, hermitian_add_left hB, hermitian_smul_left hB, hB.2.1,
                    hermitian_smul_left hB, hB.2.1, hs1_iso, hs2_iso]
                  have h21 : B s₂ s₁ = σ (B s₁ s₂) := hB.2.2.1 s₂ s₁
                  have hσinv : σ ((B s₁ s₂)⁻¹) = (B s₂ s₁)⁻¹ := by rw [h21, map_inv₀]
                  rw [map_mul, hσinv]
                  have h21' : B s₂ s₁ ≠ 0 := by rw [h21]; exact (map_ne_zero σ).2 h12
                  simp only [mul_zero, zero_add, add_zero, inv_mul_cancel_right₀ h21', inv_mul_cancel_right₀ h12]
                  rw [add_comm]; exact hlam_tr
              obtain ⟨c, hc_nz, hs'_iso⟩ := hs1s2_cases
              have hs's0 : B (s₁ + c • s₂) s₀ ≠ 0 := by
                rw [hermitian_add_left hB, hermitian_smul_left hB, hs2s0, mul_zero, add_zero]; exact hs1s0
              have hs'W : s₁ + c • s₂ ∈ W :=
                (htransv_mem (s₁ + c • s₂) hs'_iso lam (by rw [add_comm]; exact hlam_tr) s₀ hs0W hs's0).resolve_left hlam0
              have hss' : B s (s₁ + c • s₂) ≠ 0 := by
                rw [hB.1, hB.2.1, hss1, zero_add]
                exact mul_ne_zero hc_nz (fun h0 => hs2s (by rw [hB.2.2.1, h0, map_zero]))
              exact (htransv_mem s hs_iso lam (by rw [add_comm]; exact hlam_tr) (s₁ + c • s₂) hs'W hss').resolve_left hlam0
    rw [eq_top_iff]; rintro v -
    have hv_sp : v ∈ Submodule.span K {s : A | B s s = 0} := hiso_span ▸ trivial
    exact Submodule.span_induction (p := fun z _ => z ∈ W)
      (fun s hs => hall_iso_W s hs) W.zero_mem
      (fun _ _ _ _ hx hy => W.add_mem hx hy)
      (fun r _ _ hx => W.smul_mem r hx) hv_sp

private def haSiegelTransv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u w : V) (hu : Q u = 0) (hw : Q w = 0)
    (huw : QuadraticMap.polarBilin Q u w = 0) : Perm V where
  toFun x := x + (QuadraticMap.polarBilin Q w x) • u - (QuadraticMap.polarBilin Q u x) • w
  invFun x := x - (QuadraticMap.polarBilin Q w x) • u + (QuadraticMap.polarBilin Q u x) • w
  left_inv x := by
    dsimp only
    have hwu : QuadraticMap.polarBilin Q w u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huw
    have huu : QuadraticMap.polarBilin Q u u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
    have hww : QuadraticMap.polarBilin Q w w = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hw, smul_zero]
    have hBw : QuadraticMap.polarBilin Q w
        (x + QuadraticMap.polarBilin Q w x • u - QuadraticMap.polarBilin Q u x • w) =
        QuadraticMap.polarBilin Q w x := by
      simp [map_sub, map_add, map_smul, hwu, hww]
    have hBu : QuadraticMap.polarBilin Q u
        (x + QuadraticMap.polarBilin Q w x • u - QuadraticMap.polarBilin Q u x • w) =
        QuadraticMap.polarBilin Q u x := by
      simp [map_sub, map_add, map_smul, huu, huw]
    rw [hBw, hBu]; module
  right_inv x := by
    dsimp only
    have hwu : QuadraticMap.polarBilin Q w u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huw
    have huu : QuadraticMap.polarBilin Q u u = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
    have hww : QuadraticMap.polarBilin Q w w = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hw, smul_zero]
    have hBw : QuadraticMap.polarBilin Q w
        (x - QuadraticMap.polarBilin Q w x • u + QuadraticMap.polarBilin Q u x • w) =
        QuadraticMap.polarBilin Q w x := by
      simp [map_sub, map_add, map_smul, hwu, hww]
    have hBu : QuadraticMap.polarBilin Q u
        (x - QuadraticMap.polarBilin Q w x • u + QuadraticMap.polarBilin Q u x • w) =
        QuadraticMap.polarBilin Q u x := by
      simp [map_sub, map_add, map_smul, huu, huw]
    rw [hBw, hBu]; module

private lemma haSiegelTransv_mem_SOV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (Q : QuadraticForm K V) (u w : V) (hu : Q u = 0) (hw : Q w = 0)
    (huw : QuadraticMap.polarBilin Q u w = 0) :
    haSiegelTransv Q u w hu hw huw ∈ SOV K V Q := by
  have hwu : QuadraticMap.polarBilin Q w u = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huw
  have huu : QuadraticMap.polarBilin Q u u = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
  have hww : QuadraticMap.polarBilin Q w w = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hw, smul_zero]
  let φw : V →ₗ[K] K := QuadraticMap.polarBilin Q w
  let φu : V →ₗ[K] K := -(QuadraticMap.polarBilin Q u)
  have hφwu : φw u = 0 := hwu
  have hφuw : φu w = 0 := by simp [φu, huw]
  let T₁ := LinearEquiv.transvection hφwu
  let T₂ := LinearEquiv.transvection hφuw
  let L : V ≃ₗ[K] V := T₁.trans T₂
  have hL_eq : L.toEquiv = haSiegelTransv Q u w hu hw huw := by
    ext x
    change (x + φw x • u) + φu (x + φw x • u) • w =
      x + (QuadraticMap.polarBilin Q w x) • u - (QuadraticMap.polarBilin Q u x) • w
    have hφux : φu (x + φw x • u) = -(QuadraticMap.polarBilin Q u x) := by
      change -((QuadraticMap.polarBilin Q) u (x + φw x • u)) = -((QuadraticMap.polarBilin Q) u x)
      rw [map_add, map_smul, smul_eq_mul, huu, mul_zero, add_zero]
    rw [hφux]; simp only [φw]; module
  have hL_SLV : haSiegelTransv Q u w hu hw huw ∈ SLV K V := by
    rw [← hL_eq]
    have h1 : T₁.toEquiv ∈ SLV K V := transvections_subset_SLV K V ⟨φw, u, hφwu, fun _ => rfl⟩
    have h2 : T₂.toEquiv ∈ SLV K V := transvections_subset_SLV K V ⟨φu, w, hφuw, fun _ => rfl⟩
    exact (SLV K V).mul_mem h2 h1
  have hL_GOV : haSiegelTransv Q u w hu hw huw ∈ GOV K V Q := by
    refine ⟨L, hL_eq.symm, fun x => ?_⟩
    have hL_eval : L x = (x + (QuadraticMap.polarBilin Q w x) • u) +
        (-QuadraticMap.polarBilin Q u x) • w := by
      change L.toEquiv x = _; rw [hL_eq]
      change x + (QuadraticMap.polarBilin Q w x) • u - (QuadraticMap.polarBilin Q u x) • w = _
      module
    rw [hL_eval]
    have hQ1 : Q (x + QuadraticMap.polarBilin Q w x • u) =
        Q x + QuadraticMap.polarBilin Q w x * QuadraticMap.polarBilin Q x u := by
      rw [QuadraticMap.map_add Q x (QuadraticMap.polarBilin Q w x • u),
        QuadraticMap.map_smul Q _ u, hu, smul_zero, add_zero,
        ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul]
    have hQ2 : Q ((x + QuadraticMap.polarBilin Q w x • u) + (-QuadraticMap.polarBilin Q u x) • w) =
        Q (x + QuadraticMap.polarBilin Q w x • u) +
          (-QuadraticMap.polarBilin Q u x) * QuadraticMap.polarBilin Q x w := by
      rw [QuadraticMap.map_add Q _ ((-QuadraticMap.polarBilin Q u x) • w),
        QuadraticMap.map_smul Q _ w, hw, smul_zero, add_zero, ← QuadraticMap.polarBilin_apply_apply]
      have hpol : QuadraticMap.polarBilin Q (x + QuadraticMap.polarBilin Q w x • u)
          ((-QuadraticMap.polarBilin Q u x) • w) =
          (-QuadraticMap.polarBilin Q u x) * QuadraticMap.polarBilin Q x w := by
        rw [LinearMap.map_smul, LinearMap.map_add, LinearMap.add_apply, LinearMap.map_smul,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, huw, mul_zero, add_zero]
      rw [hpol]
    rw [hQ2, hQ1]
    have hcomm_xw : QuadraticMap.polarBilin Q x w = QuadraticMap.polarBilin Q w x := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; rfl
    have hcomm_xu : QuadraticMap.polarBilin Q x u = QuadraticMap.polarBilin Q u x := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; rfl
    rw [hcomm_xw, hcomm_xu]; ring
  exact ⟨hL_GOV, hL_SLV⟩

private lemma haSiegelTransv_commutator_mem_OmegaV {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (Q : QuadraticForm K V) (u w e f : V)
    (hu : Q u = 0) (hw : Q w = 0) (he : Q e = 0) (hf : Q f = 0)
    (huw : QuadraticMap.polarBilin Q u w = 0)
    (hue : QuadraticMap.polarBilin Q u e = 0) (huf : QuadraticMap.polarBilin Q u f = 0)
    (hwe : QuadraticMap.polarBilin Q w e = 0) (hwf : QuadraticMap.polarBilin Q w f = 0)
    (hef : QuadraticMap.polarBilin Q e f = 1) :
    haSiegelTransv Q u w hu hw huw ∈ OmegaV K V Q := by
  let B := QuadraticMap.polarBilin Q
  have heu : B e u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hue
  have hfu : B f u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huf
  have hew : B e w = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hwe
  have hfw : B f w = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hwf
  have hfe : B f e = 1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hef
  have huu : B u u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
  have hww : B w w = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hw, smul_zero]
  have hee : B e e = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he, smul_zero]
  have hff : B f f = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hf, smul_zero]
  have hwu : B w u = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact huw
  let A := haSiegelTransv Q u e hu he hue
  let C := haSiegelTransv Q f w hf hw hfw
  let S := haSiegelTransv Q u w hu hw huw
  have hA_mem : A ∈ SOV K V Q := haSiegelTransv_mem_SOV Q u e hu he hue
  have hC_mem : C ∈ SOV K V Q := haSiegelTransv_mem_SOV Q f w hf hw hfw
  have hcomm_mem : A * C * A⁻¹ * C⁻¹ ∈ OmegaV K V Q := by
    rw [OmegaV, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator hA_mem hC_mem
  have heq : A * C * A⁻¹ * C⁻¹ = S := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    ext x
    simp only [Perm.mul_apply, A, C, S, haSiegelTransv, Equiv.coe_fn_mk]
    have hwe' : QuadraticMap.polarBilin Q w e = 0 := hwe
    have hwu' : QuadraticMap.polarBilin Q w u = 0 := hwu
    have hww' : QuadraticMap.polarBilin Q w w = 0 := hww
    have hue' : QuadraticMap.polarBilin Q u e = 0 := hue
    have huf' : QuadraticMap.polarBilin Q u f = 0 := huf
    have huw' : QuadraticMap.polarBilin Q u w = 0 := huw
    have huu' : QuadraticMap.polarBilin Q u u = 0 := huu
    have hwf' : QuadraticMap.polarBilin Q w f = 0 := hwf
    have hfe' : QuadraticMap.polarBilin Q f e = 1 := hfe
    have hff' : QuadraticMap.polarBilin Q f f = 0 := hff
    have hfu' : QuadraticMap.polarBilin Q f u = 0 := hfu
    have hfw' : QuadraticMap.polarBilin Q f w = 0 := hfw
    have hee' : QuadraticMap.polarBilin Q e e = 0 := hee
    have hef' : QuadraticMap.polarBilin Q e f = 1 := hef
    have heu' : QuadraticMap.polarBilin Q e u = 0 := heu
    have hew' : QuadraticMap.polarBilin Q e w = 0 := hew
    simp only [map_sub, map_add, map_smul, smul_eq_mul,
      hue', huf', hwe', hwf', huw', huu', hww', hef', hfe', hwu', hfu', hew']
    module
  change S ∈ OmegaV K V Q
  rwa [← heq]

private lemma haNondeg_perp_hyperbolic {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (e f : V) (he : Q e = 0) (hf : Q f = 0) (hef : QuadraticMap.polarBilin Q e f = 1) :
    let W := LinearMap.ker (QuadraticMap.polarBilin Q e) ⊓
      LinearMap.ker (QuadraticMap.polarBilin Q f)
    (QuadraticMap.polarBilin (Q.comp W.subtype)).Nondegenerate := by
  intro W
  let B := QuadraticMap.polarBilin Q
  have hfe : B f e = 1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hef
  have hee : B e e = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he, smul_zero]
  have hff : B f f = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hf, smul_zero]
  have hsep : ∀ w : W, (∀ y : W, B w.1 y.1 = 0) → w = 0 := by
    intro w hw0
    have hV : ∀ z : V, B w.1 z = 0 := fun z => by
      let zW : V := z - B e z • f - B f z • e
      have hzW_mem : zW ∈ W := by
        refine ⟨?_, ?_⟩
        · change B e (z - B e z • f - B f z • e) = 0
          simp [B, map_sub, map_smul, hef, hee]
        · change B f (z - B e z • f - B f z • e) = 0
          simp [B, map_sub, map_smul, hfe, hff]
      have hwzW : B w.1 zW = 0 := hw0 ⟨zW, hzW_mem⟩
      have hwe : B w.1 e = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w.2.1
      have hwf : B w.1 f = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w.2.2
      simp only [zW, map_sub, map_smul, smul_eq_mul, hwf, hwe, mul_zero, sub_zero] at hwzW
      exact hwzW
    exact Subtype.ext (hQ.1 w.1 hV)
  refine ⟨fun w hw => hsep w fun y => hw y, fun w hw => hsep w fun y => ?_⟩
  have h1 : B y.1 w.1 = 0 := hw y
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] at h1
  exact h1

lemma omegaV_irreducible (hTrans : ClassicalPolarGeneration)
    {p e a : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha : 7 ≤ a)
    {Q : QuadraticForm (GaloisField p e) (Fin a → GaloisField p e)}
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ∀ W : Submodule (GaloisField p e) (Fin a → GaloisField p e),
      (∀ x ∈ OmegaV (GaloisField p e) (Fin a → GaloisField p e) Q, x '' (W : Set _) = (W : Set _)) →
      W = ⊥ ∨ W = ⊤ := by
  classical
  let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
  let B := QuadraticMap.polarBilin Q
  have hQ_add : ∀ u v : Fin a → GaloisField p e, Q (u + v) = Q u + Q v + B u v := fun u v => by
    have := QuadraticMap.polarBilin_apply_apply Q u v
    unfold QuadraticMap.polar at this; linear_combination -this
  have hTransO := hTrans.2 p e a Q he (by omega) hQnd
  obtain ⟨e₀, f₀, _, he₀, hf₀, he₀f₀⟩ :=
    exists_hyperbolic_pair_quadratic Q hQnd (by rw [Module.finrank_fin_fun]; omega)
  have hsing_span : Submodule.span (GaloisField p e) {s : Fin a → GaloisField p e | Q s = 0} = ⊤ :=
      eq_top_iff.2 fun w _ => by
    have he0_in : e₀ ∈ Submodule.span (GaloisField p e) {s : Fin a → GaloisField p e | Q s = 0} :=
      Submodule.subset_span he₀
    have hnot_perp : ∀ v : Fin a → GaloisField p e, B e₀ v ≠ 0 →
        v ∈ Submodule.span (GaloisField p e) {s : Fin a → GaloisField p e | Q s = 0} := fun v hbv => by
      let t := -Q v * (B e₀ v)⁻¹
      have hQtv : Q (t • e₀ + v) = 0 := by
        rw [hQ_add, QuadraticMap.map_smul, he₀, smul_eq_mul, mul_zero, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
        simp only [t]; field_simp [hbv]; ring
      have hv_eq : v = (t • e₀ + v) - t • e₀ := by abel
      rw [hv_eq]; exact Submodule.sub_mem _ (Submodule.subset_span hQtv) (Submodule.smul_mem _ t he0_in)
    by_cases hbw : B e₀ w ≠ 0
    · exact hnot_perp w hbw
    · push Not at hbw
      have hwf := hnot_perp (w + f₀) (by rw [map_add, hbw, he₀f₀, zero_add]; exact one_ne_zero)
      have hf_in : f₀ ∈ Submodule.span (GaloisField p e) {s : Fin a → GaloisField p e | Q s = 0} :=
        Submodule.subset_span hf₀
      have : w = (w + f₀) - f₀ := by abel
      rw [this]; exact Submodule.sub_mem _ hwf hf_in
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have h_sing_win : ∀ u₀ : Fin a → GaloisField p e, u₀ ≠ 0 → Q u₀ = 0 → u₀ ∈ W → W = ⊤ :=
        fun u₀ hu₀ hQu₀ hu₀W => by
      rw [eq_top_iff]; rintro v -
      have hall_sing : ∀ s : Fin a → GaloisField p e, Q s = 0 → s ∈ W := fun s hQs => by
        by_cases hs0 : s = 0
        · rw [hs0]; exact W.zero_mem
        · obtain ⟨g, hg, hgu⟩ := hTransO.1 u₀ s hu₀ hs0 hQu₀ hQs
          have : s ∈ g '' (W : Set (Fin a → GaloisField p e)) := ⟨u₀, hu₀W, hgu⟩
          rwa [hW g hg] at this
      have hv_sp : v ∈ Submodule.span (GaloisField p e) {s : Fin a → GaloisField p e | Q s = 0} :=
        hsing_span ▸ trivial
      exact Submodule.span_induction (p := fun z _ => z ∈ W)
        (fun s hs => hall_sing s hs) W.zero_mem
        (fun _ _ _ _ hx hy => W.add_mem hx hy)
        (fun r _ _ hx => W.smul_mem r hx) hv_sp
    obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W, v ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.2 h)
    by_cases hQv : Q v = 0
    · exact h_sing_win v hv0 hQv hvW
    · obtain ⟨e₁, hQe₁, hBe₁v⟩ : ∃ e₁ : Fin a → GaloisField p e, Q e₁ = 0 ∧ B e₁ v ≠ 0 := by
        by_contra h; push Not at h
        have hall : ∀ w : Fin a → GaloisField p e, B w v = 0 := fun w => by
          have hw_sp : w ∈ Submodule.span (GaloisField p e) {s : Fin a → GaloisField p e | Q s = 0} :=
            hsing_span ▸ trivial
          induction hw_sp using Submodule.span_induction with
          | mem s hs => exact h s hs
          | zero => simp
          | add x y _ _ ihx ihy => simp [map_add, ihx, ihy]
          | smul r x _ ihx => simp [map_smul, ihx]
        exact hv0 (hQnd.2 v hall)
      have he₁_nz : e₁ ≠ 0 := fun h0 => hBe₁v (by rw [h0, map_zero, LinearMap.zero_apply])
      obtain ⟨y, hy⟩ : ∃ y : Fin a → GaloisField p e, B e₁ y ≠ 0 := by
        by_contra h; push Not at h; exact he₁_nz (hQnd.1 e₁ h)
      let y₁ : Fin a → GaloisField p e := (B e₁ y)⁻¹ • y
      have he1y1 : B e₁ y₁ = 1 := by simp [y₁, inv_mul_cancel₀ hy]
      have hy1e1 : B y₁ e₁ = 1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he1y1
      let f₁ : Fin a → GaloisField p e := y₁ + (-(Q y₁)) • e₁
      have he1e1 : B e₁ e₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQe₁, smul_zero]
      have hQf₁ : Q f₁ = 0 := by
        dsimp only [f₁]
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q y₁) e₁, hQe₁, smul_zero, add_zero,
          ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul, hy1e1, mul_one, add_neg_cancel]
      have he1f1 : B e₁ f₁ = 1 := by simp [f₁, he1e1, he1y1]
      have hfin_ker2 : ∀ (W₀ : Submodule (GaloisField p e) (Fin a → GaloisField p e))
          (x₁ x₂ : Fin a → GaloisField p e),
          Module.finrank (GaloisField p e) W₀ ≤
            Module.finrank (GaloisField p e) ↥(W₀ ⊓ (LinearMap.ker (B x₁) ⊓ LinearMap.ker (B x₂))) + 2 :=
          fun W₀ x₁ x₂ => by
        let φ : W₀ →ₗ[GaloisField p e] (GaloisField p e × GaloisField p e) :=
          { toFun := fun z => (B x₁ z.1, B x₂ z.1)
            map_add' := fun a b => by simp
            map_smul' := fun r a => by simp }
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        have hr_le : Module.finrank (GaloisField p e) (LinearMap.range φ) ≤ 2 :=
          (Submodule.finrank_le _).trans (by simp [Module.finrank_prod])
        have hmap_le : Submodule.map W₀.subtype (LinearMap.ker φ) ≤
            W₀ ⊓ (LinearMap.ker (B x₁) ⊓ LinearMap.ker (B x₂)) := by
          rintro _ ⟨z, hz, rfl⟩
          exact ⟨z.2, (Prod.ext_iff.1 hz).1, (Prod.ext_iff.1 hz).2⟩
        have hker_le : Module.finrank (GaloisField p e) (LinearMap.ker φ) ≤
            Module.finrank (GaloisField p e) ↥(W₀ ⊓ (LinearMap.ker (B x₁) ⊓ LinearMap.ker (B x₂))) := by
          rw [← Submodule.finrank_map_subtype_eq W₀ (LinearMap.ker φ)]
          exact Submodule.finrank_mono hmap_le
        omega
      let W₁ : Submodule (GaloisField p e) (Fin a → GaloisField p e) :=
        LinearMap.ker (B e₁) ⊓ LinearMap.ker (B f₁)
      have hW₁_nd := haNondeg_perp_hyperbolic Q hQnd e₁ f₁ hQe₁ hQf₁ he1f1
      have hW₁_dim : 3 ≤ Module.finrank (GaloisField p e) W₁ := by
        have h := hfin_ker2 ⊤ e₁ f₁
        rw [top_inf_eq, finrank_top, Module.finrank_fin_fun] at h
        change a ≤ Module.finrank (GaloisField p e) W₁ + 2 at h
        omega
      obtain ⟨e₂W, f₂W, _, hQe₂, hQf₂, he₂f₂⟩ :=
        exists_hyperbolic_pair_quadratic (Q.comp W₁.subtype) hW₁_nd hW₁_dim
      let e₂ : Fin a → GaloisField p e := e₂W.1
      let f₂ : Fin a → GaloisField p e := f₂W.1
      have hQe₂' : Q e₂ = 0 := hQe₂
      have hQf₂' : Q f₂ = 0 := hQf₂
      have he1e2 : B e₁ e₂ = 0 := e₂W.2.1
      have hf1e2 : B f₁ e₂ = 0 := e₂W.2.2
      have he1f2 : B e₁ f₂ = 0 := f₂W.2.1
      have hf1f2 : B f₁ f₂ = 0 := f₂W.2.2
      have he2e1 : B e₂ e₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he1e2
      have he2f1 : B e₂ f₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hf1e2
      have hf2e1 : B f₂ e₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he1f2
      have hf2f1 : B f₂ f₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hf1f2
      have he2e2 : B e₂ e₂ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQe₂', smul_zero]
      have hf2f2 : B f₂ f₂ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQf₂', smul_zero]
      have he2f2 : B e₂ f₂ = 1 := he₂f₂
      have hf2e2 : B f₂ e₂ = 1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he₂f₂
      have hf1e1 : B f₁ e₁ = 1 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact he1f1
      have hf1f1 : B f₁ f₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQf₁, smul_zero]
      let W₂ : Submodule (GaloisField p e) (Fin a → GaloisField p e) :=
        W₁ ⊓ (LinearMap.ker (B e₂) ⊓ LinearMap.ker (B f₂))
      have hW₂_nd : (QuadraticMap.polarBilin (Q.comp W₂.subtype)).Nondegenerate := by
        have hsep : ∀ w : W₂, (∀ y : W₂, B w.1 y.1 = 0) → w = 0 := fun w hw0 => by
          have hV : ∀ z : Fin a → GaloisField p e, B w.1 z = 0 := fun z => by
            let zW : Fin a → GaloisField p e :=
              z - B e₁ z • f₁ - B f₁ z • e₁ - B e₂ z • f₂ - B f₂ z • e₂
            have hzW : zW ∈ W₂ := by
              refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
              · change B e₁ zW = 0
                simp [B, zW, map_sub, map_smul, he1f1, he1e1, he1f2, he1e2]
              · change B f₁ zW = 0
                simp [B, zW, map_sub, map_smul, hf1f1, hf1e1, hf1f2, hf1e2]
              · change B e₂ zW = 0
                simp [B, zW, map_sub, map_smul, he2f1, he2e1, he2f2, he2e2]
              · change B f₂ zW = 0
                simp [B, zW, map_sub, map_smul, hf2f1, hf2e1, hf2f2, hf2e2]
            have hwzW : B w.1 zW = 0 := hw0 ⟨zW, hzW⟩
            have hwe1 : B w.1 e₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w.2.1.1
            have hwf1 : B w.1 f₁ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w.2.1.2
            have hwe2 : B w.1 e₂ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w.2.2.1
            have hwf2 : B w.1 f₂ = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact w.2.2.2
            simp only [zW, map_sub, map_smul, smul_eq_mul, hwf1, hwe1, hwf2, hwe2, mul_zero, sub_zero] at hwzW
            exact hwzW
          exact Subtype.ext (hQnd.1 w.1 hV)
        refine ⟨fun w hw => hsep w fun y => hw y, fun w hw => hsep w fun y => ?_⟩
        have h1 : B y.1 w.1 = 0 := hw y
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] at h1
        exact h1
      have hW₂_dim : 3 ≤ Module.finrank (GaloisField p e) W₂ := by
        have h1 := hfin_ker2 ⊤ e₁ f₁
        rw [top_inf_eq, finrank_top, Module.finrank_fin_fun] at h1
        have h2 := hfin_ker2 W₁ e₂ f₂
        change a ≤ Module.finrank (GaloisField p e) W₁ + 2 at h1
        change Module.finrank (GaloisField p e) W₁ ≤ Module.finrank (GaloisField p e) W₂ + 2 at h2
        omega
      obtain ⟨e₃W, f₃W, _, hQe₃, hQf₃, he₃f₃⟩ :=
        exists_hyperbolic_pair_quadratic (Q.comp W₂.subtype) hW₂_nd hW₂_dim
      let e₃ : Fin a → GaloisField p e := e₃W.1
      let f₃ : Fin a → GaloisField p e := f₃W.1
      have hQe₃' : Q e₃ = 0 := hQe₃
      have hQf₃' : Q f₃ = 0 := hQf₃
      have hS_mem : haSiegelTransv Q e₁ e₂ hQe₁ hQe₂' he1e2 ∈ OmegaV (GaloisField p e) (Fin a → GaloisField p e) Q :=
        haSiegelTransv_commutator_mem_OmegaV Q e₁ e₂ e₃ f₃ hQe₁ hQe₂' hQe₃' hQf₃' he1e2
          e₃W.2.1.1 f₃W.2.1.1 e₃W.2.2.1 f₃W.2.2.1 he₃f₃
      let S := haSiegelTransv Q e₁ e₂ hQe₁ hQe₂' he1e2
      have hSvW : S v ∈ W := by
        have : S v ∈ S '' (W : Set (Fin a → GaloisField p e)) := ⟨v, hvW, rfl⟩
        rwa [hW S hS_mem] at this
      let w : Fin a → GaloisField p e := S v - v
      have hwW : w ∈ W := W.sub_mem hSvW hvW
      have hw_eq : w = B e₂ v • e₁ - B e₁ v • e₂ := by
        change (v + B e₂ v • e₁ - B e₁ v • e₂) - v = B e₂ v • e₁ - B e₁ v • e₂; module
      have hQw : Q w = 0 := by
        simp only [hw_eq, sub_eq_add_neg, hQ_add, QuadraticMap.map_smul, QuadraticMap.map_neg,
          hQe₁, hQe₂', smul_eq_mul, mul_zero, zero_add, add_zero,
          map_smul, LinearMap.smul_apply, map_neg, he1e2, neg_zero]
      have hw_nz : w ≠ 0 := fun h0 => by
        have h1 := congrArg (fun x : Fin a → GaloisField p e => B x f₂) h0
        have he2f2' : B e₂ f₂ = 1 := he₂f₂
        have he1f2' : B e₁ f₂ = 0 := he1f2
        have hBw : B w f₂ = -(B e₁ v) := by
          rw [hw_eq, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            he1f2', mul_zero, zero_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, he2f2', mul_one]
        rw [hBw, map_zero, LinearMap.zero_apply, neg_eq_zero] at h1
        exact hBe₁v h1
      exact h_sing_win w hw_nz hQw hwW

end GaloisGroups.E2E.Primitive.Main
