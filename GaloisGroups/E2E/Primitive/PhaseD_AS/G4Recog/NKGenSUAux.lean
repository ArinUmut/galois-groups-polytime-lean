import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenBase
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSCtx
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegBoundsSpU

/-!
# Partner Pair, Incidence, and `≤ 5` Generator Bound for `SU` (`N_k`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenSU`)

Proves `nk_partner_and_gens_su`: for `PSU ≤ H ≤ PΓU` acting on a non-degenerate `k`-subspace
orbit `Ω_sub ⊆ NondegHerm B k` (`24 ≤ d`, `1 ≤ k`, `4 * k + 10 ≤ d`), there exist a singular
point `s₀ : SingPtsU B` and partner `W₁ ∈ Ω_sub` (`W₁ ≠ W₀`) such that:
1. `Stab_H(W₀, W₁) ≤ Stab_H(s₀)`,
2. `GenOverLE (Stab_H(W₀, W₁)) (Stab_H(s₀)) 5` (`+1` `RingAut`, `+0` norm-scaling & unipotent
   radical, `+1` `det` mod `(d-2)`-th powers in `U₁`, `+2` simple `PSU(V₀)`, `+1` cyclic torus),
3. `s₀ ∈ W^⊥ ↔ W ∈ Stab_H(s₀) • W₀`, plus point separation on `SingPtsU B` and block separation.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4NKGenSUAux

lemma herm_sigma_invol {K : Type*} [Field K] {σ : K ≃+* K} (hσ : σ.symm = σ) (a : K) :
    σ (σ a) = a := by
  have := congrArg (fun g : K ≃+* K => g (σ a)) hσ.symm
  simpa using this

/-- Composition of two unitary Eichler transformations with the same singular axis `s`. -/
lemma suEichler_comp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) {B : V → V → K} (hB : IsHermitianForm σ B)
    (s e₁ e₂ : V) (c₁ c₂ : K) (hss : B s s = 0) (hse₁ : B s e₁ = 0) (hse₂ : B s e₂ = 0)
    (hc₁ : c₁ + σ c₁ = -B e₁ e₁) (hc₂ : c₂ + σ c₂ = -B e₂ e₂) :
    ∀ x : V,
      suEichler hσ hB s e₁ c₁ hss hse₁ hc₁ (suEichler hσ hB s e₂ c₂ hss hse₂ hc₂ x) =
        suEichler hσ hB s (e₁ + e₂) (c₁ + c₂ - B e₁ e₂) hss
          (by rw [hB.1, hse₁, hse₂, add_zero])
          (by
            have h12 : σ (B e₁ e₂) = B e₂ e₁ := (hB.2.2.1 e₂ e₁).symm
            rw [hermitian_add_left hB, hB.1, hB.1, map_sub, map_add, h12]
            linear_combination hc₁ + hc₂)
          x := fun x => by
  have hes₁ : B e₁ s = 0 := by rw [hB.2.2.1, hse₁, map_zero]
  change (x + (B e₂ x + c₂ * B s x) • s - B s x • e₂) +
      (B e₁ (x + (B e₂ x + c₂ * B s x) • s - B s x • e₂) +
        c₁ * B s (x + (B e₂ x + c₂ * B s x) • s - B s x • e₂)) • s -
      B s (x + (B e₂ x + c₂ * B s x) • s - B s x • e₂) • e₁ =
    x + (B (e₁ + e₂) x + (c₁ + c₂ - B e₁ e₂) * B s x) • s - B s x • (e₁ + e₂)
  have hBs : B s (x + (B e₂ x + c₂ * B s x) • s - B s x • e₂) = B s x := by
    rw [hermitian_sub_right hB, hB.1, hB.2.1, hB.2.1, hss, hse₂]; ring
  have hBe : B e₁ (x + (B e₂ x + c₂ * B s x) • s - B s x • e₂) = B e₁ x - B s x * B e₁ e₂ := by
    rw [hermitian_sub_right hB, hB.1, hB.2.1, hB.2.1, hes₁]; ring
  rw [hBs, hBe, hermitian_add_left hB]
  module

/-- Every nondegenerate Hermitian subspace of dimension `≥ 2` over `𝔽_{q₀²}` contains a hyperbolic
pair `(s, s')` (`B s s = 0`, `B s' s' = 0`, `B s s' = 1`). -/
lemma exists_hyp_pair_herm {p f : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    {W : Type*} [AddCommGroup W] [Module (GaloisField p (2 * f)) W] [Finite W]
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)} (hσ : σ.symm = σ)
    (hne : σ ≠ RingEquiv.refl _)
    {B : W → W → GaloisField p (2 * f)} (hB : IsHermitianForm σ B)
    (h2W : 2 ≤ Module.finrank (GaloisField p (2 * f)) W) :
    ∃ s s' : W, s ≠ 0 ∧ B s s = 0 ∧ B s' s' = 0 ∧ B s s' = 1 := by
  classical
  let _ : Fintype (GaloisField p (2 * f)) := Fintype.ofFinite _
  have hcard := card_herm_eq_c_ge_sharp hf hσ hne hB h2W (c := 0) (map_zero σ)
  have hp2 : 2 ≤ p ^ f := by
    have : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
  have hpos : 0 < Nat.card {v : W // v ≠ 0 ∧ B v v = 0} := by
    have h1 : 1 ≤ (p ^ f) ^ 2 - 1 := by
      have h4 : 4 ≤ (p ^ f) ^ 2 := by nlinarith
      omega
    have h2 : 1 ≤ (p ^ f) ^ (2 * Module.finrank (GaloisField p (2 * f)) W - 3) :=
      Nat.one_le_pow _ _ (by omega)
    nlinarith
  obtain ⟨⟨s, hs0, hss⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  obtain ⟨y, hsy⟩ : ∃ y : W, B s y ≠ 0 := by
    by_contra hall; push Not at hall; exact hs0 (hB.2.2.2 s hall)
  let y₁ : W := (B s y)⁻¹ • y
  have hsy1 : B s y₁ = 1 := by rw [hB.2.1, inv_mul_cancel₀ hsy]
  have hy1s : B y₁ s = 1 := by rw [hB.2.2.1, hsy1, map_one]
  obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B y₁ y₁)
    (by rw [map_neg, hermitian_self_fixed hB])
  let s' : W := y₁ + c • s
  have hss' : B s s' = 1 := by
    simp only [s', hB.1, hB.2.1, hsy1, hss, mul_zero, add_zero]
  have hs's' : B s' s' = 0 := by
    simp only [s', hermitian_add_left hB, hB.1, hB.2.1, hermitian_smul_left hB, hsy1, hy1s, hss,
      mul_zero, add_zero]
    linear_combination hc
  exact ⟨s, s', hs0, hss, hs's', hss'⟩

/-- Every nondegenerate Hermitian subspace of dimension `≥ 2` over `𝔽_{q₀²}` is spanned by its
singular vectors. -/
lemma span_sing_eq_top_herm {p f : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    {W : Type*} [AddCommGroup W] [Module (GaloisField p (2 * f)) W] [Finite W]
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)} (hσ : σ.symm = σ)
    (hne : σ ≠ RingEquiv.refl _)
    {B : W → W → GaloisField p (2 * f)} (hB : IsHermitianForm σ B)
    (h2W : 2 ≤ Module.finrank (GaloisField p (2 * f)) W) :
    Submodule.span (GaloisField p (2 * f)) {v : W | B v v = 0} = ⊤ := by
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨u₀, v₀, -, huu, hvv, huv⟩ := exists_hyp_pair_herm hf hσ hne hB h2W
  have hvu : B v₀ u₀ = 1 := by rw [hB.2.2.1, huv, map_one]
  refine Submodule.eq_top_iff'.2 fun x => ?_
  let w : W := x - B v₀ x • u₀ - B u₀ x • v₀
  have huw : B u₀ w = 0 := by
    simp only [w, hermitian_sub_right hB, hB.2.1, huu, huv]; ring
  have hvw : B v₀ w = 0 := by
    simp only [w, hermitian_sub_right hB, hB.2.1, hvu, hvv]; ring
  have hwu : B w u₀ = 0 := by rw [hB.2.2.1, huw, map_zero]
  have hwv : B w v₀ = 0 := by rw [hB.2.2.1, hvw, map_zero]
  obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B w w)
    (by rw [map_neg, hermitian_self_fixed hB])
  let z : W := w + c • u₀ + v₀
  have hzz : B z z = 0 := by
    simp only [z, hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
      huw, hvw, hwu, hwv, huu, hvv, huv, hvu]
    linear_combination hc
  have hx_eq : x = z + (B v₀ x - c) • u₀ + (B u₀ x - 1) • v₀ := by
    simp only [z, w]; module
  rw [hx_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span hzz)
    (Submodule.smul_mem _ _ (Submodule.subset_span huu)))
    (Submodule.smul_mem _ _ (Submodule.subset_span hvv))


lemma nk_su_perp_compl {p f d : ℕ} [Fact p.Prime]
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    {B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f)}
    (hB : IsHermitianForm σ B)
    (U : Submodule (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))
    (hUnd : ∀ u ∈ U, (∀ v ∈ U, B u v = 0) → u = 0) :
    let K := GaloisField p (2 * f)
    let V := Fin d → K
    let Up : Submodule K V :=
      { carrier := {v | ∀ u ∈ U, B u v = 0}
        add_mem' := fun ha hb u hu => by change B u (_ + _) = 0; rw [hB.1, ha u hu, hb u hu, add_zero]
        zero_mem' := fun u _ => hermitian_zero_right hB u
        smul_mem' := fun r _ ha u hu => by change B u (r • _) = 0; rw [hB.2.1, ha u hu, mul_zero] }
    IsCompl U Up ∧ Module.finrank K Up = d - Module.finrank K U ∧
      IsHermitianForm σ (fun x y : Up => B x.1 y.1) := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    rw [hB.2.2.1 y x]; exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rwa [map_zero])⟩
  let Up : Submodule K V :=
    { carrier := {v | ∀ u ∈ U, B u v = 0}
      add_mem' := fun ha hb u hu => by change B u (_ + _) = 0; rw [hB.1, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => hermitian_zero_right hB u
      smul_mem' := fun r _ ha u hu => by change B u (r • _) = 0; rw [hB.2.1, ha u hu, mul_zero] }
  have hdisj : Disjoint U Up := by
    rw [Submodule.disjoint_def]; intro z hzU hzP; exact hUnd z hzU fun y hy => (hSym y z).1 (hzP y hy)
  have hdim_ge : d - Module.finrank K U ≤ Module.finrank K Up := by
    let bU := Module.finBasis K U
    let ev : V →ₗ[K] (Fin (Module.finrank K U) → K) :=
      { toFun := fun v i => B (bU i).1 v,
        map_add' := fun _ _ => funext fun _ => hB.1 _ _ _,
        map_smul' := fun _ _ => funext fun _ => hB.2.1 _ _ _ }
    have hker : LinearMap.ker ev ≤ Up := fun v hv u hu => by
      have hu_eq : u = ∑ i, (bU.repr ⟨u, hu⟩ i) • (bU i).1 := by
        have h1 := congrArg U.subtype (bU.sum_repr ⟨u, hu⟩).symm
        simpa only [Submodule.coe_subtype, map_sum, map_smul] using h1
      rw [hu_eq, hermitian_sum_left hB]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hvi : B ((bU i : U) : Fin d → GaloisField p (2 * f)) v = 0 := congrFun hv i
      simp only [hermitian_smul_left hB, hvi, mul_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    rw [Module.finrank_fin_fun] at hrk
    have hrg : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K U := by
      simpa using Submodule.finrank_le (LinearMap.range ev)
    have := Submodule.finrank_mono hker; omega
  have hKU : Module.finrank K U = Module.finrank (GaloisField p (2 * f)) U := rfl
  have hKUp : Module.finrank K Up = Module.finrank (GaloisField p (2 * f)) Up := rfl
  have hKsup : Module.finrank K ↥(U ⊔ Up) = Module.finrank (GaloisField p (2 * f)) ↥(U ⊔ Up) := rfl
  have hKinf : Module.finrank K ↥(U ⊓ Up) = Module.finrank (GaloisField p (2 * f)) ↥(U ⊓ Up) := rfl
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq U Up
  rw [hKU, hKUp, hKsup, hKinf, hdisj.eq_bot, finrank_bot, add_zero] at hsup_dim
  have hle_d : Module.finrank (GaloisField p (2 * f)) ↥(U ⊔ Up) ≤ d := by
    have h := Submodule.finrank_le (U ⊔ Up)
    rwa [Module.finrank_fin_fun] at h
  have hle_U : Module.finrank (GaloisField p (2 * f)) ↥U ≤ d := by
    have h := Submodule.finrank_le U
    rwa [Module.finrank_fin_fun] at h
  have hdimUp : Module.finrank K Up = d - Module.finrank K U := by
    rw [hKUp, hKU]
    omega
  have hsup : U ⊔ Up = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    omega
  have hndUp : ∀ x : Up, (∀ y : Up, B x.1 y.1 = 0) → x = 0 := fun x hx => Subtype.ext <| hB.2.2.2 x.1 fun z => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (show z ∈ U ⊔ Up by rw [hsup]; trivial)
    rw [hB.1, (hSym a x.1).1 (x.2 a ha), hx ⟨b, hb⟩, add_zero]
  exact ⟨⟨hdisj, codisjoint_iff.2 hsup⟩, hdimUp,
    ⟨fun a b c => hB.1 a.1 b.1 c.1, fun c a b => hB.2.1 c a.1 b.1, fun a b => hB.2.2.1 a.1 b.1, hndUp⟩⟩

lemma nk_su_inc_iff (hPrimLit : PrimitiveLiterature)
    {p f d k : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd24 : 24 ≤ d)
    (hk1 : 1 ≤ k) (h4k10 : 4 * k + 10 ≤ d)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    {B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f)}
    (hB : IsHermitianForm σ B) [Nontrivial (Fin d → GaloisField p (2 * f))]
    {H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))))}
    (hPSU : PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ H)
    (hH_le : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    {Ω_sub : Set (SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) k)}
    (hΩ_sub : Ω_sub ⊆ NondegHerm B k)
    {h2 : 2 ≤ Module.finrank (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))}
    (htransΩ : ∀ W₁ W₂ : {W : SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) k // W ∈ Ω_sub},
      ∃ π : H, subspaceActHom (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) h2 k
        ⟨π.1, (hH_le.trans (PGammaU_le_PGammaL B)) π.2⟩ W₁.1 = W₂.1)
    (W₀ : {W : SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) k // W ∈ Ω_sub})
    (s : Fin d → GaloisField p (2 * f)) (hs0 : s ≠ 0) (hss : B s s = 0)
    (hW0_s : ∀ u ∈ W₀.1.1, B u s = 0)
    (s₀ : {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // P ∈ SingPtsU B})
    (hs₀_eq : s₀.1 = Projectivization.mk (GaloisField p (2 * f)) s hs0) :
    let K := GaloisField p (2 * f)
    let V := Fin d → K
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaU_le_PGammaL B)))
    ∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
      (∀ u ∈ W.1.1, B s₀.1.rep u = 0) ↔ ∃ π : H, π.1 s₀.1 = s₀.1 ∧ actH π W₀.1 = W.1 := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  let actH : H →* Perm (SubspaceK K V k) :=
    (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaU_le_PGammaL B)))
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    rw [hB.2.2.1 y x]; exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rwa [map_zero])⟩
  have hs_W0 : ∀ u ∈ W₀.1.1, B s u = 0 := fun u hu => (hSym u s).1 (hW0_s u hu)
  let W0p : Submodule K V :=
    { carrier := {v | ∀ u ∈ W₀.1.1, B u v = 0}
      add_mem' := fun ha hb u hu => by change B u (_ + _) = 0; rw [hB.1, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => hermitian_zero_right hB u
      smul_mem' := fun r _ ha u hu => by change B u (r • _) = 0; rw [hB.2.1, ha u hu, mul_zero] }
  obtain ⟨hcomplW0, hdimW0p, hBW0p⟩ := nk_su_perp_compl hB W₀.1.1 (hΩ_sub W₀.2)
  let sW : W0p := ⟨s, hW0_s⟩
  have hsW0 : sW ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
  have hs₀_rep : ∃ c : Kˣ, s₀.1.rep = (c : K) • s := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 ((Projectivization.mk_rep s₀.1).trans hs₀_eq)
    exact ⟨c, hc.symm⟩
  let mkH (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ SUV K V B) : H :=
    ⟨projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩,
      hPSU ⟨g.toEquiv, hg, fun v hv =>
        ⟨GammaL_apply_ne_zero ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ hv,
         projPerm_mk ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ v hv _⟩⟩⟩
  dsimp only
  intro W
  obtain ⟨cs, hcs⟩ := hs₀_rep
  constructor
  · intro hW_orth
    -- Move `W ↦ W₀` via `htransΩ`, then move `π₁(s₀) ∈ Sing(W₀^⊥)` to `s₀` inside `PSU(W₀^⊥)`!
    obtain ⟨π₁, hπ₁W⟩ := htransΩ W W₀
    obtain ⟨g1, ⟨hg1GL, τ1, c1, hc1, hsmul1, hg1B⟩, hproj1⟩ := hH_le π₁.2
    have ⟨_, hadd1, _⟩ := hg1GL
    have hπ₁_eq : π₁.1 = projHom K V ⟨g1, hg1GL⟩ := Equiv.ext fun P => by
      induction P using Projectivization.ind with
      | h v hv => obtain ⟨hne', hmk⟩ := hproj1 v hv; rw [hmk]; exact (projPerm_mk ⟨g1, hg1GL⟩ v hv hne').symm
    have hmap1 : gammaMapSubspace ⟨g1, hg1GL⟩ W.1.1 = W₀.1.1 := by
      have := congrArg Subtype.val hπ₁W
      change (subspaceActHom K V h2 k ⟨π₁.1, _⟩ W.1).1 = W₀.1.1 at this
      rwa [subspaceActHom_apply_of_eq h2 k hπ₁_eq W.1] at this
    have hgs1_ne : g1 s ≠ 0 := GammaL_apply_ne_zero ⟨g1, hg1GL⟩ hs0
    have hgs1_sing : B (g1 s) (g1 s) = 0 := by rw [hg1B s s, hss, map_zero, mul_zero]
    have hgs1_W0p : g1 s ∈ W0p := fun u hu => by
      have huW : g1⁻¹ u ∈ W.1.1 := by rwa [← hmap1, mem_gammaMapSubspace] at hu
      have h0 : B s (g1⁻¹ u) = 0 := by
        have := hW_orth (g1⁻¹ u) huW; rw [hcs, hermitian_smul_left hB] at this
        exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero_iff σ σ.injective).2 cs.ne_zero)
      have h1 := hg1B (g1⁻¹ u) s
      rw [perm_apply_inv_self g1, (hSym s (g1⁻¹ u)).1 h0, map_zero, mul_zero] at h1; exact h1
    -- Coordinate equivalence on `W0p` (`dim W0p = d - k ≥ 16 ≥ 4`), apply `hPrimLit.classicalPolarTrans.1`!
    let eWp : W0p ≃ₗ[K] (Fin (d - k) → K) :=
      (Module.finBasis K W0p).equivFun.trans (LinearEquiv.funCongrLeft K K (finCongr (by rw [hdimW0p, W₀.1.2])))
    let B_Wp : (Fin (d - k) → K) → (Fin (d - k) → K) → K := fun x y => B (eWp.symm x).1 (eWp.symm y).1
    have hB_Wp : IsHermitianForm σ B_Wp :=
      ⟨fun a b c => by dsimp [B_Wp]; rw [map_add]; exact hB.1 _ _ _,
       fun c a b => by dsimp [B_Wp]; rw [map_smul]; exact hB.2.1 _ _ _,
       fun a b => hB.2.2.1 _ _,
       fun x hx => eWp.symm.injective (Subtype.ext (by simpa using hBW0p.2.2.2 (eWp.symm x) fun y => by simpa [B_Wp] using hx (eWp y)))⟩
    obtain ⟨g2raw, hg2SU, hg2eq⟩ := (hPrimLit.classicalPolarTrans.1 p f (d - k) σ B_Wp hf (by omega) hσ hne hB_Wp).1
      (eWp ⟨g1 s, hgs1_W0p⟩) (eWp sW)
      (fun h0 => hgs1_ne (congrArg Subtype.val (eWp.injective (h0.trans (map_zero eWp).symm))))
      (fun h0 => hsW0 (eWp.injective (h0.trans (map_zero eWp).symm)))
      (by simpa [B_Wp] using hgs1_sing) (by simpa [B_Wp] using hss)
    obtain ⟨⟨L2, rfl, hL2B⟩, ⟨L2', hdet2, hL2eq⟩⟩ := hg2SU
    have hL2_eq' : L2 = L2' := LinearEquiv.ext fun x => (Equiv.congr_fun hL2eq x).symm
    let m2 : W0p ≃ₗ[K] W0p := eWp.trans (L2.trans eWp.symm)
    let eW0p : (W₀.1.1 × W0p) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl W₀.1.1 W0p hcomplW0
    let g2 : V ≃ₗ[K] V := eW0p.symm.trans ((LinearEquiv.prodCongr (LinearEquiv.refl K W₀.1.1) m2).trans eW0p)
    have hg2_formula : ∀ (u : W₀.1.1) (w : W0p), g2 (u.1 + w.1) = u.1 + (m2 w).1 := by
      intro u w
      have h1 : eW0p (u, w) = u.1 + w.1 := Submodule.coe_prodEquivOfIsCompl' W₀.1.1 W0p hcomplW0 (u, w)
      rw [← h1]
      simp only [g2, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
        Prod.map_apply, LinearEquiv.refl_apply]
      exact Submodule.coe_prodEquivOfIsCompl' W₀.1.1 W0p hcomplW0 (u, m2 w)
    have hm2B : ∀ a b : W0p, B (m2 a).1 (m2 b).1 = B a.1 b.1 := fun a b => by
      simpa [m2, B_Wp] using hL2B (eWp a) (eWp b)
    have hg2B : ∀ x y : V, B (g2 x) (g2 y) = B x y := fun x y => by
      obtain ⟨⟨ux, wx⟩, hx⟩ := eW0p.surjective x
      obtain ⟨⟨uy, wy⟩, hy⟩ := eW0p.surjective y
      have hx' : x = ux.1 + wx.1 := by
        rw [← hx]; exact (Submodule.coe_prodEquivOfIsCompl' W₀.1.1 W0p hcomplW0 (ux, wx)).symm
      have hy' : y = uy.1 + wy.1 := by
        rw [← hy]; exact (Submodule.coe_prodEquivOfIsCompl' W₀.1.1 W0p hcomplW0 (uy, wy)).symm
      rw [hx', hy', hg2_formula, hg2_formula]
      simp only [hermitian_add_left hB, hB.1, (m2 wx).2 uy.1 uy.2, (m2 wy).2 ux.1 ux.2,
        wx.2 uy.1 uy.2, wy.2 ux.1 ux.2, (hSym _ _).1 ((m2 wx).2 uy.1 uy.2),
        (hSym _ _).1 (wx.2 uy.1 uy.2), hm2B wx wy, add_zero, zero_add]
    have hg2det : LinearMap.det (g2 : V →ₗ[K] V) = 1 := by
      have hconj : (g2 : V →ₗ[K] V) =
          (↑eW0p : (W₀.1.1 × W0p) →ₗ[K] V) ∘ₗ LinearMap.prodMap LinearMap.id (m2 : W0p →ₗ[K] W0p) ∘ₗ
            (↑eW0p.symm : V →ₗ[K] (W₀.1.1 × W0p)) := by
        apply LinearMap.ext
        intro z
        obtain ⟨⟨u, w⟩, hz⟩ := eW0p.surjective z
        have h1 : eW0p (u, w) = u.1 + w.1 := Submodule.coe_prodEquivOfIsCompl' W₀.1.1 W0p hcomplW0 (u, w)
        rw [← hz, h1]
        change g2 (u.1 + w.1) = (↑eW0p ∘ₗ LinearMap.prodMap LinearMap.id (m2 : W0p →ₗ[K] W0p) ∘ₗ (↑eW0p.symm : V →ₗ[K] (W₀.1.1 × W0p))) (u.1 + w.1)
        rw [hg2_formula]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          LinearMap.prodMap_apply, LinearMap.id_apply, Prod.map_apply, LinearEquiv.refl_apply]
        have hsymm : eW0p.symm (u.1 + w.1) = (u, w) := by
          rw [← h1]
          exact eW0p.symm_apply_apply (u, w)
        rw [hsymm]
        exact (Submodule.coe_prodEquivOfIsCompl' W₀.1.1 W0p hcomplW0 (u, m2 w)).symm
      have hm2det : LinearMap.det (m2 : W0p →ₗ[K] W0p) = 1 := by
        have h : LinearEquiv.det m2 = 1 := by
          show LinearEquiv.det ((eWp.symm.symm.trans L2).trans eWp.symm) = 1
          rw [LinearEquiv.det_conj, hL2_eq', MonoidHom.mem_ker.1 hdet2]
        rw [← LinearEquiv.coe_det, h]
        rfl
      rw [hconj, LinearMap.det_conj _ eW0p, LinearMap.det_prodMap, LinearMap.det_id, one_mul, hm2det]
    have hg2_SU : g2.toEquiv ∈ SUV K V B := by
      refine ⟨⟨g2, rfl, hg2B⟩, ⟨g2, ?_, ?_⟩⟩
      · exact Units.ext (by rw [LinearEquiv.coe_det, hg2det]; rfl)
      · unfold linearToPerm
        rfl
    let π₂ : H := mkH g2 hg2_SU
    have hg2_fix : ∀ u ∈ W₀.1.1, g2 u = u := fun u hu => by
      have h1 : u = (⟨u, hu⟩ : W₀.1.1).1 + (0 : W0p).1 := by simp
      rw [h1, hg2_formula]
      simp
    have hπ₂_W0 : actH π₂ W₀.1 = W₀.1 := Subtype.ext (by
      rw [show (actH π₂ W₀.1).1 = gammaMapSubspace _ W₀.1.1 from subspaceActHom_apply h2 k _ W₀.1]
      apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace])
      intro z hz
      rw [mem_gammaMapSubspace] at hz
      have hfix : g2 (g2.symm z) = g2.symm z := hg2_fix _ hz
      have hfix' : z = g2.symm z := by
        simpa using hfix
      have hz' : g2.symm z ∈ W₀.1.1 := by simpa using hz
      rwa [← hfix'] at hz')
    have hπ₂_s : π₂.1 (π₁.1 s₀.1) = s₀.1 := by
      obtain ⟨hne1, hmk1⟩ := hproj1 s hs0
      rw [hs₀_eq, hmk1]
      change projPerm ⟨g2.toEquiv, _⟩ _ = _
      rw [show projPerm ⟨g2.toEquiv, GLV_le_GammaL K V ⟨g2, rfl⟩⟩ (Projectivization.mk K (g1 s) hne1) =
          Projectivization.mk K (g2 (g1 s)) (g2.map_ne_zero_iff.2 hne1) from projPerm_mk _ _ hne1 _]
      have hg2_app : g2 (g1 s) = s := by
        have h1 : g1 s = (0 : W₀.1.1).1 + (⟨g1 s, hgs1_W0p⟩ : W0p).1 := by simp
        rw [h1, hg2_formula]
        have h2 : (m2 ⟨g1 s, hgs1_W0p⟩).1 = s := by
          have hL' : L2' (eWp ⟨g1 s, hgs1_W0p⟩) = eWp sW := by
            rw [← hL2_eq']
            simpa using hg2eq
          dsimp [m2]
          rw [hL2_eq', hL']
          exact congrArg Subtype.val (eWp.symm_apply_apply sW)
        simpa using h2
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [hg2_app]; simp⟩
    refine ⟨(π₂ * π₁)⁻¹, ?_, ?_⟩
    · change (π₂.1 * π₁.1)⁻¹ s₀.1 = s₀.1
      have h1 : (π₂.1 * π₁.1) s₀.1 = s₀.1 := hπ₂_s
      have := (congrArg (fun P => (π₂.1 * π₁.1)⁻¹ P) h1).symm; rwa [perm_inv_apply_self (π₂.1 * π₁.1)] at this
    · have hπ₁W' : actH π₁ W.1 = W₀.1 := hπ₁W
      have h1 : actH (π₂ * π₁) W.1 = W₀.1 := by
        have hm : actH (π₂ * π₁) = actH π₂ * actH π₁ := map_mul actH π₂ π₁
        rw [hm, Perm.mul_apply, hπ₁W', hπ₂_W0]
      have h2 : (actH (π₂ * π₁))⁻¹ W₀.1 = W.1 := by
        rw [← h1]
        exact Equiv.symm_apply_apply (actH (π₂ * π₁)) W.1
      rw [map_inv]
      exact h2
  · rintro ⟨π, hπs, hπW⟩ u hu
    obtain ⟨g, ⟨hgGL, τ, c, hc0, hsmul, hgB⟩, hproj⟩ := hH_le π.2
    have ⟨_, hadd, _⟩ := hgGL
    have hπ_eq : π.1 = projHom K V ⟨g, hgGL⟩ := Equiv.ext fun P => by
      induction P using Projectivization.ind with
      | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hne').symm
    have hmap : gammaMapSubspace ⟨g, hgGL⟩ W₀.1.1 = W.1.1 := by
      have := congrArg Subtype.val hπW
      change (subspaceActHom K V h2 k ⟨π.1, _⟩ W₀.1).1 = W.1.1 at this
      rwa [subspaceActHom_apply_of_eq h2 k hπ_eq W₀.1] at this
    obtain ⟨hne', hmk⟩ := hproj s hs0
    have hπs' : π.1 (Projectivization.mk K s hs0) = Projectivization.mk K s hs0 := by
      rw [← hs₀_eq]; exact hπs
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (hmk.symm.trans hπs')
    have hgs : g s = a.1 • s := by
      rw [← ha]
      exact Units.smul_def a s
    have hu0 : g⁻¹ u ∈ W₀.1.1 := by rwa [← hmap, mem_gammaMapSubspace] at hu
    have h0 := hgB s (g⁻¹ u)
    rw [hgs, hermitian_smul_left hB] at h0
    rw [perm_apply_inv_self g, hs_W0 _ hu0, map_zero, mul_zero] at h0
    have hsu : B s u = 0 := (mul_eq_zero.1 h0).resolve_left ((map_ne_zero_iff σ σ.injective).2 a.ne_zero)
    rw [hcs]
    change B ((cs : K) • s) u = 0
    rw [hermitian_smul_left hB, hsu, mul_zero]

lemma nk_su_block_sep {p f d k : ℕ} [Fact p.Prime] (hf : 1 ≤ f) (hd24 : 24 ≤ d)
    (hk1 : 1 ≤ k) (h4k10 : 4 * k + 10 ≤ d)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)}
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    {B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f)}
    (hB : IsHermitianForm σ B)
    {Ω_sub : Set (SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) k)}
    (hΩ_sub : Ω_sub ⊆ NondegHerm B k) :
    let K := GaloisField p (2 * f)
    let V := Fin d → K
    ∀ U₁ U₂ : {W : SubspaceK K V k // W ∈ Ω_sub},
      (∀ P : {P : ℙ K V // P ∈ SingPtsU B},
        (∀ u ∈ U₁.1.1, B P.1.rep u = 0) ↔ (∀ u ∈ U₂.1.1, B P.1.rep u = 0)) → U₁ = U₂ := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    rw [hB.2.2.1 y x]; exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rwa [map_zero])⟩
  have hperp_compl := nk_su_perp_compl hB
  dsimp only
  intro U₁ U₂ hEq
  let U2p : Submodule K V :=
    { carrier := {v | ∀ u ∈ U₂.1.1, B u v = 0}
      add_mem' := fun ha hb u hu => by change B u (_ + _) = 0; rw [hB.1, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => hermitian_zero_right hB u
      smul_mem' := fun r _ ha u hu => by change B u (r • _) = 0; rw [hB.2.1, ha u hu, mul_zero] }
  obtain ⟨hcomplU2, hdimU2p, hBU2p⟩ := hperp_compl U₂.1.1 (hΩ_sub U₂.2)
  have hU2p_le_U1p : ∀ v : U2p, ∀ u ∈ U₁.1.1, B v.1 u = 0 := fun v => by
    have hv : v ∈ Submodule.span K {z : U2p | B z.1 z.1 = 0} := by
      rw [span_sing_eq_top_herm hf hσ hne hBU2p (by rw [hdimU2p, U₂.1.2]; omega)]; trivial
    refine Submodule.span_induction (p := fun z _ => ∀ u ∈ U₁.1.1, B z.1 u = 0) ?_
      (fun u _ => hermitian_zero_left hB u)
      (fun _ _ _ _ ha hb u hu => by rw [Submodule.coe_add, hermitian_add_left hB, ha u hu, hb u hu, add_zero])
      (fun c _ _ ha u hu => by rw [Submodule.coe_smul, hermitian_smul_left hB, ha u hu, mul_zero]) hv
    intro z hz u hu
    by_cases hz0 : z.1 = 0
    · rw [hz0]; exact hermitian_zero_left hB u
    · let P : ℙ K V := Projectivization.mk K z.1 hz0
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
      have hPsing : P ∈ SingPtsU B := by
        change B P.rep P.rep = 0; rw [← hc, Units.smul_def, hermitian_smul_left hB, hB.2.1, hz, mul_zero, mul_zero]
      have hP2 : ∀ w ∈ U₂.1.1, B P.rep w = 0 := fun w hw => by
        rw [← hc, Units.smul_def, hermitian_smul_left hB, (hSym w z.1).1 (z.2 w hw), mul_zero]
      have hP1 := (hEq ⟨P, hPsing⟩).2 hP2 u hu
      rw [← hc, Units.smul_def, hermitian_smul_left hB] at hP1
      exact (mul_eq_zero.1 hP1).resolve_left ((map_ne_zero_iff σ σ.injective).2 c.ne_zero)
  apply Subtype.ext; apply Subtype.ext
  apply Submodule.eq_of_le_of_finrank_eq _ (by rw [U₁.1.2, U₂.1.2])
  intro x hx1
  obtain ⟨u2, hu2, w, hwP, hx_eq⟩ := Submodule.mem_sup.1 (show x ∈ U₂.1.1 ⊔ U2p by rw [hcomplU2.codisjoint.eq_top]; trivial)
  have hw0 : w = 0 := hB.2.2.2 w fun z => by
    obtain ⟨a, ha2, b, hbP, rfl⟩ := Submodule.mem_sup.1 (show z ∈ U₂.1.1 ⊔ U2p by rw [hcomplU2.codisjoint.eq_top]; trivial)
    rw [hB.1, (hSym a w).1 (hwP a ha2), zero_add]
    have hbw : B b w = 0 := by
      have hw_sub : w = x - u2 := by rw [← hx_eq]; abel
      rw [hw_sub, hermitian_sub_right hB, hU2p_le_U1p ⟨b, hbP⟩ x hx1, (hSym u2 b).1 (hbP u2 hu2), sub_self]
    exact (hSym b w).1 hbw
  rw [← hx_eq, hw0, add_zero]; exact hu2

end G4NKGenSUAux

end GaloisGroups.E2E.Primitive
