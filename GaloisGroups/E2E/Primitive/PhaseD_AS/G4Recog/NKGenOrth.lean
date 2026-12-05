import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NKGenOrthAux

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4NKGenOrth

/-- Projective image of a linear isometry in coordinates. -/
theorem projPerm_mk_general {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : V ≃ₗ[K] V) (hgGL : g.toEquiv ∈ GammaL K V) (v : V) (hv : v ≠ 0) :
    projPerm (K := K) (V := V) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
      Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv) :=
  projPerm_mk ⟨g.toEquiv, hgGL⟩ v hv (g.map_ne_zero_iff.2 hv)

/-- Complete partner-pair, incidence, and `≤ 7` Levi-generator theorem for `PΩ ≤ H ≤ PΓO` acting
on a non-degenerate `k`-subspace orbit `Ω_sub ⊆ NondegQuad Q k` (`24 ≤ d`, `1 ≤ k`, `4 * k + 10 ≤ d`). -/
theorem nk_partner_and_gens_orth (hPrimLit : PrimitiveLiterature)
    {p e d k : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd24 : 24 ≤ d)
    (hk1 : 1 ≤ k) (h4k10 : 4 * k + 10 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hPOm : POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H)
    (hH_le : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    (Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k))
    (hΩ_sub : Ω_sub ⊆ NondegQuad Q k)
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    [Nontrivial (Fin d → GaloisField p e)]
    (hinv : ∀ π ∈ (H.subgroupOf (PGammaL (GaloisField p e) (Fin d → GaloisField p e))).map
      (subspaceActHom (GaloisField p e) (Fin d → GaloisField p e) h2 k),
      ∀ W, W ∈ Ω_sub ↔ π W ∈ Ω_sub)
    (htransΩ : ∀ W₁ W₂ : {W : SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k // W ∈ Ω_sub},
      ∃ π : H, subspaceActHom (GaloisField p e) (Fin d → GaloisField p e) h2 k
        ⟨π.1, (hH_le.trans (PGammaO_le_PGammaL Q)) π.2⟩ W₁.1 = W₂.1)
    (W₀ : {W : SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k // W ∈ Ω_sub}) :
    let K := GaloisField p e
    let V := Fin d → K
    haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    let actH : H →* Perm (SubspaceK K V k) :=
      (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaO_le_PGammaL Q)))
    ∃ (s₀ : {P : ℙ K V // P ∈ SingPtsO Q}) (W₁ : {W : SubspaceK K V k // W ∈ Ω_sub}),
      W₁ ≠ W₀ ∧
      (∀ π : H, actH π W₀.1 = W₀.1 → actH π W₁.1 = W₁.1 → π.1 s₀.1 = s₀.1) ∧
      GenOverLE
        ({ carrier := {π : H | actH π W₀.1 = W₀.1 ∧ actH π W₁.1 = W₁.1}
           one_mem' := by simp
           mul_mem' := fun {a b} ha hb => by simp [map_mul, ha.1, hb.1, ha.2, hb.2]
           inv_mem' := fun {a} ha => by
             refine ⟨?_, ?_⟩
             · have := congrArg (fun W => (actH a)⁻¹ W) ha.1; simpa [map_inv] using this.symm
             · have := congrArg (fun W => (actH a)⁻¹ W) ha.2; simpa [map_inv] using this.symm } : Subgroup H)
        ({ carrier := {π : H | π.1 s₀.1 = s₀.1}
           one_mem' := rfl
           mul_mem' := fun {a b} ha hb => by change a.1 (b.1 s₀.1) = s₀.1; rw [hb, ha]
           inv_mem' := fun {a} ha => by
             change a.1⁻¹ s₀.1 = s₀.1
             have h := congrArg (fun P => a.1⁻¹ P) ha
             rw [perm_inv_apply_self a.1] at h
             exact h.symm } : Subgroup H)
        7 ∧
      (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ u ∈ W.1.1, QuadraticMap.polarBilin Q s₀.1.rep u = 0) ↔ ∃ π : H, π.1 s₀.1 = s₀.1 ∧ actH π W₀.1 = W.1) ∧
      (∀ P₁ P₂ : {P : ℙ K V // P ∈ SingPtsO Q},
        (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
          (∀ u ∈ W.1.1, QuadraticMap.polarBilin Q P₁.1.rep u = 0) ↔
            (∀ u ∈ W.1.1, QuadraticMap.polarBilin Q P₂.1.rep u = 0)) → P₁ = P₂) ∧
      (∀ U₁ U₂ : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ P : {P : ℙ K V // P ∈ SingPtsO Q},
          (∀ u ∈ U₁.1.1, QuadraticMap.polarBilin Q P.1.rep u = 0) ↔
            (∀ u ∈ U₂.1.1, QuadraticMap.polarBilin Q P.1.rep u = 0)) → U₁ = U₂) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let actH : H →* Perm (SubspaceK K V k) :=
    (subspaceActHom K V h2 k).comp (Subgroup.inclusion (hH_le.trans (PGammaO_le_PGammaL Q)))
  let B := QuadraticMap.polarBilin Q
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hBcomm : ∀ x y : V, B x y = B y x := fun x y => by
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  have hW0_nd : ∀ u ∈ W₀.1.1, (∀ v ∈ W₀.1.1, B u v = 0) → Q u = 0 → u = 0 := hΩ_sub W₀.2
  -- Helper: embed any `g ∈ OmegaV K V Q` into `H` via `POmega ≤ H`.
  let mkH (g : V ≃ₗ[K] V) (hg : g.toEquiv ∈ OmegaV K V Q) : H :=
    ⟨projHom K V ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩,
      hPOm ⟨g.toEquiv, hg, fun v hv =>
        ⟨GammaL_apply_ne_zero ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ hv,
         projPerm_mk ⟨g.toEquiv, GLV_le_GammaL K V ⟨g, rfl⟩⟩ v hv _⟩⟩⟩
  -- Step 1: Hyperbolic pair `(s, s')` in `C ≤ W₀^⊥` (`B_Q`-nondegenerate, `dim C ≥ d - 2*k ≥ 16 ≥ 3`),
  -- `H₂ = K∙s ⊔ K∙s'`, `V₀ = H₂^⊥` (`W₀ ≤ V₀`, `dim V₀ = d - 2 ≥ 22`).
  obtain ⟨Cw, hW0C, -, hCw_dim, hndCw⟩ := exists_nondeg_compl_bilin B hQ hSym W₀.1.1
  have hCw_nd : (QuadraticMap.polarBilin (Q.comp Cw.subtype)).Nondegenerate :=
    ⟨fun x hx => Subtype.ext (hndCw x.1 x.2 fun c hc => hx ⟨c, hc⟩),
     fun x hx => Subtype.ext (hndCw x.1 x.2 fun c hc => (hSym _ _).1 (hx ⟨c, hc⟩))⟩
  have hCw_3 : 3 ≤ Module.finrank K Cw := by
    have hdim : Module.finrank (GaloisField p e) (Fin d → GaloisField p e) -
        2 * Module.finrank (GaloisField p e) W₀.1.1 ≤ Module.finrank (GaloisField p e) Cw := hCw_dim
    rw [Module.finrank_fin_fun] at hdim
    have hk : Module.finrank (GaloisField p e) W₀.1.1 = k := W₀.1.2
    show 3 ≤ Module.finrank (GaloisField p e) Cw
    omega
  obtain ⟨sC, s'C, hsC0, hQsC, hQs'C, hBss'C⟩ := exists_hyp_pair_orth (Q.comp Cw.subtype) hCw_nd hCw_3
  let s : V := sC.1
  let s' : V := s'C.1
  have hQs : Q s = 0 := hQsC
  have hQs' : Q s' = 0 := hQs'C
  have hBss' : B s s' = 1 := hBss'C
  have hs0 : s ≠ 0 := fun h0 => hsC0 (Subtype.ext h0)
  have hBss : B s s = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQs, smul_zero]
  have hBs's' : B s' s' = 0 := by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hQs', smul_zero]
  have hBs's : B s' s = 1 := (hBcomm s' s).trans hBss'
  have hs'0 : s' ≠ 0 := fun h0 => one_ne_zero (by rw [← hBss', h0, map_zero])
  have hW0_s : ∀ u ∈ W₀.1.1, B u s = 0 := fun u hu => hW0C u hu s sC.2
  have hW0_s' : ∀ u ∈ W₀.1.1, B u s' = 0 := fun u hu => hW0C u hu s' s'C.2
  have hs_W0 : ∀ u ∈ W₀.1.1, B s u = 0 := fun u hu => (hSym u s).1 (hW0_s u hu)
  let s₀P : ℙ K V := Projectivization.mk K s hs0
  have hs₀_sing : s₀P ∈ SingPtsO Q := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep s₀P)
    change Q s₀P.rep = 0; rw [← hc, Units.smul_def, QuadraticMap.map_smul, hQs, smul_zero]
  let s₀ : {P : ℙ K V // P ∈ SingPtsO Q} := ⟨s₀P, hs₀_sing⟩
  have hs₀_rep : ∃ c : Kˣ, s₀.1.rep = (c : K) • s := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep s₀P)
    exact ⟨c, hc.symm⟩
  let H₂ : Submodule K V := K ∙ s ⊔ K ∙ s'
  let V₀ : Submodule K V :=
    { carrier := {v | B s v = 0 ∧ B s' v = 0}
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨map_zero _, map_zero _⟩
      smul_mem' := fun r _ ha => ⟨by simp [ha.1], by simp [ha.2]⟩ }
  have hW0_le_V₀ : W₀.1.1 ≤ V₀ := fun u hu => ⟨hs_W0 u hu, (hSym u s').1 (hW0_s' u hu)⟩
  have hcompl_HV : IsCompl H₂ V₀ := ⟨by
    rw [Submodule.disjoint_def]; intro z hz1 hz2
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hz1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy1
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy2
    have h1 : b = 0 := by have := hz2.1; simp [hBss, hBss'] at this; exact this
    have h2' : a = 0 := by have := hz2.2; simp [hBs's, hBs's'] at this; exact this
    simp [h1, h2'], codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x =>
      Submodule.mem_sup.2 ⟨B s' x • s + B s x • s',
        Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.2 ⟨B s' x, rfl⟩))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨B s x, rfl⟩)),
        x - B s' x • s - B s x • s',
        ⟨by simp [hBss, hBss'], by simp [hBs's, hBs's']⟩, by abel⟩)⟩
  let eHV : (H₂ × V₀) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl H₂ V₀ hcompl_HV
  have hsH : s ∈ H₂ := Submodule.mem_sup_left (Submodule.mem_span_singleton_self s)
  have hs'H : s' ∈ H₂ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self s')
  let eH₂ : (K × K) ≃ₗ[K] H₂ :=
    { toFun := fun p => ⟨p.1 • s + p.2 • s', Submodule.add_mem _ (H₂.smul_mem _ hsH) (H₂.smul_mem _ hs'H)⟩
      invFun := fun z => (B s' z.1, B s z.1)
      map_add' := fun p q => Subtype.ext (by
        change (p.1 + q.1) • s + (p.2 + q.2) • s' =
          (p.1 • s + p.2 • s') + (q.1 • s + q.2 • s')
        rw [add_smul, add_smul]
        abel)
      map_smul' := fun c p => Subtype.ext (by
        change (c * p.1) • s + (c * p.2) • s' = c • (p.1 • s + p.2 • s')
        rw [smul_add, smul_smul, smul_smul])
      left_inv := fun p => by
        obtain ⟨a, b⟩ := p
        apply Prod.ext
        · change B s' (a • s + b • s') = a
          rw [map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
            hBs's, hBs's']
          simp
        · change B s (a • s + b • s') = b
          rw [map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
            hBss, hBss']
          simp
      right_inv := fun z => Subtype.ext (by
        obtain ⟨y1, hy1, y2, hy2, hz⟩ := Submodule.mem_sup.1 z.2
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy1
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy2
        change (B s' z.1) • s + (B s z.1) • s' = z.1
        rw [← hz]
        rw [map_add, map_add, LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
          LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
          hBs's, hBs's', hBss, hBss']
        simp) }
  have hdimH₂ : Module.finrank K H₂ = 2 := by
    rw [← LinearEquiv.finrank_eq eH₂]; simp [Module.finrank_prod]
  have hdimV₀ : Module.finrank K V₀ = d - 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq H₂ V₀
    rw [hcompl_HV.disjoint.eq_bot, hcompl_HV.codisjoint.eq_top, finrank_bot, finrank_top,
      Module.finrank_fin_fun, hdimH₂, add_zero] at h1
    omega
  have hV₀3 : 3 ≤ Module.finrank K V₀ := by rw [hdimV₀]; omega
  have hV₀5 : 5 ≤ Module.finrank K V₀ := by rw [hdimV₀]; omega
  have hQ₀dim : 3 ≤ Module.finrank K (Fin (Module.finrank K V₀) → K) := by
    rw [Module.finrank_fin_fun]; exact hV₀3
  have horth_HV : ∀ u ∈ H₂, ∀ v ∈ V₀, B u v = 0 := fun u hu v hv => by
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy1
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy2
    simp [hv.1, hv.2]
  have hQV₀_nd : (QuadraticMap.polarBilin (Q.comp V₀.subtype)).Nondegenerate := by
    have hnd : ∀ v : V₀, (∀ w : V₀, B v.1 w.1 = 0) → v = 0 := fun v hv => Subtype.ext <| hQ.1 v.1 fun z => by
      obtain ⟨h, hh, w, hw, rfl⟩ := Submodule.mem_sup.1 (show z ∈ H₂ ⊔ V₀ by rw [hcompl_HV.codisjoint.eq_top]; trivial)
      rw [map_add, (hSym h v.1).1 (horth_HV h hh v.1 v.2), hv ⟨w, hw⟩, add_zero]
    exact ⟨fun x hx => hnd x fun y => hx y, fun x hx => hnd x fun y => (hSym _ _).1 (hx y)⟩
  let eV₀ : V₀ ≃ₗ[K] (Fin (Module.finrank K V₀) → K) := (Module.finBasis K V₀).equivFun
  let Q₀ : QuadraticForm K (Fin (Module.finrank K V₀) → K) := Q.comp (V₀.subtype.comp eV₀.symm.toLinearMap)
  have hQ₀_nd : (QuadraticMap.polarBilin Q₀).Nondegenerate :=
    ⟨fun x hx => eV₀.symm.injective (by
      have h0 := hQV₀_nd.1 (eV₀.symm x) fun y => by
        have h1 := hx (eV₀ y)
        simpa [Q₀, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using h1
      simpa using h0),
     fun x hx => eV₀.symm.injective (by
      have h0 := hQV₀_nd.2 (eV₀.symm x) fun y => by
        have h1 := hx (eV₀ y)
        simpa [Q₀, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using h1
      simpa using h0)⟩
  have htransV₀ := (hPrimLit.classicalPolarTrans.2 p e (Module.finrank K V₀) Q₀ he (by omega) hQ₀_nd).1
  have hsimpleV₀ : IsSimpleGroup (POmega K (Fin (Module.finrank K V₀) → K) Q₀) :=
    (hPrimLit.classicalPolarTrans.2 p e (Module.finrank K V₀) Q₀ he (by omega) hQ₀_nd).2.2.1
  -- Step 2: Uniform partner `W₁ = orthEichler Q s e₀ (W₀)` for ANY `u0 ∈ W₀ \ {0}` and `e0 ∈ V₀` with `B u0 e0 = 1`!
  have hW0_pos : 0 < Module.finrank K W₀.1.1 := by rw [W₀.1.2]; omega
  let bW0 := Module.finBasis K W₀.1.1
  let u0 : V := (bW0 ⟨0, hW0_pos⟩).1
  have hu0_ne : u0 ≠ 0 := fun h0 => bW0.ne_zero ⟨0, hW0_pos⟩ (Subtype.ext h0)
  obtain ⟨e0raw, hBe0raw⟩ : ∃ e : V₀, B u0 e.1 ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu0_ne (congrArg Subtype.val (hQV₀_nd.1 ⟨u0, hW0_le_V₀ (bW0 ⟨0, hW0_pos⟩).2⟩ hall))
  let e0 : V₀ := (B u0 e0raw.1)⁻¹ • e0raw
  have hBe0u0 : B u0 e0.1 = 1 := by change B u0 ((B u0 e0raw.1)⁻¹ • e0raw.1) = 1; simp [inv_mul_cancel₀ hBe0raw]
  let E_e0 : V ≃ₗ[K] V := orthEichler Q s e0.1 hQs e0.2.1
  have hE_e0_Om : E_e0.toEquiv ∈ OmegaV K V Q := orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s e0.1 hQs e0.2.1
  have hE_e0_GL : E_e0.toEquiv ∈ GammaL K V := GLV_le_GammaL K V ⟨E_e0, rfl⟩
  let W₁ : {W : SubspaceK K V k // W ∈ Ω_sub} :=
    ⟨actH (mkH E_e0 hE_e0_Om) W₀.1,
      (hinv (actH (mkH E_e0 hE_e0_Om))
        (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 (mkH E_e0 hE_e0_Om).2)) W₀.1).1 W₀.2⟩
  have hW₁_eq : W₁.1.1 = gammaMapSubspace ⟨E_e0.toEquiv, hE_e0_GL⟩ W₀.1.1 :=
    subspaceActHom_apply h2 k ⟨E_e0.toEquiv, hE_e0_GL⟩ W₀.1
  have hsup_eq : W₀.1.1 ⊔ W₁.1.1 = W₀.1.1 ⊔ (K ∙ s) := by
    apply le_antisymm
    · refine sup_le le_sup_left fun y hy => ?_
      rw [hW₁_eq, mem_gammaMapSubspace] at hy
      have h1 : y = E_e0 (E_e0.symm y) := (E_e0.apply_symm_apply y).symm
      rw [h1]
      have hperp : E_e0 (E_e0.symm y) = E_e0.symm y + B (E_e0.symm y) e0.1 • s :=
        orthEichler_apply_perp Q s e0.1 hQs e0.2.1 (hW0_s _ hy)
      rw [hperp]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hy)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨B (E_e0.symm y) e0.1, rfl⟩))
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      have h1 : E_e0 u0 = u0 + s := by
        rw [orthEichler_apply_perp Q s e0.1 hQs e0.2.1 (hW0_s u0 (bW0 ⟨0, hW0_pos⟩).2), hBe0u0, one_smul]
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
    exact hs0 (hW0_nd s hs_in (fun v hv => hs_W0 v hv) hQs)
  -- Singular radical of `W₀ ⊔ W₁ = W₀ ⊔ K∙s` is `K∙s` (uniformly in BOTH char 2 and odd char)!
  have hrad_eq : ∀ z : V, (z ∈ W₀.1.1 ⊔ W₁.1.1 ∧ Q z = 0 ∧ ∀ w ∈ W₀.1.1 ⊔ W₁.1.1, B z w = 0) ↔ z ∈ K ∙ s := by
    intro z; rw [hsup_eq]; constructor
    · rintro ⟨hz, hQz, horth⟩
      obtain ⟨u, huW, y, hyS, rfl⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hyS
      have hQu : Q u = 0 := by
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQs, smul_zero, add_zero,
          ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, hW0_s u huW, mul_zero, add_zero] at hQz
        exact hQz
      have hu0 : u = 0 := hW0_nd u huW (fun v hv => by
        have h1 := horth v (Submodule.mem_sup_left hv)
        simp [hs_W0 v hv] at h1; exact h1) hQu
      rw [hu0, zero_add]; exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
    · intro hz; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      refine ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨c, rfl⟩),
        by rw [QuadraticMap.map_smul, hQs, smul_zero], fun w hw => ?_⟩
      obtain ⟨u, huW, y, hyS, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hyS
      simp [hs_W0 u huW, hBss]
  -- Hence `Stab_H(W₀, W₁) ≤ Stab_H(s₀)`!
  have hstab_s0 : ∀ π : H, actH π W₀.1 = W₀.1 → actH π W₁.1 = W₁.1 → π.1 s₀.1 = s₀.1 := by
    intro π h0 h1
    obtain ⟨g, ⟨hgGL, τ, c, hc0, hsmul, hgQ⟩, hproj⟩ := hH_le π.2
    have hadd : ∀ x y : V, g (x + y) = g x + g y := by
      obtain ⟨_, hadd, _⟩ := hgGL
      exact hadd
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
    have hgB : ∀ x y : V, B (g x) (g y) = c * τ (B x y) := fun x y => by
      simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← hadd, hgQ, map_sub, map_add]; ring
    have hgs_rad : g s ∈ W₀.1.1 ⊔ W₁.1.1 ∧ Q (g s) = 0 ∧ ∀ w ∈ W₀.1.1 ⊔ W₁.1.1, B (g s) w = 0 := by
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
      refine ⟨(hg_sup s (hsup_eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self s))).1,
        by rw [hgQ s, hQs, map_zero, mul_zero], fun w hw => ?_⟩
      have h0' : B s (g⁻¹ w) = 0 := ((hrad_eq s).2 (Submodule.mem_span_singleton_self s)).2.2 (g⁻¹ w) (hg_sup w hw).2
      have := hgB s (g⁻¹ w); rw [perm_apply_inv_self g, h0', map_zero, mul_zero] at this; exact this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hrad_eq (g s)).1 hgs_rad)
    obtain ⟨hne', hmk⟩ := hproj s hs0
    have ha0 : a ≠ 0 := fun h0 => hne' (by rw [← ha, h0, zero_smul])
    exact hmk.trans ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 a ha0, ha⟩)
  -- Step 3: Generator tower `GenOverLE A_sub B_sub 7`!
  let A_sub : Subgroup H :=
    { carrier := {π : H | actH π W₀.1 = W₀.1 ∧ actH π W₁.1 = W₁.1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by simp [map_mul, ha.1, hb.1, ha.2, hb.2]
      inv_mem' := fun {a} ha => by
        refine ⟨?_, ?_⟩
        · have := congrArg (fun W => (actH a)⁻¹ W) ha.1; simpa [map_inv] using this.symm
        · have := congrArg (fun W => (actH a)⁻¹ W) ha.2; simpa [map_inv] using this.symm }
  let B_sub : Subgroup H :=
    { carrier := {π : H | π.1 s₀.1 = s₀.1}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by change a.1 (b.1 s₀.1) = s₀.1; rw [hb, ha]
      inv_mem' := fun {a} ha => by
        change a.1⁻¹ s₀.1 = s₀.1
        have h := congrArg (fun P => a.1⁻¹ P) ha
        rw [perm_inv_apply_self a.1] at h
        exact h.symm }
  -- Helper: Levi map `diag(u, u⁻¹) ⊕ m₀` on `H₂ ⊕ V₀ = V`.
  have eH₂_apply : ∀ a b : K, (eH₂ (a, b) : H₂).1 = a • s + b • s' := fun a b => rfl
  have eHV_apply : ∀ (x : H₂) (v : V₀), eHV (x, v) = x.1 + v.1 := fun x v =>
    Submodule.coe_prodEquivOfIsCompl' H₂ V₀ hcompl_HV (x, v)
  have projPerm_mk' : ∀ (g : V ≃ₗ[K] V) (hgGL : g.toEquiv ∈ GammaL K V) (v : V) (hv : v ≠ 0),
      projPerm (K := K) (V := V) ⟨g.toEquiv, hgGL⟩ (Projectivization.mk K v hv) =
        Projectivization.mk K (g v) (g.map_ne_zero_iff.2 hv) := fun g hgGL v hv => projPerm_mk _ v hv _
  let mkLevi (u : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) : V ≃ₗ[K] V :=
    (eHV.symm.trans (((eH₂.symm.trans ((LinearEquiv.smulOfNeZero K K (u : K) u.ne_zero).prodCongr
      (LinearEquiv.smulOfNeZero K K ((u : K)⁻¹) (inv_ne_zero u.ne_zero)))).trans eH₂).prodCongr m₀)).trans eHV
  have mkLevi_apply : ∀ (u : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀) (a b : K) (v : V₀),
      mkLevi u m₀ (eHV (eH₂ (a, b), v)) = (u.1 * a) • s + (u.1⁻¹ * b) • s' + (m₀ v).1 :=
    fun u m₀ a b v => by
      simp only [mkLevi, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.smulOfNeZero_apply, Units.smul_def, smul_eq_mul]
      rw [eHV_apply, eH₂_apply]
  have eHV_eH₂_apply : ∀ (a b : K) (v : V₀), eHV (eH₂ (a, b), v) = a • s + b • s' + v.1 := fun a b v => by
    rw [eHV_apply, eH₂_apply]
  have mkLevi_comp : ∀ (u₁ u₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
      mkLevi (u₁ * u₂) (m₂.trans m₁) = (mkLevi u₂ m₂).trans (mkLevi u₁ m₁) := by
    intro u₁ u₂ m₁ m₂
    apply LinearEquiv.ext
    intro v
    obtain ⟨⟨hx, vx⟩, rfl⟩ := eHV.surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hx
    change mkLevi (u₁ * u₂) (m₂.trans m₁) (eHV (eH₂ (a, b), vx)) =
      mkLevi u₁ m₁ (mkLevi u₂ m₂ (eHV (eH₂ (a, b), vx)))
    rw [mkLevi_apply]
    rw [mkLevi_apply]
    rw [show (u₂.1 * a) • s + (u₂.1⁻¹ * b) • s' + (m₂ vx).1 = eHV (eH₂ (u₂.1 * a, u₂.1⁻¹ * b), m₂ vx) from (eHV_eH₂_apply _ _ _).symm]
    rw [mkLevi_apply]
    simp only [LinearEquiv.trans_apply, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
  have mkLevi_one : mkLevi 1 (LinearEquiv.refl K V₀) = LinearEquiv.refl K V := by
    apply LinearEquiv.ext
    intro v
    obtain ⟨⟨hx, vx⟩, rfl⟩ := eHV.surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hx
    rw [mkLevi_apply]
    simp only [one_mul, inv_one, one_smul, LinearEquiv.refl_apply]
    rw [eHV_eH₂_apply]
    simp
  have mkLevi_inv : ∀ (u : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀),
      mkLevi u⁻¹ m₀.symm = (mkLevi u m₀).symm := by
    intro u m₀
    apply LinearEquiv.ext
    intro v
    apply (mkLevi u m₀).injective
    rw [(mkLevi u m₀).apply_symm_apply]
    obtain ⟨⟨hx, vx⟩, rfl⟩ := eHV.surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hx
    rw [mkLevi_apply]
    rw [show ((u⁻¹).1 * a) • s + ((u⁻¹).1⁻¹ * b) • s' + (m₀.symm vx).1 = eHV (eH₂ ((u⁻¹).1 * a, ((u⁻¹).1)⁻¹ * b), m₀.symm vx) from (eHV_eH₂_apply _ _ _).symm]
    rw [mkLevi_apply]
    rw [eHV_eH₂_apply]
    simp only [Units.val_inv_eq_inv_val, inv_inv, LinearEquiv.apply_symm_apply,
      mul_inv_cancel₀ u.ne_zero, inv_mul_cancel₀ u.ne_zero, mul_one, one_mul,
      mul_assoc, mul_comm, mul_left_comm]
  have hmkLevi_s : ∀ u m₀, mkLevi u m₀ s = u.1 • s := fun u m₀ => by
    have h := mkLevi_apply u m₀ 1 0 (0 : V₀)
    rw [show eHV (eH₂ (1, 0), (0 : V₀)) = s from by
      rw [eHV_eH₂_apply]
      simp] at h
    simpa using h
  have hmkLevi_s' : ∀ u m₀, mkLevi u m₀ s' = u.1⁻¹ • s' := fun u m₀ => by
    have h := mkLevi_apply u m₀ 0 1 (0 : V₀)
    rw [show eHV (eH₂ (0, 1), (0 : V₀)) = s' from by
      rw [eHV_eH₂_apply]
      simp] at h
    simpa using h
  have hmkLevi_V₀ : ∀ u m₀ (v : V₀), mkLevi u m₀ v.1 = (m₀ v).1 := fun u m₀ v => by
    have h := mkLevi_apply u m₀ 0 0 v
    rw [show eHV (eH₂ (0, 0), v) = v.1 from by
      rw [eHV_eH₂_apply]
      simp] at h
    simpa using h
  have hQ_H2 : ∀ a b : K, Q (a • s + b • s') = a * b := fun a b => by
    have hss' : ((QuadraticMap.polarBilin Q) s) s' = 1 := hBss'
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
      ← QuadraticMap.polarBilin_apply_apply, map_smul, map_smul]
    simp only [LinearMap.smul_apply, smul_eq_mul, hQs, hQs', hss', mul_zero, add_zero, mul_one]
    ring
  have hQ_add_V₀ : ∀ (x : V) (_ : x ∈ H₂) (w : V₀), Q (x + w.1) = Q x + Q w.1 :=
    fun x hx w => by
      rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
        horth_HV x hx w.1 w.2, add_zero]
  have hmkLevi_Q : ∀ u m₀, (∀ x : V₀, Q (m₀ x).1 = Q x.1) →
      ∀ x : V, Q (mkLevi u m₀ x) = Q x := fun u m₀ hm₀ x => by
    obtain ⟨⟨hx, vx⟩, rfl⟩ := eHV.surjective x
    obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hx
    have hxm : (u.1 * a) • s + (u.1⁻¹ * b) • s' ∈ H₂ :=
      Submodule.add_mem _ (H₂.smul_mem _ hsH) (H₂.smul_mem _ hs'H)
    have hxm2 : a • s + b • s' ∈ H₂ :=
      Submodule.add_mem _ (H₂.smul_mem _ hsH) (H₂.smul_mem _ hs'H)
    rw [mkLevi_apply, eHV_eH₂_apply, hQ_add_V₀ _ hxm (m₀ vx), hQ_H2, hm₀ vx,
      hQ_add_V₀ _ hxm2 vx, hQ_H2]
    field_simp [u.ne_zero]
  -- Coordinate lift of `POmega(Fin (finrank K V₀) → K, Q₀)` into `OmegaV K V Q` via `exists_lift_pomega_subspace`!
  letI : Nontrivial (Fin (Module.finrank K V₀) → K) :=
    ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by
      have h1 : Module.finrank (GaloisField p e) ↥V₀ = d - 2 := hdimV₀
      omega⟩)⟩⟩
  have hlift_V₀ : ∀ σ₀ : POmega K (Fin (Module.finrank K V₀) → K) Q₀,
      ∃ m₀ : V₀ ≃ₗ[K] V₀, (∀ x : V₀, Q (m₀ x).1 = Q x.1) ∧
        (mkLevi 1 m₀).toEquiv ∈ OmegaV K V Q ∧
        projHom K (Fin (Module.finrank K V₀) → K) ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩ = σ₀.1 := by
    intro σ₀
    have hd5 : 5 ≤ d := by omega
    have hZ5 : 5 ≤ Module.finrank (GaloisField p e) ↥V₀ := by
      have h := hdimV₀
      change Module.finrank (GaloisField p e) ↥V₀ = d - 2 at h
      omega
    obtain ⟨m₀, hm₀Q, hm₀Om, hm₀proj⟩ :=
      exists_lift_pomega_subspace hPrimLit he hd5 Q hQ H₂ V₀ hcompl_HV horth_HV hZ5 eV₀ σ₀
    have hmk1 : mkLevi 1 m₀ = eHV.symm.trans ((LinearEquiv.prodCongr (LinearEquiv.refl K H₂) m₀).trans eHV) := by
      apply LinearEquiv.ext
      intro v
      obtain ⟨⟨hx, vx⟩, rfl⟩ := eHV.surjective v
      obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hx
      rw [mkLevi_apply]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
        LinearEquiv.refl_apply]
      rw [eHV_apply, eH₂_apply]
      simp
    refine ⟨m₀, hm₀Q, ?_, hm₀proj⟩
    rw [hmk1]
    exact hm₀Om
  have hgen7 : GenOverLE A_sub B_sub 7 := by
    -- Layer 1 (`+1`): `B_sub → RingAut K` (cyclic!).
    let φ_aut : B_sub →* RingAut K :=
      (pgammaL_autHom h2).comp ((Subgroup.inclusion (hH_le.trans (PGammaO_le_PGammaL Q))).comp B_sub.subtype)
    have : IsCyclic (RingAut K) := isCyclic_ringAut_galoisField p e he
    suffices hker1 : GenOverLE A_sub (φ_aut.ker.map B_sub.subtype) 6 by
      exact genOverLE_of_hom_cyclic φ_aut hker1
    set K1 := φ_aut.ker.map B_sub.subtype
    -- Layer 2 (`+1`): `K1 → Kˣ ⧸ sqSub` (`Nat.card ≤ 2` uniformly for char 2 and odd char!).
    let sqSub : Subgroup Kˣ :=
      { carrier := {c : Kˣ | ∃ t : Kˣ, t ^ 2 = c}
        one_mem' := ⟨1, one_pow 2⟩
        mul_mem' := by rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩; exact ⟨t₁ * t₂, mul_pow t₁ t₂ 2⟩
        inv_mem' := by rintro _ ⟨t, rfl⟩; exact ⟨t⁻¹, inv_pow t 2⟩ }
    haveI : sqSub.Normal := Subgroup.normal_of_isMulCommutative _
    have hcard_sq : Nat.card (Kˣ ⧸ sqSub) ≤ 2 := by
      let sqHom : Kˣ →* Kˣ := { toFun := fun t => t ^ 2, map_one' := one_pow 2, map_mul' := fun a b => mul_pow a b 2 }
      have hrg : sqHom.range = sqSub := by ext c; rfl
      have hker_le : Nat.card sqHom.ker ≤ 2 := by
        let _ : Fintype sqHom.ker := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        have hsub : (Finset.univ : Finset sqHom.ker).image (fun x : sqHom.ker => (x.1 : K)) ⊆ ({1, -1} : Finset K) := by
          intro a ha; simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
          obtain ⟨⟨x, hx⟩, rfl⟩ := ha
          have hx1 : (x : K) ^ 2 = 1 := congrArg Units.val hx
          have hfac : ((x : K) - 1) * ((x : K) + 1) = 0 := by linear_combination hx1
          rcases mul_eq_zero.1 hfac with h1 | h2'
          · simp [sub_eq_zero.1 h1]
          · simp [eq_neg_of_add_eq_zero_left h2']
        have hinj : Function.Injective (fun x : sqHom.ker => (x.1 : K)) := fun a b h => Subtype.ext (Units.ext h)
        calc Fintype.card sqHom.ker = ((Finset.univ : Finset sqHom.ker).image (fun x => (x.1 : K))).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ ({1, -1} : Finset K).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      have h1 := Subgroup.card_mul_index sqSub
      have h2' := Subgroup.card_mul_index sqHom.ker
      have hq : Nat.card (Kˣ ⧸ sqHom.ker) = Nat.card sqHom.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
      rw [Subgroup.index_eq_card] at h1 h2'
      rw [hq, hrg] at h2'
      have hpos : 0 < Nat.card sqSub := Nat.card_pos
      nlinarith
    have hex_sim : ∀ π : K1, ∃ (L : V ≃ₗ[K] V) (c : Kˣ),
        (∀ x, Q (L x) = (c : K) * Q x) ∧
        projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ = π.1.1 := fun π => by
      obtain ⟨⟨π', hπ'B⟩, hker, hEq⟩ := π.2
      have hker' : pgammaL_autHom h2 ⟨π.1.1, (hH_le.trans (PGammaO_le_PGammaL Q)) π.1.2⟩ = 1 := by
        have harg : ((Subgroup.inclusion (hH_le.trans (PGammaO_le_PGammaL Q))).comp B_sub.subtype)
            ⟨π', hπ'B⟩ = ⟨π.1.1, (hH_le.trans (PGammaO_le_PGammaL Q)) π.1.2⟩ := by
          apply Subtype.ext
          exact congrArg (fun x : H => (x : Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))) hEq
        rw [← harg]
        exact hker
      obtain ⟨L, hL⟩ := exists_linear_of_pgammaL_autHom_eq_one h2 hker'
      obtain ⟨g, ⟨hgGL, τ, c0, hc0, hsmul, hgQ⟩, hproj⟩ := hH_le π.1.2
      have hadd : ∀ x y : V, g (x + y) = g x + g y := by
        obtain ⟨_, hadd, _⟩ := hgGL
        exact hadd
      have hπg : projHom K V ⟨g, hgGL⟩ = projHom K V ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ := by
        rw [hL]; ext P; induction P using Projectivization.ind with
        | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; change projPerm ⟨g, hgGL⟩ _ = _; rw [projPerm_mk ⟨g, hgGL⟩ v hv hne', hmk]
      have hk : ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩⁻¹ * ⟨g, hgGL⟩ ∈ (projHom K V).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hπg, inv_mul_cancel]
      rw [gammaL_ker_projHom_eq_scalars h2] at hk
      obtain ⟨t, ht⟩ := hk
      have hg_eq : ∀ v, g v = t.1 • L v := fun v => by
        have h1 : ⟨g, hgGL⟩ = ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ * scalarHom K V t := by rw [ht]; group
        have h2' := Equiv.congr_fun (congrArg Subtype.val h1) v
        change g v = L (t.1 • v) at h2'; rw [h2', L.map_smul]
      have hτ1 : τ = RingEquiv.refl K := by
        ext a; have h1 := hsmul a s; rw [hg_eq, hg_eq, L.map_smul, smul_comm t.1 a] at h1
        exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h1.symm, RingEquiv.refl_apply, sub_self])).resolve_right
          (smul_ne_zero t.ne_zero (L.map_ne_zero_iff.2 hs0)))
      let c : Kˣ := Units.mk0 (c0 * (t.1 ^ 2)⁻¹) (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero 2 t.ne_zero)))
      refine ⟨L, c, fun x => ?_, hL⟩
      have h1 := hgQ x; rw [hg_eq, hτ1, RingEquiv.refl_apply, QuadraticMap.map_smul, smul_eq_mul] at h1
      change Q (L x) = c0 * (t.1 ^ 2)⁻¹ * Q x
      have ht2 : t.1 * t.1 = t.1 ^ 2 := (sq t.1).symm
      rw [ht2] at h1; field_simp [t.ne_zero]; linear_combination h1
    have hsim_uniq : ∀ (L₁ L₂ : V ≃ₗ[K] V) (c₁ c₂ : Kˣ),
        (∀ x, Q (L₁ x) = c₁.1 * Q x) → (∀ x, Q (L₂ x) = c₂.1 * Q x) →
        projHom K V ⟨L₁.toEquiv, GLV_le_GammaL K V ⟨L₁, rfl⟩⟩ =
          projHom K V ⟨L₂.toEquiv, GLV_le_GammaL K V ⟨L₂, rfl⟩⟩ →
        QuotientGroup.mk (s := sqSub) c₁ = QuotientGroup.mk (s := sqSub) c₂ := fun L₁ L₂ c₁ c₂ h1 h2' hEq => by
      have hk : (⟨L₁.toEquiv, GLV_le_GammaL K V ⟨L₁, rfl⟩⟩ : GammaL K V)⁻¹ *
          ⟨L₂.toEquiv, GLV_le_GammaL K V ⟨L₂, rfl⟩⟩ ∈ (projHom K V).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
      rw [gammaL_ker_projHom_eq_scalars h2] at hk
      obtain ⟨t, ht⟩ := hk
      have hfun : ∀ v, L₂ v = t.1 • L₁ v := fun v => by
        have ha : (⟨L₂.toEquiv, GLV_le_GammaL K V ⟨L₂, rfl⟩⟩ : GammaL K V) =
            ⟨L₁.toEquiv, GLV_le_GammaL K V ⟨L₁, rfl⟩⟩ * scalarHom K V t := by rw [ht]; group
        have hb := Equiv.congr_fun (congrArg Subtype.val ha) v
        change L₂ v = L₁ (t.1 • v) at hb; rw [hb, L₁.map_smul]
      -- `Q (s + s') = 1 ≠ 0`!
      have hQss' : Q (s + s') = 1 := by
        rw [QuadraticMap.map_add Q, hQs, hQs', add_zero, zero_add, ← QuadraticMap.polarBilin_apply_apply, hBss']
      have hQ2 := h2' (s + s'); rw [hfun (s + s'), QuadraticMap.map_smul, smul_eq_mul, h1 (s + s'), hQss', mul_one, mul_one] at hQ2
      rw [QuotientGroup.eq]; refine ⟨t, Units.ext ?_⟩
      push_cast
      rw [sq]
      have hc₁ : (c₁ : K) ≠ 0 := c₁.ne_zero


      rw [eq_inv_mul_iff_mul_eq₀ hc₁]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hQ2
    let φ_sim : K1 →* Kˣ ⧸ sqSub :=
      { toFun := fun π => QuotientGroup.mk (Classical.choose (Classical.choose_spec (hex_sim π)))
        map_one' := by
          set L := Classical.choose (hex_sim 1); set c := Classical.choose (Classical.choose_spec (hex_sim 1))
          obtain ⟨hLQ, hLp⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim 1))
          exact (hsim_uniq L (LinearEquiv.refl K V) c 1 hLQ (fun x => by simp) (hLp.trans (map_one _).symm)).trans rfl
        map_mul' := fun π₁ π₂ => by
          set L₁ := Classical.choose (hex_sim π₁); set c₁ := Classical.choose (Classical.choose_spec (hex_sim π₁))
          obtain ⟨hL₁Q, hL₁p⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim π₁))
          set L₂ := Classical.choose (hex_sim π₂); set c₂ := Classical.choose (Classical.choose_spec (hex_sim π₂))
          obtain ⟨hL₂Q, hL₂p⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim π₂))
          set L₁₂ := Classical.choose (hex_sim (π₁ * π₂)); set c₁₂ := Classical.choose (Classical.choose_spec (hex_sim (π₁ * π₂)))
          obtain ⟨hL₁₂Q, hL₁₂p⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim (π₁ * π₂)))
          rw [← QuotientGroup.mk_mul]
          refine hsim_uniq L₁₂ (L₂.trans L₁) c₁₂ (c₁ * c₂) hL₁₂Q (fun x => by
            change Q (L₁ (L₂ x)) = ↑(c₁ * c₂) * Q x
            rw [hL₁Q, hL₂Q, Units.val_mul]
            ring) ?_
          have hEq : (⟨(L₂.trans L₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
              ⟨L₁.toEquiv, GLV_le_GammaL K V ⟨L₁, rfl⟩⟩ * ⟨L₂.toEquiv, GLV_le_GammaL K V ⟨L₂, rfl⟩⟩ :=
            Subtype.ext (Equiv.ext fun _ => rfl)
          rw [hEq, map_mul, hL₁p, hL₂p, hL₁₂p]; rfl }
    suffices hker2 : GenOverLE A_sub (φ_sim.ker.map K1.subtype) 5 by
      exact genOverLE_of_hom_card_le_two φ_sim hcard_sq hker2
    set K2 := φ_sim.ker.map K1.subtype
    -- Every `π ∈ K2` has a `K`-linear EXACT isometry `gL ∈ GOV K V Q` fixing `K∙s`!
    have hK2_iso : ∀ π ∈ K2, ∃ gL : V ≃ₗ[K] V, (∀ x, Q (gL x) = Q x) ∧
        gL s ∈ K ∙ s ∧ projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ = π.1 := by
      rintro π ⟨⟨π1, hπ1⟩, hker_s, rfl⟩
      set L := Classical.choose (hex_sim ⟨π1, hπ1⟩)
      set c := Classical.choose (Classical.choose_spec (hex_sim ⟨π1, hπ1⟩))
      obtain ⟨hLQ, hLp⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim ⟨π1, hπ1⟩))
      obtain ⟨t, ht⟩ := (QuotientGroup.eq_one_iff c).1 hker_s
      let gL : V ≃ₗ[K] V := L.trans (LinearEquiv.smulOfNeZero K V (t.1⁻¹) (inv_ne_zero t.ne_zero))
      have hgQ : ∀ x, Q (gL x) = Q x := fun x => by
        change Q (t.1⁻¹ • L x) = Q x
        rw [QuadraticMap.map_smul, smul_eq_mul, hLQ]
        have hc : c.1 = t.1 ^ 2 := by have := congrArg Units.val ht.symm; simpa using this
        rw [hc, sq]; field_simp [t.ne_zero]
      have hgp : projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ = π1.1 := by
        rw [← hLp]; ext P; induction P using Projectivization.ind with
        | h v hv =>
          change projPerm ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ (Projectivization.mk K v hv) =
            projPerm ⟨L.toEquiv, GLV_le_GammaL K V ⟨L, rfl⟩⟩ (Projectivization.mk K v hv)
          rw [projPerm_mk' gL (GLV_le_GammaL K V ⟨gL, rfl⟩) v hv,
            projPerm_mk' L (GLV_le_GammaL K V ⟨L, rfl⟩) v hv]
          refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t⁻¹, ?_⟩
          have hgL_apply : gL v = (t.1 : K)⁻¹ • L v := by simp [gL, LinearEquiv.trans_apply]
          rw [hgL_apply, Units.smul_def, Units.val_inv_eq_inv_val]
      have hπ1B : π1 ∈ B_sub := by obtain ⟨x, -, hx⟩ := hπ1; rw [← hx]; exact x.2
      have hgs : gL s ∈ K ∙ s := by
        have h1 : projHom K V ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ s₀.1 = s₀.1 := by rw [hgp]; exact hπ1B
        rw [show s₀.1 = Projectivization.mk K s hs0 from rfl] at h1
        change projPerm ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ (Projectivization.mk K s hs0) =
          Projectivization.mk K s hs0 at h1
        rw [projPerm_mk' gL (GLV_le_GammaL K V ⟨gL, rfl⟩) s hs0] at h1
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h1
        exact Submodule.mem_span_singleton.2 ⟨a, ha⟩
      exact ⟨gL, hgQ, hgs, hgp⟩
    -- Define the full Levi subgroup `L_all ≤ K2`:
    let L_all : Subgroup H :=
      { carrier := {π : H | ∃ (u : Kˣ) (m₀ : V₀ ≃ₗ[K] V₀), (∀ x : V₀, Q (m₀ x).1 = Q x.1) ∧
          projHom K V ⟨(mkLevi u m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi u m₀, rfl⟩⟩ = π.1}
        one_mem' := ⟨1, LinearEquiv.refl K V₀, fun _ => rfl, by
          ext P; induction P using Projectivization.ind with
          | h v hv =>
            rw [show projHom K V ⟨(mkLevi 1 (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi 1 (LinearEquiv.refl K V₀), rfl⟩⟩ (Projectivization.mk K v hv) =
                Projectivization.mk K ((mkLevi 1 (LinearEquiv.refl K V₀)) v) ((mkLevi 1 (LinearEquiv.refl K V₀)).map_ne_zero_iff.2 hv) from projPerm_mk' _ _ v hv]
            rw [mkLevi_one]
            exact mk_congr _ _ rfl⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, m₁, hm₁, h1⟩ ⟨u₂, m₂, hm₂, h2'⟩
          refine ⟨u₁ * u₂, m₂.trans m₁, fun x => ?_, ?_⟩
          · rw [LinearEquiv.trans_apply, hm₁, hm₂]
          · have hmul : mkLevi (u₁ * u₂) (m₂.trans m₁) = (mkLevi u₂ m₂).trans (mkLevi u₁ m₁) :=
              mkLevi_comp u₁ u₂ m₁ m₂
            have hEq : (⟨(mkLevi (u₁ * u₂) (m₂.trans m₁)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
                ⟨(mkLevi u₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ *
                ⟨(mkLevi u₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ :=
              Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hmul x)
            rw [hEq, map_mul, h1, h2']; rfl
        inv_mem' := by
          rintro _ ⟨u, m₀, hm₀, h1⟩
          refine ⟨u⁻¹, m₀.symm, fun x => ?_, ?_⟩
          · have h := hm₀ (m₀.symm x)
            rw [m₀.apply_symm_apply] at h
            exact h.symm
          · have hinv' : mkLevi u⁻¹ m₀.symm = (mkLevi u m₀).symm := mkLevi_inv u m₀
            have hEq : (⟨(mkLevi u⁻¹ m₀.symm).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
                ⟨(mkLevi u m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩⁻¹ :=
              Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hinv' x)
            rw [hEq, map_inv, h1]; rfl }
    have hL_le_K2 : L_all ≤ K2 := by
      rintro π ⟨u, m₀, hm₀, hπ⟩
      have hB_mem : π ∈ B_sub := by
        change π.1 s₀.1 = s₀.1; rw [← hπ]
        rw [show s₀.1 = Projectivization.mk K s hs0 from rfl]
        change projPerm ⟨(mkLevi u m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi u m₀, rfl⟩⟩ (Projectivization.mk K s hs0) =
          Projectivization.mk K s hs0
        rw [projPerm_mk' (mkLevi u m₀) (GLV_le_GammaL K V ⟨mkLevi u m₀, rfl⟩) s hs0]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨u, (hmkLevi_s u m₀).symm⟩
      have hK1_mem : π ∈ K1 := by
        refine ⟨⟨π, hB_mem⟩, ?_, rfl⟩
        have hPG : (⟨π.1, (hH_le.trans (PGammaO_le_PGammaL Q)) π.2⟩ : PGammaL K V) =
            ⟨projHom K V ⟨(mkLevi u m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi u m₀, rfl⟩⟩,
              (SetLike.ext_iff.1 (@PGammaL_eq_range K V _ _ _ _) _).2 ⟨_, rfl⟩⟩ := Subtype.ext hπ.symm
        change pgammaL_autHom h2 ⟨π.1, _⟩ = 1
        rw [hPG, pgammaL_autHom_projHom]
        obtain ⟨v, hv⟩ := exists_ne (0 : V)
        have hspec := Classical.choose_spec (GLV_le_GammaL K V ⟨mkLevi u m₀, rfl⟩)
        ext a
        have h1 := hspec.2 a v
        change (mkLevi u m₀) (a • v) = (Classical.choose (GLV_le_GammaL K V ⟨mkLevi u m₀, rfl⟩)) a • (mkLevi u m₀) v at h1
        rw [(mkLevi u m₀).map_smul] at h1
        change (Classical.choose (GLV_le_GammaL K V ⟨mkLevi u m₀, rfl⟩)) a = a
        exact smul_left_injective K ((mkLevi u m₀).map_ne_zero_iff.2 hv) h1.symm
      refine ⟨⟨π, hK1_mem⟩, ?_, rfl⟩
      set L := Classical.choose (hex_sim ⟨π, hK1_mem⟩); set c := Classical.choose (Classical.choose_spec (hex_sim ⟨π, hK1_mem⟩))
      obtain ⟨hLQ, hLp⟩ := Classical.choose_spec (Classical.choose_spec (hex_sim ⟨π, hK1_mem⟩))
      exact hsim_uniq L (mkLevi u m₀) c 1 hLQ (fun x => by rw [hmkLevi_Q u m₀ hm₀ x]; simp) (hLp.trans hπ.symm)
    -- Show every `orthEichler Q s v` (`v ∈ V₀`) lies in `M := closure (A_sub ∪ L_all)`!
    let M : Subgroup H := Subgroup.closure ((A_sub : Set H) ∪ (L_all : Set H))
    -- Pick ONE nonzero singular `v₀ ∈ V₀ ∩ W₀^⊥` (`∃ C2 ≤ (H₂ ⊔ W₀)^⊥` of dim `≥ d - 2*(k+2) ≥ 12 ≥ 3`)!
    obtain ⟨C2, hHW_C2, -, hC2_dim, hndC2⟩ := exists_nondeg_compl_bilin B hQ hSym (H₂ ⊔ W₀.1.1)
    have hC2_nd : (QuadraticMap.polarBilin (Q.comp C2.subtype)).Nondegenerate :=
      ⟨fun x hx => Subtype.ext (hndC2 x.1 x.2 fun c hc => hx ⟨c, hc⟩),
       fun x hx => Subtype.ext (hndC2 x.1 x.2 fun c hc => (hSym _ _).1 (hx ⟨c, hc⟩))⟩
    have hC2_3 : 3 ≤ Module.finrank K C2 := by
      have hdimHW : Module.finrank (GaloisField p e) ↥(H₂ ⊔ W₀.1.1) ≤ 2 + k := by
        have h : Module.finrank (GaloisField p e) ↥(H₂ ⊔ W₀.1.1) +
            Module.finrank (GaloisField p e) ↥(H₂ ⊓ W₀.1.1) =
            Module.finrank (GaloisField p e) H₂ + Module.finrank (GaloisField p e) W₀.1.1 :=
          Submodule.finrank_sup_add_finrank_inf_eq H₂ W₀.1.1
        have hH2 : Module.finrank (GaloisField p e) H₂ = 2 := hdimH₂
        have hW0 : Module.finrank (GaloisField p e) W₀.1.1 = k := W₀.1.2
        omega
      have hC2' : Module.finrank (GaloisField p e) (Fin d → GaloisField p e) -
          2 * Module.finrank (GaloisField p e) ↥(H₂ ⊔ W₀.1.1) ≤ Module.finrank (GaloisField p e) C2 := hC2_dim
      rw [Module.finrank_fin_fun] at hC2'
      show 3 ≤ Module.finrank (GaloisField p e) C2
      omega
    obtain ⟨v₀C, -, hv₀C0, hv₀_sing, -, -⟩ := exists_hyp_pair_orth (Q.comp C2.subtype) hC2_nd hC2_3
    let v₀ : V₀ := ⟨v₀C.1, ⟨hHW_C2 s (Submodule.mem_sup_left hsH) v₀C.1 v₀C.2,
      hHW_C2 s' (Submodule.mem_sup_left hs'H) v₀C.1 v₀C.2⟩⟩
    have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀C0 (Subtype.ext (by
      have h1 : (v₀C : V) = 0 := congrArg (fun x : V₀ => (x : V)) h0
      simpa using h1))
    have hv₀_W0 : ∀ u ∈ W₀.1.1, B u v₀.1 = 0 := fun u hu => hHW_C2 u (Submodule.mem_sup_right hu) v₀C.1 v₀C.2
    have hEv0_in_A : mkH (orthEichler Q s v₀.1 hQs v₀.2.1)
        (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s v₀.1 hQs v₀.2.1) ∈ A_sub := by
      let Ev0 := orthEichler Q s v₀.1 hQs v₀.2.1
      have hEv0_fix : ∀ z : V, B z s = 0 → B z v₀.1 = 0 → Ev0 z = z := fun z hzs hzv => by
        rw [orthEichler_apply_perp Q s v₀.1 hQs v₀.2.1 hzs, hzv, zero_smul, add_zero]
      have hEv0_sub : ∀ (U : SubspaceK K V k), (∀ u ∈ U.1, B u s = 0 ∧ B u v₀.1 = 0) →
          actH (mkH Ev0 (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s v₀.1 hQs v₀.2.1)) U = U := fun U hU => Subtype.ext (by
        rw [show (actH (mkH Ev0 (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s v₀.1 hQs v₀.2.1)) U).1 = gammaMapSubspace _ U.1 from subspaceActHom_apply h2 k _ U]
        apply Submodule.eq_of_le_of_finrank_eq _ (by rw [finrank_gammaMapSubspace])
        intro z hz; rw [mem_gammaMapSubspace] at hz
        have h1 := hEv0_fix (Ev0.symm z) (hU _ hz).1 (hU _ hz).2
        rw [Ev0.apply_symm_apply] at h1
        rwa [h1])
      refine ⟨hEv0_sub W₀.1 fun u hu => ⟨hW0_s u hu, hv₀_W0 u hu⟩, hEv0_sub W₁.1 fun z hz => ?_⟩
      have hz' : z ∈ W₀.1.1 ⊔ K ∙ s := hsup_eq ▸ Submodule.mem_sup_right hz
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hz'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact ⟨by simp [hW0_s u hu, hBss], by simp [hv₀_W0 u hu, v₀.2.1]⟩
    -- Conjugate `Ev0 ∈ A_sub` by `mkLevi 1 m₀ ∈ L_all` to get `orthEichler Q s u ∈ M` for ALL singular `u ∈ V₀`!
    have hSing_in_M : ∀ (u : V₀) (hu : Q u.1 = 0),
        mkH (orthEichler Q s u.1 hQs u.2.1)
          (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s u.1 hQs u.2.1) ∈ M := fun u hu => by
      by_cases hu0 : u = 0
      · have hu0' : u = 0 := hu0
        have hid : mkH (orthEichler Q s u.1 hQs u.2.1)
            (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s u.1 hQs u.2.1) = 1 := by
          subst hu0'
          apply Subtype.ext; ext P; induction P using Projectivization.ind with
          | h v hv =>
            change projPerm (K := K) (V := V) ⟨(orthEichler Q s (↑(0 : V₀)) hQs _).toEquiv, _⟩
              (Projectivization.mk K v hv) = Projectivization.mk K v hv
            rw [projPerm_mk' (orthEichler Q s (↑(0 : V₀)) hQs _) _ v hv]
            refine mk_congr _ _ ?_
            change v + (B v (↑(0 : V₀)) - Q (↑(0 : V₀)) * B v s) • s - B v s • (↑(0 : V₀)) = v
            simp
        rw [hid]; exact M.one_mem
      · obtain ⟨g0, hg0Om, hg0eq⟩ := htransV₀ (eV₀ v₀) (eV₀ u)
          (fun h0 => hv₀_ne (eV₀.injective (h0.trans (map_zero eV₀).symm)))
          (fun h0 => hu0 (eV₀.injective (h0.trans (map_zero eV₀).symm)))
          (by simpa [Q₀] using hv₀_sing) (by simpa [Q₀] using hu)
        letI : Nontrivial (Fin (Module.finrank K V₀) → K) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
        have hgGL0 : g0 ∈ GammaL K (Fin (Module.finrank K V₀) → K) :=
          GLV_le_GammaL K _ (OmegaV_le_GLV K _ Q₀ hg0Om)
        let σ₀ : POmega K (Fin (Module.finrank K V₀) → K) Q₀ :=
          ⟨projHom K (Fin (Module.finrank K V₀) → K) ⟨g0, hgGL0⟩,
            ⟨g0, hg0Om, fun v hv =>
              ⟨GammaL_apply_ne_zero (⟨g0, hgGL0⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) hv,
                projPerm_mk (⟨g0, hgGL0⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) v hv
                  (GammaL_apply_ne_zero (⟨g0, hgGL0⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) hv)⟩⟩⟩
        obtain ⟨m₀, hm₀Q, hm₀Om, hm₀proj⟩ := hlift_V₀ σ₀
        -- `m₀ v₀ = a • u` for some `a : Kˣ`! Scale `m₀`? No, conjugate `Ev0` gives `orthEichler s (m₀ v₀)`,
        -- and `a⁻¹ • u` is ALSO singular, so apply `htransV₀` to `(eV₀ v₀, eV₀ u)` gives `m₀ v₀ = a • u`;
        -- WAIT: instead, apply `htransV₀` to `eV₀ v₀ ↦ eV₀ u` gives `g0 (eV₀ v₀) = eV₀ u`, so `m₀ v₀ = c • u` (`c ≠ 0`)!
        -- Actually `mkLevi c⁻¹ m₀`? No, `c = ±1` since `m₀` AND `g0` preserve `Q`? Wait: `Q u = 0`, so `c` can be any `Kˣ`!
        -- EASY FIX: `mkLevi c m₀` conjugates `orthEichler s v₀` to `orthEichler s (c⁻¹ • m₀ v₀) = orthEichler s u`!!
        -- CHECK THAT: `mkLevi c m₀ (orthEichler s v₀ ((mkLevi c m₀)⁻¹ y)) = orthEichler s (c • m₀ v₀)`!
        -- Wait: compute `mkLevi u m₀ (orthEichler s v₀ ((mkLevi u m₀)⁻¹ y))`!
        -- `s ↦ u • s`, `v₀ ↦ m₀ v₀`:
        -- `B ((mkLevi u m₀)⁻¹ y) v₀ = B y (m₀ v₀)`, `B ((mkLevi u m₀)⁻¹ y) s = B y (u • s) = u * B y s`!
        -- So `mkLevi u m₀ (... + (B y (m₀ v₀) - Q v₀ * u * B y s) • s - (u * B y s) • v₀)`
        -- `= y + (B y (m₀ v₀) * u - ...) • s - B y s • (u • m₀ v₀) = orthEichler s (u • m₀ v₀) y`!!
        -- SO PICK `u = c⁻¹` → `u • m₀ v₀ = u` EXACTLY, AND `mkLevi c⁻¹ m₀` STILL LIES IN `L_all` (is `mkLevi c⁻¹ m₀ ∈ H`?)!
        -- WAIT: check if `mkLevi c⁻¹ m₀ ∈ POmega ≤ H`!
        -- What if `mkLevi c⁻¹ id ∈ GOV \ OmegaV`? For `u = t^2` (squares), `mkLevi t^2 id ∈ OmegaV`!
        -- Wait: even better, `m₀` came from `g0 ∈ OmegaV(V₀)` via `hlift_V₀`: since `projHom(eV₀.symm ∘ m₀ ∘ eV₀) = projHom(g0)`,
        -- `eV₀.symm ∘ m₀ ∘ eV₀ = t • g0` with `t^2 = 1` (since BOTH preserve `Q₀`!), SO **`t ∈ {1, -1}`**!!
        -- Wait: if `t = 1`, `m₀ v₀ = u` directly (`mkLevi 1 m₀ ∈ OmegaV ≤ H`)!
        -- If `t = -1`, `m₀ v₀ = -u`, so `mkLevi 1 m₀` conjugates `Ev0` to `orthEichler Q s (-u) = (orthEichler Q s u)⁻¹`!
        -- AND SINCE `M` IS A SUBGROUP, `(orthEichler Q s u)⁻¹ ∈ M ⇒ orthEichler Q s u ∈ M`!!
        obtain ⟨L0, hL0eq, hL0Q⟩ := PhaseC_HA.OmegaV_le_GOV Q₀ hg0Om
        have hEq_proj : projHom K (Fin (Module.finrank K V₀) → K) ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩ =
            projHom K (Fin (Module.finrank K V₀) → K) ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ := by
          rw [hm₀proj]; change projHom K _ ⟨g0, _⟩ = projHom K _ ⟨L0.toEquiv, _⟩
          congr 1; exact Subtype.ext hL0eq
        have hk : (⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ : GammaL K (Fin (Module.finrank K V₀) → K))⁻¹ *
            ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩ ∈ (projHom K (Fin (Module.finrank K V₀) → K)).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hEq_proj, inv_mul_cancel]
        rw [gammaL_ker_projHom_eq_scalars (by rw [Module.finrank_fin_fun]; omega)] at hk
        obtain ⟨t, ht⟩ := hk
        have hfun : ∀ x : Fin (Module.finrank K V₀) → K, eV₀ (m₀ (eV₀.symm x)) = t.1 • L0 x := fun x => by
          have ha : (⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) =
              ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ * scalarHom K _ t := by rw [ht]; group
          have hb := Equiv.congr_fun (congrArg Subtype.val ha) x
          change eV₀ (m₀ (eV₀.symm x)) = L0 (t.1 • x) at hb; rw [hb, L0.map_smul]
        have ht2 : t.1 ^ 2 = 1 := by
          obtain ⟨a, b, -, hQa, hQb, hab⟩ := exists_hyp_pair_orth Q₀ hQ₀_nd hQ₀dim
          have hQab : Q₀ (a + b) = 1 := by
            rw [QuadraticMap.map_add Q₀, hQa, hQb, add_zero, zero_add, ← QuadraticMap.polarBilin_apply_apply, hab]
          have h1 : Q₀ (eV₀ (m₀ (eV₀.symm (a + b)))) = Q₀ (a + b) := by simpa [Q₀] using hm₀Q (eV₀.symm (a + b))
          rw [hfun (a + b), QuadraticMap.map_smul, smul_eq_mul, hL0Q (a + b), hQab, mul_one] at h1
          simpa [sq] using h1
        have ht_pm : t.1 = 1 ∨ t.1 = -1 := by
          have : (t.1 - 1) * (t.1 + 1) = 0 := by linear_combination ht2
          rcases mul_eq_zero.1 this with h1 | h2'
          · exact Or.inl (sub_eq_zero.1 h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
        have hmv0 : m₀ v₀ = t.1 • u := by
          apply eV₀.injective
          have h1 := hfun (eV₀ v₀); rw [eV₀.symm_apply_apply] at h1
          have h2' : L0 (eV₀ v₀) = eV₀ u := (Equiv.congr_fun hL0eq (eV₀ v₀)).symm.trans hg0eq
          rw [h1, h2', map_smul]
        have hL_in_M : mkH (mkLevi 1 m₀) hm₀Om ∈ M := Subgroup.subset_closure (Or.inr ⟨1, m₀, hm₀Q, rfl⟩)
        have hconj_in : mkH (orthEichler Q s (m₀ v₀).1 hQs (m₀ v₀).2.1)
            (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s (m₀ v₀).1 hQs (m₀ v₀).2.1) ∈ M := by
          have hconj_eq : mkH (orthEichler Q s (m₀ v₀).1 hQs (m₀ v₀).2.1)
                (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s (m₀ v₀).1 hQs (m₀ v₀).2.1) =
              mkH (mkLevi 1 m₀) hm₀Om *
                mkH (orthEichler Q s v₀.1 hQs v₀.2.1) (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s v₀.1 hQs v₀.2.1) *
                (mkH (mkLevi 1 m₀) hm₀Om)⁻¹ := by
            apply Subtype.ext; ext P; induction P using Projectivization.ind with
            | h x hx =>
              change projHom K V _ (Projectivization.mk K x hx) =
                (projHom K V _ * projHom K V _ * (projHom K V _)⁻¹) (Projectivization.mk K x hx)
              rw [← map_inv, ← map_mul, ← map_mul]
              congr 1
              apply congrArg (projHom K V)
              apply Subtype.ext; apply Equiv.ext; intro y
              have h1 : mkLevi 1 m₀ s = s := by rw [hmkLevi_s]; simp
              have h2' : mkLevi 1 m₀ v₀.1 = (m₀ v₀).1 := hmkLevi_V₀ 1 m₀ v₀
              have hLB : ∀ a b : V, B (mkLevi 1 m₀ a) (mkLevi 1 m₀ b) = B a b := fun a b => by
                simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hmkLevi_Q 1 m₀ hm₀Q]
              have hB1 : B ((mkLevi 1 m₀).symm y) s = B y s := by
                rw [← hLB, (mkLevi 1 m₀).apply_symm_apply, h1]
              have hB2 : B ((mkLevi 1 m₀).symm y) v₀.1 = B y (m₀ v₀).1 := by
                rw [← hLB, (mkLevi 1 m₀).apply_symm_apply, h2']
              change y + (B y (m₀ v₀).1 - Q (m₀ v₀).1 * B y s) • s - B y s • (m₀ v₀).1 =
                mkLevi 1 m₀ ((mkLevi 1 m₀).symm y +
                  (B ((mkLevi 1 m₀).symm y) v₀.1 - Q v₀.1 * B ((mkLevi 1 m₀).symm y) s) • s -
                  B ((mkLevi 1 m₀).symm y) s • v₀.1)
              rw [map_sub, map_add, map_smul, map_smul, (mkLevi 1 m₀).apply_symm_apply, h1, h2', hB1, hB2, hm₀Q v₀]
          rw [hconj_eq]
          exact M.mul_mem (M.mul_mem hL_in_M (Subgroup.subset_closure (Or.inl hEv0_in_A))) (M.inv_mem hL_in_M)
        rcases ht_pm with ht1 | htm1
        · have heq_u : m₀ v₀ = u := by rw [hmv0, ht1, one_smul]
          rw [← heq_u]
          exact hconj_in
        · have heq_mu : m₀ v₀ = -u := by rw [hmv0, htm1]; exact neg_one_smul K u
          have hinv_eq : mkH (orthEichler Q s u.1 hQs u.2.1)
                (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s u.1 hQs u.2.1) =
              (mkH (orthEichler Q s (m₀ v₀).1 hQs (m₀ v₀).2.1)
                (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s (m₀ v₀).1 hQs (m₀ v₀).2.1))⁻¹ := by
            have hmul1 : mkH (orthEichler Q s (m₀ v₀).1 hQs (m₀ v₀).2.1)
                (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s (m₀ v₀).1 hQs (m₀ v₀).2.1) *
                mkH (orthEichler Q s u.1 hQs u.2.1)
                (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s u.1 hQs u.2.1) = 1 := by
              apply Subtype.ext; change projHom K V _ * projHom K V _ = 1
              rw [← map_mul]
              have hcomp : (orthEichler Q s (m₀ v₀).1 hQs (m₀ v₀).2.1).toEquiv *
                  (orthEichler Q s u.1 hQs u.2.1).toEquiv = 1 := by
                rw [orthEichler_comp]
                apply Equiv.ext; intro x
                have hzero : (m₀ v₀).1 + u.1 = 0 := by rw [heq_mu]; simp
                change x + (B x ((m₀ v₀).1 + u.1) - Q ((m₀ v₀).1 + u.1) * B x s) • s - B x s • ((m₀ v₀).1 + u.1) = x
                rw [hzero]; simp
              have h1 : (⟨(orthEichler Q s (m₀ v₀).1 hQs (m₀ v₀).2.1).toEquiv,
                    GLV_le_GammaL K V ⟨orthEichler Q s (m₀ v₀).1 hQs (m₀ v₀).2.1, rfl⟩⟩ : GammaL K V) *
                  ⟨(orthEichler Q s u.1 hQs u.2.1).toEquiv,
                    GLV_le_GammaL K V ⟨orthEichler Q s u.1 hQs u.2.1, rfl⟩⟩ = 1 := Subtype.ext hcomp
              rw [h1, map_one]
            exact eq_inv_of_mul_eq_one_right hmul1
          rw [hinv_eq]; exact M.inv_mem hconj_in
    -- By `span_sing_eq_top_of_hyp_orth` + `orthEichler_comp`, EVERY `orthEichler Q s v` (`v ∈ V₀`) lies in `M`!
    have hEich_in_M : ∀ v : V₀,
        mkH (orthEichler Q s v.1 hQs v.2.1)
          (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s v.1 hQs v.2.1) ∈ M := fun v => by
      obtain ⟨a0, b0, -, hQa0, hQb0, hab0⟩ := exists_hyp_pair_orth (Q.comp V₀.subtype) hQV₀_nd hV₀3
      have hmem_span : v ∈ Submodule.span K {z : V₀ | (Q.comp V₀.subtype) z = 0} := by
        rw [span_sing_eq_top_of_hyp_orth (Q.comp V₀.subtype) a0 b0 hQa0 hQb0 hab0]; trivial
      rw [Finsupp.mem_span_iff_linearCombination] at hmem_span
      obtain ⟨l, hl⟩ := hmem_span; rw [← hl]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      have hsum_sing : ∀ t : Finset {z : V₀ | (Q.comp V₀.subtype) z = 0},
          QuadraticMap.polarBilin Q s (↑(∑ x ∈ t, l x • x.1)) = 0 := fun t => by
        rw [show (↑(∑ x ∈ t, l x • x.1) : V) = ∑ x ∈ t, l x • (x.1 : V) by
          simp only [Submodule.coe_sum, Submodule.coe_smul], map_sum]
        exact Finset.sum_eq_zero fun x hx => by rw [map_smul, x.1.2.1, smul_zero]
      refine Finset.induction_on l.support ?_ ?_
      · have hid : mkH (orthEichler Q s (↑(∑ x ∈ (∅ : Finset _), l x • x.1)) hQs (hsum_sing _))
            (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s (↑(∑ x ∈ (∅ : Finset _), l x • x.1)) hQs (hsum_sing _)) = 1 := by
          apply Subtype.ext; ext P; induction P using Projectivization.ind with
          | h x hx =>
            have h0 : orthEichler Q s (↑(∑ a ∈ (∅ : Finset _), l a • a.1)) hQs (hsum_sing _) x = x := by
              change x + (B x _ - Q _ * B x s) • s - B x s • _ = x
              simp only [Finset.sum_empty, map_zero, Submodule.coe_zero, mul_zero, zero_mul, sub_self,
                zero_smul, smul_zero, add_zero, sub_zero]
            change projPerm (K := K) (V := V) ⟨(orthEichler Q s (↑(∑ a ∈ (∅ : Finset _), l a • a.1)) hQs (hsum_sing _)).toEquiv,
                GLV_le_GammaL K V ⟨_, rfl⟩⟩ (Projectivization.mk K x hx) = Projectivization.mk K x hx
            rw [projPerm_mk' (orthEichler Q s (↑(∑ a ∈ (∅ : Finset _), l a • a.1)) hQs (hsum_sing _)) _ x hx]
            exact mk_congr _ _ h0
        rw [hid]; exact M.one_mem
      · intro a S haS ih
        let u1 : V₀ := l a • a.1
        let u2 : V₀ := ∑ x ∈ S, l x • x.1
        have hu1_sing : Q u1.1 = 0 := by
          change Q (l a • ((a.1 : V₀) : V)) = 0
          rw [QuadraticMap.map_smul, show Q ((a.1 : V₀) : V) = 0 from a.2, smul_zero]
        have heq : mkH (orthEichler Q s (↑(∑ x ∈ insert a S, l x • x.1)) hQs (hsum_sing _))
            (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s (↑(∑ x ∈ insert a S, l x • x.1)) hQs (hsum_sing _)) =
            mkH (orthEichler Q s u1.1 hQs u1.2.1) (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s u1.1 hQs u1.2.1) *
            mkH (orthEichler Q s u2.1 hQs u2.2.1) (orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s u2.1 hQs u2.2.1) := by
          apply Subtype.ext; change projHom K V _ = projHom K V _ * projHom K V _
          rw [← map_mul]; congr 1; apply Subtype.ext
          change (orthEichler Q s (↑(∑ x ∈ insert a S, l x • x.1)) hQs (hsum_sing _)).toEquiv =
            (orthEichler Q s u1.1 hQs u1.2.1).toEquiv * (orthEichler Q s u2.1 hQs u2.2.1).toEquiv
          rw [orthEichler_comp]; congr 2; rw [Finset.sum_insert haS]; rfl
        rw [heq]; exact M.mul_mem (hSing_in_M u1 hu1_sing) ih
    -- Every `π ∈ K2` factors as `E⁻¹ * (E * π)` with `E ∈ M` and `E * π ∈ L_all`, so `K2 ≤ M`!
    have hK2_le_M : K2 ≤ M := by
      intro π hπK2
      obtain ⟨gL, hgLQ, hgs, hgp⟩ := hK2_iso π hπK2
      have hgLB : ∀ x y : V, B (gL x) (gL y) = B x y := fun x y => by
        simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hgLQ]
      obtain ⟨u0, hu0⟩ := Submodule.mem_span_singleton.1 hgs
      have hu0_ne : u0 ≠ 0 := fun h0 => hs0 (gL.injective (by rw [← hu0, h0, zero_smul, map_zero]))
      let u : Kˣ := Units.mk0 u0 hu0_ne
      have hgL_s : gL s = u.1 • s := hu0.symm
      obtain ⟨⟨hh', w⟩, hgs'_eq⟩ := eHV.surjective (gL s')
      obtain ⟨⟨α, β⟩, rfl⟩ := eH₂.surjective hh'
      have hgs'_exp : gL s' = α • s + β • s' + w.1 := by rw [← hgs'_eq]; simp [eHV, eH₂]
      have hβ : β = u.1⁻¹ := by
        have h1 := hgLB s s'; rw [hgL_s, hgs'_exp] at h1
        simp only [LinearMap.BilinForm.smul_left, map_add, LinearMap.BilinForm.smul_right, hBss, hBss', w.2.1] at h1
        apply mul_left_cancel₀ u.ne_zero; rw [mul_inv_cancel₀ u.ne_zero]; linear_combination h1
      have hα : α = -u.1 * Q w.1 := by
        have h0 := hgLQ s'; rw [hgs'_exp, hβ, hQs'] at h0
        have hQsum : Q (α • s + u.1⁻¹ • s' + w.1) = α * u.1⁻¹ + Q w.1 := by
          have hH : α • s + u.1⁻¹ • s' ∈ H₂ :=
            Submodule.add_mem _ (H₂.smul_mem _ hsH) (H₂.smul_mem _ hs'H)
          rw [hQ_add_V₀ _ hH w, hQ_H2]
        rw [hQsum] at h0
        have h1 : α * u.1⁻¹ = -Q w.1 := eq_neg_of_add_eq_zero_left h0
        have hthis := congrArg (fun x => u.1 * x) h1
        field_simp [u.ne_zero] at hthis
        linear_combination hthis
      let e_u : V₀ := u.1 • w
      let E := orthEichler Q s e_u.1 hQs e_u.2.1
      have hE_Om : E.toEquiv ∈ OmegaV K V Q := orthEichler_mem_OmegaV hPrimLit he (by omega) Q hQ s e_u.1 hQs e_u.2.1
      have hE_M : mkH E hE_Om ∈ M := hEich_in_M e_u
      let lL : V ≃ₗ[K] V := gL.trans E
      have hlL_Q : ∀ x, Q (lL x) = Q x := fun x => (orthEichler_preserves_Q Q s e_u.1 hQs e_u.2.1 (gL x)).trans (hgLQ x)
      have hlL_B : ∀ x y, B (lL x) (lL y) = B x y := fun x y => by
        simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hlL_Q]
      have hlL_s : lL s = u.1 • s := by
        change E (gL s) = _; rw [hgL_s, map_smul, orthEichler_apply_perp Q s e_u.1 hQs e_u.2.1 hBss,
          e_u.2.1, zero_smul, add_zero]
      have hlL_s' : lL s' = u.1⁻¹ • s' := by
        change E (gL s') = _; rw [hgs'_exp, hβ, hα]
        change ((-u.1 * Q w.1) • s + u.1⁻¹ • s' + w.1) +
            (B ((-u.1 * Q w.1) • s + u.1⁻¹ • s' + w.1) e_u.1 -
              Q e_u.1 * B ((-u.1 * Q w.1) • s + u.1⁻¹ • s' + w.1) s) • s -
            B ((-u.1 * Q w.1) • s + u.1⁻¹ • s' + w.1) s • e_u.1 = u.1⁻¹ • s'
        have hBs_val : B ((-u.1 * Q w.1) • s + u.1⁻¹ • s' + w.1) s = u.1⁻¹ := by
          simp [hBss, hBs's, (hSym s w.1).1 w.2.1]
        have hBe_val : B ((-u.1 * Q w.1) • s + u.1⁻¹ • s' + w.1) e_u.1 = u.1 * (2 * Q w.1) := by
          simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left, e_u.2.1, e_u.2.2, mul_zero, zero_add]
          change B w.1 (u.1 • w.1) = _
          rw [LinearMap.BilinForm.smul_right, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul]
          ring
        have hQeu : Q e_u.1 = u.1 ^ 2 * Q w.1 := by
          change Q (u.1 • w.1) = _; rw [QuadraticMap.map_smul, smul_eq_mul, sq]
        rw [hBs_val, hBe_val, hQeu]
        have hsc : (-u.1 * Q w.1) + (u.1 * (2 * Q w.1) - u.1 ^ 2 * Q w.1 * u.1⁻¹) = 0 := by
          field_simp [u.ne_zero]; ring
        have hw_c : w.1 - u.1⁻¹ • e_u.1 = 0 := by
          change w.1 - u.1⁻¹ • (u.1 • w.1) = 0; rw [smul_smul, inv_mul_cancel₀ u.ne_zero, one_smul, sub_self]
        calc ((-u.1 * Q w.1) • s + u.1⁻¹ • s' + w.1) + (u.1 * (2 * Q w.1) - u.1 ^ 2 * Q w.1 * u.1⁻¹) • s - u.1⁻¹ • e_u.1
            = u.1⁻¹ • s' + ((-u.1 * Q w.1) + (u.1 * (2 * Q w.1) - u.1 ^ 2 * Q w.1 * u.1⁻¹)) • s + (w.1 - u.1⁻¹ • e_u.1) := by module
          _ = u.1⁻¹ • s' := by rw [hsc, hw_c, zero_smul, add_zero, add_zero]
      have hlL_V₀ : ∀ v : V₀, lL v.1 ∈ V₀ := fun v =>
        ⟨by have h1 := hlL_B s v.1; rw [hlL_s, LinearMap.BilinForm.smul_left, v.2.1] at h1
            exact (mul_eq_zero.1 h1).resolve_left u.ne_zero,
         by have h1 := hlL_B s' v.1; rw [hlL_s', LinearMap.BilinForm.smul_left, v.2.2] at h1
            exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero u.ne_zero)⟩
      have hlL_symm_V₀ : ∀ v : V₀, lL.symm v.1 ∈ V₀ := fun v =>
        ⟨by have h1 := hlL_B s (lL.symm v.1); rw [hlL_s, lL.apply_symm_apply, LinearMap.BilinForm.smul_left, v.2.1, mul_zero] at h1; exact h1.symm,
         by have h1 := hlL_B s' (lL.symm v.1); rw [hlL_s', lL.apply_symm_apply, LinearMap.BilinForm.smul_left, v.2.2, mul_zero] at h1; exact h1.symm⟩
      let m₀ : V₀ ≃ₗ[K] V₀ :=
        { toFun := fun v => ⟨lL v.1, hlL_V₀ v⟩, invFun := fun v => ⟨lL.symm v.1, hlL_symm_V₀ v⟩
          map_add' := fun _ _ => Subtype.ext (lL.map_add _ _), map_smul' := fun _ _ => Subtype.ext (lL.map_smul _ _)
          left_inv := fun v => Subtype.ext (lL.symm_apply_apply v.1), right_inv := fun v => Subtype.ext (lL.apply_symm_apply v.1) }
      have hlL_eq : lL = mkLevi u m₀ := by
        ext v; obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
        obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
        have hR : eHV (eH₂ (a, b), hv2) = a • s + b • s' + hv2.1 := by simp [eHV, eH₂]
        rw [hR, map_add, map_add, map_smul, map_smul, hlL_s, hlL_s',
          map_add, map_add, map_smul, map_smul, hmkLevi_s, hmkLevi_s', hmkLevi_V₀]; rfl
      have hprod_L : mkH E hE_Om * π ∈ L_all := by
        refine ⟨u, m₀, fun x => hlL_Q x.1, ?_⟩
        have hEq : (⟨(mkLevi u m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
            ⟨E.toEquiv, GLV_le_GammaL K V ⟨E, rfl⟩⟩ * ⟨gL.toEquiv, GLV_le_GammaL K V ⟨gL, rfl⟩⟩ :=
          Subtype.ext (Equiv.ext fun x => (LinearEquiv.congr_fun hlL_eq x).symm)
        rw [hEq, map_mul, hgp]; rfl
      have hπ_eq : π = (mkH E hE_Om)⁻¹ * (mkH E hE_Om * π) := by group
      rw [hπ_eq]; exact M.mul_mem (M.inv_mem hE_M) (Subgroup.subset_closure (Or.inr hprod_L))
    -- By `genOverLE_of_le_closure_union`, it suffices to prove `GenOverLE A_sub L_all 5`!
    refine genOverLE_of_le_closure_union hL_le_K2 hK2_le_M ?_
    -- Well-defined homomorphism `φ_PGO : L_all →* PGO K (Fin (Module.finrank K V₀) → K) Q₀`!
    letI : Nontrivial (Fin (Module.finrank K V₀) → K) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    let PGO0 : Subgroup (Perm (ℙ K (Fin (Module.finrank K V₀) → K))) :=
      (GOV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GammaL K (Fin (Module.finrank K V₀) → K)) |>.map (projHom K (Fin (Module.finrank K V₀) → K))
    have hPOm_le_PGO0 : POmega K (Fin (Module.finrank K V₀) → K) Q₀ ≤ PGO0 := by
      rintro σ ⟨g, hgOm, hproj⟩
      have hgGOV := PhaseC_HA.OmegaV_le_GOV Q₀ hgOm
      have hgGL := GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ hgGOV)
      refine ⟨⟨g, hgGL⟩, hgGOV, Equiv.ext fun P => ?_⟩
      induction P using Projectivization.ind with
      | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; change projPerm ⟨g, hgGL⟩ _ = _; rw [projPerm_mk ⟨g, hgGL⟩ v hv hne', hmk]
    have hlevi_scalar : ∀ (u₁ u₂ : Kˣ) (m₁ m₂ : V₀ ≃ₗ[K] V₀),
        (∀ x : V₀, Q (m₁ x).1 = Q x.1) → (∀ x : V₀, Q (m₂ x).1 = Q x.1) →
        projHom K V ⟨(mkLevi u₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
          projHom K V ⟨(mkLevi u₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ →
        ∃ t : Kˣ, t.1 ^ 2 = 1 ∧ (∀ v : V₀, m₂ v = t.1 • m₁ v) ∧ u₂ = t * u₁ := fun u₁ u₂ m₁ m₂ hm₁ hm₂ hEq => by
      have hk : (⟨(mkLevi u₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V)⁻¹ *
          ⟨(mkLevi u₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ ∈ (projHom K V).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hEq, inv_mul_cancel]
      rw [gammaL_ker_projHom_eq_scalars h2] at hk
      obtain ⟨t, ht⟩ := hk
      have hfun : ∀ v : V, mkLevi u₂ m₂ v = t.1 • mkLevi u₁ m₁ v := fun v => by
        have ha : (⟨(mkLevi u₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
            ⟨(mkLevi u₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ * scalarHom K V t := by rw [ht]; group
        have hb := Equiv.congr_fun (congrArg Subtype.val ha) v
        change mkLevi u₂ m₂ v = mkLevi u₁ m₁ (t.1 • v) at hb; rw [hb, map_smul]
      have ht2 : t.1 ^ 2 = 1 := by
        have hQss' : Q (s + s') = 1 := by
          rw [QuadraticMap.map_add Q, hQs, hQs', add_zero, zero_add, ← QuadraticMap.polarBilin_apply_apply, hBss']
        have h1 := hmkLevi_Q u₂ m₂ hm₂ (s + s')
        rw [hfun (s + s'), QuadraticMap.map_smul, smul_eq_mul, hmkLevi_Q u₁ m₁ hm₁ (s + s'), hQss', mul_one] at h1
        simpa [sq] using h1
      refine ⟨t, ht2, fun v => Subtype.ext (by have := hfun v.1; rwa [hmkLevi_V₀, hmkLevi_V₀] at this), Units.ext (by
        have h1 := hfun s; rw [hmkLevi_s, hmkLevi_s, smul_smul] at h1
        exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, Units.val_mul, h1, sub_self])).resolve_right hs0))⟩
    let φ_PGO : L_all →* PGO0 :=
      { toFun := fun π =>
          let m₀ := Classical.choose (Classical.choose_spec π.2)
          let hm₀Q := (Classical.choose_spec (Classical.choose_spec π.2)).1
          let L0 : (Fin (Module.finrank K V₀) → K) ≃ₗ[K] (Fin (Module.finrank K V₀) → K) := eV₀.symm.trans (m₀.trans eV₀)
          ⟨projHom K (Fin (Module.finrank K V₀) → K) ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩,
            ⟨⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩,
              ⟨L0, rfl, fun x => by
                have hL0x : L0 x = eV₀ (m₀ (eV₀.symm x)) := rfl
                simp only [Q₀, QuadraticMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                  Submodule.coe_subtype, hL0x, LinearEquiv.symm_apply_apply]
                exact hm₀Q (eV₀.symm x)⟩, rfl⟩⟩
        map_one' := by
          apply Subtype.ext
          let u1 := Classical.choose (L_all.one_mem); let m1 := Classical.choose (Classical.choose_spec (L_all.one_mem))
          obtain ⟨hm1Q, hm1p⟩ := Classical.choose_spec (Classical.choose_spec (L_all.one_mem))
          obtain ⟨t, -, htV, -⟩ := hlevi_scalar 1 u1 (LinearEquiv.refl K V₀) m1 (fun _ => rfl) hm1Q (by
            rw [hm1p, mkLevi_one]
            change projHom K V (1 : GammaL K V) = 1
            exact map_one _)
          ext P; induction P using Projectivization.ind with
          | h v hv =>
            rw [show projHom K (Fin (Module.finrank K V₀) → K)
                ((⟨(eV₀.symm.trans (m1.trans eV₀)).toEquiv,
                  GLV_le_GammaL K (Fin (Module.finrank K V₀) → K) ⟨eV₀.symm.trans (m1.trans eV₀), rfl⟩⟩ :
                  GammaL K (Fin (Module.finrank K V₀) → K))) (Projectivization.mk K v hv) =
                Projectivization.mk K (eV₀ (m1 (eV₀.symm v))) ((eV₀.symm.trans (m1.trans eV₀)).map_ne_zero_iff.2 hv) from projPerm_mk_general (K := K) (V := Fin (Module.finrank K V₀) → K) _ _ v hv]
            refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t, ?_⟩
            change t.1 • v = eV₀ (m1 (eV₀.symm v))
            rw [htV, LinearEquiv.refl_apply, map_smul, eV₀.apply_symm_apply]
        map_mul' := fun π₁ π₂ => by
          apply Subtype.ext
          let u₁ := Classical.choose π₁.2; let m₁ := Classical.choose (Classical.choose_spec π₁.2)
          obtain ⟨hm₁Q, hm₁p⟩ := Classical.choose_spec (Classical.choose_spec π₁.2)
          let u₂ := Classical.choose π₂.2; let m₂ := Classical.choose (Classical.choose_spec π₂.2)
          obtain ⟨hm₂Q, hm₂p⟩ := Classical.choose_spec (Classical.choose_spec π₂.2)
          let u₁₂ := Classical.choose (π₁ * π₂).2; let m₁₂ := Classical.choose (Classical.choose_spec (π₁ * π₂).2)
          obtain ⟨hm₁₂Q, hm₁₂p⟩ := Classical.choose_spec (Classical.choose_spec (π₁ * π₂).2)
          have hmul_p : projHom K V ⟨(mkLevi (u₁ * u₂) (m₂.trans m₁)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
              projHom K V ⟨(mkLevi u₁₂ m₁₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ := by
            rw [hm₁₂p]
            have hmul : mkLevi (u₁ * u₂) (m₂.trans m₁) = (mkLevi u₂ m₂).trans (mkLevi u₁ m₁) :=
              mkLevi_comp u₁ u₂ m₁ m₂
            have hEq : (⟨(mkLevi (u₁ * u₂) (m₂.trans m₁)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
                ⟨(mkLevi u₁ m₁).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ *
                ⟨(mkLevi u₂ m₂).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ :=
              Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hmul x)
            rw [hEq, map_mul, hm₁p, hm₂p]; rfl
          obtain ⟨t, -, htV, -⟩ := hlevi_scalar (u₁ * u₂) u₁₂ (m₂.trans m₁) m₁₂
            (fun x => by rw [LinearEquiv.trans_apply, hm₁Q, hm₂Q]) hm₁₂Q hmul_p
          ext P; induction P using Projectivization.ind with
          | h v hv =>
            change projPerm (K := K) (V := Fin (Module.finrank K V₀) → K)
                ⟨(eV₀.symm.trans (m₁₂.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩ (Projectivization.mk K v hv) =
              projPerm (K := K) (V := Fin (Module.finrank K V₀) → K)
                ⟨(eV₀.symm.trans (m₁.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩
                (projPerm (K := K) (V := Fin (Module.finrank K V₀) → K)
                  ⟨(eV₀.symm.trans (m₂.trans eV₀)).toEquiv, GLV_le_GammaL K _ ⟨_, rfl⟩⟩ (Projectivization.mk K v hv))
            rw [projPerm_mk_general (K := K) (V := Fin (Module.finrank K V₀) → K) (eV₀.symm.trans (m₂.trans eV₀)) _ v hv,
              projPerm_mk_general (K := K) (V := Fin (Module.finrank K V₀) → K) (eV₀.symm.trans (m₁.trans eV₀)) _ _ _,
              projPerm_mk_general (K := K) (V := Fin (Module.finrank K V₀) → K) (eV₀.symm.trans (m₁₂.trans eV₀)) _ v hv]
            refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t, ?_⟩
            simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
            change t.1 • eV₀ (m₁ (m₂ (eV₀.symm v))) = eV₀ (m₁₂ (eV₀.symm v))
            rw [htV, map_smul, LinearEquiv.trans_apply] }
    -- Layer 3 (`+2`): `L_all →* PGO0 ⧸ POm_sub` where `Nat.card (PGO0 ⧸ POm_sub) ≤ 4`!
    let POm_sub : Subgroup PGO0 := (POmega K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf PGO0
    let projGOV : GOV K (Fin (Module.finrank K V₀) → K) Q₀ →* PGO0 :=
      { toFun := fun g =>
          ⟨projHom K _ ⟨g.1, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ g.2)⟩,
            ⟨⟨g.1, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ g.2)⟩, g.2, rfl⟩⟩
        map_one' := Subtype.ext (by
          change projHom K (Fin (Module.finrank K V₀) → K) (1 : GammaL K (Fin (Module.finrank K V₀) → K)) = 1
          exact map_one _)
        map_mul' := fun a b => Subtype.ext (by
          change projHom K (Fin (Module.finrank K V₀) → K)
            ((⟨a.1, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ a.2)⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) *
             ⟨b.1, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ b.2)⟩) =
            projHom K _ (⟨a.1, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ a.2)⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) *
              projHom K _ ⟨b.1, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ b.2)⟩
          rw [map_mul]) }
    have hprojGOV_surj : Function.Surjective projGOV := fun ⟨σ, ⟨g, hgGL⟩, hgGOV, hσ⟩ =>
      ⟨⟨g, hgGOV⟩, Subtype.ext hσ⟩
    have hPOm_eq_map : POm_sub = ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀)).map projGOV := by
      ext ⟨σ, hσ⟩; simp only [POm_sub, Subgroup.mem_subgroupOf, Subgroup.mem_map]; constructor
      · rintro ⟨g, hgOm, hproj⟩
        refine ⟨⟨g, PhaseC_HA.OmegaV_le_GOV Q₀ hgOm⟩, hgOm, Subtype.ext (Equiv.ext fun P => ?_)⟩
        induction P using Projectivization.ind with
        | h v hv => obtain ⟨hne', hmk⟩ := hproj v hv; change projPerm ⟨g, _⟩ _ = _; rw [projPerm_mk ⟨g, _⟩ v hv hne', hmk]
      · rintro ⟨⟨g, hgGOV⟩, hgOm, hEq⟩
        have hσeq : projHom K _ ⟨g, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ hgGOV)⟩ = σ := congrArg Subtype.val hEq
        exact ⟨g, hgOm, fun v hv => ⟨GammaL_apply_ne_zero ⟨g, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ hgGOV)⟩ hv,
          (Equiv.congr_fun hσeq (Projectivization.mk K v hv)).symm.trans
            (projPerm_mk ⟨g, GLV_le_GammaL K _ (GOV_le_GLV K _ Q₀ hgGOV)⟩ v hv _)⟩⟩
    have hOm0_norm : ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀)).Normal :=
      (hPrimLit.classicalPolarTrans.2 p e (Module.finrank K V₀) Q₀ he (by omega) hQ₀_nd).2.2.2.1
    haveI : POm_sub.Normal := hPOm_eq_map ▸ Subgroup.Normal.map hOm0_norm projGOV hprojGOV_surj
    have hcard_Q4 : Nat.card (PGO0 ⧸ POm_sub) ≤ 4 := by
      let ψ : GOV K (Fin (Module.finrank K V₀) → K) Q₀ →* PGO0 ⧸ POm_sub := (QuotientGroup.mk' POm_sub).comp projGOV
      have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective POm_sub).comp hprojGOV_surj
      have hOm_le_ker : (OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀) ≤ ψ.ker := fun g hg => by
        rw [MonoidHom.mem_ker]
        dsimp only [ψ]
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hPOm_eq_map]
        exact Subgroup.mem_map_of_mem projGOV hg
      have hcard_ψ : Nat.card (PGO0 ⧸ POm_sub) = ψ.ker.index := by
        rw [← Subgroup.index_eq_card]
        exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv).symm
      have hle_idx : ψ.ker.index ≤ ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀)).index :=
        Nat.le_of_dvd (Subgroup.index_ne_zero_of_finite.bot_lt) (Subgroup.index_dvd_of_le hOm_le_ker)
      rw [hcard_ψ]; refine hle_idx.trans ?_
      have hpol := hPrimLit.classicalPolarTrans.2 p e (Module.finrank K V₀) Q₀ he (by omega) hQ₀_nd
      by_cases hp2 : p = 2
      · have hq : ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀)).index = 2 :=
          (hpol.2.2.2.2.1 hp2).1
        omega
      · have h1 := (hpol.2.2.2.2.2 hp2).1
        have h2' := (hpol.2.2.2.2.2 hp2).2.1
        have hmul_idx : ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀)).index =
            ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (SOV K (Fin (Module.finrank K V₀) → K) Q₀)).index *
            ((SOV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀)).index := by
          have hOm_le_SO : OmegaV K (Fin (Module.finrank K V₀) → K) Q₀ ≤ SOV K (Fin (Module.finrank K V₀) → K) Q₀ := by
            rw [OmegaV, Subgroup.commutator_le]
            intro a ha b hb
            rw [commutatorElement_def]
            exact (SOV K (Fin (Module.finrank K V₀) → K) Q₀).mul_mem
              ((SOV K (Fin (Module.finrank K V₀) → K) Q₀).mul_mem
                ((SOV K (Fin (Module.finrank K V₀) → K) Q₀).mul_mem ha hb)
                ((SOV K (Fin (Module.finrank K V₀) → K) Q₀).inv_mem ha))
              ((SOV K (Fin (Module.finrank K V₀) → K) Q₀).inv_mem hb)
          have hSO_le_GO : SOV K (Fin (Module.finrank K V₀) → K) Q₀ ≤ GOV K (Fin (Module.finrank K V₀) → K) Q₀ :=
            inf_le_left
          have hc1 := Subgroup.card_mul_index ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀))
          have hc2 := Subgroup.card_mul_index ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (SOV K (Fin (Module.finrank K V₀) → K) Q₀))
          have hc3 := Subgroup.card_mul_index ((SOV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀))
          have heq1 : Nat.card ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀)) =
              Nat.card (OmegaV K (Fin (Module.finrank K V₀) → K) Q₀) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hSO_le_GO (hOm_le_SO x.2)⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have heq2 : Nat.card ((OmegaV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (SOV K (Fin (Module.finrank K V₀) → K) Q₀)) =
              Nat.card (OmegaV K (Fin (Module.finrank K V₀) → K) Q₀) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hOm_le_SO x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have heq3 : Nat.card ((SOV K (Fin (Module.finrank K V₀) → K) Q₀).subgroupOf (GOV K (Fin (Module.finrank K V₀) → K) Q₀)) =
              Nat.card (SOV K (Fin (Module.finrank K V₀) → K) Q₀) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hSO_le_GO x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [heq1] at hc1; rw [heq2] at hc2; rw [heq3] at hc3
          have hpos : 0 < Nat.card (OmegaV K (Fin (Module.finrank K V₀) → K) Q₀) := Nat.card_pos
          nlinarith
        rw [hmul_idx, h1, h2']
    let φ_out : L_all →* PGO0 ⧸ POm_sub := (QuotientGroup.mk' POm_sub).comp φ_PGO
    suffices hker3 : GenOverLE A_sub (φ_out.ker.map L_all.subtype) 3 by
      exact genOverLE_of_hom_card_le_four φ_out hcard_Q4 hker3
    -- Layer 4 (`+2`): `K3 := φ_out.ker.map L_all.subtype →* POmega(Fin (Module.finrank K V₀) → K, Q₀)` (surjective onto simple!)
    set K3 := φ_out.ker.map L_all.subtype
    let φ_POm : K3 →* POmega K (Fin (Module.finrank K V₀) → K) Q₀ :=
      { toFun := fun π =>
          let πL : L_all := ⟨π.1, by obtain ⟨x, -, hx⟩ := π.2; rw [← hx]; exact x.2⟩
          ⟨(φ_PGO πL).1, by
            obtain ⟨x, hxker, hx⟩ := π.2
            have hx_eq : x = πL := Subtype.ext hx
            rw [← hx_eq]
            exact (QuotientGroup.eq_one_iff (φ_PGO x)).1 hxker⟩
        map_one' := Subtype.ext (by
          change (φ_PGO (1 : L_all)).1 = (1 : Perm (ℙ K (Fin (Module.finrank K V₀) → K)))
          rw [map_one]
          simp)
        map_mul' := fun a b => Subtype.ext (by
          have haL : a.1 ∈ L_all := by obtain ⟨x, -, hx⟩ := a.2; rw [← hx]; exact x.2
          have hbL : b.1 ∈ L_all := by obtain ⟨x, -, hx⟩ := b.2; rw [← hx]; exact x.2
          have habL : (a * b).1 ∈ L_all := by obtain ⟨x, -, hx⟩ := (a * b).2; rw [← hx]; exact x.2
          change (φ_PGO (⟨(a * b).1, habL⟩ : L_all)).1 =
            (φ_PGO (⟨a.1, haL⟩ : L_all)).1 * (φ_PGO (⟨b.1, hbL⟩ : L_all)).1
          rw [show (⟨(a * b).1, habL⟩ : L_all) = (⟨a.1, haL⟩ : L_all) * ⟨b.1, hbL⟩ from Subtype.ext rfl, map_mul]
          simp) }
    have hφ_POm_surj : Function.Surjective φ_POm := fun σ₀ => by
      obtain ⟨m₀, hm₀Q, hm₀Om, hm₀proj⟩ := hlift_V₀ σ₀
      let πH : H := mkH (mkLevi 1 m₀) hm₀Om
      have hπL : πH ∈ L_all := ⟨1, m₀, hm₀Q, rfl⟩
      have hPGO_eq : (φ_PGO ⟨πH, hπL⟩).1 = σ₀.1 := by
        set ur := Classical.choose hπL; set mr := Classical.choose (Classical.choose_spec hπL)
        obtain ⟨hmrQ, hmrp⟩ := Classical.choose_spec (Classical.choose_spec hπL)
        obtain ⟨t, -, htV, -⟩ := hlevi_scalar 1 ur m₀ mr hm₀Q hmrQ hmrp.symm
        rw [← hm₀proj]; ext P; induction P using Projectivization.ind with
        | h v hv =>
          change projHom K (Fin (Module.finrank K V₀) → K)
              ⟨(eV₀.symm.trans (mr.trans eV₀)).toEquiv, _⟩ (Projectivization.mk K v hv) =
            projHom K (Fin (Module.finrank K V₀) → K)
              ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, _⟩ (Projectivization.mk K v hv)
          rw [show projHom K (Fin (Module.finrank K V₀) → K)
              ⟨(eV₀.symm.trans (mr.trans eV₀)).toEquiv, _⟩ (Projectivization.mk K v hv) =
              Projectivization.mk K (eV₀ (mr (eV₀.symm v))) _ from
              projPerm_mk_general (K := K) (V := Fin (Module.finrank K V₀) → K) (eV₀.symm.trans (mr.trans eV₀)) _ v hv,
            show projHom K (Fin (Module.finrank K V₀) → K)
              ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv, _⟩ (Projectivization.mk K v hv) =
              Projectivization.mk K (eV₀ (m₀ (eV₀.symm v))) _ from
              projPerm_mk_general (K := K) (V := Fin (Module.finrank K V₀) → K) (eV₀.symm.trans (m₀.trans eV₀)) _ v hv]
          refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t, ?_⟩
          change t.1 • eV₀ (m₀ (eV₀.symm v)) = eV₀ (mr (eV₀.symm v))
          rw [htV, map_smul]
      have hπK3 : πH ∈ K3 := by
        refine ⟨⟨πH, hπL⟩, ?_, rfl⟩
        change QuotientGroup.mk (φ_PGO ⟨πH, hπL⟩) = 1
        rw [QuotientGroup.eq_one_iff]
        show (φ_PGO ⟨πH, hπL⟩).1 ∈ POmega K (Fin (Module.finrank K V₀) → K) Q₀
        rw [hPGO_eq]
        exact σ₀.2
      exact ⟨⟨πH, hπK3⟩, Subtype.ext hPGO_eq⟩
    suffices hker4 : GenOverLE A_sub (φ_POm.ker.map K3.subtype) 1 by
      exact genOverLE_of_hom_simple hPrimLit hsimpleV₀ φ_POm hφ_POm_surj hker4
    -- Layer 5 (`+1`): `K4 := φ_POm.ker.map K3.subtype` embeds injectively into cyclic `Kˣ`!
    set K4 := φ_POm.ker.map K3.subtype
    have hK4_torus : ∀ π : K4, ∃ μ : Kˣ,
        projHom K V ⟨(mkLevi μ (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = π.1.1 := fun π => by
      obtain ⟨π3, hker_p, hπeq⟩ := π.2
      have hπL : π3.1 ∈ L_all := by obtain ⟨x, -, hx⟩ := π3.2; rw [← hx]; exact x.2
      set u := Classical.choose hπL; set m₀ := Classical.choose (Classical.choose_spec hπL)
      obtain ⟨hm₀Q, hm₀p⟩ := Classical.choose_spec (Classical.choose_spec hπL)
      let L0 : (Fin (Module.finrank K V₀) → K) ≃ₗ[K] (Fin (Module.finrank K V₀) → K) := eV₀.symm.trans (m₀.trans eV₀)
      have hL0_ker : ⟨L0.toEquiv, GLV_le_GammaL K _ ⟨L0, rfl⟩⟩ ∈ (projHom K (Fin (Module.finrank K V₀) → K)).ker :=
        MonoidHom.mem_ker.2 (congrArg Subtype.val hker_p)
      rw [gammaL_ker_projHom_eq_scalars (by rw [Module.finrank_fin_fun]; omega)] at hL0_ker
      obtain ⟨t, ht⟩ := hL0_ker
      have hm₀_eq : ∀ v : V₀, m₀ v = t.1 • v := fun v => by
        have h1 := Equiv.congr_fun (congrArg Subtype.val ht) (eV₀ v)
        simp only [scalarHom_apply, Units.smul_def, L0, LinearEquiv.trans_apply, Equiv.trans_apply,
          LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply, ← map_smul] at h1
        exact (eV₀.injective h1).symm
      have ht2 : t.1 ^ 2 = 1 := by
        obtain ⟨a, b, -, hQa, hQb, hab⟩ := exists_hyp_pair_orth (Q.comp V₀.subtype) hQV₀_nd hV₀3
        have hQab : Q (a + b).1 = 1 := by
          have hQa' : Q ((a : V₀) : V) = 0 := hQa
          have hQb' : Q ((b : V₀) : V) = 0 := hQb
          have hab' : ((QuadraticMap.polarBilin Q) ((a : V₀) : V)) ((b : V₀) : V) = 1 := hab
          rw [Submodule.coe_add, QuadraticMap.map_add Q, hQa', hQb', add_zero, zero_add,
            ← QuadraticMap.polarBilin_apply_apply]
          exact hab'
        have h1 := hm₀Q (a + b); rw [hm₀_eq (a + b), Submodule.coe_smul, QuadraticMap.map_smul, smul_eq_mul, hQab, mul_one] at h1
        simpa [sq] using h1
      have ht_inv : t.1⁻¹ = t.1 := by field_simp [t.ne_zero]; exact ht2.symm
      refine ⟨t⁻¹ * u, ?_⟩
      have hπ3eq : ((π3 : K3) : Perm (ℙ K V)) = ((π.1 : H) : Perm (ℙ K V)) :=
        congrArg (fun x : H => (x : Perm (ℙ K V))) hπeq
      rw [← hπ3eq, ← hm₀p]
      ext P; induction P using Projectivization.ind with
      | h v hv =>
        rw [show projHom K V ((⟨(mkLevi (t⁻¹ * u) (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V)) (Projectivization.mk K v hv) =
            Projectivization.mk K ((mkLevi (t⁻¹ * u) (LinearEquiv.refl K V₀)) v) ((mkLevi (t⁻¹ * u) (LinearEquiv.refl K V₀)).map_ne_zero_iff.2 hv) from projPerm_mk_general (mkLevi (t⁻¹ * u) (LinearEquiv.refl K V₀)) _ v hv,
          show projHom K V ((⟨(mkLevi u m₀).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V)) (Projectivization.mk K v hv) =
            Projectivization.mk K ((mkLevi u m₀) v) ((mkLevi u m₀).map_ne_zero_iff.2 hv) from projPerm_mk_general (mkLevi u m₀) _ v hv]
        refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨t, ?_⟩
        change t.1 • (mkLevi u m₀) v = mkLevi (t⁻¹ * u) (LinearEquiv.refl K V₀) v
        obtain ⟨⟨hv1, hv2⟩, rfl⟩ := eHV.surjective v
        obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hv1
        have ht_sq : t.1 * t.1 = 1 := by rw [← sq]; exact ht2
        rw [mkLevi_apply, mkLevi_apply]
        rw [smul_add, smul_add]
        have hV : t.1 • (m₀ hv2).1 = hv2.1 := by
          rw [hm₀_eq hv2, Submodule.coe_smul, smul_smul, ht_sq, one_smul]
        have hs : t.1 • ((u.1 * a) • s) = (((t⁻¹ * u).1) * a) • s := by
          rw [Units.val_mul, Units.val_inv_eq_inv_val, ht_inv, smul_smul]
          congr 1; ring
        have hs' : t.1 • ((u.1⁻¹ * b) • s') = (((t⁻¹ * u).1)⁻¹ * b) • s' := by
          rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv, smul_smul]
          congr 1; ring
        rw [hs, hs', hV, LinearEquiv.refl_apply]
    have hμ_uniq : ∀ (μ₁ μ₂ : Kˣ),
        projHom K V ⟨(mkLevi μ₁ (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
          projHom K V ⟨(mkLevi μ₂ (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ →
        μ₁ = μ₂ := fun μ₁ μ₂ hEq => by
      obtain ⟨t, -, htV, hlam⟩ := hlevi_scalar μ₁ μ₂ (LinearEquiv.refl K V₀) (LinearEquiv.refl K V₀)
        (fun _ => rfl) (fun _ => rfl) hEq
      have ht1 : t = 1 := by
        have h1 := htV v₀
        simp only [LinearEquiv.refl_apply] at h1
        have h2 : (t.1 : K) • v₀ = (1 : K) • v₀ := by
          rw [one_smul]
          exact h1.symm
        exact Units.ext (smul_left_injective K hv₀_ne h2)
      rw [hlam, ht1, one_mul]
    let φ_tor : K4 →* Kˣ :=
      { toFun := fun π => Classical.choose (hK4_torus π)
        map_one' := hμ_uniq _ 1 ((Classical.choose_spec (hK4_torus 1)).trans (by
          ext P; induction P using Projectivization.ind with
          | h v hv =>
            rw [show projHom K V ((⟨(mkLevi 1 (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi 1 (LinearEquiv.refl K V₀), rfl⟩⟩ : GammaL K V)) (Projectivization.mk K v hv) =
                Projectivization.mk K ((mkLevi 1 (LinearEquiv.refl K V₀)) v) ((mkLevi 1 (LinearEquiv.refl K V₀)).map_ne_zero_iff.2 hv) from projPerm_mk' _ _ v hv]
            rw [mkLevi_one]
            exact mk_congr _ _ rfl))
        map_mul' := fun π₁ π₂ => hμ_uniq _ _ ((Classical.choose_spec (hK4_torus (π₁ * π₂))).trans (by
          have hmul : mkLevi (Classical.choose (hK4_torus π₁) * Classical.choose (hK4_torus π₂)) (LinearEquiv.refl K V₀) =
              (mkLevi (Classical.choose (hK4_torus π₂)) (LinearEquiv.refl K V₀)).trans
                (mkLevi (Classical.choose (hK4_torus π₁)) (LinearEquiv.refl K V₀)) := by
            have hcomp := mkLevi_comp (Classical.choose (hK4_torus π₁)) (Classical.choose (hK4_torus π₂))
              (LinearEquiv.refl K V₀) (LinearEquiv.refl K V₀)
            simpa using hcomp
          have hEq : (⟨(mkLevi (Classical.choose (hK4_torus π₁) * Classical.choose (hK4_torus π₂))
                (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ : GammaL K V) =
              ⟨(mkLevi (Classical.choose (hK4_torus π₁)) (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ *
              ⟨(mkLevi (Classical.choose (hK4_torus π₂)) (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ :=
            Subtype.ext (Equiv.ext fun x => LinearEquiv.congr_fun hmul x)
          rw [hEq, map_mul, Classical.choose_spec (hK4_torus π₁), Classical.choose_spec (hK4_torus π₂)]; rfl)) }
    have hker_tor : φ_tor.ker.map K4.subtype ≤ A_sub := by
      rintro π ⟨π4, hker_t, rfl⟩
      have h1 : Classical.choose (hK4_torus π4) = 1 := hker_t
      have hπ1 : π4.1 = 1 := Subtype.ext (by
        rw [← Classical.choose_spec (hK4_torus π4), h1]
        ext P; induction P using Projectivization.ind with
        | h v hv =>
          rw [show projHom K V ((⟨(mkLevi 1 (LinearEquiv.refl K V₀)).toEquiv, GLV_le_GammaL K V ⟨mkLevi 1 (LinearEquiv.refl K V₀), rfl⟩⟩ : GammaL K V)) (Projectivization.mk K v hv) =
              Projectivization.mk K ((mkLevi 1 (LinearEquiv.refl K V₀)) v) ((mkLevi 1 (LinearEquiv.refl K V₀)).map_ne_zero_iff.2 hv) from projPerm_mk' _ _ v hv]
          rw [mkLevi_one]
          exact mk_congr _ _ rfl)
      have hπ1' : (K4.subtype π4 : H) = 1 := hπ1
      rw [hπ1']; exact A_sub.one_mem
    exact genOverLE_of_hom_cyclic φ_tor (genOverLE_of_le hker_tor)
  -- Step 4: Incidence equivalence via `nk_orth_inc_iff`
  have hinc_iff := nk_orth_inc_iff hPrimLit he hd24 hk1 h4k10 hQ hPOm hH_le hΩ_sub htransΩ W₀ s hs0 hQs hW0_s s₀ rfl
  -- Step 5: Point separation on `SingPtsO Q` (transitivity on `S` + `E_e0` + `POmega(V₀)`)!
  have hpt_sep : ∀ P₁ P₂ : {P : ℙ K V // P ∈ SingPtsO Q},
      (∀ W : {W : SubspaceK K V k // W ∈ Ω_sub},
        (∀ u ∈ W.1.1, B P₁.1.rep u = 0) ↔ (∀ u ∈ W.1.1, B P₂.1.rep u = 0)) → P₁ = P₂ := by
    intro P₁ P₂ hEq; by_contra hneP
    obtain ⟨g0, hg0Om, hg0eq⟩ := (hPrimLit.classicalPolarTrans.2 p e d Q he (by omega) hQ).1
      P₁.1.rep s P₁.1.rep_ne_zero hs0 P₁.2 hQs
    obtain ⟨L0, hL0eq, hL0Q⟩ := PhaseC_HA.OmegaV_le_GOV Q hg0Om
    have hL0Om : L0.toEquiv ∈ OmegaV K V Q := hL0eq ▸ hg0Om
    have hL0B : ∀ x y : V, B (L0 x) (L0 y) = B x y := fun x y => by
      simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hL0Q]
    have hL0P₁ : L0 P₁.1.rep = s := (Equiv.congr_fun hL0eq P₁.1.rep).symm.trans hg0eq
    let π₀ : H := mkH L0 hL0Om
    have hπ₀P₁ : π₀.1 P₁.1 = s₀.1 := by
      change projPerm (K := K) (V := V) ⟨L0.toEquiv, GLV_le_GammaL K V ⟨L0, rfl⟩⟩ P₁.1 = _
      conv_lhs => rw [← Projectivization.mk_rep P₁.1]
      rw [projPerm_mk' L0 (GLV_le_GammaL K V ⟨L0, rfl⟩) P₁.1.rep P₁.1.rep_ne_zero]
      simp [hL0P₁, s₀, s₀P]
    let q₂ : V := L0 P₂.1.rep
    have hq₂_ne : q₂ ≠ 0 := L0.map_ne_zero_iff.2 P₂.1.rep_ne_zero
    have hq₂_Q : Q q₂ = 0 := (hL0Q P₂.1.rep).trans P₂.2
    have hq₂_not_s : q₂ ∉ K ∙ s := fun hm => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm
      have ha0 : a ≠ 0 := fun h0 => hq₂_ne (by rw [← ha, h0, zero_smul])
      have hP₂ : π₀.1 P₂.1 = s₀.1 := by
        change projPerm (K := K) (V := V) ⟨L0.toEquiv, GLV_le_GammaL K V ⟨L0, rfl⟩⟩ P₂.1 = _
        conv_lhs => rw [← Projectivization.mk_rep P₂.1]
        rw [projPerm_mk' L0 (GLV_le_GammaL K V ⟨L0, rfl⟩) P₂.1.rep P₂.1.rep_ne_zero]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 a ha0, ha⟩
      exact hneP (Subtype.ext (π₀.1.injective (hπ₀P₁.trans hP₂.symm)))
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
        rw [hcs, LinearMap.BilinForm.smul_left] at h2'
        rw [← hL0B, hL0P₁]; exact (mul_eq_zero.1 h2').resolve_left cs.ne_zero
      have hP₂W' := (hEq W').1 hP₁W'
      have hu' : L0.symm u ∈ W'.1.1 := by
        have : actH π₀ W'.1 = actH π W₀.1 := by dsimp [W']; rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel_left]
        rw [← this, show (actH π₀ W'.1).1 = gammaMapSubspace _ W'.1.1 from subspaceActHom_apply h2 k _ W'.1,
          mem_gammaMapSubspace] at hu
        exact hu
      have := hP₂W' (L0.symm u) hu'
      rw [← hL0B, L0.apply_symm_apply] at this; exact this
    by_cases h1 : ∀ u ∈ W₀.1.1, B q₂ u = 0
    · by_cases hsq : B s q₂ = 0
      · -- Case 3: `q₂ = a•s + vq` with `vq ∈ V₀` nonzero singular; move `w₁ ∈ Sing(V₀) \ u0^⊥` to `c • vq` via `POmega(V₀)`!
        obtain ⟨⟨hqH, vq⟩, hq_eq⟩ := eHV.surjective q₂
        obtain ⟨⟨a, b⟩, rfl⟩ := eH₂.surjective hqH
        have hq_exp : q₂ = a • s + b • s' + vq.1 := by rw [← hq_eq]; simp [eHV, eH₂]
        have hb0 : b = 0 := by have := hsq; rw [hq_exp] at this; simp [hBss, hBss', vq.2.1] at this; exact this
        have hvq_ne : vq ≠ 0 := fun h0 => hq₂_not_s (by
          rw [hq_exp, hb0, h0, zero_smul, add_zero, Submodule.coe_zero, add_zero]
          exact Submodule.mem_span_singleton.2 ⟨a, rfl⟩)
        have hvq_Q : Q vq.1 = 0 := by
          have hthis : Q (a • s) = 0 := by rw [QuadraticMap.map_smul, hQs, smul_zero]
          have hthis2 : Q (a • s + vq.1) = Q (a • s) + Q vq.1 := by
            rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
              show ((QuadraticMap.polarBilin Q) (a • s)) vq.1 = 0 by
                rw [LinearMap.BilinForm.smul_left, show ((QuadraticMap.polarBilin Q) s) vq.1 = 0 from vq.2.1, mul_zero],
              add_zero]
          have hq := hq₂_Q
          rw [hq_exp, hb0, zero_smul, add_zero, hthis2, hthis, zero_add] at hq
          exact hq
        obtain ⟨za, zb, -, hQza, hQzb, hzab⟩ := exists_hyp_pair_orth (Q.comp V₀.subtype) hQV₀_nd hV₀3
        obtain ⟨w₁, hw₁_Q, hw₁_nu⟩ : ∃ w₁ : V₀, Q w₁.1 = 0 ∧ B w₁.1 u0 ≠ 0 := by
          by_contra hall; push Not at hall
          have hAll : ∀ z : V₀, B z.1 u0 = 0 := fun z => by
            have hz : z ∈ Submodule.span K {v : V₀ | (Q.comp V₀.subtype) v = 0} := by
              rw [span_sing_eq_top_of_hyp_orth (Q.comp V₀.subtype) za zb hQza hQzb hzab]; trivial
            refine Submodule.span_induction (p := fun z _ => B z.1 u0 = 0)
              (fun v hv => hall v hv) (by simp)
              (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun c _ _ ha => by simp [ha]) hz
          exact hu0_ne (congrArg Subtype.val (hQV₀_nd.1 ⟨u0, hW0_le_V₀ (bW0 ⟨0, hW0_pos⟩).2⟩ fun y => (hSym y.1 u0).1 (hAll y)))
        have hw₁_ne : w₁ ≠ 0 := fun h0 => hw₁_nu (by rw [h0, Submodule.coe_zero, map_zero]; rfl)
        obtain ⟨gm, hgmOm, hgm_eq⟩ := htransV₀ (eV₀ w₁) (eV₀ vq)
          (fun h => hw₁_ne (eV₀.injective (h.trans (map_zero eV₀).symm)))
          (fun h => hvq_ne (eV₀.injective (h.trans (map_zero eV₀).symm)))
          (by simpa [Q₀] using hw₁_Q) (by simpa [Q₀] using hvq_Q)
        letI : Nontrivial (Fin (Module.finrank K V₀) → K) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
        let σ₀ : POmega K (Fin (Module.finrank K V₀) → K) Q₀ :=
          ⟨projHom K (Fin (Module.finrank K V₀) → K) ⟨gm, GLV_le_GammaL K _ (OmegaV_le_GLV K _ Q₀ (hgmOm))⟩,
            ⟨gm, hgmOm, fun v hv =>
              ⟨GammaL_apply_ne_zero (⟨gm, GLV_le_GammaL K _ (OmegaV_le_GLV K _ Q₀ (hgmOm))⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) hv,
                projPerm_mk (⟨gm, GLV_le_GammaL K _ (OmegaV_le_GLV K _ Q₀ (hgmOm))⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) v hv
                  (GammaL_apply_ne_zero (⟨gm, GLV_le_GammaL K _ (OmegaV_le_GLV K _ Q₀ (hgmOm))⟩ : GammaL K (Fin (Module.finrank K V₀) → K)) hv)⟩⟩⟩
        obtain ⟨m₀, hm₀Q, hm₀Om, hm₀proj⟩ := hlift_V₀ σ₀
        have hP := Equiv.congr_fun hm₀proj (Projectivization.mk K (eV₀ w₁) (fun h => hw₁_ne (eV₀.injective (h.trans (map_zero eV₀).symm))))
        change projPerm (K := K) (V := Fin (Module.finrank K V₀) → K)
          ⟨(eV₀.symm.trans (m₀.trans eV₀)).toEquiv,
            GLV_le_GammaL K (Fin (Module.finrank K V₀) → K) ⟨eV₀.symm.trans (m₀.trans eV₀), rfl⟩⟩ _ =
          projPerm (K := K) (V := Fin (Module.finrank K V₀) → K)
            ⟨gm, GLV_le_GammaL K (Fin (Module.finrank K V₀) → K) (OmegaV_le_GLV K (Fin (Module.finrank K V₀) → K) Q₀ (hgmOm))⟩ _ at hP
        have hvw : eV₀ w₁ ≠ 0 := fun h => hw₁_ne (eV₀.injective (h.trans (map_zero eV₀).symm))
        rw [projPerm_mk_general (K := K) (V := Fin (Module.finrank K V₀) → K) (eV₀.symm.trans (m₀.trans eV₀))
              _ (eV₀ w₁) hvw,
            projPerm_mk (⟨gm, GLV_le_GammaL K (Fin (Module.finrank K V₀) → K) (OmegaV_le_GLV K (Fin (Module.finrank K V₀) → K) Q₀ (hgmOm))⟩ : GammaL K (Fin (Module.finrank K V₀) → K))
              (eV₀ w₁) hvw (GammaL_apply_ne_zero _ hvw)] at hP
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hP
        have hmw₁ : (m₀ w₁).1 = c.1 • vq.1 := by
          have h1' := congrArg (fun x => eV₀.symm x) hc
          simp only [map_smul, Units.smul_def, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
            LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hgm_eq] at h1'
          exact congrArg Subtype.val h1'.symm
        have hπ_s : (mkH (mkLevi 1 m₀) hm₀Om).1 s₀.1 = s₀.1 := by
          change projPerm (K := K) (V := V) ⟨(mkLevi 1 m₀).toEquiv, GLV_le_GammaL K V ⟨mkLevi 1 m₀, rfl⟩⟩ s₀.1 = s₀.1
          rw [show s₀.1 = Projectivization.mk K s hs0 from rfl,
            projPerm_mk' (mkLevi 1 m₀) (GLV_le_GammaL K V ⟨mkLevi 1 m₀, rfl⟩) s hs0]
          simp [hmkLevi_s]
        have hu_in : mkLevi 1 m₀ u0 ∈ (actH (mkH (mkLevi 1 m₀) hm₀Om) W₀.1).1 := by
          rw [show (actH (mkH (mkLevi 1 m₀) hm₀Om) W₀.1).1 = gammaMapSubspace _ W₀.1.1 from subspaceActHom_apply h2 k _ W₀.1,
            mem_gammaMapSubspace]
          change (mkLevi 1 m₀).symm (mkLevi 1 m₀ u0) ∈ W₀.1.1
          rw [(mkLevi 1 m₀).symm_apply_apply]; exact (bW0 ⟨0, hW0_pos⟩).2
        have h0 := hq₂_all (mkH (mkLevi 1 m₀) hm₀Om) hπ_s (mkLevi 1 m₀ u0) hu_in
        have hq₂_eq' : q₂ = mkLevi 1 m₀ (a • s + c.1⁻¹ • w₁.1) := by
          have harg : a • s + c.1⁻¹ • w₁.1 = eHV (eH₂ (a, 0), c.1⁻¹ • w₁) := by
            rw [eHV_eH₂_apply]; simp
          rw [hq_exp, hb0, zero_smul, add_zero, harg, mkLevi_apply]
          simp only [Units.val_one, one_mul, inv_one, zero_mul, zero_smul, add_zero, map_smul, Submodule.coe_smul,
            hmw₁, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
        have hLB : ∀ x y : V, B (mkLevi 1 m₀ x) (mkLevi 1 m₀ y) = B x y := fun x y => by
          simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hmkLevi_Q 1 m₀ hm₀Q]
        have hBexp : B (a • s + c.1⁻¹ • w₁.1) u0 = a * B s u0 + c.1⁻¹ * B w₁.1 u0 := by
          rw [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_left]
        rw [hq₂_eq', hLB, hBexp,
          show B s u0 = 0 from hBcomm s u0 ▸ hs_W0 u0 (bW0 ⟨0, hW0_pos⟩).2, mul_zero, zero_add] at h0
        exact hw₁_nu ((mul_eq_zero.1 h0).resolve_left (inv_ne_zero c.ne_zero))
      · -- Case 2: `B s q₂ ≠ 0`, `E_e0 u0 = u0 + s ∈ W₁ = actH (mkH E_e0) W₀`!
        have hE_s : (mkH E_e0 hE_e0_Om).1 s₀.1 = s₀.1 := by
          change projPerm (K := K) (V := V) ⟨E_e0.toEquiv, hE_e0_GL⟩ s₀.1 = s₀.1
          rw [show s₀.1 = Projectivization.mk K s hs0 from rfl, projPerm_mk' E_e0 hE_e0_GL s hs0]
          have : E_e0 s = s := by
            rw [orthEichler_apply_perp Q s e0.1 hQs e0.2.1 hBss, e0.2.1, zero_smul, add_zero]
          simp [this]
        have hu_in : u0 + s ∈ (actH (mkH E_e0 hE_e0_Om) W₀.1).1 := by
          have h1' : E_e0 u0 = u0 + s := by
            rw [orthEichler_apply_perp Q s e0.1 hQs e0.2.1 (hW0_s u0 (bW0 ⟨0, hW0_pos⟩).2), hBe0u0, one_smul]
          rw [show (actH (mkH E_e0 hE_e0_Om) W₀.1).1 = gammaMapSubspace _ W₀.1.1 from subspaceActHom_apply h2 k _ W₀.1,
            mem_gammaMapSubspace, ← h1']
          change E_e0.symm (E_e0 u0) ∈ W₀.1.1; rw [E_e0.symm_apply_apply]; exact (bW0 ⟨0, hW0_pos⟩).2
        have h0 := hq₂_all (mkH E_e0 hE_e0_Om) hE_s (u0 + s) hu_in
        rw [map_add, h1 u0 (bW0 ⟨0, hW0_pos⟩).2, zero_add] at h0
        exact hsq ((hSym q₂ s).1 h0)
    · push Not at h1; obtain ⟨u, huW, hqu⟩ := h1
      exact hqu (hq₂_all 1 rfl u (by simpa using huW))
  -- Step 6: Block separation via `nk_orth_block_sep`
  have hblk_sep := nk_orth_block_sep he hd24 hk1 h4k10 hQ (Ω_sub := Ω_sub)
  exact ⟨s₀, W₁, hW₁_ne, hstab_s0, hgen7, hinc_iff, hpt_sep, hblk_sep⟩

end G4NKGenOrth

end GaloisGroups.E2E.Primitive
