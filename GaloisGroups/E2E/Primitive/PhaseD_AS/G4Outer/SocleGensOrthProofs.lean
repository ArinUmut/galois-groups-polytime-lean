import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.SocleGensProofs

/-!
# Soundness and Lifting of `g4SocleGensM?` for `.orth` and Assembly (`PhaseD_AS.G4Outer.SocleGensOrthProofs`)

Proves `g4SocleGensM?_orth`, `g4_su_sigma_eq`, `g4SocleGensM?_spec`,
`g4LiftGens?_spec`, and `g4LiftGens?_eq_gal`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped LinearAlgebra.Projectivization

noncomputable section

private lemma orthEichler_projHom_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (Q : QuadraticForm K V) (s : V) (hs : Q s = 0)
    (hsw : QuadraticMap.polarBilin Q s (0 : V) = 0) :
    projHom K V ⟨(orthEichler Q s (0 : V) hs hsw).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = 1 := by
  ext P; induction P using Projectivization.ind with
  | h u' hu' =>
    rw [Perm.one_apply]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ hu').2 ⟨1, by
      rw [one_smul]
      change u' = u' + (QuadraticMap.polarBilin Q u' (0 : V) - Q (0 : V) * _) • s - _ • (0 : V)
      simp⟩

private lemma orthEichler_projHom_congr {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (Q : QuadraticForm K V) (s : V) (hs : Q s = 0) {w₁ w₂ : V}
    (hw : w₁ = w₂)
    (h1 : QuadraticMap.polarBilin Q s w₁ = 0) (h2 : QuadraticMap.polarBilin Q s w₂ = 0) :
    projHom K V ⟨(orthEichler Q s w₁ hs h1).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
    projHom K V ⟨(orthEichler Q s w₂ hs h2).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ := by
  subst hw; rfl

private lemma orthEichler_projHom_mul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (Q : QuadraticForm K V) (s : V) (hs : Q s = 0) (w₁ w₂ : V)
    (h1 : QuadraticMap.polarBilin Q s w₁ = 0) (h2 : QuadraticMap.polarBilin Q s w₂ = 0)
    (h12 : QuadraticMap.polarBilin Q s (w₁ + w₂) = 0) :
    projHom K V ⟨(orthEichler Q s (w₁ + w₂) hs h12).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
    projHom K V ⟨(orthEichler Q s w₁ hs h1).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ *
    projHom K V ⟨(orthEichler Q s w₂ hs h2).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ := by
  rw [← (projHom K V).map_mul]
  congr 1; apply Subtype.ext
  exact (orthEichler_comp Q s w₁ w₂ hs h1 h2).symm

private lemma orthEichler_projHom_neg {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (Q : QuadraticForm K V) (s : V) (hs : Q s = 0) (w : V)
    (hw : QuadraticMap.polarBilin Q s w = 0)
    (hnw : QuadraticMap.polarBilin Q s (-w) = 0) :
    projHom K V ⟨(orthEichler Q s (-w) hs hnw).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
    (projHom K V ⟨(orthEichler Q s w hs hw).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩)⁻¹ := by
  rw [← (projHom K V).map_inv]
  congr 1; apply Subtype.ext; apply Equiv.ext; intro v
  have hinv : (orthEichler Q s (-w) hs hnw).toEquiv = (orthEichler Q s w hs hw).toEquiv⁻¹ := by
    apply Equiv.ext; intro z
    apply Equiv.injective (orthEichler Q s w hs hw).toEquiv
    rw [perm_apply_inv_self, ← Equiv.Perm.mul_apply, orthEichler_comp]
    simp only [add_neg_cancel, LinearEquiv.coe_toEquiv]
    change z + (QuadraticMap.polarBilin Q z (0 : V) - Q (0 : V) * QuadraticMap.polarBilin Q z s) • s -
      QuadraticMap.polarBilin Q z s • (0 : V) = z
    simp
  exact congrFun (congrArg DFunLike.coe hinv) v

private lemma g4_orth_eichler_mem {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    (Q : QuadraticForm (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hQ : Q = quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat)
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hSing_iff : ∀ P : Fin D.N_pg, Q (G.ιPG P).rep = 0 ↔ P.1 < M)
    (gensM : List (Perm (Fin M)))
    (hvs_sing : ∀ s : Fin M, Q (fun k => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩) = 0)
    (hgen_mem : ∀ (s : Fin M) (u : Fin D.d → Fin D.q) (μ : Fin D.q)
      (hu : u ∈ ffOrthPerpGens D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩))
      (hμ : μ ∈ ffFpBasis D.p D.ops (List.finRange D.q))
      (hsw : QuadraticMap.polarBilin Q (fun k => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩)
        (G.eF ⟨μ⟩ • fun k => G.eF ⟨u k⟩) = 0),
      ∃ σm ∈ genGroup gensM, MatchesOnS G (projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
        ⟨(orthEichler Q _ _ (hvs_sing s) hsw).toEquiv, GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) σm)
    (s' w' : Fin D.d → GaloisField D.p D.e) (hs0 : s' ≠ 0) (hQs' : Q s' = 0)
    (hsw' : QuadraticMap.polarBilin Q s' w' = 0) :
    ∃ σm ∈ genGroup gensM, MatchesOnS G (projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
      ⟨(orthEichler Q s' w' hQs' hsw').toEquiv, GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) σm := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  let fpB := ffFpBasis D.p D.ops (List.finRange D.q)
  have hS_sing : ∀ (v : V) (hv0 : v ≠ 0), Q v = 0 → ∃ s : Fin M,
      G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K v hv0 := fun v hv0 hQv => by
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv0)
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv0).1
      ((Projectivization.mk_rep (G.ιPG P)).trans hP)
    have hQP : Q (G.ιPG P).rep = 0 := by
      rw [← hα]
      change Q ((α : K) • v) = 0
      rw [QuadraticMap.map_smul, smul_eq_mul, hQv, mul_zero]
    exact ⟨⟨P.1, (hSing_iff P).1 hQP⟩, by rw [← hP]⟩
  obtain ⟨s, α, hs_eq⟩ := g4_normalize_sing G (fun v => Q v = 0) hS_sing hs0 hQs'
  let vs : V := fun k => eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩
  let w'' : V := (α : K) • w'
  have hsw'' : QuadraticMap.polarBilin Q vs w'' = 0 := by
    have hs' : QuadraticMap.polarBilin Q ((α : K) • vs) w' = 0 := by rwa [← hs_eq]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hs'
    rw [map_smul, smul_eq_mul, hs'.resolve_left α.ne_zero, mul_zero]
  have heq_orth : (orthEichler Q s' w' hQs' hsw').toEquiv =
      (orthEichler Q vs w'' (hvs_sing s) hsw'').toEquiv := by
    apply Equiv.ext; intro x; simp only [LinearEquiv.coe_toEquiv]
    change x + (QuadraticMap.polarBilin Q x w' - Q w' * QuadraticMap.polarBilin Q x s') • s' -
        QuadraticMap.polarBilin Q x s' • w' =
      x + (QuadraticMap.polarBilin Q x w'' - Q w'' * QuadraticMap.polarBilin Q x vs) • vs -
        QuadraticMap.polarBilin Q x vs • w''
    rw [hs_eq]; dsimp only [w'']
    rw [map_smul, map_smul, QuadraticMap.map_smul]
    simp only [smul_eq_mul, smul_smul]
    congr 1
    · congr 1; congr 1; ring
    · congr 1; ring
  have hperp := ffOrthPerpGens_spec G Q hQ hQnd (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)
    (coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).1
  have hw''_span := hperp.2.2 w'' hsw''
  have h_span_mem : ∀ x ∈ Submodule.span K ((fun u k => eF ⟨u k⟩) ''
      {u | u ∈ ffOrthPerpGens D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)}),
      ∃ (hx : QuadraticMap.polarBilin Q vs x = 0), ∀ c : K,
        ∃ σc ∈ genGroup gensM, MatchesOnS G (projHom K V ⟨(orthEichler Q vs (c • x) (hvs_sing s)
          (by rw [map_smul, smul_eq_mul, hx, mul_zero])).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩) σc := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hu =>
      rcases hu with ⟨u, hu, rfl⟩
      have hxu : QuadraticMap.polarBilin Q vs (fun k => eF ⟨u k⟩) = 0 := hperp.2.1 u hu
      refine ⟨hxu, fun c => ?_⟩
      have hc_cl := g4_addSubgroup_closure_eq_top G fpB rfl c
      have h_add : ∀ y ∈ AddSubgroup.closure ((fun b : Fin D.q => G.eF ⟨b⟩) '' {b | b ∈ fpB}),
          ∃ σy ∈ genGroup gensM, MatchesOnS G (projHom K V ⟨(orthEichler Q vs (y • fun k => eF ⟨u k⟩) (hvs_sing s)
            (by rw [map_smul, smul_eq_mul, hxu, mul_zero])).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩) σy := by
        intro y hy
        induction hy using AddSubgroup.closure_induction with
        | mem _ hmy =>
          rcases hmy with ⟨μ, hμ, rfl⟩
          exact hgen_mem s u μ hu hμ (by rw [map_smul, smul_eq_mul, hxu, mul_zero])
        | zero =>
          refine ⟨1, (genGroup gensM).one_mem, ?_⟩
          rw [orthEichler_projHom_congr Q vs (hvs_sing s) (zero_smul K (fun k => eF ⟨u k⟩))
            (by rw [map_smul, smul_eq_mul, hxu, mul_zero]) (map_zero _),
            orthEichler_projHom_zero Q vs (hvs_sing s) (map_zero _)]
          exact matchesOnS_one G
        | add y1 y2 _ _ hy1 hy2 =>
          obtain ⟨σ1, hσ1, hm1⟩ := hy1; obtain ⟨σ2, hσ2', hm2⟩ := hy2
          refine ⟨σ1 * σ2, (genGroup gensM).mul_mem hσ1 hσ2', ?_⟩
          have hm12 := matchesOnS_mul G hm1 hm2
          have h12 : QuadraticMap.polarBilin Q vs (y1 • (fun k => eF ⟨u k⟩) + y2 • (fun k => eF ⟨u k⟩)) = 0 := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxu, mul_zero, mul_zero, add_zero]
          rw [orthEichler_projHom_congr Q vs (hvs_sing s) (add_smul y1 y2 (fun k => eF ⟨u k⟩))
            (by rw [map_smul, smul_eq_mul, hxu, mul_zero]) h12,
            orthEichler_projHom_mul Q vs (hvs_sing s) (y1 • (fun k => eF ⟨u k⟩)) (y2 • (fun k => eF ⟨u k⟩))]
          exact hm12
        | neg y1 _ hy1 =>
          obtain ⟨σ1, hσ1, hm1⟩ := hy1
          refine ⟨σ1⁻¹, (genGroup gensM).inv_mem hσ1, ?_⟩
          have hm1inv := matchesOnS_inv G hm1
          have hnw : QuadraticMap.polarBilin Q vs (-(y1 • (fun k => eF ⟨u k⟩))) = 0 := by
            rw [map_neg, map_smul, smul_eq_mul, hxu, mul_zero, neg_zero]
          rw [orthEichler_projHom_congr Q vs (hvs_sing s) (neg_smul y1 (fun k => eF ⟨u k⟩))
            (by rw [map_smul, smul_eq_mul, hxu, mul_zero]) hnw,
            orthEichler_projHom_neg Q vs (hvs_sing s) (y1 • (fun k => eF ⟨u k⟩))]
          exact hm1inv
      exact h_add c hc_cl
    | zero =>
      refine ⟨map_zero _, fun c => ⟨1, (genGroup gensM).one_mem, ?_⟩⟩
      rw [orthEichler_projHom_congr Q vs (hvs_sing s) (smul_zero c)
        (by rw [map_smul, smul_eq_mul, map_zero, mul_zero]) (map_zero _),
        orthEichler_projHom_zero Q vs (hvs_sing s) (map_zero _)]
      exact matchesOnS_one G
    | add x y _ _ ihx ihy =>
      obtain ⟨hx0, ihx'⟩ := ihx; obtain ⟨hy0, ihy'⟩ := ihy
      refine ⟨by rw [map_add, hx0, hy0, add_zero], fun c => ?_⟩
      obtain ⟨σ1, hσ1, hm1⟩ := ihx' c; obtain ⟨σ2, hσ2', hm2⟩ := ihy' c
      refine ⟨σ1 * σ2, (genGroup gensM).mul_mem hσ1 hσ2', ?_⟩
      have h12 : QuadraticMap.polarBilin Q vs (c • x + c • y) = 0 := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx0, hy0, mul_zero, add_zero]
      rw [orthEichler_projHom_congr Q vs (hvs_sing s) (smul_add c x y)
        (by rw [map_smul, smul_eq_mul, map_add, hx0, hy0, add_zero, mul_zero]) h12,
        orthEichler_projHom_mul Q vs (hvs_sing s) (c • x) (c • y)
          (by rw [map_smul, smul_eq_mul, hx0, mul_zero])
          (by rw [map_smul, smul_eq_mul, hy0, mul_zero]) h12]
      exact matchesOnS_mul G hm1 hm2
    | smul a x _ ihx =>
      obtain ⟨hx0, ihx'⟩ := ihx
      refine ⟨by rw [map_smul, smul_eq_mul, hx0, mul_zero], fun c => ?_⟩
      obtain ⟨σc, hσc, hmc⟩ := ihx' (c * a)
      refine ⟨σc, hσc, ?_⟩
      rwa [orthEichler_projHom_congr Q vs (hvs_sing s) (smul_smul c a x)
        (by rw [map_smul, smul_eq_mul, map_smul, smul_eq_mul, hx0, mul_zero, mul_zero])
        (by rw [map_smul, smul_eq_mul, hx0, mul_zero])]
  obtain ⟨_, h_ex_σ⟩ := h_span_mem w'' hw''_span
  obtain ⟨σw, hσw, hmw⟩ := h_ex_σ 1
  refine ⟨σw, hσw, ?_⟩
  rw [orthEichler_projHom_congr Q vs (hvs_sing s) (one_smul K w'')
    (by rw [map_smul, smul_eq_mul, hsw'', mul_zero]) hsw''] at hmw
  have heq_hom : projHom K V ⟨(orthEichler Q s' w' hQs' hsw').toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ =
      projHom K V ⟨(orthEichler Q vs w'' (hvs_sing s) hsw'').toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ := by
    congr 1; exact Subtype.ext heq_orth
  rwa [heq_hom]

theorem g4SocleGensM?_orth {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (hPrimLit : PrimitiveLiterature) (hk : D.kind = .orth) :
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    ∃ gensM : List (Perm (Fin M)),
      g4SocleGensM? D G.hMleN = some gensM ∧
      gensM.length ≤ M * D.d * D.q ∧
      genGroup gensM = pullbackS G (POmega K V Q) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  haveI : Nontrivial V := g4_nontrivial_V G
  let ρ : Fin D.q → K := fun x => eF ⟨x⟩
  let Q := quadFormOfMat ρ D.formMat
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  rcases hspec with ⟨_, _, hQnd, hSing_iff, _, _⟩
  have htr := hPrimLit.classicalPolarTrans.2 D.p D.e D.d Q G.he (by have := G.hd9; omega) hQnd
  let fpB := ffFpBasis D.p D.ops (List.finRange D.q)
  let triples := (List.finRange M).flatMap fun s =>
    (ffOrthPerpGens D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)).flatMap fun u =>
      fpB.map fun μ => (s, u, μ)
  let matOf : Fin M × (Fin D.d → Fin D.q) × Fin D.q → Fin D.d → Fin D.d → Fin D.q := fun (s, u, μ) =>
    ffOrthEichlerMat D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) (ffVecSmul D.ops μ u)
  have hvs_sing : ∀ s : Fin M, Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) = 0 := fun s => by
    obtain ⟨hv_c, hι⟩ := coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
    have hQP := (hSing_iff ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).2 s.2
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG _).rep_ne_zero hv_c).1
      ((Projectivization.mk_rep (G.ιPG _)).trans hι.symm)
    have h0 : Q (α • fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) = 0 := by
      dsimp only [ρ, eF]; rw [hα]; exact hQP
    change Q ((α : K) • _) = 0 at h0
    rw [QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (mul_ne_zero α.ne_zero α.ne_zero)
  have hperp_all : ∀ s : Fin M,
      (ffOrthPerpGens D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)).length ≤ D.d ∧
      (∀ u ∈ ffOrthPerpGens D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩),
        QuadraticMap.polarBilin Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) (fun k => ρ (u k)) = 0) ∧
      (∀ w : V, QuadraticMap.polarBilin Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)) w = 0 →
        w ∈ Submodule.span K ((fun u k => ρ (u k)) ''
          {u | u ∈ ffOrthPerpGens D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)})) := fun s =>
    ffOrthPerpGens_spec G Q rfl hQnd _ (coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).1
  have hOm_GL : OmegaV K V Q ≤ GammaL K V := fun _ hg => GLV_le_GammaL K V (OmegaV_le_GLV K V Q hg)
  have hS_all : ∀ τ ∈ POmega K V Q, ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩ := fun τ hτ s => by
    rw [POmega, projImage_eq_map] at hτ
    case hS => exact hOm_GL
    rcases hτ with ⟨⟨g, hgGL⟩, hgOm, rfl⟩
    let pt := G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
    have hv' : g pt.rep ≠ 0 := fun h => pt.rep_ne_zero (g.injective (h.trans (GammaL_map_zero K V hgGL).symm))
    rcases OmegaV_le_GOV Q hgOm with ⟨L, hL_eq, hQL⟩
    have hgpt : g pt.rep = L pt.rep := by
      change (GammaL K V).subtype ⟨g, hgGL⟩ pt.rep = L.toEquiv pt.rep; rw [hL_eq]
    have hQ0 : Q (g pt.rep) = 0 := by
      rw [hgpt, hQL]; exact (hSing_iff ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).2 s.2
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K (g pt.rep) hv')
    obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv').1
      ((Projectivization.mk_rep (G.ιPG P)).trans hP)
    have hQP : Q (G.ιPG P).rep = 0 := by
      rw [← hα]; change Q ((α : K) • g pt.rep) = 0; rw [QuadraticMap.map_smul, smul_eq_mul, hQ0, mul_zero]
    refine ⟨⟨P.1, (hSing_iff P).1 hQP⟩, ?_⟩
    dsimp only [pt] at hv' ⊢
    conv_lhs => rw [← Projectivization.mk_rep (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)]
    change projPerm ⟨g, hgGL⟩ (Projectivization.mk K _ _) = _
    rw [projPerm_mk ⟨g, hgGL⟩ _ _ hv', ← hP]
  have htr_act : ∀ (s : Fin M) (u : Fin D.d → Fin D.q) (μ : Fin D.q)
      (hu : u ∈ ffOrthPerpGens D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)),
      let hsw : QuadraticMap.polarBilin Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
          (fun k => ρ (ffVecSmul D.ops μ u k)) = 0 := by
        have heq : (fun k => ρ (ffVecSmul D.ops μ u k)) = ρ μ • (fun k => ρ (u k)) := by
          ext k; dsimp only [ρ]; simp [ffVecSmul_eq G.hOps eF]
        rw [heq, map_smul, smul_eq_mul, (hperp_all s).2.1 u hu, mul_zero]
      ∃ σm : Perm (Fin M),
        ffMatActionM? D G.hMleN (matOf (s, u, μ)) = some σm ∧
        MatchesOnS G (projHom K V ⟨(orthEichler Q _ _ (hvs_sing s) hsw).toEquiv,
          GLV_le_GammaL K V ⟨_, rfl⟩⟩) σm := fun s u μ hu => by
    have hsw : QuadraticMap.polarBilin Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
        (fun k => ρ (ffVecSmul D.ops μ u k)) = 0 := by
      have heq : (fun k => ρ (ffVecSmul D.ops μ u k)) = ρ μ • (fun k => ρ (u k)) := by
        ext k; dsimp only [ρ]; simp [ffVecSmul_eq G.hOps eF]
      rw [heq, map_smul, smul_eq_mul, (hperp_all s).2.1 u hu, mul_zero]
    refine ffMatActionM?_spec G (matOf (s, u, μ)) _ (fun v => ?_) (hS_all _ (by
      rw [POmega, projImage_eq_map]
      · exact ⟨_, orthEichler_mem_OmegaV hPrimLit G.he (by have := G.hd9; omega) Q hQnd _ _ (hvs_sing s) hsw, rfl⟩
      · exact hOm_GL))
    exact ffOrthEichlerMat_eq G Q rfl _ _ (hvs_sing s) hsw v
  have hact_attach : ∀ a : {t // t ∈ triples}, ∃ σm : Perm (Fin M), ffMatActionM? D G.hMleN (matOf a.1) = some σm := by
    rintro ⟨t, ht⟩
    simp only [triples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ht
    rcases ht with ⟨s', u', hu', μ', _, rfl⟩
    exact let ⟨σm, hσm, _⟩ := htr_act s' u' μ' hu'; ⟨σm, hσm⟩
  obtain ⟨gensM, hgensM_eq, hlen, hf_gen, hb_gen⟩ :=
    g4_mapM_action_spec G (fun a : {t // t ∈ triples} => matOf a.1) hact_attach triples.attach
  have hmap_attach : (triples.attach.map fun a => matOf a.1) = triples.map matOf := by simp
  rw [hmap_attach] at hgensM_eq
  have hdef : g4SocleGensM? D G.hMleN = (triples.map matOf).mapM (ffMatActionM? D G.hMleN) := by
    unfold g4SocleGensM?; rw [hk]; dsimp only
    rw [List.map_flatMap]; congr 1
    exact congrArg List.flatten (List.map_congr_left fun s _ => by simp [List.map_flatMap, List.map_map, matOf, fpB, Function.comp_def])
  refine ⟨gensM, hdef.trans hgensM_eq, ?_, ?_⟩
  · rw [hlen, List.length_attach]
    have hfp_len : fpB.length ≤ D.q :=
      (ffFpBasis_length_le D.p D.ops (List.finRange D.q)).trans (by simp)
    have htri_len : triples.length ≤ M * (D.d * D.q) := by
      have h_s : ∀ l : List (Fin M),
          (l.flatMap fun s => (ffOrthPerpGens D.ops D.formMat (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)).flatMap
            fun u => fpB.map fun μ => (s, u, μ)).length ≤ l.length * (D.d * D.q) := fun l => by
        induction l with
        | nil => simp
        | cons s xs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
          have hu_len : ∀ us : List (Fin D.d → Fin D.q),
              (us.flatMap fun u => fpB.map fun μ => (s, u, μ)).length ≤ us.length * D.q := fun us => by
            induction us with
            | nil => simp
            | cons u us' ihu =>
              rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_one_mul]
              nlinarith [hfp_len]
          have h1 := (hu_len _).trans (Nat.mul_le_mul_right D.q (hperp_all s).1)
          omega
      simpa only [List.length_finRange] using h_s (List.finRange M)
    calc triples.length ≤ M * (D.d * D.q) := htri_len
      _ = M * D.d * D.q := (Nat.mul_assoc _ _ _).symm
  · have h_fwd : genGroup gensM ≤ pullbackS G (POmega K V Q) := by
      rw [genGroup, Subgroup.closure_le]
      intro σm hσm; obtain ⟨⟨t, ht⟩, _, hp_act⟩ := hf_gen σm hσm
      have ht' := ht
      simp only [triples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ht'
      rcases ht' with ⟨s, u, hu, μ, _, rfl⟩
      obtain ⟨σ', hσ', hm'⟩ := htr_act s u μ hu
      have heq_u : G.eF ⟨μ⟩ • (fun k => G.eF ⟨u k⟩) = fun k => ρ (ffVecSmul D.ops μ u k) := by
        ext k; dsimp only [ρ]; rw [Pi.smul_apply, smul_eq_mul, ffVecSmul_eq G.hOps G.eF μ u k]
      have hse : QuadraticMap.polarBilin Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
          (fun k => ρ (ffVecSmul D.ops μ u k)) = 0 := by
        rw [← heq_u, map_smul, smul_eq_mul, (hperp_all s).2.1 u hu, mul_zero]
      have hτ_in : projHom K V ⟨(orthEichler Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
            (fun k => ρ (ffVecSmul D.ops μ u k)) (hvs_sing s) hse).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ ∈ POmega K V Q := by
        rw [POmega, projImage_eq_map]
        · exact ⟨_, orthEichler_mem_OmegaV hPrimLit G.he (by have := G.hd9; omega) Q hQnd _ _ (hvs_sing s) hse, rfl⟩
        · exact hOm_GL
      exact ⟨_, hτ_in, (Option.some.inj (hp_act.symm.trans hσ')) ▸ hm'⟩
    apply le_antisymm h_fwd
    let N : Subgroup (POmega K V Q) :=
      { carrier := {g | ∃ σ ∈ genGroup gensM, MatchesOnS G g.1 σ}
        one_mem' := ⟨1, (genGroup gensM).one_mem, matchesOnS_one G⟩
        mul_mem' := fun {a b} ⟨σa, hσa, hma⟩ ⟨σb, hσb, hmb⟩ =>
          ⟨σa * σb, (genGroup gensM).mul_mem hσa hσb, matchesOnS_mul G hma hmb⟩
        inv_mem' := fun {a} ⟨σa, hσa, hma⟩ =>
          ⟨σa⁻¹, (genGroup gensM).inv_mem hσa, matchesOnS_inv G hma⟩ }
    have h_eichler_mem : ∀ (s' w' : V) (hs0 : s' ≠ 0) (hQs' : Q s' = 0)
        (hsw' : QuadraticMap.polarBilin Q s' w' = 0),
        (⟨projHom K V ⟨(orthEichler Q s' w' hQs' hsw').toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩, by
          rw [POmega, projImage_eq_map]
          · exact ⟨_, orthEichler_mem_OmegaV hPrimLit G.he (by have := G.hd9; omega) Q hQnd _ _ hQs' hsw', rfl⟩
          · exact hOm_GL⟩ :
            POmega K V Q) ∈ N := fun s' w' hs0 hQs' hsw' => by
      refine g4_orth_eichler_mem G Q rfl hQnd hSing_iff gensM hvs_sing (fun s u μ hu hμ hsw => ?_) s' w' hs0 hQs' hsw'
      have ht_mem : (s, u, μ) ∈ triples := List.mem_flatMap.2 ⟨s, List.mem_finRange s,
        List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨μ, hμ, rfl⟩⟩⟩
      obtain ⟨σ', hσ', hσ_eq'⟩ := hb_gen ⟨(s, u, μ), ht_mem⟩ (List.mem_attach triples ⟨(s, u, μ), ht_mem⟩)
      obtain ⟨σ'', hσ'', hm''⟩ := htr_act s u μ hu
      refine ⟨σ', Subgroup.subset_closure hσ', ?_⟩
      rw [Option.some.inj (hσ_eq'.symm.trans hσ'')]
      have heq_u : G.eF ⟨μ⟩ • (fun k => G.eF ⟨u k⟩) = fun k => ρ (ffVecSmul D.ops μ u k) := by
        ext k; dsimp only [ρ]; rw [Pi.smul_apply, smul_eq_mul, ffVecSmul_eq G.hOps G.eF μ u k]
      have hsw_smul : QuadraticMap.polarBilin Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
          (fun k => ρ (ffVecSmul D.ops μ u k)) = 0 := by
        rw [← heq_u]; exact hsw
      have h_eq := orthEichler_projHom_congr Q (fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k))
        (hvs_sing s) heq_u hsw hsw_smul
      dsimp only [ρ] at h_eq
      rwa [h_eq]
    have hN_normal : N.Normal := by
      constructor
      intro n hn g
      obtain ⟨σn, hσn, hmn⟩ := hn
      have hn_conj : ∀ h ∈ genGroup gensM, ∀ hn0 : POmega K V Q,
          MatchesOnS G hn0.1 h → g * hn0 * g⁻¹ ∈ N := by
        intro h hh
        induction hh using Subgroup.closure_induction with
        | mem x hm =>
          intro hn0 hmn0
          obtain ⟨⟨t, ht⟩, _, hp_act⟩ := hf_gen x hm
          have ht' := ht
          simp only [triples, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ht'
          rcases ht' with ⟨s, u, hu, μ, _, rfl⟩
          obtain ⟨σ', hσ', hm'⟩ := htr_act s u μ hu
          have hσeq : x = σ' := Option.some.inj (hp_act.symm.trans hσ')
          let vs : V := fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)
          let vw : V := fun k => ρ (ffVecSmul D.ops μ u k)
          have hsw_local : QuadraticMap.polarBilin Q vs vw = 0 := by
            have heq_u : vw = G.eF ⟨μ⟩ • fun k => ρ (u k) := by
              ext k; dsimp only [vw, ρ]; rw [Pi.smul_apply, smul_eq_mul, ffVecSmul_eq G.hOps G.eF μ u k]
            rw [heq_u, map_smul, smul_eq_mul, (hperp_all s).2.1 u hu, mul_zero]
          have h_eq_gen : hn0.1 = projHom K V ⟨(orthEichler Q vs vw (hvs_sing s) hsw_local).toEquiv,
              GLV_le_GammaL K V ⟨_, rfl⟩⟩ := by
            have hPG1 : hn0.1 ∈ PGammaL K V := by rcases hn0.2 with ⟨g0, hg0, h⟩; exact ⟨g0, hOm_GL hg0, h⟩
            have hPG2 : projHom K V ⟨(orthEichler Q vs vw (hvs_sing s) hsw_local).toEquiv,
                GLV_le_GammaL K V ⟨_, rfl⟩⟩ ∈ PGammaL K V :=
              ⟨(orthEichler Q vs vw (hvs_sing s) hsw_local).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩, fun v hv => by
                let gL : GammaL K V := ⟨(orthEichler Q vs vw (hvs_sing s) hsw_local).toEquiv,
                  GLV_le_GammaL K V ⟨_, rfl⟩⟩
                have hgv : gL.1 v ≠ 0 := fun h => hv (gL.1.injective (h.trans (GammaL_map_zero K V gL.2).symm))
                exact ⟨hgv, projPerm_mk gL v hv hgv⟩⟩
            exact pgammaL_eq_of_eq_on_S G hPG1 hPG2 fun y => by
              rw [hmn0 y, hσeq, hm' y]
          have hg_mem : g.1 ∈ projImage K V (OmegaV K V Q) (fun _ hg => GammaL_map_zero K V (hOm_GL hg)) := g.2
          rw [projImage_eq_map] at hg_mem
          case hS => exact hOm_GL
          rcases hg_mem with ⟨⟨g0, hg0_GL⟩, hg0_Om, hg0_eq⟩
          rcases OmegaV_le_GOV Q hg0_Om with ⟨L, hL_eq, hQL⟩
          have hg0_L : ∀ x, g0 x = L x := fun x => by
            change (GammaL K V).subtype ⟨g0, hg0_GL⟩ x = L.toEquiv x; rw [hL_eq]
          have hg0_L_eq : g0 = L.toEquiv := Equiv.ext hg0_L
          have hQs' : Q (g0 vs) = 0 := by rw [hg0_L, hQL, hvs_sing s]
          have hsw' : QuadraticMap.polarBilin Q (g0 vs) (g0 vw) = 0 := by
            have hpol : QuadraticMap.polarBilin Q (g0 vs) (g0 vw) = QuadraticMap.polarBilin Q vs vw := by
              simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hg0_L, ← L.map_add, hQL]
            rw [hpol]; exact hsw_local
          have hs0' : g0 vs ≠ 0 := fun h0 => (coordPG_mk G ⟨s.1, _⟩).1 (g0.injective (h0.trans (by
            rw [hg0_L]; exact L.map_zero.symm)))
          have hconj_eq : g * hn0 * g⁻¹ =
              ⟨projHom K V ⟨(orthEichler Q (g0 vs) (g0 vw) hQs' hsw').toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩, by
                rw [POmega, projImage_eq_map]
                · exact ⟨_, orthEichler_mem_OmegaV hPrimLit G.he (by have := G.hd9; omega) Q hQnd _ _ hQs' hsw', rfl⟩
                · exact hOm_GL⟩ := by
            apply Subtype.ext; change g.1 * hn0.1 * g.1⁻¹ = _
            rw [← hg0_eq, h_eq_gen, ← (projHom K V).map_inv, ← (projHom K V).map_mul, ← (projHom K V).map_mul]
            congr 1; apply Subtype.ext; apply Equiv.ext; intro x
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply]
            have hinv_g0 : g0⁻¹ x = L.toEquiv⁻¹ x := by rw [hg0_L_eq]
            have hpol : ∀ a b, QuadraticMap.polarBilin Q (L a) (L b) = QuadraticMap.polarBilin Q a b := fun a b => by
              simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← L.map_add, hQL]
            have hinv_x : L (L.toEquiv⁻¹ x) = x := L.toEquiv.apply_symm_apply x
            change g0 ((orthEichler Q vs vw (hvs_sing s) hsw_local).toEquiv (g0⁻¹ x)) =
              (orthEichler Q (g0 vs) (g0 vw) hQs' hsw').toEquiv x
            rw [hg0_L, hinv_g0]
            change L (L.toEquiv⁻¹ x + (QuadraticMap.polarBilin Q (L.toEquiv⁻¹ x) vw -
                Q vw * QuadraticMap.polarBilin Q (L.toEquiv⁻¹ x) vs) • vs -
              QuadraticMap.polarBilin Q (L.toEquiv⁻¹ x) vs • vw) =
              x + (QuadraticMap.polarBilin Q x (g0 vw) - Q (g0 vw) * QuadraticMap.polarBilin Q x (g0 vs)) • g0 vs -
                QuadraticMap.polarBilin Q x (g0 vs) • g0 vw
            rw [hg0_L vs, hg0_L vw, map_sub, map_add, map_smul, map_smul, hinv_x, hQL]
            rw [← hpol (L.toEquiv⁻¹ x) vw, hinv_x, ← hpol (L.toEquiv⁻¹ x) vs, hinv_x]
          rw [hconj_eq]; exact h_eichler_mem (g0 vs) (g0 vw) hs0' hQs' hsw'
        | one =>
          intro hn0 hmn0
          have hPOm_PG : ∀ τ ∈ POmega K V Q, τ ∈ PGammaL K V := fun τ hτ => by
            rcases hτ with ⟨g0, hg0, h⟩; exact ⟨g0, hOm_GL hg0, h⟩
          have h1 : hn0 = 1 := Subtype.ext (pgammaL_eq_of_eq_on_S G
            (hPOm_PG _ hn0.2) (PGammaL K V).one_mem fun s => by
              simpa using hmn0 s)
          rw [h1, mul_one, mul_inv_cancel]; exact N.one_mem
        | mul a b ha hb iha ihb =>
          intro hn0 hmn0
          have hPOm_PG : ∀ τ ∈ POmega K V Q, τ ∈ PGammaL K V := fun τ hτ => by
            rcases hτ with ⟨g0, hg0, h⟩; exact ⟨g0, hOm_GL hg0, h⟩
          obtain ⟨τa, hτa, hma⟩ := h_fwd (Subgroup.closure_mono (Set.Subset.refl _) ha)
          obtain ⟨τb, hτb, hmb⟩ := h_fwd (Subgroup.closure_mono (Set.Subset.refl _) hb)
          have hn0_eq : hn0 = ⟨τa, hτa⟩ * ⟨τb, hτb⟩ := by
            apply Subtype.ext
            have hPG1 : hn0.1 ∈ PGammaL K V := hPOm_PG _ hn0.2
            have hPG2 : τa * τb ∈ PGammaL K V := (PGammaL K V).mul_mem
              (hPOm_PG _ hτa) (hPOm_PG _ hτb)
            exact pgammaL_eq_of_eq_on_S G hPG1 hPG2 fun x => by
              change hn0.1 (G.ιPG _) = (τa * τb) (G.ιPG _)
              rw [hmn0 x, (matchesOnS_mul G hma hmb) x]
          have hconj : g * (⟨τa, hτa⟩ * ⟨τb, hτb⟩) * g⁻¹ = (g * ⟨τa, hτa⟩ * g⁻¹) * (g * ⟨τb, hτb⟩ * g⁻¹) := by group
          rw [hn0_eq, hconj]; exact N.mul_mem (iha ⟨τa, hτa⟩ hma) (ihb ⟨τb, hτb⟩ hmb)
        | inv a ha iha =>
          intro hn0 hmn0
          have hPOm_PG : ∀ τ ∈ POmega K V Q, τ ∈ PGammaL K V := fun τ hτ => by
            rcases hτ with ⟨g0, hg0, h⟩; exact ⟨g0, hOm_GL hg0, h⟩
          obtain ⟨τa, hτa, hma⟩ := h_fwd (Subgroup.closure_mono (Set.Subset.refl _) ha)
          have hn0_eq : hn0 = ⟨τa, hτa⟩⁻¹ := by
            apply Subtype.ext
            have hPG1 : hn0.1 ∈ PGammaL K V := hPOm_PG _ hn0.2
            have hPG2 : τa⁻¹ ∈ PGammaL K V := (PGammaL K V).inv_mem (hPOm_PG _ hτa)
            exact pgammaL_eq_of_eq_on_S G hPG1 hPG2 fun x => by
              change hn0.1 (G.ιPG _) = τa⁻¹ (G.ιPG _)
              rw [hmn0 x, (matchesOnS_inv G hma) x]
          rw [hn0_eq, show g * ⟨τa, hτa⟩⁻¹ * g⁻¹ = (g * ⟨τa, hτa⟩ * g⁻¹)⁻¹ by group]
          exact N.inv_mem (iha ⟨τa, hτa⟩ hma)
      exact hn_conj σn hσn n hmn
    have hN_ne : N ≠ ⊥ := by
      have hMpos : 0 < M := by have := g4_q_lt_M G; omega
      let s0 : Fin M := ⟨0, hMpos⟩
      let vs0 : V := fun k => ρ (D.coordPG ⟨s0.1, Nat.lt_of_lt_of_le s0.2 G.hMleN⟩ k)
      have hvs0_ne : vs0 ≠ 0 := (coordPG_mk G ⟨s0.1, _⟩).1
      have h_ex_w : ∃ w : V, QuadraticMap.polarBilin Q vs0 w = 0 ∧ ¬ ∃ c : K, w = c • vs0 := by
        have hfin_ker : 1 + Module.finrank K (LinearMap.ker (QuadraticMap.polarBilin Q vs0)) = D.d := by
          have hsurj : LinearMap.range (QuadraticMap.polarBilin Q vs0) = ⊤ := by
            rw [Submodule.eq_top_iff']; intro a
            have hnz : QuadraticMap.polarBilin Q vs0 ≠ 0 := fun h => hvs0_ne (hQnd.1 vs0 (fun w => by
              have := congrArg (· w) h; simpa using this))
            obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hnz
            refine ⟨(a / QuadraticMap.polarBilin Q vs0 x) • x, ?_⟩
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ a hx]
          have hrk := LinearMap.finrank_range_add_finrank_ker (QuadraticMap.polarBilin Q vs0)
          rw [hsurj, finrank_top, Module.finrank_self] at hrk
          simpa only [Module.finrank_fin_fun] using hrk
        have hnot : ¬ LinearMap.ker (QuadraticMap.polarBilin Q vs0) ≤ Submodule.span K ({vs0} : Set V) := by
          intro hle
          have hle_rk := Submodule.finrank_mono hle
          have hsp_rk : Module.finrank K (Submodule.span K ({vs0} : Set V)) = 1 :=
            finrank_span_singleton hvs0_ne
          have hd := G.hd9
          have hfin_ker' : 1 + Module.finrank (GaloisField D.p D.e) (LinearMap.ker (QuadraticMap.polarBilin Q vs0)) = D.d := hfin_ker
          have hle_rk' : Module.finrank (GaloisField D.p D.e) (LinearMap.ker (QuadraticMap.polarBilin Q vs0)) ≤ 1 :=
            hle_rk.trans hsp_rk.le
          omega
        obtain ⟨w, hw_ker, hw_nmem⟩ : ∃ w, w ∈ LinearMap.ker (QuadraticMap.polarBilin Q vs0) ∧
            w ∉ Submodule.span K ({vs0} : Set V) := by
          by_contra h; push Not at h; exact hnot h
        exact ⟨w, hw_ker, fun ⟨c, hc⟩ => hw_nmem (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))⟩
      obtain ⟨w, hsw, hw_ind⟩ := h_ex_w
      have h_ex_f0 : ∃ f0 : V, QuadraticMap.polarBilin Q f0 vs0 = 1 := by
        have hnz : QuadraticMap.polarBilin Q vs0 ≠ 0 := fun h => hvs0_ne (hQnd.1 vs0 (fun x => by
          have := congrArg (· x) h; simpa using this))
        obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hnz
        refine ⟨(QuadraticMap.polarBilin Q vs0 x)⁻¹ • x, ?_⟩
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply,
          map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
      obtain ⟨f0, hf0s⟩ := h_ex_f0
      have hf0_ne : f0 ≠ 0 := fun h0 => by rw [h0, map_zero, LinearMap.zero_apply] at hf0s; exact one_ne_zero hf0s.symm
      let gE := h_eichler_mem vs0 w hvs0_ne (hvs_sing s0) hsw
      intro hN_bot; rw [hN_bot] at gE
      have hgE1 : projHom K V ⟨(orthEichler Q vs0 w (hvs_sing s0) hsw).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩ = 1 :=
        congrArg Subtype.val gE
      have hP := congrArg (· (Projectivization.mk K f0 hf0_ne)) hgE1
      let g_lin : GammaL K V := ⟨(orthEichler Q vs0 w (hvs_sing s0) hsw).toEquiv, GLV_le_GammaL K V ⟨_, rfl⟩⟩
      have hgv_ne : g_lin.1 f0 ≠ 0 := fun h => hf0_ne (g_lin.1.injective (h.trans (GammaL_map_zero K V g_lin.2).symm))
      change projPerm g_lin (Projectivization.mk K f0 hf0_ne) = Projectivization.mk K f0 hf0_ne at hP
      rw [projPerm_mk g_lin f0 hf0_ne hgv_ne] at hP
      obtain ⟨α, hα⟩ := (Projectivization.mk_eq_mk_iff K _ _ hgv_ne hf0_ne).1 hP
      have h_app : orthEichler Q vs0 w (hvs_sing s0) hsw f0 = (α : K) • f0 := by
        simpa [g_lin, Units.smul_def] using hα.symm
      have hpol_eq : QuadraticMap.polarBilin Q (orthEichler Q vs0 w (hvs_sing s0) hsw f0) vs0 =
          QuadraticMap.polarBilin Q ((α : K) • f0) vs0 := congrArg (fun x => QuadraticMap.polarBilin Q x vs0) h_app
      have hss : QuadraticMap.polarBilin Q vs0 vs0 = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hvs_sing s0, smul_zero]
      have hws : QuadraticMap.polarBilin Q w vs0 = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hsw
      change QuadraticMap.polarBilin Q (f0 + (QuadraticMap.polarBilin Q f0 w - Q w * QuadraticMap.polarBilin Q f0 vs0) • vs0 -
          QuadraticMap.polarBilin Q f0 vs0 • w) vs0 = _ at hpol_eq
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hss, hws, mul_zero, add_zero, sub_zero, hf0s, mul_one] at hpol_eq
      have hα1 : (α : K) = 1 := hpol_eq.symm
      rw [show α = 1 from Units.ext hα1, one_smul] at hα
      have hα' : orthEichler Q vs0 w (hvs_sing s0) hsw f0 = f0 := by
        simpa [g_lin] using hα.symm
      change f0 + (QuadraticMap.polarBilin Q f0 w - Q w * QuadraticMap.polarBilin Q f0 vs0) • vs0 -
          QuadraticMap.polarBilin Q f0 vs0 • w = f0 at hα'
      rw [hf0s, one_smul] at hα'
      exact hw_ind ⟨QuadraticMap.polarBilin Q f0 w - Q w * 1, by
        have h1 : f0 + (QuadraticMap.polarBilin Q f0 w - Q w * 1) • vs0 - w - f0 = 0 := by rw [hα', sub_self]
        linear_combination -h1⟩
    have hN_top : N = ⊤ := (@IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ htr.2.2.1 N hN_normal).resolve_left hN_ne
    rintro σm ⟨τ, hτ, hm⟩
    have hτ_mem : (⟨τ, hτ⟩ : POmega K V Q) ∈ N := by rw [hN_top]; exact Subgroup.mem_top _
    obtain ⟨σ', hσ', hm'⟩ := hτ_mem
    rwa [matchesOnS_inj_perm G hm hm']

theorem g4_su_sigma_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    {σ₁ σ₂ : GaloisField D.p D.e ≃+* GaloisField D.p D.e}
    (h1 : ∀ x : Fin D.q, σ₁ (G.eF ⟨x⟩) = G.eF ⟨D.frob x⟩)
    (h2 : ∀ x : Fin D.q, σ₂ (G.eF ⟨x⟩) = G.eF ⟨D.frob x⟩) :
    σ₁ = σ₂ := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  ext y
  obtain ⟨x, rfl⟩ : ∃ x : Fin D.q, eF ⟨x⟩ = y := ⟨(eF.symm y).1, eF.apply_symm_apply y⟩
  exact (h1 x).trans (h2 x).symm

theorem g4SocleGensM?_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hPrimLit : PrimitiveLiterature) :
    ∃ gensM : List (Perm (Fin M)),
      g4SocleGensM? D G.hMleN = some gensM ∧
      gensM.length ≤ M * D.d * D.q ∧
      match D.kind with
      | .sp =>
        let _ : Fact D.p.Prime := G.hp
        let K := GaloisField D.p D.e
        let V := Fin D.d → K
        let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
        genGroup gensM = pullbackS G (PSp K V B)
      | .su =>
        let _ : Fact D.p.Prime := G.hp
        let K := GaloisField D.p D.e
        let V := Fin D.d → K
        ∀ σ : K ≃+* K, (∀ x : Fin D.q, σ (G.eF ⟨x⟩) = G.eF ⟨D.frob x⟩) →
          let B := hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat
          genGroup gensM = pullbackS G (PSU K V B)
      | .orth =>
        let _ : Fact D.p.Prime := G.hp
        let K := GaloisField D.p D.e
        let V := Fin D.d → K
        let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
        genGroup gensM = pullbackS G (POmega K V Q) := by
  haveI : Fact D.p.Prime := G.hp
  cases hk : D.kind with
  | sp =>
    obtain ⟨gensM, h1, h2, h3⟩ := g4SocleGensM?_sp G hk
    exact ⟨gensM, h1, h2, h3⟩
  | su =>
    obtain ⟨σ0, _, _, hσ0_eq, _, gensM, h1, h2, h3⟩ := g4SocleGensM?_su G hPrimLit hk
    refine ⟨gensM, h1, h2, ?_⟩
    dsimp only
    intro σ hσ_eq
    have heq := g4_su_sigma_eq G hσ_eq hσ0_eq
    subst heq; exact h3
  | orth =>
    obtain ⟨gensM, h1, h2, h3⟩ := g4SocleGensM?_orth G hPrimLit hk
    exact ⟨gensM, h1, h2, h3⟩

theorem g4LiftGens?_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {mdl : G4Model f.natDegree}
    (Mdl : G4ModelValid f a ℓ mdl) (G : VerifiedProjPolarGeom f.natDegree mdl.M mdl.perpS mdl.data)
    (gensM : List (Perm (Fin mdl.M)))
    (hsub : ∀ σ ∈ gensM,
      (let _ : Fact mdl.data.p.Prime := G.hp
       σ ∈ pullbackS G (PGammaL (GaloisField mdl.data.p mdl.data.e) (Fin mdl.data.d → GaloisField mdl.data.p mdl.data.e))) ∧
      ∃ π ∈ GalLab f ℓ, permOnSubsetFamily mdl.B_pts π = σ) :
    ∃ gensN : List (Perm (Fin f.natDegree)),
      g4LiftGens? mdl.inc gensM = some gensN ∧
      gensN.length = gensM.length ∧
      (∀ π ∈ gensN, π ∈ GalLab f ℓ) ∧
      (∀ σ ∈ gensM, ∃ π ∈ gensN, π ∈ GalLab f ℓ ∧ permOnSubsetFamily mdl.B_pts π = σ) ∧
      (∀ π ∈ gensN, permOnSubsetFamily mdl.B_pts π ∈ gensM) := by
  induction gensM with
  | nil => refine ⟨[], rfl, rfl, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h
  | cons σ₀ gs ih =>
    obtain ⟨_, π₀, hπ₀_gal, hπ₀_perm⟩ := hsub σ₀ List.mem_cons_self
    obtain ⟨gsN, hgsN_eq, hlen, hgal, hfwd, hbwd⟩ := ih (fun σ hσ => hsub σ (List.mem_cons_of_mem _ hσ))
    have hlift0 : liftPermViaInc? mdl.inc σ₀ = some π₀ := by
      rw [← hπ₀_perm]; exact Mdl.hlift_ok π₀ hπ₀_gal
    refine ⟨π₀ :: gsN, ?_, by simp [hlen], ?_, ?_, ?_⟩
    · unfold g4LiftGens? at hgsN_eq ⊢; rw [List.mapM_cons, hlift0, hgsN_eq]; rfl
    · intro π hπ; rcases List.mem_cons.1 hπ with rfl | hπ
      · exact hπ₀_gal
      · exact hgal π hπ
    · intro σ hσ; rcases List.mem_cons.1 hσ with rfl | hσ
      · exact ⟨π₀, List.mem_cons_self, hπ₀_gal, hπ₀_perm⟩
      · obtain ⟨π, hπ_mem, hπ_gal, hπ_p⟩ := hfwd σ hσ
        exact ⟨π, List.mem_cons_of_mem _ hπ_mem, hπ_gal, hπ_p⟩
    · intro π hπ; rcases List.mem_cons.1 hπ with rfl | hπ
      · rw [hπ₀_perm]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hbwd π hπ)

theorem g4LiftGens?_eq_gal {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {mdl : G4Model f.natDegree}
    (Mdl : G4ModelValid f a ℓ mdl) (G : VerifiedProjPolarGeom f.natDegree mdl.M mdl.perpS mdl.data)
    (hPrimLit : PrimitiveLiterature) :
    ∃ gensM gensN,
      g4SocleGensM? mdl.data G.hMleN = some gensM ∧
      g4LiftGens? mdl.inc gensM = some gensN ∧
      gensN.length ≤ mdl.M * mdl.data.d * mdl.data.q ∧
      genGroup gensN ≤ GalLab f ℓ ∧
      (∀ π ∈ GalLab f ℓ, π ∈ genGroup gensN ↔ permOnSubsetFamily mdl.B_pts π ∈ genGroup gensM) := by
  haveI : Fact mdl.data.p.Prime := G.hp
  obtain ⟨gensM, hgensM_eq, hlenM, hsoc⟩ := g4SocleGensM?_spec G hPrimLit
  obtain ⟨H, _, hH_fwd, hH_bwd, hH_cert⟩ := Mdl.hcert G
  have hsub : ∀ σ ∈ gensM,
      (σ ∈ pullbackS G (PGammaL (GaloisField mdl.data.p mdl.data.e) (Fin mdl.data.d → GaloisField mdl.data.p mdl.data.e))) ∧
      ∃ π ∈ GalLab f ℓ, permOnSubsetFamily mdl.B_pts π = σ := fun σ hσ => by
    have hσ_mem : σ ∈ genGroup gensM := Subgroup.subset_closure hσ
    have h_pb_H : σ ∈ pullbackS G H := by
      cases hk : mdl.data.kind with
      | sp =>
        rw [hk] at hsoc hH_cert; dsimp only at hsoc hH_cert
        rw [hsoc] at hσ_mem
        exact pullbackS_mono G hH_cert.1 hσ_mem
      | orth =>
        rw [hk] at hsoc hH_cert; dsimp only at hsoc hH_cert
        rw [hsoc] at hσ_mem
        exact pullbackS_mono G hH_cert.1 hσ_mem
      | su =>
        rw [hk] at hsoc hH_cert; dsimp only at hsoc hH_cert
        rcases hH_cert with ⟨σu, _, _, hσu_eq, _, hPSU_H, _⟩
        rw [hsoc σu hσu_eq] at hσ_mem
        exact pullbackS_mono G hPSU_H hσ_mem
    obtain ⟨τ, hτH, hmτ⟩ := h_pb_H
    obtain ⟨π, hπ_gal, hπ_act⟩ := hH_bwd τ hτH
    have hperm : permOnSubsetFamily mdl.B_pts π = σ := by
      refine matchesOnS_inj_perm G ?_ hmτ
      intro s; exact hπ_act s
    have h_pg : τ ∈ PGammaL (GaloisField mdl.data.p mdl.data.e) (Fin mdl.data.d → GaloisField mdl.data.p mdl.data.e) := by
      cases hk : mdl.data.kind with
      | sp => rw [hk] at hH_cert; exact PGammaSp_le_PGammaL _ (hH_cert.2 hτH)
      | orth => rw [hk] at hH_cert; exact PGammaO_le_PGammaL _ (hH_cert.2 hτH)
      | su =>
        rw [hk] at hH_cert; rcases hH_cert with ⟨_, _, _, _, _, _, hPG⟩
        exact PGammaU_le_PGammaL _ (hPG hτH)
    exact ⟨⟨τ, h_pg, hmτ⟩, π, hπ_gal, hperm⟩
  obtain ⟨gensN, hgensN_eq, hlenN, hgalN, hfwdN, hbwdN⟩ := g4LiftGens?_spec Mdl G gensM hsub
  have hsub_gal : genGroup gensN ≤ GalLab f ℓ := by rw [genGroup, Subgroup.closure_le]; exact hgalN
  refine ⟨gensM, gensN, hgensM_eq, hgensN_eq, hlenN ▸ hlenM, hsub_gal, ?_⟩
  intro π hπ_gal
  constructor
  · intro hπ_mem
    have h_cl : ∀ π' ∈ Subgroup.closure {x | x ∈ gensN}, permOnSubsetFamily mdl.B_pts π' ∈ genGroup gensM := by
      intro π' hπ'; induction hπ' using Subgroup.closure_induction with
      | mem _ hm => exact Subgroup.subset_closure (hbwdN _ hm)
      | one =>
        have h1 : permOnSubsetFamily mdl.B_pts 1 = 1 :=
          (subsetFamilyHom ℓ Mdl.hB_fam).map_one
        rw [h1]; exact (genGroup gensM).one_mem
      | mul a b ha hb iha ihb =>
        have ha_gal : a ∈ GalLab f ℓ := hsub_gal ha
        have hb_gal : b ∈ GalLab f ℓ := hsub_gal hb
        have hmul : permOnSubsetFamily mdl.B_pts (a * b) =
            permOnSubsetFamily mdl.B_pts a * permOnSubsetFamily mdl.B_pts b :=
          (subsetFamilyHom ℓ Mdl.hB_fam).map_mul ⟨a, ha_gal⟩ ⟨b, hb_gal⟩
        rw [hmul]; exact (genGroup gensM).mul_mem iha ihb
      | inv a ha iha =>
        have ha_gal : a ∈ GalLab f ℓ := hsub_gal ha
        have hinv : permOnSubsetFamily mdl.B_pts a⁻¹ = (permOnSubsetFamily mdl.B_pts a)⁻¹ :=
          (subsetFamilyHom ℓ Mdl.hB_fam).map_inv ⟨a, ha_gal⟩
        rw [hinv]; exact (genGroup gensM).inv_mem iha
    exact h_cl π hπ_mem
  · intro hperm_mem
    have h_cl : ∀ σ ∈ Subgroup.closure {x | x ∈ gensM},
        ∃ π' ∈ genGroup gensN, π' ∈ GalLab f ℓ ∧ permOnSubsetFamily mdl.B_pts π' = σ := by
      intro σ hσ; induction hσ using Subgroup.closure_induction with
      | mem σ' hm =>
        obtain ⟨π', hπ'_mem, hπ'_gal, hπ'_p⟩ := hfwdN σ' hm
        exact ⟨π', Subgroup.subset_closure hπ'_mem, hπ'_gal, hπ'_p⟩
      | one =>
        exact ⟨1, (genGroup gensN).one_mem, (GalLab f ℓ).one_mem,
          (subsetFamilyHom ℓ Mdl.hB_fam).map_one⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨πa, hπa_mem, hπa_gal, hpa⟩ := iha
        obtain ⟨πb, hπb_mem, hπb_gal, hpb⟩ := ihb
        refine ⟨πa * πb, (genGroup gensN).mul_mem hπa_mem hπb_mem, (GalLab f ℓ).mul_mem hπa_gal hπb_gal, ?_⟩
        have hmul : permOnSubsetFamily mdl.B_pts (πa * πb) =
            permOnSubsetFamily mdl.B_pts πa * permOnSubsetFamily mdl.B_pts πb :=
          (subsetFamilyHom ℓ Mdl.hB_fam).map_mul ⟨πa, hπa_gal⟩ ⟨πb, hπb_gal⟩
        rw [hmul, hpa, hpb]
      | inv a _ iha =>
        obtain ⟨πa, hπa_mem, hπa_gal, hpa⟩ := iha
        refine ⟨πa⁻¹, (genGroup gensN).inv_mem hπa_mem, (GalLab f ℓ).inv_mem hπa_gal, ?_⟩
        have hinv : permOnSubsetFamily mdl.B_pts πa⁻¹ = (permOnSubsetFamily mdl.B_pts πa)⁻¹ :=
          (subsetFamilyHom ℓ Mdl.hB_fam).map_inv ⟨πa, hπa_gal⟩
        rw [hinv, hpa]
    obtain ⟨π', hπ'_mem, hπ'_gal, hπ'_p⟩ := h_cl _ hperm_mem
    have heq := Mdl.hlift_inj π hπ_gal π' hπ'_gal hπ'_p.symm
    rwa [heq]

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
